import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s28496 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 6711476235) (lf 936856486981271620) (lf 155653)) (node (lf 95119232770189) (lf 9371954881531346681884) (lf 95119232770189) (lf 95119232770189)) (node (lf 66526426882121) (lf 139646433067060) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195139) (lf 9372063010803357253738) (lf 3195139) (lf 3195139))) (node (node (lf 2214731789) (lf 1053928081825431576) (lf 2214731789) (lf 2214731789)) (node (lf 9076653869361651925142) (lf 136347495497768) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1585320401457250336) (lf 100062269718582) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3178801) (lf 6494001588452941152268) (lf 3178801) (lf 3178801))) (node (node (lf 50029859676187) (lf 136347495497752) (lf 50029859676187) (lf 50029859676187)) (node (lf 46734412161093) (lf 7084369473998944649260) (lf 46734412161093) (lf 46734412161093)) (node (lf 8121098281) (lf 9371981922920320254016) (lf 8121098281) (lf 8121098281)) (node (lf 3408225) (lf 7674566193072293806102) (lf 3408225) (lf 3408225))) (node (node (lf 11476967587) (lf 8633850931400998748188) (lf 11476967587) (lf 11476967587)) (node (lf 1958087) (lf 9371927868729675431980) (lf 1958087) (lf 1958087)) (node (lf 1085498367919390896) (lf 123152013983820) (lf 1085498367919390896) (lf 1085498367919390896)) (node (lf 954848888546885643) (lf 6494001601647080685604) (lf 954848888546885643) (lf 954848888546885643)))) (node (node (node (lf 106663500726404) (lf 1008922871206674443) (lf 7969885260326791331908) (lf 106663500726404)) (node (lf 3154468903) (lf 94564711235624) (lf 3154468903) (lf 3154468903)) (node (lf 15034163412) (lf 136347495612468) (lf 15034163412) (lf 15034163412)) (node (lf 3293449) (lf 134702523777060) (lf 3293449) (lf 3293449))) (node (node (lf 3422773267) (lf 94561490010136) (lf 3422773267) (lf 3422773267)) (node (lf 12752142490) (lf 1080980466318344232) (lf 12752142490) (lf 12752142490)) (node (lf 1859683) (lf 105559827742784) (lf 1859683) (lf 1859683)) (node (lf 3244351) (lf 8191264172823892541452) (lf 3244351) (lf 3244351))) (node (node (lf 1946329101) (lf 1144030862041055256) (lf 1946329101) (lf 1946329101)) (node (lf 1468229558448218178) (lf 864785692227010604) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 131407411962027) (lf 116554944118856) (lf 131407411962027) (lf 131407411962027)) (node (lf 3506539) (lf 855785094336987158) (lf 3506539) (lf 3506539))) (node (node (lf 11544076450) (lf 819740898920677404) (lf 11544076450) (lf 11544076450)) (node (lf 5704933443) (lf 9150638997438796218412) (lf 5704933443) (lf 5704933443)) (node (lf 2023603) (lf 8265123246295321624660) (lf 2023603) (lf 2023603)) (node (lf 94561490010123) (lf 7305793448880598712356) (lf 94561490010123) (lf 94561490010123)))) (node (node (node (lf 13221798021) (lf 1117012562409111563) (lf 13221798021) (lf 13221798021)) (node (lf 16107700401) (lf 128649974415400) (lf 16107700401) (lf 16107700401)) (node (lf 122610245001371) (lf 131948912345140) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277077) (lf 5903624713299868942348) (lf 3277077) (lf 3277077))) (node (node (lf 46732801155093) (lf 5771788312) (lf 46732801155093) (lf 46732801155093)) (node (lf 140200686117047) (lf 123152013983784) (lf 140200686117047) (lf 140200686117047)) (node (lf 6912794663) (lf 954868679890862144) (lf 6912794663) (lf 6912794663)) (node (lf 3342667) (lf 7674566191972782178324) (lf 3342667) (lf 3342667))) (node (node (lf 990879889489035404) (lf 1144037459110920216) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 598085) (lf 1053936877918814252) (lf 598085) (lf 598085)) (node (lf 62129856897071) (lf 1053962166686400584) (lf 62129856897071) (lf 62129856897071)) (node (lf 3408249) (lf 8191327228716233981974) (lf 3408249) (lf 3408249))) (node (node (lf 126456052375714) (lf 8486367050803601473564) (lf 126456052375714) (lf 126456052375714)) (node (lf 1531270608053633044) (lf 105557948629044) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 7986667575) (lf 128649974808662) (lf 7986667575) (lf 7986667575)) (node (lf 4832264203) (lf 855785095410728998) (lf 4832264203) (lf 4832264203)))) (node (node (node (lf 80999653353768227677749252) (lf 1144040757645852683) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11437512784544503578662) (lf 105558888153128) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 69825498701915) (lf 954863182198407222) (lf 69825498701915) (lf 69825498701915)) (node (lf 3473693) (lf 6272568601973985820684) (lf 3473693) (lf 3473693))) (node (node (lf 10256777031044749778962) (lf 105558888153112) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 1597507) (lf 1117024657037197352) (lf 1597507) (lf 1597507)) (node (lf 8121016421) (lf 8634058116775067467840) (lf 8121016421) (lf 8121016421)) (node (lf 3539285) (lf 882806691967041556) (lf 3539285) (lf 3539285))) (node (node (lf 53328528744465) (lf 85767678656540) (lf 53328528744465) (lf 53328528744465)) (node (lf 42336231399437) (lf 8634031084182186917932) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203773485287) (lf 1117019159478976584) (lf 140203773485287) (lf 140203773485287)) (node (lf 4832034827) (lf 8781388857392947822624) (lf 4832034827) (lf 4832034827))) (node (node (lf 129204227498147) (lf 1008892084881031196) (lf 129204227498147) (lf 129204227498147)) (node (lf 52232775721031) (lf 123151745351732) (lf 52232775721031) (lf 52232775721031)) (node (lf 1941725) (lf 1117015860944076896) (lf 1941725) (lf 1941725)) (node (lf 1080963973643681803) (lf 7969786166841337839658) (lf 1080963973643681803) (lf 1080963973643681803))))) (node (node (node (node (lf 286731) (lf 136347495497739) (lf 936857586492899398) (lf 286731)) (node (lf 130304007577765) (lf 1116978477548732444) (lf 130304007577765) (lf 130304007577765)) (node (lf 66526963769429) (lf 116554944118836) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293443) (lf 134702523580428) (lf 3293443) (lf 3293443))) (node (node (lf 401425) (lf 94560953106456) (lf 401425) (lf 401425)) (node (lf 136902151184567) (lf 119852807847976) (lf 136902151184567) (lf 136902151184567)) (node (lf 123710025179345) (lf 8855446061760190873654) (lf 123710025179345) (lf 123710025179345)) (node (lf 3326257) (lf 7453250294686092181516) (lf 3326257) (lf 3326257))) (node (node (lf 10537361555) (lf 123151745384472) (lf 10537361555) (lf 10537361555)) (node (lf 55531042021381) (lf 819749695953223724) (lf 55531042021381) (lf 55531042021381)) (node (lf 1925227) (lf 9372062987713613070400) (lf 1925227) (lf 1925227)) (node (lf 3514795) (lf 6493992586751244533782) (lf 3514795) (lf 3514795))) (node (node (lf 12013854883) (lf 864776894657495068) (lf 12013854883) (lf 12013854883)) (node (lf 62127843418185) (lf 8855446056262632734764) (lf 62127843418185) (lf 62127843418185)) (node (lf 974931) (lf 126450683117644) (lf 974931) (lf 974931)) (node (lf 85768618082315) (lf 8191102056431446442020) (lf 85768618082315) (lf 85768618082315)))) (node (node (node (lf 303109) (lf 119852807929867) (lf 8191291225207982391364) (lf 303109)) (node (lf 7449468967) (lf 1116987273641295912) (lf 7449468967) (lf 7449468967)) (node (lf 136354476007636) (lf 1035947767908483124) (lf 136354476007636) (lf 136354476007636)) (node (lf 3244301) (lf 1103490771497566246) (lf 3244301) (lf 3244301))) (node (node (lf 10403111059) (lf 94563771711512) (lf 10403111059) (lf 10403111059)) (node (lf 532525) (lf 123151745466408) (lf 532525) (lf 532525)) (node (lf 15772475619) (lf 1116998268757803072) (lf 15772475619) (lf 15772475619)) (node (lf 3408193) (lf 6051207677487115059220) (lf 3408193) (lf 3408193))) (node (node (lf 121506840682651) (lf 126450683002904) (lf 121506840682651) (lf 121506840682651)) (node (lf 15436669122) (lf 8486367059599694495788) (lf 15436669122) (lf 15436669122)) (node (lf 1071986469458690218) (lf 1144030862041055304) (lf 1071986469458690218) (lf 1071986469458690218)) (node (lf 3260783) (lf 999900282413105174) (lf 3260783) (lf 3260783))) (node (node (lf 1368103) (lf 8264961085922410414108) (lf 1368103) (lf 1368103)) (node (lf 14698586323) (lf 100060390408244) (lf 14698586323) (lf 14698586323)) (node (lf 1108019663920054450) (lf 9150593983432754987092) (lf 1108019663920054450) (lf 1108019663920054450)) (node (lf 94563100622859) (lf 8191246171619522560036) (lf 94563100622859) (lf 94563100622859)))) (node (node (node (lf 4899282969) (lf 1053965465221333003) (lf 4899282969) (lf 4899282969)) (node (lf 3691405347) (lf 100060390408232) (lf 3691405347) (lf 3691405347)) (node (lf 999920078253801626) (lf 1117019159478976564) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3277079) (lf 6493920523659648335884) (lf 3277079) (lf 3277079))) (node (node (lf 117108525670547) (lf 128649974415384) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362592289) (lf 1117015860944044072) (lf 4362592289) (lf 4362592289)) (node (lf 131407143526567) (lf 8855392024062220468288) (lf 131407143526567) (lf 131407143526567)) (node (lf 3457357) (lf 6493992585651732906004) (lf 3457357) (lf 3457357))) (node (node (lf 6375612447) (lf 136347495727128) (lf 6375612447) (lf 6375612447)) (node (lf 729161) (lf 94563771973676) (lf 729161) (lf 729161)) (node (lf 69826438324271) (lf 123152013983816) (lf 69826438324271) (lf 69826438324271)) (node (lf 3539321) (lf 828753601236353050) (lf 3539321) (lf 3539321))) (node (node (lf 2751782949) (lf 9371810766343270563868) (lf 2751782949) (lf 2751782949)) (node (lf 119311307530389) (lf 981890277923356724) (lf 119311307530389) (lf 119311307530389)) (node (lf 17114783975) (lf 1144046255204073558) (lf 17114783975) (lf 17114783975)) (node (lf 119852807651339) (lf 936849888703545382) (lf 119852807651339) (lf 119852807651339)))) (node (node (node (lf 94568470126724) (lf 1117024657037197323) (lf 94568470126724) (lf 94568470126724)) (node (lf 101717107957927) (lf 1053947873035026472) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101321435) (lf 1053942375476953142) (lf 15101321435) (lf 15101321435)) (node (lf 3244321) (lf 7674521151578461880332) (lf 3244321) (lf 3244321))) (node (node (lf 12215050386) (lf 1080969471201902616) (lf 12215050386) (lf 12215050386)) (node (lf 6644392003) (lf 94562832252972) (lf 6644392003) (lf 6644392003)) (node (lf 7584145481) (lf 8486511185782886891584) (lf 7584145481) (lf 7584145481)) (node (lf 3490135) (lf 7453367392674450538516) (lf 3490135) (lf 3490135))) (node (node (lf 87046201075363972785569808) (lf 1035913683047612444) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 12248998395249496195084) (lf 981879282807259180) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1144046262788374758) (lf 1144042956669141064) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 123151744958475) (lf 882806692772347936) (lf 123151744958475) (lf 123151744958475))) (node (node (lf 1417261) (lf 8486457122796149047324) (lf 1417261) (lf 1417261)) (node (lf 103367511432038939215151174) (lf 131948912115764) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1720444884563640414) (lf 9150639026026098540640) (lf 1720444884563640414) (lf 1720444884563640414)) (node (lf 954868679756480523) (lf 891813893100847152) (lf 954868679756480523) (lf 954868679756480523))))) (node (node (node (node (lf 548899) (lf 6711509003) (lf 999910180299456586) (lf 548899)) (node (lf 1062946280693907620) (lf 819749693805658152) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 66526426865689) (lf 1117009263874179124) (lf 66526426865689) (lf 66526426865689)) (node (lf 3449251) (lf 1103503963892465676) (lf 3449251) (lf 3449251))) (node (node (lf 5436219409) (lf 5100601368) (lf 5436219409) (lf 5436219409)) (node (lf 16644513974) (lf 131948912148520) (lf 16644513974) (lf 16644513974)) (node (lf 123709890961569) (lf 9150639002936354357302) (lf 123709890961569) (lf 123709890961569)) (node (lf 3473717) (lf 882806691430170636) (lf 3473717) (lf 3473717))) (node (node (lf 119857237680274) (lf 136347495530520) (lf 119857237680274) (lf 119857237680274)) (node (lf 13222035588) (lf 8486322023603420708908) (lf 13222035588) (lf 13222035588)) (node (lf 1630363545429098570) (lf 6711509064) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3457381) (lf 7969732112650693017622) (lf 3457381) (lf 3457381))) (node (node (lf 1351717) (lf 85767678754844) (lf 1351717) (lf 1351717)) (node (lf 12396716465226405969936) (lf 1053936877919043628) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 679987) (lf 1117021358502264908) (lf 679987) (lf 679987)) (node (lf 3489988619) (lf 7305703376888051138596) (lf 3489988619) (lf 3489988619)))) (node (node (node (lf 4630618117) (lf 131948912230411) (lf 8781587036667273412678) (lf 4630618117)) (node (lf 91880723694654925561987088) (lf 4832264232) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1558297154224275530) (lf 123152013983796) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162383) (lf 134703731900490) (lf 3162383) (lf 3162383))) (node (node (lf 14161240211) (lf 1080958476085461016) (lf 14161240211) (lf 14161240211)) (node (lf 368669) (lf 131948912230440) (lf 368669) (lf 368669)) (node (lf 15772442787) (lf 981890277923455040) (lf 15772442787) (lf 15772442787)) (node (lf 3211591) (lf 7674521155976508391444) (lf 3211591) (lf 3211591))) (node (node (lf 88521223348365) (lf 119853479051288) (lf 88521223348365) (lf 88521223348365)) (node (lf 48933703852103) (lf 9371810775139363586092) (lf 48933703852103) (lf 48933703852103)) (node (lf 16175177963) (lf 126450683002952) (lf 16175177963) (lf 16175177963)) (node (lf 3482023) (lf 7674728322658879438870) (lf 3482023) (lf 3482023))) (node (node (lf 10846928735012546469922) (lf 8855256896282189807644) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 14698569875) (lf 981884780365135924) (lf 14698569875) (lf 14698569875)) (node (lf 8523817079) (lf 9371999948313946046548) (lf 8523817079) (lf 8523817079)) (node (lf 94564711235595) (lf 8781587017975575740452) (lf 94564711235595) (lf 94564711235595)))) (node (node (node (lf 1188989886728962052) (lf 126450683117579) (lf 1188989886728962052) (lf 1188989886728962052)) (node (lf 1466531) (lf 100062269456424) (lf 1466531) (lf 1466531)) (node (lf 14832853205) (lf 1144042956669141044) (lf 14832853205) (lf 14832853205)) (node (lf 3522841) (lf 7305577262904345001996) (lf 3522841) (lf 3522841))) (node (node (lf 116558232961156) (lf 100060658843672) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115691389105) (lf 136347495727144) (lf 106115691389105) (lf 106115691389105)) (node (lf 135805189808295) (lf 1008911876090413120) (lf 135805189808295) (lf 135805189808295)) (node (lf 3211601) (lf 6494001592850987663380) (lf 3211601) (lf 3211601))) (node (node (lf 4228112407) (lf 1144050653250650136) (lf 4228112407) (lf 4228112407)) (node (lf 12175328511995280900106) (lf 1053936877918847020) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 13503584177088541540398) (lf 1144037459110920264) (lf 13503584177088541540398) (lf 13503584177088541540398)) (node (lf 3359103) (lf 882806692369694746) (lf 3359103) (lf 3359103))) (node (node (lf 3288670245) (lf 981870486714122268) (lf 3288670245) (lf 3288670245)) (node (lf 121510599237781) (lf 1053947873035026484) (lf 121510599237781) (lf 121510599237781)) (node (lf 206716307161176) (lf 1035947767908565082) (lf 206716307161176) (lf 206716307161176)) (node (lf 131948911951883) (lf 7305766428382346068006) (lf 131948911951883) (lf 131948911951883)))) (node (node (node (lf 139275) (lf 819740897712504856) (lf 139275) (lf 139275)) (node (lf 101717107859607) (lf 5100863528) (lf 101717107859607) (lf 101717107859607)) (node (lf 139653010940122) (lf 1008906378532192310) (lf 139653010940122) (lf 139653010940122)) (node (lf 3260711) (lf 7453178237092054122508) (lf 3260711) (lf 3260711))) (node (node (lf 2214797335) (lf 116553870278680) (lf 2214797335) (lf 2214797335)) (node (lf 15235326147) (lf 981879282806980652) (lf 15235326147) (lf 15235326147)) (node (lf 6912811049) (lf 9371954901322555981888) (lf 6912811049) (lf 6912811049)) (node (lf 3342681) (lf 7674737328758622568468) (lf 3342681) (lf 3342681))) (node (node (lf 15033958561) (lf 6715389547731715719196) (lf 15033958561) (lf 15033958561)) (node (lf 1712331) (lf 1080958476085805100) (lf 1712331) (lf 1712331)) (node (lf 7583965233) (lf 1080980466318344268) (lf 7583965233) (lf 7583965233)) (node (lf 136347495104523) (lf 1071957877122252832) (lf 136347495104523) (lf 136347495104523))) (node (node (lf 24741897609229) (lf 9371900838335818137628) (lf 24741897609229) (lf 24741897609229)) (node (lf 1777753) (lf 5771984948) (lf 1777753) (lf 1777753)) (node (lf 140203773386943) (lf 1117019159478976612) (lf 140203773386943) (lf 140203773386943)) (node (lf 105559827677195) (lf 7674728336952530599984) (lf 105559827677195) (lf 105559827677195))))) (node (node (node (node (lf 1597573) (lf 136347495530507) (lf 1071975470918910040) (lf 1597573)) (node (lf 3288719403) (lf 954857684640038952) (lf 3288719403) (lf 3288719403)) (node (lf 66526426767385) (lf 6711590964) (lf 66526426767385) (lf 66526426767385)) (node (lf 3178761) (lf 1103492969715548186) (lf 3178761) (lf 3178761))) (node (node (lf 3422724115) (lf 6711214104) (lf 3422724115) (lf 3422724115)) (node (lf 12819259547) (lf 981901273039798312) (lf 12819259547) (lf 12819259547)) (node (lf 1013431976714764448) (lf 954868679756546112) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3408183) (lf 7453340366678639755276) (lf 3408183) (lf 3408183))) (node (node (lf 15944730714125) (lf 116554944118808) (lf 15944730714125) (lf 15944730714125)) (node (lf 1630279) (lf 9371765739143089799212) (lf 1630279) (lf 1630279)) (node (lf 13355938164155175485482) (lf 136347495530568) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3359083) (lf 7969741119849947774998) (lf 3359083) (lf 3359083))) (node (node (lf 55528894308389) (lf 1053928081825628188) (lf 55528894308389) (lf 55528894308389)) (node (lf 16107962577) (lf 8634112148975479734316) (lf 16107962577) (lf 16107962577)) (node (lf 2007251) (lf 1008922871206690900) (lf 2007251) (lf 2007251)) (node (lf 123151745089547) (lf 972878685588357156) (lf 123151745089547) (lf 123151745089547)))) (node (node (node (lf 11074117765) (lf 119853479051275) (lf 11074117765) (lf 11074117765)) (node (lf 132504104607917) (lf 119852807651368) (lf 132504104607917) (lf 132504104607917)) (node (lf 12765570287405265141786) (lf 1117015860944044084) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3293455) (lf 1103500669115629636) (lf 3293455) (lf 3293455))) (node (node (lf 46732801122323) (lf 105557411659800) (lf 46732801122323) (lf 46732801122323)) (node (lf 11732417495893667069982) (lf 1053962166686400552) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1892455) (lf 1053947873035124800) (lf 1892455) (lf 1892455)) (node (lf 3342663) (lf 8191048004439824875540) (lf 3342663) (lf 3342663))) (node (node (lf 720662262378037388) (lf 123152013983768) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 598087) (lf 981879282807144492) (lf 598087) (lf 598087)) (node (lf 1957999) (lf 139646433149000) (lf 1957999) (lf 1957999)) (node (lf 3424627) (lf 7969903249436533407766) (lf 3424627) (lf 3424627))) (node (node (lf 10847144912193109418018) (lf 864776896133988380) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 46734814781461) (lf 1053942375476805684) (lf 46734814781461) (lf 46734814781461)) (node (lf 8523800663) (lf 123152013983830) (lf 8523800663) (lf 8523800663)) (node (lf 1116987273641295883) (lf 828759099599880230) (lf 1116987273641295883) (lf 1116987273641295883)))) (node (node (node (lf 352267) (lf 139646433263627) (lf 352267) (lf 352267)) (node (lf 1387137825643986964) (lf 1144014369366392872) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14832803997) (lf 7822284278442500816950) (lf 14832803997) (lf 14832803997)) (node (lf 3277083) (lf 8191020978444014092300) (lf 3277083) (lf 3277083))) (node (node (lf 47830836387863) (lf 1116992771199516696) (lf 47830836387863) (lf 47830836387863)) (node (lf 106115624272048) (lf 1144040757645852712) (lf 106115624272048) (lf 106115624272048)) (node (lf 1108012517094375590) (lf 1116998268757917760) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3391829) (lf 7969759133148945661972) (lf 3391829) (lf 3391829))) (node (node (lf 53328528793625) (lf 864776894657396764) (lf 53328528793625) (lf 53328528793625)) (node (lf 129207314768067) (lf 8043735273822407524396) (lf 129207314768067) (lf 129207314768067)) (node (lf 16175194347) (lf 136347495727176) (lf 16175194347) (lf 16175194347)) (node (lf 3473791) (lf 6125057710773940551712) (lf 3473791) (lf 3473791))) (node (node (lf 1400875) (lf 1053928081825792028) (lf 1400875) (lf 1400875)) (node (lf 9003002018649834406036) (lf 5100863540) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1121531563521802424) (lf 9150639022727563657306) (lf 1121531563521802424) (lf 1121531563521802424)) (node (lf 954863182198259723) (lf 8191246172719034187814) (lf 954863182198259723) (lf 954863182198259723)))) (node (node (node (lf 385035) (lf 85767678558232) (lf 385035) (lf 385035)) (node (lf 105015642742935) (lf 6711476264) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332689952801) (lf 954863183272247350) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195179) (lf 7453205258689818394636) (lf 3195179) (lf 3195179))) (node (node (lf 5972893717) (lf 6711476248) (lf 5972893717) (lf 5972893717)) (node (lf 15235375299) (lf 1053936877918650412) (lf 15235375299) (lf 15235375299)) (node (lf 8121000009) (lf 1116998268758032448) (lf 8121000009) (lf 8121000009)) (node (lf 3473755) (lf 7969687076654419230742) (lf 3473755) (lf 3473755))) (node (node (lf 2885984291) (lf 7822194192156302082076) (lf 2885984291) (lf 2885984291)) (node (lf 1663175) (lf 981879283478380588) (lf 1663175) (lf 1663175)) (node (lf 132507191877809) (lf 136347495612492) (lf 132507191877809) (lf 132507191877809)) (node (lf 819740897712504843) (lf 7674755349754201849888) (lf 819740897712504843) (lf 819740897712504843))) (node (node (lf 11068262641749675245580) (lf 981870487385358364) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 48934106603545) (lf 126450682921012) (lf 48934106603545) (lf 48934106603545)) (node (lf 140203706269886) (lf 1144046255204073572) (lf 140203706269886) (lf 140203706269886)) (node (lf 1116998268757737483) (lf 972881985465417790) (lf 1116998268757737483) (lf 1116998268757737483)))))) (node (node (node (node (node (lf 286725) (lf 126450682888203) (lf 972885284000301124) (lf 286725)) (node (lf 130303739125925) (lf 1035913683048103964) (lf 130303739125925) (lf 130303739125925)) (node (lf 48934106505241) (lf 116554004594740) (lf 48934106505241) (lf 48934106505241)) (node (lf 3227907) (lf 1103463281961631756) (lf 3227907) (lf 3227907))) (node (node (lf 3288473613) (lf 1080949679992307736) (lf 3288473613) (lf 3288473613)) (node (lf 9076626847213796245654) (lf 139646433034280) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12986944728738332016672) (lf 1116992771199778870) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3211569) (lf 828753600296828940) (lf 3211569) (lf 3211569))) (node (node (lf 10404098780955983101962) (lf 139646433034264) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 55530505183301) (lf 819749695013699628) (lf 55530505183301) (lf 55530505183301)) (node (lf 7583899689) (lf 9150639008433912496192) (lf 7583899689) (lf 7583899689)) (node (lf 3440993) (lf 7969714098252183502870) (lf 3440993) (lf 3440993))) (node (node (lf 12013838499) (lf 9150359765465805717532) (lf 12013838499) (lf 12013838499)) (node (lf 1958111) (lf 1008900881242652716) (lf 1958111) (lf 1958111)) (node (lf 132507124760752) (lf 1035951066443415628) (lf 132507124760752) (lf 132507124760752)) (node (lf 85767678558219) (lf 828753601907441700) (lf 85767678558219) (lf 85767678558219)))) (node (node (node (lf 1089541) (lf 1035944469373550603) (lf 8191246189211708604484) (lf 1089541)) (node (lf 4228243499) (lf 1035922479140667432) (lf 4228243499) (lf 4228243499)) (node (lf 136354476007636) (lf 139646433148980) (lf 136354476007636) (lf 136354476007636)) (node (lf 3326217) (lf 1103490771363348516) (lf 3326217) (lf 3326217))) (node (node (lf 10134659219) (lf 864785690750451736) (lf 10134659219) (lf 10134659219)) (node (lf 12752076954) (lf 1117009263874179112) (lf 12752076954) (lf 12752076954)) (node (lf 6913040483) (lf 1035933474257174592) (lf 6913040483) (lf 6913040483)) (node (lf 3277119) (lf 8781559983183671934988) (lf 3277119) (lf 3277119))) (node (node (lf 10477894764999764770828) (lf 119852807929880) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1468229559387750471) (lf 8043645201829859950636) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 131407411765419) (lf 1035944469373550664) (lf 131407411765419) (lf 131407411765419)) (node (lf 3539307) (lf 882806692101259286) (lf 3539307) (lf 3539307))) (node (node (lf 11074289796) (lf 819740899189112860) (lf 11074289796) (lf 11074289796)) (node (lf 5704933395) (lf 9371999926323713490988) (lf 5704933395) (lf 5704933395)) (node (lf 1859795) (lf 981901273710936148) (lf 1859795) (lf 1859795)) (node (lf 819749693805658123) (lf 7674728330355460833316) (lf 819749693805658123) (lf 819749693805658123)))) (node (node (node (lf 882795696851353733) (lf 1144034160575987723) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 131954281685164) (lf 131948911951912) (lf 131954281685164) (lf 131954281685164)) (node (lf 120410684874907) (lf 136347495727156) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162391) (lf 6051198665889813790732) (lf 3162391) (lf 3162391))) (node (node (lf 46732801187861) (lf 123151745187864) (lf 46732801187861) (lf 46732801187861)) (node (lf 17114325175) (lf 1035951066443415592) (lf 17114325175) (lf 17114325175)) (node (lf 61029808365639) (lf 8043735284817523802176) (lf 61029808365639) (lf 61029808365639)) (node (lf 3375437) (lf 7969714097152671875092) (lf 3375437) (lf 3375437))) (node (node (lf 2214846491) (lf 126450683117592) (lf 2214846491) (lf 2214846491)) (node (lf 5973352521) (lf 1080958476085690412) (lf 5973352521) (lf 5973352521)) (node (lf 69826572574767) (lf 1080983764853276744) (lf 69826572574767) (lf 69826572574767)) (node (lf 3424633) (lf 7305631313796454940698) (lf 3424633) (lf 3424633))) (node (node (lf 15436529831) (lf 8633941003393546321948) (lf 15436529831) (lf 15436529831)) (node (lf 1531272257522401300) (lf 105558217064500) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 17114800375) (lf 136347495727190) (lf 17114800375) (lf 17114800375)) (node (lf 5100699659) (lf 882806693175001126) (lf 5100699659) (lf 5100699659)))) (node (node (node (lf 81000833945388945089052676) (lf 1080992560946429963) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11437512784544503578646) (lf 981890277923356712) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 69825498701911) (lf 1008906378532159542) (lf 69825498701911) (lf 69825498701911)) (node (lf 3522845) (lf 6493929530858903093260) (lf 3522845) (lf 3522845))) (node (node (lf 10256777044239291965458) (lf 981890277923356696) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 4765294659) (lf 1144046255204073512) (lf 4765294659) (lf 4765294659)) (node (lf 6913040457) (lf 8855419045659984740416) (lf 6913040457) (lf 6913040457)) (node (lf 3359063) (lf 891813891221798932) (lf 3359063) (lf 3359063))) (node (node (lf 53330676293657) (lf 981870486713860124) (lf 53330676293657) (lf 53330676293657)) (node (lf 44535388872717) (lf 8855392013067104190508) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943847) (lf 1144040757645852744) (lf 16040943847) (lf 16040943847)) (node (lf 5100470283) (lf 828753601639006240) (lf 5100470283) (lf 5100470283))) (node (node (lf 15772000427) (lf 1035913683047907356) (lf 15772000427) (lf 15772000427)) (node (lf 52232775720983) (lf 6711476276) (lf 52232775720983) (lf 52232775720983)) (node (lf 16376496348) (lf 1144037459110953056) (lf 16376496348) (lf 16376496348)) (node (lf 1116992771199516683) (lf 972878685991010346) (lf 1116992771199516683) (lf 1116992771199516683))))) (node (node (node (node (lf 548875) (lf 139646433034251) (lf 1071965575314260038) (lf 548875)) (node (lf 130304007577741) (lf 8634112140179386712092) (lf 130304007577741) (lf 130304007577741)) (node (lf 53332287332377) (lf 1035944469373550644) (lf 53332287332377) (lf 53332287332377)) (node (lf 3318163) (lf 1103489670241091596) (lf 3318163) (lf 3318163))) (node (node (lf 663569) (lf 3489988632) (lf 663569) (lf 663569)) (node (lf 12886417590) (lf 123151745384488) (lf 12886417590) (lf 12886417590)) (node (lf 123710025179297) (lf 1116992771199893558) (lf 123710025179297) (lf 123710025179297)) (node (lf 3309875) (lf 7674611223571009454092) (lf 3309875) (lf 3309875))) (node (node (lf 120407060603027) (lf 6711509016) (lf 120407060603027) (lf 120407060603027)) (node (lf 97926090784102505085681668) (lf 8043600165833586163756) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61030076801099) (lf 116553870311496) (lf 61030076801099) (lf 61030076801099)) (node (lf 3375461) (lf 828752501456273430) (lf 3375461) (lf 3375461))) (node (node (lf 15235080355) (lf 85766739230748) (lf 15235080355) (lf 15235080355)) (node (lf 62128917192781) (lf 9150593961442522431532) (lf 62128917192781) (lf 62128917192781)) (node (lf 974899) (lf 128649974808652) (lf 974899) (lf 974899)) (node (lf 1035913683047514123) (lf 8781397866791225835556) (lf 1035913683047514123) (lf 1035913683047514123)))) (node (node (node (lf 565253) (lf 123151745466379) (lf 8781587035567761784900) (lf 565253)) (node (lf 7449600047) (lf 1144008871808172072) (lf 7449600047) (lf 7449600047)) (node (lf 1794139) (lf 1053962166686400564) (lf 1794139) (lf 1794139)) (node (lf 3260685) (lf 1103512761730449446) (lf 3260685) (lf 3260685))) (node (node (lf 12013723795) (lf 981879282806915096) (lf 12013723795) (lf 12013723795)) (node (lf 532509) (lf 6711590952) (lf 532509) (lf 532509)) (node (lf 15504007363) (lf 1144019866924679232) (lf 15504007363) (lf 15504007363)) (node (lf 3547567) (lf 6124994653782087483412) (lf 3547567) (lf 3547567))) (node (node (lf 86322065875085) (lf 136347495612440) (lf 86322065875085) (lf 86322065875085)) (node (lf 44535120453701) (lf 8633941012189639344172) (lf 44535120453701) (lf 44535120453701)) (node (lf 1071986469458493610) (lf 119852807929928) (lf 1071986469458493610) (lf 1071986469458493610)) (node (lf 3285391) (lf 1071957876451164182) (lf 3285391) (lf 3285391))) (node (node (lf 30239321546787) (lf 819740900799725596) (lf 30239321546787) (lf 30239321546787)) (node (lf 14295916739) (lf 100060658843700) (lf 14295916739) (lf 14295916739)) (node (lf 2040053) (lf 1035944469373681748) (lf 2040053) (lf 2040053)) (node (lf 954857684640038923) (lf 7674755351953225105444) (lf 954857684640038923) (lf 954857684640038923)))) (node (node (node (lf 1188972293469110276) (lf 1080987063388209163) (lf 1188972293469110276) (lf 1188972293469110276)) (node (lf 11289650596080848748562) (lf 100061329932328) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 990912328639266970) (lf 1144040757645852724) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3293463) (lf 828743704692031500) (lf 3293463) (lf 3293463))) (node (node (lf 117108525670533) (lf 131948911951896) (lf 117108525670533) (lf 117108525670533)) (node (lf 35738356162593) (lf 126450683117608) (lf 35738356162593) (lf 35738356162593)) (node (lf 127008828350631) (lf 9150539929242110165056) (lf 127008828350631) (lf 127008828350631)) (node (lf 3490125) (lf 828752501322055700) (lf 3490125) (lf 3490125))) (node (node (lf 2080595991) (lf 139646433263640) (lf 2080595991) (lf 2080595991)) (node (lf 1663051) (lf 981879282807177260) (lf 1663051) (lf 1663051)) (node (lf 110621361578709332567834670) (lf 1035951066443415624) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (node (lf 3187075) (lf 7453250302382673575962) (lf 3187075) (lf 3187075))) (node (node (lf 2751782949) (lf 85767007830044) (lf 2751782949) (lf 2751782949)) (node (lf 121510330785941) (lf 1008911876090232884) (lf 121510330785941) (lf 121510330785941)) (node (lf 17114783927) (lf 1144050653250650198) (lf 17114783927) (lf 17114783927)) (node (lf 6711312395) (lf 972878685722574886) (lf 6711312395) (lf 6711312395)))) (node (node (node (lf 10470137988) (lf 1144046255204073483) (lf 10470137988) (lf 10470137988)) (node (lf 101717107957911) (lf 1080969471201902632) (lf 101717107957911) (lf 101717107957911)) (node (lf 140202833862875) (lf 1080963973643829302) (lf 140202833862875) (lf 140202833862875)) (node (lf 3277089) (lf 7969669056758351577100) (lf 3277089) (lf 3277089))) (node (node (lf 1491095) (lf 1116998268757737496) (lf 1491095) (lf 1491095)) (node (lf 13356277955) (lf 94563100688428) (lf 13356277955) (lf 13356277955)) (node (lf 7584145449) (lf 8634085138372831739968) (lf 7584145449) (lf 7584145449)) (node (lf 3539287) (lf 7674728321559367811092) (lf 3539287) (lf 3539287))) (node (node (lf 123708011454621) (lf 1053928081825529884) (lf 123708011454621) (lf 123708011454621)) (node (lf 1495239061920104460) (lf 1008900880974135340) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1974385) (lf 1117024657037197384) (lf 1974385) (lf 1974385)) (node (lf 6711083019) (lf 936849888300892192) (lf 6711083019) (lf 6711083019))) (node (node (lf 26941055131685) (lf 8634031075386093895708) (lf 26941055131685) (lf 26941055131685)) (node (lf 103367511432038939215151126) (lf 136347495497780) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1720444884563640382) (lf 9372063005305799114848) (lf 1720444884563640382) (lf 1720444884563640382)) (node (lf 105558888153099) (lf 972878686393663536) (lf 105558888153099) (lf 105558888153099))))) (node (node (node (node (lf 9518817198302440800260) (lf 126450682920971) (lf 972891881070067792) (lf 9518817198302440800260)) (node (lf 1062946280693907596) (lf 864785690750451752) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 66526963769417) (lf 1144030862041055284) (lf 66526963769417) (lf 66526963769417)) (node (lf 3514795) (lf 134702523645972) (lf 3514795) (lf 3514795))) (node (node (lf 1204243) (lf 116553870016536) (lf 1204243) (lf 1204243)) (node (lf 136352328261814) (lf 136347495530536) (lf 136352328261814) (lf 136352328261814)) (node (lf 123709890896033) (lf 9371999931821271629878) (lf 123709890896033) (lf 123709890896033)) (node (lf 3506485) (lf 891813890684928012) (lf 3506485) (lf 3506485))) (node (node (lf 1286173) (lf 116554004594712) (lf 1286173) (lf 1286173)) (node (lf 116561454579844) (lf 8633895976193365557292) (lf 116561454579844) (lf 116561454579844)) (node (lf 1630363545429098538) (lf 126450682921032) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3506533) (lf 8191093041535610290198) (lf 3506533) (lf 3506533))) (node (node (lf 55528894275619) (lf 1008892084880834588) (lf 55528894275619) (lf 55528894275619)) (node (lf 12396716473473078755344) (lf 1080958476085919788) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 1666396739890462770) (lf 1144046255204073548) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 100059182333963) (lf 7969786163542802956324) (lf 100059182333963) (lf 100059182333963)))) (node (node (node (lf 4630683653) (lf 136347495612427) (lf 8781650087062056714310) (lf 4630683653)) (node (lf 91882494582086001678942224) (lf 5100699688) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1558297154224275482) (lf 1035951066443415604) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3211535) (lf 134704134553680) (lf 3211535) (lf 3211535))) (node (node (lf 7748434236364146507923) (lf 1116987273641295896) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564735) (lf 1008926169741606952) (lf 1564735) (lf 1564735)) (node (lf 6778806309) (lf 1008911876090331200) (lf 6778806309) (lf 6778806309)) (node (lf 3227975) (lf 7969669061156398088212) (lf 3227975) (lf 3227975))) (node (node (lf 121506840682645) (lf 1053962166686400536) (lf 121506840682645) (lf 121506840682645)) (node (lf 5436416071) (lf 94563100852268) (lf 5436416071) (lf 5436416071)) (node (lf 15906726061) (lf 128649974693960) (lf 15906726061) (lf 15906726061)) (node (lf 3506545) (lf 7969876227838769135638) (lf 3506545) (lf 3506545))) (node (node (lf 10847144907794660253730) (lf 864776895194464284) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 981901281160872082) (lf 1008906378532012084) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 8121147479) (lf 9372062998708729348180) (lf 8121147479) (lf 8121147479)) (node (lf 1035922479140667403) (lf 8191327236412815376420) (lf 1035922479140667403) (lf 1035922479140667403)))) (node (node (node (lf 1188989886728962064) (lf 128649974808587) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 1466515) (lf 1035927976698888232) (lf 1466515) (lf 1466515)) (node (lf 14832853149) (lf 1117024657037197364) (lf 14832853149) (lf 14832853149)) (node (lf 3162395) (lf 7453151215494289850380) (lf 3162395) (lf 3162395))) (node (node (lf 954848892909928580) (lf 954863182198259736) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115691389089) (lf 139646433263656) (lf 106115691389089) (lf 106115691389089)) (node (lf 1108016365720846534) (lf 105559827857472) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3244369) (lf 828753600833699860) (lf 3244369) (lf 3244369))) (node (node (lf 6375596055) (lf 774704900767809564) (lf 6375596055) (lf 6375596055)) (node (lf 12175328519691929477130) (lf 1116987273641558060) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 13503584176538450182190) (lf 126450683117640) (lf 13503584176538450182190) (lf 13503584176538450182190)) (node (lf 3383707) (lf 936849887898239002) (lf 3383707) (lf 3383707))) (node (node (lf 3288670245) (lf 1008892084880998428) (lf 3288670245) (lf 3288670245)) (node (lf 119311307415701) (lf 1080969471201902644) (lf 119311307415701) (lf 119311307415701)) (node (lf 136905775325369) (lf 1053962166686482522) (lf 136905775325369) (lf 136905775325369)) (node (lf 136347495333899) (lf 7969849215037097885734) (lf 136347495333899) (lf 136347495333899)))) (node (node (node (lf 253969) (lf 864776894657298456) (lf 253969) (lf 253969)) (node (lf 135802102669479) (lf 116553870278696) (lf 135802102669479) (lf 135802102669479)) (node (lf 1843297) (lf 1080963973643862070) (lf 1843297) (lf 1843297)) (node (lf 3309863) (lf 6272613637970259607564) (lf 3309863) (lf 3309863))) (node (node (lf 48930482233367) (lf 5771952152) (lf 48930482233367) (lf 48930482233367)) (node (lf 14161600707) (lf 1008900880973856812) (lf 14161600707) (lf 14161600707)) (node (lf 8121098341) (lf 1035933474257403968) (lf 8121098341) (lf 8121098341)) (node (lf 3359067) (lf 7969885233938512265236) (lf 3359067) (lf 3359067))) (node (node (lf 123158188531868) (lf 7084324429206577840156) (lf 123158188531868) (lf 123158188531868)) (node (lf 1712327) (lf 1116987273641639980) (lf 1712327) (lf 1712327)) (node (lf 1657386792661942320) (lf 1117009263874179148) (lf 1657386792661942320) (lf 1657386792661942320)) (node (lf 85764591550475) (lf 7305793446681575456800) (lf 85764591550475) (lf 85764591550475))) (node (node (lf 3020251149) (lf 1008892084881113116) (lf 3020251149) (lf 3020251149)) (node (lf 53332287348821) (lf 119852807847988) (lf 53332287348821) (lf 53332287348821)) (node (lf 140204243271902) (lf 1144040757645852772) (lf 140204243271902) (lf 140204243271902)) (node (lf 1035933474257109003) (lf 8191327243009885143088) (lf 1035933474257109003) (lf 1035933474257109003))))) (node (node (node (node (lf 1335443) (lf 139646433067019) (lf 7305793463174249873470) (lf 1335443)) (node (lf 3288719399) (lf 94563771711528) (lf 3288719399) (lf 3288719399)) (node (lf 103971162662587912732344344) (lf 126450683002932) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3211529) (lf 1103472079396962336) (lf 3211529) (lf 3211529))) (node (node (lf 5570207763) (lf 131948911853592) (lf 5570207763) (lf 5570207763)) (node (lf 12819194011) (lf 1008922871206674472) (lf 12819194011) (lf 12819194011)) (node (lf 1013431976714698912) (lf 105558888218688) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3424567) (lf 7969849200743446724620) (lf 3424567) (lf 3424567))) (node (node (lf 1946378253) (lf 1035944469373550616) (lf 1946378253) (lf 1946378253)) (node (lf 56630687899719) (lf 864785691287486508) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407546245323) (lf 139646433067080) (lf 131407546245323) (lf 131407546245323)) (node (lf 3391851) (lf 6494019608349008805910) (lf 3391851) (lf 3391851))) (node (node (lf 55528894341157) (lf 1080949679992504348) (lf 55528894341157) (lf 55528894341157)) (node (lf 1728595) (lf 9150620983040286703660) (lf 1728595) (lf 1728595)) (node (lf 2007219) (lf 116554944135252) (lf 2007219) (lf 2007219)) (node (lf 6711214091) (lf 1071957877390688292) (lf 6711214091) (lf 6711214091)))) (node (node (node (lf 13221601413) (lf 1035947767908483083) (lf 13221601413) (lf 13221601413)) (node (lf 12886352044) (lf 123151745187880) (lf 12886352044) (lf 12886352044)) (node (lf 122610379350171) (lf 1144037459110920244) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326223) (lf 1103512763877933126) (lf 3326223) (lf 3326223))) (node (node (lf 29139004497941) (lf 4832264216) (lf 29139004497941) (lf 29139004497941)) (node (lf 96114251527134608588390430) (lf 1080983764853276712) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 6913024039) (lf 1080969471202000960) (lf 6913024039) (lf 6913024039)) (node (lf 3162443) (lf 828750302298767380) (lf 3162443) (lf 3162443))) (node (node (lf 990879889489084564) (lf 1035951066443415576) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 5436416069) (lf 1008900880974020652) (lf 5436416069) (lf 5436416069)) (node (lf 62129856929895) (lf 1008926169741606984) (lf 62129856929895) (lf 62129856929895)) (node (lf 3506547) (lf 8191264178321450680342) (lf 3506547) (lf 3506547))) (node (node (lf 127005875298467) (lf 8043645193033766928412) (lf 127005875298467) (lf 127005875298467)) (node (lf 1531272257522516036) (lf 1080963973643681844) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 8523800631) (lf 1080987063388209238) (lf 8523800631) (lf 8523800631)) (node (lf 1144008871808172043) (lf 7305703377987562766374) (lf 1144008871808172043) (lf 1144008871808172043)))) (node (node (node (lf 614411) (lf 1053968763756265483) (lf 614411) (lf 614411)) (node (lf 1499191) (lf 105557948629032) (lf 1499191) (lf 1499191)) (node (lf 1008927827197329564) (lf 864791190724673590) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3293467) (lf 8781316788803793485836) (lf 3293467) (lf 3293467))) (node (node (lf 47832447000599) (lf 105557948629016) (lf 47832447000599) (lf 47832447000599)) (node (lf 106115624272032) (lf 1080992560946429992) (lf 106115624272032) (lf 106115624272032)) (node (lf 1108016365720617126) (lf 1144019866924793920) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3424597) (lf 7231916391796985692180) (lf 3424597) (lf 3424597))) (node (node (lf 35736342732825) (lf 85766739132444) (lf 35736342732825) (lf 35736342732825)) (node (lf 128657491845314) (lf 8265096202707324796972) (lf 128657491845314) (lf 128657491845314)) (node (lf 140203907735783) (lf 139646433263688) (lf 140203907735783) (lf 140203907735783)) (node (lf 3506559) (lf 7010501426313609642016) (lf 3506559) (lf 3506559))) (node (node (lf 10994466657705893576714) (lf 1080949679992668188) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 9002984002601856041108) (lf 116553870278708) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1121531563521802424) (lf 9150666044325327929434) (lf 1121531563521802424) (lf 1121531563521802424)) (node (lf 981884780365135883) (lf 7969930279830390702118) (lf 981884780365135883) (lf 981884780365135883)))) (node (node (node (lf 385055) (lf 1008892084880637976) (lf 385055) (lf 385055)) (node (lf 135802505322647) (lf 126450682888232) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332287299617) (lf 8634031089679745056822) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244331) (lf 6125057699778824273932) (lf 3244331) (lf 3244331))) (node (node (lf 5972959257) (lf 126450682888216) (lf 5972959257) (lf 5972959257)) (node (lf 8338874188302428700867) (lf 1080958476085526572) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8120999977) (lf 1144019866924908608) (lf 8120999977) (lf 8120999977)) (node (lf 3490139) (lf 6051252714582900473878) (lf 3490139) (lf 3490139))) (node (node (lf 2886000675) (lf 774704903586414620) (lf 2886000675) (lf 2886000675)) (node (lf 1827019) (lf 8486484153190006341676) (lf 1827019) (lf 1827019)) (node (lf 132507057660081) (lf 139646433149004) (lf 132507057660081) (lf 132507057660081)) (node (lf 864776894657298443) (lf 7969930276531855818784) (lf 864776894657298443) (lf 864776894657298443))) (node (node (lf 97318390292645) (lf 1008892085149630492) (lf 97318390292645) (lf 97318390292645)) (node (lf 53332287348809) (lf 128649974612020) (lf 53332287348809) (lf 53332287348809)) (node (lf 1148553160883421374) (lf 1144050653250650212) (lf 1148553160883421374) (lf 1148553160883421374)) (node (lf 1144019866924613643) (lf 999903583229689918) (lf 1144019866924613643) (lf 1144019866924613643)))))) (node (node (node (node (node (lf 548869) (lf 128649974579211) (lf 999906881764573252) (lf 548869)) (node (lf 130303739125901) (lf 1053928081826021404) (lf 130303739125901) (lf 130303739125901)) (node (lf 66526426882073) (lf 981901273039798324) (lf 66526426882073) (lf 66526426882073)) (node (lf 3252619) (lf 1103469879031496716) (lf 3252619) (lf 3252619))) (node (node (lf 5435957261) (lf 1116978477548142616) (lf 5435957261) (lf 5435957261)) (node (lf 9076653869361651826838) (lf 116553870311464) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1585320401054597152) (lf 1144014369366655030) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3244337) (lf 8191102043237306908684) (lf 3244337) (lf 3244337))) (node (node (lf 85232590831888008332066826) (lf 116553870311448) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 55531042054213) (lf 819749695282135084) (lf 55531042054213) (lf 55531042054213)) (node (lf 8120770601) (lf 9371999937318829768768) (lf 8120770601) (lf 8120770601)) (node (lf 3473761) (lf 6125057705276382412822) (lf 3473761) (lf 3473761))) (node (node (lf 15235063971) (lf 9371720694350722990108) (lf 15235063971) (lf 15235063971)) (node (lf 1712209) (lf 8486511174787770613804) (lf 1712209) (lf 1712209)) (node (lf 132506990543024) (lf 1117015860944044108) (lf 132506990543024) (lf 132506990543024)) (node (lf 981870486713761803) (lf 7305658340891777351716) (lf 981870486713761803) (lf 981870486713761803)))) (node (node (node (lf 106501) (lf 1053958868151468043) (lf 7674755369545411149892) (lf 106501)) (node (lf 7449468971) (lf 1053936877918584872) (lf 7449468971) (lf 7449468971)) (node (lf 16644776148) (lf 1008926169741606964) (lf 16644776148) (lf 16644776148)) (node (lf 3178765) (lf 1103512761596231716) (lf 3178765) (lf 3178765))) (node (node (lf 10403094675) (lf 94562832187416) (lf 10403094675) (lf 10403094675)) (node (lf 11946770586) (lf 1144030862041055272) (lf 11946770586) (lf 11946770586)) (node (lf 7181475939) (lf 1053947873035092032) (lf 7181475939) (lf 7181475939)) (node (lf 3309887) (lf 8781650055176219508748) (lf 3309887) (lf 3309887))) (node (node (lf 88521223397525) (lf 123151745466392) (lf 88521223397525) (lf 88521223397525)) (node (lf 1468229559387742274) (lf 8265006130714777223212) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 129207851638955) (lf 1080980466318344264) (lf 129207851638955) (lf 129207851638955)) (node (lf 3162479) (lf 936849887629803542) (lf 3162479) (lf 3162479))) (node (node (lf 94569074278532) (lf 7822239228152575868956) (lf 94569074278532) (lf 94569074278532)) (node (lf 6107619411) (lf 9372062976718496792620) (lf 6107619411) (lf 6107619411)) (node (lf 1859763) (lf 9150566961834990714964) (lf 1859763) (lf 1859763)) (node (lf 864785690750451723) (lf 8191237164420267802660) (lf 864785690750451723) (lf 864785690750451723)))) (node (node (node (lf 2751668229) (lf 123152013983755) (lf 2751668229) (lf 2751668229)) (node (lf 1466419) (lf 136347495333928) (lf 1466419) (lf 1466419)) (node (lf 999920078253867210) (lf 139646433263668) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3211543) (lf 6124985642184786214924) (lf 3211543) (lf 3211543))) (node (node (lf 83417800140907063963435012) (lf 6711312408) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 139650863194294) (lf 1053965465221333032) (lf 139650863194294) (lf 139650863194294)) (node (lf 56631493189671) (lf 954868680830386240) (lf 56631493189671) (lf 56631493189671)) (node (lf 3391821) (lf 6125057704176870785044) (lf 3391821) (lf 3391821))) (node (node (lf 2214846487) (lf 128649974808600) (lf 2214846487) (lf 2214846487)) (node (lf 5973352521) (lf 1116987273641525292) (lf 5973352521) (lf 5973352521)) (node (lf 69826438324327) (lf 1117012562409111624) (lf 69826438324327) (lf 69826438324327)) (node (lf 3449251) (lf 7453205266386399789082) (lf 3449251) (lf 3449251))) (node (node (lf 126456052375714) (lf 8855301932278463594524) (lf 126456052375714) (lf 126456052375714)) (node (lf 121510599237843) (lf 954868679756480564) (lf 121510599237843) (lf 121510599237843)) (node (lf 16712130791) (lf 139646433263702) (lf 16712130791) (lf 16712130791)) (node (lf 116553870114827) (lf 891813892429758502) (lf 116553870114827) (lf 116553870114827)))) (node (node (node (lf 81000834017446539126980612) (lf 1117021358502264843) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11437512780695877238806) (lf 1008911876090232872) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 69825498701855) (lf 100062269603894) (lf 69825498701855) (lf 69825498701855)) (node (lf 3178785) (lf 7231799293808627335180) (lf 3178785) (lf 3178785))) (node (node (lf 12215050386) (lf 105559827677208) (lf 12215050386) (lf 12215050386)) (node (lf 5033730115) (lf 819749693805723692) (lf 5033730115) (lf 5033730115)) (node (lf 6913040425) (lf 9150566950839874437184) (lf 6913040425) (lf 6913040425)) (node (lf 3408215) (lf 936849887495585812) (lf 3408215) (lf 3408215))) (node (node (lf 87045020344130017658339344) (lf 1008892084880736284) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1495239061920104516) (lf 9150539918246993887276) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 17114718443) (lf 1080992560946430024) (lf 17114718443) (lf 17114718443)) (node (lf 116553869885451) (lf 7969741125347505913888) (lf 116553869885451) (lf 116553869885451))) (node (node (lf 15771984035) (lf 1080949679992700956) (lf 15771984035) (lf 15771984035)) (node (lf 48934106488855) (lf 126450682888244) (lf 48934106488855) (lf 48934106488855)) (node (lf 2089087) (lf 8855473106447699329120) (lf 2089087) (lf 2089087)) (node (lf 105557948629003) (lf 7453367404769078444074) (lf 105557948629003) (lf 105557948629003))))) (node (node (node (node (lf 286739) (lf 119852807847947) (lf 936859785516154954) (lf 286739)) (node (lf 130303739076749) (lf 9150638988642703196188) (lf 130303739076749) (lf 130303739076749)) (node (lf 66526426865737) (lf 1053958868151468084) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326211) (lf 1103492968776024076) (lf 3326211) (lf 3326211))) (node (node (lf 3288604689) (lf 105557411561496) (lf 3288604689) (lf 3288604689)) (node (lf 136352328261814) (lf 6711509032) (lf 136352328261814) (lf 136352328261814)) (node (lf 123710025113761) (lf 1144014369366769718) (lf 123710025113761) (lf 123710025113761)) (node (lf 3391797) (lf 8191120057635816423436) (lf 3391797) (lf 3391797))) (node (node (lf 14698127515) (lf 126450682920984) (lf 14698127515) (lf 14698127515)) (node (lf 14228693186) (lf 8264961094718503436332) (lf 14228693186) (lf 14228693186)) (node (lf 61030076604459) (lf 5771984968) (lf 61030076604459) (lf 61030076604459)) (node (lf 3391845) (lf 7231862349700968775702) (lf 3391845) (lf 3391845))) (node (node (lf 12013887651) (lf 85767007666204) (lf 12013887651) (lf 12013887651)) (node (lf 62128917192777) (lf 9371954890327439704108) (lf 62128917192777) (lf 62128917192777)) (node (lf 811091) (lf 136347495727180) (lf 811091) (lf 811091)) (node (lf 1053928081825431563) (lf 7231889378995314442276) (lf 1053928081825431563) (lf 1053928081825431563)))) (node (node (node (lf 1409392645) (lf 126450683002891) (lf 7969930297422576746566) (lf 1409392645)) (node (lf 1450033) (lf 100059182432296) (lf 1450033) (lf 1450033)) (node (lf 52232909840411) (lf 1117012562409111604) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293453) (lf 134703329247300) (lf 3293453) (lf 3293453))) (node (node (lf 14161207443) (lf 94564711235608) (lf 14161207443) (lf 14161207443)) (node (lf 434221) (lf 126450683002920) (lf 434221) (lf 434221)) (node (lf 15504007331) (lf 954868679756578880) (lf 15504007331) (lf 15504007331)) (node (lf 3195205) (lf 828744804740546580) (lf 3195205) (lf 3195205))) (node (node (lf 121506572230805) (lf 139646433148952) (lf 121506572230805) (lf 121506572230805)) (node (lf 48933166964805) (lf 8855301941074556616748) (lf 48933166964805) (lf 48933166964805)) (node (lf 1062978719843958954) (lf 123151745466440) (lf 1062978719843958954) (lf 1062978719843958954)) (node (lf 3309935) (lf 7969849206241004863510) (lf 3309935) (lf 3309935))) (node (node (lf 56627600613411) (lf 8486322014807327686684) (lf 56627600613411) (lf 56627600613411)) (node (lf 14295916691) (lf 954863182198259764) (lf 14295916691) (lf 14295916691)) (node (lf 2007253) (lf 1117009263874310228) (lf 2007253) (lf 2007253)) (node (lf 981879282806915083) (lf 8191264186018032074788) (lf 981879282806915083) (lf 981879282806915083)))) (node (node (node (lf 1188989885655154692) (lf 1117015860944044043) (lf 1188989885655154692) (lf 1188989885655154692)) (node (lf 1499315) (lf 981884780365135912) (lf 1499315) (lf 1499315)) (node (lf 999919527894007962) (lf 1080992560946430004) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3326231) (lf 7010429357724455305228) (lf 3326231) (lf 3326231))) (node (node (lf 85771907383428) (lf 136347495333912) (lf 85771907383428) (lf 85771907383428)) (node (lf 4362477601) (lf 128649974808616) (lf 4362477601) (lf 4362477601)) (node (lf 135805726941351) (lf 9371900858127027437632) (lf 135805726941351) (lf 135805726941351)) (node (lf 3539277) (lf 7231862348601457147924) (lf 3539277) (lf 3539277))) (node (node (lf 4228112411) (lf 1117021358502264856) (lf 4228112411) (lf 4228112411)) (node (lf 58829979623499) (lf 1008900880974053420) (lf 58829979623499) (lf 58829979623499)) (node (lf 13503521126143666995246) (lf 1080987063388209224) (lf 13503521126143666995246) (lf 13503521126143666995246)) (node (lf 3219847) (lf 7453277323980437848090) (lf 3219847) (lf 3219847))) (node (node (lf 3288670247) (lf 954848888547246108) (lf 3288670247) (lf 3288670247)) (node (lf 117112149942421) (lf 105559827677236) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577781943) (lf 1008926170010091610) (lf 16577781943) (lf 16577781943)) (node (lf 126450682724363) (lf 999900283486847014) (lf 126450682724363) (lf 126450682724363)))) (node (node (node (lf 11543879812) (lf 1144050653250650123) (lf 11543879812) (lf 11543879812)) (node (lf 105015777091751) (lf 1116998268757737512) (lf 105015777091751) (lf 105015777091751)) (node (lf 17114603743) (lf 1116992771199664182) (lf 17114603743) (lf 17114603743)) (node (lf 3162407) (lf 6272586616372495335436) (lf 3162407) (lf 3162407))) (node (node (lf 12215050386) (lf 1144019866924613656) (lf 12215050386) (lf 12215050386)) (node (lf 13624713411) (lf 954857684640104492) (lf 13624713411) (lf 13624713411)) (node (lf 8121016393) (lf 8855446067257749012544) (lf 8121016393) (lf 8121016393)) (node (lf 3178841) (lf 7969876226739257507860) (lf 3178841) (lf 3178841))) (node (node (lf 12886220956) (lf 1080949679992406044) (lf 12886220956) (lf 12886220956)) (node (lf 1495237412451287052) (lf 94564711579692) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 7584211025) (lf 1144046255204073544) (lf 7584211025) (lf 7584211025)) (node (lf 126450682494987) (lf 972878685319921696) (lf 126450682494987) (lf 126450682494987))) (node (node (lf 26941055131661) (lf 8855392004271011168284) (lf 26941055131661) (lf 26941055131661)) (node (lf 103367511405016791359471638) (lf 139646433034292) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1720444884563509310) (lf 1053968763756265572) (lf 1720444884563509310) (lf 1720444884563509310)) (node (lf 981890277923356683) (lf 1071957878195994672) (lf 981890277923356683) (lf 981890277923356683))))) (node (node (node (node (lf 1204357) (lf 128649974611979) (lf 999913478834339920) (lf 1204357)) (node (lf 1062944631225090188) (lf 94562832187432) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53332287234073) (lf 119852807929908) (lf 53332287234073) (lf 53332287234073)) (node (lf 3547567) (lf 1103489670777962516) (lf 3547567) (lf 3547567))) (node (node (lf 1543675923) (lf 119852807553048) (lf 1543675923) (lf 1543675923)) (node (lf 16644571321) (lf 139646433067048) (lf 16644571321) (lf 16644571321)) (node (lf 123709622460577) (lf 9372062982216054931510) (lf 123709622460577) (lf 123709622460577)) (node (lf 3522869) (lf 909828289194442764) (lf 3522869) (lf 3522869))) (node (node (lf 18143888236565) (lf 981901273039798296) (lf 18143888236565) (lf 18143888236565)) (node (lf 116561454579844) (lf 8855256905078282829868) (lf 116561454579844) (lf 116561454579844)) (node (lf 1630363545428901930) (lf 128649974612040) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3539301) (lf 6494001593950499291158) (lf 3539301) (lf 3539301))) (node (node (lf 29140078370853) (lf 85768618278940) (lf 29140078370853) (lf 29140078370853)) (node (lf 12396716473473078722576) (lf 1116987273641754668) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 2023669) (lf 1144050653250650188) (lf 2023669) (lf 2023669)) (node (lf 5100601355) (lf 882806693040783396) (lf 5100601355) (lf 5100601355)))) (node (node (node (lf 4630814725) (lf 139646433148939) (lf 8781623070961850581072) (lf 4630814725)) (node (lf 91882494649641645491159056) (lf 116553870114856) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1558297154224209946) (lf 1053965465221333044) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3244303) (lf 134704671424600) (lf 3244303) (lf 3244303))) (node (node (lf 1220629) (lf 1144008871808172056) (lf 1220629) (lf 1220629)) (node (lf 69823350956087) (lf 119853479051304) (lf 69823350956087) (lf 69823350956087)) (node (lf 6778560549) (lf 105559827775552) (lf 6778560549) (lf 6778560549)) (node (lf 3260743) (lf 8191029990041315360788) (lf 3260743) (lf 3260743))) (node (node (lf 121506840682637) (lf 1117012562409111576) (lf 121506840682637) (lf 121506840682637)) (node (lf 5436416071) (lf 954857684640268332) (lf 5436416071) (lf 5436416071)) (node (lf 16175177901) (lf 131948912230472) (lf 16175177901) (lf 16175177901)) (node (lf 3359091) (lf 7969885235038023893014) (lf 3359091) (lf 3359091))) (node (node (lf 10847144912192706764834) (lf 864776895462899740) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 1744981) (lf 100062269456436) (lf 1744981) (lf 1744981)) (node (lf 8121147447) (lf 119853479051350) (lf 8121147447) (lf 8121147447)) (node (lf 1053936877918584843) (lf 8781650068370359042084) (lf 1053936877918584843) (lf 1053936877918584843)))) (node (node (node (lf 106507) (lf 131948912345099) (lf 106507) (lf 106507)) (node (lf 3557187621) (lf 1053942375476805672) (lf 3557187621) (lf 3557187621)) (node (lf 15101305045) (lf 1144050653250650164) (lf 15101305045) (lf 15101305045)) (node (lf 3195163) (lf 7674512144379207122956) (lf 3195163) (lf 3195163))) (node (node (lf 116558702747780) (lf 981884780365135896) (lf 116558702747780) (lf 116558702747780)) (node (lf 106115691323553) (lf 1080990361923141672) (lf 106115691323553) (lf 106115691323553)) (node (lf 1108016365720846502) (lf 1053947873035206720) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3342673) (lf 7969741118750436147220) (lf 3342673) (lf 3342673))) (node (node (lf 6375858207) (lf 85765396955164) (lf 6375858207) (lf 6375858207)) (node (lf 12175328519691862294538) (lf 1144008871808434220) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 132507192090855) (lf 128649974808648) (lf 132507192090855) (lf 132507192090855)) (node (lf 3408255) (lf 972878684917268506) (lf 3408255) (lf 3408255))) (node (node (lf 335909) (lf 85768618442780) (lf 335909) (lf 335909)) (node (lf 121510330671253) (lf 1116998268757737524) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905708437720) (lf 1117012562409193562) (lf 136905708437720) (lf 136905708437720)) (node (lf 139646432870411) (lf 7674728331454972461094) (lf 139646432870411) (lf 139646432870411)))) (node (node (node (lf 385041) (lf 85766739034136) (lf 385041) (lf 385041)) (node (lf 105015642841239) (lf 5771952168) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332690018385) (lf 8043735279319965663286) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326247) (lf 7231844329804901122060) (lf 3326247) (lf 3326247))) (node (node (lf 5972893719) (lf 119852807815192) (lf 5972893719) (lf 5972893719)) (node (lf 15235342531) (lf 94564711301164) (lf 15235342531) (lf 15235342531)) (node (lf 7584129097) (lf 1053947873035321408) (lf 7584129097) (lf 7584129097)) (node (lf 3391835) (lf 7674755343157132083220) (lf 3391835) (lf 3391835))) (node (node (lf 1335331) (lf 774704902646890524) (lf 1335331) (lf 1335331)) (node (lf 1827025) (lf 1144008871808516140) (lf 1827025) (lf 1827025)) (node (lf 132507192107217) (lf 1144030862041055308) (lf 132507192107217) (lf 132507192107217)) (node (lf 774704900767711243) (lf 7674728328156437577760) (lf 774704900767711243) (lf 774704900767711243))) (node (node (lf 26941055082509) (lf 85768618557468) (lf 26941055082509) (lf 26941055082509)) (node (lf 48934106603593) (lf 123151745384500) (lf 48934106603593) (lf 48934106603593)) (node (lf 140204243271870) (lf 1117021358502264932) (lf 140204243271870) (lf 140204243271870)) (node (lf 1053947873035026443) (lf 882809992917844030) (lf 1053947873035026443) (lf 1053947873035026443))))) (node (node (node (node (lf 1597587) (lf 116554004594699) (lf 7674728344649111994430) (lf 1597587)) (node (lf 4228259887) (lf 981879282806915112) (lf 4228259887) (lf 4228259887)) (node (lf 103972048137830297584074776) (lf 128649974693940) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3227913) (lf 134702523744288) (lf 3227913) (lf 3227913))) (node (node (lf 1812127763) (lf 136347495235608) (lf 1812127763) (lf 1812127763)) (node (lf 12013887643) (lf 116554944118824) (lf 12013887643) (lf 12013887643)) (node (lf 1013431976446263456) (lf 981890277923422272) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3506487) (lf 8191246158425383026700) (lf 3506487) (lf 3506487))) (node (node (lf 18143888187405) (lf 1053958868151468056) (lf 18143888187405) (lf 18143888187405)) (node (lf 56630687883331) (lf 864785691555921964) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407546245291) (lf 116554004594760) (lf 131407546245291) (lf 131407546245291)) (node (lf 3441003) (lf 7969759134248457289750) (lf 3441003) (lf 3441003))) (node (node (lf 55528894275589) (lf 1116978477548339228) (lf 55528894275589) (lf 55528894275589)) (node (lf 5839167571) (lf 9371981911925203976236) (lf 5839167571) (lf 5839167571)) (node (lf 2023651) (lf 1053958868151484500) (lf 2023651) (lf 2023651)) (node (lf 136347495235595) (lf 7674701308757696561188) (lf 136347495235595) (lf 136347495235595)))) (node (node (node (lf 11074183301) (lf 1053962166686400523) (lf 11074183301) (lf 11074183301)) (node (lf 16107577516) (lf 6711312424) (lf 16107577516) (lf 16107577516)) (node (lf 121510733373595) (lf 126450683117620) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195157) (lf 5534689831825006821388) (lf 3195157) (lf 3195157))) (node (node (lf 46731190542357) (lf 5100699672) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953575607) (lf 1117012562409111592) (lf 12953575607) (lf 12953575607)) (node (lf 7449927751) (lf 1116998268757835840) (lf 7449927751) (lf 7449927751)) (node (lf 3195211) (lf 7231844334202947633172) (lf 3195211) (lf 3195211))) (node (node (lf 990879889489084556) (lf 1080987063388209176) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 5973286981) (lf 94564711465004) (lf 5973286981) (lf 5973286981)) (node (lf 69826572574827) (lf 119853479051336) (lf 69826572574827) (lf 69826572574827)) (node (lf 3252619) (lf 7969930271034297679894) (lf 3252619) (lf 3252619))) (node (node (lf 12215181474) (lf 8265006121918684200988) (lf 12215181474) (lf 12215181474)) (node (lf 1531272257522515988) (lf 1116992771199516724) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 7986798679) (lf 1117015860944044118) (lf 7986798679) (lf 7986798679)) (node (lf 100059182432267) (lf 7969786164642314584102) (lf 100059182432267) (lf 100059182432267)))) (node (node (node (lf 1155085) (lf 1080990361923141643) (lf 1155085) (lf 1155085)) (node (lf 34638307581975) (lf 105558217064488) (lf 34638307581975) (lf 34638307581975)) (node (lf 1826911) (lf 9150449851752004452406) (lf 1826911) (lf 1826911)) (node (lf 3326235) (lf 5903633720499123699724) (lf 3326235) (lf 3326235))) (node (node (lf 47832446984211) (lf 105558217064472) (lf 47832446984211) (lf 47832446984211)) (node (lf 106115624206496) (lf 1117021358502264872) (lf 106115624206496) (lf 106115624206496)) (node (lf 9076870067985174806694) (lf 981890278594658368) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3473749) (lf 7969786154746709934100) (lf 3473749) (lf 3473749))) (node (node (lf 53328528777241) (lf 85767007567900) (lf 53328528777241) (lf 53328528777241)) (node (lf 44535388921925) (lf 954857685714108460) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175194343) (lf 1053968763756265544) (lf 16175194343) (lf 16175194343)) (node (lf 85763786211339) (lf 7969732118148251156512) (lf 85763786211339) (lf 85763786211339))) (node (node (lf 90068884478223274941366282) (lf 1116978477548503068) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 9003002017000365523092) (lf 5771952180) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905573990584) (lf 9372063002007264231514) (lf 136905573990584) (lf 136905573990584)) (node (lf 1008906378532012043) (lf 8191327237512327004198) (lf 1008906378532012043) (lf 1008906378532012043)))) (node (node (node (lf 1215997190170869770) (lf 85768618082328) (lf 1215997190170869770) (lf 1215997190170869770)) (node (lf 7010591510958326464662) (lf 128649974579240) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1585320401457315920) (lf 9150539923744552026166) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3309867) (lf 7231862344203410636812) (lf 3309867) (lf 3309867))) (node (node (lf 10330573015638421454868) (lf 128649974579224) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1613893) (lf 1116987273641361452) (lf 1613893) (lf 1613893)) (node (lf 6778593321) (lf 8634112159970596012096) (lf 6778593321) (lf 6778593321)) (node (lf 3318163) (lf 6125039690877872898070) (lf 3318163) (lf 3318163))) (node (node (lf 6644097059) (lf 774704904525938716) (lf 6644097059) (lf 6644097059)) (node (lf 1958091) (lf 8634058105779951190060) (lf 1958091) (lf 1958091)) (node (lf 132507124990160) (lf 119853479051340) (lf 132507124990160) (lf 132507124990160)) (node (lf 85766739034123) (lf 8191291205416773091360) (lf 85766739034123) (lf 85766739034123))) (node (node (lf 97318390292621) (lf 8486511165991677591580) (lf 97318390292621) (lf 97318390292621)) (node (lf 66526963769431) (lf 131948912148532) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162371) (lf 9150666050922397696102) (lf 3162371) (lf 3162371)) (node (lf 116553870278667) (lf 891820490707484740) (lf 116553870278667) (lf 116553870278667)))))) (node (node (node (node (node (lf 155659) (lf 131948912115723) (lf 1071964475802632260) (lf 155659)) (node (lf 97318390243469) (lf 1080949679992897564) (lf 97318390243469) (lf 97318390243469)) (node (lf 53332287332425) (lf 1008922871206674484) (lf 53332287332425) (lf 53332287332425)) (node (lf 3260675) (lf 1103472078054785036) (lf 3260675) (lf 3260675))) (node (node (lf 270353) (lf 1144000075715018776) (lf 270353) (lf 270353)) (node (lf 9076653868811560468630) (lf 5771984936) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123710025212065) (lf 981884781036519478) (lf 123710025212065) (lf 123710025212065)) (node (lf 3309873) (lf 7010528436916257636364) (lf 3309873) (lf 3309873))) (node (node (lf 10404368998033136959498) (lf 119852807847960) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 55531042086981) (lf 7822239236948668891180) (lf 55531042086981) (lf 55531042086981)) (node (lf 13282196226605658472488) (lf 9372026958916594040896) (lf 13282196226605658472488) (lf 13282196226605658472488)) (node (lf 3490145) (lf 6272631657866327261206) (lf 3490145) (lf 3490145))) (node (node (lf 11476983971) (lf 819740897712701468) (lf 11476983971) (lf 11476983971)) (node (lf 53331750395977) (lf 8634085127377715462188) (lf 53331750395977) (lf 53331750395977)) (node (lf 974947) (lf 1144037459110920268) (lf 974947) (lf 974947)) (node (lf 1008892084880637963) (lf 7969741127546529169444) (lf 1008892084880637963) (lf 1008892084880637963)))) (node (node (node (lf 172037) (lf 1117009263874179083) (lf 7969930296323065118788) (lf 172037)) (node (lf 4228243495) (lf 1080958476085461032) (lf 4228243495) (lf 4228243495)) (node (lf 16644833497) (lf 119853479051316) (lf 16644833497) (lf 16644833497)) (node (lf 3195149) (lf 134702523793446) (lf 3195149) (lf 3195149))) (node (node (lf 14161191059) (lf 94563100622872) (lf 14161191059) (lf 14161191059)) (node (lf 532533) (lf 119852807929896) (lf 532533) (lf 532533)) (node (lf 7181492323) (lf 1080969471201968192) (lf 7181492323) (lf 7181492323)) (node (lf 3350935) (lf 5903633724897170210836) (lf 3350935) (lf 3350935))) (node (node (lf 88521223397517) (lf 6711590936) (lf 88521223397517) (lf 88521223397517)) (node (lf 15503777987) (lf 864785693166534700) (lf 15503777987) (lf 15503777987)) (node (lf 1071986469458690250) (lf 1117009263874179144) (lf 1071986469458690250) (lf 1071986469458690250)) (node (lf 3244399) (lf 972878684648833046) (lf 3244399) (lf 3244399))) (node (node (lf 11544076420) (lf 819740899860201500) (lf 11544076420) (lf 11544076420)) (node (lf 5839151123) (lf 864791188308672564) (lf 5839151123) (lf 5839151123)) (node (lf 1728691) (lf 1008922871475208276) (lf 1728691) (lf 1728691)) (node (lf 94562832187403) (lf 8781532974780047196196) (lf 94562832187403) (lf 94562832187403)))) (node (node (node (lf 4899151889) (lf 1035951066443415563) (lf 4899151889) (lf 4899151889)) (node (lf 3691421747) (lf 139646432870440) (lf 3691421747) (lf 3691421747)) (node (lf 999920078253867162) (lf 1053968763756265524) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3227927) (lf 6272559594774731063308) (lf 3227927) (lf 3227927))) (node (node (lf 83418980732527781374738436) (lf 126450682724376) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1581121) (lf 1080987063388209192) (lf 1581121) (lf 1581121)) (node (lf 61029808136231) (lf 8634031095177303195712) (lf 61029808136231) (lf 61029808136231)) (node (lf 3440973) (lf 6272631656766815633428) (lf 3440973) (lf 3440973))) (node (node (lf 4228128799) (lf 131948912345112) (lf 4228128799) (lf 4228128799)) (node (lf 663625) (lf 1144008871808401452) (lf 663625) (lf 663625)) (node (lf 61030076833839) (lf 1144034160575987784) (lf 61030076833839) (lf 61030076833839)) (node (lf 3506553) (lf 7674566195271317061658) (lf 3506553) (lf 3506553))) (node (node (lf 26940786663461) (lf 9150449837458353291292) (lf 26940786663461) (lf 26940786663461)) (node (lf 119311307530437) (lf 105558888153140) (lf 119311307530437) (lf 119311307530437)) (node (lf 16712130743) (lf 1117021358502264918) (lf 16712130743) (lf 16712130743)) (node (lf 5771788299) (lf 909828290939273254) (lf 5771788299) (lf 5771788299)))) (node (node (node (lf 95118293049477) (lf 1144042956669141003) (lf 95118293049477) (lf 95118293049477)) (node (lf 11437512784544503480342) (lf 105559827677224) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 69825364451415) (lf 1035927976699035702) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211553) (lf 7453160222693544607756) (lf 3211553) (lf 3211553))) (node (node (lf 1237138) (lf 1035933474257109016) (lf 1237138) (lf 1237138)) (node (lf 5033746499) (lf 864785690750517292) (lf 5033746499) (lf 5033746499)) (node (lf 8121098343) (lf 1008911876358930496) (lf 8121098343) (lf 8121098343)) (node (lf 3424599) (lf 999900282278887444) (lf 3424599) (lf 3424599))) (node (node (lf 87046200935750735069642768) (lf 85768618180636) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12248998395249496195084) (lf 9371900847131911159852) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 17114718439) (lf 1117021358502264904) (lf 17114718439) (lf 17114718439)) (node (lf 119852807421963) (lf 855785095008075808) (lf 119852807421963) (lf 119852807421963))) (node (node (lf 128654404575394) (lf 954848889621086236) (lf 128654404575394) (lf 128654404575394)) (node (lf 52232641372183) (lf 128649974579252) (lf 52232641372183) (lf 52232641372183)) (node (lf 69826438225983) (lf 9371981940512506298464) (lf 69826438225983) (lf 69826438225983)) (node (lf 105558217064459) (lf 882806693846089776) (lf 105558217064459) (lf 105558217064459))))) (node (node (node (node (lf 548883) (lf 123151745384459) (lf 972888582535184458) (lf 548883)) (node (lf 792728653582860428) (lf 94561490010152) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 48933972287513) (lf 1080980466318344244) (lf 48933972287513) (lf 48933972287513)) (node (lf 3350935) (lf 1103496267310956556) (lf 3350935) (lf 3350935))) (node (node (lf 5436088337) (lf 4832165912) (lf 5436088337) (lf 5436088337)) (node (lf 136352328261814) (lf 126450682921000) (lf 136352328261814) (lf 136352328261814)) (node (lf 123709890961617) (lf 8855473083357955145782) (lf 123709890961617) (lf 123709890961617)) (node (lf 3424565) (lf 8781415867995595816972) (lf 3424565) (lf 3424565))) (node (node (lf 14698111123) (lf 131948912148504) (lf 14698111123) (lf 14698111123)) (node (lf 116561454579844) (lf 819749696892747820) (lf 116561454579844) (lf 116561454579844)) (node (lf 58830516477995) (lf 119852807848008) (lf 58830516477995) (lf 58830516477995)) (node (lf 3424613) (lf 7674584207470803320854) (lf 3424613) (lf 3424613))) (node (node (lf 15235113123) (lf 954848888547082268) (lf 15235113123) (lf 15235113123)) (node (lf 12396644407632368042000) (lf 1035922479141126188) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 811059) (lf 1080990361923141708) (lf 811059) (lf 811059)) (node (lf 1116978477548142603) (lf 828759099465662500) (lf 1116978477548142603) (lf 1116978477548142603)))) (node (node (node (lf 2483134469) (lf 128649974693899) (lf 8191291226307494019142) (lf 2483134469)) (node (lf 62125695672361) (lf 105557411659816) (lf 62125695672361) (lf 62125695672361)) (node (lf 50033349713947) (lf 1144034160575987764) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326221) (lf 134703463465030) (lf 3326221) (lf 3326221))) (node (node (lf 12013756563) (lf 1053936877918584856) (lf 12013756563) (lf 12013756563)) (node (lf 434205) (lf 128649974693928) (lf 434205) (lf 434205)) (node (lf 15772442819) (lf 105558888251456) (lf 15772442819) (lf 15772442819)) (node (lf 3162439) (lf 7231799298206673846292) (lf 3162439) (lf 3162439))) (node (node (lf 121506572230797) (lf 1008926169741606936) (lf 121506572230797) (lf 121506572230797)) (node (lf 4899528773) (lf 9150449846254446313516) (lf 4899528773) (lf 4899528773)) (node (lf 1071985919098699946) (lf 6711590984) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3342703) (lf 7453367393773962166294) (lf 3342703) (lf 3342703))) (node (node (lf 56628540153895) (lf 8633895967397272535068) (lf 56628540153895) (lf 56628540153895)) (node (lf 14698569923) (lf 100061329932340) (lf 14698569923) (lf 14698569923)) (node (lf 2023543) (lf 9150639019429028773972) (lf 2023543) (lf 2023543)) (node (lf 1008900880973791243) (lf 8191291207615796346916) (lf 1008900880973791243) (lf 1008900880973791243)))) (node (node (node (lf 1188989886728896516) (lf 1144037459110920203) (lf 1188989886728896516) (lf 1188989886728896516)) (node (lf 12282388627) (lf 1008906378532012072) (lf 12282388627) (lf 12282388627)) (node (lf 15101305051) (lf 1117021358502264884) (lf 15101305051) (lf 15101305051)) (node (lf 3408153) (lf 7231790286609372577804) (lf 3408153) (lf 3408153))) (node (node (lf 116558702747794) (lf 139646432870424) (lf 116558702747794) (lf 116558702747794)) (node (lf 1441187619047604256) (lf 131948912345128) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 131407143297191) (lf 981890277923536960) (lf 131407143297191) (lf 131407143297191)) (node (lf 3178833) (lf 7674584206371291693076) (lf 3178833) (lf 3178833))) (node (node (lf 6375596059) (lf 1117024657037197336) (lf 6375596059) (lf 6375596059)) (node (lf 12175256454401242972170) (lf 1035922479140929580) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 13503584177088541573166) (lf 1117015860944044104) (lf 13503584177088541573166) (lf 13503584177088541573166)) (node (lf 3416479) (lf 7969786158045244817434) (lf 3416479) (lf 3416479))) (node (node (lf 335911) (lf 85767678918684) (lf 335911) (lf 335911)) (node (lf 121510599237829) (lf 1035933474257109044) (lf 121510599237829) (lf 121510599237829)) (node (lf 2039929) (lf 9150593986731289870426) (lf 2039929) (lf 2039929)) (node (lf 128649974415371) (lf 1071957877524906022) (lf 128649974415371) (lf 128649974415371)))) (node (node (node (lf 11544002701) (lf 85764591550488) (lf 11544002701) (lf 11544002701)) (node (lf 105015777091735) (lf 1144019866924613672) (lf 105015777091735) (lf 105015777091735)) (node (lf 17114587355) (lf 954863182198439990) (lf 17114587355) (lf 17114587355)) (node (lf 3227943) (lf 7305604284502109274124) (lf 3227943) (lf 3227943))) (node (node (lf 1677910037) (lf 5100863512) (lf 1677910037) (lf 1677910037)) (node (lf 14161584323) (lf 94563771777068) (lf 14161584323) (lf 14161584323)) (node (lf 8121016361) (lf 9150593972437638709312) (lf 8121016361) (lf 8121016361)) (node (lf 3277145) (lf 8191237155624174780436) (lf 3277145) (lf 3277145))) (node (node (lf 15033704604) (lf 774704901304713244) (lf 15033704604) (lf 15033704604)) (node (lf 1495239061920055308) (lf 1053936877918928940) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 62129856716849) (lf 1144050653250650184) (lf 62129856716849) (lf 62129856716849)) (node (lf 128649974185995) (lf 999900283084193824) (lf 128649974185995) (lf 128649974185995))) (node (node (lf 3020251173) (lf 9150539909450900865052) (lf 3020251173) (lf 3020251173)) (node (lf 103367511432038939215052822) (lf 116553870311476) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140204310257855) (lf 1080990361923141732) (lf 140204310257855) (lf 140204310257855)) (node (lf 1008911876090232843) (lf 7969849220534656024624) (lf 1008911876090232843) (lf 1008911876090232843))))) (node (node (node (node (lf 1335429) (lf 131948912148491) (lf 999917876880851032) (lf 1335429)) (node (lf 1062946280693858444) (lf 94563100622888) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 66526963769369) (lf 123151745466420) (lf 66526963769369) (lf 66526963769369)) (node (lf 3383707) (lf 1103496267847827476) (lf 3383707) (lf 3383707))) (node (node (lf 1812111379) (lf 123151745089560) (lf 1812111379) (lf 1812111379)) (node (lf 12819259563) (lf 116554004594728) (lf 12819259563) (lf 12819259563)) (node (lf 1013431976714764496) (lf 105558217130048) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3359031) (lf 936849886958714892) (lf 3359031) (lf 3359031))) (node (node (lf 18143888236557) (lf 1008922871206674456) (lf 18143888236557) (lf 18143888236557)) (node (lf 14228693124) (lf 9150404810258172526636) (lf 14228693124) (lf 14228693124)) (node (lf 1630361895557480490) (lf 131948912148552) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3309929) (lf 828753600967917590) (lf 3309929) (lf 3309929))) (node (node (lf 55528357437477) (lf 1035913683047710748) (lf 55528357437477) (lf 55528357437477)) (node (lf 16175079633) (lf 1144008871808630828) (lf 16175079633) (lf 16175079633)) (node (lf 2007267) (lf 981901273039814740) (lf 2007267) (lf 2007267)) (node (lf 119852807553035) (lf 891813892295540772) (lf 119852807553035) (lf 119852807553035)))) (node (node (node (lf 10000375941) (lf 1008926169741606923) (lf 8781650092559614853200) (lf 10000375941)) (node (lf 91882494649641645356941328) (lf 5771788328) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 1558295504352788506) (lf 1080987063388209204) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260687) (lf 1103496271069052996) (lf 3260687) (lf 3260687))) (node (node (lf 29138736029715) (lf 100059182432280) (lf 29138736029715) (lf 29138736029715)) (node (lf 69823216672815) (lf 1035947767908483112) (lf 69823216672815) (lf 69823216672815)) (node (lf 1603336999258325028) (lf 1035933474257207360) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3293511) (lf 7305604288900155785236) (lf 3293511) (lf 3293511))) (node (node (lf 121506572181645) (lf 1144034160575987736) (lf 121506572181645) (lf 121506572181645)) (node (lf 5973286983) (lf 94563771940908) (lf 5973286983) (lf 5973286983)) (node (lf 131957302050988) (lf 136347495612488) (lf 131957302050988) (lf 131957302050988)) (node (lf 3391859) (lf 7674755344256643710998) (lf 3391859) (lf 3391859))) (node (node (lf 10847144912193109426215) (lf 7822284264148849655836) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 48933972369429) (lf 1035927976698888244) (lf 48933972369429) (lf 48933972369429)) (node (lf 8523800679) (lf 1117012562409111638) (lf 8523800679) (lf 8523800679)) (node (lf 1080958476085461003) (lf 828755801064947750) (lf 1080958476085461003) (lf 1080958476085461003)))) (node (node (node (lf 221195) (lf 136347495727115) (lf 221195) (lf 221195)) (node (lf 3557072917) (lf 1080963973643681832) (lf 3557072917) (lf 3557072917)) (node (lf 15101304989) (lf 864791188845625398) (lf 15101304989) (lf 15101304989)) (node (lf 3244315) (lf 7969660049559096819724) (lf 3244315) (lf 3244315))) (node (node (lf 1237015) (lf 1008906378532012056) (lf 1237015) (lf 1237015)) (node (lf 106115288670369) (lf 1117019159478976552) (lf 106115288670369) (lf 106115288670369)) (node (lf 1071983720075411622) (lf 1080969471202082880) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3375445) (lf 6494019607249497178132) (lf 3375445) (lf 3375445))) (node (node (lf 1318945) (lf 819740897712603164) (lf 1318945) (lf 1318945)) (node (lf 15772377291) (lf 954857684774584364) (lf 15772377291) (lf 15772377291)) (node (lf 140203907735787) (lf 131948912345160) (lf 140203907735787) (lf 140203907735787)) (node (lf 3441023) (lf 7674728324857902694426) (lf 3441023) (lf 3441023))) (node (node (lf 401449) (lf 1035913683047874588) (lf 401449) (lf 401449)) (node (lf 9003002018649834406084) (lf 1144019866924613684) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905708437688) (lf 1144034160576069722) (lf 136905708437688) (lf 136905708437688)) (node (lf 100060658843659) (lf 7969876236634862157862) (lf 100060658843659) (lf 100060658843659)))) (node (node (node (lf 253963) (lf 85767007469592) (lf 253963) (lf 253963)) (node (lf 100617327796375) (lf 123151745351720) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332690018337) (lf 8265096208204882935862) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162411) (lf 7305631306099873546252) (lf 3162411) (lf 3162411))) (node (node (lf 2214797333) (lf 123151745351704) (lf 2214797333) (lf 2214797333)) (node (lf 14161633475) (lf 1035922479140732972) (lf 14161633475) (lf 14161633475)) (node (lf 7584129065) (lf 1080969471202197568) (lf 7584129065) (lf 7584129065)) (node (lf 3440987) (lf 7969930269934786052116) (lf 3440987) (lf 3440987))) (node (node (lf 2617548835) (lf 774704902915325980) (lf 2617548835) (lf 2617548835)) (node (lf 1958097) (lf 8265123224305089069100) (lf 1958097) (lf 1958097)) (node (lf 132507192107185) (lf 123151745466444) (lf 132507192107185) (lf 132507192107185)) (node (lf 85765396856843) (lf 7674737335355692335136) (lf 85765396856843) (lf 85765396856843))) (node (node (lf 3020201997) (lf 1035913683047989276) (lf 3020201997) (lf 3020201997)) (node (lf 66526426882133) (lf 6711509044) (lf 66526426882133) (lf 66526426882133)) (node (lf 140204243140798) (lf 1117024657037197412) (lf 140204243140798) (lf 140204243140798)) (node (lf 1080969471201902603) (lf 891817192172601406) (lf 1080969471201902603) (lf 1080969471201902603))))) (node (node (node (node (lf 1597603) (lf 981901273039798283) (lf 7674737355146901635140) (lf 1597603)) (node (lf 7449485359) (lf 1008900880973791272) (lf 7449485359) (lf 7449485359)) (node (lf 136904298930389) (lf 131948912230452) (lf 136904298930389) (lf 136904298930389)) (node (lf 3260681) (lf 1103489671583268896) (lf 3260681) (lf 3260681))) (node (node (lf 5570224147) (lf 139646432772120) (lf 5570224147) (lf 5570224147)) (node (lf 12752142506) (lf 1035944469373550632) (lf 12752142506) (lf 12752142506)) (node (lf 1013430876934635680) (lf 1008911876090298432) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3522871) (lf 7674755338759085572108) (lf 3522871) (lf 3522871))) (node (node (lf 2214830101) (lf 1117009263874179096) (lf 2214830101) (lf 2214830101)) (node (lf 1468220762355195970) (lf 7822284272944942678060) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 130307900137643) (lf 1008922871206674504) (lf 130307900137643) (lf 130307900137643)) (node (lf 3457387) (lf 7969786155846221561878) (lf 3457387) (lf 3457387))) (node (node (lf 94569074278532) (lf 1144000075715215388) (lf 94569074278532) (lf 94569074278532)) (node (lf 6107603027) (lf 8855491092258906521644) (lf 6107603027) (lf 6107603027)) (node (lf 2023635) (lf 1117009263874195540) (lf 2023635) (lf 2023635)) (node (lf 139646432772107) (lf 8191210142822503530532) (lf 139646432772107) (lf 139646432772107)))) (node (node (node (lf 13221666949) (lf 1080983764853276683) (lf 13221666949) (lf 13221666949)) (node (lf 131954281685164) (lf 126450682724392) (lf 131954281685164) (lf 131954281685164)) (node (lf 122610245066907) (lf 128649974808628) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227925) (lf 5682263784414951669772) (lf 3227925) (lf 3227925))) (node (node (lf 29138736029701) (lf 116553870114840) (lf 29138736029701) (lf 29138736029701)) (node (lf 17114341567) (lf 1144034160575987752) (lf 17114341567) (lf 17114341567)) (node (lf 7449927719) (lf 1144019866924712000) (lf 7449927719) (lf 7449927719)) (node (lf 3244363) (lf 7305631310497920057364) (lf 3244363) (lf 3244363))) (node (node (lf 990878240020267148) (lf 1117015860944044056) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5973286981) (lf 1035922479140896812) (lf 5973286981) (lf 5973286981)) (node (lf 69826572574823) (lf 1035947767908483144) (lf 69826572574823) (lf 69826572574823)) (node (lf 3375481) (lf 8191291199919214952470) (lf 3375481) (lf 3375481))) (node (node (lf 15436406946) (lf 864776897073512476) (lf 15436406946) (lf 15436406946)) (node (lf 12544182333624451366932) (lf 1144014369366392884) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 7986798647) (lf 126450683117654) (lf 7986798647) (lf 7986798647)) (node (lf 105557411659787) (lf 8191147093527231856678) (lf 105557411659787) (lf 105557411659787)))) (node (node (node (lf 42334217805837) (lf 1117019159478976523) (lf 42334217805837) (lf 42334217805837)) (node (lf 11437260579116744491030) (lf 954868679756480552) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 53332690034775) (lf 100060658991158) (lf 53332690034775) (lf 53332690034775)) (node (lf 3440925) (lf 6051207673089068548108) (lf 3440925) (lf 3440925))) (node (node (lf 10256632915856673923090) (lf 954868679756480536) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 106115221553312) (lf 1144042956669141032) (lf 106115221553312) (lf 106115221553312)) (node (lf 7584145509) (lf 8486484164185122619456) (lf 7584145509) (lf 7584145509)) (node (lf 3490133) (lf 855785094202769428) (lf 3490133) (lf 3490133))) (node (node (lf 53330676293661) (lf 954848888546983964) (lf 53330676293661) (lf 53330676293661)) (node (lf 44535388921869) (lf 8486457131592242069548) (lf 44535388921869) (lf 44535388921869)) (node (lf 17114734831) (lf 1080990361923141704) (lf 17114734831) (lf 17114734831)) (node (lf 94560952975371) (lf 8191093047033168429088) (lf 94560952975371) (lf 94560952975371))) (node (node (lf 11611234467) (lf 1144000075715379228) (lf 11611234467) (lf 11611234467)) (node (lf 9003002018649834291348) (lf 119852807815220) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2007277) (lf 1035951066443448416) (lf 2007277) (lf 2007277)) (node (lf 1035927976698888203) (lf 8781650069469870669862) (lf 1035927976698888203) (lf 1035927976698888203)))) (node (node (node (lf 139277) (lf 1035913683047514136) (lf 139277) (lf 139277)) (node (lf 9076653869361651925158) (lf 131948912115752) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1585320401457315872) (lf 9371900852629469298742) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3522861) (lf 8191093036038052151308) (lf 3522861) (lf 3522861))) (node (node (lf 1269787) (lf 131948912115736) (lf 1269787) (lf 1269787)) (node (lf 55531042021443) (lf 1144008871808237612) (lf 55531042021443) (lf 55531042021443)) (node (lf 8121098313) (lf 9150620994035402981440) (lf 8121098313) (lf 8121098313)) (node (lf 3375457) (lf 828750302432985110) (lf 3375457) (lf 3375457))) (node (node (lf 11208532131) (lf 8486276978811053899804) (lf 11208532131) (lf 11208532131)) (node (lf 1827015) (lf 9150566939844758159404) (lf 1827015) (lf 1827015)) (node (lf 132507124990128) (lf 1117012562409111628) (lf 132507124990128) (lf 132507124990128)) (node (lf 85767007469579) (lf 8191327234213792120864) (lf 85767007469579) (lf 85767007469579))) (node (node (lf 130304007577771) (lf 8855446047466539712540) (lf 130304007577771) (lf 130304007577771)) (node (lf 53332287348761) (lf 136347495530548) (lf 53332287348761) (lf 53332287348761)) (node (lf 3187075) (lf 9150666053121420951658) (lf 3187075) (lf 3187075)) (node (lf 123151745351691) (lf 909834889216999492) (lf 123151745351691) (lf 123151745351691)))))))
set_option maxRecDepth 524288 in
private def p28496 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf9c07146658e12199287ec709221118d631a8606a1f708342f150f7a0a6069286bc2e30641432e10c90d703b917c62f882c4a0b31ba42c9475385d60c423a7c2eb06250bc609a85e285df0bc417785a88e9b00e4106806c8e971c1c23e41c78436071c3a2c083005e07d439d473d873e0c041dd4285806e04c4035427d84fa1684142473b80aa432a320c0550c811ce602d90fc8e6b022c887473180aa43da397c45920b91cb601e90588e570514881464b828a192a392c0552219067e01e819e8207015c081406580aa01920eec05903b9041602b8104820f015c083406180aa01821a8c05b06a10d3e02d834e86a7016c1a9406380aa018a1aac05b06a91c7e3a287388dcf1d14373469b8e8a1a6a387c7450e1d1b163a786c48c071cf4301463f8e7a18fa384c74b21f517f63a585fc8d771d2c39246ab8e961aea34ac6ab0d2919fe355867e8cc71aac33146518d561942383c7090e0d1bee38486fa8dd31c2437446df8e121b7a365c7090d951c66398871e8d931cc436447118e621c42306c7530c191bf63a987188d4f1a9c39746f18d4e1bc236ac6a70da9092e37e824a8e2f1bf439646ef8dfa1c5a356c72b0ddd19ae395866a8c031d34300468b8e9a1ab22c9c73b0b25183639a859284971a2c12540138c1a004a304c6090025181e30380128c07180c00946018c02004a2fec5fd0025176e2d585da87b316b41ec43df8b5a0f7a1edc5ad07b50f5e2d683d687bb16b41ee45d78b56175a2ecc5ab0bb1447e2e285d48d0703ec0b344af895e008233cc6830cf1447601b80cca16314cc10946a58aae17e2350c6fd0d4919be113814d057242c4337873d0d411b0635386c0a2371894329c74b0ca5446602a808303ea00bc030463784e2039218ac01f062901f631b807c8c8f0b5c14546418cda019231ac72b0c81037e03e86350e7a191c88080dea22f15bc1c842cb8596059288ac6af0c31183e02d860f2215444e32a86b0a18b431403e46bd8e9a1af2318c07d0c621d2c30c804f0006069a863c07d218e0382888c04d000a0c7a887c33b071d44360128064a1fb022487e510b85ce0cd41905107a20e01f2884c6cf0721441e31a91058c3a013a31dc63b00f9440e07880e0a203096c0de50ff8c3a1b4a87ec1d70672181287dc63100f9069e0d381b28e6f1d3c39b8592a19b1874342464b81e2021c0e6821b0c9542ee0158341009919ce23c83948c97192c37e86730362003400190ba8c97188432590cca18b43140db42bb8bce0aea351c72b0d4519f637e867ca1f3060410946b98d4e1ae282dc13120b519b6336807c8c6718cc03e50bd80fa42f408150bf82fe42fa87bc07f00c2013487ac61d0c5143ce1d2845f086543c622f8de2a1df0e7c1dd41db80b2076a316c67d0dfa18b2876c207047501a610380688c17182c36a49eba1da02ec06089eaa1db24740618880a1d70e7c20890a4a1d341b423f50e78eaa1bd63a786f48e871d143a146398c7201f236cc74f0db143960b582dca1c716e423185ec8ea31d4c3a890a08cef1d2c33b50e195fe0a9c59850df8e7a19ba86ec6690c3b1cf430e50db80fa431c07150d9892a05c286bc6790d0608ca313c74d0c4d42b68568232a173164c85c870a80d300e403450d58e9a19e2862d0c50cdd43060b582de8cdb18c43a586248c1f1ae4305c07d0c1e18ea2ffc66d0ce617fc30586190d6e4302359c63500f9181603e86310c6a17fc30286190d664306860804ea1a71cf435950d182f606ca867c2e707ce0c92866c04b0002037a865c0610462189c341c74d0d05430e861807ca1931cf432350c78c8e431639e8634a18718dc82a80de8d0f182c34350c1800a0c82854c1312151190e3a58642a157012c03e90ab0c3142fe13681bc8cb31cac32c46558e9a1952357c74b0d5d42f632a874d0c65199633281668ce3028c07246498c921cac33850bb81be012c321874b0c3118f63a6863ca1731d4c39a50b78c1619ca85ac51121671d5438dc74f0e35069e339807d0c1618e20d0c1a1002e069a858c17b036142be11890ad80fa1a04855c74b0c6142a601b8068a14f05fc0de469f82fe06fa30ac55b0be9062e30a869e831306240c585a8a14b0ef4309c6df0ba2184c3a346178c2e1d42851c15d08fd42862d885ec8d1b1d3c34646178c2e1cfc2e8509f8b7a0c6c1f450358a7a40d284ec5c70b560a242ec45d58b56175284dc5b10ba1426636d83bca12f16ec2f646978ea61a5a84ac47d21271b643a78700a1232c9c847c2a715e94236157897ca1170e7c1de508981b6098a39cc7390b251b6e3a286daa10f170c2fa50858dae1bce3a986f2a10705ac24f46118c221a6c1315081886641fe2c986f70e8a1ce283ec3e920f71b5c371c7530dc541e615082a320ef09440f3468f8e8a1a3a83ac18f03cd41ce2e083ff20e3036c1f5506f88fa41b63a187450e0541ae1fa9069873a0eea833c015003a0c3a832c18303020a92831c2a520c306040f3505f857e0a8282ec45502dd416e05180cca0b3033400d81a2a0af1ad482ac72b0c91414e0c181850b5141462e184708bb717142ed45dd8b561772827c5ab0b861762826c5b5082e1742386c74f0e19412e1a68436a09317ac823c73f208b1d4c3a8504381620442820c5b50ba140fe1d583ad004140f60c381c4a077117c81cc3a50861) (ReplayFast.packedGroup 6 0x1c0423f81630ed91ece1b4885f08a616ac2f187b310ba10e4430805b00b245ec299885b102646dc39086cb2349200e1d483d68f67114c1b4885f0b56461c2f1478b8a62178a1eac8030872218402b805b00aa45ac42383d50f16208c2288813232620ea1eac3d506d2217c3d9882307ae21462cf85d48f6745ac42391790f660f54401836910be16ac20385e30a6a204c1cc885110ba0c0c1c49026a2d745ec4288803230a0da442f85ab00b601542f185350a66204c42e885b060645aa8c2c4550f16208a8b5c38923310f568c2881322d60f5417e836910be16ac02d805506da1b0c37e885122fa216c8bc87b3234314cc2f1519b807e0c428b5c81305fa200c02d805522d6208a18bd1b306d90c361868019062d46661b391b322f9461640191851046016c02a8813060245ae1b686c70db641ac416478ba332211c8cd844f08ae1bdc409883b0f161b6c180839f22d60f028ccc05b00aa101c8d091990f16204c1c3830106ce1b1c36d916b0785468602d80550df21b24409838706020d9a8c2c43910c2015c02d8055214a20ec8c284551026211c8c9c38723561be4364836aa30b0f642cf83690baa217a8bbc6c906d94596230847ea14b11441d483d886d30da43a0918486d31c6c1b491650dea015c02d90a5108e466c2f185990b5a46ec8c950a58d8a45da1b4c6f50d8a0da48cd9177108d0da6428885d0d8a429402d805510260da4411851b860e0db21b4c6f50d8a016c02a851b07ba0bf48d08368a3870ea41ee51c1821a04fa8dfc6c50e0146f68d991b6a30b10e443085b1100646142e851a78db60eea8c4c7190a2d4616200882ca14b46348c490a51076461442380b508ae178c2d68823235210344015189a34e4622852d0a5230a211c8ddc44f0f9a0abc3c5810d08d2111a8dcc1e30549429605a843910c216c41cd83a9104620b41fb90a4a36f14f428a51b58b36178a8d6c16b05b546168d6805b00aa46143a086c506d6204a8c2c43910c246144118409213546ce37e86c2a3631b6423191aea30b46b421c8861230a0ea428d883b105a1bd423083fd235f1c0423e5185a31a46b421c88610b6211643b684170ba21d1c383847d08ba11848c2883aa35b200c1c38812a357118421a451b80ae016c1cd83a90a3546a602b805b22c2468e1cf9099a1321bda8cfc7410ba1465e2299185821a111a8bfc163090945b61d48444887310e437c871922da45fc8cb918510b545fe21c86f90e3245fa8b6d16d108e115c8c6519d8b2a178a28dc437107510e628d916d108e10e48ce859f2275467628d916d108e10e42af85f30b2a146c8b688470872466c2f1919d0a6a20ec3d98447056204343c5443980ae016c22e846b107620b41d284388a3721748b688472336016c02a8059233a20ec23588130a3611142cf85f30a72159442d85150e421b2c8d1451b9026467c411916d108e11ac8d491ab0be6146c8cb51ab80b601542d785c3105a217c1fb85d10e821b141b6830710a146a642d837d0be616bc2e1882d10be0fdc2e887410e3646128cfc85d233e170c42f91a789fe200a8d2c05b00aa468e1b591a18712200a8cfd16d108e11ac1d4844506fa17ca8cec05700b610dc1d2882ca337015c02d844f08aa464a8ccc05700b61164229919390764584411519184720b728c0c1e30a5145b68b687210d9645de02d80552326204a8b6d17710b645b402d80590a2a14e48c085f4a2ef46448bb9197a302178c2cd87cd055a1ecc8cac1e3053d46063e682a72301464602b805b00aa46443c5845908a6208c41d881322c21be4364919386d60e1c4015191a3220aac3f95191a2da0afc2fa855710ba46448c6d18d0f15464602b805b08b2114c411883b102645848c1918f8d921be28c6c2af0f99462e11c8580a2ef45dc8c4c85d230f14d48bd5177a2ee45fa8c2d17d10a1460e02d805522e945fe8bf8850a3030afc3f9517fa2fa216c299917aa2fb016c02c9162a2ef016c02a87210d9645da8bdc7b322f30ab43e6516da2da20b42e1885f07fa16bc02d80550ba21d04362871b22ca21748bbc81322eb0e2c1b551738bde0a828b6c82d0b86217c1fe85cb0fbe165402d916d0fe641043a086f5207620ec2f1845305561e2a8b6c82d0b86217c1fe85af0b2a168402b916d107645c6879916fa2d21bda8b6c82d20be178c08684510f16208c1ce85d10e821b641de916b81861f328b4c7430ba1459e15f85f4a2cb016c02c853110a2216c8b1c4a50a2d45861cf84368cc3015c02d805502460dac3648660a2431adc86990b70d6600240d9416582ca4484030515f807601aa8aec03d0345456e0eb915985ce0ce48abc321222a013a8aac3e7219e415c07151538952149a350c6a10571454622b8140a29f00ac1978321229b4454026514b887e410a8a4c08500620d8c03250cb83d605e4865514785aa05c2258c48f0bc512be25884aea28b00dc03551438b5a178a17ac4590bc50bce17a82f30b5142f602c822321794506105806ca27f1c7c89ec6f7086144ee2af85f2a27341940d15137855a031289ac48d02e144ce012833b06c6013487a8062a263081c897c03900d944b629885570a5544ae2bd85e2a25308943595127858a0934152512585c60c7a891c041061d44863138666836f096c0db510f86c6018a886c01f062144262d585e2a207)) (q (ReplayFast.packedGroup 6 0x1f940b5879789e61e3a3cac05700b6117421a879509ee1e6423587968a2b015c02d80590b1a129c25283690fe2172415f85f50bee14e428a87210d961bec8c184370f2b1e5442247d18ffe1f3e20f8801060e1ff233fc67f10211e5623588388cff19fc3ca47b7855a1eda3cac795055a1ea23cac535102d19fe27b8794845f030490241f98cfe1f440fc822f0f82016c02a85330f961f3c3e18303062e45f2117c7a1045e1e42391d16f207519fe02d80550a621f3c3e187cb22fa1c8436592b706d907e602a805925721f4429a85310f421f3c3e5917d0e4619fc0fc81970f214ae63c884f70f954ade18187c0a56b0b0492052b3803600540d152b1802a007418841b5a2ae06d2241c15709054abe16b928a8bff455c2ff52ad807a034a955c30723a94aa615782b115f94a9e22a83d8a53b13d494e52a58b9a0ca2951cd5d1ac614ec6b44d5d8a7e14f46ae52a1854a07ec83144db8672136a94fd29d1ab2140453c529d8a0613fc568529b860e0c1453851c7804a471a94cc3a9088d19060428640a52f16a41779295895a0082949c2e506ba0d3a948c18703cd471e03f91c7009549a609290429f2349a40e68f90a51f4a3c948896f033225f2948c195032e2652947c95312ce066c4aa528d847614d4120528b82da05c411d82412513115c816528782fe0712942c1e304214a0e1fc83ff080a36a2925c4c724954a0630b85e88883110408851e583b619f48f241658102059293fc15307ce0382119c2a90465490e08882a08c170d043054f9183923e42019c0332485192e12e864a80cb07d4032460b868e407a1c9c60b072549f6093806aa4f716cc2e8502186820d24810527982f6069a868c22121a149de8239096a05b14d42f144db868e0d2481644d789b6167426b4f439e4603c47b44e77865e4002737cfc3039a3f9a08ac1151e86046473b4115823a045473752758b6217a2939c4510bc5455e008800322ad49c611c82dea4df0cd419d8ffca4db171c14485d6a4d703041e14f0587ca3c128a7c2e3229d49a67c281d11f75499e78880f11eb93d960e680f91d913bfe78c80f11ec93aee75d80f101ee3ab275dcebb01de3bfa324c1b90c92038a7b7c0f11edd499679480ef1dcd3f7e9328fd9097a3f7a932c4c1097e40ca41dc83b0dfd498e2e385d6a4c317b43a5c74b0eb5497e229810d0275497692890729d6303c407b8eb0a4b70afc16e525988a6178a92bc5c30bad3e3e0e681c91f1d49560e68fe8a4a716f482c909ea4a31b8c37f507b873a494483d9072a4a3030441151118c3e1ad419a91108bff17fc0d9524f849a0a82921c085029e0464216910f2236490a926c2e3065a0c7a925c2290365492622c83d6a48f0e3c882d1050da549162b184a909a5490e04b8119020949062e585f4a47f06240de4107885a041a91ec1530c7148ee169829ea4730be42d4523782a2038a91ac7190df148ce073828693cf48cc91a887d0182279a91ac0bb01862462919c8c5132a02f460452318b861752917c55b245b17242f9522b8b8e1752914c30507861b7437087110d2a12dc2c78258a44f115c24d52258b960b042fb458988c248942c685890a2242cc2f4522588c245e490f43b98b1a0ee425b52238bc204f409d803700d948863658712a43f1184218521d9f860cbc7e2521b9f6e3f1c2868fce8c2b172430a521988a604f2734c0b50779399690c8e6906ba399290cc35f06c23cc290bc5c50bad485618392138b26484636f83baa41f034409f520d8dbe164a905c5510e2e18e2904c34d0861481e205908aa11317048445205873a0fe41de52038b82036c1fc80bd07d641ec1de5201869a145a8ffc6950dc147f61d4844aa3f7178409e474983460852308c6110ead098e131818b0e9147e62308432a3ef009402690f50e4947d638f87568ae708b42b951f3830e06fa8f8c34103aa12d453c51ef807601b20c7ca9d150a0c0c539418d831a063c2d451ed8b52063c15251eba0760ff48f4c45f23cf1bd4380847ea3cb016410c8638a3c70b5c11d51e1898e0c8a8efc05b0e11477611381550d65476e0fe806ca3b316dc2f547518ea21cfa8ebc39f0865475625284b6a3a70d7c1ae8e4ea29b453418f51d19cae03d471e458ba1ce10ca133c28b0bb1097e12f858b04cd432e28690caa39f00941af8062a39b10b41a751cb868a0cec79951c9807a0342081c14b013a040a8e3d0f500c14716300861aa37701040d151a5808200828ccc4ab0b9a16a233cc219046219e40ed5193897a0c828c6c56f0469461e05480eca30b144c8bdc2b303b20a7a8bcc6fb0eb61be438c853d0a22161e2c385e8a2d70b6c09985e290c30af442fc24d053d216e42d885d148a13dc621485d8a0213cc51e485b98a6211e52184fb188120ee82285e8905b0dd424f4823873a0fcc1de47cd873a1f32409c3f30fe7118c871847f0fbf1c1c3ad47cd87e6438c1de87b38db61d5a3b6c4550bc510e622a83d6819f035400a80ce86d30da48c643d58a7a17aa1b4c3d50f6620ec1b4885f0872218402b805b07e2204c3f987cd108e11848d586f70df61bd4373875b0e0211fc0ab882d0eda0e94871907305661f7c14482da8f9b0da442f87b310760fc43e6481387e20da442f8813108e1f3620f876d104646a406087cc902710e443083f100ae016c23091ab0dea) (ReplayFast.packedGroup 6 0x388296dc5bb056a17aa887cc4318aa443c61c52d9803a006406852d78ba21d0436c86f5077a458405a80ff027d4b5692384610df61d6c2f452d38dbe1c4a968c5b1081245bc92352cf932e0aac5e752cd81520442965d03b048e129c83f52c9857e20ba963c2af054e271a962c99d05562f52961c2c5054127b615789eca58303fc95fc2bd249d4af61578a0ca21f443c92352bb856603fc15051a3a346491a95cc2a7198d40ce2339032a56f16dc29f85e8907b171426947ff8ffe20f2819c31b20654a1615782a71391357e29e85451abd49d623084631b2d49a606180c1110d20162058804a48f0e7c90f483990720fd460b52238b8644ea901c16d093546261cf918922c1469e27d8958a31b30ac61a8c4f18a20e7c204921f231342141dd5183a33a44ea439c0c3018221ca899d1331bd1455615789bea26711846ec51118de61bfa887c4a523121be285ec40907851d463a885d0a153129c2a285189abb35746b24599888e16642f146178c2e438a4cdc99b05562f4a83ad1b70a7a1c643ac85eaa04346742fb49eb854e32a24e1c30523a926de4c582ab1781219e0ae88e490a72f341558994908b211415782a7136d21164c782ab178920f64cc82ab17a120e620383f317b920be1be85f890430a4416d48098b8617da403c40708120fcc69b4805880e0fcc4794801a34e1c723ffc2a7055e270a3fec4fb145d1fae204840b11991f9604592468fa3010418847cf829a42f239dc0830e751d262ef87488f77022c88847b581224632341c0870d051ebe0a991548c1f022c30740658a664a12017c02f00c91eb619c90208b1314f42c44107829e041a3d2c085221d1e8e1ce92028f33021489947978446076a339c08f0ce51cc601287308cc7114c331479588a21ffa3c6c0a901cd1e2615a90968e4b01fc39245218a4241d2242c06b007612123bac51f040a12023b7c5350a621204037806d0cc200641ad44818e6601b217ec1f905fa120429885330f6d1dae17683dc8e67005c0f346cd8bc217cc2fc859f0536111a33fc4c70bfd198e08684488cc3178428ac10d088e169c1524485803200dc8e1835a89030bf40fc82ad090219fc02d8055090a1ec48be87210d960db418187a6890b19fc02d80550a6a21548be87210d960db418188068903218c29a87b485fb07e433f85e100ae016c02c8515090a117433082fd0e6610d441e86cd0d861b248228705055a198c3da810d0ed61e241c5848102ae04f4102837b1e951dae22e85e108d605ac433882f027a16e410585ed056643923afc38b08f91b3628a805b0cc219fc2f080550d991cce28a867f0bc2016c02a86f90d921b368c1836b0f120e14366849f02d6198a17ec48503f214cc330845d0a2a178402b805b055a198c17e86c30d9241143798705086a1eb408687330f560ea4225851f10c20a8c3d182b3057e425c3dd47338a2a19fc3998789071611f4205875e8e6705ac91142fd8a2a1f44299867f00b601541b682fd060e1eaa17ec05b00aa19fc1b5838506da0bf428a91830f1214cc2f0805700b21e6424f83df087242a41d492691ce2147c736448583f2121433046cd8a2a19fc3cc876f1049198633085330d8f0a9c15687a48cc3145415387f48ae7016c417903b107912160fc85150cfe19843c491830d8e1b0c36d90450de61b3424287330ed615cc15f85f7055a1e523b5c5e1021a111c22485a720be0a8415282b30a3e20bc87188668e67178402b805b0a661e5c412830722c220f40868447105e0e6c1f983ba890b145433f91830d921b3436587330e0a1b0c379838b0bc2015c02d84850ffe15cc2998867235620f22b9c2ad00ae016c3dd91ab0f5912162f082bf0ae617dc0ab859f0b42121482f83f1024a0f62366c5150cc515ce15f85f905ba14e42b94663855e0ab43c685330ee919860fc85150cfe17843b5849709320e140ab816b0cc21ebc33182af0f19198e02d80550cfe0e141b586cd0cc6178402b853300de1f3c05a8123055a1dd23e7c05700b601541ec90a520860dc4738466183f20ed406786610a6601bc3e780c101861d723e7c05b00aa0164723851f1ca519863c689eb0cc11dae28a867f0f321ebc3e7876a8edf20141f8805b00aa0e24180836b0d8e1b6c1e180c10edd1dae1f8805b00aa20041c4830106d61b1c36d83c301821daa3e8c7970f611f3e1f8867f00b60154183836d0d8e1c3c36d83c30776095c1dc47af904a14cc15687aa8f33107c3cc84f509e620223ccc80109fe215a3cbc53310a51e264248533055a1eba28ac67f0bc2015c02d8055055e0a9c28a87fd0e421b2c37d918306da0dac17e83850f320e243c483070fca1e5c41087cf07ae0e6c1d48437106d1f3e3e884f310991e5e2f0849b092e05ac3e787968f33145415387fd0e321d6422e87990ff614f42f485b90fd51ff602d805922fa46dc42c47998cfe0abc28a805b00aa1c8438c86cb0eb2460c1b6836b070a0e243cc853d10151e663fe884509ee1e623fec45d0bc2202c2f492750b7616e441987d1213a127c0b587788f2b17242e1836909ce1ee228ac2a7055e19fc02b805b00aa016428a85170e421b2c37d918306da0dac1c283890f2a1e243fe8839086e0e9441547898f121fc4422920582d6489a41cc5e1060e1ff43c3883710421ffe08692988ffb178424d84970f9e))) (q (q (ReplayFast.packedGroup 6 0x25f62d092c2905f0764417497996fe491c5c54971817a233a417c0ff048a0a92366c37106fa15f20c6c11126060a8a08dc6cd023614d49bc818d105e14d44bc482f855e1b3608d853526f2063457682b1131d063608d818d245e488c33086cd26960abc5028a0d09c2282a366c11b031a20bc15f922312e225f4156908c8cc319841be86cca11b14d484682a7165d42369178535211a0a9c2708b28a11b14d41538b2692fb20bc15f9223245e14d41a5897712fa0aa45ea497d92fa42d415486cb1312458c0ec866092fb0aa45e6497792fa2bf24b9c1d922c525c608d818d055e0ac429a897115fa202415f920e92e314d4917897c831b046c29a9379031a4cfc29a934492df103c914418d92de0ab44b7811b0a6a4de4992908d12ee4ce44c2811b0a6a177c2f0931d054e25cc0c689710b76091c25293190e1618341ce897aa633046c29a9340876f0c1c252825726324aac1db90b8a6730abc4b74977823614d49bc897712dd423608d853526f242344b753258a6a0d2c9929343055e25fc99c8984a6e7093443082bd0b8e0a24948827ea6df066451553438a6a25de1578976a64b14d4846496f823614d49bc834b12de4dd439983070d96458c0f981ef26491b2e18386caa6734cbc38e870f26811cce158898c88870aa45e1418d8b9a4afc43084430e660634986802092df046c29a937906f20d2c57a8aeb15fe4dcc4b784a5060e096c9b7933915fa447c1f888a1017a0f0c36e87190a2214e49a184d726fb12b40de5339823614d499c537b88c617a29bcc5e1090219829bbc2b1132d4dd61588994a6e714d4572936f06fa4dc61bc853509ae4dc49488860a6e314d41b8823b0b054dbe29a8af515ee1394507536d832e28d29b5c24d0b9a0a0a9b4c4430b514d9e5979365855a2f529b1cba126c30ab4627535f818221d29aec2a718854d661538994a6ab0ab4593535385522f429a8c2a915d1408627e8a3e9003170c2f9411b9002046c9a9935920424d549a8535b855a25ca9acd35520424d5e4b782a913114d562299182a4430db491084b6a6a7200408d82af2042483a9a5cc3f188e138c5f350b597f213845fb497d95ea138457b411b82361454400897d216a25e44c74eb996c20ab4606497d8236145440090b5269625f475c4983855a260a9a8c2ad054e25ca4bec8010236145485a934b26a24d2c1bc82ad12f94d3e29c92da92fb25dc4be8983130a0a9c8848973087a21849a782a5054625c43aa85a5056616ec2f585390a8a20f44bf5351855a14544bb897d130a16c49a787410ba20fdc4bd534f8e1a4d029a5c96f261626741549109131210f415282a30b42175c16893148a2b114c28a50b5900242d49a2c2af267948e617b9238a16b0abc85a533b87ee10246dc532f894e151428850b582360de4400834b265e4cec21e82a3054a0acc2d2824d2656129415892a915fe2b942dd90b5268714e42a2883d15ed4cee997880122124aa2997c801267542d685a85eaa6570ac457a520f85564cba240d32b0e661204907411b9002046c9a1934b26894d361568b60a6974c144bcc2ad12f14d261539347855a2c7a9a2c80126561ccc240898f08a6483e086920ea6870abc400811b0e430ac4576411b900207641a5811b260a4cfc98287210242458c38e82ad0e1e25dc9a0d28f25551c864c6896f132a0c1c8b186cb8e3a1c8438786cb255607dc1b6533f93323ae6156898082430ab44be411b90024cac39981d90226034c99f82af267a0d2c15892a915ea2bac8849163060e113c21e871d0e422bcc36d86cb06da0d9408d81211d7211d41e1533f855e4cea99ec2b115f14cee158933995ea4cde27d8a0ea66b0ab4595533385522be2998c39b07794cbe1588ae6a657006c0f3531b807201aa400c8012656442421e82a3054a0934911931b05894cb65ea8bcd09c22f3a995d30526364cac99689c7234e26fa996c2a726162672995d31b05560abc9938bd4a6530a9c4c9530ba6162652993c7fd17994c96955922106d94c8e4ca84e1132d4c861538cbca63f113c2f1531d8762043c223480190024c6e11c9314a63317443a0870d0db20ee41dd5021857e40842fb843d262f168482f531586e2161267ec4e119f94b16962885326271384967531189c2311a4dbc2c30b9617da400d305108a20040ec930506961ffc15382af137e26d48b1871d0e1e4aac0cc8958907337841f98dc290030764982834b108a2004884844f0ffe214c8b1871d0db64c4441c89b6a6234c441558bc3261e2f1a988c98d13224c3e183906890030d2c98281d9108a4b143ff930f05562f0c5e68801178d4c3e4c68995132220061839163073a0fdc400530d849a4662985c4fb12a94c2661f84fb14814c1e2d382a0a60b114c2ccc10d0b314c0e0889126a0ff41fc9235301855e1e0297fc0c3235113b628284ed15954bf60af815b12714bee81f83d707b20bb40648020a067151481952f989e613e45f452f7a58e4b1297ac8cf209a2efa3b5c021019a1daa433c867137d4bce209841711f13386670903b19a94bc62318db4a5df16c48b452cb814a033262ecce519fe33bc66c8c5d073e4b2a8d7c6f5235d4bb61538cdca5d70a9c67c52e9848e0962973c2a719d54b961538d04a5c70a9c68152e1854e331296bc39f25ad43ae06090eaa5bf0a9c67252dd852a) (ReplayFast.packedGroup 6 0x6a426b4c79855a2d6263bcdd316bd31d663c8c7f18de31d463b8b07033611847d78fa506c639fa5afc2ad16ba13845af47219ba630146088c130b621c844c792051dde301a6e9c53523150ede05c8dd31e1a0dc41be82ad076e2c7a7c6c57d251a160a786c2a71ba51c8e1fe87229ba702e46088dd3181202e491784e11815374e05c8c090172304c08d8c11180a0de41ad837d05f213846058f0d1ba6119c6014f0d8b9a134a777cc0317b610043914dd398262f145d682c5056a0a347fd46cda65e42cc9ce40b98172488c3664dc1854e33f69a98af8938f091c90a46cd8d9a02e491792c9138e340c67e8cf4938f02e491786cd054e30fc9888c4e8d9b02e496492230d9925de90887128d9b046c366837101720d6c00f801d0032271c03681e712ed36261ce8db692ef44ec2d785a1245e0d2c4bb8dc10bc2125c15283f101fe04446c48dd3272e462418393209b833bbc3b74977a2761684917834b12ee3c342f08497054a0fc407f82a9179a2f246e08bc29e1b3174777c4572305271e05c922f2276165436685350bc6115c96282a71dde0abc8d389c69ddf0abc6e84ded8ede31726c5c19b0332284a62ed20f26ad1dbe15382af26b51cce15781208d9b02e44db922f02360d2c1ad837d2276488c00f801d0bf216842d782bf0e661b342f085350ede079c15281111b1631746e9840907ee0ab45b54dd3854e138496b8cde98bb0a9c62e4dc1860e46226c5cd89267620e26c4c2ad172a4b5c5bc4985825e0852399d32d0b6e0aa44bb45b786fa0dc41dbc5350af902e608d83790d9a14d417e876f06b60dc41be801f003a006417c82ed034a079c810883d01a2039c1db8b9d0e6616dc68a80b903362df44578b6f0182119c77740b99d9a3e347d28fa11cfa3c347d18fa701720304112808502a60f9c86345b79ba6362c6e08ded1aaa0c042db4733985630fc6238c1d17ce34542dbc4670636408a1dbc11b0d9a0edc8108733055a0d2c08d83790d9a178429a876f06e20d6c00e8019003e0edc17c837d204220f43998985092e0fc424d81e70b6e3624902811120f20b542c1485f855e25fa2dbcb790b6e2e3a399c35b06e20de417c837d107a14d400f81e7069614d42f0849707e2217c85e918d240a1ccc9ba86cb05624cbc4cb4981855a0abc4c050218d9a17841db8371084a125a6c4c18d01a204fc07f82ad268a46241838d7d854e2c724c2c2ad054e0abc59892051309217e6008c4515fe30bc18392de876f1b3429a811b06b60be41be8379076e20f442f934b173335f41568b9909c62d026bec2ad1721217e08d86cd06b60be41be8379076e20f429a801f03ce0bb41b8834b10be40846be84a51b124dcc1569303073e16dc5888b85048e16ec83f530396f6138c59c4d89a68a16dc15682a7165135f66be8d890b6e4b461568b8ea04333fc61485b720422f92614cc2909c62f7a8c6caf10b6e2bda85ed33f0b6e2d1e5e782a915ed217e1ad82f906fa0de441e853518960d6c17c837d06f220f49bf8519855a17aa1dbc11b0d9a14d41a583b7173a40ac5a38c3f231a0c1c5fd43b78696046c36685350ede0df41ad82ed0032007c0d281e70bc2217c96885df2606146443093990b6242f41cf9387055a12945a68b0d060e091c30683b70dae0f0285ecb77055a10242d88b4b16160c1c12385d1076e1d0436c90bc8a33007c0f382f905ee0de428c938ba61a0b1414f93858b424e060de84dca6074e2c9ca52d1a5a24c0c61c8bff15fa30b48878461060e07bc7d25303a606282c9c38bf5060e1b2c8b181ef03e639f2981caf3270e2bc2968d3851885217e1a5930306b6007c0f392d1263221849bc93812706217c20482ad163216d496b530398aa30046228c3b15fe30bc183840925bf0e7c1dd86cb0dba458c38881ef25554b4615782b115fd345618383051a2942d61c39028a15303041de4b47968e40de1568b86a0572df41568c2a973b31441568ba2968f4b44417c2ad174117ae5a384e3173916de1cf84a70a8a16dc997882f0e3a1d5438f93030bd5374615389be9b13373469e902b1ba135f66be8d811b1211842db882f0eaa4e7267fcc3117ee309c5f18c3d08c20e1c2a290369897311462584e317d92cbe1538b2e90bf0ab44c2451986964e8428c92df19fe42d228cc34b274214641568b8509de287a417c4a7073e1bd438d873722c220bc8544519a5a2102415685b116462dec25385450ba21d0439f871b208a146496d85eb03b22c2c159885ea7434cfc9a0924708c24b4437d8c49273f1d6c9ce5341a6822f2a67fd24708c21bec3ad939d054e33fa9cec5450b6e17a2815c54506020e1c815539b881a0fdc6965399a72e0e7c9cc82ad12f14e6625286f90df61c648b182ad03b2218458b82470b76164a9cbc2ad16fd4e561568b94a727091c9c8c737233d2dde1568b76a71f0ab49c6c4f916714e2e9c492d1055a2e0a9c4c2ad16f14e1e1cf84a50b62491c23086f70df21bec38f87190eb609148b1917b21414e1661392d118614e0e1568ba4a7030ab45c6537f855a2e5a9bcc2ad17012cbe1568b2ea68b0a9c1568b22a6870aa457e534185522bca99fcbc905522bc298cd319264b0a9c9925339a24e41e2992c2ad16614c6657f82a917ad4c0e1598245053d42d61538ceea11b13ec5314a0b89f628e2502c2a719e1)) (q (ReplayFast.packedGroup 6 0xdc424b4121813e02e4242837906b60df417b82f905da20f421b812108b20dc41be9223069614642f5897b06e20df44d6876f1ba60a9c15789b309c627023b7c2ad06962cec42f45eb98960ab42f58dd32509146628c8cff13c61dac36682af140514666e28d5b1896378c1fd876e8243121405c809f06b60bdc17683d706e20df42d685e30a6a0fc417c8379107a10dc911834b02421464625897b92f630a423086cd17f22edc5f245198a32269c59d8b8508c20ab45a78b3f176f0c0c85a4b85855a2dea59dc6cd08c2118c588c2ad16d1269e4d382ad1709269e15689a6824304843b789e30ed61b3496849e39a9236e46ef90331b991dbe6eb8dc51be6356c6468de308be0e94253824724a51dae23092f0890b027c91180b908a2027c2d6837906fa178c242883d09ae4dc49be44858172114404f879506e205bc2d685e30a6a12141a5876f26e61daa4d3c4e316751dae228931d01ce1e544d3876b189625ec4f1899709c6262a4f1c9e315ee2fe45db8c1b118e017c0ae80db1cb9278e366846305622bba4bdcbe109c630ca3b5c451263a039c3ca8519135a0abc3b5897b13c627dc4eb887f08c60e1c06d8f3e92f71b3423182ad12f526b615789fd09c6274a4d3c733024331146188c3d024230624bec19b0332287a3b5c9ad134e048623186cc813f02e42d68121013e064e22a837109360d6c00f801d00320bdc17681930ed60f7409285e30a6a079c1709079224e168489d409f813e04841a58b11136e25f46168c39177a308422f83a520761bdc3738b8fa0e62332588c12106b60be417b801f06fa027c1bc80b90b5a0d2c4be8c2d1872315423086cd18924c349c08c43177a1684610903b0df21bec38c875b22c645ec84b497d82420d6c00c801f01722e3c1be83711622374c4be4b11824202e46d5835b08b2007c00c8b109ba341e409288209b57027c4c14bd5a6862f5263ac5cd095a16a24bec09f258d214e0cd81991451152623384611b79027e09080b9013e0d6c1b8837d003e0bdc1768549245e44ec2fc85a1057e36ac2d68853262611642f1853509c22d1a429c34b118a30c46138bcd1832058c8f5454982420d6c17b8019003a007c1b8809f0172214c0c98b8f06b6007c1be83711ba6079c43082f9003a0de41a5811120f21524159897d18ea4ddc57b497d95fe0ac44cf485382420d6c17682f7003e0dc405c85ad20fe027c090835b0032007c05c85ad10a625f45c7c4591623109c97d497d86b60be417b801d003e0df41bc811109c24b3c986897d2701214e04f812106b6006400f83710172214c22c92fb07e205c45888c27179a30c4462846102c611fc836902096232f5c6008c3b119e058c5f68387052a3daa429c09f10a526ee948829e8a934e14170c1e70549027e09080b913760d6c1b8801f003a006417b81932592027a0c9c455240a1daa04fc35b003e0dc41be8dd303ce218417682f905ee0b8400c83790b5a0d2c6e8845925f60f742f183f1016a0bf46e98b8f094a374c15692030b6213842e884fb0e821cfc3a1868d0e361a5c8b185110a922c44123873704b2064c0ce81db0cf6437c8688265013e180a588cb1116162c349c085a1076d480e6e98c5c971f4dfc2d885d1055a1d043a18b7917061c6c1db932f0b424e045c74dd186b6007c17b8019003a0dc41be876b0bc215f24ddc12101720abc1ad8371003e006417b82ed1ba244ec2d089bb1b57115424d8dab07ba049415291830a6a079a4ddd13b0b5e0d2c4dd845925f6460c1f88535054e17443a082ad0dea2c94591903b164126ee1a582a7137a26ec39189b8a0ff115424d8dab07ba04942f1853503ce4ce26e8c12106b60be417b8019003e0df4157837901720d2c6e8907f08b24bec1f882a7240616c4270919f003e16b438d916303b24e2c27c8ca2a40713ec5374dd1855e02e42d68dd108b20a9c8169354a34f0e1c23e518d89f2296a8c5c2ad163542f61568b28a167066c50e507f854e469a6d5c4551b5540862d892f30ba13fee2338db89f5f4acc0c64fa18b4a0a7a090c0b90b5a11443ca85e30a6a04847d08fa7a55226727d0c121017211442d685e30a6a1e544c1c2af1305048605c879502424c2c09082b1017216b422885e30a6a4cdc9954f0d832e291a090c0b90b5a11442f185350f2a0abc09082ad09f6254a777c4fb1421317627d8a2a966b0654560476f966a02e43ca876f166a02e43ca8c5c9b570dc49014c7fa08a425a63bc5cd252d2cd605c87218b5a14d493945b7808200f41ee43b788c21bdc3ab91ab02374aec85040b98172046c75c80b902360df41b88c0d0a6a462c95c411b876e02e408d837906b60df417c883d0b6e1c841bc835b06fa0be441e83711ba62cd46d58a9f09fa348a59ac2ad16ba138c59a4c758a8a4cbc85991d88e43302460584e317b516de08d83b724460d6c17c837d06f220f405c834b0b6e4d246028c131816300c23386cc886f16ac12685c70b510ede1db92c90172046c1bc834b06b60dc41be801f003a006417c82ed1ba6079c39084371ba62d7e1568b64886f0dc41be8dd3069621843908437240a044415285a127022d7a21bc34b06e20df443087211ba601b40d28c750b6a091c1b8837d1ba621841a58c772702168414f82a5056603fc63f86f518f210dc1568e7f874a2d5a63fc69904c2) (ReplayFast.packedGroup 6 0x4f562dc85bb19014f4e2dc85bb175d4f46230846312454f3e2528512a3db47b417052e5a5ca4f36229810d2696465a9e5caff0f9a2bba972c3a925c94f260cb888aa6ab0c148775349855a2cb291ac4f509ee28528fed087070620226e0c19307d52fce8b08bcfa46a14425dbc01f07650d9696283648e1b0ab459e41f7860a101c5788bf3070e11f4380870d0d8a4aac0fb836e8e0b4e148eb4365a11e4f0c6e083650c6a2edc9dd82a706060e1c154933f15da043422983a90f2a1c1493b4bb7979e2eda5fcc459021a47f25e7d349055a11645918b1d021a0ea43ca838706062c84382c44b08ba1c125dbcbc517922f0c22c83a90f2a04341c38303089611745e3870586960fec5db4635a6a24ef21b2c6350e0a4eec1c38303069a0d9436186f3055240ec1538aee8e0b4d4431ad3bd0e0a18d2451c34d06c91c161568b1d11460e1c1a6841517f22c8231ac5ab178a2f0c22c838706060d342f184e306ca14dc5e786c9223e48bc3828634a11f423c9aa8bcca77b462c5e04dc1876a4ef46e093c4a75f0a9c5784dc1a75e4eec6e0932126a30a9c9a853c7860a2f629d7d3af0a322f429d7d3af278e4c848c553c7855a2c72534cca509fa29a24b9c34d060e43bc8c486dd01fe1c644b982a498f331e460253c5a68a4cfa9e1c51919f94f062e18266a77f0a9c99f53bda5ca11bc8cb4b61998e0aa45b05347a68e2f12847c2a9211d4eee1538442a7732c741568bc28fff0e943ff53b79646065c53147ff88be1ffc8794f3b8de61c2a661cb590552330a5d9cc3b1766305c46180db08ce3cea99ec01700364cf28bbd1770df14ed609d813d276700dc06853b19846233c5df8c2f20e54ebe5e0932117854eb61ce9212a36346c468e83ff11e14e6e9cd8d2d07f223da9d5d07311414ea65d287cd16e5412682485d0a74f16cc8b8436b88f20daa9d2c40f17c118d61f88634a74714e422e8800a74302b40744b5196a20aa465c525da4ba11f29cfc193207546be8d78430a7370fd42078924a3630fec20a8912a0d7101c8d8906aa6a710842ee4481821a114c240935327330b848f59395802e006c068535388a604349a9538b86020e1c2039387a12a43ba9c2c6f70db643ba9c0c463256d4b96086845325c94dfe1c58387194d4df6988803b027d4dde1d2845f20e54dc629e92daa6b74a449abc26d053d4d4e2d3934b86f6112a99ec0d126214ce637d939ea66f07c41b652e58b4e0ec4170801725c94cd616189e2a65f14f42dd85e88c6b117423e40c5849218d406252078182481a33dc1790c0619ec0ed50eba1d6228a996d04117594cae23091af243d4c861cf834d080e0c041c3932082cb05240b2532187760d9498ec6c90db94c5e22e8c928c27184c87746078cb2181a837d06f0ba14c4e8c78364a62301b409f530b873e412a18ac017062947e61cf91f897ab2cbc5ea5303965e304296fd34925bd2d7e5af8c10a5e30ab45a252e784a20a7a972c0d11cb94b7e576928385522f127f5c7eb08262f6a6d4d0e3212e320a403cda9100e461448f92831b3d36a66d4939b1fd54b5e231907a9b5336646d484011a3d4b3e15690a29fd7353c1fa8dbc8c973c9c7e58feb1eda192c7fc52c981ce09f2963c38b071a2f62888c34d22214b162e182bf19260e0c84352bba1e6117c8d752b986f60df44005253983a23245dc925325530e94839444388862baa946c5b50b662eba942cae905522f02888c47d222210d293bcaef05522f1a929cc2b08be3072617d223185e117c611522388c6118460a4485869a1212908ca2f0552283a907cafb05522f4a901c41707fa23028f5c2e1027e476600b806c90bb08f416e484790ba211a8dfd07f05413ce606d8f38a30b105c1fe841311e5460e83f802122d3042417050b59302042485a5127a24e101420c8d2ca24f23dc2008924a16b039c4dd50a396fe43cc5b9507f84a2094c0105079a62e324a836c0db20670d3479d5021857e0b6a72ec1710275377e1a68bf89ba3170c6494dab857e41e24ddc24d0586172c4dd828699ff0e0c2fa4ce1853e14842d44c93857e17da625c34d0b1130a61568b8a97f3117c8d7903a894f129c2a2918523b12ede1b291bf08f92e7e20b841311f92e662cf83c70ba92e1615e824d24652d3e26c838109a92cee23385e8964b0ab41538b2493c7171c12689ad853e0a8494881092465269e05a899982ae04ea4c0c24d05860a824bdc24d05860a7a240c4530902145242fc46321451ffe37b86e720e51dbe176835a8bd70ab45cf41938dce1bda090c5b10b6a324a05cc0b90b5a04840c9809f0bd604841ad82f906fa0de43b78c4f107a4d2a3b7c5eb013e4c222f5c37d06e2027c05c85eb0a6a374c3b7885f0ffe442242fc37d06e2374c971476f86fa0dc42f58dd30a6a027c05c92e70ede460c3ffc4590ffd1dbe04f837d06e2374c972812106fa0dc46e9835b0032007c04f80b9069616c415387ff08b24bec1f885d10e821bd467045eb82420d6c17c837d06f2027c2f5882f107a2e622f5c09f024202e42f592c9206e26041ad801f03ce21842e782ed05ee11641ee8dd105660ab45d18b7d115e2c4c2309277209917ae04f8519854e4cd2242d169076d048605c84510f2a027c2d685e30a6a048499e8998824316b422885e30a6a1e544c0409f8172027c0908455083e)))) (q (q (q (ReplayFast.packedGroup 6 0x425a5bcc46118fe1b5a009c01316e2428c00990911b5603fc08690e1216a10246408b79161e16d48b88b6c990310248b78c87274e32028b7c5b5116245c48b4c2ad183143860098b5d055a3022848c0132122004c15490e0a27b0a9c5da50e1855a2f32851c013206f0954819cb95055a310a595cb2b16462c04252839f05fd3eb6154932496b70aa45ad4b6b869a2ffa5adc25526c92cbe1568c2c96232cbc57e4b0d8ab648bc4e3c3750af926ee5978c2c9047146462747058d561892365c0ff23ad07ce8b791d683df0c1c365851703de07ca184c2a9268d031610c91e48027004c5b590b50026031418483f7073a1c1441182ad1619208e17f84a5206d1c1600983090a2713ec51d430984aa09265c582ad187103160098b5b055a301a009c9c7216a36ac08689bb018a1024009824906120ab45b74309894a2c441cf82ff055a2c2217fc5b5272509262048dab021a03fc2d9917120560e742d984a527260ab45854013881242d46d5810d01fe0afc9468013183a3054252839f233e1bd438d87370866091422e829f0bf2076429c8512802710248b88c2b176212941ce8409057e1f2482087410db21c6c39b8823077609141248099060e0bfc184829f00260764360834f0a2d03164dd89c7216a36ac08680ff04aa044c0628705171b0ab45b94705873a037606e84a5105d037615690a321722c5a062cc21185a1f4c6278bbd0fd60e7422f90f3094a17047d68705171a1bdc17f830901ba1b6c38f80c5104526ee4e390b51b56043407f8b2d137640cc9a684a5055a2d6458383a521e642e645a86f69377301460183a508be16cc1fe90f3171a1bdc06b874313764cb2596c25516bd271e4e38b24963b170490949c7938e0a9c96f89c7163a09545968bd1a172216a596d333251a2cb41548af115de1c8c1a693ba965b0a9c204810d13020aa45728aef20820e743a086d907760c1c2214b1d938e09545979342938f2c7496f90e108122cb485c89c717a24a345e38bc90e460d345e14b2da27a0ab42798b2ca27b13cc5e94b1d821a260496f90e108121ff44e3c2ad16422cac5808b1d0b660e7425289c6a1c309549b350b98586172c859c55f0be941b66019033855a2d5a808d0730dc61cfa7d6c5c101b63eb2658c5c119613eb622f8b8c9e770d348084dc19e764752667d0b9255532c606d8b8c986b1704123859297670c1c1828d16971b37042194b89a5a647525c3c5c127592dde52e84fd192d25de6588ccf276e0c1c1ce836592ee4aaa12ac25506ca2dc65c182ad18610d9612a8365170e0ab461a4b4d856635da58ac3a508ce10ca0f9c1f3244125be060896e86cb438412a8b15258a11c45c68b7706ca02e45a68b6b96d60ab460b4b4da6e612942338b4d17ea0d345b88bb2969b0e941568b4d161a0d3445a913c86cb4dcc2528b771b0e0ab45b58b0d06ca2e226c3cc3709ee28ea5bbcb7718492e365c682ad187535de2dc83a508ce162c2f64c1f803645a21b2c5b9074a119c1b24bbb9aee119c6c34b25964a4d025d5c30524252c5612a8b2516292d8e1459256962b09549a04af7833242ca45ec453267922d612385c10e3d0d961238b6283ef07dc5ef425595ee0d9412a88a721c211c43b588b126e64f545b888b5055a2db458788ad074a091c06d90730dd6062c0d08a2104ca072c78948b5983230fc5da88c5074a41cc37286f5243e0d345fb48b1a712309a453cb97055a311212acaf726e60d94870847125ca22d412a846126e62dc445382ad16de2c4c45780db034228940cc8f12914f118460e8af91772232406d81a11482065c7894255a6e622d4252937316e222f415688b10172229c0cc8255143611842dc83a50e6e222450886e520e5229e23088a716920d340d08fac914f11840d08f131f5a0d3458280db114d22c69b98b710b5614dc17a88b0917b4dcc5b88461117a2c5405c8bab032e2bbc5758ae520da22825d5ca3326de40ca45ed37316e211845dd80b903423eb445e834d17e122f67898fad069a2eac06d88bc96e3461c074801b04a60b8245acb9d094a4c3c5b882ad16ea2c6445a83a5048e170482c907296e3308c60083a5069a4e7c9d84b63a3ea4cba458c46126e622c458a82ad0332222450d8a1120f6286258acb150a7a2bec0cb8a42962b4f4c23085e90eaa1d5c38d86e7279e07bc5778ae525522282458c46126e62eec15688b10342307c78948b196e22c54458907b16c5307e60f84f71435307e27b888901b628425ddc46126e60684789936f09ee307c5dd80db11954dbe4458a2d01b628da786d36f055a3c329b7d36f15fd4c3e22f8c2f055a2dd2972d0e123ce0ab459c84fd1439479e5ef917b89fa28e21f9c3f3261d43860868453279a169c1d4939897af30746068b299026269c3e645878b0e144a57bd08f06ca2bdc8f34b1b83360c0c8ea4af796362ca48708461054e0aa467e9277069a1b3481d8af70df61bd488f875b0e020fc487182c908fd2ca69dd8b1b97ae11849dc917b16422cac1a686cd20762ca437a911f0e020fc423e8387163545ee1568cfd24ee12941a685b9074a40ec37b86f90df61c7c38c875b048a145c8bd90e2a3cf4b949e24c4d87fe479c81d45eb8bd631329ebc0ef1e3d483e153920ea6934d245e95325855a2f22870c2a921c12f5e9928bd6907716e429e883b08fd) (ReplayFast.packedGroup 6 0x196c009810d08a60a8415988a70b6222a4156861716d922a66048b2918311d4620b88ad055a231238fc2b51aed196e99d83fd1b35144e050908e84ab028481b40dd857e42ca050c25501ba0284454425581ba028428940dd84aa0924050c25501ba02845cf894d082a359a050c0a101ba196c38f8c81049a095450f81210a320ab45be87511745287e05080dd0cb6168445c85188e3f196c06e8255105d196e06e82552612313a242c4fb143107de27c8bec81bb0374050824d0b4209142d381f7279a22e432d82ad271e121425289790b6213ec50f8b09074a2c1438f834d0dee40ea50fc2ff074a286a4bccb75074a25e23f9ca2b16cd196e05085a703ee4f342d088b9185e093406e928d04aa282c901865b0fe62efa391c39f272107de50f80dd094a028412681f7268a0ab424281f283ef287c06e80a1049a07dc5788aef07fa1c8a0fbca1f01ba028412681f71f59287e64080a0942713d45f540dd894a028412682450b4e09549e680dd162e2dcc5bf85c108be0e9439b86e520e622ca06ec2550142091412684a50b4e4f3415680dc91730afc67f8c9281bb2ef461085c1185a117c1d287370dca2e3a050c8b901ba028412a8c28919f12ac94a48b981ba0284454c4fb10430ab450f41ef821a0a8206ec0dd0142144a06ec0a104aa30e2050c0dd03de02841568485882e0ff445441ef814203740f782ad076f13ec51241ef814207bc06e848509f60ab42d885d10e860edc1a68a168ea3174423087509027046c2e84517854e0ab45094485894a02840f780dd090a0ab428b8b75074a25e49608afe8a2f0afc85a847f053e22a458481d9209a1d0438d8517069a2d22242c4a5055a07cc85a931883e707cc1d282ff054e2c020f9c2a71641028606e92030141046e3a0873f0dea411408d8432814303740f780a103e630742d985d1183a10ac3a0873f0dea1b8c87992c124a511fe2d9847e83e707bc06e81f30b6213ec2428a328cb71d442e841f3814207bc06e81f3257e03fc85a8aff184507ce05081ef01ba4a340f98baf177e11fe32d905e83e7037494680a103de11fc3f9905f057e07cc07f861522e2138460d47f39846233c97a83a5202107ce0f984590e8f16b4383c5370bc511fe215845d08be30bc46082bf209a17e414f87410a72076438d93ce83e702840f780dd102616c423084fb03e611fc51641f3a57e07cc51a447f88c213cc2d884fb146a1e444b985d10e821cfc3a386f5208a1c1c27c91f9214211fc23e8143056e023c87e47518e7e1d1c8228707214211fc15981571041196e07f9170814303740508417114203740508417055222e2050c0a119f907ce07f81f2849716c43a840a183de03745978b5b04b612942158c2f263216c493b87f3074a044c6bb90e301fe1d543ab82e10e6e1b9c0ba80a107d6092c32d810296b709545e84b2f83de03740fb87228fe70acc15080ff15fd1c8e5778ae508be0e94820873f0dc64eaa0fbd28d05522f1c391834d088507be06e81ef16324e3c50541ef83de037460f80130fe607dc597886125222e142e682ad09c22dea597d02b16d612941568b1196b22c2c5b4839d05fd07de6178c2b03ee30123f9c0dd1026043415082a50fe62c441568b5a96234f34159839b055a2c445b790e325de1d5a588c10d257e129417f8eee8fe704340ec82551fd60acc22985b117ae17443a0873f0e3641148b190a10696117422441ef81ba07bc58c87f3271907be58881ef165e4d125b5c3fd0812365a597c0dd021a0a8415982ad165e2d6e1fe840916ad2cbe2d882a70c2e2c82588cb2f03dd1fce15681ef83de1fca4d3d19918ea460a3f9cb11267e179406e810d08a60a841598b5b15de2bb41fe87f3134e4f2a5adc10d05420acc22982a924ee2ca45e24b2f90262c649a24b11902607be58c933e81bb07bc2158255183e2c4406e90b510c24afc94880ff170a1734597846116b62dac37d92ce96d71d6c1568ba1273a2e6a5adc461189e3084624933921e503760f7825516b62e0407f80dd184235dc87982b30df20a7c38c81d916d52e0623082a1054a0acc0ec8da90eaa1d5c38d8b6b055a2e8458b8b73094a0e944cc4b6b989e12945b5851696b72c440f7825516b603fc5c080ff01bb2e3421583a501b92e065de8c210ffe23325add05f165f4e0c62a41ef83de095458c8b2d965e2dfa58cc3a927992bfe1fe93a6886b47541a6870b0de610d2409c1ef0026204a515cb81073e25e657f82ff1631204e27d8a47055a28aa3f5cccd05522d9a0f7d03704aa092412a8b2d00262c440f78ba515fa2e8425287eb0b4e093458b93cd16fe0e7c4cc86f712f20d345a947eb84aa2e943f58b7f073e118440980ff23f21bdc36d92071165266612385bb0e3d204e95f82a1162e0acc12385bb23ea425a3f5c255021a114c15082b3174a4ea45b980b51332204a0f7cb2d00261fac12682450b4e09545ad82ad04aa313c5de84a50b7607bc616839f08c21c7c37b8b6b086107be12a8c4f094a0434229844b069607bc5ff47eb96222cb412a8013117a4d8412a87eb055a21840ec8c8718591fae12a8b5b055a09545de8c2d0fd603fc63f82b3053e0764643cb6b221d1fae23082a10566425c3aa86d90fd64d545f548bd821a22f41704b5b855a3152588c25516b62c42640c5a7279931fe23091f921ce)) (q (ReplayFast.packedGroup 6 0x11fe221829909e617aa1b2c46706c9110e252801303e605ac14c8457117a09142cd85a104a609342f187070a16185c221847f0fe616c4391938c88ff22d4156839f094a23241cf84a5177e11fc600444388861212383c01308ae22f42cd8706919316c49c848bd83e60a6445e8823119212149c68eef073e25cc25282ff15d5232645e8443116a13ec1568973146522d627d82ad1471208e60f801302d6115c43081e7002e03440368140888713ec1568a3481bb110c2ca80dc8ffb004c0b582bd10b914661ce8aa68887004c0b58457057e0b74895846d240907ce9e192df094a07cc1268245053214643fe82a7094a1ff4221830705522bc4572839f0b6a484a3fec7fd055a2caa3fecbc9174e2f0c1cf847f8b6a4852184c0db1e4d07ce9e18309117a07cc23f93af12e60a9c575447f855207ce0f98299061222f423f8ae716622c8c2d890ea88ff0a6415687fc86130a649a382a9090907ce14c83092786204c08d84a508fe208c4b982a903e6110a411c4a505522c44578447f9026046c23f8b2b15cd11fe08d908d12e60ab4221430996c2046c14c84a506122d6423f8aec9027172c16189ac88ff11fc17f90b5160d1fae90793488867173426a4365874a41c214cc01308ae0d94122859b0b42094c12682990866178c5ea816b0a162d7c30b87eb105e12949cb839f0cb60eec909819b174a16ec58b465b860e196a3f5cbff189e2ef46168c55060e12941cf85bb2425185e0b584570b3304349da450b857e0b742bb85f488670d942cd801308ae1c1a1ded11b02050a660098457221214dc12682530b36142c2cc881302d64ed407f8299021a1fac16e912b0c2e48141cf845d08661bdc36d90ef077a0c1c18280c111dd204e12685a10cc30a2c2eb45998026115c88485370cc209345b1450b8026115c8848537061a0934129859b048a142c409816b276a03fc14c810d0fd60b7430b912b10460e7c90284a50b3211749e99080902733f40098457221214dc186850b0a32093412284a525be25dc1cf859927a6484c18393c68b3330046118bbf060e2c7228cc5a7002611a48cb450b849a094c2d082450026115c83b92b90a162fec60e8c0d17720c1c1ce85c12426128c623911f0c2a22d414c93b48a17169c409824d048a12942cc850b24620e7c25285a108ae093412988b5276a03fc14c9087101214e422e8bf3069a14645f848b5891644ea285cc151762142c5c34599894a2fbc6018bad15da30145ed85c1069a0e94181860d1fca1c2c3618598904730746288bb91192208c615481388d6465a3a8c1971525166699b91d48a1f030491443bb971243ba1b2c50f0b321d4445e83651b8e36447008dd9073a0c1c23383bb0dae1bcc21980ff14550d964098a2b01fe22d44b9830716fe36dc1b28c2c916b35fc6bc8bff04aa119c21986f70db608bc488482388ce287a409cddd12e636523a8c50f0b321d446cf8daf1ae6129440980ff021a369412a834d20961bdc37c871922c607644308c7d116a3042409c01302d6115c17091d902791d4698188bd13761d444b988228ea32d4c1548cbc8b3316649b98a2b01fe04343f58617073e1d4468a8b9d102643bc36b86f30866119c27e8aae8ea325cc3a889e316920ab45f849e3873e119c28c475196aa0ab460046178ea241b45348467074a278c21986f70e1e185c8ea936d15d929a669484fd1549278e1d289e308ce10cc37b861717de0c0c5ed49e39a520c0c6ba47eb98f21fac55c84fd1a811fae3f58b69055a30523f5c50b073a0eec36e871123aa2bdc8f34599945603fc086859920562d845ce87eb19aa0aa45b747eb873e119c21986f70db643bc1838b508ea31d446d84599945604344bb85990fd625cc9dd8cae8fd733041548b568b3328ac07f83a50fd6119c2cc897308661bdc36d90ef060a4eec64b45998b322d344f1459988ce0e942cc84330df61d6c3c482a9160d16662cc8bc48fd71fac4b98cbf05522d524bbccc3277e25da1b2c39d03360d92515c01308ae4e6250fc39d0b82036c65883eb01fe1b9409d86d91cd124762dc85bb190522c627e8aba91531af436848139a6631a440988fc8ea3367463d87511239229e1568a269027119c658475188ce1cde1d28cb08b1716e423383a50b1617a2330c16b057e0b742bb90868cb70c1468c4617894a1c3c45a8b0718de2c6c6304599995a331c62c8cc12096161e25290b88a3310cc37b86db21de0c1462f8cb111dd142e183850a8a1f004c60f84570a1e05ac15f82dd053e079c00b91db01a20502289c46d0bf1143e2878513055a14642c389731af9161e1538b1e8a27144c57c8aed12e62ccc27e8a168a27144c1548a688a274a0c4b982a916ed143e08d89bb02364cd428782ad16fa2c2c5ac8b691696129412385c1073a4852287c11b267d142e1828d0e88ff0e7c73f4255873e0e946cf411b8026115c23586630cc21662050c45907b1004e0508b710142004c5c882ad187d004e28980130b4209142d3825501424f3445c92f31162229c08d85b10ed617441d287410e7e1bd438d8737208a40ec287850b0b0d004e00985131632095405087511162046c2d9847f08be0e9440988a6823745a45b640138142185c12a80130cb6229c3b588b1023616c46048c19073a204a08dc5b1055a17445ae8b6d073a046a30bc0a104aa) (ReplayFast.packedGroup 6 0x6f24e4c00b0022069a476c8ed02c6057c43c48ed91c205744dc4887910e33c4476815d1391221e4438a0102b62502443c16302be221a5c2c53504212e06227846b088d2dfe36c822e96fb156c2694b7b817a0f0a5bbc5a316eb4d2c22345eda3ea17b25b8c45322112dbe81f83d696db4c542ac852696d7024488b4b6783120702588c10516220132341c2e7063d11de23b81490d052d860a9910296bf155c2944b5d88a24a625adc0f11e212d662548aa48c2316e430890e296af043498343eb8b42167c0869173232d0e9e04a83a707d52d567b78f2896a340b40094b4d81b62d2e0608eb29693172c1484b399f8a0f9c7e64b33a38a013a598c24d23292cbe29a82390afd2cae55281e31f412a9629991808f6b087c3da45ef8a622a92041c4530bdd00be041802e8217114c085480388a2200a594c0a301cd2c8e0e48f648f770cec015804c8e5703c43dd833520aa1cac007800122992c7e2278b1e861f00fc1874b1f88d6126a58ec461212d2c6e43082bd03f60b7258cc59f0b4202ca58bd12b09b52c4e2d2859d05012c4632a861a961313342d44b0782d64542582c39f078122d60a0813d014a47222a4c549116a373a580c2a718212be60108109237d2bde60390ef18492bc69c2924695df28e41a68a3295d728d4518830114652a962aa852894db3fd480285e7200d29a61ba8448886b0de426b410b821610d23d2c0310f49282e6d98a0b1bd5284e5098ec301e23aca515c09501c1287e11c8216942703bc07b8f02941738046b78d95264237720eec50d03b9281665489e3854e2faa285c5a70b4a142a4ddc8db054e22ea4d6c4530762042c9a58453088e042c01049a784aa36246d2492d925a1612131c5b104c6426a4bcc2a7146125de013804c8e8f1d1c7c78f8292e746148934937850602b42d4474783a21d1a497c1cf03ae3efa496c3770afd24762d8904891bf0a9c5f648c98b624a0245eca05187522d62318db6904749d441148af8b8e0a2a417c459207e008406483d8893f127c6774723948a0a9c536449f8e46127a411cd9908ce3682409d3d1125e119c49247f3900a46c23abc9370ea3117c49647479f1e3ee2391cce508c233ba38dcd6d070e364a383c69b0ead192e2e3827e8c2f115c88446138a664422303c5b1123909fe127827e8b5f075c0e78fb8894f029409e449f997a3394665938b19511216230938a886b0ec422343b7854e29aa14ccbfd070e2fa2128c2a7193907de29981a588ae178a08dc1a50236103c1fa88e0834b330464c840311bd046e46d83f91935037608d80dd081e0fe469b4121881a1064489411b9b3e247c2018d2681bb24041fa892a806b004c22b81210b5a00d40b585e3053214dc06e811b049a218415e8c1f25220b745c2912b0b5e1734902845d034a0ab462e85d10e7e41141db939d04a1069601a81210b5a004c22b82990bc614dc08d886103ce005c06e824d183e4a445c285af0b3e17443a0873f0e3641140d293088237046c0fb80dd086a16c42e8873f0dc61214815849f055a2c4a24fc5b1055a127a242c4f9055a2c0c59988a51672064c59b4435973a129424241f781ba4a340fb85d10e7e1b8c9468a0b086a13e45d4443589f210d224fcb6f06ca22ba242d379055a25e221ac8bb06ca2f7214cc035053210d49b982ad11662d140248a28886b00d40098457024216b42f182990a6e05ac30980dd0026107c08d882f272e4e0c1568b7316a62c5c0c988b28533004c22b81210b5a00d42f1853701ba121420f8299189e2bf46108beb17fe315495f8303023603fc6168467148a065c21a4485802605ac24f4299806a004c22b81210b5a178c29b80dd083e313c61088cd177a2ffc62a8193023630b20c9c5c1074a0d342338365032610c2133cc9b18ae036c46d409f86f6027a01ac267006a13e4147c2a72315099e01a84f92509094627c8b3e834b07dc25389a709f22f9201ac1210026115c14c80350b4e1684128824d07b2032c13381a5051e3e6424292fb201e17bc3038ba10336313a303c34d165917be086844a806b2f540098035053217bc09084570c0e4a9c5cc83de8c0f184c91586068c27004c24fc457072e127a2f7c5ef17a9046e08d80128c0f049496143938ade0e4a2f7c01308ae14dc88445eb9b82412a08dc4690f2900d609085ad0026115c2f182990c2600d408d85a70b4209441ec85f503ce15d42f582a28237004c22b85ad006a48c460f82a1053e204c07692910236167c1ec8125051e127c895864a8237004c23685f6806b16b400984570bc600d42d0846d0c2d00d600984570b5a00d41ec811b024a0f3641684988237004c22b91ed0bde0e5c24b4035806a004c22b82c3183e03b408d85ad2782178c2cf83ab079a185c1ad85f10c0e0a6c1478f272032403c7f1850d1922371c06d894c8c0f004c22b91ea806b004c22b82c3183e03b408d85ad0bc60f5c1ef859f07560d6c30b8267051e3c9c807900300b60b9401a8125105900d6089906305c23d547cc81750206027401a86068c2f125c2ba85f28c27004c22b8747024117ae092849e8a2311b424b450b85f641fa242c75116a51206175832888ff284c6294443894a144214cc0130242107c5ea41f389f213ec2798a7e824307cc090824d104504860f9847f01ba1204221829902423ae48158d150c25))) (q (q (ReplayFast.packedGroup 6 0x391a33ec01b1b62022c25c8e1f0cfa39140c38e4700b208942b686390e2e15342868e228cfb387c33e8e2580b6388e1bc8e528cfb08a404581750d6618e486f867d0e2e06e412e8e4b1c9a0b4416285e50aa215ac12181e903be076c7234e1f82a60dfc72c4e1d84561aca70dc08701f6013231bc6371c95077611281dc9c2f1b541c74b9d81122e7270ac54b1c99384e1f383229c23002c7238325097247ca232c229039e0dfc1b983790aa2396472a8e53068e022c3188465072936767088e4d1c2636747234e1184563842709c2251c230ddc72d41b58672073c26081b49c1f36a40ea8e431c9609c48534e0d85ca0d42006c15104ba192435990db21be00340dc4649800e00243244e0b9c7a09e472645f185a217c2704c0f11b61381e1f38db09c0b15ac1214dfd80b2088c3594dd985de46926dbce4b1b6709c471e4d9382a6053c6c98e3c9b6303b471e4dab85ae392a6d4c08b009d36860488571072936765c3854b84da392a11fc2970bca07ec950823f0a1215942b5854b1cb5366e02c92788f6b024411481cd0cff0cd433f46bb853638fa342c21b034e18e4856817502f61c5c0f48e470a9a0a6c284829705c118c602d86308d031a0434281d70f691a160eb8681043e15bc04882328d0312f4199821f0ade024434286810d12434c35d86d523260c8c2a8839505ce118c729837b1cb1364e8c38e3e9b13081c8f74d7f8abe44ec1ba8580882f104420b8da6991b41046464d7581ea03e407d8ea69a8335040f881eb1cc5350672f81ed1e1124864b889209a6f474c7754d339a663bd41b08e549a670d8c1ae8e529a2b022c8828d969a1f242c678c0c117ed16562d58239052a16542d6830d1a6d1d261538a3c8b2b33c46c482391b3a16546c48d9303f61d2411c81e90ad6366c68783630b563682687c08b0e4a18bc36a83908b2b36246c981fb0a6a343c6788d891b2634cc70785790b2e16541b984d30d3e3452699c2391a8235d46c98d3303d201fc6bf91f69a6716ac2d68295239234cc71980f921b238d26bfcd89047235fc6cec5ab052a38226bfc5ab047235fc6ce83611b430a547164d9d8b560a547184d7f8b560dc414a8e329afb00dc0694d75847235d4043807f1c3643b47024d7599e235d46a085ad047207a46c48d7d1b3a387c7058d7f0e62044c08e92ad1c2936760fd87491b3716b48914d93847235f26bacd751b1308e41038d7d8b564b726bac2391aea35f40158d410ad636247078e07067635fc02686230daa19cc6c98e109b2f0d741c84d9386f60e441ae8e0c9b13350411c81e919e216ac96e802b0b5a35fc02687310c36044c08e8627255a452470b4d7f8b5a03dc8e48d329afb16ac14a8e1c9aeb15e42cb85951aea0dcc2694d1b8bce346a6baccf10af216ac6be869f1c4a0dcc71184bd1ae935f6678857906e634562d58d151aeb358453d84fb1aa5350611c85ab052a4acc710801d002a16b41898d37a3e238b2699c5ab052a384a694c08b068a0e5487f804c9a2b345425f84c11c75345671584bd1c5133f61538be299e333c411c85ab052a33f2687c5ad042a1d248914cfd867238ba678c37306820d1c2d6830d1c6d1d2600f80190e9133be007831e99cb073c0ea8f8293d321fc4f480c1132d330e0e781d71d0132b61ba8cac92e349a44b8899e9983330c6604ccd83aa073c7ac4cc7873e42642184cc39986058c0ae8958998729940ad89649983225c446815f10dd32c65178d8b14cd32b629885590af9321e65182a717c91ece3d990ee96fb168c2cf8b7c979f0d345e7843099070d1c1a08eea9903073c0eb8ed098ff07c40f68ec898fb16842d284d298f73d9c0788f2098f303bc76f473b804a1cea305c3390c152f0e0e781d703aa3e0208ac115178531d608b816698df433c889810698d314d4884416983c601ac10a404b809605a2630c93f0716244245bc8b711a7234c061887098bb16ac2d6842497070abc4e64b35947630c40cb8af292fb25f459a8b8298b3043495f4c539ba6004a482c3031209314688a8682893305ac24c49ef83c621823ddc08b0f752676466819b1291244e4f780c11339204e46088790186244a3abc8130eae2502627c5cd050d24de2988557181a15f217ac5ad05e90a0e141893701cd300618c8c009893077c1524c47802e4432615c26d247d30a61c1837b22a5308e2e4856109a908d604481d70ae208d260fc089043201f260ec17f22b930662d69272981b0dd44004b6f88b22dba602c03f07ad3006834839d20f92ff61d2920897f74da415245ef895217ba5f9c0a5014e111a5f8c45907b92f5e2aa915297a301fc02745f78ad20e0c2fb4bc5883e17525e1ce511d7e045c75b44eb961e13ac5688ae109be2b5a5dfcad1148a066c5144bb5832a065c6214b0f977e2f0c56784e715952b965728bb5032a2c3a572c199032e2b925e1c4e109e62b525dfc4ef09f614046f744eb977e37dc2758df0977f139427b8dfc977b13f46fb4b9d80522e725dcc02900992d6e07d8b5a975f070c0df827303112e9e00d80cc974b02740704ba388aa450a5d0c09d02092e7e215811084634334118404ba1ba012a5cec1d100952e6e1f2841a97230b9c1904b8f804a01325c6c05900ae39b233cc17903d619e25c4c059043207ac8574235843208d24fec9fd10fe058c4e04b87830e) (ReplayFast.packedGroup 6 0x1aca0c3c32b21ad01160a980451c79031672d83831cb205d4045817f030e390c72381eb018a06ac6c941ad9c9215c4044838106f2396c72981bf02fe061c7218e4703a6432a0d5c15302aa382a0d3c69f1c8600a41c083791cb6394c1a381d50ada34542408e4e82ef03c46db40df9c9a0b1c15d4093812638f40458e5506e6394419c80871c82037c89a8e5907ce23ca06fc0891c92021c6d58e408127021c72080891c92022c72a91d11b564362022c00301cd00460458e5506ee396c1b98e5106e200341738e52801b0ce48c9400b8292477a001c00b1cb2000c1c18e5a8007002c72c854b000605dc72884d11c7a0dd472a800d0e563902006c093001639640228e4906ea395400184d11c7a0044722854b044205dc72884c7001a393416a833506f608ec12091e10392394c2b586b71c861c5c0fd850d0a99024e0058e5906ea39540bb8e51002239142a582210cfd01160bb8e51002239140058e5906ea1ed472a4003801639642a581771ca2134471e83e51cae0044722800b1cb2000c0a281511c82393424583831cb60dd472a87b5228e3922001c649002239140498e4b04b6011472681771ca2002c72c80031c7e088431d86330d4e435426080df0356073472485f105a2396c14d82c51c8e17940ed855103d2381206fc0111c8a000c71f82211b3638c2049c1771ca2004472280df1cb6069c26081b8808b05dc72884d11c7a004472282210126097406f8e5b034e1acc31990c30c3a437c0dc831b063a06c40088e45012606b402286008373134471e82210126430c35990df21a6004472281770f5e394206fc0111c8a002c72c81771ca2088426386490d66434c86f83330371004606f801102ee39442688e3d0126006c19a84c909720c8c35a9055037a096c91b8e1481bf00440058e5902ee39442688e3d0442006c06f80d906f6394c192860e81bf134471e800b1cb2152c11080930036192406f81511c9a006c11f46498016396402d837b1ca5004600580111cb1152e045801186ea3952005c01b0022391488080111c8a002c2688e3d02a605dc72883e7000638fc11080930a96436c02c8e308a97006c2a5400b8022391400d86490016152e2a58325897206fa005ce4d0cae05dc728809309a238f43248b610c9a1ae40088e4502a60f9c0018e3f015e088400d90db00160c9425c81a7038a396c14085cb0bce20d232bc1771ca2024c2688e3d0c922d8432686b921920044722815307ce088432b90db1bfa384232bc0031c7e02c47018baf0972152a324c0111c523912008c4d11c7a192412e80111c9919260bb8e510cae396c26384d11c7a054c1f382210126152c32490da80230044724865708ba096c72582d10cea0b1232bc0111c92134471e815302ee39441f380031c7e08840498657034e436c35d825d1c82393416a810902d91aee32b84d11c7a054c0bb8e5107ce088404980f1218d004604484d11c7a054c0bb8e5107ce08840e684c10021069e02d837d1ca5004689089c90649000e0018e5b0cae000c72d84d11c7a052c02b81771ca2088431d86b906fa0e0c1bb8e531cb2395417383e7066a0c7a001c1771ca2069c72284c709a238f40498003011639541ba83711cb231bc729400382ee39440d38e45098e134471e814b00ae088431c863b216e1ae458c86bb1c920734925801100060c9406d90aa8d77134471e81a71c8a2c64725825d1c9a05dc728814b0442015c31c87170d76131c16882c50bca15442b58240963305dc72884d11c7a052c11080570c761ae431c90b7034e3914263809321861ebe86281b90022012419046bb82ee39440d38e45098e134471e814b00ae0884049825b0a9618e431d90db216e1ae41f381b91cb20cce008837506420ccc72a454b82ee39442688e3d0126022c72a837506e239643d78e52834f069c264423f8a9606f20d3c4d102ee03fc0d386571c7a052c02b8e510442024c03e90551c522d841c18e58834f2c6463e84d30b4602ca0bbc4d11c7a387c7198e45039e134471e8e2b04ba39341108e2d0972096c72586bb1c920b441b98e5501160b146cd8e47053638fc02b81a70c7205dc38b823f1c851aee1c08221011238b425c81cd1b36391c2688e3d1c5609747268e5b1c6e1a1402b86ba9c6f396c2b78e3586e63952719ce291c5538c614d8e469c5f03c47204e2d803a0ca2715c01d06520dfc72c84d11c7a054c1b98e550116024c11083791ca6016c86d863b0daa18e438b83811cb612e41a3856d072a118c2a841b1809e000c0d84e2980364402268c4d11c9a392c584c26f01d5195e04583771ca9134605482b301560a82265c4cb09a216a2264c01b037d0886110801b037a08842648e5b04563852071cb0901c51326110809300360ddc1c0838306fa39547288e591ca613240e2825b066a195c71e83e716c22c2682b86828caf006c11084c9038a02a413c924e89930e04728837d1ca60b9c1c18e5906ee39541108093003a005470184b906660c84358865520fe041c26480b11c7d180e3d78e3c8993132458442219c8a08a472d837d1ca60e0472882e7070639641108e47043639241138e4d00f2024c00e801520fe0a6c71f842d020e195c32e86c106aa14249508e4302ee00a43014e238be61674293467590020a4a232c4bf0452073c0d986750daa1a9c232450d8a1a)) (q (ReplayFast.packedGroup 6 0x22fa4f8c41508162f6a4b8cb0d17c924864b8892113e202ec6094abf957e13ec2828ca0957f46345334a41811219e2489ca41122602f405d8c109483247c44280c3119902ce05988ce88ff4be423f4223844e088c7db4a1f927a23a40af888293d30df422240e5815603921f4c3a508ce0fa22d8c5b50b6232124e4c6070b823252342c2a70991038e22f838701c50aee2a48ddc849f050c342415582aa0aea0dcc4e9037106b612781ac935b16e49bd491b80b2307a48bc53116d91b0600d86c08c03115430046598b2e1962479c1fd0479231e2548c22916301fc5c748af84722e12416c02517a11fce2988b5e8f6b14d450f47af88a245b239ec12504591ce62988bd68e5701545c646ef89ea22c2360c01513590d962dc83648d7702248ad40dd87ee0372276c4f909d91ade6958d4708c634ea342c08118e9033606680cf007e200a340c14b174919fe01d82ed06210aee11582ba8127029409680928cfb148c830467582aa179c9054673a4de402232ec455083e125a32cc59d0b4a08a232bc0cb0192233a324c45d0f2918ee2298b508c6f118c93046318a6a0bd221fc5a70b3e324c21f905e8c1f43a493d460588de44ea18ec53504720c7450f44839ba646441c284828c070a248d64601883e0f622fdc41f01ce028c05692a68be303ac3c692be8acf115c416455188ae420a2a5c03f0a1b061c188449988ae1262283c5dd115e1752268c40d0e790c262028308899f0c3477644cd8ca21baa264cc3f17ce13f452044659ee203c47954411a59203b21fbc3f70243100409043f787ee10142088d1c87ef23c41fb88f2886b1fcc9cd8d1f122e100c6cc427384e63504730433381b6099213bc03f07a609da193cf6301e23c5a192c41f0bb90c8e1fe927a863b06840d1853521f10bfe5d98d25060635c217cc14502cd0a062bb85e284f3172423685670be509767328f2e831f09740c78a8c84ef4b64189427380ba350478381f51e35098e5ec830717b5063e0c7825d060229e212ed29b031d08fe4f4823f017a030c463423f923602ec6054235807a00e409f422d814a0442114c2f3065108866eb84fd157d07ee54184fb1ab507ae28284f915a5076e2a48dea83a7074c26f84e914f1074e53d84f5159506e627184f1159d06de29981e3042906d617c835a8363073c0ea8f8a835b4afc43082bd015247cc14341ab8aaa2d620d3c535047216120c3c01d003203320bfc45f189905ee79280ef1dc905de2308dba820b1e3414040e3869a4c4c5fe40df970e10d2062c0db080a098a029c4a505fd011629981e30a5900360aa8708800b02340d84003810a0d7c21681050cba1964360862b069e00140314001818a3944000837f008a3962000c0531caa0314728800d0002391410d81cd0112000c727802b067638948834003818a394417580531caa0314728800d000239140e6808907020de472d8e530ade016c19484b900061a147264053818a0dcc7284003801a0004722821b039a022400180532189031600680890002391410d81cd098206d2049c43b022100060008e5506e2394c06280931ca103160008e348127000472a809306ea3962049c0011caa00341bb8e5b097a087c02287388003003411681d7068e024c0d68e510d02396c062838306fa071472c8e5304b606ac6db83e701c61a0c00086b90c460042049c347001a15c40eb8385045a024c72884cf0b0629fa049c4b9068e00342b881d701121a0472d838306fa158c72c8e5322161adc86986870da6368433984731c8205c41638235046e391c0f49290801b0034724405384b609746d84011866a36a2006c003001a12e40dc80111c8a1a7c0e98e430052069c72884bd0672396c027837d070618647298e590d5e1a0c72583e71b66381a008c00d097e130472d83811ca100360018e0300a600340e781d51c8a390c72590a702fe09cc13890bf04d2024c6ec8e4f06820044728914f02ee4abc72040119c9e393472d837f06f20dcc72c85fb1a66346a006c0531cb600340088e44801b05ec0298e5b0006076c7288c7d030e39541b883751b3a394c72c800d214e390c0db80ed01250036173800d0d6a1a8c02d83391c06096c0d58605010e024c720827901be4a2a0c3c3390006380c04581b71c86429c0bf85cd1bb2393c0c3802b0d72188c6d441db80060dcc1bf83271caa39640ed8023004206ec33e41db86e639541a3856d011636a431086230dde1b5428383950b9e11cc23a84271cad05ee0bd8e450d3e390c0e981b71ca2069e1b981a71ca9074e0018637012506de19c8029000645640278e530c320dec3578e590646384c6db8e0682f7014c72d8011845200440da8e5106e60dfc1bc8e551cb2394c2b683470c6211940a7815502f638fc7188e4c836b0ce42ff40118006024c00886b7216e06dc076405386ee3954045834707020df41c18e511ca63964885805b0d6e434c35c90b70c4606d40dc91590052390c34f8e4523ba43440298e4d1c8e159414d8297254106e60e781d51c8a1a7c72141b586ee39541be8e530702394488586b90c461adc85b90d300b60e0c72c83470116380c2b380531c8a13340da8e0f009a38f472592af1c5d06d60018e03000200ac0148e4f1c86429c0bf8dd904b609dc30140538006073c8ee81b500a6393412d8e09058a0b5472041b1843e) (ReplayFast.packedGroup 6 0x329c4e789d307fa0abc5ee49d389c2352a4e7c15713a60ff44e74ca784ce0afc8c88157023614d45d18d4907fa34ba581c2ad16053136390863113a1303e318860f8b5a116462643fd87fa183a5fdc4ef1aa522e645c8db3055622e25f9c5570af922e645c811b04ce18c431a4bcf968a0ab45f54b37855a2cda45ccdb11365099e1338b4911722ef41578ca8934326841578ba89693276c1578be88bef17dc2fa48b984ce22e427b895a92f31c2c37e93ce9173099c5fd45a197e60332133c9792462046c13389790b4240845a488b892f7050401d91408b430afc22c897b024a41e482f85a119fd25ee1ec859f117125e613392c504ce25e44bd823d24b525e6133811b08b216b42f18bcf2042496c0ff8978979f099c4bdc16b084d25e64bd82908cbb0afc105820524b6049c151451d85a647f225acb5b1eba03d477d447f88fe12d41af835d1d2112d67ff83631d2911fe74b900d06c2400221ec2912181099e23f843d073225e46538c9f192e4dfc9de811b0cba325c64f8c9b11b6147413383ff0ce212d479e465d858647f225ac11b07a632842e184590b5a099c3388f3109be12d46518f0f0cae307487d84d906f2097228ecc9f11b60ffc22c8c0f1cba327407f92ba887b11fc08d841f05ea1974650843d0a6e14749e0443d9a36327422c8c97083e10f422e8c9b074a0bd42998bcf1949197623f811b083e413c17a865d1ae214dc28e828a9ae3117408d841f1a360bd42998cfd054e2f645ee8bdf09920e945e7c4a5179e14e49e082c3210d303e0868c0e880b356447c84051a5d11fe23f8d71194111fe153847f17c5197640083770cb910f621e8800835b1e3472e411b82364b140d64e0389ca2f926f5c2af1341378e15789d2995313dc5184c5397a24d7a5a1c2ad16851a963868be28a2327341578bda835b046c0f986a50a220afc30a81ad02de40820d6c2bf0522172c1268861035a47cc91946a5823607cc289c2bf0a25144615f851113d208e40098d3b06f61a924f4c2bf0abe22e42fc859d06ea245c62945138abe144a4bac2af139525c615789d4926f24dc15782b115d124de4c582ad12e91446212849906ea144231dc46b13d1144622b85108237364c654811b12e232846f58bc11bc616ac31d8c97193a34e449b8ca4995337ac4b8811b194232a42708ca3161a14c429a89e3802637b24b8cdb112e216ac08d8deb13c618ee5b885310c75278e6f5897119fa4d446b082a717b22f7c69c84c892e3278c6f58cfd054e4d4429a84e112e137c64ee82af17d535862ab8aa503c616746b04dab8a6a2c3208dcdf11bd632846d585ab023637f46db4df19bd636ac6d885ab1be237f41f892309be316ac94482a9167936ae6f58df1194236dc6548dab09c2328a6b0cd610be537f622b92890f1600d26f8cdb11bd636ac67e89e3054e13845f24dab88ae48bc1ba8daa9bd725e46538ca109ee296a6f1c2af13652f4606180bd117525e65e88cfd09ee25e228ec2c312f614748434ddd860e23ba6ecc4af1549183e22f860e9ba736c46dbc9b31b670abc5e04db1854e0aac4c54dab884a14424ebcbe5055e275a6cec307139513761bc84dc9b37058c47c4d998d3242226c9cc99054e2f6a6b8cca709e632a26b0c37b225930a62988c289a8313ec2708a7a9a7714c42ab857d06ea388a69cc34d060e0e7c91883f121de1b7436b87190de6110c9d18430976f006c5db4561895215842974d2b83c63e840224b5796ae020a68ec5a70105196e693865b1ab1346e2e18451083e11ac21e8cc89a2b15845ac4cc988d617ca4f4cc930b3e0afc2fc844f13d1145628a9197132b077c4ca4c958ac248b2642c12502d91e5e1368b868c5b05e4030862d0f2d10ce16a928a837706ec2194c7fa3fe4ba263ac2e3061531be7d981c91fb931363c58012987f02f47554c3b88a2470a617d3d71db9308e0e48f1483df0acc0f74c1f80e6013260bc14902cd304e22a849695eb14cc8da91b88e671ccc9ba8af498230ea48214c0f88de2d7256bcad7181e37c427e8d60981f13c42728d5895af2a0456884e315ad302e2d285a10b4e48fc26c4b3588b20f7a4bec97d16692d866178b6118492fee4ea8bbd855e2f8a0f9cbbd03e64a7c6ab8be78a0a2b3a5decbe71ad62ef45704be7a53a4a7c27b8a8097af329c5e8c2a717d12ece02a805b1ce116c62d985b0971f37846fd8df71bea16246ea499b8b5226561d883af004102ce2d180b284bb399412e8e6706c63cda3f9ccc9054e303a21ec377092d06366f681e3031a10f42548bb3133644b495c8994887b06346f681e3154a1fcc2b0843c831b37b40c68ba4887b2ecc4cd418d831a37b40f185a5058a0a7a0c6cded03c614cc21e8ba509522ecc4cd8559031a14aa21ecded087a2e3c97b8bd1133614044aa4bd19bda06ac991443d9bda078c29984a91766266c21e85590a55265e01c81a2887b12a46f681e3049a46e42998995221210f47d74995932e4bdc2708994831b078c299835702d200540c64bb3932e137c4ca4ba5954a0df40224b8f8b5601140f184370b8e09345fd904323712e361e980ce970b078c8584b6d87c61a025b0cc3b08ce305a5afcffb1bc52d46230845f1a712c66820904725b527c663f80008433016410c86b2918716842d284d4917f22fc4f893a5180d22fe45d88c3080e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35ea483c90700922a22486cc791e41234646881af12191ade6c086b69c2744ac1cc4e11a4ce072477f474f89b61d3c6aec3491ab934de0d7887e9a6734cc69b8ee89be7472c79e4db3929a253c81a89509abb0d046ae493d88b20c3206fc5550e72037c2f7490f91fe23bc1c588f684fb1e3413e4909921e24f41c489089b170de46c54c4d925624d423389508833313420c490f870e0e344874db19f9603d478b44c19b6212fc260900a9b633f1425e8fce9b170e042974d81868a0cfc7ea4d699f8a0cd47e44d5f895e14a26aec347204d35466a881c9039a3e4a6a8cfbd03a23e1a617cfb303a23fca5a8cb51039a30ba5a8ced501de3c6235bcfd706763f6a308c6110d6e2d446a84d5b804e00940004c4da5463132654cdc31baa119c6fd46738ce649bc73b4c5386fe0e044004c4d9abe35b25d5c4a51755249e9289376883335746b44401883210044934c0b82362fb22c6c58d07812dde229810d16ed19ee8be844322c6089433d4c0987524d2c5ae4b21978e0ab45904c0185564ca25f3c15b10cd2ece15593588b331b042cc4873854e290a422c87310892d1e155895496330abc9474ae7855a22b256bcd8b1962065c57349e9871a36024e4d155179927165e88c5313150c26075830890cf27140b189fe8b6727a497e886719cd12ae2558ad6895b16cc4e443e98b720fa20ddc4ad03752b6622991c08d8300743604abf8236356a507c057176509d613a80e4826704cc1e880ce8097021c0254003829e000a0b4c53302d127a64df887d02c627ea482c2ef061d23a618289048a2f145c90844a782d6115c2538b068e671ccc85e8b46919723a415388ca93a74b8460447078e0e0f52431c53d13592156431917d10a9273e0748671075a4a9a4b9c0f51e4123266549359137d1dae3b588c892a700f409c47498172112239fc59b18151c861cf92088bbf0abc15689528ba317444a982ad12a9174615782b1141d102620b84088b6b254c1578a0e8b2b4c741b64211847227a2062cad90421014e2558053018a165422c85ad0b63173c81681f2818b03142ca85cf03e6291c6e94595818a18d42d883f11c2a16522d8c0c50b2a00d43524595818a25cc4e741eb852246b2062c0c509fe13e45f340c580a603140f5851388aa14d48a141eb83d613e42ca41eb818a069c1c280530e4236ac27c85051c222b040f58ab50b6a104c6d940c59c2613e42828a3d0b6217442ef8247020a13e428285cf11320a4428991ad03d60acc0628aaa8bbf004c2e8c4f91be516c627c8e1087ef47bc5834121855e2562029c5cf03e6014c58685df0236048427c8505020a384454e85b5245e17242ad8e0508ba2aac0c7923f18022df2029c5cf03e60fdc0828abf0a6a014c2d88d5b1a5e31945238ca1056a092c22e84671a7a0aac98289d48b632afc0298a470b2b14143a4405389f613e453981eb157e313408284f909f6292429a85b10ba21cfc8228e0f00a62c643c489d30a72184494485950afd014e27c8db1264e32941ce80529c1f13e46e94c4d948e2afe6268e0f0d491d263a48abe9c2b159c0094c4d89f213ec01a8c4c9c2713e42828a2105522afa708c10514a2141463248cf82d6004a26ac8cf09a9383e28284f91c0f28841568a3c9be714146f8ca3d055e259a6f3c039007a05026cdc3b7148535065218c77855e25b20afc9fd02b6057c49d4bfb86f602e25afc2af12d12b6698d821294df117c6f34a47965e0ddc0d34733854e2d1a204c9390812246226ec4dd0e65041608284aa91932d7c6e6473395a613bc6f944ed89f613bc9688c3c89bb138427d8ad8895713b46a084ed17f629e2082cd2d09560e5c25581051a5a173446484dd00261cca26ec53109b912ae0828d2d034e12ac12682bd257e2184948878d189d1cce399897389f213ec626491d80760502464c377165d134e2aa84a9154a37b2255c5310aaa15f20fdca47054e29ba082c24d1a5a07ec2ad81eb0a720414255845d12e623220fdc24d020a366c2e685cf0956109c2e7829512e607ec48e837f09a5247622c85a30cae0f62255cd2d245e04146cd85ad0b9e0a542138973095607ec703845902160ea44018c0518ed12ae2e78295084e25cc80b41058b9e12ac14a8df1049a34b42ad81eb07e214e448e82b30b9a0412705c78d054138260788f249be334b41cb8f8c8957366c69684ab0aba17346f884d2895711542d184ab180a0c4421c4e0783d6184428284f90ed62b02702c37f09ad265e1088997042537c61b98f8c9b37173c06e84251be107ee0b98f6d157e330427d85051b3635220f5c1eb03f537c61868abf0b9e0a54801818f09f6141467e4c05980a0f626d9c46120dd36c666984f9193535c61a580829aa748941c192b49a5b173c0f94105820a0a8268dc24d05421e341434ca985560abc5e64ca7854e2ea2626ca150562256a5a2c2af0991158e2b18b5893a71cfc822810d0f1211748cb85a72585184635b846108ce34b2307c0db0c21159e0b58567093113762b1924506f2454a1fec4dd22a5046e08d92c51171099e4ad82af1461046e133811b11720ff44e98b450a26183c15889dc93a70ff4133811b0c6237c21fec8b904ce046c1fe8513181e24da4e7cb3d056227521fec26702361c841fe8bdf055e31321fec11b04ce22e415f919102ae14d45d186310c2a) (ReplayFast.packedGroup 6 0x214c293824902aa3ed47d881bf1ec109267ad8f9f1f3a06fe23c824882ab08ac0df87290d460ae40aa81471ebd06fe115854f0a9a179c25c8fa9037e131c7c44527a3c604a471085e284fb260c2ac886103ca260c39c81bf057a09f429885270b3a29d2429c853177d09f615e824d04f9260e93681f290a7260c5da885315f9276e4f7926d0342246447f443b887611c24c1cad1176a2e5247fc9831f4d080e1018d2d1ad50bfe2338706840723fc17f8d4d0406046c6b68bd717d249b463582470c1e1c1a17fcb4917ae115c5f4926d18d60bfc3098b4285ff355c6b284a517d2046c6b685bb048e355c383856707e2107c69282ff2759080e5f48b430566080c7188d648407046c6b68c9b18d62fa415789db0566080c151810d1a86355c68b82470b7612941a687070dfb0e94233913e8407355c08d8d6d193631ac5f482af13b6345c1598a7f0332091c2dd81d9170e078c6b286fd1a4a0bd40ff820317851bf625292ab0e161bf43069163073e0d2c5ab8d42993749b45eb47078e0e34ba53ac24d1c5a346a383c7071a62139453a4bdd8a62078c11c88af132e06145d247079a5e1c1c69a84f714e91c1e2ae8706966f12a439c837910791c1e53a8bdd0e0e2cdc1538c9a966f2f745978b368e0f34d427b8d2e84c316ec383826097cf0cd458949dd855e277214ac28b0b8e0a52589cd5b00990a1e2ce85a5050e2c4a56bc1d7039e3eea4fecb7f1b31219e56b8cb1179a0654593415f93fa057c0ae8ce88ed7219c0ae8be719d9195e32b8bf08a9315243b58dc49c7b0e7c9954e3b9aba0dcc3d64b5186822d4271bc2bf1c6137be8dc85a5008935d618392ab0322069c59788af0f6a0e1429c81d900ba4f3c8d9836e8b37043492c859b054922a668988a9252534de62391ba9a270d7439a4d0d8d564a4a677c6430d5e0f9c677927e846b43ec11a45498ed61522611cc231f2207440e68f04964703e459180f51d55284e6ba8a1298473e441f28c231e11342e4768924848708241214c6186e6318263dc0e92742005400e8c7a981b3b640778f1c96a30ce47b94ad58af23032438cd3710e12aa664080f916a106e65548503037213f46f74aa98372074c56a4a4f949e036c5544c5f90a20f6a61fc25d18be29c44e58d0b1a2630fc6864e359d8203bc78045d98b8e1762717ce93065e3a4270fc37f070217ca703ce071f29383e1bb880095e7172c1608af296eb114c5ba472f8e5e0b7a4cec99d11650a0e2cf828298c30dfc24d4b8f9c3e2e3a5d7cc61129d2ba62309095211527ce8b29093211527a64f4838b1a211f7e23e87df256d056e0ad89f293e347a487941978332065c57441f5800227c40fa8ed691432ebc4448199114135c691c835a8c97192c9644d5f8f1a2dd2141c5a30b4e0a0a665c30517dd31ee18883da98130c343054b019602332a5d9c38720d52ebe0cd93c8970b14e48a949fb9abe14b61be852c92ff042415244d380a6173c2698d2d165e155425548b586e60dfc902467b9ae219ea42dd0fb1169134e0d084ec831b134c15384d300a60b1c155818c89a7134c15784fb145e13ec27080531232173c42d8e350341134e029891909c213cc27d8955055a25b44bf84d3138125fe4bf8555165e06824bfc97f04724c6c5c249c98696487a48cc919176613b448c89c8917322e465543c1860e0f0248cc4ed1c1d0ff629885ef170e0ff243ec8c5055e21f2487c9fb055e30c2474c90b12320c0447c48c791d231ea286c3d9180a14341eb467588a2302231bc22b0ce9057e163815e8b4316e431b456188a216848524287975e0a1a275c5cf020a014c48784eb118e2e1c2b0490f9a76155c29883710af913b627680530b9e019411c81f2895f114c2cc4169836e019c5d285a5095e04248dc411182d238bc487801518762e942d281112371388e15e8e2310c11db62d6876c9c6b2cbc2aa8a3e9c6334ac595c37d165538ae29c8b2a8edb14cc3b644ed820a13b42e78e2b00a5381e1978f968727087c1c944ed89da381c2708e3094330ab450c42d985220b62719c531002502e61ab80b89447066c5114e3194460ab451f4c078be60ddc913410f88a2043c6044499884a126257bc3750b030e0c2c04af384fe4b224c9cc0717ea2f841808af68563264c15882af15e527961c389e49c5f05a401d81b69c5b47cc9ab485f87fe217a715c0df03e532566e18dd51bea2ff46c64561992a0dec2b04e29926a0d344884e2586ee0dd42fc4e2383fe43921fec5570b9212a41fe4e1f9b1a37541a68df4918f231c5874235846a4c426d6cb871e3135ee2e08d7a8bef0b442fb40b38b4a02ca28cc39f0a3120e641c8dac9af741649bb4c3f835e036c61f49e9871227a232dcd7b0cb527861c6838913c117ae18385ea9c2b36b42058de0921f05a401b81b6921324244874011805200426eec0f11d5110164f88ec684fb09f415044018b9e10042024d8ba30e4b0a049c0932585097669980ef04b9196632c8d8a84e703bc1394dd78f5e1d5a6cec9cd1b3a27526c0c3410672406a63dc8f11bba23e24b9c973092a31ea1acc10d08a60ebc1ac844a897f12fc25e8fd085f7167c2ce82fa9af735ec6d68301060a36326bdc303060a35ca4b9c9731ff1235e1fd88d698f3057c4734549a1e2375a15dc307123d076e2a481db0576117c6e54a8988be)) (q (ReplayFast.packedGroup 6 0x1ec7e5805f1f920cc406a8706825311d4085c37f1f9903561f2809d96523c5a03dc05f1f92000c04e807b1211027602f8fc907a63f0c19d83b5000600ac3dd861b0d1631d41858fc505ca245a03dc3d31f86000c1b18e83050a00dc0369271067626ea039c8e1054e230202fc05f1f860dc41b9837506ee3f343d78073243a1844400842680e73f347e28fcb065a0f84383406f800611c43ab8fcc80bf0dcc1e983770bba00ce26b84aa801b3144458400380660c9c7b180031f9212541cc80031f920034027c33900230dcc7e2400d80063f2400883731f9e15ac0068e8300fe01540018fc9064e3d8c71384d7098229ec2d784331f8218dc017c3751f99004600183771f91003600883271ec600340988ed3026a000c7e48e27004e0dcc7e2839906e20ddc8958fc71f9e3ee425e86ba80230c9c7b1800d02623b4c0018fc9092a03e47e5400d80063f241938f6302de12547e58db101f200bc7694003801a013c00183271ec605bc2488fcb228a2712006c04f000601bc02783271ec605b402f807300f60b1c7138003001a3f140f485e321f6082c7dc87470462004202fc04f000601bc713800301160b1c87d85e31f060814105805e809f00340018385064e3d8c09881351da635a40778f17009e05c404e8fcd026a027407580e715e6042c308409d81ce03ac0568af31abe11c202fcfb90e8e2e247db404f80060c9c7b181311da603e47e5808b024e3d2409a800d1f8a389c2458fcd0bc6053c0278fc300761d348a0806d00223ee4102861d04323eda027c003064e3d8c0938f4902623b4c07c8fcb09163f340a78473004e00341c28d69012e015c7e2804f00be3f1c21688a880bf0c9c7b18003026a389c2f1808b02623b4c0938f49012e044c3ba82351f6e1d1c3e784331f81013e171808b009e441c3f28b330c460d748ab86d51f8e0e541be85411f9d003600183271ec600341428ed2805f00dc82d400d801a3f0c0778f170f1a3d2471380eb05060cec1bc87071f8e0dfc7e6844d023610b46a384631151003600183271ec6389c17582851da603bc78b837f01d61e341418379254a3f347a4844d1f8e10b408283470bae3512001c05f1b6200347e1802f00be3c5c74183271ec6389c0778ed3007e10cc06a816d02e23214089848b1e923f3404e80031f8e0bb48df40d59c4e0c9c7b1800d1f8600bc02f8f1701de3b4c21983d3007e04a48d680d4825300bc1938f6300be3c5c71380ef1da610cc7e081511d0602140b78113024a45ac7a4809d02523f3400187cf1f8e3edc28f81ff002504a6042805507060dec7e78fc7045619b48e7405f805e00347e183271ec62ca407580e70f1a3b4c05580f91f96017c212842708aa04a413d82a0825309fc16a813f02d9017e073801d002a03ac32591470bf60c4a019cfcb1b6203e4431402f868e00cc0898e83004a3ee40178f830e8e446487a8da8805f00347e1802f1f8e0bb43e8402f864e3d8c741835f0b5e00ba019cfb90ae23ee47418085064e3d8c2d78347105a256c31086230d0e1b546d0839108e6017c0b982c7046d00be0128da90c36189c04280630fca044c0f3400d86763a0c01783271ec60d8c7138433001a07a48a4862f0daa1cd4239817102de0c9c7b181e9229218947e08e27029a088c11581ff1f9e178c8b5838306fa04a47698fcd1f8e00cc7a4414d9f82021402a870902a2053478b8f4901521042006c363010a003408987a50c5e1b541c8856b047900361938f631c4e10cc7e0836303da1b3c33e823d010a01541c28e2705023f3c1158709001a05440a68fcd1e2e3d2423492cc85030e0c1408491092d19f6193816f1ec507b639a81e788e605ba017cfb91d0627341b186290d7e1b4c392802f16d607a40f68f831f9e3edc0c0867d03ce3f1c2848e0c939b27347dc432782ae0c9a13ac147028a3f0413a8f168307060c0d149db86f63f1a4e6c61d105900463a380111f0520b60eb882c938b03e4769498387a60bac187497586723f12220c4411e910c9e19380f710c5245e1bc8fc690c72ca4769485b82860514429cf490f1a3c5a3d9c10d15e91dae2e284248e9709045e1473992be28d405d88928e531dac50f415f82be31e22c6c4b70dbe1632382c7b316391a8e0099191025240b218ec16b08ae1ed46f3831c8c8f0ffc4f8459d9be22b04555859d159e2b0455586470e021c0c37f86f50e86411443189ad27022b3429c8acb0a66454c1a5903b156a114c309927b15a1191e5678ac11556118c3af8a8c8b3b0ffc44c45858b7214f459d449d90b6068224bc49708ae127448c931b0b3a1614323872900021a8c7768ef706c61c12394c49708ae304c067470592ea2f62351c49d0b9e304c06e464798260c322cecc13061a35722c2cc13092e115c2c284571706115c4e245598ab216164c58bd117b515664e289cd017623c224ec49d092e115c2f0858525ee08e447f454f855e282224ec4970bc212742c285d50bba171c323452798463542292c403213d148e231874b135910661728361239a1c14031440589020ca41b9801d01d237ca139c4190bd107d613981f508090ae600b8ba684fb01648944249885611c20f2c155002506fe1bb8383093505564ed886104fa148c29289ef13060684298856b03ca4afc15e926d0a120b1c12d891706f20dec1b884ed240a) (ReplayFast.packedGroup 6 0x3f0c01d822500f5004600580051f9211e40288fc7000600c2005c01100163f0c0288fc7000a052402d8003010e01a4359401180163f0c008800300ea0c648a783770981002e027806300a23f1c002814900563b4c0018027010e013430c861f0d5e1aac005866b02ce0ddc1b98fcf1f8a0b9c3418b9108be151c1aa406380563b4c089811d22be3a0a002cfcd06ea00147e58fcd00a23f1c0158ed300063f24016847b1d060e0c7e7802700620d1470d8d291f8618642b7803b0cee3ee403691db226207a47db8f8302f20772002cfcd06fe00140178d68800b3f341ba800300563b4c7e68027010e013430e8063005a3a0c01d807f1e2e0514002407f9f9a018c0168e8300761c1c1bf8fc500a23f1c173800300563b4c0138087009a186435783210b7a18741f8805b1c4e00140a18275028e3d247e080a9230e0e0c13d8fcf05de130c01081750bfa026404d9059074d00160288fc700b600147dc83831f9e09f403dd1db1f6d00b60158ed3023a00b2031c37500a23f1c1bf8fc505ce3f0c03f80630da201ec190805b1f92023c6cb808510b618ca042c54101a901fe7e180511f8e000c239848900623f2203dc0511f8e1ac486986d300c611cc2448fc9011e0d741c7406380a23f1c03183751f91018e35e92930856046c238405186e23f240318003010a3f0c3dd861d01160144741807b1e2e039c3c680151e92015c03f86b306fa3f3c13e821f1f6e476c7dc407b812e000c0428fc30f761864321927f00f5025e01580971da50146042805106e21e3478b837b1f9a00ac7698095010a3f0c0018fc900c60cac04ed27f07ce193435c9124810b00ac76980030cfe3a0c1bc8fc506e23f24016808502323d246b48b130c321e3478b8cef00f500b60158ed3012e00b2031c3791f8900b604e8fc9010a00ac769802d0006018c7e391cf0c5218fc06383b50619018e7e4808500563b4c016805d00060de47e28d6917ce018c398409d9f92000c3cc8fc2812f025404b885280a300ac7698f490232000c7e1879900a101fe0a7807b86f63f32031c61b0c7a44da02fc37306ea2ce2028c3711f9100de04682ca80631eec87f8d128057027403f8fc500f63f0c0318fcb0062000c01b80a51e92017c01580510c32190c085868080bf01ec7e18063067a3f2a01bc07b1f86018c7e5833f014e3d2401b8f6300f63f0c0318fcb0062017c23980030146187c335824f223a3a0a01bc07b1f8600c402f80d31f9a123401b8fc881a7029c7a480631f96017c239800307c62db432690550de2187c20d83b50062000c4588d7d1d05029e03d80630062029c39e8803019d029e0538fcd00c63f2c1f1807b1f8600c402f847300063d8c051861f0d5a106c1da80ce814f01ec031803100be452c21c80ce814700ac70d407f80f63f0c0318fcb0062017c2398003065a01fc1da845507ae029c0518f1707ca2e6c37686af0c8633bc34186811f9a11047e340a380be01fc22a807b00c60f5c05380e680ff2ca478b803100c63f2c03d8fc3065a017c239800307ca449435a90550d5a1a0420e8f4912320294956407b80f63f140318fcb066e018c018915f1d0601ec7e2803f1f96000c45886190c3e190c356807f076a034c05180a51e2e3d241f2868080ff018c7e5805f08e6000c5cd809c80f700fc3a9406380f6018c4c18fc280c7017c0948e83004a01fc00180631f9212542448f631f9a05347e382e506c2045c7a481ed00d21afa0f6cfc700620d3c0f3c42b0459045e08b8418829b0de403d41298062451203dc07b1f9235a40318fc307a6018c7e1808b0062017c239800322be0c3c74182ed11623f1c311835f1c2d01ee03d8fc300622e3203dc05f092a3d8c2448fcd010e3f14001832f0056013430c8cef0139018e018803780be11cc001807b0f7643fc39a4031806e3f0c0188e8302623d8c0958f490286017c08984730006021c0a68166806f00c474181311ec604ac7a48143006e044c02f80630ea63f1423980031c4e021c0b386690cd618740948f8317722e7419b8fb91f9645042584129a3de36241008fb912363eda031c0311d0604c47b1812b1e92050c02f84730006044c7e4808f02ce19a430e8e2700c62ee47c1874d0349018e0188e830262079c02f403180be044c23980631ec600c47e481e700fe000c45881290c3e3f343358c168063018c7b180311f8600fc0f682771f9507b608980030ea63f1419b88b10c3e19ac23b802e83cf489c1bf8d6880c7044c02f81251e920274001814b03ce123424a8fcd1f962db43228655174210b403141e782063f2403f80030c4a18648e788b11f8e0de46b4403180fe017c0188fcb16523c5c089847300061e647e484951ec60be40a6c66900d3187485d403180620272031c3711f8d00c6018811300be11cc001806907ca3f140f381251ec60be43338627029a018a0f3cf490062044c0a683bd00c5040e329810280d300c408980690d6a18ac92680631f8a05361b0891680d3044c02f847300064154335868105f23d240928f6280a3000c02888b10b5e33940348e82801f1abc321831f001e0382094c08f000622c430d8627239e276a002c00501ab0e0c7e7407b86c64514741405f80be10847e5843500bf000c02f8fc900f63f2c1a280d511ed042e1f1810a81ab03547e2805f1f9201ec0948fca81ab))) (q (q (ReplayFast.packedGroup 6 0x2a845588203029a2b1c0ee8ae301722a420eec87314d62ac4550814d158e080c2038a431aa6295c44d80eb08422d3201bc147006d0656284805282f315ec12040b986022eca055c37b017101fe055807e82eb14c45f94153882e38520a6cd9b02ea35045218153029a2a820a9cab118ee05e4570845702a62b6c1ce926d14ae2a4456782470b820c1c252921307f2226a0bcc2af12da115c029815382a605d62698ae082a7184c4534149a4da2b820a2c88f02361c1c0a98a490b82036c51882471506051453980c1073a08bc1fc8b7f0dae193c34c86e50c1a03f4844826507da021c15b84c50bfd05160a4826702ea28c40a6814482eb28c40a98a490e0e099c0a48a7707fe046c54192d714e61164607820314e20e2c15680a7142a184c53e4167873e48345824153946205249368144829f2de4903414b846a04fa0a4ca31028a134c5404145854e296a005c6a5001633f45238ca08017002c6328145020a35620a2c00b18ca33f49368ca080172afc0a4814500162ef44ea86490291051617f8d3c8017002c6908be3048e23e44fe87068017052412d8cfd19422f8c15982af13aa05146a490e5001608f20a2c145157d05265f189711a5a356467e8ca1029235240a5814d883e159a0a5c1491a92096c5f1814b05661c34005ccfd194234b46ac85ab02d6115c8d6849d14f2178c8728203157e07dc0ff8d55079a0a7c973853d0ba606f400588b50e7d052e69081491a92115c67e8ca102d62f8c55f90970eaa1a3437a814b016a4ba41568191167a05a46aa8d110e42166469e414ba4be04ec3658d3c829311cc10189e9029223e41ff870682932afc2dd8be30406498423e82ad05661bfc59e9045265e17a47158d54828b118c3834143a50e40f445741298386000a08fcbe1147613f4618411985660b6208bd17917f9042e6188d87022e046461981ab0216014c61c410b9796300408b853516e2042c2648bf5184a045c29a81191866447c1f88be1076a0c044c986dd0d92228c1c2811d8aba15f208cc1191475045e51d8117186604662728c30822f2c9408c8c39022e28ec08e828901be30dc2818be0823b046490b8c388233134c592411780260ac2085c2f5004d041e161824d19c2452c4c04103a4b22d5c0868ad90eea0a8a06ec0c118fe49aa063c0c7163e037458f846b089e167c1b8844481bb0ddc66440d5922606344f340d398a6302408d40c78c7611ac063837d0cc605b2063ccc90b3e2e0431d810d02d902a64228988814f14f429140a583322af2051c5651bb102869cf9376813b0abc442409b855a021204cc2af0109025e1538084812b413c1698808811f2cd41fb80128117155459b40859116231427e88ba80ff09ac074407b8ab208fc18d881280eb23d447e834d11dd01be44282af119901a6714894c80c722cc15688cc80bf124c243849680a32b945168a1103362942027cf0d15a62e5c0ca8c44801f2284007404d9a3a0a92019c3ff08c620ea018c0bd01762eb2017c45509a62f4c2d682a90b622bea016c1af000500ae0e68fec804f347c6d384fd1535004622987b2801f22b44628195113100361568a44801733940d8874b0bee15a2002c23d05bd000e0028fc3001601447e3800306e60dfc7e48fcd06761eec01887070c32117c6864005801600341bf8fcd06e63f241c0848100a23f1c0018e27012e00143c680eb05063d24226842d068e23d2002c00b06fe3f341b98fc901163f3c25c802b1da6009c0288fc700b6000c78b8153001e00147dc856f043e18dc8558fc10e8e0a6c0209138801f054c0458fcf00a23f1c02d802b1da6000c7db921b04fa089430e923d0c6625dc38b86bd0aa61534233838906a50016005837f1f9a3c5c0a9808b1f9e01447e3805b000a186430e86531c3a3f0414d81071e910016005837f1f9a3c5c0a9808b097200ac7698027000a3d8c0288fc700b6000c4bb800f1f8208ac31b856b071208f447981e90c823a0a007c2d5048248bc9b582c4801b00347e48373001500361a387068017003400580051ec617c40b6400d800a3d8c00580511f8e00ac76980030226009c00780e7012e1e3405680eb1e92003424584951f9a3f246b4814f085a022c588400d800a3d8c0068170801f3f2c005802b1c4e03ac14185d901420372006caf316ea01ba005cf171f8a01447e3802b1da6000c013800b12ea003c341400b80163c5c7e283e71f9a0ce40158ed3004e01447e38fc505ce000c1ba8fc90116013430c86230d5e1aac36a8b9106a20e4429d80d4801700ac7698f17012a3f14001800b1f9200347e1921d013a00ba007c6b50d7241543118c1f1455003678b800b1f923f140078e8300a23f1c001805f06720032007cf1700163f247e280051ec600ac76980031c4e457c8f78127026a3d240a580111f72009c044800f1f9612541cc837718d200ca007c33707ca013400786188023457c01d914105e1002e0288fc7000a3d8c1af835d1d063f0c01d915f24fa044c7a4808b070a00ac76980031ad2009c02681030c310016002800b1f9211e404780511f8e052402d802b1da6000c008811f0cc90046008802d07023f3c10f804f1f7100b60058d690c3a002c7e4808f00563b4c00189768023002c0168e8300223f0c0028fc908f2023c0a480030cd2059c089915e809f002c0168e830022) (ReplayFast.packedGroup 6 0x794067801f213a00cc0148a2d0113036c0758eb2805342742ee801f003600cc014814d03ca033c11786d70d2e0abc4ab80db048e422475982b301b1021e84e80ea8067053400d801f07f200a6133895e8037053400f801b004b100c0a2401b8bba42740988025151a006c05c84df0baa1714547401b81ae0094043801b005218c40194087951a28cc0d08a1703363c42019ca33029a03445a58a848053009488f8a8f146602240a6801f213a00a454280c105060512014c5ab08b218c4065878b011d00960128029061a035c84e801f01d6447c044814d0b561164318878b0342023c78880b5028a0a0c0a58a23159500a606b909d01d63ccc0c7801d90a2492200dd09d01d6035c00d8015003a20bc83381dc804b427407580d70066044c2ee909d058e3c0c01282d11e3e023401481671e22021c09a82050cf23c720b3c2c7213a177406b82d11e3e07a408990a71e3204d410d820d04fd021e7358f1f0322071c6d6820e8053035c05c8029070a068478880250566053400f808712fa0dd41bb824f1002013a043c03308ae0f32012c03305ba009411e402983423c442a88f3d071625f2012c0d7029a00cc16e80291e2200940f48f031e5a044c0438135041607fc735862d1e3904d6019814d1426035c17a92d9061e0772014d2b30412284c17a91c8804b00a40128f11040e39aa098cb0901b3461c03f82a081af007c0a680db011342740448a5080a3036c06b805124cd022684e911f14a6138c0a240338bba053400f909d0b560b1c16982d701d6059c09880db01b202240198135024e442410282a28067007c84e85dd029a05ac16385ab05a60b5c0758131149e036c0ab82170f6a14cc05c8a550066147452c40898f2607a408985ab04fa06041728e9b011208748574181a7ae3b747f78125183a45747a78fbd030219bc7f042e58e76086c10e90a71fa504c60f481131e5a3c7c10e81311e2209f413fc73b1cd509f610682f082630874089814d0e8a39ac09882f1040a2904606416781d6044c0a681a102ce3c447968f1f043a1d147358135026247bc1ef81dd831e3cca0b3c0db04fa28b200fc01f1556007c5438a37029a077454b909d149616ac1738aaf05ca091c18380c1055a286c25285bf09be059c5588aa70a6a09fa173c01f150e077454b8307146e0534060909d1496091c2d582e71562447c2988aad0b7e128c0b38aa704ff496413f42e7803e137c172d11f1559077600f81451556007c0ee82e508b2007c51b8c69055a286a172c01f04fe28da088c11112d507465c3923a803f447c00f40fb96b6074407d8d5105ae384207dc0f501f63bf416b8f14856f284c16b82b6806322dc01889a50182261a171c2af10e10b6669988d084d70abc43c401f8e0e13c460d826b003e447c49480490e0d0b561c28ae88597066418382590d221a4c388858c83db07b46a5840b1a450ade5918d5085630664287401f8972007c38382850ace0e62142c4db0902357200fc4b9050a0ac400c84b9003e1c1c240837316de1d3a142c7070b560adc3c58c69119e0a12158c4b90e0e0ca415882b7927a1eb2158c5ab0f1631a43d6830d2336023a142c5ab162e31a40d082dd0bba427416881c317850a0e06d831b0806101479a86711de50a0695991c884ff0abc4b0427d855a284213dc59d15a50716194801f038909d604282af10fd08661d2821884d70abc4fb4267855e28d212bc0bd0109050e84e911f0472050c6a8424f87fe168211bc295178908d657784c88463172c1618cff136d08b63ff80a1085e35ea112c125019d088e0d78c70843f0a9c08f421987fe4972108c5e113090136086804c832b4bac621409b824e05b202fc49100bd01d604d809711b601d447e819517ba080a03ac075040606560a684f7001501d60ca85ab0a12084429c809b0a6a046c481854511f6447c597857d07e2236c1c284b111ee0aac43a8b7105ea23d403a8e3d11e108464dd809b0a6a06542d58085043223dc0d282108433046c481809b001606540a684e511f6447c0d383f1070a148c383409b81362292108c2af10e906560ca890083db1054207802683cb1ce405e80c112a9067620f84550a1a167c5e2414d810a0a9c15782ad111a21bc444819d028a053444b889103ca303c29a821116e2224c44f8485112907960ee8898833b0214157886f08ae0ab44448899028a067463481dd89ea02e20cec2a7111a0536269889c829728f42718a3e82931b7c61a40b9948631dc6cd8149258a02e20a4c1dd15c102e652180b915c20a9c2698a6a8173290c05c81e514ad02e605c8aa102962aec1d481488297290c0a682ad144e16ac05c8aa108b2468456d889b15222b1c1a680a11561052605c8aa102072fe41bd91968173290c57180b9016a05341568a270b76091c5678a91158e0c1c44d840b07861b7437086df0e321a549748191033a05a456d84a50b26059c1cd83a1074619ec55d40b99b36077457092c51562052452b80b91a82226c06d814d158e11640758a43048e16b457184630c1e0acc0818abb08e21ffc75a825701fe052c78941dd89a6366a0a4c0b91a82290c0a68ac715220774558814918762fc455d85a308be2e9456d8bfd0dee1d0c1918ae103cb49b41db41499486052402081a3030221841db41499b3613b40a441dd829a35040f287ea8173)) (q (ReplayFast.packedGroup 6 0x2124425884f236e1c643ac93710fba04342e3824d1ae1043e02d8817103620542c4810d1019040609780fd8b560bf42f140fb97e230ec1d5835a817b0dc491340999d0a3a942638e9c807300e404c80d90072026400c83f101f603f40fc80850eee442405e844f23521f2207ec01907e216ac17e931f01fa1d7497f876681fb03048d482af0f0903ee01c80990032107c98087c481b30bf430b4099813203643c740998072040404c8865019b07dc2cb8ba48133040404c82b3007205ac02d8059057e0af443687e30b7641d4434853504720e5c2c0922681331f4c01c816b01f64644434879d09ee215a01cc039013203343b880990072033442087d305fa03f4413810f02ba0bd43c7410f80720264066884100b605fc41940fd8182102c8d440cd819a0bf407e810f02221d9417a82af0eb9044607e810f05fa0abc088881d05ea1e0a088c01900b60284210926d05ea1de2087c05700b602143e387c1074a117c87980a10dee1ef437382890a4a485c1b440fd81fa1f0c00c83f100b6015c8c483010f8103f602d805722c21bdc36d801907e24624903876306021d82066c8290f921d9c066881f055e1e1417e82f4819b00641f8805b00aa030411786dd0dc21b24328926d0fb6036c83d80fd06d6203204cc039109a20dc415801907e2015c93680cd0fba170c649845d01310336427926d0fba20ac00c83f100ae119c04cc7370ed100e601c80cd0b56026417e92590eb9033600c83f10b56015c02a810f05fa4964066811102ba02f4091865f0db62dec15787c106021f0a088c05b00aa1ddc3be877f01820e1c18083c3263a0d9a066c0cd023d043e2d5810f05fa3062087c7c505fa0abc92c8780817f07940a640398072219406c878f08a6213405f805700b6004c086810f10d240b43a4837b1c31043e43680d7103100e63e980d90f1e0d6408682ad0f72078c0b491b90e5600e483f41018fa603ee15687b881af016c02a8059237a45d205fc0bf01ae0afc21f80d90f1e0fac67f919681b30abc3e940d781ae02142d581f924b21ddc2e1926d192630643de845d0f8a1e8c3e340d785fa16ac92c82af1aa630643bc87810eba170c649845d20f61e0a05fc84d023e02fc066c2af0f0d02fe2d582fd24b102ee57f903b01fe0d2c6f740b789f613e40a2409588ba41e4626408f85561dda044ceb11c69021e6f281af191101ae97b8051831a232200fc533034606140f0801e808f008483f8c48806716dc0d1401f8a5a14a200ec1c91f45006e30384ad1b95006688f801f003a006400d830d07323574014c00b004b13dc101401f803a0c3400e909d004a03ac0e1801f2566472401983730f5a01d200fd09d0bba007c00c802501d60dcc0e1801d086a006c0a1852705ae011c71d805100e9009684e80eb004a006c6ae8e030015009600e80190036007c84e8d5d034e068421a80750016065c78880db1605007601280290039011e4be800f07fe3842014d09d0036006401280290baa171422c85ab188e011c0e082851c262f0a023d09d0bba006c01485d50b8a03ac6238075001607045e182d7096a33340cc80fb17ca06bc5d440299a6e0074012c0251a6e00a2019c01b0bba284c16b8aa8805300943968c5e804b00cc00c801b00d6009401485610eae011c042819910f9011e7d98fa5067e01d2014c0250bba006c84e802907b64e8415b911f038500a6023801f213a19c400d80330ac201ac01484b5010e066400c854918de0ffc4874087857242740de4047803205ba014c019003e427408f8b6107fe3d0406d898702ba011c7bf4025a23e4274043806b00661584240854b18f6006400d801f0bba427415b80290eae01d401283fb12760c6c0d78fd8810f311c0de406b9ba200ce00c803308a241442ea405180a23c42019c019006614342d383a920be11c2019d14b180a4b2c1ec4019803211542b388510a1900662b3909d01d6447c067801b213a00cc1bc81c509020ca41b9801900d6021c044808500ea1adc0d788d305b102260678049187d00ce00d8033010f09d402489d6806702242ee80cf0036427450982d7010e4a1c01940878bba033c0434089803613c403a4087803642740e182b680f707540e78e7a808f007c2ee8085023e0ffc00d82d7012a2d84617403395ae3204554807a8053006c637875700921842012c0250806235a012c07507fe318a00dc01f029a0094014801b029a007c84e85ab006602240238671030e023c04383cb23420d6c1578a2d046a3ce2043c047011e02d4019814d003e427404380b7055e036c51c811f02ba4ddc26680fc810f00a400d84550a19011e0438029214a02240f48033003617740a6801f058e02fc06d8a131d660b4c16b80bb1e5a3c7c3c88a39043a051402380cd020242ba066c0db1df21ffc08f8c110c0102fe84e8033016f0abc516408980361742019c01b029a007c84e895701b600cc33882b90112067c9478f108113006c0448965003e053484e8957006625541238029011e258c11689670e5a1294088408f803600a408780cc8113006c0ce80288067177400d8955213a255c123801f029a00a48528963006602fc05b808912ca273c30085a7075a284c16992428113036c2e0877326ee08b405086eb05d2062c8448265044e05f430490b7097606ca019c14d0112255a014c14d0036) (ReplayFast.packedGroup 6 0x185490b807704da2d8a02dc5e500f2016a038c5e500b601e42f2806300e2185203cc4fd09c62ada03bd22f0ab63812038c2bf00b101be9768c2680d3107c00c40638dde016e08d80598442351a02bca47242e06e402ac0290289012e672803983a602e2013cb87053d007e2e180098b9212aa003c085003e001c1d482af02062212003c009129a2444013894f000e24fc49a8c4b12a201a404282311256252446c83a50b0e40ea013c01f000e02141578c0f1109007e042809d00c6001c013809711d6007c1a58009175e01a42298083021a198c21f8a690706108c4038db2804f252401387130dbe247c003893f12220fcc4954027812e23ac48f8009129a35d4488401f803e076448f8009129a02140a6894922c6066438e870f1386240200fc0631292025c4758085029a0abc44288610522007c27b894e803f14d4457823924e2265c109812720c9001e03789111292007c003810d000e19d401c40078012025c475816b08ae244449a8069000e04f402e836d0d861bcc49580952071001e0048069126a001c4a4809711d62444013894d01fe04ac02586f70df21c3c364871923aa228c221899d0ada1ed44a7404b801224d4488894d20960e944954039800e02d44a4809711d605ac22b89110012253448f83070072017409e80ff009624d458290852615012e04b88eb02d6115c01c805d021a04f201cc00725b20c3c4a48911123e0c1c05a809711d605ac089802708e6021401c86c12766034473a8e7d0046066402540399222002449a80690b2a2c12003c9490072025c475845702d604ec07f8b0700ba2444004894d24be24d40348055123e0bd4318865d000e253a02ac30722ee4c2a01cc09711d605ac583805d001225344a484a51222267492f803500d20fc491083f7166a0aea013c085013a009c38586f3122200e405a81a1012e23ac004894d08ae05ac583813b24be083407f893505ea4c2c48f40398342064404b88eb010a009c38a8695055e22140b58b1b25d22362013c949001225340c891d51222007e18189008013021415688b30ac612aa003c92b129a2544488893500d2313408b40018002041402a80070002007c004802709ce0da4279875500721ec468a8b59269e2162004c0570f25001e02b879300ae009c3aa801f00b20ad496d878900b6009c3a0801f000241043548699007214240388009000e01dc03c854d0e4e1a9c86490df0d1206cc12f83e301c203cc11982ce80b7016c00040598002015c02c836900b713843cd405980ae02e401c80570a622c343cf40578002015c282880b0002007c01380590a0a00e4277836909521d5496d82a90a722a943d3405980b601643f0405b8a02000202bc0010a02015c01c800109de0da468a87b7108d015e01c800109de0ff41b440278146035c01386f50072007c163800100ae042c04780110f8e02ec3e440578eda00e2013c0df004e036402d80570dea458401c880d0f860abc008877e81b3007c15487a8804f009c06c40558552007a013c6c500aa1bd40138039003e0aa415587ab00221e0206fc01f054e1f1206cc131003d035e153801e8147007c15482a70f41009e00f82a7004d0166000810500b10266134935a80b30004277805301be0da202ac05b00aa146a01cc0530001009e02b805b0071007e013801e80731f148b087c8804f134c000401f800202dc3f84001800200e400f877b055e1efa00fc001054e023a000c0010fa600e400082a70ff1000601c80d90002007c15486c70f41007e00086c70f7d000607e92b901fa007c051805500b20dec04c80d71d1a028c02a800100b20dc40b88e8b028239cc23c8459004e1da4060811e81af0a6c0b881388133028c06b80fd06f60de402a801f000216ac59581b50ede0d6c07d82f706fa05c409184370272040414e8d710b8a0da481e80990eae208c0608b608203015402c8e8f1d1a179c74340fd8146015400f805b00b23a24507829b1d3247f40b881411cf2048c07e843b1d4103f602d80550bce3a8c1bb8e9f08f20b243f7401f803e028c507812d01f9007e06b80a302e24ae400f81b506b60bdc21b8101027a116496c410181ae04b46348111025e043a00fc1b7007a007a06bc0a308a604340b8813c8147040406b814b014604d20a5c06708de1452051c067014616ac02b805b00b24ae47a5820505ea0bc40a540a3a372094c051414b80ae016c02c92b91e963d140fe8f4d059a1f9c3f687e91a721fd206bc10100ae016c06b85350c622dc4091814b1022203c3f3880d2356118437c86fb0e321d6c8be8789102a1f5c12691b8829704d402b805b00aa052c41b802722c20c1c8bb414b82961fb415387c88297015c02d80552356118437c86fb0d921c643ad836d22fa0c1c3f488250f1246e412687d8826b1fc4098c2a70f95035e09a80d7109e04c440d40d7820204d40a5806701ae087c3f740d781ae46e429981e30b4a094c4fd40d780b6035c40685891029052e02b805b10961fdc435883f2356118437c86fb0e321d6c3c487e1049a46e442a413588a60404033813502870dec28a413588960ec41d780468263015c02d805510d6210c41a9175231e43ca097c12f0247048c3fd412f81ae04bc3fb40d780b601548ba80d70d861bcc2b9412f80ae20fc3f0871f1061048e15387d4822316ac02d80590fde)))) (q (q (q (ReplayFast.packedGroup 6 0x1d0436c84d1025901be84d8c8c80b700a49444059829e01640be806f00b6002c0248ab480b302ec0ae817d00de00640b4842101d6055c005805908e201e45d8811f182a488c06d83871e7e0296607839880f305a403c8dcd02d2002c27e8ab280f305f403c8db502ae01bc00c80590016118c1c38169084202ec1568c0f02d211c40ae80eb00160e6479f80a5009209ea03cc00b09fa2a9c0ab800b070e01bc00c83f109fa01640ae85b908c6148c8d385390e061a6c3738a4d001605f4037801907e2091c06d826507de06a418c84d700f105f6005814d09fa24c20b4c02900de00641f880bb02ba002c20f816911aa021448a8923048e17041ce82ad115607dc4998bab126105a60378019083e002c0b48a9909fa368a0b4c02900de02ec00c83f102ba002c0b482ad02fa07dc0bf8a4d154e2ae428c82470b822eac55a417f8092002a0bec00b009228720b4c00b009228e20b3c67300150576037926d029d055e483800a829f055c0a78a63001613c466f4157829e33740a78bc9001601bc05d814119c6447c53183f111c60ac403e80a3181d05261ce8149045d053e1538c27054e479a0a2c4fd0015050627a800a826b13a40054131882a002a052cb0b1156036c5b4406f80de02dc052406f80de134c05241118052069206fc62701bd02966168dd5014a3754005811109ea376a088c0291baa002c5968c2d01764a243188dcf1b4a044428780068237140c00540f3860a002a05dc0bb055e03cc61341198712002a079c0bb00160abc8bd40bb92c6002c27e89f8805331742d6830d00160d2401440a18676002a03ac3350015018e1a3800a80ab0ce4005404581de0532014c3411c7100962048838801700a408c8055003201d420f83f1008a0094936814500160abc4d085111b3a0372012c0290232009430b405580aa00a2005c19900150116605870700c601145ed406380c62ea40148141089e115c5ef898b08ce1e8c03a40638232055c01482c700ab03cc0a04045805211540a040298052009417a814e8053011412d8029023e0a9c0b48c9e8053046c0148bed017604d2014c045023200a49368d9280530284022802900aa04c412840558052015400580450232485c88f8145051201d41f880c113e6023c0b18c9680530154005811900c6022c014406381422f7c00584c9117e018c5ec834d15e1055e9368bc080ab01d408d80551ac6028469f8d23008a2f946a5811903da03044f9816324da328a050c0a10226053e6e980bb82620112050c025023216ac0509259131502860228131054e059c4d940458016046405d814f00ea00642108707023202ec00c83f10236009488482f508a2378c6f58247055e277c4e889cb0326028411689d9069612840228936829f01d408c811b004a2fb408f8ba9029e1c1c88482f508a2262c5ef892710bd053e05d8ba9023e053c08d8119242e2fb42dd8bdb0232051400c83f1004a16ac0ab925917be2f64031846121de2bc436b834b069a41142648b850bd1055e03a898b0ab2033c0ae830d00c63af40eb82d71db502ee0ab8db702ae02ec03e84590283009488481188177055c5e08c57193e046c655814f00160a3c12385bb02821a3c05d414182fa1bdc38e8167193a050492391f905660d2c07f82a31a5607646529201192d02ee2dd828f02fa1c3c4cc80bb07724ba20bec4a1094a32940088b59008a327429c834b25a90506230814082af055c08d88de82af087c0a282a7194e0ad4163814f004a04646e9800b09ee080c88f8b71181e0fc45ef8bdb00c61c120a7c055190e0154633811b02fa01544eb80551a462f9408c801907e2358c6a585bb004a16ac92c8d3f08c201d4060814f240e331c4f982b30dae0ab41a58157208a2cfc695919104e505f601282f500aa275a0b4c11924da318a0b3c02516e204620a0c39f0bd901560a284e500150096005802500aa18d2051c2370649015608c85e118d200a60a08202804b04642f0802518d20152012c1450016028c0148b410a620092014c2ad0146132429880288147051401481190a1200641f885e10b5631a400580a3023217846348936829705ac2104131a4da04660988118826b0a9c45c4095812a047a08cc1f30232281495f878d023228144308155057a0934070c0e1189e12aa08ccbeb179e14d408c8d2705ea277208cc11b1ade04d46a2814b1a9e11845e789eb047231b412385bb00160e7c25581ab1ace129408c85ec8297002c0a2819918da091c5e78535023635bc2dd81351a8a2e8c69384ab0356359c68c84a5073e333a09acbeb25e22fac29a8135260a27720a0c4f7028904d60f98a050a6a08e457b4131816e002a097c421003104b665a82a717ed04ae0298d15161d049e00988fe8247048c00f8c9282470afc1c1801f0be903f60a680fd0289045e15388e68223104c2038da4821f0a44397410b9b7e1c1c27e8aac82070a9c03e40d98d42036203ecc9914be13f46624037828e087401b866b00f904062af89c7227503f61a3808881f707d42da40f388ae374a070ca4725210006000839280fb000403e40df800218ca06cc0010c71035e75d8006817706640a240a39bfa004a04ec5ef095502569638298811f0c1c0cc82cb0b1e164425b92d3078101c66ca8d791ae61f346c2406384c60c0c665405b8bca018c038805b00ef) (ReplayFast.packedGroup 6 0x24c0ed8f3b00e1011e00f8100807b0124035803d00b20a6c02f8453008e04f201ec1e302c2012403d800b03be017c29a842b00d6303c1078011005e076401e821700ba020c0ee407b80f60a6c02f8049034601ac023c1e3052e077c14d816116ee114c3608067181e1d2402381a5061a0dec1bf82fa8347012490c806a80f7012403d806a810712941a6920106060c5a03dc1e302c2020c607821a807b08040d1803d00f5058629a8111021f012403540d983ba07aa06ac1b5054e06fa02fc05f009205c2041c535003e35fa02fc05f030901260248065872e069a024c10f001600440038429100e019406a80cf0092020c18284ce80cb043c003800b002208e40fc8059009203640eb808302c225bc990819100ca00ba087c631021e144c103410f8472043c0c24207857a05bc8c841e5840e2ff40f241dd854e07ba030c79500b100be030868503b900460178010801b00bc0064227805e1c8a093c02f024d01c6017807081af00bc06b4007805e001a00dc02f003508860178b00843f00bc32d421d805e269a0edc02f03b5086e0178a0a842700bc12a420f805e127a106c02f17a908260178d9e840f00bc6de4203805e30820ffc02f16a507be0178bfe83d700bc65e41e5805e36120eec02f1a05075e0178ac883a700bc5b241cb805e2e2a0dfc02f1a1106d60178c5482c300bc5494159805e2dca0a1c02f145103660178a44810700bc5514061805e36440418059037e072c0118de9036a38048998061000e03646ff838b0432371a06cc02f000e36440df81cb004613246078daf002203040478adc80c300bc26492bd005e324400392bf01fe0af40df802303ba37a4017808300b237fc16381b51c02371c03086470b1605840ac854301b1020e264802f257a00bc0df81b51c02008c62c8de91922020c03384c915b2032c0038daf25ae371a041c1bf028601344ca80828287050c0df41cb805e2d1450641bf805e4d8a0dcc4e3001506d601784c902464b8a0d8c3a900b102361268094806f023401b4195871a002a0b2c1ef00b1054e181800a828f30ec02c40e18cae025206fc1b500b103462228058817b2d7402c40a78b46074a040c301001501ee109829b027101867008d771b8d008e22b802300f60184105910880c3439403d801902d6115c0058069061a0794244802300c20a242e98067221206141b98205017a0ddc257850b054a042404081bd176e0632040c4d5037101ee22b818503e5018622b90c104160142011c31d004601a40f94023960e129c0688017014e008c0de82bd0c05008e070818f08ae22d40b5800b061a075c0118e070392000a011c0e1031e115c58380a7003222d40b584a700160c340f280d10046075c0f4811316a22f0c03d837705a202040d88d8100c208ac0a380de81c30c740b584a7014e00640738b07116a002c18681e509120344011801703d2044c16380e1051206f41bb84d7037103867b48e2f200a3d0c0b240a7863a07ca012c3f500150046819801102a6310c0708ca91b86029c6f0935d19f237ec5c78c950df61bd4157875b0e02282487189ad0c620acc29c80250905029e9ae80a719f1054e6218dc326ba33e40aa8c8b048e00440a980a7814e153a0a9c0590a66078c0708dfb0b7237840a985390a560d2c55284a10df9054e1d289ad0b161d5407f86f5139237ba070cc4302464baa008cc430a9e065481980a71bc207e400393cd0752054c21f8010814f115c0b580cd00a206146fb8df503fe37ec29e82c7014e07ac6458c43048e0acc130843d05a208240df8ad103963e6a053ccf9014e115c0288cf908ae080c6fb819d257e0af4430824d0f1a0382101c56b02aa14da053c4571c460142008cdf71b1a0e2c6fd80111bea029c6e141ff84f212aa0fcc535036907de153810483eb40147ff842d1ea107960f29227083e033c64189e709fa02fa0f0cc090015034e91881e108aa123c06941ed801607961bf860a83c348c40f081e503da11b424d41eda58a05b20f2c4891c1d078620f85c3061a07842448495180d07862e1800b1c3e182a082cbc703ca335408281e119a62c8429a8caf055e26e40da81110c620164668807d069a0c1c69c8cdb08c22bc436683f1223e042a0f2c1e1164214d46578bc7055e26e40da81111ac218c402c8cd119b601f4242800a83c3334c66b84f714c1041666c802f820a00ba083c40b01822ba2014c029020d077601486a283af00a424e41d380520a1a0e3c029120906de0148228836b00a492c41b3805210ca0d5c0291bf90696014899a833b00a43c541978052132a0c6c0291855062e01482f0831300a45b34185805240b20c0c029261905f601484b082d300a494b415d80524a2a0abc0290311053e014923e825b00a4179412b805244aa05bc02920a5025601485a880df170419940538016025415789e113ca27fa028c0290bc500be05b84d3005e334c269802f18b6014447285cf0526109c184405189a6423c01484d3005e0144005928909fe33da017c2a900a6134c017806f00160144607812b09fe2e4a05dc5570be501e601485b721ed014e01484d300a2014c0fb908e805f134c84784d3119244f4037840100a6002c27f8011005e13740d58df8805f0ad4014824b0a920a9c944802e80df134c00585cf09d6014c4e9806b211e1034008806f00b2)) (q (ReplayFast.packedGroup 6 0x168c2d381d1169d042e07d8063016e40942168f5681f7018c0ba40ed801a01a405e824901960b5c936812306e60e040e2858301f603b40858159125e053405c8ac3032a0862091c00d00d202f40c48122817b00e405e81468247003401c80690492048c0ac8c0f01d9032e006816108b200e42eb859f07ba032c8ce921700d2055416d82df228204f414d805702ce19640094155801a058422c80390bae167c1ee9257003201a40aa4175816e40a20aac0bd049205520b0c00d00d206220aac16706f204940b081748247048c05080752045048e814800b205d00e600684592212003401c8019036a174c93683d3078e1164091853309524df404a873f06f20e0414e852e8247003400c8069037e11641e381b50ba600bc0e3926d0a6e048c0a78bc302aa02e20e5c19502322a2a0c4c1bf073100e60068019036a174c1e3926d0312071c22c802f178606fc01c41c7801a06d400c83d308b20b5c4bd41bf801a01a460741b5801a485c2408069014a069602a81a48353485c006419b83361d444a0419b88ce066a0d2c0632011068e5cf82e0833711844924193801a0064283418d86f2012205ec1b100ce049405e808386f6020a024c1b10091060e183834d114646cc221401180221b720c0c081100a43ba0bac3c9024a00f402440ef9e1603bc7654161814207d20acc10b08ce29ba0abc0a100ea3ff20aac11b028209ea0a1c08306f60162072c0e51b1504e67fa800b1fed027e04f8ef6824f015477840f59e4a03d480941159efa3de42168f46821f40040059008820314dc08840d9a60e016201ec03d201901b603b806b0121017e46388e8800b001406c8017817e001e0a289e6800b02d40808007004605ac22b8b0709360364002806d225e005c02f8289047a0dcc0de8bc306ee135c076814d153e030451f405f800e036424c4007816a05ac22b813b0202043c08a878d000e3aec011805f052104560b58b0708ae001422b8567091205ac09d878d0706008c58382d10512174c8978115178603f208ac1c3031a168c630883c821f04040b5802310b9040605a810106ea008c58391ef03d904060b58457072e126a002c2df00a2082c00240d980d20032068c06300aa3dda01ed015085a3d4a01dc00d01b217145e280a506e6003401d80d90b8a00f400c926d078e1cfc9588168807b003406c85c5178a00f41cc40b38b660504394403d801a2e641b8803d06ea012201ec03d25622e7a01ec00d01b217145e280090baa022c1b9817307a60fc45cc915f00760e1401e80eb0166025426c82530352034201ec181062100ee00680d90b8a2f141cc85d501160f3c01d926d030a278a01dc00d01b217145e28015073217540738373242e00ec0208017037a0a2c26b8b4f0f6a15e42ba852117860bd401e40d1973e043c068888110f221ec6ef887681a303444c68991133e261c0c984c881a307dc0688100821f015408a41019352268c6ef89ae81a3091c037869d0dd20abc9bb83651401003600681f28093019c06840118d92228a006c011028a089c00881450092003206cc10101b20436086810f037228fc1578c0f12d1043e51e82af181e259a086c0bb028a30f41578c0f1405040606c839881f703b4529811b191d03b609a80e3817602e206cc4ab014701a405140d7884a1dac2eb400b865e002a06ac3370015031e19f800a817713c400540b78682002a055c40f0015027e1a4800a813b0c6c005409388560eca02cc44700b1024622480588107112c02c407b86ae016203cc46f00b101de086805880d7114c02c406788a2016202fc1550ff900060488000809b31a4024400d801a050a023c2b5149500a65a8800a8037333407b81d51bb9002600d80090a6a157c2be401f850a002a004c01f0012006c2e18175024d007e00f802902460a2c2eb84aa8053002400d81750026172c16189b70052490200dc04d00be011c29a892d06ea0ddc56a801b0bf1017e1b88d3a809b0afc71240478012278a01ec1a1029a47bc13b80fa8067073c762402f816e00ca00fd22f08de48bc586853106f614d42f08375001611742e4855b00120dfc7028b7d02ae00f403b8059005e007c06c403d8c2a0b040de401f80220c0c1a6801f2642038c1c382090406056403c819b1f55007e08f81cb03ca066c6e0400981a600240f7801f055a07fa00fc0d302c10026069803d0012007c0698011018e016401784a5069a087402385f308ba10c437b86f90e1e1b6c36487192402002c10f836d11464754255834303e236ac87781d2808f034c023400981a60024023c55b095500260698ba30a6a08348b380d3001100f600f80bb185212aa00dc01b02c20124607806a803700f404e8049007a006c03580ab0099006e024806b02c2011c01e8049056600bc00884a500360a9403382110309006e122824d00360352023c535007a019c10a816100be01240c282c3003e0a34302845b008e04dc07680d680e30e1c0054067807a0274024806b007a14d42cd8049032200bc008805900ce03fc11080d9073e17aa033c04900d600f402f82a50306019c4a9404784a625fa00dc05903b6084c00d85ec807b12ac02f803d03fa0a6c087813903c604f422c829700920acc0b0802f08a6027c29a804700e2071c02c855d0afa0dd41b9821f09ae1e5c0fa407180b202d425585cd051a) (ReplayFast.packedGroup 6 0x341bc841f007a0dfc6298dd7202900f602c817b01ea00f41bc8277021d00f600680611ed601640bd80f50266019420f848b044a00f40484065800a01840b88f6a80b3001400680611ed61e3459480e71dca02b407c901300b2107c0b984591cb901660308f6b0842122c2488059007a0de4833810e80c303dc7048b291dc9015e18680ca809b065438d404b86ea015a01ac37f0319009e00281fa804711640d880770106018200dc005117900660028dec8027028c006400f800a0a2a003c005055601f2002c00d0036001c002800f00260062002c00d000e006c00c8005002701942104005806a0abc006800500de012c0098019051200d41f888831362281c0cc80f301b9003e00d800500de03ba003c0b70342006c0078023062a0034025801b000a033c0098289000e06f40134023803600140678013000e3b32007c005163200d2002c01302fe003402580db00460014009828900360c340d0800f00be3b340348055039e22d40de8f84802700340378019006a0fc400d814d0172002400980bf150a2a5406080df15160ab450b81a7024a013205fc01301fa2572009c06f0172048c05f812f0026174459785350472031429c81d9027e25e46ba413f9be2004e00680df017e04bc01a814d0246030403780b9001200641f88013034e2cbc02683850a7201ac1a68183198e2b042308ad28027037c05f801281bf003401a806f017200641f880650ba20ab40d58a20817f01bc05c8531017e044403285d0817f01bc05c80bf148e174205fc00d009601bc05c8531006a053409180c10012006414483f101be422c3708695017e052409f804f25d229620a4c821006904fe006801907e200d40a68123018201c4574412f801a048c01a814d018201bc05c800900320fc456f8acd055e25ac1568a25035606140d38ac5024b0b540354123803600d450c80bf80de291c05c406f823601bc00d8141153901be05f803500de03040a6801b09ee279a05fc12300de001401a80c11272242c1c580bf016a049409f839f025e251209fc00d00320fc471b894b0ac611843ef8942824b049406f412f801a0e2c00c804b0ba60fc41a68c4b235e4c5c4a541258bc2012c03b812f027604fc2d382052475048e01a806f018213dc0a640bf806a01bc060814d055a0492037c00d024601bc01a80bf00320fc40a590a902361b643808141001a008c2b580190096174c1f88ac1151a1d7c22e8c9304f501be0068035055e012c144806f048e255c27b89aa80df003401a801907e202fc0a590a90dc21a5436b869704b200340258035055e0a240a7806f12ae37c4259814880df0034025828909ee26ac0e4806e82970e740a5814f806a0abc4b084f713e9052e1cf839b025f01ac03b8142824b13dc4564123806a0ab408d9235144102fe08d814c8097003493681a90096006c091802d847e02fc018812f0059048e09281230096006c06781a9006a04ac771809d16bd04be0d481c2825712041b98ee101423b92091c123009600d40bf826a824b003402581a9006a05fc93681c305c6000a091c04b035200d45af804b006a04d405c85df009649c4032816e81fb0abc01a40ef93da00d2025c00d01fa012a06dc00d003604ba025c00d0036006402580230841012e16f804b0479032e02f90008097003400d804b0196036c0b5935281b7006c18692710342036c7ca40cb8096006c18680090322032c027812305be04940a580ef08c225f422b812b2409052e1bf837502cd049609182df0322032c00d830d01be01ac2bd8e3309360dfc0b34123801a03f600d814b003103be186900501b705fc0c7404b80360c3402f814d00963e5400780cb8a6a49c40c587b48097003490b81a10d3e08e4737403580360c3400680cb0512006c01a80cf00321084002808501d228dc0258a2d01b603ac75740e982fe0212065c00d003600d406780190842001404280cb1dc205fc0254035805e00cc006801b0032108422b8023010a0fc40ce817f006a28f2019c0330171032e00d830c80eb01d4771406980364e52025c01b15d500ce0a28c40805f050408d8a3c804f0754019401b801a00640658289004e012c95880e9079e174c1e3802f00d2069c1e9814f024a03f400d811b028a251a034c00d004e01a40774027809600ec00680cb051203ac006802700d205bc006804b00320f4c09180fc828f018c044412382fe02140a28ae681df0e64006801900960f3c0c240cb809600ec006804b242e12040d240bd886e003202bc3710091012e006801924da009c03480bd0b3e170c2e285d300ae012c03383d101d6070c12481a119ca05340779265009e11844be404b87ba0ae40cf810d0382012a05ec00d00d2009c0b780bd06e60034936801901960f140a780bd001a01a41cc8377024502f6006926d01d602f2076c089033605d2065c00d24da03b406580bd024b0034034802702dd048e26b810c81970034936806906e60ddc06584d701e304341cc40ed8ce24e841ee40cb801a070c0a785a3107900e605b8fa2804f00340b0802724da03ac01c80bd816e018c7988f7501e205340e781d51faa429c7d14027801a4b1400680cb24da0b4c00c85d3007203b405e873f01c2168c01384d8817b00340768069017a092401c837902460dcc0854123801a006406585d324da00e422c812507ba))) (q (q (ReplayFast.packedGroup 6 0x11c01691f3007a029c2944047809e32b429c80470a6215fc2be800f0176052c0aa8fdf0bce12fc0d9817300be14c40be857c80bf10843188189007600a2027c53f01c5013605d81b90249011e29883730af90116118800e803b00745dd400181320002021c07f000100fe5848000807b09c4000402d84da0002010c14f0001007e01d801f001b0584006849502dd0036006816e803b1184544400d800205840a4848b092200f41bc8013007e0c34005809b0f1a03fc0b8800d07e209340c28051025a0e040b681c90376067408480770042024c02180bd009e06442508d1b056600b400e811b036900b6013814d1aee0974543401d9902330c016801d21de462436e835f0e2212dc687403f807e00f41c0816d02e6160c080403f82c2052401e83790922122c0b8801309520c34005804d049a0234096809300da05b201ec01303c100de05b80632039003e0078000802b018c00a403186ee058a016c05f01e60204678402b820a07440ba815a8003073c000400b82160242000c0eb000100160ca807101f9000e0358184800306a40018001000a002c02b811302b207a43188185061a063c0158133026e3d0c8e38e9080573c8c0228ee080170004001800500160684318818c8017070c6724005873200f40948005001601cc0ca82231b05002e05c8d8f035e31ca002c0710232021c05c400383520014000810d0352000400280e500160564072818707a600ac1948167005207241bb8003031100ae15c81bc80173aec1cc8909007900160c6800182b2000404480d6800305640448001005a05640448001019e00140158ede800b05640448001019e0034002812b001a05640448001000a033c7568ee300ea00f424484951dce3aec1f38069010900164908031056a0714002825700f90006000815901120c32000c159001600f40b38379006e122c036803f02ce0de41c0815d02b2122c01e847301423c8c7f381f5200e054404d847f000100fe006805901423fd201bc37f244d002e088803f02b2044c006849502f20dcc00580590271002e014817f001600dc7f4400b801600dc7f3403f808e00fc01e4047805605640a6800d004e122424a897316aa179c1bb8464807f00ac006802702b20224023939525b22be401f815706fe0e040c78a6c808f00ac0ac814d001a009c22b8ebb121a122c932804708ce0182023c047020900ae00680588007057c001802b098e4952039c1cb073200f2026c0b1015e025200dc04d003500e622f84670035005605b8014800f001c2108038809f09a40cb4039807a07640aa401580aa407a003c193002a02240678457001a09dc0038185050200e402780730305001e0c9801501120a0401c81d50326022405c8141031e064c044800d004e001c555839d002a033c1f883bf00aa1b5c80f86e306fe0de41f4806c803b3f5400e81cd03ae3fc2037c06f168e036a00ec01d1fa9001600280a8801b034c006415f800a057a04dc0050135076600282948117022c0064179800a05e20ebc0050485074e00288c883a3001468541cfa4c600320e4c005048106b600281ac838f314c00641c5800a21120e0c005119506fe00289e2836b00143f941a7800a423a0d2c0050b65067e002873282db00140b6419d800a32120c6d3530019062e0028728831300146604183800a219a0bdcbc5001905de002888682eb00144764173800a08ea0b8c00d000a19820b7c00502e105ae5cc800c82c72004006415d800a05720b0d11f001905662ee800c82ab1754006414f8ba600320a5c5c7001905262e2800c8287001465f413f800a26f2098c00519d104be0028cf4824f00144e04125800a299a082c005020901f6002807c824700146594121800a32e208bc0051369043e0028a5c8207001465b40fd800a32ea07cc005196903de002895881eb00144df40ef800a33da073c00519cd0396002817281bf001446e40dd800a239206dc005145d03660028cea81ab001447340cb800a33ca063c00514c903160028b26817f001467640b5800a341a059c00519f5028e0028d04813f00146804089883e0032039c2a700e5020e00280b280df0014153812080d300140fb406582ee3722020cdc508c236e200ac065024e027c3a9801500823b3c0ea830d001a001420f80e701060532032c0b71dd5001e0028103000d005e0028102800f01bc0428131000a01bc0448065002e001c042807d02c611cc0b88f7a800f001403e800707e20aa4576824d05422cc45f780ff00ee13242309110802f0014034806f00ca0214205808900e611cc0b1917f0e021bd400b824d054203fc0514017800a05cc00b40ad800a4b0a044c005007a02242f2826f01c9028e8fc8076802f005c760408980e601bc2398085000a020e0b8808880e70214002806f00e60acc1278131019e02d40828c0322fe2ba4380806b01061b64998814280e701bc0428131010a02d403780a315d201ca051c065249e020e03b80ce80df047c017806e80e705fc51a406f80660214037817f168e001402d851680df0014034ca2f028a2f32032c005051600f2030c07701b1016600282c4800f001c4c74057800a145a01ec03d2026015c06a900880af015c01e9013018e12048004057801a176c01ec059007a015a02cc00503520164804803d010a018404e811680c3001401e807280b3) (ReplayFast.packedGroup 5 0x8c406e80b301f2002c077800300b6039c0388106803706e40e94017854e002200ac009054e06e400482ad0189002600280e9001228dc037800101d228d451e802503550026074805701d20014037800101d228d408f88050012009c51e80f3000611849c380711465004e2478184801b11849c3400b8ad60016002800b029a003427b80dc801b001404b400b83820016000800b000a030400b400b805e00ca002c005005e00cc002c00501720a9c077800100fa023c07e400580020014007814b02aa0a9c03e8105001a08bc36e86d70d92411437980130016046c02b401380de13dc0e9400b820a000406685b900fa002c090824d0b0a05941ea400b8002115c08c8081000e0dbc24a805d00a247ec07f8b150015001600082a7000a0e64003400d854e011405a811b004d002e03b806b0279000600981490016007400a83dd0042006c01a837f06f2000400f817b001a4ac45cf806301060452010c001003e003401180d0802b007c009814902aa0f3c01080148047006c009814902f6020a010c06706fe004c1bc814902aa0f3c000801f003a006c0bd800d0042042c0b1878d00a603b2010c013003e05240aa83cf07020052000c01f002600042f0811c8003007c00e801300160f740c292b1188e0084000855d0b050006009808b003615dc00084d71186068c01a4001800206f2010c013023a007e1b9801b001a00ea00ec01b002605240aa801d07a6007c00a81e70095007e00e801b06f20dfc0f38048803b006c009800d003a0dcc018837718fa00a4056401d802605240aa83d3002a0de41bf810b0069006e0068459003a04ec064801a803b042400dc01b049a003a00dc0130292055422c800d001603841e9891d02d1004e009800d003604340c98021003e06dc0e3837309020dfc1268059006e03ec01c801d00460194020815302323dd2011c0390592041200fc19300360034078801507a6011412480470336051c01f80431c15006e00d804906f2008c006804b00f603445fd818b026a057a00dc023001a0dfc025807907060344015817702be0274016806320610036006808902dd003600684590016006a006c00b20ba003400dc01f07ad003604480e48017167c2d3816b02f6002c00680e5036e029400a400b8036002c1b9803b8052003a005c01b0362167c0bd8045049205541e283ad02d600541bc8b9f0015006e0d8859f02f601141248155078a0f240b58c0f014a06b4076801b01f6118400e8039023236ea018c375006100160028123023202fa014c14b02f600ec014803d0349011e02a8063205d00f60a28188805b15140268685001e013c25c85390a62)) (q (ReplayFast.packedGroup 3 0x6fc000807d0006043c0cc83ba80230514063400d8002003c03e80f30016002400681310246058404583f101b206fc00a813f000600448774015800201f4061808f018d00360078045002a022c0068001002a022c03e800902860abc08b80df020e000c0df400d837e0024157800100fa03cc00a808b001a000c0a280f6801b000403e880503021b7436488a3001a028a00ac00100fa002c004809f055e049c06a81070006067a007c00f008a02ca007c0dd000a03e40d380010016032c045812f00fa02ac00480c1001e0abc07a400f800214d403e8003069a468c08880e68017000400481b9002a005c03e801b001e) (ReplayFast.packedGroup 2 0x241538003000a00040048011001600640068161038a004c003400b801e06ac000807d00160052008c00100fa002c008801587e202ac0b080d480230e1400781ab003214d408e800d80160024157812680070004007807d01e6002c0048005001a004440280710206022c09082af022e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28496 : (runProg 6 (evenMask 217) (s28496,get4 s28496 0) p28496).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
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
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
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
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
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
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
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
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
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
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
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
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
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
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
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
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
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
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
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
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h4 h28 h30 h52 h64 h76 h84 h90 h93 h100 h102 h103 h107 h114 h128
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u79 := (R u103 (R u71 Z331 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u39 := (R u103 Z1977 103)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s28496 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4491 u100 100) u114 114),(R Z7743 u28 28),(R u1 Z5 1)⟩,⟨Z1108,Z5041,Z1108,Z1108⟩,⟨Z2250,(R (R Z5372 u90 90) u102 102),Z2250,Z2250⟩,⟨Z3319,Z5871,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z336 7),(R Z4747 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1390,(R (R Z5136 u84 84) u100 100),Z1390,Z1390⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z5475 u107 107) u114 114),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3545,Z6960,Z3545,Z3545⟩⟩,⟨⟨Z603,(R (R Z4847 u76 76) u100 100),Z603,Z603⟩,⟨Z1723,Z5209,Z1723,Z1723⟩,⟨(R u52 Z2684 52),Z5646,(R u52 Z2684 52),(R u52 Z2684 52)⟩,⟨Z3759,Z7197,Z3759,Z3759⟩⟩,⟨⟨(R u65 Z843 65),Z4933,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u103 (R u71 Z2022 71) 103),Z5291,(R u103 (R u71 Z2022 71) 103),(R u103 (R u71 Z2022 71) 103)⟩,⟨(R Z2928 u128 128),(R (R Z5732 u102 102) u114 114),(R Z2928 u128 128),(R Z2928 u128 128)⟩,⟨Z4083,Z7490,Z4083,Z4083⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4563,Z7799,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u7 Z1141 7),(R (R Z5067 u84 84) u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R Z5388 u90 90) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨Z3357,(R Z6362 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4768 u76 76) u90 90),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5154 u84 84),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2507,(R (R Z5592 u100 100) u114 114),Z2507,Z2507⟩,⟨Z3609,Z7024,Z3609,Z3609⟩⟩,⟨⟨(R u30 Z669 30),(R Z4867 u76 76),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R (R Z1788 u3 3) u39 39),(R Z5238 u107 107),(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨Z2758,(R (R Z5666 u100 100) u114 114),Z2758,Z2758⟩,⟨Z3808,(R Z7248 u28 28),Z3808,Z3808⟩⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z4954 u100 100),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R u57 Z2091 57),Z5308,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2957 121),Z5761,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4191 u90 90),Z7539,(R Z4191 u90 90),(R Z4191 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4643,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z1233 u72 72) u84 84) u87 87),(R (R Z5084 u84 84) u90 90),(R (R (R Z1233 u72 72) u84 84) u87 87),(R (R (R Z1233 u72 72) u84 84) u87 87)⟩,⟨Z2336,(R (R Z5405 u90 90) u114 114),Z2336,Z2336⟩,⟨Z3417,Z6886,Z3417,Z3417⟩⟩,⟨⟨Z456,(R (R (R Z4790 u76 76) u90 90) u107 107),Z456,Z456⟩,⟨Z1586,(R (R Z5172 u84 84) u114 114),Z1586,Z1586⟩,⟨(R u52 Z2623 52),(R Z5608 u107 107),(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3670,Z7077,Z3670,Z3670⟩⟩,⟨⟨(R Z704 u94 94),(R Z4888 u76 76),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u52 (R u4 Z1834 4) 52),(R Z5254 u100 100),(R u52 (R u4 Z1834 4) 52),(R u52 (R u4 Z1834 4) 52)⟩,⟨Z2832,(R Z5683 u100 100),Z2832,Z2832⟩,⟨Z3859,Z7287,Z3859,Z3859⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z4986,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5340 u90 90) u100 100),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z3034 57),(R (R Z5803 u107 107) u114 114),(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨(R (R Z4267 u90 90) u100 100),(R Z7588 u28 28),(R (R Z4267 u90 90) u100 100),(R (R Z4267 u90 90) u100 100)⟩⟩⟩,⟨⟨⟨Z268,Z4707,Z268,Z268⟩,⟨(R Z1363 u28 28),(R (R Z5118 u84 84) u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2404,(R Z5444 u100 100),Z2404,Z2404⟩,⟨Z3455,Z6905,Z3455,Z3455⟩⟩,⟨⟨(R Z515 u3 3),(R (R Z4829 u76 76) u107 107),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨Z1659,(R Z5190 u84 84),Z1659,Z1659⟩,⟨(R u52 Z2668 52),Z5628,(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3715,(R Z7129 u28 28),Z3715,Z3715⟩⟩,⟨⟨Z776,(R (R Z4912 u84 84) u107 107),Z776,Z776⟩,⟨Z1931,Z5273,Z1931,Z1931⟩,⟨Z2862,(R Z5700 u100 100),Z2862,Z2862⟩,⟨(R (R Z4003 u76 76) u100 100),Z7410,(R (R Z4003 u76 76) u100 100),(R (R Z4003 u76 76) u100 100)⟩⟩,⟨⟨Z1056,(R Z5005 u102 102),Z1056,Z1056⟩,⟨Z2194,(R (R Z5356 u90 90) u100 100),Z2194,Z2194⟩,⟨(R u126 Z3207 126),(R Z5841 u114 114),(R u126 Z3207 126),(R u126 Z3207 126)⟩,⟨Z4359,Z7639,Z4359,Z4359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4507 u100 100),(R Z7749 u28 28),(R u1 Z13 1)⟩,⟨Z1115,(R Z5045 u114 114),Z1115,Z1115⟩,⟨Z2254,(R (R Z5376 u90 90) u114 114),Z2254,Z2254⟩,⟨Z3325,(R Z6062 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R (R Z4751 u76 76) u84 84),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨Z1427,(R (R Z5140 u84 84) u102 102),Z1427,Z1427⟩,⟨Z2485,Z5491,Z2485,Z2485⟩,⟨Z3551,Z6976,Z3551,Z3551⟩⟩,⟨⟨(R u93 Z631 93),(R (R Z4852 u76 76) u102 102),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1732,(R Z5213 u107 107),Z1732,Z1732⟩,⟨Z2719,Z5652,Z2719,Z2719⟩,⟨Z3763,Z7204,Z3763,Z3763⟩⟩,⟨⟨(R u65 Z851 65),(R Z4939 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2042,Z5295,Z2042,Z2042⟩,⟨(R u57 Z2940 57),(R (R Z5738 u102 102) u114 114),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4099 u114 114),Z7498,(R Z4099 u114 114),(R Z4099 u114 114)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4591 u107 107),Z7809,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u7 Z1148 7),(R Z5071 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z5392 u90 90),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3375,Z6422,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4775 u76 76) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z5158 u84 84) u107 107),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u121 Z2544 121),(R Z5596 u100 100),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3615,Z7039,Z3615,Z3615⟩⟩,⟨⟨Z682,(R (R Z4871 u76 76) u107 107),Z682,Z682⟩,⟨(R (R (R Z1815 u67 67) u100 100) u107 107),Z5242,(R (R (R Z1815 u67 67) u100 100) u107 107),(R (R (R Z1815 u67 67) u100 100) u107 107)⟩,⟨(R Z2767 u125 125),(R Z5671 u100 100),(R Z2767 u125 125),(R Z2767 u125 125)⟩,⟨Z3822,(R Z7254 u28 28),Z3822,Z3822⟩⟩,⟨⟨Z917,Z4959,Z917,Z917⟩,⟨(R u121 Z2115 121),(R (R Z5315 u90 90) u100 100),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R u121 Z2964 121) u125 125),Z5772,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,⟨(R Z4211 u102 102),Z7549,(R Z4211 u102 102),(R Z4211 u102 102)⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),Z4659,(R u4 Z161 4),(R u4 Z161 4)⟩,⟨(R u57 Z1250 57),(R (R Z5090 u84 84) u100 100),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2345 u125 125),(R Z5410 u90 90),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3427,Z6890,Z3427,Z3427⟩⟩,⟨⟨Z473,(R (R Z4795 u76 76) u90 90),Z473,Z473⟩,⟨(R u30 Z1609 30),(R Z5176 u84 84),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2652,Z5614,Z2652,Z2652⟩,⟨Z3675,Z7084,Z3675,Z3675⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4892 u76 76) u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u52 (R u4 Z1838 4) 52),(R (R Z5259 u102 102) u107 107),(R u52 (R u4 Z1838 4) 52),(R u52 (R u4 Z1838 4) 52)⟩,⟨Z2840,(R (R Z5687 u100 100) u114 114),Z2840,Z2840⟩,⟨Z3864,(R Z7322 u28 28),Z3864,Z3864⟩⟩,⟨⟨(R u4 Z973 4),Z4990,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2166,(R Z5344 u90 90),Z2166,Z2166⟩,⟨(R u121 Z3055 121),(R Z5815 u107 107),(R u121 Z3055 121),(R u121 Z3055 121)⟩,⟨(R Z4283 u90 90),(R Z7592 u28 28),(R Z4283 u90 90),(R Z4283 u90 90)⟩⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z4723,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1369,(R Z5123 u84 84),Z1369,Z1369⟩,⟨(R u103 Z2429 103),(R Z5450 u100 100),(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3471,Z6912,Z3471,Z3471⟩⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),(R Z4835 u76 76),(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨(R u1 Z1678 1),(R (R Z5196 u90 90) u100 100),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u52 Z2672 52),Z5633,(R u52 Z2672 52),(R u52 Z2672 52)⟩,⟨Z3722,Z7146,Z3722,Z3722⟩⟩,⟨⟨Z784,(R Z4916 u84 84),Z784,Z784⟩,⟨(R Z1947 u54 54),(R Z5277 u107 107),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R Z2873 u87 87),(R Z5704 u100 100),(R Z2873 u87 87),(R Z2873 u87 87)⟩,⟨(R Z4023 u76 76),(R Z7445 u28 28),(R Z4023 u76 76),(R Z4023 u76 76)⟩⟩,⟨⟨Z1076,Z5016,Z1076,Z1076⟩,⟨Z2210,(R (R Z5360 u90 90) u100 100),Z2210,Z2210⟩,⟨(R (R Z3232 u61 61) u64 64),Z5848,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,⟨Z4431,(R Z7690 u28 28),Z4431,Z4431⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4531 u102 102) u114 114),(R Z7756 u28 28),(R u1 Z17 1)⟩,⟨(R Z1124 u94 94),(R Z5058 u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2258,(R Z5380 u90 90),Z2258,Z2258⟩,⟨Z3333,Z6090,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4757 u76 76) u84 84) u102 102),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5145 u84 84) u102 102),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2493,Z5504,Z2493,Z2493⟩,⟨Z3568,(R Z6993 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R (R Z4857 u76 76) u102 102),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),Z5217,(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R (R Z5657 u100 100) u102 102) u114 114),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3780,Z7211,Z3780,Z3780⟩⟩,⟨⟨Z864,(R (R Z4943 u90 90) u107 107),Z864,Z864⟩,⟨(R Z2053 u39 39),(R Z5299 u114 114),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u57 Z2947 57),(R Z5748 u102 102),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R (R Z4127 u84 84) u90 90),Z7515,(R (R Z4127 u84 84) u90 90),(R (R Z4127 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4611 u107 107),Z7826,(R u1 Z42 1)⟩,⟨Z1203,(R (R (R Z5076 u84 84) u90 90) u100 100),Z1203,Z1203⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z5397 u90 90) u114 114),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3382,(R Z6546 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z431 65),(R Z4781 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5162 u84 84) u107 107),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u121 Z2551 121),(R Z5600 u102 102),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3644,Z7048,Z3644,Z3644⟩⟩,⟨⟨Z689,(R (R Z4877 u76 76) u114 114),Z689,Z689⟩,⟨Z1823,Z5246,Z1823,Z1823⟩,⟨(R u126 Z2800 126),(R (R Z5675 u100 100) u107 107),(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3830,Z7267,Z3830,Z3830⟩⟩,⟨⟨(R Z938 u3 3),Z4963,(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R u121 Z2128 121),(R Z5319 u90 90),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3019 57),Z5785,(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R Z4231 u114 114),Z7560,(R Z4231 u114 114),(R Z4231 u114 114)⟩⟩⟩,⟨⟨⟨(R u4 (R Z165 u3 3) 4),(R Z4675 u114 114),(R u4 (R Z165 u3 3) 4),(R u4 (R Z165 u3 3) 4)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5096 u84 84) u114 114),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u126 Z2380 126),(R Z5414 u90 90),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3439,Z6894,Z3439,Z3439⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4802 u76 76) u102 102),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1637,(R (R Z5181 u84 84) u114 114),Z1637,Z1637⟩,⟨Z2659,(R Z5618 u107 107),Z2659,Z2659⟩,⟨Z3690,Z7096,Z3690,Z3690⟩⟩,⟨⟨(R u7 Z722 7),(R Z4903 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1894 u39 39),(R Z5264 u102 102),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R Z2850 u39 39),(R Z5692 u100 100),(R Z2850 u39 39),(R Z2850 u39 39)⟩,⟨Z3880,(R Z7354 u28 28),Z3880,Z3880⟩⟩,⟨⟨(R u4 Z982 4),(R Z4994 u100 100),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2175,(R Z5348 u90 90),Z2175,Z2175⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z5823 u114 114),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨(R Z4303 u90 90),Z7598,(R Z4303 u90 90),(R Z4303 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 Z302 7),(R Z4736 u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1375,(R (R (R Z5127 u84 84) u100 100) u102 102),Z1375,Z1375⟩,⟨(R (R Z2450 u79 79) u107 107),(R Z5457 u102 102),(R (R Z2450 u79 79) u107 107),(R (R Z2450 u79 79) u107 107)⟩,⟨Z3503,Z6926,Z3503,Z3503⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4839 u76 76) u100 100),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u65 Z1695 65),(R Z5200 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u52 Z2676 52),Z5637,(R u52 Z2676 52),(R u52 Z2676 52)⟩,⟨Z3732,Z7153,Z3732,Z3732⟩⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u79 79),Z4922,(R (R (R Z809 u72 72) u76 76) u79 79),(R (R (R Z809 u72 72) u76 76) u79 79)⟩,⟨(R u103 (R u71 Z2007 71) 103),(R Z5282 u107 107),(R u103 (R u71 Z2007 71) 103),(R u103 (R u71 Z2007 71) 103)⟩,⟨(R u52 Z2897 52),(R Z5714 u102 102),(R u52 Z2897 52),(R u52 Z2897 52)⟩,⟨(R Z4043 u76 76),(R Z7452 u28 28),(R Z4043 u76 76),(R Z4043 u76 76)⟩⟩,⟨⟨Z1082,Z5020,Z1082,Z1082⟩,⟨Z2242,(R (R (R Z5364 u90 90) u102 102) u107 107),Z2242,Z2242⟩,⟨Z3257,(R Z5855 u114 114),Z3257,Z3257⟩,⟨(R Z4447 u114 114),Z7707,(R Z4447 u114 114),(R Z4447 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4547 u102 102),(R Z7765 u28 28),(R u65 Z23 65)⟩,⟨(R u7 Z1132 7),(R Z5063 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2262,(R (R (R Z5384 u90 90) u107 107) u114 114),Z2262,Z2262⟩,⟨Z3351,Z6270,Z3351,Z3351⟩⟩,⟨⟨(R u1 Z395 1),(R (R (R Z4762 u76 76) u84 84) u114 114),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u93 Z1485 93),(R Z5149 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2503 u128 128),(R Z5588 u100 100),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3574,Z7003,Z3574,Z3574⟩⟩,⟨⟨Z657,(R (R Z4862 u76 76) u114 114),Z657,Z657⟩,⟨Z1765,Z5221,Z1765,Z1765⟩,⟨(R Z2745 u61 61),(R (R Z5661 u100 100) u102 102),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3801,Z7223,Z3801,Z3801⟩⟩,⟨⟨Z879,(R Z4948 u90 90),Z879,Z879⟩,⟨(R (R (R Z2082 u72 72) u100 100) u102 102),Z5303,(R (R (R Z2082 u72 72) u100 100) u102 102),(R (R (R Z2082 u72 72) u100 100) u102 102)⟩,⟨(R u121 Z2952 121),(R Z5754 u107 107),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z4163 u84 84),(R Z7527 u28 28),(R Z4163 u84 84),(R Z4163 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4627 u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1223,(R (R Z5080 u84 84) u90 90),Z1223,Z1223⟩,⟨(R Z2321 u61 61),(R Z5401 u90 90),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3388,Z6614,Z3388,Z3388⟩⟩,⟨⟨Z450,(R (R Z4786 u76 76) u90 90),Z450,Z450⟩,⟨(R Z1574 u29 29),(R Z5168 u84 84),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2613,(R Z5604 u102 102),Z2613,Z2613⟩,⟨Z3651,Z7065,Z3651,Z3651⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4883 u76 76) u114 114),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u52 (R u4 Z1828 4) 52),(R Z5250 u100 100),(R u52 (R u4 Z1828 4) 52),(R u52 (R u4 Z1828 4) 52)⟩,⟨Z2825,(R (R Z5679 u100 100) u107 107),Z2825,Z2825⟩,⟨Z3837,Z7279,Z3837,Z3837⟩⟩,⟨⟨(R Z943 u3 3),(R Z4982 u107 107),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z2145,(R Z5323 u90 90),Z2145,Z2145⟩,⟨(R u57 Z3030 57),(R (R Z5796 u107 107) u114 114),(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨Z4247,(R Z7578 u28 28),Z4247,Z4247⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4691 u114 114),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5101 u84 84),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u126 Z2393 126),Z5433,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3446,Z6898,Z3446,Z3446⟩⟩,⟨⟨Z500,(R Z4811 u76 76),Z500,Z500⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5186 u84 84),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R Z2663 u116 116),(R Z5623 u107 107),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3708,Z7114,Z3708,Z3708⟩⟩,⟨⟨Z765,(R Z4908 u84 84),Z765,Z765⟩,⟨Z1914,Z5269,Z1914,Z1914⟩,⟨(R u103 Z2854 103),(R (R Z5696 u100 100) u114 114),(R u103 Z2854 103),(R u103 Z2854 103)⟩,⟨Z3884,Z7398,Z3884,Z3884⟩⟩,⟨⟨Z1023,(R Z4998 u100 100),Z1023,Z1023⟩,⟨Z2185,(R (R (R Z5352 u90 90) u100 100) u102 102),Z2185,Z2185⟩,⟨(R Z3120 u128 128),Z5833,(R Z3120 u128 128),(R Z3120 u128 128)⟩,⟨Z4331,Z7615,Z4331,Z4331⟩⟩⟩,⟨⟨⟨(R u7 Z309 7),(R (R Z4742 u76 76) u107 107),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1384,(R (R (R Z5132 u84 84) u100 100) u114 114),Z1384,Z1384⟩,⟨Z2463,(R Z5467 u114 114),Z2463,Z2463⟩,⟨Z3519,Z6940,Z3519,Z3519⟩⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4843 u76 76) u100 100) u114 114),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u65 Z1704 65),(R Z5204 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u52 Z2680 52),(R Z5641 u114 114),(R u52 Z2680 52),(R u52 Z2680 52)⟩,⟨Z3738,Z7184,Z3738,Z3738⟩⟩,⟨⟨(R u1 Z817 1),Z4927,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u103 (R u71 Z2016 71) 103),(R Z5286 u114 114),(R u103 (R u71 Z2016 71) 103),(R u103 (R u71 Z2016 71) 103)⟩,⟨Z2914,(R (R Z5723 u102 102) u107 107),Z2914,Z2914⟩,⟨Z4063,Z7474,Z4063,Z4063⟩⟩,⟨⟨(R Z1099 u54 54),(R Z5030 u114 114),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z2246,(R (R Z5368 u90 90) u102 102),Z2246,Z2246⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z5861 u114 114),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩,⟨Z4463,(R Z7737 u28 28),Z4463,Z4463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4495 u100 100),(R Z7744 u28 28),(R u1 Z6 1)⟩,⟨Z1109,(R Z5042 u114 114),Z1109,Z1109⟩,⟨Z2251,(R (R Z5373 u90 90) u107 107),Z2251,Z2251⟩,⟨Z3321,Z6030,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z337 7),(R Z4748 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1391,(R (R Z5137 u84 84) u100 100),Z1391,Z1391⟩,⟨(R Z2479 u64 64),(R Z5479 u107 107),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3546,(R Z6961 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R Z620 u29 29),(R (R Z4848 u76 76) u100 100),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1724,(R Z5210 u100 100),Z1724,Z1724⟩,⟨(R u52 Z2685 52),Z5648,(R u52 Z2685 52),(R u52 Z2685 52)⟩,⟨Z3760,Z7198,Z3760,Z3760⟩⟩,⟨⟨(R u65 Z845 65),Z4935,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u103 (R u71 Z2023 71) 103),(R Z5292 u114 114),(R u103 (R u71 Z2023 71) 103),(R u103 (R u71 Z2023 71) 103)⟩,⟨(R (R Z2929 u116 116) u128 128),(R Z5733 u102 102),(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩,⟨(R Z4087 u107 107),(R Z7491 u28 28),(R Z4087 u107 107),(R Z4087 u107 107)⟩⟩⟩,⟨⟨⟨Z35,Z4571,Z7800,Z35⟩,⟨(R u7 Z1143 7),(R Z5068 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2291 u76 76) u107 107),(R (R Z5389 u90 90) u107 107),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3359,Z6374,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z415 65),(R Z4771 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5155 u84 84),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u57 Z2509 57),(R Z5593 u100 100),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3610,Z7026,Z3610,Z3610⟩⟩,⟨⟨(R Z674 u46 46),(R (R Z4868 u76 76) u107 107),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R (R Z1790 u3 3) u39 39),Z5239,(R (R Z1790 u3 3) u39 39),(R (R Z1790 u3 3) u39 39)⟩,⟨Z2761,(R Z5667 u100 100),Z2761,Z2761⟩,⟨Z3809,(R Z7249 u28 28),Z3809,Z3809⟩⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z4955 u102 102),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u57 Z2093 57),Z5309,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2961 121),(R Z5762 u114 114),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z4195,Z7541,Z4195,Z4195⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4647,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R (R Z1234 u72 72) u84 84),(R (R Z5085 u84 84) u90 90),(R (R Z1234 u72 72) u84 84),(R (R Z1234 u72 72) u84 84)⟩,⟨Z2339,(R (R Z5406 u90 90) u114 114),Z2339,Z2339⟩,⟨Z3422,Z6887,Z3422,Z3422⟩⟩,⟨⟨Z459,(R (R Z4792 u76 76) u90 90),Z459,Z459⟩,⟨(R u93 Z1592 93),(R Z5173 u84 84),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2625,Z5609,Z2625,Z2625⟩,⟨Z3671,Z7078,Z3671,Z3671⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4889 u76 76) u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u52 Z1835 52),(R Z5255 u100 100),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨Z2834,(R Z5684 u100 100),Z2834,Z2834⟩,⟨Z3860,Z7300,Z3860,Z3860⟩⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),Z4987,(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z5341 u90 90) u102 102),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z3045 121),(R (R Z5805 u107 107) u114 114),(R u121 Z3045 121),(R u121 Z3045 121)⟩,⟨(R (R Z4271 u90 90) u102 102),(R Z7589 u28 28),(R (R Z4271 u90 90) u102 102),(R (R Z4271 u90 90) u102 102)⟩⟩⟩,⟨⟨⟨Z269,Z4711,Z269,Z269⟩,⟨(R Z1364 u28 28),(R Z5119 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2407,(R Z5447 u100 100),Z2407,Z2407⟩,⟨Z3458,Z6906,Z3458,Z3458⟩⟩,⟨⟨(R Z519 u3 3),(R Z4830 u76 76),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R u1 Z1663 1),(R Z5191 u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u52 Z2669 52),Z5629,(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3716,(R Z7130 u28 28),Z3716,Z3716⟩⟩,⟨⟨Z777,(R Z4913 u84 84),Z777,Z777⟩,⟨Z1937,Z5274,Z1937,Z1937⟩,⟨(R u103 Z2863 103),(R Z5701 u100 100),(R u103 Z2863 103),(R u103 Z2863 103)⟩,⟨(R (R Z4007 u76 76) u102 102),(R Z7413 u28 28),(R (R Z4007 u76 76) u102 102),(R (R Z4007 u76 76) u102 102)⟩⟩,⟨⟨(R u93 Z1058 93),(R Z5007 u102 102),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z2196,(R (R (R Z5357 u90 90) u100 100) u114 114),Z2196,Z2196⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z5842 u114 114),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨Z4363,(R Z7648 u28 28),Z4363,Z4363⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4511 u100 100),(R Z7753 u28 28),(R u1 Z14 1)⟩,⟨Z1118,Z5047,Z1118,Z1118⟩,⟨Z2255,(R Z5377 u90 90),Z2255,Z2255⟩,⟨Z3326,Z6070,Z3326,Z3326⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R (R (R Z4752 u76 76) u84 84) u90 90),(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5141 u84 84) u102 102),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2487,(R Z5497 u114 114),Z2487,Z2487⟩,⟨Z3560,Z6977,Z3560,Z3560⟩⟩,⟨⟨Z632,(R (R (R Z4853 u76 76) u102 102) u114 114),Z632,Z632⟩,⟨Z1734,Z5214,Z1734,Z1734⟩,⟨Z2731,(R (R Z5653 u100 100) u102 102),Z2731,Z2731⟩,⟨Z3775,(R Z7205 u28 28),Z3775,Z3775⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4940 u90 90) u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2044,Z5296,Z2044,Z2044⟩,⟨(R u57 Z2941 57),(R (R Z5739 u102 102) u114 114),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4103,Z7500,Z4103,Z4103⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4595 u107 107),Z7811,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u7 Z1149 7),(R Z5072 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2295,(R Z5393 u90 90),Z2295,Z2295⟩,⟨Z3376,Z6446,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z427 65),(R Z4776 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R (R Z5159 u84 84) u107 107) u114 114),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u121 Z2547 121),(R Z5597 u100 100),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3620,Z7040,Z3620,Z3620⟩⟩,⟨⟨Z683,(R (R Z4874 u76 76) u107 107),Z683,Z683⟩,⟨Z1819,Z5243,Z1819,Z1819⟩,⟨(R Z2769 u125 125),(R (R Z5672 u100 100) u107 107),(R Z2769 u125 125),(R Z2769 u125 125)⟩,⟨Z3823,(R Z7256 u28 28),Z3823,Z3823⟩⟩,⟨⟨Z919,(R Z4960 u114 114),Z919,Z919⟩,⟨(R u121 Z2117 121),(R (R Z5316 u90 90) u102 102),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z5774 u114 114),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨Z4215,Z7552,Z4215,Z4215⟩⟩⟩,⟨⟨⟨(R u4 (R Z162 u3 3) 4),Z4663,(R u4 (R Z162 u3 3) 4),(R u4 (R Z162 u3 3) 4)⟩,⟨(R Z1256 u29 29),(R (R Z5093 u84 84) u107 107),(R Z1256 u29 29),(R Z1256 u29 29)⟩,⟨(R Z2346 u125 125),(R Z5411 u90 90),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3428,(R Z6891 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z484,(R (R Z4796 u76 76) u90 90),Z484,Z484⟩,⟨Z1614,(R (R Z5178 u84 84) u114 114),Z1614,Z1614⟩,⟨Z2655,Z5615,Z2655,Z2655⟩,⟨Z3677,(R Z7085 u28 28),Z3677,Z3677⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4893 u76 76) u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1871,(R Z5260 u102 102),Z1871,Z1871⟩,⟨Z2847,(R Z5688 u100 100),Z2847,Z2847⟩,⟨Z3866,Z7337,Z3866,Z3866⟩⟩,⟨⟨(R u52 Z974 52),(R (R Z4991 u100 100) u102 102),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z2169,(R Z5345 u90 90),Z2169,Z2169⟩,⟨(R u121 Z3057 121),(R Z5816 u107 107),(R u121 Z3057 121),(R u121 Z3057 121)⟩,⟨(R (R Z4291 u90 90) u114 114),(R Z7593 u28 28),(R (R Z4291 u90 90) u114 114),(R (R Z4291 u90 90) u114 114)⟩⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z4727,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1370,(R Z5124 u84 84),Z1370,Z1370⟩,⟨Z2430,(R Z5451 u100 100),Z2430,Z2430⟩,⟨Z3472,Z6913,Z3472,Z3472⟩⟩,⟨⟨(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107),(R Z4836 u76 76),(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107),(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107)⟩,⟨(R u65 Z1689 65),(R (R Z5197 u90 90) u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u52 Z2673 52),Z5634,(R u52 Z2673 52),(R u52 Z2673 52)⟩,⟨Z3724,Z7147,Z3724,Z3724⟩⟩,⟨⟨Z800,(R Z4917 u84 84),Z800,Z800⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5278 u107 107),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2878,(R Z5705 u100 100),Z2878,Z2878⟩,⟨(R (R Z4027 u76 76) u114 114),(R Z7448 u28 28),(R (R Z4027 u76 76) u114 114),(R (R Z4027 u76 76) u114 114)⟩⟩,⟨⟨Z1077,Z5017,Z1077,Z1077⟩,⟨Z2212,(R (R Z5361 u90 90) u100 100),Z2212,Z2212⟩,⟨(R (R Z3233 u61 61) u64 64),Z5852,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,⟨(R Z4435 u107 107),(R Z7693 u28 28),(R Z4435 u107 107),(R Z4435 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R Z4535 u102 102),(R Z7759 u28 28),(R (R u1 Z18 1) u3 3)⟩,⟨(R Z1126 u94 94),(R Z5060 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2259,(R Z5381 u90 90),Z2259,Z2259⟩,⟨Z3337,(R Z6130 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z387,(R (R Z4758 u76 76) u84 84),Z387,Z387⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5146 u84 84) u102 102),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2495,Z5505,Z2495,Z2495⟩,⟨Z3569,(R Z6994 u28 28),Z3569,Z3569⟩⟩,⟨⟨Z652,(R (R Z4859 u76 76) u107 107),Z652,Z652⟩,⟨(R (R Z1762 u100 100) u114 114),Z5218,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z5658 u100 100) u102 102),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3782,Z7212,Z3782,Z3782⟩⟩,⟨⟨Z873,(R Z4945 u90 90),Z873,Z873⟩,⟨(R Z2054 u39 39),(R Z5300 u114 114),(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5751 u102 102),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R Z4131 u84 84),Z7518,(R Z4131 u84 84),(R Z4131 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4615 u107 107),Z7831,(R u1 Z44 1)⟩,⟨Z1205,(R (R (R Z5077 u84 84) u90 90) u102 102),Z1205,Z1205⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5398 u90 90),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3384,(R Z6550 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z436,(R Z4782 u76 76),Z436,Z436⟩,⟨Z1553,(R Z5165 u84 84),Z1553,Z1553⟩,⟨(R u52 Z2564 52),(R Z5601 u102 102),(R u52 Z2564 52),(R u52 Z2564 52)⟩,⟨Z3645,Z7049,Z3645,Z3645⟩⟩,⟨⟨Z691,(R Z4879 u76 76),Z691,Z691⟩,⟨(R u52 Z1824 52),(R (R Z5247 u100 100) u102 102),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u126 Z2807 126),(R (R Z5676 u100 100) u107 107),(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3831,Z7268,Z3831,Z3831⟩⟩,⟨⟨(R Z940 u3 3),(R Z4979 u100 100),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R Z2131 u107 107),(R Z5320 u90 90),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u57 Z3021 57),Z5788,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨Z4235,Z7561,Z4235,Z4235⟩⟩⟩,⟨⟨⟨(R u4 (R Z166 u3 3) 4),(R Z4679 u114 114),(R u4 (R Z166 u3 3) 4),(R u4 (R Z166 u3 3) 4)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5097 u84 84),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u126 Z2384 126),(R Z5415 u90 90),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3441,Z6895,Z3441,Z3441⟩⟩,⟨⟨(R Z491 u90 90),(R Z4803 u76 76),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1638,(R (R Z5182 u84 84) u114 114),Z1638,Z1638⟩,⟨(R Z2660 u116 116),(R (R Z5619 u107 107) u114 114),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3691,(R Z7097 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R u7 Z723 7),(R Z4904 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1895 u39 39),(R Z5266 u102 102),(R Z1895 u39 39),(R Z1895 u39 39)⟩,⟨(R Z2851 u39 39),(R (R Z5693 u100 100) u114 114),(R Z2851 u39 39),(R Z2851 u39 39)⟩,⟨Z3881,(R Z7357 u28 28),Z3881,Z3881⟩⟩,⟨⟨(R u52 Z983 52),(R Z4995 u100 100),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨Z2177,(R Z5349 u90 90),Z2177,Z2177⟩,⟨Z3107,(R Z5824 u114 114),Z3107,Z3107⟩,⟨(R Z4307 u90 90),Z7601,(R Z4307 u90 90),(R Z4307 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4738 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1376,(R (R Z5128 u84 84) u100 100),Z1376,Z1376⟩,⟨Z2454,(R Z5461 u102 102),Z2454,Z2454⟩,⟨Z3505,Z6934,Z3505,Z3505⟩⟩,⟨⟨Z553,(R (R (R Z4840 u76 76) u100 100) u107 107),Z553,Z553⟩,⟨(R u65 Z1700 65),(R Z5201 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u52 Z2677 52),(R Z5638 u114 114),(R u52 Z2677 52),(R u52 Z2677 52)⟩,⟨Z3733,Z7154,Z3733,Z3733⟩⟩,⟨⟨(R (R Z810 u72 72) u76 76),Z4924,(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨(R u103 (R u71 Z2010 71) 103),(R Z5283 u107 107),(R u103 (R u71 Z2010 71) 103),(R u103 (R u71 Z2010 71) 103)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z5715 u102 102),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,⟨(R Z4051 u84 84),Z7461,(R Z4051 u84 84),(R Z4051 u84 84)⟩⟩,⟨⟨(R u30 Z1084 30),(R Z5022 u107 107),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z2243,(R (R Z5365 u90 90) u102 102),Z2243,Z2243⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z5856 u114 114),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩,⟨Z4451,Z7727,Z4451,Z4451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4551 u102 102),Z7769,(R u65 Z31 65)⟩,⟨(R u7 Z1135 7),(R (R Z5064 u84 84) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2264,(R (R Z5385 u90 90) u107 107),Z2264,Z2264⟩,⟨Z3352,Z6294,Z3352,Z3352⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4765 u76 76) u84 84),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u93 Z1487 93),(R Z5150 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2504 u128 128),(R (R Z5589 u100 100) u107 107),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3575,Z7005,Z3575,Z3575⟩⟩,⟨⟨(R u30 Z660 30),(R Z4863 u76 76),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨Z1773,(R Z5235 u100 100),Z1773,Z1773⟩,⟨Z2748,(R (R Z5662 u100 100) u102 102),Z2748,Z2748⟩,⟨Z3803,Z7227,Z3803,Z3803⟩⟩,⟨⟨Z882,(R Z4949 u90 90),Z882,Z882⟩,⟨Z2083,Z5305,Z2083,Z2083⟩,⟨(R u121 Z2953 121),(R (R Z5755 u107 107) u114 114),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R (R Z4167 u84 84) u114 114),(R Z7530 u28 28),(R (R Z4167 u84 84) u114 114),(R (R Z4167 u84 84) u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4631,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R Z5081 u84 84) u90 90),(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R (R Z1229 u72 72) u84 84) u87 87)⟩,⟨Z2325,(R Z5402 u90 90),Z2325,Z2325⟩,⟨Z3390,Z6650,Z3390,Z3390⟩⟩,⟨⟨Z452,(R (R (R Z4787 u76 76) u90 90) u100 100),Z452,Z452⟩,⟨Z1578,(R Z5169 u84 84),Z1578,Z1578⟩,⟨(R u52 Z2617 52),(R Z5605 u102 102),(R u52 Z2617 52),(R u52 Z2617 52)⟩,⟨Z3661,(R Z7072 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R Z701 u94 94),(R Z4884 u76 76),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u4 Z1831 4),(R Z5251 u100 100),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2826,(R Z5680 u100 100),Z2826,Z2826⟩,⟨Z3840,Z7280,Z3840,Z3840⟩⟩,⟨⟨Z958,Z4983,Z958,Z958⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5324 u90 90),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z3031 57),(R Z5799 u107 107),(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨Z4251,Z7581,Z4251,Z4251⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4695,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1341,(R (R Z5115 u84 84) u100 100),Z1341,Z1341⟩,⟨(R Z2396 u102 102),(R Z5437 u114 114),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3447,Z6900,Z3447,Z3447⟩⟩,⟨⟨Z503,(R (R Z4826 u76 76) u100 100),Z503,Z503⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5187 u84 84),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R Z2664 u116 116),(R Z5624 u107 107),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3710,Z7120,Z3710,Z3710⟩⟩,⟨⟨Z770,(R (R Z4909 u84 84) u100 100),Z770,Z770⟩,⟨(R (R Z1922 u69 69) u102 102),Z5270,(R (R Z1922 u69 69) u102 102),(R (R Z1922 u69 69) u102 102)⟩,⟨Z2856,(R (R Z5697 u100 100) u114 114),Z2856,Z2856⟩,⟨Z3885,Z7402,Z3885,Z3885⟩⟩,⟨⟨(R Z1044 u29 29),(R Z4999 u100 100),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2186,(R (R Z5353 u90 90) u100 100),Z2186,Z2186⟩,⟨(R Z3121 u116 116),Z5835,(R Z3121 u116 116),(R Z3121 u116 116)⟩,⟨Z4339,Z7623,Z4339,Z4339⟩⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z4744 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1386,(R (R Z5133 u84 84) u100 100),Z1386,Z1386⟩,⟨Z2472,Z5469,Z2472,Z2472⟩,⟨Z3521,Z6946,Z3521,Z3521⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4844 u76 76) u100 100),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1706,(R Z5205 u90 90),Z1706,Z1706⟩,⟨(R u52 Z2681 52),(R Z5642 u114 114),(R u52 Z2681 52),(R u52 Z2681 52)⟩,⟨Z3739,Z7188,Z3739,Z3739⟩⟩,⟨⟨(R u1 Z823 1),(R Z4928 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u103 (R u71 Z2018 71) 103),Z5287,(R u103 (R u71 Z2018 71) 103),(R u103 (R u71 Z2018 71) 103)⟩,⟨Z2920,(R (R Z5724 u102 102) u107 107),Z2920,Z2920⟩,⟨Z4071,Z7479,Z4071,Z4071⟩⟩,⟨⟨Z1103,(R Z5036 u114 114),Z1103,Z1103⟩,⟨Z2247,(R (R Z5369 u90 90) u102 102),Z2247,Z2247⟩,⟨(R Z3263 u125 125),(R Z5862 u114 114),(R Z3263 u125 125),(R Z3263 u125 125)⟩,⟨Z4467,(R Z7738 u28 28),Z4467,Z4467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4499 u100 100),(R Z7745 u28 28),(R u1 Z7 1)⟩,⟨Z1112,(R Z5043 u114 114),Z1112,Z1112⟩,⟨Z2252,(R Z5374 u90 90),Z2252,Z2252⟩,⟨Z3322,Z6042,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z338 7),(R Z4749 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1392,(R (R Z5138 u84 84) u102 102),Z1392,Z1392⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z5480 u107 107),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3547,Z6968,Z3547,Z3547⟩⟩,⟨⟨Z621,(R (R Z4849 u76 76) u102 102),Z621,Z621⟩,⟨Z1726,(R Z5211 u102 102),Z1726,Z1726⟩,⟨(R u52 Z2686 52),Z5649,(R u52 Z2686 52),(R u52 Z2686 52)⟩,⟨Z3761,Z7202,Z3761,Z3761⟩⟩,⟨⟨(R u65 Z847 65),Z4936,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2030,Z5293,Z2030,Z2030⟩,⟨(R (R Z2930 u116 116) u128 128),(R Z5736 u102 102),(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩,⟨Z4091,Z7494,Z4091,Z4091⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4575,Z7803,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u7 Z1145 7),(R Z5069 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),(R Z5390 u90 90),(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3372,Z6398,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4772 u76 76) u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5156 u84 84),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u57 Z2512 57),(R Z5594 u100 100),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3611,Z7035,Z3611,Z3611⟩⟩,⟨⟨Z679,(R (R Z4869 u76 76) u107 107),Z679,Z679⟩,⟨(R (R Z1791 u3 3) u39 39),Z5240,(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,⟨Z2764,(R Z5669 u100 100),Z2764,Z2764⟩,⟨Z3818,(R Z7252 u28 28),Z3818,Z3818⟩⟩,⟨⟨(R (R Z915 u90 90) u114 114),Z4956,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u57 Z2095 57),Z5312,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2962 121),Z5766,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z4203,Z7543,Z4203,Z4203⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4651 u114 114),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1235,(R (R Z5086 u84 84) u90 90),Z1235,Z1235⟩,⟨(R Z2342 u125 125),(R (R Z5407 u90 90) u114 114),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3424,Z6888,Z3424,Z3424⟩⟩,⟨⟨Z461,(R (R (R Z4793 u76 76) u90 90) u114 114),Z461,Z461⟩,⟨(R (R Z1604 u79 79) u87 87),(R Z5174 u84 84),(R (R Z1604 u79 79) u87 87),(R (R Z1604 u79 79) u87 87)⟩,⟨Z2629,(R Z5611 u114 114),Z2629,Z2629⟩,⟨Z3672,Z7082,Z3672,Z3672⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4890 u76 76) u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u4 Z1836 4),(R Z5256 u100 100),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2836,(R Z5685 u100 100),Z2836,Z2836⟩,⟨Z3861,Z7301,Z3861,Z3861⟩⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z4988,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z2163,(R Z5342 u90 90),Z2163,Z2163⟩,⟨(R u121 Z3046 121),(R (R Z5806 u107 107) u114 114),(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R Z4275 u90 90),(R Z7590 u28 28),(R Z4275 u90 90),(R Z4275 u90 90)⟩⟩⟩,⟨⟨⟨Z270,Z4715,Z270,Z270⟩,⟨(R Z1365 u28 28),(R Z5120 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2411,(R (R Z5448 u100 100) u114 114),Z2411,Z2411⟩,⟨Z3469,Z6909,Z3469,Z3469⟩⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),(R (R Z4832 u76 76) u114 114),(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨(R u1 Z1666 1),(R Z5193 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u52 Z2670 52),Z5630,(R u52 Z2670 52),(R u52 Z2670 52)⟩,⟨Z3718,(R Z7132 u28 28),Z3718,Z3718⟩⟩,⟨⟨Z779,(R Z4914 u84 84),Z779,Z779⟩,⟨(R (R Z1945 u46 46) u54 54),Z5275,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u103 Z2865 103),(R Z5702 u100 100),(R u103 Z2865 103),(R u103 Z2865 103)⟩,⟨(R Z4011 u76 76),Z7419,(R Z4011 u76 76),(R Z4011 u76 76)⟩⟩,⟨⟨(R u93 Z1067 93),(R Z5009 u102 102),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2198,(R (R Z5358 u90 90) u100 100),Z2198,Z2198⟩,⟨Z3211,Z5844,Z3211,Z3211⟩,⟨(R Z4423 u100 100),Z7661,(R Z4423 u100 100),(R Z4423 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4523 u102 102),(R Z7754 u28 28),(R u1 Z15 1)⟩,⟨Z1121,Z5052,Z1121,Z1121⟩,⟨Z2256,(R Z5378 u90 90),Z2256,Z2256⟩,⟨Z3327,Z6078,Z3327,Z3327⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4755 u76 76) u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z5142 u84 84) u102 102) u114 114),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2489,(R Z5498 u114 114),Z2489,Z2489⟩,⟨Z3564,Z6979,Z3564,Z3564⟩⟩,⟨⟨(R u93 Z635 93),(R (R Z4854 u76 76) u102 102),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u114 114),Z5215,(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114)⟩,⟨Z2735,(R (R (R Z5654 u100 100) u102 102) u107 107),Z2735,Z2735⟩,⟨Z3776,Z7207,Z3776,Z3776⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4941 u90 90) u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2047,Z5297,Z2047,Z2047⟩,⟨(R u57 Z2945 57),(R (R Z5741 u102 102) u114 114),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4107,Z7504,Z4107,Z4107⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4603 u107 107),Z7823,(R u1 Z40 1)⟩,⟨Z1182,(R (R Z5073 u84 84) u90 90),Z1182,Z1182⟩,⟨Z2310,(R Z5395 u90 90),Z2310,Z2310⟩,⟨Z3378,(R Z6538 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4778 u76 76) u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z5160 u84 84) u107 107),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u121 Z2548 121),(R Z5598 u102 102),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3633,(R Z7043 u28 28),Z3633,Z3633⟩⟩,⟨⟨Z685,(R (R Z4875 u76 76) u107 107),Z685,Z685⟩,⟨Z1820,Z5244,Z1820,Z1820⟩,⟨(R Z2770 u125 125),(R (R Z5673 u100 100) u107 107),(R Z2770 u125 125),(R Z2770 u125 125)⟩,⟨Z3824,Z7261,Z3824,Z3824⟩⟩,⟨⟨Z921,Z4961,Z921,Z921⟩,⟨(R u121 Z2119 121),(R Z5317 u90 90),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z5777 u114 114),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨Z4223,Z7554,Z4223,Z4223⟩⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),Z4667,(R u4 (R Z163 u3 3) 4),(R u4 (R Z163 u3 3) 4)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5094 u84 84),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R Z2347 u125 125),(R Z5412 u90 90),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3430,Z6892,Z3430,Z3430⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4797 u76 76) u90 90),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u30 Z1620 30),(R (R Z5179 u84 84) u114 114),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2657,Z5616,Z2657,Z2657⟩,⟨Z3679,Z7087,Z3679,Z3679⟩⟩,⟨⟨(R u7 Z719 7),(R Z4899 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1879,(R Z5261 u102 102),Z1879,Z1879⟩,⟨(R Z2848 u39 39),(R Z5690 u100 100),(R Z2848 u39 39),(R Z2848 u39 39)⟩,⟨Z3868,Z7347,Z3868,Z3868⟩⟩,⟨⟨(R u4 Z976 4),(R Z4992 u100 100),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2171,(R (R Z5346 u90 90) u114 114),Z2171,Z2171⟩,⟨(R u121 Z3059 121),(R Z5817 u114 114),(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨(R Z4295 u90 90),(R Z7594 u28 28),(R Z4295 u90 90),(R Z4295 u90 90)⟩⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z4731,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1372,(R Z5125 u84 84),Z1372,Z1372⟩,⟨(R u103 Z2435 103),(R Z5452 u100 100),(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨Z3498,Z6920,Z3498,Z3498⟩⟩,⟨⟨(R (R (R Z545 u67 67) u79 79) u107 107),(R Z4837 u76 76),(R (R (R Z545 u67 67) u79 79) u107 107),(R (R (R Z545 u67 67) u79 79) u107 107)⟩,⟨(R u65 Z1692 65),(R Z5198 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u52 Z2674 52),Z5635,(R u52 Z2674 52),(R u52 Z2674 52)⟩,⟨Z3725,Z7148,Z3725,Z3725⟩⟩,⟨⟨(R (R (R Z805 u72 72) u76 76) u79 79),(R Z4918 u84 84),(R (R (R Z805 u72 72) u76 76) u79 79),(R (R (R Z805 u72 72) u76 76) u79 79)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5279 u107 107) u114 114),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u52 Z2884 52),(R Z5706 u100 100),(R u52 Z2884 52),(R u52 Z2884 52)⟩,⟨(R Z4031 u76 76),(R Z7449 u28 28),(R Z4031 u76 76),(R Z4031 u76 76)⟩⟩,⟨⟨Z1079,Z5018,Z1079,Z1079⟩,⟨Z2213,(R (R Z5362 u90 90) u100 100),Z2213,Z2213⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z5853 u114 114),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,⟨Z4439,(R Z7696 u28 28),Z4439,Z4439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4539 u102 102),(R Z7760 u28 28),(R u65 Z21 65)⟩,⟨(R Z1127 u94 94),(R (R Z5061 u84 84) u100 100),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2260,(R (R Z5382 u90 90) u107 107),Z2260,Z2260⟩,⟨Z3339,Z6138,Z3339,Z3339⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4760 u76 76) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5147 u84 84) u102 102),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2498,Z5508,Z2498,Z2498⟩,⟨Z3570,(R Z6995 u28 28),Z3570,Z3570⟩⟩,⟨⟨Z653,(R Z4860 u76 76),Z653,Z653⟩,⟨(R (R Z1763 u102 102) u114 114),Z5219,(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z5659 u100 100) u102 102),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3783,Z7216,Z3783,Z3783⟩⟩,⟨⟨Z875,(R (R Z4946 u90 90) u114 114),Z875,Z875⟩,⟨(R Z2055 u39 39),(R Z5301 u114 114),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u121 Z2949 121),(R Z5752 u102 102),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R (R Z4147 u84 84) u102 102),(R Z7523 u28 28),(R (R Z4147 u84 84) u102 102),(R (R Z4147 u84 84) u102 102)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4619 u107 107),Z7845,(R u1 Z45 1)⟩,⟨Z1207,(R (R Z5078 u84 84) u90 90),Z1207,Z1207⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5399 u90 90),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3385,(R Z6554 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z440,(R Z4783 u76 76),Z440,Z440⟩,⟨Z1560,(R (R Z5166 u84 84) u114 114),Z1560,Z1560⟩,⟨(R u52 Z2576 52),(R (R Z5602 u102 102) u114 114),(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3647,Z7050,Z3647,Z3647⟩⟩,⟨⟨Z693,(R Z4881 u76 76),Z693,Z693⟩,⟨(R u4 Z1825 4),(R Z5248 u100 100),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u126 Z2813 126),(R (R Z5677 u100 100) u107 107),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3833,Z7274,Z3833,Z3833⟩⟩,⟨⟨(R Z941 u3 3),(R Z4980 u102 102),(R Z941 u3 3),(R Z941 u3 3)⟩,⟨Z2136,(R (R Z5321 u90 90) u114 114),Z2136,Z2136⟩,⟨(R u57 Z3022 57),(R (R Z5790 u107 107) u114 114),(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨Z4239,Z7565,Z4239,Z4239⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4683 u114 114),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u30 Z1293 30),(R Z5098 u84 84),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R u126 Z2386 126),(R Z5417 u90 90),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3443,Z6896,Z3443,Z3443⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4805 u76 76),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1640,(R Z5184 u84 84),Z1640,Z1640⟩,⟨(R Z2661 u116 116),(R Z5621 u107 107),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3696,Z7103,Z3696,Z3696⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4905 u84 84) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1897 u39 39),(R Z5267 u102 102),(R Z1897 u39 39),(R Z1897 u39 39)⟩,⟨Z2852,(R (R Z5694 u100 100) u114 114),Z2852,Z2852⟩,⟨Z3882,(R Z7358 u28 28),Z3882,Z3882⟩⟩,⟨⟨(R u52 (R u4 Z986 4) 52),(R (R Z4996 u100 100) u114 114),(R u52 (R u4 Z986 4) 52),(R u52 (R u4 Z986 4) 52)⟩,⟨Z2180,(R Z5350 u90 90),Z2180,Z2180⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z5826 u114 114),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩,⟨(R Z4311 u90 90),Z7607,(R Z4311 u90 90),(R Z4311 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z4739 u76 76) u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1379,(R (R (R Z5129 u84 84) u100 100) u107 107),Z1379,Z1379⟩,⟨Z2459,Z5465,Z2459,Z2459⟩,⟨Z3506,Z6938,Z3506,Z3506⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4841 u76 76) u100 100),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u65 Z1701 65),(R (R Z5202 u90 90) u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u52 Z2678 52),(R Z5639 u114 114),(R u52 Z2678 52),(R u52 Z2678 52)⟩,⟨Z3735,Z7158,Z3735,Z3735⟩⟩,⟨⟨Z811,(R Z4925 u100 100),Z811,Z811⟩,⟨(R u103 (R u71 Z2012 71) 103),(R Z5284 u107 107),(R u103 (R u71 Z2012 71) 103),(R u103 (R u71 Z2012 71) 103)⟩,⟨Z2907,(R Z5716 u102 102),Z2907,Z2907⟩,⟨Z4055,Z7463,Z4055,Z4055⟩⟩,⟨⟨Z1088,(R (R Z5023 u107 107) u114 114),Z1088,Z1088⟩,⟨Z2244,(R (R Z5366 u90 90) u102 102),Z2244,Z2244⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z5858 u114 114),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩,⟨Z4455,(R Z7733 u28 28),Z4455,Z4455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4555 u107 107),Z7771,(R u65 Z32 65)⟩,⟨(R u7 Z1137 7),(R Z5065 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2267,(R (R Z5386 u90 90) u107 107),Z2267,Z2267⟩,⟨Z3353,(R Z6310 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4766 u76 76) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u93 Z1490 93),(R (R Z5151 u84 84) u114 114),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2505 u128 128),(R Z5590 u100 100),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3578,Z7019,Z3578,Z3578⟩⟩,⟨⟨Z663,(R Z4864 u76 76),Z663,Z663⟩,⟨Z1779,(R Z5236 u102 102),Z1779,Z1779⟩,⟨Z2749,(R (R Z5663 u100 100) u107 107),Z2749,Z2749⟩,⟨Z3805,Z7234,Z3805,Z3805⟩⟩,⟨⟨Z884,(R Z4950 u90 90),Z884,Z884⟩,⟨(R u57 Z2086 57),Z5306,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2955 121),(R Z5757 u107 107),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4183 u84 84),Z7534,(R Z4183 u84 84),(R Z4183 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4635,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z1231 u72 72) u84 84) u87 87),(R (R (R Z5082 u84 84) u90 90) u114 114),(R (R (R Z1231 u72 72) u84 84) u87 87),(R (R (R Z1231 u72 72) u84 84) u87 87)⟩,⟨Z2330,(R (R Z5403 u90 90) u114 114),Z2330,Z2330⟩,⟨Z3413,Z6884,Z3413,Z3413⟩⟩,⟨⟨Z453,(R (R (R Z4788 u76 76) u90 90) u102 102),Z453,Z453⟩,⟨(R u93 Z1580 93),(R Z5170 u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u52 Z2619 52),(R Z5606 u102 102),(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3663,Z7074,Z3663,Z3663⟩⟩,⟨⟨(R Z702 u94 94),(R Z4886 u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u52 Z1832 52),(R (R Z5252 u100 100) u114 114),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨Z2827,(R (R Z5681 u100 100) u114 114),Z2827,Z2827⟩,⟨Z3854,Z7283,Z3854,Z3854⟩⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),Z4984,(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5325 u90 90),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z3032 57),(R Z5800 u107 107),(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R Z4255 u90 90),Z7584,(R Z4255 u90 90),(R Z4255 u90 90)⟩⟩⟩,⟨⟨⟨Z247,Z4699,Z247,Z247⟩,⟨Z1358,(R (R Z5116 u84 84) u102 102),Z1358,Z1358⟩,⟨Z2401,Z5441,Z2401,Z2401⟩,⟨Z3449,Z6902,Z3449,Z3449⟩⟩,⟨⟨Z509,(R (R Z4827 u76 76) u102 102),Z509,Z509⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5188 u84 84),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2665,(R Z5626 u114 114),Z2665,Z2665⟩,⟨Z3712,Z7124,Z3712,Z3712⟩⟩,⟨⟨Z771,(R (R Z4910 u84 84) u102 102),Z771,Z771⟩,⟨Z1925,(R Z5271 u114 114),Z1925,Z1925⟩,⟨(R u103 Z2857 103),(R Z5698 u100 100),(R u103 Z2857 103),(R u103 Z2857 103)⟩,⟨(R Z3975 u76 76),Z7407,(R Z3975 u76 76),(R Z3975 u76 76)⟩⟩,⟨⟨Z1046,(R Z5000 u100 100),Z1046,Z1046⟩,⟨Z2187,(R (R (R Z5354 u90 90) u100 100) u107 107),Z2187,Z2187⟩,⟨(R (R Z3123 u116 116) u128 128),Z5837,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩,⟨Z4343,Z7627,Z4343,Z4343⟩⟩⟩,⟨⟨⟨(R (R u7 (R Z317 u3 3) 7) u39 39),(R (R Z4745 u76 76) u114 114),(R (R u7 (R Z317 u3 3) 7) u39 39),(R (R u7 (R Z317 u3 3) 7) u39 39)⟩,⟨Z1388,(R (R Z5134 u84 84) u100 100),Z1388,Z1388⟩,⟨(R (R Z2475 u46 46) u64 64),Z5471,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3524,Z6951,Z3524,Z3524⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z4845 u76 76) u100 100),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1712,(R Z5206 u90 90),Z1712,Z1712⟩,⟨(R u52 Z2682 52),Z5643,(R u52 Z2682 52),(R u52 Z2682 52)⟩,⟨Z3756,Z7189,Z3756,Z3756⟩⟩,⟨⟨(R u1 Z827 1),(R Z4931 u114 114),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u103 (R u71 Z2019 71) 103),Z5288,(R u103 (R u71 Z2019 71) 103),(R u103 (R u71 Z2019 71) 103)⟩,⟨(R (R Z2925 u116 116) u128 128),(R (R Z5726 u102 102) u114 114),(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩,⟨(R Z4075 u100 100),Z7480,(R Z4075 u100 100),(R Z4075 u100 100)⟩⟩,⟨⟨Z1105,Z5037,Z1105,Z1105⟩,⟨Z2248,(R (R Z5370 u90 90) u102 102),Z2248,Z2248⟩,⟨Z3317,Z5866,Z3317,Z3317⟩,⟨(R Z4475 u100 100),(R Z7741 u28 28),(R Z4475 u100 100),(R Z4475 u100 100)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4503 u100 100),(R Z7747 u28 28),(R u1 Z12 1)⟩,⟨Z1114,(R Z5044 u114 114),Z1114,Z1114⟩,⟨Z2253,(R Z5375 u90 90),Z2253,Z2253⟩,⟨Z3323,Z6046,Z3323,Z3323⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R Z4750 u76 76),(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨Z1393,(R (R (R Z5139 u84 84) u102 102) u107 107),Z1393,Z1393⟩,⟨Z2484,(R Z5482 u114 114),Z2484,Z2484⟩,⟨Z3550,Z6973,Z3550,Z3550⟩⟩,⟨⟨(R Z625 u29 29),(R (R Z4851 u76 76) u102 102),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1729,Z5212,Z1729,Z1729⟩,⟨(R u52 Z2691 52),Z5651,(R u52 Z2691 52),(R u52 Z2691 52)⟩,⟨Z3762,Z7203,Z3762,Z3762⟩⟩,⟨⟨(R u65 Z849 65),(R Z4937 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2041,Z5294,Z2041,Z2041⟩,⟨(R u57 Z2939 57),(R Z5737 u102 102),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4095,Z7497,Z4095,Z4095⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4583,Z7808,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u7 Z1146 7),(R Z5070 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R Z5391 u90 90) u114 114),(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3373,(R Z6410 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4773 u76 76) u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R (R Z5157 u84 84) u107 107),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u57 Z2518 57),(R Z5595 u100 100),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3613,Z7038,Z3613,Z3613⟩⟩,⟨⟨Z680,(R (R (R Z4870 u76 76) u107 107) u114 114),Z680,Z680⟩,⟨(R u103 Z1803 103),(R Z5241 u114 114),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R Z2766 u125 125),(R Z5670 u100 100),(R Z2766 u125 125),(R Z2766 u125 125)⟩,⟨Z3821,(R Z7253 u28 28),Z3821,Z3821⟩⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z4957 u107 107),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R u57 Z2099 57),(R Z5314 u90 90),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2963 121),(R Z5768 u114 114),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4207 u100 100),Z7545,(R Z4207 u100 100),(R Z4207 u100 100)⟩⟩⟩,⟨⟨⟨(R u4 Z159 4),Z4655,(R u4 Z159 4),(R u4 Z159 4)⟩,⟨(R u57 Z1239 57),(R (R Z5087 u84 84) u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2344 u125 125),(R Z5408 u90 90),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3425,Z6889,Z3425,Z3425⟩⟩,⟨⟨Z462,(R (R Z4794 u76 76) u90 90),Z462,Z462⟩,⟨Z1606,(R Z5175 u84 84),Z1606,Z1606⟩,⟨Z2632,Z5613,Z2632,Z2632⟩,⟨Z3674,Z7083,Z3674,Z3674⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4891 u76 76) u114 114),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u52 (R u4 Z1837 4) 52),(R Z5257 u100 100),(R u52 (R u4 Z1837 4) 52),(R u52 (R u4 Z1837 4) 52)⟩,⟨Z2838,(R Z5686 u100 100),Z2838,Z2838⟩,⟨Z3863,Z7302,Z3863,Z3863⟩⟩,⟨⟨Z971,Z4989,Z971,Z971⟩,⟨Z2164,(R (R Z5343 u90 90) u107 107),Z2164,Z2164⟩,⟨(R u121 Z3048 121),(R Z5812 u107 107),(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨(R (R Z4279 u90 90) u107 107),(R Z7591 u28 28),(R (R Z4279 u90 90) u107 107),(R (R Z4279 u90 90) u107 107)⟩⟩⟩,⟨⟨⟨Z290,Z4719,Z290,Z290⟩,⟨(R Z1366 u28 28),(R (R Z5121 u84 84) u114 114),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2413,(R Z5449 u100 100),Z2413,Z2413⟩,⟨Z3470,Z6911,Z3470,Z3470⟩⟩,⟨⟨(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107),(R Z4833 u76 76),(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107),(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107)⟩,⟨(R u1 Z1672 1),(R Z5195 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u52 Z2671 52),(R Z5632 u114 114),(R u52 Z2671 52),(R u52 Z2671 52)⟩,⟨Z3719,(R Z7134 u28 28),Z3719,Z3719⟩⟩,⟨⟨Z780,(R (R Z4915 u84 84) u114 114),Z780,Z780⟩,⟨(R Z1946 u46 46),Z5276,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u103 Z2868 103),(R Z5703 u100 100),(R u103 Z2868 103),(R u103 Z2868 103)⟩,⟨(R Z4019 u76 76),(R Z7444 u28 28),(R Z4019 u76 76),(R Z4019 u76 76)⟩⟩,⟨⟨(R (R Z1072 u69 69) u87 87),(R Z5015 u114 114),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨Z2207,(R (R Z5359 u90 90) u100 100),Z2207,Z2207⟩,⟨Z3231,Z5846,Z3231,Z3231⟩,⟨(R Z4427 u102 102),(R Z7689 u28 28),(R Z4427 u102 102),(R Z4427 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4527 u102 102),(R Z7755 u28 28),(R u1 Z16 1)⟩,⟨(R Z1123 u94 94),(R (R Z5057 u84 84) u90 90),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2257,(R Z5379 u90 90),Z2257,Z2257⟩,⟨Z3328,Z6082,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4756 u76 76) u84 84) u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5143 u84 84) u102 102),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2491,Z5500,Z2491,Z2491⟩,⟨Z3566,Z6981,Z3566,Z3566⟩⟩,⟨⟨(R u93 Z644 93),(R (R Z4856 u76 76) u102 102),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5216 u114 114),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2738,(R (R Z5655 u100 100) u102 102),Z2738,Z2738⟩,⟨Z3778,Z7210,Z3778,Z3778⟩⟩,⟨⟨(R u65 Z856 65),(R Z4942 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z2052 u39 39),(R Z5298 u114 114),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u57 Z2946 57),(R Z5744 u102 102),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4115,(R Z7512 u28 28),Z4115,Z4115⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4607 u107 107),Z7824,(R u1 Z41 1)⟩,⟨Z1195,(R (R Z5075 u84 84) u90 90),Z1195,Z1195⟩,⟨Z2313,(R Z5396 u90 90),Z2313,Z2313⟩,⟨Z3380,(R Z6542 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z430 65),(R Z4780 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z5161 u84 84) u107 107),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u121 Z2550 121),(R (R Z5599 u102 102) u107 107),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3642,Z7045,Z3642,Z3642⟩⟩,⟨⟨Z687,(R Z4876 u76 76),Z687,Z687⟩,⟨(R u4 Z1822 4),Z5245,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2771 u125 125),(R (R (R Z5674 u100 100) u107 107) u114 114),(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3825,Z7266,Z3825,Z3825⟩⟩,⟨⟨Z926,Z4962,Z926,Z926⟩,⟨(R u121 Z2126 121),(R (R Z5318 u90 90) u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3018,Z5784,Z3018,Z3018⟩,⟨Z4227,Z7558,Z4227,Z4227⟩⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),Z4671,(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,⟨(R u121 Z1277 121),(R Z5095 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2377 126),(R Z5413 u90 90),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3433,Z6893,Z3433,Z3433⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4798 u76 76) u90 90),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5180 u84 84) u114 114),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2658,(R Z5617 u107 107),Z2658,Z2658⟩,⟨Z3689,Z7090,Z3689,Z3689⟩⟩,⟨⟨(R u7 Z720 7),(R Z4901 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1893 u39 39),(R Z5263 u102 102),(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨(R Z2849 u39 39),(R Z5691 u100 100),(R Z2849 u39 39),(R Z2849 u39 39)⟩,⟨Z3875,Z7349,Z3875,Z3875⟩⟩,⟨⟨(R u52 (R u4 Z980 4) 52),(R (R Z4993 u100 100) u107 107),(R u52 (R u4 Z980 4) 52),(R u52 (R u4 Z980 4) 52)⟩,⟨Z2173,(R Z5347 u90 90),Z2173,Z2173⟩,⟨Z3071,Z5821,Z3071,Z3071⟩,⟨(R Z4299 u90 90),(R Z7596 u28 28),(R Z4299 u90 90),(R Z4299 u90 90)⟩⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R (R Z4733 u76 76) u84 84),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1373,(R Z5126 u84 84),Z1373,Z1373⟩,⟨(R u103 Z2441 103),(R Z5454 u102 102),(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3501,Z6925,Z3501,Z3501⟩⟩,⟨⟨(R u4 Z548 4),(R (R (R Z4838 u76 76) u100 100) u102 102),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u65 Z1694 65),(R (R Z5199 u90 90) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u52 Z2675 52),Z5636,(R u52 Z2675 52),(R u52 Z2675 52)⟩,⟨Z3729,Z7149,Z3729,Z3729⟩⟩,⟨⟨(R (R (R Z806 u72 72) u76 76) u79 79),(R Z4921 u90 90),(R (R (R Z806 u72 72) u76 76) u79 79),(R (R (R Z806 u72 72) u76 76) u79 79)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5281 u107 107),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2888,(R Z5707 u100 100),Z2888,Z2888⟩,⟨(R Z4035 u76 76),(R Z7450 u28 28),(R Z4035 u76 76),(R Z4035 u76 76)⟩⟩,⟨⟨(R u30 Z1081 30),Z5019,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2214,(R (R Z5363 u90 90) u102 102),Z2214,Z2214⟩,⟨Z3256,(R Z5854 u114 114),Z3256,Z3256⟩,⟨Z4443,Z7701,Z4443,Z4443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4543 u102 102),(R Z7763 u28 28),(R u65 Z22 65)⟩,⟨(R Z1128 u94 94),(R (R Z5062 u84 84) u102 102),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2261,(R (R Z5383 u90 90) u107 107),Z2261,Z2261⟩,⟨Z3341,Z6150,Z3341,Z3341⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4761 u76 76) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u93 Z1484 93),(R (R Z5148 u84 84) u107 107),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2501 u128 128),(R (R Z5587 u100 100) u102 102),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3572,(R Z6996 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z654,(R Z4861 u76 76),Z654,Z654⟩,⟨(R (R (R Z1764 u100 100) u102 102) u114 114),Z5220,(R (R (R Z1764 u100 100) u102 102) u114 114),(R (R (R Z1764 u100 100) u102 102) u114 114)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z5660 u100 100) u102 102),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3799,(R Z7217 u28 28),Z3799,Z3799⟩⟩,⟨⟨Z877,(R Z4947 u90 90),Z877,Z877⟩,⟨(R u103 Z2064 103),(R Z5302 u114 114),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u121 Z2951 121),(R Z5753 u107 107),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4159 u84 84),(R Z7524 u28 28),(R Z4159 u84 84),(R Z4159 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4623,Z7847,(R u65 Z66 65)⟩,⟨Z1208,(R (R (R Z5079 u84 84) u90 90) u107 107),Z1208,Z1208⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5400 u90 90),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3386,Z6610,Z3386,Z3386⟩⟩,⟨⟨Z443,(R (R Z4784 u76 76) u90 90),Z443,Z443⟩,⟨Z1571,(R Z5167 u84 84),Z1571,Z1571⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5603 u102 102),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3649,Z7061,Z3649,Z3649⟩⟩,⟨⟨Z696,(R Z4882 u76 76),Z696,Z696⟩,⟨(R u4 Z1827 4),(R (R Z5249 u100 100) u107 107),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R (R Z2821 u102 102) u114 114),(R (R Z5678 u100 100) u107 107),(R (R Z2821 u102 102) u114 114),(R (R Z2821 u102 102) u114 114)⟩,⟨Z3835,Z7278,Z3835,Z3835⟩⟩,⟨⟨(R Z942 u3 3),Z4981,(R Z942 u3 3),(R Z942 u3 3)⟩,⟨Z2140,(R Z5322 u90 90),Z2140,Z2140⟩,⟨(R u57 Z3029 57),(R Z5794 u107 107),(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨Z4243,(R Z7568 u28 28),Z4243,Z4243⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4687 u114 114),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u30 Z1305 30),(R Z5099 u84 84),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u126 Z2390 126),(R Z5431 u100 100),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3445,Z6897,Z3445,Z3445⟩⟩,⟨⟨Z493,(R Z4806 u76 76),Z493,Z493⟩,⟨Z1649,(R Z5185 u84 84),Z1649,Z1649⟩,⟨(R Z2662 u116 116),(R Z5622 u107 107),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3707,Z7107,Z3707,Z3707⟩⟩,⟨⟨Z758,(R Z4906 u84 84),Z758,Z758⟩,⟨(R u103 Z1911 103),(R Z5268 u107 107),(R u103 Z1911 103),(R u103 Z1911 103)⟩,⟨Z2853,(R (R Z5695 u100 100) u114 114),Z2853,Z2853⟩,⟨Z3883,Z7372,Z3883,Z3883⟩⟩,⟨⟨(R u52 (R u4 Z989 4) 52),(R Z4997 u100 100),(R u52 (R u4 Z989 4) 52),(R u52 (R u4 Z989 4) 52)⟩,⟨Z2183,(R Z5351 u90 90),Z2183,Z2183⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z5827 u114 114),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩,⟨(R Z4327 u102 102),Z7608,(R Z4327 u102 102),(R Z4327 u102 102)⟩⟩⟩,⟨⟨⟨(R u7 Z308 7),(R (R Z4740 u76 76) u102 102),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1381,(R (R Z5131 u84 84) u100 100),Z1381,Z1381⟩,⟨Z2461,Z5466,Z2461,Z2461⟩,⟨Z3517,Z6939,Z3517,Z3517⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4842 u76 76) u100 100),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u65 Z1703 65),(R Z5203 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u52 Z2679 52),(R Z5640 u114 114),(R u52 Z2679 52),(R u52 Z2679 52)⟩,⟨Z3737,Z7163,Z3737,Z3737⟩⟩,⟨⟨(R u1 Z814 1),(R Z4926 u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u103 (R u71 Z2013 71) 103),Z5285,(R u103 (R u71 Z2013 71) 103),(R u103 (R u71 Z2013 71) 103)⟩,⟨Z2908,(R (R Z5718 u102 102) u107 107),Z2908,Z2908⟩,⟨(R Z4059 u90 90),Z7469,(R Z4059 u90 90),(R Z4059 u90 90)⟩⟩,⟨⟨(R u30 Z1093 30),(R Z5024 u107 107),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2245,(R (R (R Z5367 u90 90) u102 102) u114 114),Z2245,Z2245⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z5860 u114 114),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩,⟨Z4459,(R Z7734 u28 28),Z4459,Z4459⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4559,Z7798,(R u65 Z33 65)⟩,⟨(R u7 Z1139 7),(R Z5066 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2280,(R (R Z5387 u90 90) u107 107),Z2280,Z2280⟩,⟨Z3355,Z6318,Z3355,Z3355⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4767 u76 76) u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5152 u84 84),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R Z2506 u128 128),(R Z5591 u100 100),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3579,Z7022,Z3579,Z3579⟩⟩,⟨⟨(R u30 Z664 30),(R Z4866 u76 76),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R (R Z1787 u3 3) u39 39),Z5237,(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,⟨Z2755,(R Z5665 u100 100),Z2755,Z2755⟩,⟨Z3806,Z7244,Z3806,Z3806⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z4951 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u57 Z2089 57),Z5307,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2956 121),(R Z5759 u107 107),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4187 u84 84),Z7536,(R Z4187 u84 84),(R Z4187 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4639,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1232 u72 72) u87 87),(R (R Z5083 u84 84) u90 90),(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨Z2334,(R (R Z5404 u90 90) u114 114),Z2334,Z2334⟩,⟨Z3415,Z6885,Z3415,Z3415⟩⟩,⟨⟨Z454,(R (R Z4789 u76 76) u90 90),Z454,Z454⟩,⟨(R u93 Z1583 93),(R Z5171 u84 84),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u52 Z2620 52),(R Z5607 u102 102),(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3665,Z7075,Z3665,Z3665⟩⟩,⟨⟨(R Z703 u94 94),(R Z4887 u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u4 Z1833 4),(R Z5253 u100 100),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2830,(R Z5682 u100 100),Z2830,Z2830⟩,⟨Z3858,Z7284,Z3858,Z3858⟩⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R Z4985 u114 114),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨(R Z2160 u58 58),(R Z5326 u90 90),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u57 Z3033 57),(R (R Z5802 u107 107) u114 114),(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R Z4263 u90 90),Z7585,(R Z4263 u90 90),(R Z4263 u90 90)⟩⟩⟩,⟨⟨⟨Z267,Z4703,Z267,Z267⟩,⟨(R Z1362 u28 28),(R Z5117 u84 84),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2402,(R (R Z5443 u100 100) u102 102),Z2402,Z2402⟩,⟨Z3454,Z6903,Z3454,Z3454⟩⟩,⟨⟨(R Z514 u3 3),(R Z4828 u76 76),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5189 u84 84),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u52 Z2667 52),Z5627,(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3713,(R Z7128 u28 28),Z3713,Z3713⟩⟩,⟨⟨Z774,(R Z4911 u84 84),Z774,Z774⟩,⟨Z1928,Z5272,Z1928,Z1928⟩,⟨(R u103 Z2859 103),(R Z5699 u100 100),(R u103 Z2859 103),(R u103 Z2859 103)⟩,⟨(R Z3983 u76 76),Z7408,(R Z3983 u76 76),(R Z3983 u76 76)⟩⟩,⟨⟨(R u93 Z1054 93),(R Z5001 u100 100),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2188,(R (R Z5355 u90 90) u100 100),Z2188,Z2188⟩,⟨(R u126 Z3204 126),(R Z5838 u114 114),(R u126 Z3204 126),(R u126 Z3204 126)⟩,⟨Z4351,Z7631,Z4351,Z4351⟩⟩⟩,⟨⟨⟨(R u7 (R u4 Z335 4) 7),(R Z4746 u76 76),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨Z1389,(R (R Z5135 u84 84) u100 100),Z1389,Z1389⟩,⟨(R (R Z2477 u46 46) u64 64),Z5472,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3534,Z6956,Z3534,Z3534⟩⟩,⟨⟨Z599,(R (R Z4846 u76 76) u100 100),Z599,Z599⟩,⟨Z1720,(R Z5207 u90 90),Z1720,Z1720⟩,⟨(R u52 Z2683 52),Z5645,(R u52 Z2683 52),(R u52 Z2683 52)⟩,⟨Z3758,(R Z7192 u28 28),Z3758,Z3758⟩⟩,⟨⟨(R u65 Z840 65),Z4932,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u103 (R u71 Z2021 71) 103),Z5290,(R u103 (R u71 Z2021 71) 103),(R u103 (R u71 Z2021 71) 103)⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z5730 u102 102),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,⟨(R Z4079 u102 102),Z7483,(R Z4079 u102 102),(R Z4079 u102 102)⟩⟩,⟨⟨Z1106,Z5039,Z1106,Z1106⟩,⟨Z2249,(R (R Z5371 u90 90) u102 102),Z2249,Z2249⟩,⟨Z3318,Z5869,Z3318,Z3318⟩,⟨(R Z4487 u100 100),(R Z7742 u28 28),(R Z4487 u100 100),(R Z4487 u100 100)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28496 ok28496)
