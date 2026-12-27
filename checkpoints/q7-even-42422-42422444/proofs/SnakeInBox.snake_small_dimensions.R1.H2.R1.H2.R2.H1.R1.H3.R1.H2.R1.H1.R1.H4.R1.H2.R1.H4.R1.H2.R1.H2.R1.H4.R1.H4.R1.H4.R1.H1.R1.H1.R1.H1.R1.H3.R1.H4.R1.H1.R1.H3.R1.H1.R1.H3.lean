import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s43546 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506547) (lf 828753601236353050) (lf 57349)) (node (lf 55528894341157) (lf 981896874993221672) (lf 55528894341157) (lf 55528894341157)) (node (lf 15503909071) (lf 1026926274868150330) (lf 15503909071) (lf 15503909071)) (node (lf 1630363545429098570) (lf 1103492968776024076) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1269899) (lf 7114014731) (lf 1269899) (lf 1269899)) (node (lf 130303739076749) (lf 7896071249239915102252) (lf 130303739076749) (lf 130303739076749)) (node (lf 1827023) (lf 7822338327135587500096) (lf 1827023) (lf 1827023)) (node (lf 2007269) (lf 1130494776270176282) (lf 2007269) (lf 2007269))) (node (node (lf 10134659219) (lf 85770363109404) (lf 10134659219) (lf 10134659219)) (node (lf 1387137825643986964) (lf 126450682773556) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1549287205854937160) (lf 1080973870188331080) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3260685) (lf 1130514568285077542) (lf 3260685) (lf 3260685))) (node (node (lf 8043492070650799079562) (lf 1026906484061798428) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691372719) (lf 131956428636212) (lf 106115691372719) (lf 106115691372719)) (node (lf 1008928926440472734) (lf 1117018066946818148) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3260741) (lf 1103512765085892696) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1597573) (lf 3473791) (lf 7010528450110397169700) (lf 1597573)) (node (lf 56628540203047) (lf 1026940568519524392) (lf 56628540203047) (lf 56628540203047)) (node (lf 14564270217) (lf 981896874993221690) (lf 14564270217) (lf 14564270217)) (node (lf 69826572574823) (lf 1130494775867523092) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 112711552835717) (lf 112157300195339) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449600047) (lf 1008918478260371500) (lf 7449600047) (lf 7449600047)) (node (lf 14430150867) (lf 963875880487796800) (lf 14430150867) (lf 14430150867)) (node (lf 16577781975) (lf 134701180551200) (lf 16577781975) (lf 16577781975))) (node (node (lf 14295408787) (lf 1026906483658801180) (lf 14295408787) (lf 14295408787)) (node (lf 105015642841255) (lf 105561572507700) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564368585) (lf 1117004865827848268) (lf 14564368585) (lf 14564368585)) (node (lf 3277079) (lf 1103500667370799146) (lf 3277079) (lf 3277079))) (node (node (lf 121506572181645) (lf 1035922479140667432) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953567416) (lf 864791188308705334) (lf 12953567416) (lf 12953567416)) (node (lf 15504007331) (lf 1130484879457419272) (lf 15504007331) (lf 15504007331)) (node (lf 3375445) (lf 828759097586614280) (lf 3375445) (lf 3375445)))) (node (node (node (lf 4630683653) (lf 126453166161960) (lf 7969759143044550311974) (lf 4630683653)) (node (lf 1333091880732508196) (lf 819749693805723692) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 120410282221763) (lf 1117010363385823290) (lf 120410282221763) (lf 120410282221763)) (node (lf 1080995317645164718) (lf 1130534358286712852) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1302673) (lf 981870486713860124) (lf 1302673) (lf 1302673)) (node (lf 35737416605737) (lf 1026943871886327852) (lf 35737416605737) (lf 35737416605737)) (node (lf 12544182333624451366932) (lf 1080969471202246720) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1941725) (lf 134704670638112) (lf 1941725) (lf 1941725))) (node (node (lf 12282224791) (lf 864776898818342940) (lf 12282224791) (lf 12282224791)) (node (lf 4228341811) (lf 1035940071326974004) (lf 4228341811) (lf 4228341811)) (node (lf 120410684874907) (lf 1035944470984310868) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227943) (lf 134702926594110) (lf 3227943) (lf 3227943))) (node (node (lf 6375858207) (lf 131948911951912) (lf 6375858207) (lf 6375858207)) (node (lf 55531042021443) (lf 9150449851752004452406) (lf 55531042021443) (lf 55531042021443)) (node (lf 1612353544697692198) (lf 138001058430984) (lf 1612353544697692198) (lf 1612353544697692198)) (node (lf 3277151) (lf 7231790286609372577804) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1122313) (lf 125351036878859) (lf 1071975470918910040) (lf 1122313)) (node (lf 94569476931722) (lf 8412535047308448284716) (lf 94569476931722) (lf 94569476931722)) (node (lf 1062970472097464516) (lf 125352782102586) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2056437) (lf 1130507970141470742) (lf 2056437) (lf 2056437))) (node (node (lf 3288473609) (lf 9150359765465805717532) (lf 3288473609) (lf 3288473609)) (node (lf 864788446912544912) (lf 900819985864507444) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 119311441748119) (lf 981894677043822664) (lf 119311441748119) (lf 119311441748119)) (node (lf 3350935) (lf 1103492970386636836) (lf 3350935) (lf 3350935))) (node (node (lf 118757323341960) (lf 9150539909450900865052) (lf 118757323341960) (lf 118757323341960)) (node (lf 434205) (lf 1026938369496236084) (lf 434205) (lf 434205)) (node (lf 69825364451415) (lf 1035945570495938646) (lf 69825364451415) (lf 69825364451415)) (node (lf 3391797) (lf 1130522266477199422) (lf 3391797) (lf 3391797))) (node (node (lf 2886000675) (lf 8456192040) (lf 2886000675) (lf 2886000675)) (node (lf 125908377247941) (lf 1026943872557416502) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504023753) (lf 1130485979237498892) (lf 15504023753) (lf 15504023753)) (node (lf 3441003) (lf 7010501419716539875348) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 548869) (lf 3424633) (lf 765702099425329184) (lf 548869)) (node (lf 125905692565637) (lf 963886874261880872) (lf 125905692565637) (lf 125905692565637)) (node (lf 126458200178888) (lf 1116998268757737530) (lf 126458200178888) (lf 126458200178888)) (node (lf 13355938164155175485482) (lf 1130525561656688652) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 24740152582149) (lf 136348770959418) (lf 24740152582149) (lf 24740152582149)) (node (lf 1062944631225090188) (lf 864785693569187884) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7583948873) (lf 918839884214009920) (lf 7583948873) (lf 7583948873)) (node (lf 8121147495) (lf 134702523695130) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403111059) (lf 7822239228152575868956) (lf 10403111059) (lf 10403111059)) (node (lf 11437260579116744491030) (lf 8456192052) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 136903762043093) (lf 1008923977966075980) (lf 136903762043093) (lf 136903762043093)) (node (lf 3211535) (lf 1130525563401519142) (lf 3211535) (lf 3211535))) (node (node (lf 1286173) (lf 85770363551772) (lf 1286173) (lf 1286173)) (node (lf 105565935550622) (lf 1080989262411497524) (lf 105565935550622) (lf 105565935550622)) (node (lf 15101313244) (lf 126458870612070) (lf 15101313244) (lf 15101313244)) (node (lf 3162443) (lf 828739306377019400) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1335443) (lf 85765396856839) (lf 7969786163542802956324) (lf 1335443)) (node (lf 88859811120685952419553286) (lf 126458870415400) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13490495625) (lf 112158642372666) (lf 13490495625) (lf 13490495625)) (node (lf 69826438324327) (lf 1130500273425743892) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 7527046280383705464964) (lf 1117012563684425818) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040468655) (lf 918828890439909420) (lf 16040468655) (lf 16040468655)) (node (lf 14698602707) (lf 981890278997311552) (lf 14698602707) (lf 14698602707)) (node (lf 206716307161176) (lf 134701583253536) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14295408773) (lf 1116978477548388380) (lf 14295408773) (lf 14295408773)) (node (lf 135802505322647) (lf 981894675969933364) (lf 135802505322647) (lf 135802505322647)) (node (lf 16711950553) (lf 981901274113589332) (lf 16711950553) (lf 16711950553)) (node (lf 3195163) (lf 138001058758704) (lf 3195163) (lf 3195163))) (node (node (lf 990878240020267148) (lf 100059182432296) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5033730115) (lf 981884780365168694) (lf 5033730115) (lf 5033730115)) (node (lf 195719848542276) (lf 1130488177992351752) (lf 195719848542276) (lf 195719848542276)) (node (lf 3359063) (lf 999900281473581064) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11074084997) (lf 864785690750451719) (lf 882806693175001126) (lf 11074084997)) (node (lf 32438747504683) (lf 918828887084269612) (lf 32438747504683) (lf 32438747504683)) (node (lf 981897982089117834) (lf 119853881704506) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 202317723713584) (lf 137998775877654) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1433739) (lf 1116978477548240924) (lf 1433739) (lf 1433739)) (node (lf 62125695639569) (lf 8855464070661142249516) (lf 62125695639569) (lf 62125695639569)) (node (lf 119311307415701) (lf 7896125307828606435400) (lf 119311307415701) (lf 119311307415701)) (node (lf 1720444884563640382) (lf 138004682096672) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 963870386419851410) (lf 1008916278163341340) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 3959775259) (lf 112158642372660) (lf 3959775259) (lf 3959775259)) (node (lf 9224371956382669815962) (lf 1008926177660452950) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3457321) (lf 134703731900490) (lf 3457321) (lf 3457321))) (node (node (lf 12819095703) (lf 918834384642424872) (lf 12819095703) (lf 12819095703)) (node (lf 55531042086981) (lf 1008916279908171830) (lf 55531042086981) (lf 55531042086981)) (node (lf 1958119) (lf 1130511267736879112) (lf 1958119) (lf 1958119)) (node (lf 3375461) (lf 8781316788803793485836) (lf 3375461) (lf 3375461)))) (node (node (node (lf 79791760605864921497911300) (lf 136348770959412) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3288703019) (lf 918828887084318764) (lf 3288703019) (lf 3288703019)) (node (lf 8707854107422429315212) (lf 136347495776314) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056439) (lf 1130514567211335702) (lf 2056439) (lf 2056439))) (node (node (lf 401425) (lf 864776894657495068) (lf 401425) (lf 401425)) (node (lf 1080969475564863632) (lf 1026920777309929524) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 14564384919) (lf 1026943873765376072) (lf 14564384919) (lf 14564384919)) (node (lf 3514795) (lf 1130525563267301412) (lf 3514795) (lf 3514795))) (node (node (lf 118759605043336) (lf 9150548916650155622428) (lf 118759605043336) (lf 118759605043336)) (node (lf 35738356244527) (lf 1117010363385823284) (lf 35738356244527) (lf 35738356244527)) (node (lf 12913288357382577569822) (lf 1080987070501879898) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3359031) (lf 1103492972534120516) (lf 3359031) (lf 3359031))) (node (node (lf 12013838499) (lf 963875879145439272) (lf 12013838499) (lf 12013838499)) (node (lf 8412670172896167502018) (lf 123157517156406) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16712081637) (lf 137998104789004) (lf 16712081637) (lf 16712081637)) (node (lf 3285391) (lf 972878684514615316) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 286731) (lf 3539321) (lf 107764488110112) (lf 286731)) (node (lf 125355399856260) (lf 1117009263874179112) (lf 125355399856260) (lf 125355399856260)) (node (lf 4899512329) (lf 963880277192015930) (lf 4899512329) (lf 4899512329)) (node (lf 15906676941) (lf 1130485979774369812) (lf 15906676941) (lf 15906676941))) (node (node (lf 81000834017446539126980612) (lf 981890281211904064) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288719399) (lf 7527172396562072010796) (lf 3288719399) (lf 3288719399)) (node (lf 1513271052682756112) (lf 1008922877649125440) (lf 1513271052682756112) (lf 1513271052682756112)) (node (lf 8523800663) (lf 1103489671180615706) (lf 8523800663) (lf 8523800663))) (node (node (lf 14161240211) (lf 819740901202378780) (lf 14161240211) (lf 14161240211)) (node (lf 11437512784544503480342) (lf 963875879145439284) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 15101272279) (lf 981896877409255500) (lf 15101272279) (lf 15101272279)) (node (lf 3326223) (lf 1130500274902138922) (lf 3326223) (lf 3326223))) (node (node (lf 15944730714125) (lf 864785690750451752) (lf 15944730714125) (lf 15944730714125)) (node (lf 1581121) (lf 1080990361923141684) (lf 1581121) (lf 1581121)) (node (lf 6913040483) (lf 1117024664016584816) (lf 6913040483) (lf 6913040483)) (node (lf 3342667) (lf 828752500516749320) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1089541) (lf 981870490002604060) (lf 999900283352629284) (lf 1089541)) (node (lf 100067236438178) (lf 125351439925288) (lf 100067236438178) (lf 100067236438178)) (node (lf 58829040083011) (lf 116555346772026) (lf 58829040083011) (lf 58829040083011)) (node (lf 110620845065368920025317422) (lf 1130507970007253012) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 647185) (lf 774704900767809564) (lf 647185) (lf 647185)) (node (lf 12819226791) (lf 9150539918246993887276) (lf 12819226791) (lf 12819226791)) (node (lf 14698569875) (lf 1035951072483262528) (lf 14698569875) (lf 14698569875)) (node (lf 16712130777) (lf 16443179040) (lf 16712130777) (lf 16712130777))) (node (node (lf 10256632915856606773254) (lf 7822284264148849655836) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076626847213796245654) (lf 1080973869248479284) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232909905995) (lf 1080987070099226708) (lf 52232909905995) (lf 52232909905995)) (node (lf 3178785) (lf 1103492971191943216) (lf 3178785) (lf 3178785))) (node (node (lf 2214846487) (lf 112155286732840) (lf 2214846487) (lf 2214846487)) (node (lf 15235326147) (lf 1116992771199549494) (lf 15235326147) (lf 15235326147)) (node (lf 195719848296484) (lf 1130493675550572552) (lf 195719848296484) (lf 195719848296484)) (node (lf 3178841) (lf 5682263784414951669772) (lf 3178841) (lf 3178841)))) (node (node (node (lf 13221601413) (lf 94567329153068) (lf 1071957877524906022) (lf 13221601413)) (node (lf 58827831861283) (lf 123156845461548) (lf 58827831861283) (lf 58827831861283)) (node (lf 42336231399437) (lf 125359358771258) (lf 42336231399437) (lf 42336231399437)) (node (lf 974947) (lf 1130494776001740822) (lf 974947) (lf 974947))) (node (node (lf 1695919) (lf 774704901707366428) (lf 1695919) (lf 1695919)) (node (lf 91882494649641645491159056) (lf 1035922480751755308) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 9002984002601856041108) (lf 918844283602698312) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3187075) (lf 1130496975964553252) (lf 3187075) (lf 3187075))) (node (node (lf 12416376969) (lf 7822338307344378200092) (lf 12416376969) (lf 12416376969)) (node (lf 532539) (lf 1026937269984591924) (lf 532539) (lf 532539)) (node (lf 14832853149) (lf 981902374967394390) (lf 14832853149) (lf 14832853149)) (node (lf 3260715) (lf 134705074077790) (lf 3260715) (lf 3260715))) (node (node (lf 35736342749213) (lf 105557411708968) (lf 35736342749213) (lf 35736342749213)) (node (lf 112713432342723) (lf 1008922876978036790) (lf 112713432342723) (lf 112713432342723)) (node (lf 1892519) (lf 1130522262853320712) (lf 1892519) (lf 1892519)) (node (lf 3506533) (lf 7453250294686092181516) (lf 3506533) (lf 3506533)))) (node (node (node (lf 13490069641) (lf 864791188308672523) (lf 13490069641) (lf 13490069641)) (node (lf 26941055082509) (lf 1026915279751823404) (lf 26941055082509) (lf 26941055082509)) (node (lf 778319) (lf 136347898544186) (lf 778319) (lf 778319)) (node (lf 2056419) (lf 1130525562327777302) (lf 2056419) (lf 2056419))) (node (node (lf 96766755176584) (lf 963856087936040988) (lf 96766755176584) (lf 96766755176584)) (node (lf 3959873587) (lf 105557411708980) (lf 3959873587) (lf 3959873587)) (node (lf 14967038103) (lf 1117015866312949832) (lf 14967038103) (lf 14967038103)) (node (lf 3211529) (lf 1130496976098770982) (lf 3211529) (lf 3211529))) (node (node (lf 50031738740763) (lf 9150566931048665137180) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638576148527) (lf 1035947767908483124) (lf 34638576148527) (lf 34638576148527)) (node (lf 123710025195727) (lf 1026940570264436826) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244351) (lf 1103512763743715396) (lf 3244351) (lf 3244351))) (node (node (lf 15235080355) (lf 105561572507688) (lf 15235080355) (lf 15235080355)) (node (lf 8412670172895966150788) (lf 1080963974583681078) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 136355549855972) (lf 1130494775330652172) (lf 136355549855972) (lf 136355549855972)) (node (lf 3408241) (lf 7010501420816051503126) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359103) (lf 6272640672762163413028) (lf 77978150488493595035746308)) (node (lf 30239321546787) (lf 117654858416168) (lf 30239321546787) (lf 30239321546787)) (node (lf 14564270277) (lf 109958276907066) (lf 14564270277) (lf 14564270277)) (node (lf 62129856929895) (lf 137998641659924) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 112710479126669) (lf 918844280247222279) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228243499) (lf 9150485875051465343020) (lf 4228243499) (lf 4228243499)) (node (lf 5839167571) (lf 8855392024062220468288) (lf 5839167571) (lf 5839167571)) (node (lf 7986667575) (lf 1103500666297057306) (lf 7986667575) (lf 7986667575))) (node (node (lf 46732801122309) (lf 954848888547131420) (lf 46732801122309) (lf 46732801122309)) (node (lf 105015777091735) (lf 1035933474257109044) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709622493385) (lf 123158993551436) (lf 123709622493385) (lf 123709622493385)) (node (lf 3277077) (lf 1103489672254357546) (lf 3277077) (lf 3277077))) (node (node (lf 2214830093) (lf 963864884028997672) (lf 2214830093) (lf 2214830093)) (node (lf 4362477601) (lf 136347495776308) (lf 4362477601) (lf 4362477601)) (node (lf 15504023779) (lf 136347898544234) (lf 15504023779) (lf 15504023779)) (node (lf 3244369) (lf 7969741112153366380552) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4630585349) (lf 94560953106439) (lf 7969903257133114802212) (lf 4630585349)) (node (lf 26940786663461) (lf 131948912394280) (lf 26940786663461) (lf 26940786663461)) (node (lf 99739700883462732043010058) (lf 981902372551442490) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131957436235982) (lf 1103500665894404116) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 647199) (lf 900805692213231644) (lf 647199) (lf 647199)) (node (lf 1450033) (lf 1008926174841880620) (lf 1450033) (lf 1450033)) (node (lf 46734814781461) (lf 123158188245056) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056429) (lf 134703328296992) (lf 2056429) (lf 2056429))) (node (node (lf 84023517546408279781031942) (lf 8486367050803601473564) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 136902151184567) (lf 963882476215304244) (lf 136902151184567) (lf 136902151184567)) (node (lf 1558295504352788506) (lf 9150611997831264501844) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326241) (lf 1103503966308384816) (lf 3326241) (lf 3326241))) (node (node (lf 4228112411) (lf 15032811560) (lf 4228112411) (lf 4228112411)) (node (lf 14161633475) (lf 1008911881861595190) (lf 14161633475) (lf 14161633475)) (node (lf 9003074083391570215076) (lf 1130496974085505032) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3391835) (lf 6272559594774731063308) (lf 3391835) (lf 3391835)))) (node (node (node (lf 7231862348606289805445) (lf 105557411659787) (lf 972881985465417790) (lf 7231862348606289805445)) (node (lf 90068884532267569981440010) (lf 1080958476085526572) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 121509793849485) (lf 136354475212858) (lf 121509793849485) (lf 121509793849485)) (node (lf 811059) (lf 1130500273559961622) (lf 811059) (lf 811059))) (node (node (lf 2214731789) (lf 7822194192156302082076) (lf 2214731789) (lf 2214731789)) (node (lf 106114751766673) (lf 1080958477025542188) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232775720983) (lf 8043744296414825070664) (lf 52232775720983) (lf 52232775720983)) (node (lf 3252619) (lf 138001058660388) (lf 3252619) (lf 3252619))) (node (node (lf 14563844233) (lf 918820093004709916) (lf 14563844233) (lf 14563844233)) (node (lf 532533) (lf 1117009263874179124) (lf 532533) (lf 532533)) (node (lf 14832804045) (lf 1117015867252473942) (lf 14832804045) (lf 14832804045)) (node (lf 3211569) (lf 1130511271360757822) (lf 3211569) (lf 3211569))) (node (node (lf 1297071879269629968) (lf 15032860712) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 117111747322053) (lf 8412697182392592056374) (lf 117111747322053) (lf 117111747322053)) (node (lf 16040911015) (lf 1130534357481406472) (lf 16040911015) (lf 16040911015)) (node (lf 3457383) (lf 972878683977744396) (lf 3457383) (lf 3457383)))) (node (node (node (lf 221195) (lf 15033524282) (lf 221195) (lf 221195)) (node (lf 95119232770189) (lf 1116987273641410604) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449862223) (lf 1008916280579260480) (lf 7449862223) (lf 7449862223)) (node (lf 1859763) (lf 137999044313114) (lf 1859763) (lf 1859763))) (node (node (lf 1812127763) (lf 1035913683047710748) (lf 1812127763) (lf 1812127763)) (node (lf 12282388627) (lf 117653516009524) (lf 12282388627) (lf 12282388627)) (node (lf 48934106603593) (lf 8855473093253559795784) (lf 48934106603593) (lf 48934106603593)) (node (lf 3326217) (lf 138001058676774) (lf 3326217) (lf 3326217))) (node (node (lf 85232590957989897477251082) (lf 123155772162076) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 96111964126363120197550110) (lf 119855223881780) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 122610245099727) (lf 1080983764853407834) (lf 122610245099727) (lf 122610245099727)) (node (lf 3547567) (lf 1130525565817438282) (lf 3547567) (lf 3547567))) (node (node (lf 1351717) (lf 123158724673576) (lf 1351717) (lf 1351717)) (node (lf 14430101705) (lf 954868679756480570) (lf 14430101705) (lf 14430101705)) (node (lf 136355549839560) (lf 134702523580428) (lf 136355549839560) (lf 136355549839560)) (node (lf 3359091) (lf 972878684648833046) (lf 3359091) (lf 3359091)))))) (node (node (node (node (node (lf 90117) (lf 3252619) (lf 7969759136447480545306) (lf 90117)) (node (lf 88253503491431971867082756) (lf 123158993141800) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 117661570236610) (lf 1035933474257109050) (lf 117661570236610) (lf 117661570236610)) (node (lf 1630363545429098538) (lf 1130514566540247052) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1400971) (lf 9329000506) (lf 1400971) (lf 1400971)) (node (lf 792728653582860428) (lf 1008911881190506540) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1958095) (lf 7896125303430559924288) (lf 1958095) (lf 1958095)) (node (lf 2007253) (lf 1103475377529241626) (lf 2007253) (lf 2007253))) (node (node (lf 10403094675) (lf 819740897981153308) (lf 10403094675) (lf 10403094675)) (node (lf 1499191) (lf 7114014772) (lf 1499191) (lf 1499191)) (node (lf 1549304248486494280) (lf 1008922878454431820) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 3293453) (lf 1103500667102363686) (lf 3293453) (lf 3293453))) (node (node (lf 981871590655615114) (lf 1026906485403975708) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 106115691372703) (lf 136354475212852) (lf 106115691372703) (lf 106115691372703)) (node (lf 1004422578034032798) (lf 125359358984292) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3342661) (lf 1130534362850115672) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1204363) (lf 3506559) (lf 7231889378995314442276) (lf 1204363)) (node (lf 88858040197222780681601030) (lf 1080983764853276712) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1646729) (lf 123158993141818) (lf 1646729) (lf 1646729)) (node (lf 62129856897103) (lf 1103475377126588436) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 112711552966797) (lf 1117004867103031372) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702699) (lf 8412634126500250615852) (lf 11879702699) (lf 11879702699)) (node (lf 14698586323) (lf 8855401031261475225664) (lf 14698586323) (lf 14698586323)) (node (lf 16577781943) (lf 137999715434528) (lf 16577781943) (lf 16577781943))) (node (node (lf 117108525670547) (lf 1035913683047759900) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015642841239) (lf 918844280247222324) (lf 105015642841239) (lf 105015642841239)) (node (lf 16711885013) (lf 1117004866230616140) (lf 16711885013) (lf 16711885013)) (node (lf 3293463) (lf 1130525563669954602) (lf 3293463) (lf 3293463))) (node (node (lf 86321998758028) (lf 94565113888808) (lf 86321998758028) (lf 86321998758028)) (node (lf 12953567408) (lf 900819985864540214) (lf 12953567408) (lf 12953567408)) (node (lf 1035953273856082082) (lf 1103464381204840456) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3391829) (lf 7969786148149640167432) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4630814725) (lf 9329000488) (lf 828759099599880230) (lf 4630814725)) (node (lf 1333091880732508168) (lf 94561892728876) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 8043708269824413548682) (lf 123159932780602) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407076245678) (lf 1103466581167652886) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1433745) (lf 123155771621404) (lf 1433745) (lf 1433745)) (node (lf 62125695672361) (lf 1117015864433901612) (lf 62125695672361) (lf 62125695672361)) (node (lf 1531270608053633044) (lf 105561572851776) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 137455329968348) (lf 138003205521440) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 14429708439) (lf 7527172387765978988572) (lf 14429708439) (lf 14429708439)) (node (lf 4228341803) (lf 112157300195380) (lf 4228341803) (lf 4228341803)) (node (lf 9224371956933029675210) (lf 1080980466318524500) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260711) (lf 138001461477438) (lf 3260711) (lf 3260711))) (node (node (lf 10671579287) (lf 136347495333928) (lf 10671579287) (lf 10671579287)) (node (lf 46734412161093) (lf 864791192469504054) (lf 46734412161093) (lf 46734412161093)) (node (lf 1612353545167495206) (lf 1103486371437723656) (lf 1612353545167495206) (lf 1612353545167495206)) (node (lf 3318163) (lf 7453151215494289850380) (lf 3318163) (lf 3318163)))) (node (node (node (lf 40134926016521) (lf 126450682724363) (lf 7969903274725300846660) (lf 40134926016521)) (node (lf 95668988559498) (lf 819749698637578284) (lf 95668988559498) (lf 95668988559498)) (node (lf 990904631520952460) (lf 1117019159478976570) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007267) (lf 1103489670912180246) (lf 2007267) (lf 2007267))) (node (node (lf 139273) (lf 774704906270769180) (lf 139273) (lf 139273)) (node (lf 1080969475564880044) (lf 918834384642424884) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14967054551) (lf 8855419050058031251528) (lf 14967054551) (lf 14967054551)) (node (lf 3416479) (lf 1130514568150859812) (lf 3416479) (lf 3416479))) (node (node (lf 118759605059732) (lf 954848891365916700) (lf 118759605059732) (lf 118759605059732)) (node (lf 368669) (lf 1035945568885194804) (lf 368669) (lf 368669)) (node (lf 69825364451407) (lf 1026943874973335642) (lf 69825364451407) (lf 69825364451407)) (node (lf 3473717) (lf 1130525565012131902) (lf 3473717) (lf 3473717))) (node (node (lf 3422904355) (lf 900825483422728232) (lf 3422904355) (lf 3422904355)) (node (lf 117111747289221) (lf 1035951071812173878) (lf 117111747289221) (lf 117111747289221)) (node (lf 16712081639) (lf 1103466580496564236) (lf 16712081639) (lf 16712081639)) (node (lf 3457387) (lf 7969732111551181389844) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 155655) (lf 3449251) (lf 855774093314916384) (lf 155655)) (node (lf 94569074278532) (lf 123159530078248) (lf 94569074278532) (lf 94569074278532)) (node (lf 126458200178882) (lf 105561572507706) (lf 126458200178882) (lf 126458200178882)) (node (lf 16175177957) (lf 1103512759985618956) (lf 16175177957) (lf 16175177957))) (node (node (lf 42334217805837) (lf 8456192011) (lf 42334217805837) (lf 42334217805837)) (node (lf 1062946280693858444) (lf 8855301941074556616748) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7583932489) (lf 8855355995265201438784) (lf 7583932489) (lf 7583932489)) (node (lf 8121147479) (lf 138001058578458) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013723795) (lf 8043600157037493141532) (lf 12013723795) (lf 12013723795)) (node (lf 11437512784544503578662) (lf 900825483422728244) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14564384981) (lf 1008926176989364300) (lf 14564384981) (lf 14564384981)) (node (lf 3244303) (lf 1103512761730449446) (lf 3244303) (lf 3244303))) (node (node (lf 18143888236565) (lf 94561490010152) (lf 18143888236565) (lf 18143888236565)) (node (lf 105565935485086) (lf 1117018059967332404) (lf 105565935485086) (lf 105565935485086)) (node (lf 15101313240) (lf 131956428636266) (lf 15101313240) (lf 15101313240)) (node (lf 3195211) (lf 828744803935240200) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1597587) (lf 85771235524636) (lf 882806693040783396) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 15033253928) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14564270217) (lf 981901273039798330) (lf 14564270217) (lf 14564270217)) (node (lf 61030076833871) (lf 134702523645972) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 7527046286980976582794) (lf 125359358771207) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11745452199) (lf 7896161321232462676012) (lf 11745452199) (lf 11745452199)) (node (lf 14430134467) (lf 8855419045659984740416) (lf 14430134467) (lf 14430134467)) (node (lf 25233924214) (lf 138000118136864) (lf 25233924214) (lf 25233924214))) (node (node (lf 117108525670533) (lf 85770363158556) (lf 117108525670533) (lf 117108525670533)) (node (lf 7010591510958326464662) (lf 123158724673588) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711885001) (lf 1026943874570682452) (lf 16711885001) (lf 16711885001)) (node (lf 3244315) (lf 1130507971886301232) (lf 3244315) (lf 3244315))) (node (node (lf 120956816359564) (lf 3892740136) (lf 120956816359564) (lf 120956816359564)) (node (lf 1614019) (lf 123157516599350) (lf 1614019) (lf 1614019)) (node (lf 195719848542244) (lf 134699301470216) (lf 195719848542244) (lf 195719848542244)) (node (lf 3408215) (lf 7969849198544423469064) (lf 3408215) (lf 3408215)))) (node (node (node (lf 13221568645) (lf 981879282806915079) (lf 909828290939273254) (lf 13221568645)) (node (lf 58827026571307) (lf 954857684640104492) (lf 58827026571307) (lf 58827026571307)) (node (lf 1679437) (lf 1080983764853276730) (lf 1679437) (lf 1679437)) (node (lf 16175194289) (lf 1103472078725873686) (lf 16175194289) (lf 16175194289))) (node (node (lf 1695883) (lf 85770363011100) (lf 1695883) (lf 1695883)) (node (lf 91880723694654925561987088) (lf 9150611975841031946284) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 121510330671253) (lf 8043699260418551283784) (lf 121510330671253) (lf 121510330671253)) (node (lf 1720444884563509310) (lf 1103473179177041956) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10134659209) (lf 8486403079600620503068) (lf 10134659209) (lf 10134659209)) (node (lf 34638576115755) (lf 963886874261880884) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101305051) (lf 8486484176279750525014) (lf 15101305051) (lf 15101305051)) (node (lf 3162411) (lf 138002266783818) (lf 3162411) (lf 3162411))) (node (node (lf 14966579351) (lf 123157516566568) (lf 14966579351) (lf 14966579351)) (node (lf 97926090784102505085681668) (lf 900819988146356278) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040911015) (lf 1103492968507588616) (lf 16040911015) (lf 16040911015)) (node (lf 3391845) (lf 6272586616372495335436) (lf 3391845) (lf 3391845)))) (node (node (node (lf 9740205152082650513412) (lf 8456142859) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 26941055131661) (lf 954857684640153644) (lf 26941055131661) (lf 26941055131661)) (node (lf 1062970472097415308) (lf 8456585274) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2023651) (lf 1103500666028621846) (lf 2023651) (lf 2023651))) (node (node (lf 9731940489) (lf 900805692213329948) (lf 9731940489) (lf 9731940489)) (node (lf 1466419) (lf 1035927976698888244) (lf 1466419) (lf 1466419)) (node (lf 14967038163) (lf 1035951073020133448) (lf 14967038163) (lf 14967038163)) (node (lf 3547567) (lf 1103512761596231716) (lf 3547567) (lf 3547567))) (node (node (lf 1269787) (lf 1008926173768138780) (lf 1269787) (lf 1269787)) (node (lf 69823350956091) (lf 117656200593460) (lf 69823350956091) (lf 69823350956091)) (node (lf 12913288357382309134366) (lf 1117015867520909402) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3408183) (lf 1130514570298343492) (lf 3408183) (lf 3408183))) (node (node (lf 15235063971) (lf 1026926274868150312) (lf 15235063971) (lf 15235063971)) (node (lf 7822338331541218279556) (lf 1026920779055136822) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16175112393) (lf 1103472078054785036) (lf 16175112393) (lf 16175112393)) (node (lf 3309935) (lf 7969849205141493235732) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 286739) (lf 3187075) (lf 118759604551712) (lf 286739)) (node (lf 1026915284114751620) (lf 116556688949288) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166948361) (lf 981894675969933370) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906676909) (lf 1103466581033435156) (lf 15906676909) (lf 15906676909))) (node (node (lf 81000834017453136398098442) (lf 123158187737099) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 4228259887) (lf 7822320301741961707564) (lf 4228259887) (lf 4228259887)) (node (lf 1513271052682723344) (lf 8412670166292385923136) (lf 1513271052682723344) (lf 1513271052682723344)) (node (lf 8523800631) (lf 1130511268944838682) (lf 8523800631) (lf 8523800631))) (node (node (lf 7748434236364146507923) (lf 864776894657544220) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957927) (lf 981890277923356724) (lf 101717107957927) (lf 101717107957927)) (node (lf 136903762043081) (lf 1026943874033811532) (lf 136903762043081) (lf 136903762043081)) (node (lf 3178773) (lf 134702523826218) (lf 3178773) (lf 3178773))) (node (node (lf 1946378261) (lf 900814488306286632) (lf 1946378261) (lf 1946378261)) (node (lf 4362592305) (lf 1117019159478976564) (lf 4362592305) (lf 4362592305)) (node (lf 7181475939) (lf 131956428750960) (lf 7181475939) (lf 7181475939)) (node (lf 3391821) (lf 7010501413119470108680) (lf 3391821) (lf 3391821)))) (node (node (node (lf 872488965) (lf 123155771523079) (lf 7453340379872779288612) (lf 872488965)) (node (lf 126455515504802) (lf 1117018059967332392) (lf 126455515504802) (lf 126455515504802)) (node (lf 58829979623499) (lf 1080980466318344250) (lf 58829979623499) (lf 58829979623499)) (node (lf 110621361578709332567638062) (lf 1103489670777962516) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 253963) (lf 85765396955164) (lf 253963) (lf 253963)) (node (lf 16040452263) (lf 954857687458938924) (lf 16040452263) (lf 16040452263)) (node (lf 8043744303020015894674) (lf 123158188081216) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16711884985) (lf 16845832224) (lf 16711884985) (lf 16711884985))) (node (node (lf 10256777031044682629126) (lf 8043645193033766928412) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9076653869361651826838) (lf 1117002666804314164) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232909840411) (lf 1117015867118256212) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211553) (lf 1130514568956166192) (lf 3211553) (lf 3211553))) (node (node (lf 4228128799) (lf 116553870114856) (lf 4228128799) (lf 4228128799)) (node (lf 1663171) (lf 100064014319670) (lf 1663171) (lf 1663171)) (node (lf 15369789637) (lf 1103473177297993736) (lf 15369789637) (lf 15369789637)) (node (lf 3211609) (lf 666609712812425228) (lf 3211609) (lf 3211609)))) (node (node (node (lf 11074183301) (lf 3892740107) (lf 7969849215037097885734) (lf 11074183301)) (node (lf 90067113590792198824411146) (lf 1026915279751774252) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5167947789) (lf 126458870415418) (lf 5167947789) (lf 5167947789)) (node (lf 974931) (lf 1103475377260806166) (lf 974931) (lf 974931))) (node (node (lf 927837191354318986) (lf 7084324429206577840156) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 106114751783085) (lf 1116987273641803820) (lf 106114751783085) (lf 106114751783085)) (node (lf 9003002017000365523092) (lf 1008922878185996360) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3195139) (lf 1103478676735262756) (lf 3195139) (lf 3195139))) (node (node (lf 14563860617) (lf 8043699236229295472668) (lf 14563860617) (lf 14563860617)) (node (lf 483381) (lf 1035944469373550644) (lf 483381) (lf 483381)) (node (lf 15101305045) (lf 1026943874704900182) (lf 15101305045) (lf 15101305045)) (node (lf 3309867) (lf 138003608961118) (lf 3309867) (lf 3309867))) (node (node (lf 10625612834976808796176) (lf 109955995090984) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 117111747289283) (lf 1008923976489680950) (lf 117111747289283) (lf 117111747289283)) (node (lf 16040911075) (lf 1103503963624030216) (lf 16040911075) (lf 16040911075)) (node (lf 3359079) (lf 8781415867995595816972) (lf 3359079) (lf 3359079)))) (node (node (node (lf 109960827576452) (lf 105557411708939) (lf 109960827576452) (lf 109960827576452)) (node (lf 3020201997) (lf 1035922479140782124) (lf 3020201997) (lf 3020201997)) (node (lf 909391) (lf 7527172407557188288576) (lf 909391) (lf 909391)) (node (lf 2056403) (lf 1103512760656707606) (lf 2056403) (lf 2056403))) (node (node (lf 1204243) (lf 981870486713958428) (lf 1204243) (lf 1204243)) (node (lf 3691405347) (lf 109955995090996) (lf 3691405347) (lf 3691405347)) (node (lf 16577650839) (lf 123158725115976) (lf 16577650839) (lf 16577650839)) (node (lf 3227913) (lf 1103478676869480486) (lf 3227913) (lf 3227913))) (node (node (lf 50031738707987) (lf 981870489130188828) (lf 50031738707987) (lf 50031738707987)) (node (lf 69823216705591) (lf 119853881704500) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025195679) (lf 1035947768177016922) (lf 123710025195679) (lf 123710025195679)) (node (lf 3277119) (lf 1130534361507938372) (lf 3277119) (lf 3277119))) (node (node (lf 12013887651) (lf 918844280247222312) (lf 12013887651) (lf 12013887651)) (node (lf 8412670172896167501956) (lf 1116992771602710582) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 131956832239816) (lf 1130496974353940492) (lf 131956832239816) (lf 131956832239816)) (node (lf 3441009) (lf 828753600967917590) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1138821) (lf 3383707) (lf 828753601907441700) (lf 1138821)) (node (lf 30239724216359) (lf 1117010363385823272) (lf 30239724216359) (lf 30239724216359)) (node (lf 1646789) (lf 1080973869248479290) (lf 1646789) (lf 1646789)) (node (lf 69826572574827) (lf 1103472078591655956) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 112711552868493) (lf 963880277192015879) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449468971) (lf 900814491930394668) (lf 7449468971) (lf 7449468971)) (node (lf 6107603027) (lf 954868682575216704) (lf 6107603027) (lf 6107603027)) (node (lf 16712130791) (lf 1130522264061280282) (lf 16712130791) (lf 16712130791))) (node (node (lf 10182836931262867980292) (lf 963856087936090140) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 101717107859607) (lf 105560230330420) (lf 101717107859607) (lf 101717107859607)) (node (lf 136904298930389) (lf 9150611993433217990732) (lf 136904298930389) (lf 136904298930389)) (node (lf 3162391) (lf 1130511270018580522) (lf 3162391) (lf 3162391))) (node (node (lf 1946329101) (lf 981879282806915112) (lf 1946329101) (lf 1946329101)) (node (lf 106115691389105) (lf 8456585268) (lf 106115691389105) (lf 106115691389105)) (node (lf 15369789635) (lf 1103458883646619656) (lf 15369789635) (lf 15369789635)) (node (lf 3260753) (lf 6494019600652427411464) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1409392645) (lf 94560953106443) (lf 8781623046772594769956) (lf 1409392645)) (node (lf 22542605918217) (lf 136347495776296) (lf 22542605918217) (lf 22542605918217)) (node (lf 99740291179273090748661770) (lf 123159664312378) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131957436235950) (lf 1103503964429336596) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 647215) (lf 918820090991149084) (lf 647215) (lf 647215)) (node (lf 35737416622121) (lf 981879283881033772) (lf 35737416622121) (lf 35737416622121)) (node (lf 48933972254741) (lf 1026926276613275712) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056413) (lf 138001863180320) (lf 2056413) (lf 2056413))) (node (node (lf 10671546515) (lf 864776897476165660) (lf 10671546515) (lf 10671546515)) (node (lf 16711622839) (lf 981896874993221684) (lf 16711622839) (lf 16711622839)) (node (lf 121510733373595) (lf 1026937271729553492) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195173) (lf 1130525564072607792) (lf 3195173) (lf 3195173))) (node (node (lf 6375596059) (lf 125351036878888) (lf 6375596059) (lf 6375596059)) (node (lf 15235375299) (lf 8412580088802280210486) (lf 15235375299) (lf 15235375299)) (node (lf 1892455) (lf 1103478674856214536) (lf 1892455) (lf 1892455)) (node (lf 3440987) (lf 6493920523659648335884) (lf 3440987) (lf 3440987)))) (node (node (node (lf 73735) (lf 15032811527) (lf 909834889216999492) (lf 73735)) (node (lf 783720904639398026) (lf 1116987273641361452) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 130305886871693) (lf 15033417786) (lf 130305886871693) (lf 130305886871693)) (node (lf 679987) (lf 134702523662358) (lf 679987) (lf 679987))) (node (node (lf 3288473613) (lf 8043555121041219354652) (lf 3288473613) (lf 3288473613)) (node (lf 132504104607917) (lf 1116987274044571692) (lf 132504104607917) (lf 132504104607917)) (node (lf 12618104422856315822162) (lf 1008923977697640520) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 3260675) (lf 1103486373316771876) (lf 3260675) (lf 3260675))) (node (node (lf 14564139157) (lf 1008922875233206300) (lf 14564139157) (lf 14564139157)) (node (lf 532525) (lf 116556688949300) (lf 532525) (lf 532525)) (node (lf 14832803997) (lf 123159664640086) (lf 14832803997) (lf 14832803997)) (node (lf 3244337) (lf 1103492972131467326) (lf 3244337) (lf 3244337))) (node (node (lf 1335331) (lf 126450682773544) (lf 1335331) (lf 1335331)) (node (lf 125907840344261) (lf 981884781439172662) (lf 125907840344261) (lf 125907840344261)) (node (lf 16577781927) (lf 1103463281961631756) (lf 16577781927) (lf 16577781927)) (node (lf 3539303) (lf 999900281742016524) (lf 3539303) (lf 3539303)))) (node (node (node (lf 352267) (lf 125351036928011) (lf 352267) (lf 352267)) (node (lf 97318390243469) (lf 94566456180780) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695947) (lf 8412616123096857378880) (lf 1695947) (lf 1695947)) (node (lf 1728691) (lf 1103472078994309146) (lf 1728691) (lf 1728691))) (node (node (lf 5570224147) (lf 85769020932124) (lf 5570224147) (lf 5570224147)) (node (lf 100067571941522) (lf 119852807700532) (lf 100067571941522) (lf 100067571941522)) (node (lf 66526426882133) (lf 1035937873914544200) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178765) (lf 1130507971215212582) (lf 3178765) (lf 3178765))) (node (node (lf 85232590957989897410068490) (lf 1080987066341130268) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 96114251527134608856825886) (lf 125359358771252) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1008928926708973774) (lf 119855224012890) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3178821) (lf 1130534361910591562) (lf 3178821) (lf 3178821))) (node (node (lf 29140078370853) (lf 1026930672914726952) (lf 29140078370853) (lf 29140078370853)) (node (lf 15503843529) (lf 963875879145439290) (lf 15503843529) (lf 15503843529)) (node (lf 61030076801099) (lf 138001058463756) (lf 61030076801099) (lf 61030076801099)) (node (lf 3391859) (lf 6272631660065350516762) (lf 3391859) (lf 3391859)))))) (node (node (node (node (node (lf 155653) (lf 3375481) (lf 972878684917268506) (lf 155653)) (node (lf 88255274414894044026257412) (lf 1026932871938015272) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 126457663258818) (lf 105560230330426) (lf 126457663258818) (lf 126457663258818)) (node (lf 1630363545428901930) (lf 1103500665357533196) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1663115) (lf 131948912001035) (lf 1663115) (lf 1663115)) (node (lf 1062946280693907620) (lf 8412580083304722071596) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16040845519) (lf 1008918479602548800) (lf 16040845519) (lf 16040845519)) (node (lf 2023543) (lf 1130496975293464602) (lf 2023543) (lf 2023543))) (node (node (lf 12013707411) (lf 7379517370382741323804) (lf 12013707411) (lf 12013707411)) (node (lf 30239992635415) (lf 131948912001076) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709622509781) (lf 8855392030659290234956) (lf 123709622509781) (lf 123709622509781)) (node (lf 3326221) (lf 1130522264866586662) (lf 3326221) (lf 3326221))) (node (node (lf 981870491076804746) (lf 1035913684658733084) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 864796144030826654) (lf 15033417780) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123709958095064) (lf 1080990369439416422) (lf 123709958095064) (lf 123709958095064)) (node (lf 3457353) (lf 1130534363252768862) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1335435) (lf 3539327) (lf 7969759141945038684196) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 119855223881768) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564270277) (lf 112157300195386) (lf 14564270277) (lf 14564270277)) (node (lf 69826572574799) (lf 1130496974890811412) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 6346382602072256233604) (lf 116555346771979) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879702695) (lf 918828889097732140) (lf 11879702695) (lf 11879702695)) (node (lf 14295916739) (lf 1008926176184057920) (lf 14295916739) (lf 14295916739)) (node (lf 16577650871) (lf 134701314785312) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537312389) (lf 85769020981276) (lf 10537312389) (lf 10537312389)) (node (lf 100617327796375) (lf 954873077803057204) (lf 100617327796375) (lf 100617327796375)) (node (lf 136904298930377) (lf 1008923978502946900) (lf 136904298930377) (lf 136904298930377)) (node (lf 3326231) (lf 1103512761998884906) (lf 3326231) (lf 3326231))) (node (node (lf 120956816408724) (lf 1116987273641295912) (lf 120956816408724) (lf 120956816408724)) (node (lf 12953518256) (lf 918834384642457654) (lf 12953518256) (lf 12953518256)) (node (lf 1876069) (lf 1130485978969063432) (lf 1876069) (lf 1876069)) (node (lf 3473749) (lf 882806691161735176) (lf 3473749) (lf 3473749)))) (node (node (node (lf 9463472261) (lf 94567328546860) (lf 7969786164642314584102) (lf 9463472261)) (node (lf 1333091880732491784) (lf 864785690750517292) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 927853687049044106) (lf 1026940568519524410) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1974385) (lf 1130488178931875862) (lf 1974385) (lf 1974385))) (node (node (lf 1695889) (lf 1026906483658653724) (lf 1695889) (lf 1695889)) (node (lf 62126769446957) (lf 123156846067756) (lf 62126769446957) (lf 62126769446957)) (node (lf 1531272257522401300) (lf 1080969472141819968) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 69826438225983) (lf 138003608223776) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14429905047) (lf 7822320292945868685340) (lf 14429905047) (lf 14429905047)) (node (lf 4228341787) (lf 1080976068271767604) (lf 4228341787) (lf 4228341787)) (node (lf 9224371956933029675162) (lf 116556689129556) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3309863) (lf 134703329247300) (lf 3309863) (lf 3309863))) (node (node (lf 12819095707) (lf 8456142888) (lf 12819095707) (lf 12819095707)) (node (lf 55530505183301) (lf 7527172402059630149686) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892579) (lf 1130507969201946632) (lf 1892579) (lf 1892579)) (node (lf 3342687) (lf 7969660049559096819724) (lf 3342687) (lf 3342687)))) (node (node (node (lf 9740061023700435124228) (lf 9329000500) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1417261) (lf 864785690750566444) (lf 1417261) (lf 1417261)) (node (lf 1062962225558880396) (lf 126452293746746) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007251) (lf 1130511268676403222) (lf 2007251) (lf 2007251))) (node (node (lf 3288604689) (lf 819740897712701468) (lf 3288604689) (lf 3288604689)) (node (lf 1080961229026328720) (lf 981884780365135924) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 122610110881943) (lf 9150566955237920948296) (lf 122610110881943) (lf 122610110881943)) (node (lf 3449251) (lf 1103500666968145956) (lf 3449251) (lf 3449251))) (node (node (lf 972878684649324680) (lf 1008923974744850460) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1564735) (lf 117654858416180) (lf 1564735) (lf 1564735)) (node (lf 69825364451359) (lf 1035951074228093018) (lf 69825364451359) (lf 69825364451359)) (node (lf 3506485) (lf 1103512763341062206) (lf 3506485) (lf 3506485))) (node (node (lf 11208532131) (lf 918839882200645672) (lf 11208532131) (lf 11208532131)) (node (lf 125907840311429) (lf 123157516992566) (lf 125907840311429) (lf 125907840311429)) (node (lf 16175128777) (lf 1130488178260787212) (lf 16175128777) (lf 16175128777)) (node (lf 3244399) (lf 828753600833699860) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 548871) (lf 3473785) (lf 101166210138144) (lf 548871)) (node (lf 125355869642914) (lf 1026937269984591912) (lf 125355869642914) (lf 125355869642914)) (node (lf 1646665) (lf 918844280247222330) (lf 1646665) (lf 1646665)) (node (lf 16175177933) (lf 1130534357749841932) (lf 16175177933) (lf 16175177933))) (node (node (lf 80999653353768227677749252) (lf 900825483422728199) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1433647) (lf 9150449846254446313516) (lf 1433647) (lf 1433647)) (node (lf 1513252360850833424) (lf 918839885556187200) (lf 1513252360850833424) (lf 1513252360850833424)) (node (lf 8121147447) (lf 1103486372645683226) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161207443) (lf 1008906382558543900) (lf 14161207443) (lf 14161207443)) (node (lf 11437512784544503578646) (lf 918839882200645684) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123709622509769) (lf 981896876067078220) (lf 123709622509769) (lf 123709622509769)) (node (lf 3260687) (lf 1130534359494672422) (lf 3260687) (lf 3260687))) (node (node (lf 18143888236557) (lf 819749693805658152) (lf 18143888236557) (lf 18143888236557)) (node (lf 864796144030826654) (lf 125352782102580) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101296856) (lf 136354475212906) (lf 15101296856) (lf 15101296856)) (node (lf 3244363) (lf 101164196823048) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1597603) (lf 85771235573788) (lf 909828290805055524) (lf 1597603)) (node (lf 100617059360931) (lf 131956428636200) (lf 100617059360931) (lf 100617059360931)) (node (lf 1663051) (lf 123159530078266) (lf 1663051) (lf 1663051)) (node (lf 69826438324303) (lf 138001058529300) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 7527046286980775231620) (lf 136354475212811) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12819226795) (lf 1008922876306948140) (lf 12819226795) (lf 12819226795)) (node (lf 14430134419) (lf 981890280339488832) (lf 14430134419) (lf 14430134419)) (node (lf 206716307161176) (lf 134701985955872) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 954848892909928580) (lf 7379562406379015110684) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653869361651925158) (lf 1026930672914726964) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9150593986187843240136) (lf 1035951073825439828) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3277083) (lf 1103489672657010736) (lf 3277083) (lf 3277083))) (node (node (lf 1302559) (lf 105557411659816) (lf 1302559) (lf 1302559)) (node (lf 13624713411) (lf 1026920777309962294) (lf 13624713411) (lf 13624713411)) (node (lf 1603336999258325028) (lf 137997836353544) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3424599) (lf 8781623031379431981064) (lf 3424599) (lf 3424599)))) (node (node (node (lf 10000375941) (lf 981879286095626284) (lf 972878685722574886) (lf 10000375941)) (node (lf 58827831877675) (lf 963864884029063212) (lf 58827831877675) (lf 58827831877675)) (node (lf 5167996997) (lf 1117012562409111610) (lf 5167996997) (lf 5167996997)) (node (lf 16175177905) (lf 1130493676490096662) (lf 16175177905) (lf 16175177905))) (node (node (lf 1433759) (lf 774704901304713244) (lf 1433759) (lf 1433759)) (node (lf 91882494582086001678942224) (lf 1026915281496997932) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 9003002018649834406084) (lf 1008918480139419720) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1720444884026638398) (lf 1130494776941264932) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 12416376981) (lf 900805694495195164) (lf 12416376981) (lf 12416376981)) (node (lf 34638576050203) (lf 981901273039798324) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832853205) (lf 981902373625217110) (lf 14832853205) (lf 14832853205)) (node (lf 3195179) (lf 134704671424600) (lf 3195179) (lf 3195179))) (node (node (lf 14966841503) (lf 1026920777309929512) (lf 14966841503) (lf 14966841503)) (node (lf 97926681079912863791333380) (lf 1008918478931460150) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 2023655) (lf 1130514566271811592) (lf 2023655) (lf 2023655)) (node (lf 3424613) (lf 828753600296828940) (lf 3424613) (lf 3424613)))) (node (node (node (lf 9740205152083120300038) (lf 100059450884103) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 3020251173) (lf 981879282807029804) (lf 3020251173) (lf 3020251173)) (node (lf 1695823) (lf 1117024657037197370) (lf 1695823) (lf 1695823)) (node (lf 2023635) (lf 1130522263792844822) (lf 2023635) (lf 2023635))) (node (node (lf 11879456909) (lf 918820090991247388) (lf 11879456909) (lf 11879456909)) (node (lf 3691421747) (lf 100062672109620) (lf 3691421747) (lf 3691421747)) (node (lf 14430134423) (lf 123158724952136) (lf 14430134423) (lf 14430134423)) (node (lf 3383707) (lf 1130534359360454692) (lf 3383707) (lf 3383707))) (node (node (lf 50029725442067) (lf 981870487788011548) (lf 50029725442067) (lf 50029725442067)) (node (lf 35738356211759) (lf 123159932780596) (lf 35738356211759) (lf 35738356211759)) (node (lf 105785658223678075989245982) (lf 123159933075546) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3522871) (lf 1103500669115629636) (lf 3522871) (lf 3522871))) (node (node (lf 11476983971) (lf 105560230330408) (lf 11476983971) (lf 11476983971)) (node (lf 8412634141899923931268) (lf 1035927978309894198) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16711983305) (lf 1130493675819008012) (lf 16711983305) (lf 16711983305)) (node (lf 3342703) (lf 8781623037976501747732) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 548883) (lf 3219847) (lf 972881979022753824) (lf 548883)) (node (lf 125355869642884) (lf 123159664312360) (lf 125355869642884) (lf 125355869642884)) (node (lf 5973286921) (lf 123158724673594) (lf 5973286921) (lf 5973286921)) (node (lf 15906480301) (lf 1130488178797658132) (lf 15906480301) (lf 15906480301))) (node (node (lf 81000834017453136398098436) (lf 105560230330375) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 7449485359) (lf 7896107278036934131756) (lf 7449485359) (lf 7449485359)) (node (lf 1513271052548505616) (lf 8486457142587358347328) (lf 1513271052548505616) (lf 1513271052548505616)) (node (lf 7986798679) (lf 1103492969715548186) (lf 7986798679) (lf 7986798679))) (node (node (lf 1220629) (lf 900805692213379100) (lf 1220629) (lf 1220629)) (node (lf 101717107957911) (lf 123158187737140) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564384969) (lf 123158993387596) (lf 14564384969) (lf 14564384969)) (node (lf 3195157) (lf 138001058709546) (lf 3195157) (lf 3195157))) (node (node (lf 18143888187405) (lf 918828887084204072) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362592289) (lf 126452293746740) (lf 4362592289) (lf 4362592289)) (node (lf 6778806339) (lf 136354475262072) (lf 6778806339) (lf 6778806339)) (node (lf 3178833) (lf 7969732104954111623176) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1409359877) (lf 85771235967004) (lf 7969849213937586257956) (lf 1409359877)) (node (lf 126456052375714) (lf 125352782102568) (lf 126456052375714) (lf 126456052375714)) (node (lf 58829979639883) (lf 1117009263874179130) (lf 58829979639883) (lf 58829979639883)) (node (lf 110621361578709332299202606) (lf 1103492969312894996) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 385035) (lf 85765799608348) (lf 385035) (lf 385035)) (node (lf 16040583343) (lf 8412679162496524402732) (lf 16040583343) (lf 16040583343)) (node (lf 1744981) (lf 1080987068757049408) (lf 1744981) (lf 1744981)) (node (lf 1121531563521802424) (lf 134702925594656) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10256777044238822162438) (lf 1008911880116764700) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9076653868811560468630) (lf 109959619084340) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1558297154224275530) (lf 123159530422356) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3244321) (lf 1103500667773452336) (lf 3244321) (lf 3244321))) (node (node (lf 6375612447) (lf 117653515960360) (lf 6375612447) (lf 6375612447)) (node (lf 1728707) (lf 7527136373262611120182) (lf 1728707) (lf 1728707)) (node (lf 15369789605) (lf 1130494775062216712) (lf 15369789605) (lf 15369789605)) (node (lf 3227993) (lf 6051198665889813790732) (lf 3227993) (lf 3227993)))) (node (node (node (lf 13221666949) (lf 9328607284) (lf 7453340383171314171946) (lf 13221666949)) (node (lf 90068884478223274941366282) (lf 1035922479140732972) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1495237412451287052) (lf 15033253946) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 974899) (lf 1130496975025029142) (lf 974899) (lf 974899))) (node (node (lf 1187857) (lf 7379472334386467536924) (lf 1187857) (lf 1187857)) (node (lf 132503030849709) (lf 94566456573996) (lf 132503030849709) (lf 132503030849709)) (node (lf 9003002018649834291348) (lf 954873079279550536) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3219847) (lf 1130500274499485732) (lf 3219847) (lf 3219847))) (node (node (lf 14564139159) (lf 1008918477186629660) (lf 14564139159) (lf 14564139159)) (node (lf 483373) (lf 116555346772020) (lf 483373) (lf 483373)) (node (lf 15101305037) (lf 123159664476246) (lf 15101305037) (lf 15101305037)) (node (lf 3326251) (lf 134706147819630) (lf 3326251) (lf 3326251))) (node (node (lf 1297054836638056464) (lf 112155286781992) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 125907840311491) (lf 963870384271835190) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504007335) (lf 1130525561388253192) (lf 15504007335) (lf 15504007335)) (node (lf 3408231) (lf 882806691430170636) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1138699) (lf 15032860679) (lf 1138699) (lf 1138699)) (node (lf 97318390292645) (lf 94565114003500) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989323) (lf 7822320312737077985344) (lf 6375989323) (lf 6375989323)) (node (lf 2056371) (lf 1130534358420930582) (lf 2056371) (lf 2056371))) (node (node (lf 1543675923) (lf 123155771719708) (lf 1543675923) (lf 1543675923)) (node (lf 3691405331) (lf 112155286782004) (lf 3691405331) (lf 3691405331)) (node (lf 9076798002144061571222) (lf 9150611991234194735176) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3260681) (lf 1130500274633703462) (lf 3260681) (lf 3260681))) (node (node (lf 85231410240267290920763402) (lf 1026943870812586012) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823216672815) (lf 1080983764853276724) (lf 69823216672815) (lf 69823216672815)) (node (lf 123710025162959) (lf 8855473103149164445786) (lf 123710025162959) (lf 123710025162959)) (node (lf 3309887) (lf 1103500669518282826) (lf 3309887) (lf 3309887))) (node (node (lf 15235113123) (lf 954873077803057192) (lf 15235113123) (lf 15235113123)) (node (lf 13893181635) (lf 900825483422728250) (lf 13893181635) (lf 13893181635)) (node (lf 136354878750920) (lf 1103478675124649996) (lf 136354878750920) (lf 136354878750920)) (node (lf 3457393) (lf 7453250300183650320406) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1204357) (lf 3408255) (lf 7010510435711887654948) (lf 1204357)) (node (lf 56628003282983) (lf 117656200593448) (lf 56628003282983) (lf 56628003282983)) (node (lf 13490495625) (lf 1117002666804314170) (lf 13490495625) (lf 13490495625)) (node (lf 62129856929871) (lf 1130493676355878932) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 95118293049477) (lf 123158724673543) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228243495) (lf 7822338316140471222316) (lf 4228243495) (lf 4228243495)) (node (lf 6107619411) (lf 1008923977160769600) (lf 6107619411) (lf 6107619411)) (node (lf 16712130775) (lf 1130525562596212762) (lf 16712130775) (lf 16712130775))) (node (node (lf 10182981046450943836164) (lf 981870486714007580) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 135802102669479) (lf 1080969471201902644) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101272277) (lf 1026932873683042380) (lf 15101272277) (lf 15101272277)) (node (lf 3211543) (lf 1103492970789290026) (lf 3211543) (lf 3211543))) (node (node (lf 86322065875085) (lf 123156845396008) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115624272048) (lf 1117024657037197364) (lf 106115624272048) (lf 106115624272048)) (node (lf 15369789603) (lf 1130480481410842632) (lf 15369789603) (lf 15369789603)) (node (lf 3293521) (lf 7969759126551875895304) (lf 3293521) (lf 3293521)))) (node (node (node (lf 2483134469) (lf 94567328481320) (lf 828755801064947750) (lf 2483134469)) (node (lf 26940786663433) (lf 8456585256) (lf 26940786663433) (lf 26940786663433)) (node (lf 99740291233317385855918090) (lf 1035945568885194810) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1080995317645164718) (lf 1130525562193559572) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 81605370723245044590002182) (lf 954848888546983964) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 62125695688745) (lf 9150566939844758159404) (lf 62125695688745) (lf 62125695688745)) (node (lf 1531272257522516036) (lf 1035933474525855808) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2007277) (lf 134703730999328) (lf 2007277) (lf 2007277))) (node (node (lf 12282159251) (lf 8855301932278463594524) (lf 12282159251) (lf 12282159251)) (node (lf 16711688377) (lf 123158993141812) (lf 16711688377) (lf 16711688377)) (node (lf 122610245066907) (lf 1035944469642133588) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162407) (lf 1103512762401538096) (lf 3162407) (lf 3162407))) (node (node (lf 4228112407) (lf 126450682724392) (lf 4228112407) (lf 4228112407)) (node (lf 1613893) (lf 864791191127326774) (lf 1613893) (lf 1613893)) (node (lf 1612353545167495266) (lf 1130500272620437512) (lf 1612353545167495266) (lf 1612353545167495266)) (node (lf 3473755) (lf 828743704692031500) (lf 3473755) (lf 3473755)))) (node (node (node (lf 188423) (lf 15032811531) (lf 1071964475802632260) (lf 188423)) (node (lf 783720904639398026) (lf 94566456131628) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 121509793800333) (lf 125351439925306) (lf 121509793800333) (lf 121509793800333)) (node (lf 1666396739890462770) (lf 138001058545686) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 139277) (lf 1008900885000323100) (lf 139277) (lf 139277)) (node (lf 132503030833297) (lf 100059450884148) (lf 132503030833297) (lf 132503030833297)) (node (lf 12618104419557713788950) (lf 1008926176720928840) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3285391) (lf 1130507971080994852) (lf 3285391) (lf 3285391))) (node (node (lf 14564139145) (lf 8486457122796149047324) (lf 14564139145) (lf 14564139145)) (node (lf 532509) (lf 981902372551442484) (lf 532509) (lf 532509)) (node (lf 14832738461) (lf 8855464093750886432854) (lf 14832738461) (lf 14832738461)) (node (lf 3260721) (lf 1130514569895690302) (lf 3260721) (lf 3260721))) (node (node (lf 2617548835) (lf 7114014760) (lf 2617548835) (lf 2617548835)) (node (lf 125908377215173) (lf 8855419040162426601526) (lf 125908377215173) (lf 125908377215173)) (node (lf 16175128805) (lf 1130484879725854732) (lf 16175128805) (lf 16175128805)) (node (lf 3359083) (lf 8781623033578455236620) (lf 3359083) (lf 3359083)))) (node (node (node (lf 614411) (lf 126450682773515) (lf 614411) (lf 614411)) (node (lf 130304007577765) (lf 7527136367765052981292) (lf 130304007577765) (lf 130304007577765)) (node (lf 14966972619) (lf 8855337980866691924032) (lf 14966972619) (lf 14966972619)) (node (lf 9224480056518695862450) (lf 1130493676758532122) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3422773267) (lf 1080949679992504348) (lf 3422773267) (lf 3422773267)) (node (lf 3557187621) (lf 15032860724) (lf 3557187621) (lf 3557187621)) (node (lf 66526426882121) (lf 1080973869248757832) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195149) (lf 1103489671985922086) (lf 3195149) (lf 3195149))) (node (node (lf 120407060603027) (lf 1117015863360159772) (lf 120407060603027) (lf 120407060603027)) (node (lf 96114251527134608588390430) (lf 126458870415412) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1008928926708973726) (lf 1080983765792981082) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3195205) (lf 1103503968992739416) (lf 3195205) (lf 3195205))) (node (node (lf 55528357437477) (lf 954875276826345512) (lf 55528357437477) (lf 55528357437477)) (node (lf 15503909065) (lf 981890277923356730) (lf 15503909065) (lf 15503909065)) (node (lf 61030076604459) (lf 1130507969470382092) (lf 61030076604459) (lf 61030076604459)) (node (lf 3424627) (lf 7010501423015074758682) (lf 3424627) (lf 3424627)))))) (node (node (node (node (node (lf 286725) (lf 3408249) (lf 7969849208440028119066) (lf 286725)) (node (lf 125905692565667) (lf 1117004865827602472) (lf 125905692565667) (lf 125905692565667)) (node (lf 126458200129730) (lf 1080969471201902650) (lf 126458200129730) (lf 126458200129730)) (node (lf 1630361895557480490) (lf 1103503963892465676) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1155085) (lf 136347495383051) (lf 1155085) (lf 1155085)) (node (lf 1062946280693907596) (lf 8486367059599694495788) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5302231113) (lf 8412634137495366893632) (lf 5302231113) (lf 5302231113)) (node (lf 8523817079) (lf 1130500273828397082) (lf 8523817079) (lf 8523817079))) (node (node (lf 14161191059) (lf 7527091322972686172188) (lf 14161191059) (lf 14161191059)) (node (lf 34638307581975) (lf 136347495383092) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441764553) (lf 9150539935839179931724) (lf 119311441764553) (lf 119311441764553)) (node (lf 3162383) (lf 1103503965637296166) (lf 3162383) (lf 3162383))) (node (node (lf 981871590588432522) (lf 1080949679992946716) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 105565935550638) (lf 125351439925300) (lf 105565935550638) (lf 105565935550638)) (node (lf 123709958095064) (lf 1117019166458445926) (lf 123709958095064) (lf 123709958095064)) (node (lf 3490121) (lf 5460866824533992112136) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1597579) (lf 774704907143184412) (lf 828759099465662500) (lf 1597579)) (node (lf 88859811120682653817520134) (lf 125359358771240) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 119310502109321) (lf 1117004865827602490) (lf 119310502109321) (lf 119310502109321)) (node (lf 69826572574767) (lf 1103478675661520916) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7526974222789667537028) (lf 123159933182042) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12819243183) (lf 9150503889449974857772) (lf 12819243183) (lf 12819243183)) (node (lf 14295916691) (lf 8412697187890150195264) (lf 14295916691) (lf 14295916691)) (node (lf 2039929) (lf 137999849668640) (lf 2039929) (lf 2039929))) (node (node (lf 14295474325) (lf 1080949679992553500) (lf 14295474325) (lf 14295474325)) (node (lf 105015642742935) (lf 963880277192015924) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101272265) (lf 9150548947436481200212) (lf 15101272265) (lf 15101272265)) (node (lf 3162395) (lf 1130534359763107882) (lf 3162395) (lf 3162395))) (node (node (lf 120956816408716) (lf 94566456066088) (lf 120956816408716) (lf 120956816408716)) (node (lf 1597507) (lf 954863182198292534) (lf 1597507) (lf 1597507)) (node (lf 55531981545509) (lf 1103466580228128776) (lf 55531981545509) (lf 55531981545509)) (node (lf 3490133) (lf 972878683709308936) (lf 3490133) (lf 3490133)))) (node (node (node (lf 10000343173) (lf 94567328596012) (lf 855785095410728998) (lf 10000343173)) (node (lf 1400875) (lf 900814488306352172) (lf 1400875) (lf 1400875)) (node (lf 981897982156300426) (lf 1035947767908483130) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7584210993) (lf 134700240994326) (lf 7584210993) (lf 7584210993))) (node (node (lf 1302667) (lf 85769020833820) (lf 1302667) (lf 1302667)) (node (lf 62126769446953) (lf 1026915280154820652) (lf 62126769446953) (lf 62126769446953)) (node (lf 121510330785989) (lf 1116998269160849472) (lf 121510330785989) (lf 121510330785989)) (node (lf 1720444884563640414) (lf 134706147213344) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 118209782145171) (lf 8043681221830785957916) (lf 118209782145171) (lf 118209782145171)) (node (lf 3959840811) (lf 1117004865827602484) (lf 3959840811) (lf 3959840811)) (node (lf 9224362949183415074970) (lf 1080980467258097748) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3408169) (lf 138001864130628) (lf 3408169) (lf 3408169))) (node (node (lf 14966579355) (lf 100059450884136) (lf 14966579355) (lf 14966579355)) (node (lf 55531042054213) (lf 8043681236124437119030) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504007335) (lf 1103489669972656136) (lf 15504007335) (lf 15504007335)) (node (lf 3514795) (lf 8191020978444014092300) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9740205138888510980100) (lf 136347495333899) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26941055131685) (lf 900814488306401324) (lf 26941055131685) (lf 26941055131685)) (node (lf 1062970472097464460) (lf 131948912394298) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2007219) (lf 1103492969447112726) (lf 2007219) (lf 2007219))) (node (node (lf 270353) (lf 85765799706652) (lf 270353) (lf 270353)) (node (lf 1080969475564880016) (lf 123157516566580) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 16577667287) (lf 981894678385999944) (lf 16577667287) (lf 16577667287)) (node (lf 3482023) (lf 1103503965503078436) (lf 3482023) (lf 3482023))) (node (node (lf 118759605059720) (lf 8412679153700431380508) (lf 118759605059720) (lf 118759605059720)) (node (lf 35738356244535) (lf 1080981565829988404) (lf 35738356244535) (lf 35738356244535)) (node (lf 12913148743045081579550) (lf 123159932911706) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3522869) (lf 1130534361105285182) (lf 3522869) (lf 3522869))) (node (node (lf 11476967587) (lf 954868679756480552) (lf 11476967587) (lf 11476967587)) (node (lf 125908377182341) (lf 1117015865104990262) (lf 125908377182341) (lf 125908377182341)) (node (lf 16711999689) (lf 134699569905676) (lf 16711999689) (lf 16711999689)) (node (lf 3260783) (lf 7969759133148945661972) (lf 3260783) (lf 3260783))))) (node (node (node (node (lf 155659) (lf 3506553) (lf 972870983906312224) (lf 155659)) (node (lf 1026915284114751620) (lf 1035944469373550632) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5973286981) (lf 954873077803057210) (lf 5973286981) (lf 5973286981)) (node (lf 16175177901) (lf 1103464382010146836) (lf 16175177901) (lf 16175177901))) (node (node (lf 81000833945388945089052676) (lf 900825483422728203) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288719403) (lf 864785694911365164) (lf 3288719403) (lf 3288719403)) (node (lf 12396716463577138528272) (lf 7896161332227578953792) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 8523800679) (lf 1130507970409906202) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013756563) (lf 8486322014807327686684) (lf 12013756563) (lf 12013756563)) (node (lf 11437512780695877238806) (lf 954868679756480564) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 136904298930391) (lf 8855419052257054507084) (lf 136904298930391) (lf 136904298930391)) (node (lf 3293455) (lf 1103478677137915946) (lf 3293455) (lf 3293455))) (node (node (lf 2214830107) (lf 94561892663336) (lf 2214830107) (lf 2214830107)) (node (lf 105015575691422) (lf 126450951569460) (lf 105015575691422) (lf 105015575691422)) (node (lf 1859683) (lf 15033417834) (lf 1859683) (lf 1859683)) (node (lf 3260747) (lf 6272631650169745866760) (lf 3260747) (lf 3260747)))) (node (node (node (lf 873787397950750852) (lf 864776894657298439) (lf 972878685588357156) (lf 873787397950750852)) (node (lf 127005875298467) (lf 136354475212840) (lf 127005875298467) (lf 127005875298467)) (node (lf 50032947060803) (lf 1035944469373550650) (lf 50032947060803) (lf 50032947060803)) (node (lf 69826438291535) (lf 1103486372243030036) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 253969) (lf 136348770959466) (lf 253969) (lf 253969)) (node (lf 16040452267) (lf 8412670155297269645356) (lf 16040452267) (lf 16040452267)) (node (lf 14698569923) (lf 1026943873228505152) (lf 14698569923) (lf 14698569923)) (node (lf 25233924184) (lf 138000520839200) (lf 25233924184) (lf 25233924184))) (node (node (lf 1237015) (lf 7527136358968959959068) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925142) (lf 109958276907060) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1794139) (lf 123159530258516) (lf 1794139) (lf 1794139)) (node (lf 3326235) (lf 1130511270421233712) (lf 3326235) (lf 3326235))) (node (node (lf 2214846491) (lf 109955995041832) (lf 2214846491) (lf 2214846491)) (node (lf 14161584323) (lf 100062672142390) (lf 14161584323) (lf 14161584323)) (node (lf 1603336999258325028) (lf 1103472077786349576) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3490135) (lf 5534689831825006821388) (lf 3490135) (lf 3490135)))) (node (node (node (lf 11074117765) (lf 1116987274916986924) (lf 999900283486847014) (lf 11074117765)) (node (lf 58827831894059) (lf 981879282806980652) (lf 58827831894059) (lf 58827831894059)) (node (lf 5167996941) (lf 119855223881786) (lf 5167996941) (lf 5167996941)) (node (lf 132507124990128) (lf 1103473178237517846) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1695903) (lf 6715389547731715719196) (lf 1695903) (lf 1695903)) (node (lf 91882494649641645491191824) (lf 9150620983040286703660) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 9003002018649834406036) (lf 9150503904843137646664) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3162371) (lf 1103475378200330276) (lf 3162371) (lf 3162371))) (node (node (lf 14563860629) (lf 900805695837372444) (lf 14563860629) (lf 14563860629)) (node (lf 11584834533905444192282) (lf 123159530078260) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 14832853197) (lf 8855419057754612645974) (lf 14832853197) (lf 14832853197)) (node (lf 3244331) (lf 138003206307928) (lf 3244331) (lf 3244331))) (node (node (lf 999903581552459926) (lf 100064014286888) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 97926681115941660810297348) (lf 918834387998048310) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577781927) (lf 1103500665089097736) (lf 16577781927) (lf 16577781927)) (node (lf 3457381) (lf 7453232280287582666764) (lf 3457381) (lf 3457381)))) (node (node (node (lf 13490004101) (lf 100064886734902) (lf 13490004101) (lf 13490004101)) (node (lf 24741897609229) (lf 123156845510700) (lf 24741897609229) (lf 24741897609229)) (node (lf 647243) (lf 131949851967546) (lf 647243) (lf 647243)) (node (lf 2023603) (lf 1103503964563554326) (lf 2023603) (lf 2023603))) (node (node (lf 11879456905) (lf 954848888547082268) (lf 11879456905) (lf 11879456905)) (node (lf 3959857203) (lf 100064014286900) (lf 3959857203) (lf 3959857203)) (node (lf 16577716439) (lf 1080987069293920328) (lf 16577716439) (lf 16577716439)) (node (lf 3178761) (lf 1103475378334548006) (lf 3178761) (lf 3178761))) (node (node (lf 50031738724379) (lf 8855419025868775440412) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823350956087) (lf 1026940568519524404) (lf 69823350956087) (lf 69823350956087)) (node (lf 123710025195735) (lf 8486529214475047567450) (lf 123710025195735) (lf 123710025195735)) (node (lf 3391803) (lf 1103503967650562116) (lf 3391803) (lf 3391803))) (node (node (lf 12013854883) (lf 1080969471201902632) (lf 12013854883) (lf 12013854883)) (node (lf 8412670170696942895236) (lf 100064014712886) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16712081609) (lf 1103473177566429196) (lf 16712081609) (lf 16712081609)) (node (lf 3375473) (lf 6272631657866327261206) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 548899) (lf 3416479) (lf 1071975465952673824) (lf 548899)) (node (lf 1368103) (lf 1026938369496236072) (lf 1368103) (lf 1368103)) (node (lf 1477229061188648968) (lf 1026930672914726970) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 1957999) (lf 134700106776596) (lf 1957999) (lf 1957999))) (node (node (lf 95118293082253) (lf 105561572507659) (lf 95118293082253) (lf 95118293082253)) (node (lf 3154468903) (lf 1008916279237083180) (lf 3154468903) (lf 3154468903)) (node (lf 1728595) (lf 954868681233039424) (lf 1728595) (lf 1728595)) (node (lf 7986798647) (lf 1130514567479771162) (lf 7986798647) (lf 7986798647))) (node (node (lf 46732801187861) (lf 918820090991296540) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015777091751) (lf 1026926274868150324) (lf 105015777091751) (lf 105015777091751)) (node (lf 16711885015) (lf 1117015866581385292) (lf 16711885015) (lf 16711885015)) (node (lf 3227925) (lf 1130507971483648042) (lf 3227925) (lf 3227925))) (node (node (lf 2214830101) (lf 954857684640038952) (lf 2214830101) (lf 2214830101)) (node (lf 35738356162593) (lf 131948912394292) (lf 35738356162593) (lf 35738356162593)) (node (lf 7181492323) (lf 1117019159881777254) (lf 7181492323) (lf 7181492323)) (node (lf 3211601) (lf 828753600028393480) (lf 3211601) (lf 3211601)))) (node (node (node (lf 2483101701) (lf 1116978478823964700) (lf 8781505953182282924068) (lf 2483101701)) (node (lf 126456052433063) (lf 126450951569448) (lf 126456052433063) (lf 126456052433063)) (node (lf 58829979607107) (lf 116556688949306) (lf 58829979607107) (lf 58829979607107)) (node (lf 110621361574202983892762670) (lf 1130514567077117972) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 385055) (lf 864776894657396764) (lf 385055) (lf 385055)) (node (lf 8781505959783715651750) (lf 963864886713696300) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48933972369429) (lf 1117015865776078912) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056411) (lf 138001460477984) (lf 2056411) (lf 2056411))) (node (node (lf 10256777044239291965446) (lf 8412580074508629049372) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12953526455) (lf 954875276826345524) (lf 12953526455) (lf 12953526455)) (node (lf 1558297154224275482) (lf 8855464092651374805076) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3277089) (lf 1130522265537675312) (lf 3277089) (lf 3277089))) (node (node (lf 2080595991) (lf 119852807651368) (lf 2080595991) (lf 2080595991)) (node (lf 1859779) (lf 8043645207327418089526) (lf 1859779) (lf 1859779)) (node (lf 15369543845) (lf 1103475376321282056) (lf 15369543845) (lf 15369543845)) (node (lf 3342681) (lf 6124985642184786214924) (lf 3342681) (lf 3342681)))) (node (node (node (lf 13221798021) (lf 105557411659783) (lf 972878686393663536) (lf 13221798021)) (node (lf 90068884532267570048622602) (lf 94565113954348) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 112713566560397) (lf 131956428636218) (lf 112713566560397) (lf 112713566560397)) (node (lf 811091) (lf 1103478675795738646) (lf 811091) (lf 811091))) (node (node (lf 1140957193) (lf 7527046286976412385308) (lf 1140957193) (lf 1140957193)) (node (lf 132504104607919) (lf 9150666019036560490540) (lf 132504104607919) (lf 132504104607919)) (node (lf 1761367) (lf 9150539933640156676168) (lf 1761367) (lf 1761367)) (node (lf 3227907) (lf 134702523777060) (lf 3227907) (lf 3227907))) (node (node (lf 12416360585) (lf 8486421093999130017820) (lf 12416360585) (lf 12416360585)) (node (lf 483357) (lf 1080980466318344244) (lf 483357) (lf 483357)) (node (lf 15101304989) (lf 1080987070233444438) (lf 15101304989) (lf 15101304989)) (node (lf 3178801) (lf 138004682702958) (lf 3178801) (lf 3178801))) (node (node (lf 10625612834976808796176) (lf 119852807700520) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 125908377182403) (lf 1008926175512969270) (lf 125908377182403) (lf 125908377182403)) (node (lf 16577847527) (lf 1103512759717183496) (lf 16577847527) (lf 16577847527)) (node (lf 3424615) (lf 909828289194442764) (lf 3424615) (lf 3424615)))) (node (node (node (lf 106507) (lf 15032860683) (lf 106507) (lf 106507)) (node (lf 97318390292621) (lf 1080958476085575724) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731147) (lf 7896107289032050409536) (lf 7449731147) (lf 7449731147)) (node (lf 1859795) (lf 134700509429786) (lf 1859795) (lf 1859795))) (node (node (lf 1812111379) (lf 1026906483658752028) (lf 1812111379) (lf 1812111379)) (node (lf 12282388643) (lf 116553870164020) (lf 12282388643) (lf 12282388643)) (node (lf 1777753) (lf 1035937872572366920) (lf 1777753) (lf 1777753)) (node (lf 3293449) (lf 134702523793446) (lf 3293449) (lf 3293449))) (node (node (lf 85232590831888008332066826) (lf 1035951070067343388) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823216672799) (lf 1117012562409111604) (lf 69823216672799) (lf 69823216672799)) (node (lf 123710025162911) (lf 1035947769519194202) (lf 123710025162911) (lf 123710025162911)) (node (lf 3350935) (lf 1130522267282505802) (lf 3350935) (lf 3350935))) (node (node (lf 8338730055520019054755) (lf 981894675969933352) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14430052547) (lf 918839882200645690) (lf 14430052547) (lf 14430052547)) (node (lf 136355549855944) (lf 1130500272888872972) (lf 136355549855944) (lf 136355549855944)) (node (lf 3482023) (lf 882806692101259286) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1335429) (lf 3441023) (lf 7969741127546529169444) (lf 1335429)) (node (lf 56628540153895) (lf 123159932780584) (lf 56628540153895) (lf 56628540153895)) (node (lf 1777865) (lf 109959619084346) (lf 1777865) (lf 1777865)) (node (lf 62129856929839) (lf 1103473178103300116) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 112710479093893) (lf 123158724673547) (lf 112710479093893) (lf 112710479093893)) (node (lf 7449468967) (lf 7896125292435443646508) (lf 7449468967) (lf 7449468967)) (node (lf 6107586579) (lf 8412679173491640680512) (lf 6107586579) (lf 6107586579)) (node (lf 16712130743) (lf 1130534358689366042) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537312403) (lf 123155771768860) (lf 10537312403) (lf 10537312403)) (node (lf 135802102669463) (lf 1116998268757737524) (lf 135802102669463) (lf 135802102669463)) (node (lf 136903762026697) (lf 1080976068272013388) (lf 136903762026697) (lf 136903762026697)) (node (lf 3227927) (lf 1130514568553513002) (lf 3227927) (lf 3227927))) (node (node (lf 121506572230797) (lf 1026915279751708712) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115624272048) (lf 131949851967540) (lf 106115624272048) (lf 106115624272048)) (node (lf 15504007363) (lf 1103463281693196296) (lf 15504007363) (lf 15504007363)) (node (lf 3342673) (lf 8781415865796572561416) (lf 3342673) (lf 3342673)))) (node (node (node (lf 4630618117) (lf 100059182333963) (lf 7453250308979743342630) (lf 4630618117)) (node (lf 26940786647049) (lf 131949851967528) (lf 26940786647049) (lf 26940786647049)) (node (lf 99740291233317385788735498) (lf 117654858416186) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131957436039342) (lf 1103512760522489876) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1187979) (lf 963856087935942684) (lf 1187979) (lf 1187979)) (node (lf 62126769446959) (lf 981879285223211052) (lf 62126769446959) (lf 62126769446959)) (node (lf 1531272257522515988) (lf 8855473088855513284672) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2007261) (lf 138002265882656) (lf 2007261) (lf 2007261))) (node (node (lf 14429642899) (lf 9150449837458353291292) (lf 14429642899) (lf 14429642899)) (node (lf 136352328261814) (lf 1026932871938015284) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610245001371) (lf 8855473099850629562452) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211559) (lf 1130534360165761072) (lf 3211559) (lf 3211559))) (node (node (lf 6375596055) (lf 7113965608) (lf 6375596055) (lf 6375596055)) (node (lf 55530505150531) (lf 8855301946572114755638) (lf 55530505150531) (lf 55530505150531)) (node (lf 13208400242012121219110) (lf 134702523547656) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3162463) (lf 7010429357724455305228) (lf 3162463) (lf 3162463)))) (node (node (node (lf 319495) (lf 15033524276) (lf 1071967774337515594) (lf 319495)) (node (lf 95669055742090) (lf 819749694074175532) (lf 95669055742090) (lf 95669055742090)) (node (lf 130305886822541) (lf 1117018059967332410) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023669) (lf 1103486372377247766) (lf 2023669) (lf 2023669))) (node (node (lf 2214731785) (lf 8412490002516081475612) (lf 2214731785) (lf 2214731785)) (node (lf 132504104607889) (lf 864791188308672564) (lf 132504104607889) (lf 132504104607889)) (node (lf 14564384979) (lf 8412697192288196706376) (lf 14564384979) (lf 14564384979)) (node (lf 3318163) (lf 1103489671851704356) (lf 3318163) (lf 3318163))) (node (node (lf 101165137297544) (lf 954848890023739420) (lf 101165137297544) (lf 101165137297544)) (node (lf 434221) (lf 123159664312372) (lf 434221) (lf 434221)) (node (lf 1826911) (lf 9150611998930776129622) (lf 1826911) (lf 1826911)) (node (lf 3309873) (lf 1103500668712976446) (lf 3309873) (lf 3309873))) (node (node (lf 2885984291) (lf 131948912001064) (lf 2885984291) (lf 2885984291)) (node (lf 117111478853765) (lf 981884782781349942) (lf 117111478853765) (lf 117111478853765)) (node (lf 16711999717) (lf 1103464381473275916) (lf 16711999717) (lf 16711999717)) (node (lf 3391851) (lf 6272631656766815633428) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1155211) (lf 7114014727) (lf 1155211) (lf 1155211)) (node (lf 130304007577741) (lf 7822284272944942678060) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040714443) (lf 900825487046672448) (lf 16040714443) (lf 16040714443)) (node (lf 2040053) (lf 1103473178505953306) (lf 2040053) (lf 2040053))) (node (node (lf 5570256915) (lf 1116978477548339228) (lf 5570256915) (lf 5570256915)) (node (lf 3557072917) (lf 125351036928052) (lf 3557072917) (lf 3557072917)) (node (lf 66526426865737) (lf 109959619362888) (lf 66526426865737) (lf 66526426865737)) (node (lf 3244301) (lf 1103492970520854566) (lf 3244301) (lf 3244301))) (node (node (lf 711654513434574986) (lf 123155772325916) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 96114251522628260181950494) (lf 15033253940) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1008928926708908190) (lf 1117012562812010586) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3227973) (lf 1130525566756962392) (lf 3227973) (lf 3227973))) (node (node (lf 55528894308389) (lf 963882476215304232) (lf 55528894308389) (lf 55528894308389)) (node (lf 15503909059) (lf 123158187737146) (lf 15503909059) (lf 15503909059)) (node (lf 58830516477995) (lf 1103489670241091596) (lf 58830516477995) (lf 58830516477995)) (node (lf 3473779) (lf 7969732114849716273178) (lf 3473779) (lf 3473779)))))))
set_option maxRecDepth 524288 in
private def p43546 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8f4072912b00be074c39887350e6e1b4436c86dd0e0e1bcc3ae80bd00da1224168513f818603248978f2704a20a9c79f82671dda09ac706804f014a0ac478681e1051a03341818319227e39d28a2c05f04461cf436886ef01c244ac8a1800500c944fe027820b0052442474f81b701f244fc8a181571bb1450e02f823d0262088c8a0c7210fd21d0a89fc6bb0349446e0988065109b1c6c41ec8130ddd1c563998347902a1c52128c84d1eae0e6c79f883d04a20d1c1068eed04723c3488d8317071d213641e911b071520f641e884ca23709441a382b1054e3c3479f8239041a3bb2426c6b7109a212c896912f1e4e03040e681c9038a3e1473a8e9f01f2446c1c4513d90361fe289dc39b1ead44be041912e957b03cc07c8abca137021484d51358dbe1d1241ec6b71079094635b899b04a220f60e681c51f0a3a7c366c533071109464d1898f107a44bc793824f04a20d1c86d8593107220ec35b899b134e44b41b29135070e0e2c18182b1054e3c3479f82230e821b6438586cd017a44e60728ec88d9b1b9421a86cd0c0244de40e87df902e1f7a89acf570722268c4c7883d225e3c9c1278839107644b41cd911d1e7d44ce0a683a4a2631d1405e86df0e1d449635b9124a25f0ab412f512da2563b22106c20d003e0852895c1ad0d6e06bc0d88e9f1cea44a60409124a24f078411150fba1f639d2892c109030d448e1659121817a1d5c88fc8130e0d447635b80e905961d5c3688707017a11bc1c4511b9d3e3b2456786e500f21adc2998abb14da093c0bb872915b31b543848ad781ce02f2567c189031606347208e0d10a3013405246e58d6e11d41c4d0b11ef50d1e1c486e5156e0d9456782b1054e3c3479f8347134a41d44d34347847a37647ab8ad900e605744288346959f1b941c3838f039a07240e28f85159e376456b8f5707363cfc11e823f1e1a1fd47764ad78d6e19cc33489a7133615844cc899d15a7144427a4acf9eae3b2474f86bb02ba055c2c38e41034a062c46e4ab781822a6e061838e95330ac43fac1e504610e261c486e58dca2a643598f568fdf079411946ed90421924373c6e70fe91b9654d8adb15a60d9437685dd159e165c34785bd0fae1b9440f86c88ddb269456d86bb06ca2b5c55b86490fde1bb440c86cd158644462af8588956f0b1c54683371ead2a6e54c84f706ca441454d868b22222ada88bc07302ba445606080c301de444e1d2838aa22314445624ad98d7219c43308049009616e254dc365153213dc8828ad50d52201437687d315362b642ee911315a12a6e54c84f70d52202437287f3100a1bb41b2910522222a6c324848b1552445456889a7222e376411e85d11e19445e35b90b1222d446618b83a4a22f1aec35c846108ce0f9437151158fa62b54889c5970b79444656a84f7085617ac2f08dd915b22b444d386890b2e1aa440288090dda1b943e987f30b7e08f432451058d0e43843644a99a20a444454c8ad2a22319a4330833b0d69443e1d59100a2170084016820a9533441456d8a9915ae1774567868f0b2e442c40f86e50fae16f2885cadb06ca1b2254cd10506ca0d1c54c4abda2123a7a54cca991f061ae435b840f082a122c7b98dd9154e2b0c858804b212e1b8e0758072868f1adc88585ed0bc22ac45698adb157a29e4567849b0d1e165c364881d0dc61f7c3fd8603068e1972886c0ef05c9442e35d86730cc20f7426651098d6e441e0408186a20b0d94428d07515aa214454d85e115a2165c34486ab2207201437687d30b79214635b8abf14f621447c186bb0ce6198427e84ff156e2acc26790cd02420614471816f1d3d41d63439074a20319cc3348405080e43fe24084f4a1fb0c5c7ab50fb86323d5a87cc6870d550e261c3833d1ead0e1e1c480cd070d43de40c86ed100a1aaa87ac2b50c86033c1c550f38d4a0cdc0a282f7065d43c634183d90ab21332375c6eb0ed943be0f781f10cf943062ae90c0a1db1e9c35686e98dd2203a875d0d521c3438440c50e9828a0cc2873c09908d5439634386caa1c7201c3b0c8170ec1438637688050d59437e34a84daa1bb1a7c33f83390d69436e538835314a5436634386aca1af07ac01750d58d261b2a869c81b0ed1434609381a4a19f127429b50cd8d061284285855b024e133a865c35914a5432624d84bea18f237c1b08a528ffb1ff432e50c58aae069a3d4c81b0f51430e16f82d701a5430604c81a684b70ab412d50bf8556097285ec5590c220f8423050bb89f242e624c84bca16f007401583eaa16b13c42758112a1670ecc84350b1810a11ec1d98448a15f0b34856c73d10261d5a855c4050d42100a854c7e90e41429e23d90a5880a428e2e285cd0cf94286065802e83d707a40f5867ca13f11ec201509d810a375484dc47d0891426624280d2a12f155423350958cd619dc27a509388de12423dfc8130f7d42462aa846aa11f17e42f9869b0d6942360778072a11710a4039508990261e52843c08508f6110a842c66909ea30fa841c6bb0b1915f66e685331ba915ee2be80cf0af542062ae86c2a0ff0abc12f507d8d5616ac83dc8070f97205c3e550798aaa1b0a83bc4330a7141d635586c9100a41ce40d8818a0e334c427d8d56a0df1a34356506d927a0d5c603506b894a129c01750698c3a187c05e5067893a14d2832c48b1a2d) (q (ReplayFast.packedGroup 6 0x4636032911f817a447c377518584a20ac403f9183001a212c0e481cd035a099c51b80e9053601ec8c287570da21c1c8c4ce5d1ea6017423c80bca30b0a6c32382cca2c30ac451bc3170461212e1588231062e3c52006c6b9056201fc8c1828504a21aec35b801f005200b48a3884b2312030406781ad039a02a40528449034a112c0c4800d039228da006c029228e076c35c82b123060a1403d829b230a0174006918d1d0e3cec79980f908f214cc2fe843d22c205da8c7c7e90e59463611f826723163d2c0ab8dcca3170a6c03d86b708ee17f455d82550e9a1b5438480bd01ca39e42998ec4801b3b5473e8ea31dd23b8c07c80e5001946261589119871644641c751879e5208fc6e051858d720ac48c18285157a0e3c18b83271cb92af60149147005a1adc06781cd0392112472c8e4d1c8a39a473882670bfa14cc55d4a37957a3952425c6b9056201fc8c1828504a2212c18b822f134228dc8b38f14a30303048894a378d7228dc51e86210c9e28e28b3c24d13c218a44ed49a19346269c31489a0909700a48a3802d003e1ae4158807f23060a1435b8387156e0e3c1c880a9014a033c0d681cd0392112c0c4844922ce396472a8e491ce239347228e69052a01ec07284790a66099c4259122a2cf1ae4142805d157a459c14d807b1e663b8c75f8f7904ce039423c9122a2cf17f44d1835513b92af67558f111d0a3c8c78f80e5052a01e407c800d88f214cc00642518d7209448b3807f157a43f41589181050a460e0f68262a30343f48bc8f56a2ff0e440e9517d83fe354a8bcc39b22d30c5c1c350fd957a3bb48b391691e1a43f411d8dd922ef0114896c42300e543f689690fca2770c0c1c8917ca1fb2af47768f0d03ba017c8b3807f22d2094487e8f3f054e09dc793807b052e45dc89d838f0606088c3a088030e16034c23680bca27709448b382771e4e0a5c03d805f039a3e1437280bd0e161b643a09127060644ea8bbc0e71d9144ee89d8386a2731d0c36ec6dd0e4204c287ecabd1dda3c340ee916700fe094413286b905720a1415682630052451c74f807921fa44e487d50fd855a459c03f916908da1b9406981cd1f0943ee148805f017a448c38583910db20e1c3a0830304452af68b3825104ca09e413d8f271e7e01ec1478abd035a07340e481c51f0a39d474f8ec90dca017407280bd0e161b643a090fd1e1a43ec891912722570e441818386a1f7039411e8dd91eae45dc8a74abda2ce094413d8f3f04f23c9c147807b04ca2af40c491571d3e45fc87d82b1071e0e2c19383911cea01740db911ca1f73b248b3825104f63cfc8bc8dd904f23c9c786805f22fe0a3c03d8265225643ec1c38391223920f641e873ca2f32af40c4915722f23a7a8bfcabd0312455c74f916704a209ec79f90fd1e1a08f46ec91799eae45de0ab8ec90316390287ec2b103ca43f41185145836e04c255ecec922ce094413d8f3f225603948bb82b11e1a017c8a283031eae0c6473a8abd22f145168bb82b11e1a45146ec805f01a2459c128827b1e7e039489582791e4e0a3c03d86b7070e454c1c8815103a639d43988abd0da21c1c38d80bd02661b9426b85831f0945168b3825104f23c9c8bb82b11e1a09ec79f828f00f643ec1c38391091143ee8b3825104f63cfc11e82791e4e07841478303228a43ea8bec2cb215a088a8bdc8130e7945de8b3825104f60e3c1c59171866e0e928b3d167018e45da8b3ce0d04a245bc76480d9054e01dc8b88f2722ce45dc0e681c9038a3e1473a8e9f031a03e402e86e52256453c05e82971e1a08c41819179826245368a6871aa2ef09448b782a722ed459e128916f054e459c8bbd13b0715459e70682511d9200a48a38e9f031a45c479386b905120794786829700be00b406c912b00ee1adc06781cd039211247c28e751ef61b9407c853322cd45d640a8728a2e33834128916f1d92036489582a700ee099435b827504c63bb4014802d007a451c74f818d011a1bec368872722e20e2c06781cd039211247c28e751ef645ce07c853302ed45c6128913b22df1ae4143828b01060ab48b5516984a21ae405f80c101860e2c16c9169050e45b6145916b83ce098a8b4c2510182030c1c582d91e7e0e4455b80c5017e099435b809b01d6111c76483a51bb23dec895831700b601f47868291047a44728b3c17722cb02f48b1c7290f1f2054384400d82ee1ca439686d50dba1c243c780bd001a10e2128c2511ead458639687e90f1d092607c805d00f6453c05e824922bf05d48a68726906b1aec03f8081034e20d4126882ca2bb0e2c069839108da456e0e980bd22b3447c39851578d6e45560408182959f2b3c0c6807f1c19454e1c3913f871e0a9c1d24251a27e094479f839b0716452e06082e0a2871b44377806484a344bc793825104ce3bb41358e0d009e01fc147913f0d6e3b2489591491bb2452c0c480a501822adc0c1830306320c5c74f8e751e1a03e40f09142a297016c072912b051e01ec8a581cd1f0a1b948a8c0bd229f1c1c8a6c6d10e6207528a5c28f00f60e3c1c58317072212247865149809e01fc35d80eb041602940148157034a451e0e29108a27f09448978f2700f61aec06180c9019a0a3415882a71e1a3cfc133826b1dda383402780a5031244fc1c383911d9212246ec820b02ae00a488481a48913) (ReplayFast.packedGroup 6 0xa400e802b01e6040c3a7820f213a368440185b71b9a1b5c6e483a90082006236ec6d5035a0944148821700be44bc35b88390bfa20ec4d091090052007410591f70db926868ed8e45035e392241dc251225e1b5441c85fd035a1adc18c89f1071e03448e881bb035e46947624839835a3aac0d781b11d0a27c472a46dd9342269c2dd861b216242ba36ac83b047a094489780e90dba36e423986d48dbb20ec11c80e9107247fc12891e10522017c89781571cca3b447268e1d00f6078407a86dd0c5d39968978e6500f601dc8a48df29ccb03a441c825123c20a4402f912f1cca39548c481310e421fa438680bd08ee1b62732c04902ba198435d867302ae133c87d80e9107247fc12891e10522017c35b81e12292085410581ab004a00a40c2862f0fd21c848ee8e6d1c2216dc73284bb1bc2065446c51dd826203e407a8e148c5f017c3868743017a18bc11550fb907608e4074823d10720ae412891e100be44bc35d86b71c923aac6d691f31d4601ec0ab8e1901ea04c438d91490416204c6f481ab004a00a437d803b030a02340c88e78907747fc128829100be1adc4d1883b0c3618b485891d523ba03949004839a3fe094414886b706060e1c1c890fb134620ec41c91dd01ca42c4900c5fd1d7d43ee181838707220a4402f912f047208f410c9201240636e4768914921f637ca901c29100be01ec901861b0c4a481e12a9205817a1e3c3a6520380f60a4402f875f059e18b43ab82550e97204c3a5520181b6466c0728de922923a8a8ffca7b22cf0d4c52e50fb80ee2af236ac05f04a20a5403d80bd0e121b543a681e104aa17f48ec46d98d6e42c478f46d180be0a5405e870b0db21d0438386d10eae07848d9912721f616ec1819167070e28f41c8862105a147f604182ad04be098c13281db21f547ee4018740a3f304c472a51f7847208f46d851f584e209ac76851f38d7600740228049008e451c8b78de9034e3a8c70c8e79032209c411c88b0a3c3072418c8387071e0e4415691e102a2466a8f0c9f1158e47847558151029a36e471281d9235647c639a91ef90061bca8f0c151029a478436886ef0e6207646d691ab1c31478602f82950e0e1cf405e847723b208f48d9862b0c5e28f28ecc6b7216237328d5c05f047a476203ac251052a003423991ed00ea46ac0e489f106323a041c38ea7072206bc0a8814d1b6a388402d818b22b546ae006807523da39448f081b11d4d01d603a807900f63a0477881c5235547b60728ea6a3c30034728805d04a211cc14a80bd0e0e1c2c36886d90e621c7c75391e100ba04c41818387072207628f5c18903a547a68588f00a3cf017405e91990271478607980f923c1479607480bca3c70eb423551e1a28e3a028efc0cf071d466e07280e11b5932f665e919b0c42330a8eed12f01ca3aaa8edc1b1036e39e28ecc03500c9475e40a86fca3ab448416651d38606449a8e8c6b72321473e8d78e08a27b197489e87c8a39b013c05251bda37a47028e5c07b00be07848d982550e7e472640a874ca32f465c3a051c780be46ca8d7c481235d42be7808dcd2366038485751c5835e063405e808f23871c1c40986faa38301fc02280a4a37f186c4c251bd8d7646ee0a581a4a3731aec022804703511b8605e86e10e2146de38580bca36b076c13151b383c208928d8c6750cd20cc41d28386a35f1adc8d251ad80f201ec7438f112357442415691a98052098a8d3c2ad04c544960d781b11d0e449472c51a589e2160a8d1c6b708ee28de8588f3293e30204892400d801a45bc897825113e228dc78a51a18e3e04c28c4c0f301f2451c7424a3784a200344f882b100f628dc1d2838707160c0c19381ad039a07148c45191a1623a5a8c5c0f92329461e51c824d13bd3ca6032800502612af60748473230d1d7e3af80bc9073268c4d388390c5a448a51bc251001a3ca44f8d16f225e0ac435d86b7062e0e3c11880c7019e06b40e681c5005a076c0f281a7089227c451b8eaf1d0e37dc76a8f111e763ccc0c6853304de236a51bc05d158e28dc55e918b04ce09ac6f64abd852a3afc7018e971ef203940c68479232528de35d81a70d6e37cc7688e851d563c7c7918271031a14cc46d49f18392031c8978abd1ca90036158800d03ca28dc1588251232206b40e681c9038a0e941c3830313e1467e8cc80bca32b465405e519d90061c7a8cdccc5198218a465f49f180fe460c56391891e5127be4f689f10c3627ba8c4c2951cba3acc745805d01f20394098918923331c7c8cbc8030e15465636e870ca3230ac48895187817a191c3afc70f059e1b7e36f875ea30b461474e81bf1c8946160db81bb1ce144662fe8e68958f01e403d8e84801b0ac4006911890973a1c0db8e588493204c38d400d801a1ae4158807f23060a1412886bb0ce2198406081ad039a07240e2884b00f60a6c8c89185046208cc18b9187008a01cc05480a50312069408f802f07a216e42f28e8b158e099c1248ac981ce3aba563cac703fe297452b861b14b109261338eaf1cb23cec23c8248958f2b1c566861b1591464676a8e4d1cfa3a8c77480e508f2464c03f8189031602940268e1ca30b0944158807f23060034425829b00f607240e681ad01821ae414291851d5e396479d8479232236f402280a50312039c8c9c05d22a1464602e803701be))) (q (ReplayFast.packedGroup 6 0x3aee03f80ed04f64732370c6e10f3d39b60f682ab04c530fe4f880cf038e18fc73886c51ce92b4e15282308e931fdc3a447b9803a01143d1c1ab03091dbe3f4870c8ed313646aa42158ed21dbc3b4821506e648d23b4c215177a488c1b287a30ed239143dc8819829a0e823dcc7691c2a315435d86610ce61ee4618851d099d1ee635d81a5124a045c58147698f46220c6358215177a488c1b286b713e21da44928183030a033406080cf038e00740818e710746392470886c5032a39d46f0863f05b602923b4c6bb0ed2040c88481c70b1231523b4c9f10f4608545de922306ca489435d8769245a2c0c1d181ab0f7213dc75d47b99cda05746d2823b1c9a09ec1af8a748ed32c0c3d18baf18d61a4c10a8bbd24460bb4187922d0ed20cf440d8c69100a206435647a3975e31ac34986b7189208545de922306ca19cc09783070f460e8419e8b0318d2454c8428c3f1862126c40c86ad100e205c3dc8ad30a6d30fe63586b718921aec3308673099e433427b8c3f0d5a12742b088070eda14da842c8830d6e31246358673124a060c0c280cd038e00a41188e211e12045c2b08c31187e142c8425153842a2ef491183650f46220c5d783a316060c1c91286bb0cc219cc7408e15034a0a941a78925046239f48c48117003e07fc0768c3118ba029c1f084d28f4708545de922306ca1e8c6349125867a0e823d1cbaf18d61a4c3d1881989ee1aec75d47a3822a1adc62486ad100e205c3d18819219230c240cc12716060d8449246e98dd21e9a1a7c2a50fe908561a78215245e1aec40c8ebb8b1a315240ccf43025e31542948819067d2af611c8edc842b2af41a78b03070e489444182151d7627c440cc6b7189231ac339833d103231a275dc6bb0cc219cc70a81a5124a045c61884cf0a3a315210ac6b90dba3a2c68f8e871d7639f40fd8239042a3a0414282b123053aee36e8d1f1d0e2a64740823d02ae36a270ec6bb019a030491b82e09a3f0e6c1c34819a1f2201440d881921ca2b4e2af8561187e42142888c54869f0d3c3b7c35315d90d3e1a8876f069e3d0c55ed153038a3a2a1a7c34f246a0d4491286bb0d6e48ec55b839b15a60e3c06480d1051a0ab415882b52466094410c8e1d13e21b748a381830052007401580f30356082c10884490146099455e86b91d5e3afc2db8ebb0c9e191c2268d1e957b48cc02f8251157a44948cd823d1b7236940d89202a24b46b48928f11234636f412a80df24092af6919805f04a21adc0ae8abd1cb246b48928f111e6e09543a788030e3e04cc26b84d90b063cea55ec6bb0d6e039455e81b1036a39c42c6857e957b017c9018f1f00fa2af270ec2510d7639e47438e8501ca08f46d48e1d0092480c0ab826504d606940528de495a748ec91a81c50392073474e86b70cd219cc569523b869e48d435b86690ce648bc747812f24723cac91d81c71ec62b4e1a98b730ac22d945698b7ea477020435b818703061aec014801d020648dc105523985720e8a91bc27b035548ce03a8ef4904b174411b476f86a62c6a3b6c8170f710d3e1a99235246e2e641a786b716e61a4c35d876d0ef22094365855f0ac22d945bf850f0b0d0d3e178923910361f2435b8b730d26489435c830d061604bc10f8b8f0bbe179c5c38b2f2466435440e88170ede1ee41a7835506ae091c29b8a5711f60a2432b80a30b520f145a152338d6e2dcc3348673246548e635b8b730d2619a4339876910320c34365812f2467157c2b08b6524662dfa91bc6930d760d4c355880510362064872855f0b122dfa91ac353173548ce28784f49013202c40452318e1e02f2917ce8f13e23982916ce5d245727c47455229902e1e8a913c5110b0d48964ee8353137d487e1318f16977b0e445de921f18d5488e5de8c04a4433a0474786750cd2391419a8307177a2eba5f7c39b1d152ef65de836706e6330a5decbef06d62ef290fc36f175d48767ae84771ecd48660409218a43707141c7521984c2097c01480cd2211485e0ed826093e3070c4f8521381021adc909521581021adc01980351bfa38c4909c103033a0612889c81b1032439236ad1130da9484674285fd1d2d444e15c9113001a085477c8239047a3b646e09115241b01248965113842a0ae415a920d222515f62be8da8a41f05c42b28e9ca41b0ad410a82b9019e072432185d92361482e14782911de1482623a91e8a403072418c838ea3ff08fc76651db81d6470236ec103228d1b564c783531315085615c86d500ea0ad435d86dd019e07140e6864323b606940ad81250b0e26740ab82b900ea0ad436e80cf0c86085411f85cb1b69085615a86dd019e18fc32191ff1d9a177410a51ff856a1b7406791f38b96190a8edd1db119a47861a988d0a3b7033c06080c723b621448f091f3031a172c75351f38b963a028f0c5cb1be1214606080c710a1476e35d86b70d72462405280ab004201442248460a31346248ed8ddd031637928edc195031a38528c4ce191cf206446f4514986ae29ea87dc33d06760e1a36ac6d5056a1b7415a80cf215f172432146dd871e0cdc1c546d58daa1b7470e81ad0d6e27c441d8251225e20e42fe90b11ccb3afc0d88e689c3b05444d0483b94ea0d4c52b46dd8daa02cc0d6829100be44bc35b86dd1576268c53a8ad5047a47dc0b885651b7236a40f0910904aa) (q (ReplayFast.packedGroup 6 0x3cc0c2818903a94a3e35d928f24c24af4791528f8d763ba432592bb1dd937b611d80e3253e27c40e286750cd2085c19a81c7035a033c06680c700b60e44954829d25664ae47688ee924324a0413182db1bda076c31f8077251e3bb4362837ca573071c35d92611e464ae495ec64b1e4e4aee2c486c517d14ae693081ad019e030406682e50c7e09ec7938df308f21b1403b80bd06fa1c3495bc7e90ee54ad675592611d454ace14e929f02d648f40e381ad019e033402d92990fd21c8439b877306fa4a8476292ad8d8a49ec76452a1835a031c02d86b725414aa694f816b247a071c0e281ad019e0334063805b0d6e3adc76e80df24c23c5c94c87e90e421cdc950c13103a603cc950529f82d648f40e381c5035a033c066805b0d6e4aa4183929f1d6e3d8c11e823b0436037c7958edd24c23c5c03d92ab07224ab431f8f67256317f4957d0b11eb94ab63258f6708f2456605e915903b14aae9308f17019e030406680c70d761adc35c82e72442192c7b385fd1eba478e22391e308914aa60b5923d038a27c402d8e491cc2037c14e92a9074645fc11e8397187e21cc1b98896987f27c472481c51cc20e5c0e38e71254a06b406680bd22461c1c132881324321d5c72a82d1049a191461f8c0aa55327c470e8de10066071c73892a5038a398414e8e4901be06b402d80cd254e02f438488150da61c1c40987310dde1bec0b5923d0182031c35b8065043210c40c2818903a602341c88e1184ca0b82218c9f11c92033c06386b7005603cc0818449003238447348431032a023a70ec9f1038e39c495281c51cc20a7472480df035a016c06692a7017a1c1c40987310dde484c708803500ca08ec7268e1d1d754a9e03d80771caa4a046f052a58d6e11d4951d0b11cd14a7e0e280cd018e016c35b8307242a3adc06f80650dde1bc440988150e0e1bf494f80b505220a5c7958f1724324a0413182651bfa00a404692a18312061294fc1c51d6e037c0e38f63035a016c35b90b11eba01f423a80bca53b11c405e517f9e560c1c72c4e1d831227c40d68e4d1c9245fc70e529b835a030406686b905123a8c8bf82e0a5330a5c0f0807b0e1a1d0c05e822b0b7618ac32186e51f094a5e153921aa52b03e40db807b069a0c1c0ba9259233a1caa949cbbd18091e3e00c80bd0f1e1b4a3a9c7c30ea545ae325863a9dab3b54788808322d54a4618c8d1ea51f1dc43ba88030f861d04387822b017a16ec23c86e50552190a945d28b1d3d49860f39260a51b1124771528b869a3c9a944c4491e651dfe401877ea50f079c1435285851a03b49408ef105320a6c77d8f0d07364a0e32582e6a50301fc13b825ea4ff11b42398f0d24fb0aa493dc64b0c7d49e61a98914a4ef470c05e5275809e09e40f3820aa4e72054938c7090179458e1a680bd22c605d2844c0bd21121232937c0bd092642268448706a4db037c753526b81ee03d474089f11ca1477635b91dd026202040798184a4d33c441a68f2aa4cf020c736526581da0b82931c189031a3aec6fd5261810609d4130525fa3e2074a8b0c1e522c1497602d80d7011a019c92dd1ef0dfd496607c8130a4af0d341295255966a0d4c60f5253989e0d4c5bc5251838a493e153838aa49b126c25e524b80f6094a3b7c76f0179060e04086bb0d6e0a9417080c101da060c924d109020606aa3d1c0810d761adc00e8053009e1e8a91fc2c10586330291ec1d1042a018491e9183066e48fc581524786aa2c0a922c35314e9490e35c828b051249061518262a47f0d4458d523d842a07440309183066e480e1a98359180947361a88cc2a30727c433a866902be1b741974e9b80b6037c0d881d3026232868ce87348ed31fa43a841d183a238543b491cd1b511da6912821503a238543b48e9b1cf23a1c11e8e8b1d020cdc0ad814d062e39147479203072e328274dce870606135c0a28e451342017409b871b10261bbc8e68da9047e08f47458e7d1d02056c02981e51d3608448c185b700723a4a8e6c1571d15206635d86b723991da63b48bef0ed2085433a866910320cdc197523b85b6082a40cc76903a2206470a52358f3e1ddc38247698ed2074470a815b1d151da691a8e9b0d7619a433982a7071607240e68e451d3a13d42c38768a46b48d474752378ea61f0c38152358d76163462a8d8f06d632ca916ce7d244303b413d82e0a4073a6c35d86b709ae136474e91cd8b1a15ea8c1c0e1082a019a0e8ce8b042a39e40e881b313420c6474741d183a23a1c35d8115034a3a2c10a8337235a462475d8e7d01da01fc18192031d1e488418d82a51c8a460c170805d23ba3a1456382650e420a640ef87e92399488610a8e8b066e48947409221047605446d4520383a23a1c35d8115034a3a2c10a8337235a462475d8e7d01da0c0c18b8319054e3a0472282e100be07748ee826504ee1c847428ac70fd20a5c8e6c75104a946b649d83511249074635d8115034a07448a9c8fb192f0d4c49241d19cf2039435d8115034a08547458337060648943308673231201fc8a984cf192e0e5c16381d11d1e0c5c18c8e811c8a058402f91dd008a03ac38d8073014e204c206844b0f2a125264bcc971635454e08a8e7901ca08547458303244a05540ae8e45134236a402e91dd047a1c6c7408813062e1cc47479085872e076264bc117192d) (ReplayFast.packedGroup 6 0x1c843f487510e861c3403c80df019e030406681e1052e02f411585bb05c2190c132825504a64a64315834d039a3d9a6f6c0df035a0304066805b1bda01e492c871b0e42204c3f486ef0e1a1d0c3a891a1047a08ec37e928105c20b9c91082651da2078414b864b04aa02f4115862b1dd91bf60d680cf019a3b540f08297017a08ac8d185bb0c863cfa1b4c39108621aec0d383691bda01e435d8431034e016c0d68ded24b21c6c40986ef0e421fa43a191a1047608f438f88030e5603e40c480cd0dfa05dc0ba853323d23b5479d8247039a49a28f4c0cd250248847748ed1039a4a5476e51a181be06b406780cd00b6446c0328291052e0a7c00380371daa089c94085bb0c863c9a6f6c0df086206b40668ded22360a4414b8e8725023a126f6c431019a08f411d91a08dfb10c40d6805b0d6e1bf43f4872124b2464237ec0df0dea1bf46f651a1a45a3a1a37ec7430d7610c40d386b7216200dc00380cd1dc6468411e86fca343037c0d680cf019a016c88d8227053a0a7c2dd8f5d0c8643f26f6c6bb0862069c066805b00ca08f411d8e1d1dc61bf69108f3286d310c40c480df025e06b402d86b71d0201e407c92590e421c7c3f488030e1a1cac0ba817723d201e40d686750cd214cc78481cd066a3bec5de8369086a02f2218c1ad019e033406386b7038a10c46f692cd0dfa49b477d8ea725924b2c778921904c60994014802d030a11240c48f0100fa46841cb8ef525664a043f48df10e0202328d0d2c924da074c74d873724d61fa47108701242602346f846fda4ce4b5c8d092c70df9468603d807d0db11bf693392cd1bda07140d6805b0dfa3c5c75580df253602f43859215100600148d0529ba4ce033c06682a123e63c9a90acded24ce3aac06f81c51e2e4b340d680c1019a031c02d86b70e0e1c2c40988030df61cc438f8131254203cc1c88397030a3c440c482e125b2099404646fd81c64b346f681c5035a016c37e8005242a04c414c919e8dfb038c9668ded038a06b406680c700b61adc37e8185005203cc09887210fd21c3405e8299053608cc2ec8f668dfb018494d92bb038a4a6c96f8189035a016c05e870725b2204c37e873104d6075475752df85320a3c795529b831207140d680cf019a016c94d80e325b202f496ec299053647cc7b352d9a59a37b40d6805b0e0e1c2c40988030e621c7c09880f503aa4b6296dc351189d4b666f492131c314a6e0c4926702d648f40d6805b010e035c37e8265049609bc05e870710261cc494d81e50f46082a37ec0d7259a37b40e281ad019e016c046925d0dfe1bf42068803102a1c7c3848137017a135c14c829b1ece176420452d7a4ce4b346f681c7038a06b406080cd018e016c35b8f631d8a3c8c06f807b05324b5c05e87070e16204c40186fb0e621c7c950813107220e5c079800501ea3cec0c28e3d05c206249098265011a382296bc1c70d6e4b5696892d3a1623de2968c0cf019a11dc8f98f84a59b4b340e3830308623c249338f2302d648f406780cd018e1adc118802d10e211247c292cf8bfa3de2966c431038a06b406780cd018e016c35b91b524da3bec753920925924b2c778921904c60994014802d03ce06142248ecd03123c0403e92cd102a1bf40468df125023bd41cb8293047e448a966c7090e6602f41b681d2a59710c40b5923d019e033470e8f010bfa42bc78652c9806600d46f892131c41482635b9208a58f11e443886e4a58b0a8479352c381c602f2960c39705a14a9e35b90b11dc54a7e9338ed1251f03343fa51b5860603344124ded886205ac91e89f11ca2499c72a8e1d1cd217f46f64e1d8d6e42c26f6ce7510e3033c06691f2886305ac91e81c7038a27c40d680cf019a031c02d86b70cea19a410b8335253e37b47248e611ce2037c14e92a510e24a9c70e80bd1bc21c1c384870b0066204c40a88030df61b4c3a08c3f047639349308e5503c210c411581850b760624321808d1cea09343628bb2987f03340639127044646d472a487193e207146f68e61053a392406f929f0cea19a410b833502d648f402d83a31cb208f41cb8871187d37b60308ded251e4aee06f919b1d5d4a3e6f6929f02d648f40e381ad019e033402d928f047a08ec7578ed525321fa4959528fa53e06b4947829d22354aa606680c7224e088c89cd1b51d55446e02d8f290f861d141118013000e446a6f6d29f038e06b406680c700b637b4947829d22724aa479487c30e8a449c11191b51e453ca602d86f70e463ca289ccded251e0a7494f81ad019a016c06f80d71bd2484c9408e191d5603d489c9126a55337b4947829d253e06b406780cd00b64aa43f4870d0e86088c11480110b7602f432192ad88f21b92954cded251e4a7c4f881c50cea19a410b833525664aa44e75197a32e08a2954c0cf019a4ab2947d29f038a06b4063805b0d6e485475b80df00ca1bbc379881310061c6c39a92a89bdb05ac91e81c5047637b494792ab1db94a3e06680c11bda0b9c11d80e3253e27c40e286750cd2085c19a816b247a071c0d680cf00b64a3c94c87e925764acc95fc64b1d914af635b8bdf06d62ea295dc05b0476038c0b5923d019a033c0d681c7253e27c40e286750cd2085c19a80c11bda0b9c94792990fd217f494f86b725664ae68588ebea5671cdc39081ad018e016c35b92a98262)))) (q (q (ReplayFast.packedGroup 6 0x37f422484671eba113c4e44bb7891201d406686bb0d6e1ae41c383031c3a3afc2998bb705220a5c7578eab250237a4233844f14012ede02d81ad2552273e3a287c30e4649624e3c391091201d4218875d1cf126264e7836b138d1d7603c8307053a06b406080cd00b6496439087e90e861d44954823d04763abc95a82e103c20d3413282528dfb200c38f9258891301d475343718d6e4af41b3836f189d0aee35b8bb7195a0dcc5fe407585760dc424480750dfa0c0c68f8ef88dfb0aec1b8848908623a0406f81ad00b64964379c71b10261cc40ec407586e20aec244812f019e033477a91b1215e01d2244c1cd01be10c40d680cf018e016c35b86fd1312388479487350e6e200c3f486d70de61c7c3a0870d0eba1224032823d043608647438f3b00f203e405e801908ea0e9c944448981be06b402d8003000a04cc244823d04364a7479d448989ae037c06780cd00b601b420684891daa0a5c8d986238b761022244c033000e000c01880df035a033c066805b05223b3416880bd044a062432286230c7e1222794c0df035a0762766c1ad019e030406680c705220b2c16880bd044a09943228623014a18fc7064e2181be06b471049898dfa0c0c0e680df035a347c7a989891db238866fd8bdb8de6200c39a81d8931310c4745807901be06b402d926124c63c548a7829725391bf60e680df086206b406780cd00b6468437e923d1e523a1c73e92611d0a4a643f487371d16074c1cd818913111bf60d691a101be016c03c80f924b23a6c38d87210312063440987e913121bbc38687431bf61bf41cd8bda9bf7016c11d803700c92f6e6fd8ebb1db10dc615d80df086206b402d83711c4246845ed8e8f1e5603e492c8e9b0e3606240c68813241237f437780671d7600dc76e4bdb835a0dc471091a10576037c06680c700b60a7488d823b17b6097c76680f924b23a6c38f8189031a200c4c4877107460de41a68df31d763b42766c431019a031c12f80c1247a3a1c74282e50c963a7c2fe91d097b738840d6837101be0a7488d823b234204bc33a8669066a0aec21880cf019a1aec35b8bdb247a3a1c73e926104f6069c4c482db0c7e3a7c5eed0b124212f6e0d680df053a446c11d80cf019a016c35b807901f2496474d87210e3e06243f4880313121c343b883a305b602f41bc863f069a05bc90a8bdb0c3a2f72710c37108620aec06f81ad019a016c7408efb01f249648f48e9b0e3e37c40c4818b100638843b888511d9a3bc414c8ded869a0de21b8c431057637b47408efb031e0dc2766c26500b64a0413c8ef51d9a0a4c11f80370596019493fd1ef0eb50dc68f48df108623a0415d80df035a033406381d322be1cdc1b8834d0fd23bc43ae826304be4a040f382651dea3b3411f82caa3d310c474080790576037c0d680cd018e06340e9915f0e6e0d343f48ef10e02097c13280330119457e07c807922bd37b621880df035a033c02d86bb060e3a3c90f807901f237b40c481a5034e47a40e9804d07461cd439b88030fd21b5c379871f0f3604cc26b927f00ce006420683a7080549fe06080cd018e00dc01c8edd1eb209ec05482e50896115c32290931eb937b621883071d1e01e490f80df025e06b406080c700b6482493f8031006600dc01c8dfd1dba3d6405280a71d76099422b917f1eba08f4148846f22450aee06f812f086206b406080c700b60e4415d8303070e37b41838e8f00f247a4904921f24fe00c40198037007237f476e8f59014e3aec22b917f1eba08f4148846f223e01b293fc4311d1e03e403c812f039e037c0d680cf018e016c35d86b700ce1bbc40986cf0e36006409983a709ae11242bd8f5d0b1a0ea47ac926d8832100a90fc0cd018e076c0f0921ea41304bc21881cf082a482493651e988620c0c1c383071d1e03e406f81ad00b606240ea873510061bcc38f91e90266135c936c40d019e10447ac922d8756100a904c4e31ec147a635d8431034e06241818387060e3a3c09781cf0abe037c02d806700da00dc11e91e922fd37b61c882bb06060e1c06f8431035a3a0477d807901f20d9c1b78ef91bda06248af4ded88623a0435d892b0316388462d836982b6163215dc39101be10c40d680c1019a016c1b489891d0201e492c871b0e42204c3f486fb0dde1c346f680bd05763b3401b8065047e3bd477c82e1250a09949168df08577037c06080c700b60aec0328031006637c475d80a51dea09e490542bb88623a0403c839101be030406682bb1dea3aec1708df104ca478e019922c9bdb482478481cd1df60e5c93f8ef4931310c40d680cf0182033406386bb0d6e1ae46f691a113123a1c91e8f291cfa4984173864b1d3e478c9084f2981be10c40d680cf019a016c11d81dd22363ca414f87c31d3e1d149364989835a46846f680df00b601e492c871b0e42204c3f486ef0e1a1d0c4c48df70dfa00cc11d8064a343037c11e82912235262602d81ad24b21c843f487430e36204c37786fb1bda037c06780cd2342262488d8065053e001c01b921524db089c935c5bb0c85262606f80c1019a016c11d82e105ce09949358989053e192c90a526b80f2033406381db000e098c6f9922d831a02324c4c70d00f206b405e8743019e033435b822b0b76190c90a862b0c5e35ec635816f1311485679392611dd9468602d81ad24b2) (q (ReplayFast.packedGroup 6 0x10c435b873d1e123d8c74e8bdd1e460d34834847725a541a65ee8f2303c210c474e8079035a016c35b80bd0e1220543a68259197b17f49694bdd88623a7403c81ad019e0334063805b0d6e098c01681db03ce11247748f79047600dc23b91d08e7b038c03a81c90d6e2f741d1873d236641a465e8ea71df63c0477a86c523c532f606691e9197a08f411d8ed4a3d307241d180cd018e1adc0ed81dd243e098c76a86c51d563c7c8f1c3970a6632b265ec479035a016c03c80bd0e1a1fa43e0870b10061d0438388130eae07241d189c704460c0c8f486c523c632f475f853306e147a62dd8479035a033c06680c71eba3c5c795853304c6097c016826508160b3426b86210ad9478e3628cbd072e478c1b84cbd80f211e435b8cad197a478e2998f32a36701d40e483a308f210c40d680cd018e3a047478e791d0e3a14362823d072e098c44b81db19791cf603a81c917ba0e8c23c8431035a01ec39e8e811d1e39e474381e1047a0e5c65e4bdd88f2038c21886b7236648f47408bdd086206b406780cd018e016c131928124c200b40ed8de51cfa01dc019823b23a302f4766c9c70e0e16ec40986ef1d9946ce23c80e3035a016c03c80bd0e0e204c377873d23663a9c6fd92b4a36711e407181ad00b601e405e873d20d21c343f487c10e0e204c37d80750392033406391d10d8a46cc2998f1f04be4a0413291e31c05474603c80cd018e3c5c12f928104ca478c6fe51b3835a15a289cc345189d41a606780cd018e1adc2168449005a098c36c473d81c61adc03a81c908f206b402d8079017a1c343f48773216206b435b89e1187e1cf47ae4c3f8d8a0d341ca837a93c31adc4f08eb6943f17f462449e19d7e0d342fe85331891272620584050ebb107c27a407580ea10c472284891ce2031c06786b7019a1d7472a8263005a112473485331ca2079c726823b0d76162450f49c7a26208923aec075091239c49528e510e0610c47228079035a033c066805b052e1d7473a86430b76271c11287450f861c3c96149c7847a388472c475d80ea122473884311c8a1adc70e8e690e7b14cc315c5fd06923122244c07503963944244823d1cb238842188e45039a398411d8e4d24c239541a6870300f20a7472480df035a016c3158e750d6e09643a6881521621c247348477017918ae0e580751ca2122411e8e591c4239d411d8e4d24c2395435b85fd2545122603a81cb1ca207347308e49019e033424483971cb21d7438184311c8a01e414e80df035a016c31587450f861c3c317c473017918ae14e822306ce0dbc4f0448980ea072c72887030862391403c81cd1cc20a7472480df0cea19a419a81ad019e033402d86b7091208942dd862b0c86396473a90b11cd211dc05e87070e12204c40a86fb0e9a18bc72a834d0bfa0962315c7030862391403c8e4901be39840d6805b05720e8c9118bb71cea18ac65e4703819a031c0ed81e104c63952244c05b00ea072c0e68e61086239147288e4901be122403c829d0cea19a419a81ad019e03343a2873d0f86204c38787570e0645fc1d182d124461914834863f1ce91c0e0e580751c92037c2188e4500f239440e68e61053a06b402d87450f861c3c05e874110061dc43a78703019e03343178e5503c20d341bd82590c5a1d7693d8e748c5f10c40e58e4500f2392406f80cd018e097c940826523c63782244c079053a06b406780cd018e1adc61f87450e821f0c401870f0ee202f41bc834d1caa098c016844908de39a203ac1ad019a016c33a8669025e01d424489c713920d9414e8307066a18bc89c91b301ae1d749548de90e824a044018eab0ee237b28d9c1ad060e0a74317911aa3631adc23b92b88ebb44e41b283a30eb9462e132825ea27310c473c462f886239e411d823d060e0a740d680cf019a016c03c8eaf01c64ad40f0834d17660de43b8877310061fa43a0862f045649ac7644f299e2a498476c49c980ea272475b4e21819e033493d4cbd853e016c07080bd0e0e1c2c40988030eae1d0416882250c8a18642dd8cbc976f0a4406780cd0c8618fc2dd8645044a42b416849c9819a01d45008ec5138e122421880cf1cf227245db8e2105220a5c14f8eaf1d563b2489782db0c7d38862188e7900f206b406780cd018e016c759839b1d5e03847108ec90c8618fc2dd864505a21d6c4018741044a46cc89c4e219d5e11e48fe86d11d5527262188e7900f206b406080cd00b608f411d8eb31d5e4ad468f839b1c41271e03a8431138e28044e48e789403073475b49c980f2271c1c8848900ea06b406080cd00b63b144e4823d047628041c38eaf256a388618182e701c60a5c95f8479231528060d680c1019a016c90f8f2b1dba0b8417392612442192c95582651e2e37f47b3829701ae11e490349c9819a04bc03a89c71d8a0e4424480cf018e1aec35b86750cd21ae45db833513923884148829722fe3c5c1319281005a37f422484671eba113c2998a009c43487c07c8079035a033c02d86b701c611c405e87070e121c2c409881510061bbc36987290f161d0411285bb21623d742998177031238841d380091d9b101420680689c430304063805b003210e401880330896029c6fe49cf902e1fee3fd865c9393487c0d6805b1392273c11149c9819e033406386bb0d6e1ae414882971e563c5c1319281005a) (ReplayFast.packedGroup 6 0xd347b390b1087e3d72946c70d0fd21f04946528f835a030406386b703124a34567928f1d6e42c40c5818d1eba38c46fe85fd009a10f422580a6a51f1adc1a68c4f189242c436292ce959f3b247b38acf069a09940bd801304a54a3678b8f2325123c9a388c7110179095e1a685fd06c6095a88cce710a6639a265ecf850a660e221bdc075035a033c06686b706f607340e58cbd23d2446494790b123e648741a6929922be4a3294cce7508ee39a2947d26723e644aa8f4d2dd24ce3c5c8f989eea23332f41bd81cb086201d49338ac7035a033c066805b0d6e02f438488150e521d3485891f3198647a40ba801301f2096488c8e74a3d30dec65e8cc30e0e204c39881ad069a4a3a661c70b10061c7c38388130e62073403a92671e2e330c7554cbd997a46cc8f4528da3623b228f4c473232711bc1c4512b8db211dc7934cbd86f6073403a9267236632f4716c9ef253132f61bd81cb236605bc0c4843100ea499c56381ad0182031c02d86b7017a1c2440a87290e9a1e2c4f090b1031e3b245008ebf058a17f421d82570896022c13280ab1bd12786218807524ce2b1c0d6805b017a1c2c401871f019a395492c8851860620921bdc43100ea499c56381ad00b64a6c71e837b039e46cc128829b017a1c1c385881310061cc438f885113c239c48958ec493c3214403a9267253610c41bd81cf2366094414d8e3d158e06b435b853321623afc8c98e6890a310c403a9267158e38f40d6805b25360dec0e791b304a20a6c05e8709102a1d3435b818902de38b40b78189086201d49338ac702e638f40d6805b25360dec0e791b304a20a6c05e8709102a1d3435b853321623afc0c5818d1c6e380c75d885104ca4a321bdc0751c7a499c94d8431158e06b402d86b703924a741a68299017a278438488150e521d348d981750026094c12c826506f632f47c2437b886201d49338ac7035a016c05e870d0fd21dcc0b980c1019a14cc1c486c523d20dea71ec0cf019a1adc8f992ad25a927860c4807524ce4a6c0e4929d05320d342188ac7035a016c35b80bd0e1220543a691b313c23e14716cec52162062c0c68f791c7a38242fe885104ca095a4f0d29d069a1adc29983890d8a38b485889e09c5b1aec0c58c5b0b0e05540a78e2c87131adc1c4529d8d6e3d8c85885331eb94a6e36c85331e454a6678b829b1ecd4a3e0ea8a00a257074c8959258a51b10c403a9267158e094c12b81df1dda17f495352898d8a15a2942ceab03163892935c05b0265498e06780c1018e1adc22380a71c0614cc704521f846e0b84181839106f147a61c882e0a34701d49338431230f48f48a1d2111d3d10fe2fe843e998710c403a92671d0a06b402d81cb1caa49648af836703a5330635b86c50a6625ca4f7c2992589268e181823090e3135c3b8c0f902651bf65008ec48c4b45e47a942c1a3de1e620b9c07502e60b04795887100190b0603a81730582468c4388f3e86ff17f412c825700260d8c0ba42c585320d3400a801702f610dc12c42c1886201d49338ac702e63c4414c81ad00b602f438687e90ee61c2c401871f086205cc743807524ce3c441a681ad019e0334063805b0d7221c479f8eaf05823cec0e58e5901f204c48af83030312062c0c68e291bee4a3c14288508583499c7888299069a1adc3628c4f06fe14cc1818f33089200b4118417380ea21c40b98075001a3adc162807524ce00340b984311d9239e475583a3069a30142fe82c0858b01d40b9800d07263ada160c6b7257105ce03a9267019e033406386b70d7247a431f800d074605cc16082c5072e0b1c7b38f170c4a00b40f28449050a3d742fe89a28c4b01d4066861d8ba208ca162d1e900ea033c066863f001a0e8c0b982c124ce41a421886b90c3a0b1474f8f2723a20a140f2807524ce10c49458e9f035a033402d82311eae0c0c18d83791cea1bf43b842c5886201d49338ac7035a033c06680c700b61adc1629123047e1894118929f244600b40f285fd25191896218807524ce2b1c0d6805b058a02f438687e90ee61c1c40987310d6e0c0c1be83790c360744654816f03a51876218807524ce2b1c0d6805b1d1e3d9c16280bd2286448a162c61d0c4a330a160c0cf019a18fc16282c3058227bc7b342c185860b144e882c3058a033c066863f086201d493389ef251505ce03a80cf019a47a431f800d0746499c21886b7243e0b046628cab180e33041268f271d0a3c5c362817302de0dcc79181cb1d363952160d267072e0b048c38f16a43f01d493380cf019a47a431f800d20d20e8c21881ad00b6487c563875f198a301c660862d25163d9a90fc3971ece11cc1cb84311d1e01d49338ac7035a016c8ea80bd228708fc3858edd2286200c9478e610e3e0c0c92c51e98d7246cc32751e38e0e02f28e8c397069a29928a1d1431db946ce4388074a2873d0c18d928ea0d34b7c1498f1697bb1adc23a91908e7b450c38346e59c423a1a03ac0cf019a42bc03a4489869a310a03ac07503921224366c6cd053e0a8477d46cd9e1a0a747b3448981c601d40e48489086206b406680c700b61cf47868e9f1d923d9c7c286e500f202f438388130dde1b34793826303ce37ec77646cd88623a7c03c81ad00b61b9405e8709102a1d3439480c10d6e0d340f0825304ca2b3c36681788e7b038c03a81c90912))) (q (ReplayFast.packedGroup 6 0x35c41bd8415081a1c2c40187410d760e9c00a801702f644e426b84070b7608ac1b985891ad944e60dc846d072615b47388f7f09d24b526bbc709102a1d3439481b900f20e248af82c525c135c635b8f091e1a2896362913886f71adc8588709102a1e2c0b6928f25ba4b841bd86c51af6339c1fd8d770d2a165c30c8d7d0bd617bc5128d711afe08ec83e437b837211b406880cb02da01e41bd52e18e1220543c58729037211b406280cb02da01e41c4915f08720d34225844d089e05e47b98e0d0312014405352dd8d6e42c438687e90f821c2440a878b02da4b748af834d18260fe461c52dd837211b406880cb02da01e42b6837b86f63de421f8f228adb1b142b6528f8e0e204c377928ea5b31aec2c4816d0d6e12248af52d78b7645aa96ac6750cd24b540a4815506594b560dc80d1019601e401480f30202098c0bd8177069a4a12967c6b70afe160c35d86750cd20a9c1c5838f0b1a0e6c2728330a59b02f48cc8132a15f0ad485752cb82d606bc4d08eb7258f0c9c1c7450d8a1a1632962c6b72587021422452bd852a0a7c77a52bb860e4ae62fe8baea56b0a94069437f8e521d341bf52b388e64aae4f08388a553104424652a7872e30125edcbdb00d94a9635b80750902160c26b805b0ee24a8e8d78e74872706e403c8392a51f016c947437f869a0a640dc807906fd4a8624289e0a53f0e5c49652818f2a1232438c07500b61adc8d784811ca221c42c1521580b645fc09b8e588407080c1ac82ca82db05b403a920f8d761adc904c48123e7160c2bf91d189c616328d9c2a100f206e403a86b71de246bc2408e550b0603e418384d723cd457e38388130dde3c9c0418e6d1e1a37ec90a49dd890a27744f0c2b323e5277603a8485037210bc36891af0c4a3bc47888e550e7b08f4387c30722351b46149829d1de9189615790ae885f121493e439381f20c1c8f3416d8d6e42c4071816c84af0a8c940416d93c21cf47c28f7908ee05b47b182571e4617f41c98f090c4a00321c9c9e10e7a3e1412b8f2300f205ac1c98f3b047a28f4368920f13b90e4e03a82a722be0e2a12bc07900ea016c0418e6d055a3c24131838f053e076c0f383031dd208ec11187450f861c3c8c980bc82db278439e8f8508ee01e402d81b9054202f438488150e521d340b692671e4617f41a6825704b2004c0ba416d93c21cf47c2847700f206e402d82a1017a1c2440a874d1e1205b479185fd069a078412c416d8e7a3c244f08f8508ee01e40dc805b054202f40b68f3b047a191c15080bd0e0e204c3ab839305a105b60418709102a1b4c38388130df61cf403c805b05464a0412f82631c1209940ed8033187e0234217816d00313d9e9198ef89d9b0eb4076846a8e7b1adc858873c98df09447b34c3f8066024239ec9e10a663dec95681bb00f2016c071873d051a02f438687e90ee631bc78f8c3f1eba0ac41538f011e66380e11e86d098df3dec35c82ad05463d743278f330d8a191c1a28c6e8e7b14cc07189e11ef64ab40dd807900ea016c39e8ecd1c05468e7bd834d22571b1435d858918b53b3602d80831cda098c780802d03b6079c14f8ee3017a08ec01b8ecc8e7b14cc07189e11ef64ab40dd807900ea016c39e8e039e3e0a6c05e870b0e1a200c3f487410ee630fc94e838f07160c0c7018f01062e3d2a701c05b224e08f47a5839b1e6530fe2998f7b03760a6c2998c3f1d7d1cf606589e10a663dec95681bb00f2016c73682631e02079c14f8ee3017a08ec01b873c93c31adc8588e031ef201e402d80e308de2784068828d05520acc15a82af1e763c247b18f23047a07840dc912a84d318e4322826923a9464e0d78ec4a15b08f416890ad224d457e1cd8f5286f7016c73682631e12079c14e837b1dd1380e4f082b305520a340688533037601e435b8e032162457a0b9c1730179457e02d8f331e02038c23881e1047a44ae05e89c70e0e16ec40986390eae191413482cc9c07278415785330db1330e7018287159f09ac8e849e1890642ba36ac00500cd10c613386d486f702f411d803702e71c2c8f7806880eb038c03a80cf019a1adc0b990b123e6468a0b9c37b086201d49338ac7035a033c066805b0d6e05cc0e681cb23d246cc4f090b1159e330c39488150e1202f494c921d069a313c624915f0c5a3b22661c17702f203e41a68e60959f03340678075039a47a42189267158e06b402d912b198602f24f0d1b302e607341bd86b713c22b3c858921d069a313c624862d23252b3e4f091b3019a033c03a8173039a47a40e5837b0862499c56381ad0182016c35b80bd0e0e1c2440988150dde1ca43a6878b159e42c471e80f902f60d347ae9209087e4a3e00480669c7b398473482c5087d27868d980cd019e01d40b981cd23d2072c933912b13c105ce03a92671c7a46cc06680cf23d2094414d817322f23c5271ed1b300ea05cc71e837b0862499c56381ad00b602f4947917903920944218807524ce2b1c0d6805b017a1c2440a878b06f61adc94f90b12542005407c843f1cd14a8694f86b7216210c403a9267158e06b402d80bd0e16200c38f8709102a1e2c38388130dde0dec72e926b09ae4a8421f8f4aa543033c02d83a70012100c2068066a53f01d49338f14a51f1c343f487c10e1220543c5874d0e522b1c0d686b7251e05e40bb8015251a) (q (ReplayFast.packedGroup 6 0x312c1b582d1047a21c478440098daa020c07e86cd00f2016c05e870710261bbc3fd8a2507123c3411e800900d2103420a84111f063dcc1d5840309ae13a41c98e74801301e402d80bd0e1220543c5872902da00c40048005000e00cc21c81771dba3834225818904ca02b236ac0fd0d9a01e402d80bd0e16200c38f8709102a1e2c3a687290d6e05b43fd90b1144a01d436a858310e24a948d984f109ae0e4c71e4a258ff60dec35c80fd0c9e05b48d292671c5a39b40dc8a249cdb1adc6378f170c8e42c495e4a2580f2016c05e8709102a1e2c3a687290e0e204c377926706f61ae407e864f02da05ac35b8481143e2894162c3891e4e4a2c1628e6d25554696240915f0d6e05b407e837b0d72193c3fd90b10d9a0344065807900b646946378efb1eba191c11e8d7923aa17f4132825f1e2d46960b680fd06f61ae4327848101a2032c36a826304be076c1328edd1e1a35ec7844edd80f2016c05e870b10061d040b6823d2246088c18183708dab01e402d80bd0e1220543c5874d0e521c1c40986ef06f61ae407e864f02da05ac35b8a1f1af60e24793928b058a1b54736cc4b091610e26bdc6b70c8e1b146be47fb86f61ae407e864f02da01e402d8f2b1e7e4a3c0dc82a1010639b405e8ef50e16200c38f87fb1dba35ec79d4edd80ea1adc2c184f109ae48526bdc1b900f2016c15080bd0e1a1fa43e0816d25111fee1bd80831cda3bd412382a1037205b403c805b0d6e034424082631daa3cec0ed823b0d8a271c6bd86191af903f607e8483215d03f607e85ff8906278207ec0750d6e120c07e80ff837206dc8af91a51cc103f62ff848302da01e402d86b701fa3bec8588625047a0a447ae8f17017a1c242e488150c8618e4394878b0192030c32291d504ca09ac1338dfd1dba013c05480a50896062421e824d02f103f62ff861702da01e402d86b7052602f438488150e521fec1a68c49189e05ec07f80fd0b92311c2cb868f0b7a3c6e4e787d48ff717fc14984830c4a4b2c2e4840d082210141d58f1a8bff185c1bd816d00f2016c35b8f2b037242c424186251e66278478892690da2312462785c9017a17fc62387090d1e20542de87290faa05ec40b80ff01fa1fea8f4c64723d11b560b6807900b61b52965c07900b602f438588030e821c2440a87290e0e204c3ab86ef02da3bc478b823d25c601a42dd8005000e18e40bd82230c8a0d9c16852bd9eba17f46bc52ab82da01e402d86b702f6312c002801300d20b0c129528f8d6e49a479f8c49189e186c62551e98d6e35f46bc86291ae945e636692bd21f918ae90582971de90dee1bd862b08da11cc23792aa9aef1adc1a686c5189d18ae1bd82a500ea18ac0dc92ca8c5718ac1bd8075054a0e3c193830322f20d946bb9267251e2784637462b9aee0dec03a862b13c247a49078f62a3d3499c0b68075241e287a3b8c4d700b613c43b88e54943f1adc7918f8521620d3450f8f788c5701e402d8d7706f60a948f480bd24ce05b435b92cf0c561c343f487c10abe05b494492d8a59f0dec152927b1aef0dec152926700ea35dc1b2838f22f24b2c181832709060944947c07900b63c5414d80bd0e16200c38f92591cb935de6bb848122bd35de1bd9267090605b435b8d770c573c5c63790b10c563d726bbc37b24ce120c716807900b602f40b686b71aee2894947834d1892313c31485d1188d4a3e2408f22944b1adc512515f837206ec7b1437b80ea0dec8af846d259e35c28cbc5fd1e29457e8af837b054e01d41c5816d0d761adc96785891ada359c45390c30c7e35a430d8250a2bf01d48cb920f22bd465e1bd848304a20a9c03a838b07363be49478075054e0e2c1c89196a51f01d4153838b07363aca8cbc07900b60a7c8ac5193a32e02f28afc1bb2325449e14b9126a27306346604f7f8f2a124a2b6c8150f150dee1bd80750d761adc2b691f29e53020c15180d29d770214223456d89020dee0b6807900b61adc1bd8d710ada3d8c77d81bb21623d7493e86cd18de02f438387090e16204c40a88030dde1ca43c5871f25aa0e9c00a8ebb081a10542018f6109ae13a40998e609ae31adc238846f25a515b60dc837b02da01e402d927d0d9a02f438687e90f8215b478492891e1915b635b90b100f206e402d80bd0e1220543c5816d251e10542b68d71069a313c89c92d88adb103403c81b900b602f438687e90f821c2440a872902da0e9c00a8017080a100c0bd85bb09ae0d344e3839322be08ec2b68f291efe0554738528f8e122054394870710261bbc0dc816d00f2016c94792e5069a1b5636a817aa27310fc89c52e58d6e42c46b8c70d0fd21f0438488150f1606e40b680791ae2457a971c05b017a1c1c40986ef00d2001c4e352e18106097c96ec2dd01a50dee0b6807900b61adc236837b1ec606ec85884831eba1b3463780bd0e122054394878b25aa00540bd835702ed4b5621f84391e2e113c12b8dfc9d771adc8588f5d02da01e402d86bb0d720e9c0048015075201a40bb8f590476062476e841b0b6e015c75d846707d90dee236816d00f2016c35b81b909061b3405e87090e1a20543f4878b0f8242c46bb837b1ae20d3421f8c4f22731b147bc4d71a5123de4791843904ae113c704437b80b605b4241846d00f206e436680bd1aee01d438488150e521c343f487c10d6e) (ReplayFast.packedGroup 6 0x48bc74786b7010201d40c381031c621c4c8d586ef10261c6c383829100fa03cc02d80bd026611b423a84d70b063d8a07ec6b7216203f2134c647091d03fe23f89e081fb002491e826901fa499c71e89f1144a09a407e92671c7a1adc0408075030e040c079802b0052111c38989f113de016c07f8e691c6e3c7c01a807b06e202f423692b286e3016c383870b1026200c377871f00ce04cc098840d09ae0c0c1b840ff84d203f49338e3d0d6e020403a8187020603cc0158029088e1c4c4f889ef00b601f47668009247a499c50f805b0e0e1c2c40988030dde1c7c07f85fd1c4a47e401a830300ce04cc20684d706e308c4068840281ff1c2c401871f0e0e204c377805b1c8200d40338133081a135c2e8840681fb09a422386cd01fe27c451b844704d21b3407f871313e20dc439e80fc86e309a4366844701fe02044f887130d6e01d40c3802901e61dc433a8669066a3854237921904ca01f435b808100ea061c079915703121c4c4f8805b017a1c1c385881310061bec377871f1ae227741b892c9011a37c4032827923fd0dc603e805b017a1c2c40187410e0e204c3ab86fb04ca002491e823d059a448c30c8371138e08a4219800703ba0c1c0488e4d04f237824eec05b1cb2277477a4e158d6e020403a8187020603cc0159157031227c476e8f2f1cd903fe00480751d3e38f47438e971d0201f423b80ff037a10fc8d78e4481ff08f40708083001248f402d80bd0e0e1c2c40988030dde1d0470a8e45060e464c111861903b603fa70ac23d01c20024749810123563852749c0830012016c6fd80651cfa00c401c81e7005e0eac7494e75872e074a50fca1f1ce93b567998f110bfa3cfa3b8c0d104c61dc2134c48313c209a2766c46f017909a624186b700ea09a44e4c5830afe1aec8e84625860e04e2134c447090609a404089f100ea1adc0c3802b0b9219a433989c884d31b4400480750d6e3a1c74b8e8101c208f4134858309e239140de870e84d300243128e8500fa3a1c11e80e100b610fc74e8bdd0b9209a239ecf010e7a39a251bc1bd03663922389c0df01c23aba36cc6b7010201d40c381031e2238948d58ef08dab172c1194449a5be41a47884447801248f435b8871088e31bc95884470daa0a8c78b444790e201d435d86b70d7228dc36c9267054a1fec71e8085088e112476692b48db31adc85888710d9a28dc004923d00ea016c35b86750cd23b5404089f122ae061c3fd8335031200ac079810305461b642c184d71e5e3d9c2fe8f011cd238dc0f084e3060e00d47bb81350e361c8440987e90e261d0c08e822b097616ec5f88f6a9ecf27c478f8e55037a3b72797c6b700ea160c02d8e751c823c9c78681bd060e00d40f084e31ae23e0c38d872110261fa43898743023a08ac25d85bb1ee62fc620d84048db30a8c35b808100ea061c07989f1001248f402d843f1cda3b7436c82c51e0239a40f086c5060e2ecc098824d0e42298c3f482d50e862fc430c822a9dbb1adc0408075030e03cc4f88009247a016c03e84770bfa3bc472a830702621c843f4870d017a037c7554e6d801210fc35b808100ea061c07989f100b63c9c7c28d7100f64ab439087e90e1a39b405e4ed5801248f403a805b1d3e3a0474b8e3d00fa11dc930825705464b849078e7d1bca10fc74e81dd0476035c36289c7147f186451f4e6d81be3b223fdc6bb0d6e1fea71ec009230d35ee72a8e9b1d5528de06880cb10e2002403a86b7090210fc6bd926713de28dc0c380290c3935ee0048481087e21c436680e301a2032c03a86b7146e27c40c3802901e6098c858877188da002491e805b0ee201ec05e870b10061c7c6b885fd1e0227747344d7180b639d44ee8f0c8ee311b406880cb00b61dc47788e5500fa0c1c05e919923f128de071846d01a2032c004923d00b61adc74f90b124223a5c930825704be01f473e8de504ca02f401b844f23860242512c1bd1cea39a450fc5fd1ca92776183813090e30aa4241927a90970a7477847fb8102455c0c3810301a603b40d546d5801201d435b8e8f1e2e020436a4771801201d435b8e971e3e1b568d48186887f06f40e08e7113e23a72004c0e300110e2602d90ac86f70e5c5fe42bb86e20aea162c6b725a505b6236862481ff098413291d4801305b403a86b70cea19a4004846d08e611bc6b88389256642bc85891af1eba3c044ee83351cd20d341838ba881fb1adc51b400986f605b435b86b901fa193c004800d21fa03fc3238a23047a3d9a07fc37b01fa002400690fd22f21ae4327807902d601d402d8ef501fe02f40dd884b235e3cea07fc07500b61c24385881510061e2c3a080ff1e22020c1568263071e3b540ed83030476088a07fc6b721623ccc0b680790bfa10fc21e8d790752122c797841b19c100261bd86b901fa193c0b6807900ea016c35b87fb144a00249338e2d1cda06e405e870b10061c7c07f86471af6312c50f834d0ee2160a07fc0fd0012499c716807900b605b41bd86b90c9e1fec73681b9017a1c2440a878b0e9a1ca438388130dde05ac35b82c48013289403a86b701fe03f436687fb06f61ae4327816d00f2016c0048c6f1df639b432391e9047a020c2dd91d5138e099490b400981fa1b3403c805b017a1c2c401871f0e0e204c3ab87fb06f61ae4327816d0d6e00243238d7b1afa))))) (q (q (q (ReplayFast.packedGroup 6 0x7845d98baf0c5a18a411587450f860dc4918462b858a00243158dcc858b27243668089019a031c35d86750cd221c419a82c524c2095c13181a7091201e400486b71b6a36946ec8dad1b62367402f830708ee00f40c680d912224714219890a858b022433a866910e20cd44e482c495b3017c94a42c5858a03048bb884a95af002435d8dd90afa37546d68d771b72095c0d38a25a2723672438c0890396272436681ad019a031c512814110e228de244826290e301e4438834d07123e1476284770bfa0dfc07388150e1221fc05e43898a660e22512c6bb0b12002435b8dd90afa37544eec6c51ad9272671080889347030400486bb0d6e36e47558ef11caa011423780e70726135c2bd8073114f149c2c6484b8d761ae423381a7114e0d343fd89a3060e3a9c4258df0934739244258de0914f3aac7788df31caa113c0c68307120d21c635d85890d6e4a6c5eb8d6d06e6310a436ce091d8a212e0c6844f122d20e635d858900121adc2be8c428ff71adc5d78ba908662e923b8c157034910be1a692b8858b00246dc834d0ee10226004808901060a8c13182c5091236a2162c08901060a8c1318009058a12246e242c580f210bc04480830546098c12f826504ae49840dc82c5091303bc21fc01f22590b160048dcd0012376423b8db500be0b12217c08909060a8c970863e858b00246da8db11b3a0a7401e844f01ba092e93b8090811302241258713037206dc8af91af1cc1092e1258e8f085e10fa125c42f22bd022656386bb0d6e092c4388713058a02247ae8c6f0bfa12248f984368e3347442c14437a53a1c62044c6750cd20cd407f86b7069a02247808e691ef6017c0f080f9060e2ecc5d786c50c523de411584810b061d1426b87c30e4604e2044c34d0cea19a419a80ff0d6e1dc40778089091210dc6248a1f0bfa0c1c7864437869a1dc407780890d6e272421b44898902122221bc53322320c1c7844089869a1adc436886f17522ebc21a8533143e17f421b80f91e1a3e1424081e10b06135c1c981390e421c7c3f488030db61d44395801904a605d4018808904ca06240528e0c8ee300246da8da525763762162c8710e2619d4334824b066a3c5c7788e551e4e0c1c90786b71e464a6c3628bde8497092c4388713235e03fc1628f5d253a1cf663785fd0e331aec35b85891acd0b168d78713158e0d3438c873d22560b1239ec34d235e1adc23b85fd10fe3124299837f15b23b1238cd1af197a0e2635d858907111c4e8a181d08c5705447a5448989123d748d18f7889131aec2c4846d01fe12247b18f091f0a3b1402f80e724e60dfa244c6b70a660e2463785fd1acd0e2635b848886e3039c75f432781ce3ada127c00901ce36b2125cf1f04963c9c23b8ef100be3a1407f8ac71d562b5c8d78f2708ee3c8c299928c84970aa40048db901de3a1478f86bb0d6e120c21780d30b123c8c29988a681ff03fc14c82971df503fe4258f1681fb14cc7a9407585524a0a004c07501fa092c12782b107160e3c1c88303064e002407f89a106e211f43fd40ff8012093c07f80fc801303f4127807505620e3c18b838b074a0e2407e824f00ea0ac41c7832706060e2c1c892670ff600241b8848504a10e2607e824f00ea0ac41c7832724ce092c8c292a11c79093e35b90b101fa01d435b824f0102061c01491a7049e27c407e838900120942223c7e90e3100261258009247a20e42fe8e64871303f403a82b507160e3c1c8830306e2121485743718d6e020403a818701e6455c0c489f104960dc474d81bf1d890dc672481b51ce1093e1b8824b015e02dc07e800900ea016c7408e87047a093c041912f055a098c132838b071e076c89d424f8012092c05780b701fa01d471e8e85056a0e2c1c7839106060e2432284830c7d03fe07f800c8497387407180fd088e01d4158838f062e499c315824b00ea03f41c780612305092e07e80750716002491e8e3d1d0a0a3c127824b1d0e120c31f90c305b6211a315c0fd088e01d4158838f062e0e2c31583a50d6e020403a818701e600a48ab818901fa0ac41c7832706060e2c1c8926700b61fec6bd80c508da01ec8ae80bd0e7a3922315c0fd088e01d4158838f062e0024745444781fa19d433484470c5627c438986d9a4a24a5c1cd83308c57037c0048e78888f03f403a86b70cea19a4223828d07160e3c1c883030db202044f89157030e0cc40c4802901e60e6c131862b1af51b6607e8075051a0e2c0048e8105222fbc7434447888e03f436c847304a11b66223846d215e03f2223c44701fa1dc415686d900f601f478f46d9801248f41b880fd088e1dc415682b51daa094402d80bd0e0e204c37786d90bfa380c78047718d6e020403a818701e600a48ab818913e203f402d838b071e098c1c883031af601ec05e87070e16204c40187310e3e074c0988e48888f0dc40048e871d2e3a04237823d00123a5c03e80fd00ea016c05e91fd0e1638f47428803056a1d048e9838e86e303f400480750cea19a4153838b071e0e6c915833081fb1adc07e92af001203f49178e8f0d6e020403a818701e600a42238713247a01f41b88efb24ce3c5c22485fd18de0acc3b889a3037e4a847b149a380b61cf405e477188da278239ec05b0e16200c38f89a302610dc600480fd245e0dc40d88eb686e3111c07e8f2b0012) (q (ReplayFast.packedGroup 6 0x25412991f4872b1aec35b91f2858b3adc7958f630a660e8c35d86b70b120e6465241cf980e33141b98bbe82f31fec1b58bce82db05b404486d1037201e433a8669074605e406380cd039e3c047998f7b1d7e017c1cb80e5058a3de40e583351cd2488c1838ba117860d34316861b1e3e462c3af41cf82f203340638089074605b433a8669039e072c19a842f04be094c13c83951d4e3abc7248ea3060e08e44c48624872b099433a8669066a0aec36881b900f20e541cb80e5244610d43b7886d1ca201743af861b068a302a436d22300be1d7c891861b04722f0c1838e4c8edf3c34776805f0472448a1cac6750cd20cd477a917f072a1892217c6750cd20cd41d186d10ede21b47538eab1d923924183842e90db0aec0dc8079072e03949118435143e017405e870d0fd21dcc43685fd1de20c1c312486d83723c3479383071bd91dbe76a92692525073e04483a30012073c4388dbc8c5f1adc5fe8c050a660e4e2fe8f8482f302240b686d1037201e40bc8f011e663dec75f805f072e03940ec87370fd21c3431742c59d7e3dec0dc80790d6e4ab436280bd195a302c383816f10260ade39881d282f302241d1816d0da206e403c86bb0d6e05e415b81cf058a0e4c7538ec923e6017c8d8808301a2097c132827901d2191c751823923a918961a28ba087271b440dc8079072e03941c98f0d08e6076439b87e90e1a02f402e91af1ca10e4e0728397037201e402f839308ee45621c9c05f01ca0e5c0dc80790d6e0e4c2c184d703b21cd4401871f254603e4312439380be020c068825f04ca09e488e82391dd90b162af86d10d761adc0d3825301a2160c26b82c51d4e3b248d88de901b60e4c8d78e48858b06e403c839701ca1dbc6f8818d105e0b123b7c1b900f2017c162818d1c1a11dc1c991cf1bc10b1635b876e839f02241d1816d039e0b14394c0eb22ed0b1600486b71bb236b42be8dd5072e1b1465641cf87461aec0d38729039e1aec0d387291d923b142998cc1058a055c8c441cf872e073c704818d068a244a394c0091bb236b45128dd4856f0e8c00486bb0d6e36f40e792091e75094e04186b922da097a0e7c6750cd221b20bcc089074605b415b81cf02f21b34129807f01d612040694253811205b41d181cf0d761ae414381a70e522b3c044816d0746073c35d81a70e52078402f86d1037201e412988150e121d12129c34d00f21d341bf825304d63832394c6b9050e3aac6f98397031a234c1aa89128d9b00246ec8db91b5a17f41a692a682f302241d1872910960dec368817907123c220e7c6750cd23b549348f3f18d630143628bbd1e7646bc19a416d839e0abc041826303ce097c13280890da206e403c86cd1e023ccc7718ebf00be08e41cb80e502da448a366c089039e020c157826303ce076c00f86cd0182033c321863f13462e940048db51b5a466c8fb805f072e2eda4d1c01f00122e946de46cd8d72020c157825f04c6079c14582650da206e403c800902da1b3424280d301d6268c6de46cd87461b440dc80790d9a268c075848301a5268e0048db51b5a466c8fb805f072e448a366c6bb0d6e3cec2998589194a310c1b58d6c839f02240e786cd0012373406780cd0c7e190c06083a31d7e2ea451b46cd839e033c066863f0c86030404486750cd20e8c5d781cb066a1b344d1834d175200246da8dbd1b5a36941cb83071741268e0e586d113451b3633a8669039e030406780cd0c8618fc5d781cb0d992b3e7538acf1be12ebe04483a306f6212c5d4c045174b1794039472981120e8c27241cf8112073c78f834d1e661aec35b83a31d7e0e5c3948ac98d6e2ff460586bb1ef215845fd922717fd28de78f8f330d72330a500c28501511dbe0eb893b12661cdc21a876e93931c3405e48718cea19a479d886d8a660b1415d81510669212e35d86b9050e069c425834d10da21c42998ec5159e3822438c6b717fa29b41cb826b1bd121b635b8eaf1bee3cec0c685331239212e35b8f111be63aac791818d072e14cc499437b80121adc6dc8dbd1b5a15f41a6837a839f073c778834d01123bd435d86b707463a9c1cb8bfd0a661ca4784483988de4792162c6750cd20cb41cf82ba839f02240e786d10d761adc1d182c502f21ca624291f28dcb14442c6417981d6017c0dc807909ca0d340f087450e122054394874d04a609948e086e5031205e40ba80f922311d1623780bd01d22b22372c0eb2379139635d85890d6e3c447558f23072e14cc65242c581120e8c35d86b70cea19a435c8467034e0b14242857f0b06163427286cd866a212a162c6bb0d6e1624162834d10da10de2998c42858b1aec2c48f111be63aac22783971909073e36881b900f200246da8db91b7a017c074846f017a1c343f48773069a06e400486bb0d6e36b441c8397090a15fc2c18ded0b1a0c1c2728da48113022406380cd035a073c7478e971d0201f402f829d058a1c4c74f926104ae097c23b8e7d1bca099401e844f0496036473c42c585721b920e7c089019a031c00482c51b8a073c51b8f16839f02241628f5d139231bc2fe8437039e28040048dc5018245dc315cf5d0d761ae46fe8467034e113c0c68958886f072c21b42c58112033406380090cea19a44e486cd058a3734780862b066a39a41838745146e3c7a3a2cf0100be3dec03c81ad069a) (ReplayFast.packedGroup 6 0x204c40187950e3e1cf40e3874103121c2407a8e29091a039470c4741837a27c41ca80810d6e06148ee80f3060e04cc78284d91e111cf64f8839501021adc8ab8187031203cc384471380fa1d12384c1bd0e0e1c2c40988030e621c7c09883071dea3a9c8f68e74864f27c47248e59036603941cb915883070aec0b58215086a01f436889f1072a020400486b71b6a36f48cd8da51b5a0c1c0de8397017a1c1c385881310061cc438f80ff1b42040c8f5818481ff03d4098401781fe022400b8f5d1e8605ac91780091b8a189407781571c6203d4039840d1d6e06c49338f17054a0c9c2378183042a17f42ff8c6e83070174181833702620b9c38d864510263dfa00bc0ff24ce02244f8816b0cea19a435c801707420cbc0c18215069e2b4c1448709003e484c07686cd80e618ae2108162802f022407f801715a600a488481c70cd227c4339816b042a1c2400f80c102ba13d40d680810d6e061435d85890c5639a47bb8f7909b22f4c61d83731ab518ae039840d03120a9493389f102da38b450f805d0d9a0b9c1c8862b08de01f4073915a8e1303fc93380091b9a36e40b685fd1bb118ae75585fd1d91005e00b80ef0c560222366c6450d9a3aac2fe92be8d9b11bc03e80e724dd0e4e1c98f228c5f00ac1f8401781fe02240048dcd02da376400492671b7217f423b829913e2369402e8dad036601f4152824f017a1c2440a874d0f1618bc0c1826504aa005c0ef843b1b62113c9108d9c8c5f1c343f48773053200246d681b306060e441be86c51baa071c90743898012370207fc08907123d740048dc501021aec35b80ff04ae0a8c1318029030a06ac0ab8f4281ff01f475b816b245e06c44f8839501fe0c9c23780bd0e0e204c3988f43036200246e281571c6218b60cb81d482f305e415d4389811227c433a8669066a0e24077862ba25a189602380810d761adc3dc44e581de44b20bcc4331cba05e41838ef882f305e45da44378c960b92217c1ff20f90e5602e805f1ca10e260b5821513e2020400486b71b6a37346d68da500be0a7403e81b3060e02546ec84770bfa36e490c926104ae0a8c13182651b62367401480d9007a092c8848433038e2f7c3628dd4812b01f402f80090552093c23780bd0e16200c3a080950456076c0f082631b71025615492d68113022493380950bfe1c4a1bfc1e506f70acc36a4349805a0fc20b6c2a50b9645aa04ac16d1eba02249338f17012a0d2463785fd1e5600246e286bb0d6e1ae4327864718ce35e40b78f430ee2261a1a4d2671e2e1aec35b89e1090a16247b185330692310a0b6c09507460224933800902da37347998ebf1e3e28dc1cb834d008a03ac6058c0515924a847bd861b0c52301c5d28c0286e3079410841cf827a044a0b6c089012a0e8c0b69267039e0dfc1a6837106f644b435d86b7018203148f9437f8d72193c7888f271d560e5c3238345180d0dee2728389069a3cec76283970c5d0dc635d86b70d72011c02291b900964624234891d124a10cc48b41cf81120acc04a83a302da499c35d86b913c2032c0628485109601142e58073046610a40f28461140105b693380091b7a0dec95086cc812b02547ae808924ce3c5c0e78c6f0bfa00246e280ef1d6e1aec35c862b008a01cc21584290b1a11847ac844d1a2902560b6837f072a00246e680ef0112073c7bd92671e3e06e471682a5158e02541b88473017a10bc21b439580ba0e54734443781de0a94384870d102a1fa43a6877324ae10dc708442fa4ce3c7c0048dcd03b6077c1198ee300922e921bfc08924ce2b1c0e7842f06fd12260108404886f0d3407781b9054a0e4416d8ded243e0c0c5d2801f15a5025607782a524ce1aec35b86b905ce0b941d0809505120114039833702ba08dc2c683fd0af510be15284890c390dfe0dc92671c5a00246ec8db908ee17f41a6887f06fe0b1640a8709049e02f20e7c16d01120a94242927a82db0224933816d1eba3c5c7b185330bfe1cf20b6c08924ce05b47bc8f1f069a17fc8958f7a82db457c04482a524ce2b1c0e78ad701de0b14173926702da01240f28ba504650b168af9267158e0e8404a816d858a3b14073846f0d7616244f7816d058a3e14791834d0bfa077c43f920504b10b1635d85890d6e14cc1c489dd1e4d073e2ff808882db1adc7688ee9069a10da04ac337069d022604a8e9701123a3c3688e87074639e41cb816d058a3a7c7438e8f0cea19a435c864f0c8e073c19a8395839646ba162ce8f1d0211bc03e82c501ca06cc02f80bd0e1a1fa43b9870710261d5c1cb92c10ebe09941ca8e85010641fa1cac0091b520744126826b06f2301c6f2821f01d62ea460142c5890a19142e4863882db022404a8e8f1d021b447438e7901ca3a5c03e81b300be3a745ee80bd0e0e204c39883971cf203940ec409582da02247ae80791d6e06bc04a921d058a3cac75b80e51df6017c1488c6f07461ae43278647085e020c1ca825f04c609940f38abd23a90e5606680d1072910be072805f052202f438488150e9a3c5c0f085fd04aa48fc51c42c59eba3d8c2998c6f1e561aec35b86b90c9e16243238d68812b02541624399855e190a129c04900e502562428f2b1d6e03940d78efb0522017c0048dc500f21d1438388130df60e5406680c10c8618fc5d48ba51bfa00c4024818d089e))) (q (ReplayFast.packedGroup 6 0x10545ed42578c2a0a120e8c29301ca0e5c165409580f606e41a6809502e9060e30a846082f306e402f830724b1025604a825881fb15fc2c084a90a8d02563b4872c81271f0c3ba4089802e19d4334808913e21b62044c01701122adc153838f012644bc0639241003e01f40d681c9039a498412b8265225a00240bc8da48127022404980171a3e0e240228ab72259024e04981d1002e0a9c044838f039a347c35d86b7034e025407e896d231205642c38d6681fb005c1c781cd01f90256004857d0129024e00b80891a3e024c00b82a71c420e3a049d19704a1022600b82a706ca1aec33086750cd2022419881c90716060c0498257225e069c16d814b2312054c0a286b51032454c15d80fd1d150aee35b897312de25c430d90748127060c334867501120cc415d80930d76069c0a5918922a50aee07786690cea0cc435d82bb2376470215dc01703920a9c077807f01a6011433a867104f601cc0fb813d07ea00ba049c0170cd219d40448331039246bc35d81a7030619a433a808906621ae40498de508ce1624227832712a9024e35d8017034e060c15386690cea022419881c907161adc15d809307263b12049c6bb034e1adc04983938a6620c4193c14b2311024e0658f230726024c70442c58eee1e4215dc0170cd219d4044833103920a9c0c180ef01a63c542fe848321f9060e0448388812718fc0c682db106a209a044c303002e0a9c03e86bb07364a441c589a1039a0224049818324c2095c89781a704ca0aec0bc41838606024c00b82a707360e2c06080c725221aec33a86710d7219cc0c182c5008a4884039815703ee0694089802f014e0f4423042c5802e0e6c35d81a70577055c8c491ac83070c0c0498017054e0e6c1c581cd01824a444d0839500fa00246da8dd51b7211d414b81e105c2099412a82c50e9902560048dad03a21aec35b81a71b3a06344b640938112005c153839b07160734063929113420e5403e83650d7602549308257225e49040d38265003e05e4383815723ba462438d871f1026200c37d872b012639e48b986fc8127099403e81831bca113c049418380fa03e40bb92630866024e06c809282f300246d48dad0afa36c46ce80f9007a063406c808d02ee1bec05ec8130e4d025600b82a707360e2c94889a1018e02540e680cf017a17f493e90fc817b1aec35b8e851e4614cc0ae81570b0e0694942896a812b00246da8db9052e17f404a8dd88113005c153839b07160734067929113420e5435b8e511c8a39243818e71223211d405e808919520d4462440bd802e4a44153839b0716073472291191c921aec35b8257034e37840c6893306a22472044c07d1caa287c14b86430b76039c898822a802f02f47a58089002e02f41c4816b0cea19a44f8832f042a0e7c0c18f4302f20aec93384488577022400b80bd0712060c312816b0cea19a44f8832f042a0e7c04086bb0d6e1ae415d843502f2499c3859109030a033406081c70462079414280a90356056419387091d651c2e31289f10052040c11881630186061e21580728307022431280bd13e21aec35c8187018201cc38392130306058a383c6bb0d72119a0c3c0890c4a02f44f880810d761adc35c9157030e040c0d5816301d601cc0c1c42708c102f600b808902d600240c19267089202f49178dc51eba3adc795805d0362055c03e80e51c6203d40ae8f610e0e071c7b1873d0e151c1e044816b245e3adc00b8f2b1eba06c402e926708921c1c8ab40bd802e0e8c04489f100121aec3348673017a37347998ebf1cd2055c072839702ba3ddc38681c71ef2161c27a84d919391c367bb89f11cd238dc07a805d1d7e39948ab818903a61cd4401871f0266135c26c88191ef102f600b818324ce11241d18089017a055c0ae832700ba06f438680cd038e1cf43848e191d863b1407a84d90e411c2633489f10ce613d435d8587037a1c4c07283970e111cf623a92d08e13017403e80810d6e1c240c2818922b51c4e79b8f3b09b2327461d836b1ab51c2602e802901e608c4181870902611c36044801724ce112419381bd00ba020435b818701e611bc38687130e431c2409947139d86135c26c88191d891c3604491570312005c9338449064e06f402e807d0e1a03941cb915a8e1b022402e801724ce11240b58e290bfe3b5410a830301fe1c2639087e90e1a1c4a193c07d002e499c22483a3011227c47248e59072e1c2419385ff25311c2693388950bfe287a05ec07d13e200246de919b1b4a36b402e81bd072e1c246d080f5017a071c6ea847522b102f600489f11b4a017403e86b722ae06240e987350e6e200c3f4871f0e1a04cc05e84d708da11d42c18dd48e1300246dc8dbd0d72484c6ce828704d60d0c5324183802e02244f8816b00120e540c1922f1b8a3d7477d8eb71e5606c40ab807d01ca0a4471880f502ba3d843849157038e3d8c238870b89b24b32384ceb71df60a440d883950e0f0624368c0e500fa453c41c4183811227c41ca80170012060c6e68f011e66399475f8e6902ae0c1c07283971c6e1bcc07f4183811227c433a8669066a005c1d182bb0da205ac10a839500fa10d419381bd0306030406a873d0179060e044801713e219d4334833507460aec0b58215086a060c0ab815d0c4a10cc039840d13e20e54368807d064e06f438987070e16) (q (ReplayFast.packedGroup 6 0x1b2e34f869b0d960d4c1ab8351163223e419e83a1074a0a9c1c781cd16fa30f629487a18aae161a365c69b16020d841ac892318060cf4757869b0d3a30f463281150d0a049c1d08c2f06ca126425f87a120e63a8c3654eaf8d3613dc5808c5306c2248c755c5570b193a9e19e83a1074a0a9c16c838f038a07240d1816302be027429580729d471a7461e8c650abe15846238c530a96162274fc55309993a7625485449d2f040c0bf4e938c361b22747c6690d853a2e25184cc9d0f0cf435a4e85876610123e2c5a90f8a1f821f9c6b70d850fa61f4802107e53a0633886c29cfb014422b83ad07d539e62a684a3099d39c640390d89cdb48a43e585a90cae12f2734c499245212f2732c6810d85398625184d29cbb1a941974e5987ba395625084d09ca30f7426a4e4d8942133a724c3e10b71181630d86049c8b1a940a2850b09e9390640786ac9c7b0ab41c54e37900e1ab2095c12b09a538c62ce859b005d38b625185429c530b5496e4e25824e133a710c2db074521f60ad81a490c7218c1a9887c9c330b6c3274e1583ce0972708c07d00f63822706c8090fc138262c986069c070ab490d4dfd80fa11dc3c44df7803a082a6f9c55d2182034c03f81a69be30eac9364ded9e3616fa5d4c1d3175202326f4c051014d379602982109bc300ec02e80d91baa03fc6ecc2490df537560ca808c9ba31a041084dcda462024c1bc4dc98aae06aa6e2c54b0aaa060400e80a69b8301140534dbd838604240bf4db98c2a11a26dac0c5018618fa6d8c5270b1536b60468ba903a936a60778da58096422a6d0c1bd060e04c26cec4a90a9615bc2a14a39875613c451c4831852e07844184d7b81ba00fc22980909aef01240c34d71806e01a22ebc02b020a041c20585d38ba6175c33e45a38b4619f268ac559198b1a0c3614cc38ab61b0a660c3b7076a19f265ec07b0532458a654c55508c1328641e822482f30c1c0bc9141044531ae0ee8dfb18cf20f41114c3f8902102a602c47320be17245f84bef88e21e225efc1c901a52f76019841108a6019c5edd25b011d2f3e1cd838492df0a5c0f0807b00be46dc8fd896e886f0aa421b4bc3869a06e40ba4bbd839a2b5a5dbc507094243c25d9c5bb08092ebe0ea808f1753475c3994641890a19025d2c329064619f256bc2b521312b3e38b86fe95930b042464ac7882a01b455ed1f103a928e62408402946f19142f94a2588a6023a50fc559099d2806019806493df106c20149e18b92102a4eec133228208aa4e3c3ab07d5268e01683ec934319fc361498989b2075465081328c830ad4320497389760472405c26510150066223801892e30eac205496f84460c0c1c2496d89ae16ec205496b8ab21b0a492d1ef00d12256241887f87561012438c3ab08360fba40bc08d102e1bfa436d1ef00d9212e0d7818b006a0c9a41cc41500d920d61d583ee9063023491b825487630ec41d7867c904f06ec3c4481b80ca20664268740902f47bc03248158ab6069a409c49b078612f2405c1890149200e35985f686671d3c8ce874086570cac337833290031d4495b83788577016c15d424b80ee092a3ffc05f138d1ff61d990a6812b0a6404a47fb80f6495a3fcc0e325511fde23884928fdb0a4c96047eb80ee497207fc1b101fd1fa60d8926a8fc706c48d047dd80ee30fa3ecc297239515f6004857c8faf014c105400d801a48ca3e9c0c323011f3e35b909c80d3016c034406580b60192035c05b00d5019e02d806680db016c036417580f205d2111c05f0445024603b809084ab01ec12a417780f205da0bdc07902f5023603b808c887701f421d422780be089a115c05f0455089602f82248453017c114413980ba04e2099c05d026504d602e8134826f017409b413180ba04c221cc07d087110f603e843c811f01dc047425980f609623e6c80b0ff91f1e40587d68f5b202c3d647c590161f323c9c8170f251b5e40186d68f6b200c3da471790061c5a3c4c81323c51b3e40986ce8ef3204c3c447678ef21d9a3d7c7c70f5d1e9e3e387a68f0f1f1c3c347c38fee1f8a3e0c7f70fb11e163fb87848f731fdc3e746db90361b6a3dbc81b0fb91e7e40d87d28eef1ddc3f647918eee1f123c5c7770f6d1e0e3bb879e8efb1ddc3c147758f861faa3b9c7e90f811cde3f487368da720543694771902a1df239dc8150e751976400865c8edf1ffc32e46db8ff2197200cc6db00311b5e36b80188da71b4c00c46cf8d9e0062193c0df00b60c9a3b4c05b035e038411e803503160c9a3a6c2ad04c51d1602f91268e8303e402e91448e7b020c85f425b8106096a221c085088502b603f80ac815301fc0544445810a1112131c08304c50976041825c84bf020c12f426181060982267c683099d151635b85448a8f1adc2a345438d6e150a053c07f014d029603f80a4815701fc05545b98d0216e226ac68309a9134634184d0899b1a0c26644d38d06134a35ac67f0d690606040818082ff02040bf4185810206122a4c6b70a91022621680888e5b020c920472780124762390c3b3213d1c7e024908c8e3700246ec471380123752386c0091ba11c2e0048dcc8e1300246e44707801236f2381c0091b711bf60048db48db300246d84625801236b2224c0091b4910d60048da087a300246ce4395801236a21c9c0091b890c9e92f80648577) (ReplayFast.packedGroup 6 0x1ba425e520f81c208f414887891e021bbc0028064a41307843ff51c7852e471a635c23b18d5481679d90f8a3ff183c36151fda3f608928d8c239236147e60d881d8886310c438151f581121c2a8f9c6a923db1b6c402409583c202523c3c787101d47ae2fc85f70b3216e28f4c29d0e1d47962ac8e4c959f0654567445f88be1b0a8f1c2490261477634386c6a3b30c1c14e8ebea3a71854051846a9ec706dc7b151d18a9a1b0a567c08f159e04728e7c03900ce0f343b886f0a39716442d451c585b60e928e0c2ed23813e8e11c823b1f45470e93f82cca38316447598697227946f63b883caa37709d417051b98aa21b0a813c23d0476409a4b5c60d12d546ce3528cc0a3630a443ff51af8aa206aa8d6c1dd053e08928d5c48d124b24943cc51a98efe1e328d3d0a1080946962418404a34717443f751a185624b1a8cfc0c50186190a8ccc457232f0eb4221453d8a7a441a8c9d0ef0461462e299817aa31306dc07c8138a30f01740df9230a30702fc1d68055005d460629f90b2a2ff0a5c1155179821a13b40a4517786b22c128b5d16b0cf945ce2aa8588a2db069c6e48103220d45ae23f83bb08891ef63e187bca2c70cdc1d0515f84660094069515d900e1f2c2d4515b89421a9433e5157894a0fb28a9c6590601453e1e391458b2616a28a1c5570b11438e1e285a88cab19543dc85ab0ca2196435590e3060119563b1880d0602195435551378c0244dc363513b84a20ad431d5139878e39b2898c1a7034a013405447c58c36164c3e28600a25718642cb8600a24f185405182868c5f0074317511d8a3a39e2834d03d209617f48284ca18a461ad2423cca100d12116422911d108d3e160fe85b09bdb087c6f645138a263e0a7bcc2970f1121161aa88448cbb1974437c7a7097921a63d3865c90bf182c361482b8aba119a3b3c82b0ecd21161a9884490ab01fc00d8083004a0844144482b90be20aa416c07f01060a1c1418613213d204628c84cc8ecf0cf4434886f224e211c3b38f7910591d9e83481f91f0a045442a82ed06021d9c4089118a24f0d5488e481580fe020440a511d86be215288cc68d0d55444e2a985051c9943f631a8775246143c61b99074a1d7021403f8466a18b07f485fc5930b5542be2198600a03340847f78307203141562198534a07f0214040854d215d21a643488889feb093421990551fea0c1c81f50af8946151a834c07f010602048348288a15b374414450a78512427e00d8025042141fe83f86aaa13b09f4172507f8dd6204243cd07f10f220ae1ab83531055426604280810952151a845c03300ce496c3ee507f90f2217e82f835310bd41a636081a6a0bf01fc04090c490d30d4c43448799ef220b403f8081034e155c43c4f8580fe02040d14f838d3a1ad27bfc0c9017e0b927bdc69d0a2e1ad27bcc36110a93dde15581ed04653dce42681309ed70a943f749fd80a202a24faca0d13fa0f144fa41f583e607d433e4f6780f60a3c91843af875e12841f885e107d52fc61d58bf09ec703e47804f61888a4b0c2a78e9c9ebb01f423a87889eb303b413b80a89e9707140bf4f438d1e1b2279fc48308113cee88988049e6f164c83e4f338b623cbe83d86aa9e57113c2268fc09c1b383430143118c921b9c4064309861219541884f278066113c0474f238eee1d5278fc5fd08753c6e15382e092e701044b94f178bfa18ca78ac083055a034a788c2b104613c3607a80f91f613c2608791069e0b0eac028845f0152184c1f84f0180ba4b3277dc057005d3bd62cf8ef18d4619f2056c5b90c22184c0564eed81a20314119801f00e53ba632382d09dc7070c08481489dbb138c76ac48108113a1623d8e849d7f06c48cf8136870b0714156838485d303b405442e385d2030c1714ea786e643aa376c55d014606aa365c69f0d961bb41a8835706a60d5475f8edd1daa23d47538a509dbb0d4c1ab83510d3e1a7434d86850cda2c6458888e915be2c542ab837305e214a42c384cf0abe2c3c86a8499163620742cb89ce9d7f2c8452e8ea712011bb675f869f0d961bb457e8ed5867a14a40b183a1074a0724762c2a7071d3afe37686cb0d3e0d8475f8ea71d893afe1af83611d9a3adc46846ed8dda0d6457e86ed06b20d7475b88e68ddb2ffc76a8af08d973afc37686cb06b22ffc75f86ed0d960d6476ac3611d6e244a365cedd1d7e1bb476a86cb022a1a7c34e86850cbe19a457c8add160a2bc41b7862106b60d743648a4311ce2074093922915ee126457e84c30aae1b0c30a861315ea0f2457f4edd9d7e1bb432f86691dba2bc41ad835d1486239c30786c30aae2bf276ecebf0dda197c334836106be0d644898a650c1e1b0c2ab8bfe9dab302c1ac8b089da32c241af8a7a9d9b2bf4764c35f14dd1bb6764833d07421a7c1d282a7071e073461e81c901820ae41b281251d7e1b2c34286b102ce01cc2f78c5b0dda315a764cebf1d920d84762c91f067a1a7c7624ec9867a3afc34f8afd1d8b0e841d282a7071e0734358858a9d87154c2c64ebf9d7e0cf41a983570d3e3b0c47a852907420e94153838f039a162a761c6cb1d7e0cf41aa83530d3e1a141d083a506ca0a9c15c838f039a30f452882db170a2e04376c6210dda1b2275fc35306ae0d444748b151d6f14a47554eb38b2216aa757c79f0f913a8e2c887cb0b55)))) (q (q (ReplayFast.packedGroup 6 0x23341ad88e8a70f1ee48a253858d121aaa9c1c6170c9d4e0627d8d52877700b401083baa6ff0344062937ea6fb0d749be48d986be236253fc35f14fd237e1af88de95130d7c544537f85c24c6a9bec36314890eee1dd83ad24b94dee2dc85eb07d54de602780a6a6ef0ae414253758c522c629b9c35911e94dc61b08b149ce339b4738536f91da0d74586536d866e0e7a9b5c1ff116d4da61e490b8a6cf0ecc9b2c47b08894d8e27d8964a67b126c8f64897872e1b1444b53358186031499e52dda5ba0d8493c52df86ae23aa49fc93f26692fd65fa92de825715641f1812a97eb0d641a98bf4a6c30d4c60c4c0786a6301a9afc35116014d7657e835116294d6e1a98c34a6b30d4c5ff535786a63022605c35318154d561ac8bfd86a62ff29a9cafb06a22c4a9a8c35318914d3e1768300a69b0f6c8e9534b895600ba9a4c35919254d1e2ae89a08d931a4c1b786c8a68b38a4327534386ae23ca8f6c5970d1247b2304c5970d1e18229a0c7a70fa14cfe23f82af267b098c01692c29013202440f533b89fe33b2677c4ff19dd4ce60e1810903014cde1de85b8927f0d841ac893ea66b23fc1ae8b1ea667201c35546058c0a1a1c95e532b900e1aba987d32b261d4cc61b08984a65f1a3c31086c6a65b164c95c4d439d66192411c85be9a7b01bc02c493b9a7a350a47dc93b11f534f63108d3ca6570d841ac894099f3186c3148cf8a653186c3148d849a7f186c3148d3e9723186c3148b90a64f13e45af5325895a19f2991ce6d100d4c861b08936a63f0cfc0af531d8042084298dc47f0c9d43b687684c4a6330d4c634531785b20a2a985d30b06a60d645fc530b95ee0d445874f3b86a22c22304d30b0c11350630c8d408d5b3cec35646098b2e18a430452e58c36438267ec3c72175325e64b92e499ef33dc67e53158c364412989c593139d4c4647e835d16394c3e480835d16410f961f2930d841216e2404c80921f14c2e3e687e09e8718847a14ebf80ba3afa984c68720f94bae97792ea884f058c213815ea60f2c5c1ae88f692634c1c1b0835912614c1e477835d161d23ee47d835d16354c16582835711f94c0e06180c104c600a40bf5301820604b297fcc530c52316a97ed2f925f70d841a9891ea5f32bf497bc35711e94bd6979891986a60d8448c52f391de0d5c57b52f1972218a45cf4c9786c2325a977c35906c20d4c489493b86b20d8449d4aef8d0e1a3457752ed95fe0d5c47b52eba5c24ba61ae835111cd4b9e19f8f4ca5cb2c0c1ab88faa5c323a41ab8af0a5bf2c2c1a88af2a5bb23ac1ab8af2a357038c8d5516d8aae45b2753c6931d4d36b606c8dac931306d44c44cbd837232f2563c0e3158d0aee07182baa543038c950528d81be4a32046c0e5011948ae06c922aa15b1af485652198d1e4862774c0e91dd14b6606f81d4a5af11c42b54179853a05e22ebc4830bad137634584dc95af01fc56b5227807a489a369c05f0da5462e0dd918aa2b71a0c8ad4a2581ba28926e2c5571b89375601d8dd497bb03745ee47fb85321fea3fbc0e70fed1fb607287ec8fd700cc3f548118aa62042958c1ef25614a5e02b9296a52311bc9485289854a4a2296ac1c724c548de01d9236a3a715748e952d3867a32828d0c1c9234143561b790d481ff017407f47dd81ae1f723e9c0ed0fa51f3e00487cea32301e435b807d23214b4635b81850056455406792c3038a005a29ec1c70a7949f62e3927c8dc7011437152cf867a3dea966cebb088a128c1d684d2a597121415780d2a59312042718df0a58f128c960c12709a521ce1ac835310e54afe1a98880a57b1f8495dc8090d554ae60ff85aaa56f141c26652b5854a08da3a3c7cb0e8d4ace014801d04214ac61898234a55f079411a52ad909a019a0e8c26703a14aae23f82af0c794aa624292a7839a15fa8bfc1e122fd4a96029812c89bb13ec24c84dc9b2f1a5434586911b2d33ee67b8cfb0c3233fa67bc6210c3633da951c6a509e20cc24f9c3c9078e27ca40bc033102d14f6088853c95af03ac56b52a1882a124a94ed141026d4a6e0ee829d044537060758dc0a533235c46f83c911b14a5e13a85b703ce083a94ac4a30a893a5e0e38e9684970374239824aa52716840174c5f97160d4c62f50e18d0e4382948c3a9089a10e2947c5c923491cf60f6873c902f035c40b528d836e4a2e8a68740a513172c11b5285a50a4a2446681ff11bd4a260fd81fd11ed4a1645888c5040222ca941c2e10c1e0b9a8ffc55723fd18ee64884fb196d18e631c80d10c7549f633586630ce219dc877927b854a08ca939c051014949b603c80f9036e1e3a8aec6890b22457435551eda3da1aaa935c55d035502360ca808ca4d3156426950e1a1c21b1a915c03b245546c60ee91b0a4c714fc0c0525f83620394780525d841616e292cc30307092ea606c8ba89f9f01dc03e8fcea423126c90852578cda19ec19a524188960faa91fce7907d50236138808ca47b1a2c720c4db0f5e390291bc195246d1b4e03d81e10da548de06c808ea4671a9419a522f8c2a0292915c195175d2b3e01d80d9159d1e1e3548787082d3e6e14882971f351f8e18387e2a44f09c40485223901a1aba22fc5670f221c9222ec45d08bd487e3708490a43b077411152198c4216f2374c6e90d5d485e310836f1e85485634586aca423) (q (ReplayFast.packedGroup 6 0x51ee028919f01521574a3d80d1019e0e2ca3c546ba8d60cfaa3dc051233e02a42ae8643056a51e600b86c2a8d704f40b04fa1a8d63e821f9c5b707e551de17c802e98872db41a98c42a41f0acc11950f5a1ea005a60ec05f241d0fce051860b0d02307473e83ad0ab60fcc843535986a24bfa604d35916292f0660483731781494616a823323ea1b0a60ec60b0d02307414294770ab6049c361801724a20692a3bc0510146271aa3ac35118b151ce0718c6aa1c34384902836b25fd307613b805101463074a38c60b0c9d4dd69ba8b1aa5ff4bfc62a546f86a231c2a36cc5b06a62e12a35c23f04723e5a60ec60b183a192c1424c1d8c161a04157839904c6033c23f802d1c7a005c66183ea8247156c835802f0246133a4e8c9d106a20d644d549d193a226b2599cc1d06a62ccaa34c55f10114d5e6ca93571a6930d6648835927dd309e61a8c27078630729add35b16b1519e0ac81a2a1d31a948745441a8ce0d64a2083c31669519e1ac8b48a5b7519c61b52118d5e4b6c90894409fb30dac57e48179f4e205c7ec4c91996e324427f8c78a6af13fc6795059a0b2415c1cb90129f43410c8138fa0963f2c7c1ac8351160d2c7e9ab8b1e9057028c4154bb186de0dac5d8546786a62d6aa32c5570349302e6058b20a8c7155c4d05461820a041c33e545f8ab606aa6dcc55d1b7151762a88542a8b70bbc1768baaa8b30d4c62c5457945e087c6c354558d1235829f9c6ab21f24fca4e8c35313a1514e5958b3d09162e02404c80923b951461b79104a5b74b6c656544f8aae1b0a555c2a305c92a5655584ff09f62a52555caab09fa2a4a647cc7509fa323aa26cb0b2897164c8714607848e181aa24c271102d181e2168606871b030c060838ca073409481c85fd2075511e1d58406a88b164c3004d4f893612646a7523986ca48e29f1c68d1e5d2a2e9f18a8a8623186c18890d8999f0f2466754438c3216f2a20cc9b06b22d6aa1fd235092150f62af858aa8770d7c5a454398ada1e5a2c1c0c50b0550de2948e86999f0f1c6675435878a3e12a19d0c3074950c6239829b13914a4e350867d0b3f167c94943d98c1a0f64230463b8c763272a17c4fb1ab526461ac835f13214e8e2c993a28d5b1a1c3565223a44616aaa16c3bd2575269e4e2835f134d50ae1af8b5a8f9b0bb434987cca85318342355427a46a1232911c7b9244550960748647052a47528f9c68d23e541ee354907b217d508e1e483c7199950864e487730acd4e9e9d38b6ca73b147c595409f813e49aa541ca8327394ff604280d2a6534ca49fe8d92a73308049cc499b83fe266aa0fcacd06be2e329dcd39906be4ee29ccd39914b950762ae93ca95132a2452b53e386b24f8a545ca8b1639506e1ac8b8ca833164c3014a8b86be2a2a122c7470489505e2cb86970c32505610f85bea82705340d247bd8f7a1802a08c02d09654e36869830ca197432c9c68b16a81f0f1c591537d95124df253fca7f161d432e1ad90caa81b29f41af8b0ca81733042055409a68216c22bfc4f5090215fa32ec5970cb94af634492bd2255501e23e8eba895712ac33e54058c364f52a01c42d077a1182a00c61b0d914ffe2458ceca7fb18646c446c78c361a4c36350f78d0e43dc9eb53fb88fa11129fcc3c32175006617a82f30032046a3a7c1df0dae1d3c9255233828a48ca83bc49b20ed4fde00f802d07d54e7e0a28ff89de31a042cc8ef09c1b38343554a8d951a4e7a161c2c327a91ba61af8aac89831ba426053f585da1a3418553f38d122e529f8cd6b093634ca9f7cb83165613fc5a753ed97a213fc5e453eb8dc6057a7fcd3ed27d63fe29f6cd251a6613f466953eb89f613fc66d4ff999e213e46ac47e39ff241347d3905720261f8c82c4bed8d0e1a343448beca4bb00b4010859b24b94fa62cb86190c054f9e526835b16214f964d6835b13154f8e52c835b16394f8607682e4a7bf06ac0758160a7bb034406282e497a71a2c3468bd2a7b7047438a81d490bf1a0442f53d9875a11129ebc61b23b94aee2ad81270a4213523f9d2bb0fe54f5618890f8a7a7120c2014a8386be0d64541453982d614e29e8c61121012aee1d690868f770d7c55d47ad89b61eb43dd53cf809a0292544c35915114f3609384d4a79718344d053c9840207fc4ce539fa73e2c7a9e3c6a30b4219f29e2c20103fe26929e1c5611ab14f061b18900a77f156c96053bd8ab2027c1f1846a933708044cd53bb8ac2354a9dcc1fd13894ede83d86a8a76b1a8433e53b383f6289a9d8c521099d4ebe07291b08777182c75d908708fe38641dd53ad8c1e38629c5c593085e279a797cf2f22894df69c58a5690df0f1c8a7886f0fa1234e469937ca71308040ff8990a6fb4df49c448d386b20d8446948df86c2237a873c55d21cd4eae9bf8eba951b0d64546472b80ae0fba0bac1750e561c5c08d539da73a2c529d4c6290d1e1b1a8f9c2ed23e54e9e1af8ab8a74b0f2473653a383fa41f29d0c3c9270f4e1c3d284bc951b0d7c546539f86b6296a9cec35b14a12a3e9ce835906be2a3a9ceca5d06b62c82506c1fb14194e6e525836311dd4e660ff89a6a72f0d8c47248f786c623da2e1c5c3043e26fa9cac79f10094e4e2c8868920f94e4617686970db54e3e1ac88f6a71b0d7c542538b86b62c6a9bad3751641234e1af88d2a713) (ReplayFast.packedGroup 6 0x9b432583a323720ad48ef4a73803e00b49bd426d8c1602541dd85dd0722062413686d3157e2b6481d90171fba06cc01e8273175109b63058095077615442ee818902ba1b4c56c8abf21f20d941368807274e0e8c91482d7233e097c9268fd317ba3e7a3e9cb7706a63132304ca0b043e34b22dac133001e1e221f9c0f502650eee16d828a86d30ad41c741d381be074a167c4330c1102561f986810c1602542ad86c30d6e19c41b48e4907760fcc340860b0ab61b0c00b86710b72014472482cf238a1f4c05442cf87e61a04305855b0d861b8c00b86710b720f5c36c85dd07361c1c21883930b6a3a0490082cf22010da6340860b012a156c36190d10ce6156c0ce85b709a50b3e2ad887c812b0fcc3058189059e17741b485510aae15740d0819f012a01441f5802d0726182c32e89fc812b182c2ee86e30b7219e42cd859d072602541d083a505ae49f40b4852d21d2057c0a1838e87270b6c14283418e9a0e8a04ad0870dc601fc13080950736193c8dc82b5019e0bf619b838e812b163c1d1864b24fa0e4419b809502c213dc29684d7072629cc17e834115b341d455fd2ff06a60d545284a73909635fc56d484b97da1aa440392290eb20d5455f42fd85fa0d065618a2f03f62e0a17ecbed21f2201c8cf93a70936273c17e834115f90e4e1c9807b04da3e4c80e8ffd201640cc7f88fe101be11bc14b81af01ee3c021c9cfdf1ff640247f790191f1e03dc74d426d86863b3204ac337072204bc0aa809504da4d5c9f7839310960d7c561484ba6ae2fb487c93ed100a0bb49c6439387262f9c1b98c5884db29cc13690071f56414c80a884b1fd509b6136834318b529ce8018f9d2082403c7f3884b8476212a136ca7304da0d0c5214a7384da0bfc1a18a731fd9025632280951ff24d5c9f78143218611b456c90211f2640747fe900b206640dc02d92a101be0a5c0d78dfd0f292b6656c839320463e3c2098cf095b30e4c5618d8d049a31621c9d3ed06e63b2204ad025203e40e47f18fff012a40d21b4c60b0bba1b8c34086c30ce20e2436c85b91cfa005c1cd870706d206940a68392886344bc218439382b6443a1b4ce7d002e451c74090b70146098421842cf87e61b8c30586810726155ca2785b707120da416744358bfa09521c9c5b724ea0fcc371860b0d02177421a81a1033a1b0c1c487030d6e19a4339839503120cdc0ad9413255e1c3422486fd1ff22b642bf84f5039a0e4a21ac5dd07e61b8c167855d086a0b6c1d185b50c16471419b838f019e190c70c4c4fa4521d641a9902716b62cd41e18b488eb330dc6278c1f102630a2369d459170516d615a93ac886b182c2da42cfa4ea013c1c8860b0c8a1a0436186b70e120e24381843500823cec105826501460b6c1dd8707002e1c2c147916107521bf40d2919b228e0b3c07986d30eb13cee0d28e81805a00a435b9107228e033c3f1d2c5002d0ee61dc84428b6b013c3f143f38b6a156c1f9860b0d023a0496386750d85302e60583591e753f669ac8fd89d03156c30586811d0216e2963c5b50ab60fcc03f804f258e081ca37819d20d6134a960d06b25814b1e02785b507e6082c01481e5258e51bc2ad86e3033a441c26984d5038a070c336944102bd51be2da945d8ab643429e6c55b27994b1e2ad92c6a883510419f50579f4e415c11e904c8b0703042c1544182aa0cd292ec6b7289d39760a290e91cba0ac41195211833a05a2613cc27220a2a328dcc2b50c8541662408404a0271a042585005a0ea0dac1ad8a6e9feb31c41b38bf28fc702a432ec0ed15a116d630585dd0b6a19743f14c2786a20d6c53947e38fc603b417080d1080919762da83f30c16497204ac0f7012916d6613859d0cba0274051807f0b6a05f401745b5984e16d4051865d184e421c2ce809d0bba1b8c30586811fea0a1492881a1033e101c33c867700fe00bc09f81129feb09dc7f4c2631b330abc327417d8aa205f2613c60b07e616e413d865d0bba1f8e8d2864e89631adc8dc417d896205f43f193fb0a8d1f8e2a8945d0a8a11140be90a08cbb0fcc2ee86e30c161a042cd85b90cba1f8ca2783890aae00ac19f858d0cd221f40aa914722120cd406687ee8fc730d432e860b0b360fcc2dc827b0bba1a043f183b321ea193a3f1c02d0dc61aec660864f241e3cfc35284e709e60e1c19f87e28ed34e0c83a465d8c16166c1f985b904f6028c2ee86810cea1974361855126363aea32ec02d00560bec3278675289e19bc175867b01461b8c30b90f5241e3cfc24185510342067c32180cd056a19742bf8315186a3fa48028fa720ae413480990590ed1197627b8d99181219747ec8b8306a6309a32ecfd91b1a361c69993f10d1e19727ecd07506b23f626cccc0b28824844a3743f38bba0fca6bfcbf318e236646918ff51afd2f0635194770cf92ec65d88bc0a90300d4033547ba58a513a813cb5b249a2de27d0cfa11f22409c80d4bf9961e0d4c5fc519f969e0d4c6164ad5818603041c5432da8ee0cb2568d19f0c9d0fce37183f300a251ec07680a908ae0b8415291f50aba217a55fca7b15b62b545598abf15a2298c178933ca8f70fcc305868128f639f41d6845713fa03149628cc2a8ef0bdca3b547b8c1651ec327547f8396059a539ca730c5229d2a3ec35314dd51ee1f9860b0d0251ea87ad0f50d85))) (q (ReplayFast.packedGroup 6 0x192c95542038e7e47ec39d875b0405465608181070a8945be2ad84d2a2cf128495b51618d7e06928a5c29d0451448e2ac84d4971728cc4e1820113492ba60fd81fd171529868918ae903f62982891c1ff03fa2902890c03700cd18fe15a863ea21f009c1f6510381f204ca880d27911d533162a98cc4a1eb11f429f9196a1c307b436a50d18ace03cc2978180a12f1a9c2fc45c78b8e19f2848d2d10729414e39b81d8a08300cc0334fe19fc2076281ac01d206940e61a98a76a06f0a548908ee8a06b00ac1f646f383621bcc098503383ba08923bec77d0e0940be07381d4a04f4acc0a45025921a230c10f8976a04707b41558230a04311ec1d9840aa03b49f47b585b8900710944015019875a4fea80bc05d00be0c3a80ac60f050934ee69d851d1b05403e1598236a01705140b3434981c2470c034421380ae0d24109500988de123a803c6b70aa22682802c62121e13f767ee8e92a007186c797844d28893f761b28fdc9b9b07042388dcc90431f04410480183820dd4801434b8c361a1c2cb910321f1078e1a581e31002492a801c0e908e2448a7efc5930f721f0c7ef85aa8faf186c3eb83a305724f5255fc057157d39a627d8e6897871f2c91485b105fe130a405cbc310161fea134c0e904d13ffe0ce818082e7016c0b94ffd8ba22fc21c5c03501ee062c06f81770716019a7fdd2b10816502c016831d04693fd60df84d907e53fc60da92d89fdf042496a4fed89760f2a7f5c54d25293fa607080689fcf1bd40334e258ab638927f1c55b024e4ec27f0d1f100cd1fce3f986489d671f2c3ef8eb31fbf50640fc8247050939a686c8e69100d3f7615c839e9a87164440e881f10421f2c3e386e71a853f668f78066811b00ec0464ee9852a3ba26dcc0a31b710f662ac83d887cb18541f24ad7839a2b5a7e9c35925d13eae06d92269bab03646ea4e498a963922745c54d1d153b3634f833b1d993e9e02f91d8980b01748ca446588de3012231c4650d82118a7cfc1b107e53e76208803900cd1d0e3a186f500ca001c1124f9380f23d8a7c7c04921ad3cee16c82d301a53c6e3e585b09d9b14a435a4e9d80aa0faa697d33b1a5d3a6e145828905a6098a6fbc097262d32de06680cf0c7d11a603f808508d1313e04080850a8d31360a3905909e929ce0a38330909704f4198481581d602a21c5d1750de109b60e6838a84134fb45f34095812a182c136855b1bee177410444a78946129c8834209909602545398c4d040e09b440a82090ab64b0253fd087002d29ce425826d012a156c1eb860b0d0216dc144828b0d863ddc6d486b7210e47d2136c5dd012a09b42ae860b08d6212c04a8e9b04db182c04a884b04da0a2c14381e7189d16ce9e18d6a84db212c04a8a7f04da3134425809514e509b62d9855704da51d465b4cc79fea331a2d9c0950c1616cc2ae846b109602542d98e9b8b6e15743058681189a309e5bb86c297db033c75d80168b67212c04a8c270b66081c3058c4f14e7081c30586810e3e49445f680cf144916ce626860b0512020c34085b314e6490c3614d978b3a29ca40bcda91f4e40bc40b823b2099309e13685510aae309c60485571fb1313e7f48286989b182c144828b0b720b542ce826289571a9425541cf823e073a613d357189e4caa53fc84b012a182c613802d0b6e29fa613c84b012a182c1f5801f041229fa56acd9728a92a365a7924d16d929fe144828b05aa098a425c26d151a313461384f710960254305868114fe513c5bb86731d3d29fe613826d15aa29fa73ec351148529fe5fa84ff14fd323e64784fb09fe31da724c56f1d39361e0398160984f1774340860b184e09b404a8d872122425c1ea937f28f5361e340860b184e4974305826d2756212c136860b0d0243d46c3864e9c3315bc2c34c2986a630a26fbc3e108d5361e1a094789aff1a849924c27984e09b45464a738c1629ca55fc085157d10c6383801708621b62613c26d151e09b42ee8d7f21c2309c36290049aff09b46044bfb86a62fea626c26d150530d605f80c905c12fb630586810d861adc9628ebb07aa11aa56ac35906a20d6c5214aa18546097a512c6c32492069a167c0d1059d212e2ad8557109609b461a484b8aae09b42ae855b0aa22a3c5508a8c8faf0d9483a46dd819a452a1a0cad51e350b3e06282e084db0254305868104da155ca2781a703560b3c36e8e2084db0254305868104da156c36183410c16156c16742ef807e2892167c6810d8619c45bb82ef0b7109b604a860b0d0209b416786c305de0d0616d916f07450bbe0d381ab1d021f5a167c26d012a0b3c30582db050e081c1a042cf85de0b3a369c1c5220d0b3e2ae85510bba1b4c1d08365059d1b4e2ae8551066e1b4c4258d948da715742a886d2975300a46fb426d812a182c340826d0d8619c42dc8b77834e06ac0408e8102061b7402a8017157f0eb401746d38da62a865508ecc9573305427f8c2c95434364403922906aa2ab45508a9710262ae23acd0870b360eb42dc426d8aba154430580950776177413683a106ca0b3c177cadb27dd0b3e3ac82ef1b1a316456182cf17050bbe55f910484db025413693ef0c160eec56d42cfa7e2345c6c38d6b049a0bbc1674adb86be51f2136c09504da182c1dd85510aba1d666ca86af100e48a43ac8ad986aa459a136c3370bba) (q (ReplayFast.packedGroup 6 0x7427286cc97a32f4433f947b27d92f46340867f27da13ec6c081ff145d2116340811916be2f4470d46cd85b6426c09e8da306061a049598daf01e619fc6d586cd081a17d432581b1026216ec6eb8723226a17446d9829f03ba08aa366cdab05b6426c18182dd01e6191436681010206368c6d381b702621c943c18844a13719fc19f8dbe908b047c42280e709292116015801d0d021a0c22583f1014e371c2298d9a8d9b36ac0738681256636bc16d82dd003a00ac011868305aa1914366864b1bae11cc4228797091e112c1f88dc7089a114c6e58d9b08fa4d6405348459bae367c01580230cce199413291c923ae37546cd82771b6e0a6c0ef82550bfa372c23e909b01a614fc09d81128d9b367c6d580e70d7e16246e987f70f321e6c8ce8737036a00740ea818b108a3a246df81090d99211634092b30cfe0cfc181813d01fe392c6d193ed02ba045c4228e6b28f713ec5c15479a46a123a75ec44f032a3af2a3acf771ed60a22856c02d004242b29bbc05126ed51be35f86810d060fa402b8467075a0fbaa2cc46b1bfe4d9c3ee844f1ed1510607191211f3a3b7a78bc29b1e2d4fc61b5836f17554f26087817e93d726b49c489eaa76f127426d53b381de4e9e02580728a1b155c2864fd18aae229a42ac60f10a93f2e1b293f49107032405f807f01060b9c143416f893213ec25f408b849a021403f80830102022c7e88fcb086605bc441533387ba459a3dec4330f7a14d2992c29918094c36416820aa4b71854840517d831a075283fc4c907dd0b0e30d82c29ccb3a142334d338c1e2682696c68b1a4b4edc8a247c588d6119c1de842d0f89327609386ec98931adc6244be18c2639925a3c61307ce4c32560c28901da029a4b4c6810d0621c479649658d7e1b9243cc3c92289211608c8e6b1f3e3b023edd25b0fb915e62bc8b588f171a0433f85f88dd71af4041807f050e2112304c0f5037e04ca2bcc3c9168d0c3e0128083003601fc8568844844f077411d82268613260c0ff88ca823313dc35f858d023213dc08a878b02c20c240a28b5e861313dc08a878b02c221e433f8169067e182408c830f0af21a0c9f784bb0d7e1a049bf830903564584376809d13722d7c0e1823f07f20fdc79d83f11e5915e6340832793722dec0fe8a50861f046430484bb022a13dc3c581610d0219fc3418327061e083476f92e908364fba193c4f70d7e05142c68b5e861f13dc35f858d0cfe046434193ef022a13dc3c58169067e0e4430484bb02c21afc9bf80350612062418781aa8613046427b81150f160584304867f0d064fbc5738b830d1a1a045bd887902d20cfc0978965264a050c1fc83fd1e762df41d1821f0b220d942e086eb06110c3e340868322c21bb404e8ee309e20fdc1f883268233182425d84f7022a1e2c0b081690d7e1a0433f8683022e04643ed833f07220c3c0d591611dc64ba42bc89690dda0274278832707560fc2193c6811dbe3dbc75c8dc704f608440da8f2d03ca0c9c11e8efc92d31a04341820d1dbe0144438457989ee05848b08ee30386042443c867f02d20cfc56083a312d21afc3328f3b220e15e423d8542958307e433f833f0d7a0e6c4b48e03050925a63408967a7924ecc56044b789e23b8a187c7db096e1e2c3048967022e13dc4b4830f25d2230a4b4c67f25d225f2187c4f7022a05841768117025e1a3483f830f043e4ba44bb83fd274d259e3ed84b70c12045c25d88bf12d2259c34681ff1e651f6e08a84f70f1605a419b8161028a1f6a5e8d17d14291f6e35f84f70b1a327225bc60909ee1afc2c684b709761a0433f8be117ce4ccc5f446e98d0219fc2f84609a7e213dc08a878b02c204bc0b486810cfe1a0c6928143028a0cfc43c8d331a562d3c5e8868d05da1824200907f061a0d941d18f3b0dd1182669686090b22170418786eb8dd61f6a692c6831a49505606f80668f171e2c21184f7022a1afc37181ab0b1a4e9e33f868327de045c4be84ff274d1e2e9f893ed2882505476b81511c9603d47cf871d0e4a0d1c3c594590dc637ac01d8195023951662068500a82b1a04a0a54558d02012410881e7041a1af4371871f050d51063408ea1282b0834024821103ce504e35e842309ca1b8c14353f189ee4ba29f6c6810d0634ac50581ff169d4f6e35f8584a6671a1c5e19332a27b44f42d453d5853e0a4479e53c383ba4ec61488224a757475c91b53a799a6045c4a4538d88ae0fc29bfc41b1b8d32761ac8c9ca6f7038c7ce4d27889618ba4b4c67f12d1259e340896716c125a65b4867f0d06349c08b8968a6ef1a043418834a6b3034c0e39160a677050c0b0532b8d0225d24b3c11712cd4c964dc811711854c5e1f48dc6a5ff1644344842ea5d31afc2c649658d0625945af81171a4940de0749036a58f1a8c19a52c187fa17e295bc697282938362cb86191c194aae1239376a52b0ae47ef4cc38d06330a93cc4e30e41268e00f89a287c315641f084cc9ce30f0c73843b989520ee292ec54f0a85494635c82850861492e02d80e1051e27226f2c1e51bc9474634186b723a1492607a81b127b546a61d4843b23520f3240ac0451029490e5388a4303fe263a913c7e3075a005a722c4a11c8948063438f2ea3b3453c27f93b6a227444c2a98505232f01542665055893a4152301c61b0c0518fe242863e8e7f) (ReplayFast.packedGroup 6 0x1afc08a816106363a247608f211e06037c14b8c6a9d2301ec9924de788e651aa2a2c71d23921fea243ceb101be044c1f882771e26077c02d864b1eaa11cc24386ef22423e7420693771e89121e14d807b04ca1d2c3c48255035a06d42fe813b1ea211f47a443f1822600dc16d848701c6019c377824907e237e433f833f0a8a0c0c6ed8e9102aa379c07f8dde9d2315146ed86bf1c0a3a2608c8e018b1a2f422a2c67f067e0c0c35f815b029a38146ef858d1d12379a1f8c0e3090e044c01b80670de2475c0308265211635ec225844f07e20b6c24382650fd606240718113006e019c37891d71af6422c3778249015e1afc33f8683067e0c0c7008545025a056c0a680550b1a3ae47b68e631d132f44703c1b1026d151624382650fd60624071908b089e112c089803700ce1bc48eb8d7b015e1afc3328e330a8a38d2700c18908961afc33281951d7a3ae42a2c3ad0a890fc634086831e8a3d241f483ad07e2015421281688fbb45ec3778dfa890f19fc340840d0bea192c08982db04ca038c20a8e01090e19fc34085f51bf6174433f8ef71e060cfc0ad81550606387c7278de11d49121e20a8411081a1a0434182650dde1bc43df91d70fba112c243844f07d23da47b6847b21661c8493c813b0a5e135c7b781ad0acd38062dd8e0b0ba237bc11d8dfb107a46b26f1c05707e1349e06b908a8a8b11149fd9087019e05fc2a24cc9809a04b2317c0510d021a0c3174819889a21142fe848f8f2e15b421d411385aa0b6c08980df01ae3a849108de682271a0433f860f0226123c206864b0bea206413d93771dbd2066206805b0d7e1a04341826510323b7c77583e9082a112c2338ee524f217444388ee71d960a7c6f58031049606d47504819881a1afc132827528de11ac78c8f71053651642e893670df63bf47b4874b03c210d2247c113015e1a0c132848f1032276c75c8dff0fd606240ca92a51c65276e02b86810d0621c24dec46d038e04ea40cc6831d423b7c6f587eb0312065470d872f80aa04b2247c1130d021a0c13d8edf00a2123c317c3ad2719123e089827b1dbe014413b8ecf00f63a8402d80af0d7e1a0434186650c8a3b84237848f00ce001401a8e1b025a06740c480a31cf6151c65e83e9035e3b6c453862f0e5e1c440bb829b0a663bac9548ee68c5f11bc3c192a1084a3b92247c46f0d021a0c37c87832542123c772844b084a0fa2089c2d505b6099432280390c5e044c13d841100ce47bc37c879910322114770481984f602bc32287830fee3b9c23e88191d76112c24a48198a5e14fc73d81af0d06019c1c586f51c361cdc026812d031240ba089c26505b60b543178039077a02bc35f86830c1e191423581131bd6104413a90ad00ce1be43c187f71c0e206424288451c02110c297853f1bc6069c0d7838b254a376a422c44d20112066705847327f6123c2268e0082270994208803902251b3637891d71af518be01c8ea1244210446f38113822635ea0bcc9bd06a6276a09dc68105ba183c7148f2900fe429a089cfd90dfd02be340867f05b6191495986cd015e04040818113067e056c181813b1dca392c73d8ea10e821c9485487830dea037c3408683082a5104693849482771b3407186830d0204ec317801d00560fbc206844b0d9a191489086f90f06125209dc6cd05b619fc089833f060602bc081810101c604ec0bc8e911cc61d0485486f5082a44820bcc2db0cfe044c19f8303015e056c08086cd01e61afc09d841322421bbc37c82490f0616345e8813502cb19143258e7308e64a8209dc2db0cfe044c19f8303015e056c08181010d9a3a649738e6b10324482089c6cd01c602bc08086cd0d02044c0118e2908da0184015801d0d0619140b3841f07de3d147ce84110df21e0c2494113815e040472d81031d121a049598ed70d9a018401486bf0cca0b5408981cd0a8a3ac406f816702ca3d147ce813b0dde07741248ef70e820c0c569416580560074340868308320fba09dc6cd015e1a049598ed702063a2475880df00f200dc02d80f31f3a1bbc36783a921623d22089ce5b0cbe199c1978f4104623bdc11d81dd02f102be16a8029015e199c332813b0226071432f82db0cfe1b34030815f067e187419a40af815e1b3434092b300520b540b2813d02aa04241188eb122c23a2476b8e2b1dee062c11d82ff1165059634092b30d9a02bc0118e2901c600ac00e864502ca107c23686810d060fbc76f84111f3a1be43c1848f089a11ec77041658cce199408982db01e61a0436680af004638a4071802b003a1a0c307841f07de1a0433f864b0bea059442286ef1bf63e742e88efc908b19fc34085f50b761afc3bc884508f6120420085d108c23bfc7838efd089a4a442088cc90ac23342422d17b049208ec6d08227235a471c1818f65070a3c920b2c5bb1ce6398c7ce85d10dde393c8bd823b235902be42286cd00c21a0495980f305b63b9401b90ff060604f40b28e6b015e04c485486f525ce038c03352e78d9a00ac00e86810d0610341f784111ed902be18180b7015e06f46358f5f062e3c0a87fc67f25cd211636680610046197c33284f7108a4cec09f90ff1c51211636682db09ee1afc2c68844a8d7038c20a84930582019a422c06110894fb676b8e2b26b32f4408c484589ee1a04959867f108a2f44a358ed68d9b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x211a387c70f1f5d2f367d881af1f652eee1cb8fbe97733ecc0d781b51f6212dc7e34bb19a3e3efa532c0df1f651f9e15084730806101426b84f10b763f1c36281c10c6a4b5c3b987e6937b05447de492588364a3a418c0970355202e09d835506b62bc23decbeb19760d9c63047298e522eec1b98c008e530dbc1b58bac89cf139c26f867c8c5f13ac27790ee8a8b2ec466343f197720dcc5ff437b8b22170216ecedf08a637aa16ac35314d108266dd83971b85061e35284f482cb12743de413b86b20d7c1a98a648227114c2268fc281ff038c4928844815f044c0578dab01fe02bc09d815d1c2e1ca4760413b815e3ac207fc0af02ae3ac2057c113015e19fc34182dd05b6191407f8303067e426c09d8047029601cc0968e5b081a06240d880e7205e1ce43c18493092a11bc22593671e9104ee16d867f01fe0c0c19f8e2b04ca04ec6fc8dd50e021cdc0ca811321361afc34081651cb6054c87f858d02324fb481784d7035a409a0b2c195007606c46d6413b85b619fc07f8303067e38ac089909b0d7e0b7413d86e3008a3b5c4539359030e43fa07fc11305b609940b282d50412426c6d180e703620dec0af8d9f062e378407a80ff1b86366c38e827704f647246db8daf03be3a443fd846d08e2369c09d81c71ba50dee089820905aa368c0b280af0c1e1744a3a81b101ce1a0c664819d03124a2c6d3420982ca0dec10482dd0c1e061c022926705110dee024837085ab08240898153090d082635f858d06f60b540b283f102963d34104806f06e24fb2104c67f0d064e7c10443f186f60b5416e8163008e44b216ac2d502cd0dee0b28113015e1a0433f82db0c1e0cfc18d831706f6368c0b08dc31bca36bc1f885d128e90fc6341826504ee33246db819d03be15146d3437b82ae059416d867f067e0c6c3178e0f03620c5c7178e39015e197c33282dd0c1e0dec26b84f5026e120438e919d027647248ba8735038e40bc709818d01f2376c13b804507e2388c0ed880a8c5f055c33f82db02ca0cfc18b831b04ca19143948e6b0c5e3d7c0d880f501fe09dc13d86e30e3a1c947908ee5081a47243c181df0ff63a6407387f71d2226f47be47298232135c1bdc6bf0cfe1a0c2c684231ff10916241824486e31a041b8424586f61764016840a82cb044c13281651b663bdc0ab81511c3e393c6f087291bdd05960898165048a0b54243c1551b7d0b5616d81132136050409d846d028a19fc34182650c8a373c9748ff9081a039c2498dbf0f2e05348eb8d9f1baa4d646cd827b1b5d09160b2814b02a238ac0b282db0296054c974815102260b547a686bf057209949ac8ed7244209d40d58df91e2603640ca8dd5007620c499586ff23f61d1412290be82cb059402f81130d7e19fc34182650c8a121c5e68da31b3606c403b80d91bc2367c0ad8dcf0b1a192c6eb829f08e63afc90f84d708a6377e9bf8ff8979b0594243815702ba099431786bf035619fc341858d179a377c70781950232256c27d897c979b1afc2c6805f04ca06c45e68ddb0c9636a42728e3f1c6600c414f845304952f3616e826526b237849068dea8c5f38147358de11c71121e08986bf0cbe199c16e82db0c1e0994198909b1bf2396c6f08e2b008e01cc453841d08d63d142298bcc87e301fc35f80450dc6055c20e802f22c20ecc2308dc082cb09ec13b8113090e0fc40b28dae890f09dc089865f0cce0b6c198816521350fc61f882770c96390c08981650d7e368c6db848700f6039c239815b1d7e38046e744879b4636dc6cf81b100f6039c23980f518090fc632582770226375c0b2c0452825044e057867f05b6044c1f88277090e0cfc1818165062e0c6431780df0c9638d46358e43852e0a7c7924e3581be016c7778e4f1c6a3c2c03d81b1215250c271ac6831c9e03fc3a08e1f1cfe0674664462f890e0b6c33f833f02ca0c5c18183f104ee044c7548ea5052e51ca0b2c4870cfe0b6c0b281550c5e391c0ad8e1701ea3ad40de8e53067e0c0c32580e31d8e11cc748462f9ca601ec243816502aa0fc4089803700b6037c3178e5f03660a643258e7308e646dc8f780671f3a10349bb8e628c5f037c0898e5303be121c0b2815b07e209940d88e431c5e0a6403d805b0c9638fc2399271236e47248f782551f3a17f4719862f1c69390e06f81130cce197c16d867f090e0cfc0b28155066a0c0c01b86811c8603fa729c6670cbe0b6c33f8487067e05940aa833502b60c0c1f88277022600dc3408e531c463aa407f80df1c8742a437a8067081a17442fa416585b619fc243833f06060fc413b811300c202bc3418e891d7a05846648189033a05947418e53251a3aa20b2c3f100c219fc16d8487022609dc19f8e891d7a058434180af19920674181826503be059475a8e470a8a39da0b2c3f100c219fc16d8487022609dc19f8e891d7a058434180af199206740c4830302ca397c9468e8c82cb044c0ef83f100c219fc16d848702c21a0c0578cc9033a0cfc181826502ca39ac74c85458a8a1d020b2c11303be0fc403081610d0602bc664819d04ca3b3c72187fb0eaa1e0c0b24ecf83660fc4030867f05b6121c0b08683015e33240c4833f0606044c35f92d90e6a467470081369d7b0c0c0a6831b1c2e388c7178e1f01be0a646354e8985b619fc243833f06060fc413b811300c2) (q (ReplayFast.packedGroup 6 0x3684379872515921e0c3228495031f112c9b340b58a923ecc05a8fbf039207140e68faf1f623c347e3843f1f8a063c4c4443f8e7e3b1a05ac549087e1cfc7c380b51f6607447db805f035a0a744e48737109a3ebc0e58fc70b8e19140ec8ac9818203341c8839705ce3eea426c1d11f6e017c2a480b5035a0a748db91fb060e08ac0098c04816b15240e88fb7019e01f403c80b51f863ec41d981c3038a071c7d78fbf1f8e3a0c26b84d9080610847e2473f8a9207447db873f00f2000c0078fb1038607147d78fbf255a368239fc54903a23edc067884d1f9217245f88fc11e320a5c1488fb91f761cfc7ce811315913c66067884d1f9217245f88fc10a9207447db805f035a3c4e8db8ccba3de3e72426c549087e07447db805f035a033c14f91b725c647bc11d8f9d00ce3ed47e08031000a0eac20d85b7080621c41f684d723ca3c043a0c4e91f5d15260738fb2887f16ec21f8f8708463ecc0e88fb7019e10142048e8507560ed426b8fc308c601f479581431f5e3e9c7df81c5039a3ec42a48fc70a66332a21fc74103a23edc14e8221043a3efc426843e8e8316ec067874117e23f023a0c1d11f6e017c0d680391f3a1d04377821f04921e2403c800f1f6204c40e18fae9df7467439a902f06ba0762777c30725353af60ae8fc49c9f11e423a8fc91f860ecc947484d909a01b23a0c1d11f6e017c0d6918d00f23ec40e181c50e811fbe0fa82628e831c3c7df463d81ca3eca21fc1c9038a1d047d741d183a218f47c38e0f087d18f677781d11f66037c02d81cb1f8e07247df87ef035a01948f7863d20463ee42388e528c7b383c0e8c63d03a121467008fbe83a33ebc0e88fb28c7b36dc42841d19f0e1fbc06f8e4f1f923bec0f281ed1f6a3ee401b80650dde1bdc12486df1d7a3efc0e8863c9d7b06b40e28ebd1e1a04ca727cf8708e6393c777c0371dde3ed2727c7ef236a037c0d68e4f00ca003c7b94e4f80b61fbc0d680df236a206c8c68fb1054207147df4851887e37746ed816306260c746608e7e887f033421f82308fdf1fbc2e880cd087e08ca3f7c0cd1f0e17443f782371f6a393c7d78fbd062e21447d94efb819a1b5231ec63d1f753afe2a984d290a303344288f8701be3efc06780cd1bba376c7778fb5047e3eec7de863d1f920a842e882331eee3fec7dc84d70c5e01ec7e384791d7d18f606780cd0c96172c31e4eef819a468a773d02300f63ee2767c27505c93b1e6db8f869d7b172c26b802d1d6b120c2054bb185363f241478fbb0b962ec2754c1c90291369e23787e7875210ea31acfc90c8e11cc07485bb051a034426b83fd0fce3ebc02e81bd1d063edc1558fb91ece1dd431886350bfa1b147e18fc71b4e42c2741c1bd00ba0c1c4ee91b723ce47ec009822a93bb003c00889dc8fcf0ffc3f34da79c56135c2788faf0b7614fc7d88da71f760a347414da7851a0a941538fb71f7e07841838da69d0703a47c94da7845645048c447d99f5e06fc7e381b71f6216ec26b81e11d063efc1538fbb056a3f2435080d1019237746ed83ff1b4e3f0c2fe87d91f6a07ac017810f21493a0e14681bd1d05264e2dd8fc5051a012c02b8f871f6a038c20a91210dde45ec4c98fb905563edc11d903293273ed42dd82471d4a3edc1528fbb0506099c11f89929d4b077c14b823b044920f641e8068976303bc7c38fb301aa030c5d88fb71d523a941194ea981aa03bc7c38fb317623edc061823301aa03bc7c38fb3005a06c402d80c5080a102c20684d722421bbc37a91ef04921cdc729813723f23efc181839107193a966ee8ddb08de11c47e18fc70c5e40825d8c1b1052e08ec63591e906062ec47de4e9989ae3ecc28a816109e23f1c2b5c471036a15aa748c1b51f653a3603880f09d1313c47e345c788e249ba1dcc53d039a120478a80d5055a37746ed83b91f7603bc9308f871f6a171c7db8c6b06062f3c7de45c7a0463ddc35183210b8d0ee624081cd1e2a0ee47e1853f26690ee624081cd1e2a01743688189260501260248fb504723eec4de8fbd01de3ecc0ae805f00963f04010928f1f920a7c1dc4e83860e4a7411543b99f5e06c47e280e71d06103c2398fc30e4211ec74284d70d423e4c7d885b5091a112c8c083b909e916d63cc8795233a16d2741c46f00fa039c2118da500e63f047958021251e3f2473f8fb700be0a7c7de815d02a23f147d7840f0362422273fc4230ba23bb42024e7781de034a739cfb300de0c0c02d806101aa3f140b4831b066e0c647db8fbf053a06cc3c48c6b00f6000c7da8fb928d609d432282e29cbf06cc14987889ca701ec14c91b680df01bc72f832d82aa3ef2037c151028a11bc2398fc31f9202141d990210e42394c35185d900de0cb272fc14508da37746ed8169063e0c542398fc91cb71724a054e5388da021423884731f8e3f241d9840300e22ef2727c23b1c873ef418d8fb69c7f0ec477d4e35851a0a3c14882951f723edc8708fc89c5f0e6c7de4e2b88e63f2221fc43f018a108c01685d10809388e36292d69c27099c11c82cc9c1f0c6c7de42558536095479186309c030c5c7de47418e823ec26f2c07b241137861818dd59f72370e1c28fb09b6f05747de47d98472099c3ec4da78a7e42c2663c29100be1ffc8ea81db03c2099412d8fb897d73ecc07881b3177a3efa423c0030022) (ReplayFast.packedGroup 6 0x3e1c0588fb7021a3eec09cc63d1f3a3ff47e0410d805204341528138816306e47c3811121521bd43919135081a214409f817b1f7602c408641b982221c943c1840d083a10847d98fc11f8a213444c8fbb021a1cfc715417b8836072209fc23d1536001c111411182123ebc7278110826b04247d780f309ae04d2088c1091f5e03cc098410d82123ebc02e885101e600ac08882a5054e0a8c7db8fbf1f7206f403d810d0a9246da088c1091f5e2144079802b004602d46ee8ddb01a639dc06a8f871f6606c40988c05215201e400186f51f62019c0878111081a429209cc4730daa3f22086d19d23f604e44b6917e82132144079802b02123ec403c81b90ea204fc7e482a9056a0abc1598fbb1f7e3ee47db863d069a017c0868e0f1f8e37ec7e1918b08ea4592086c13f1f9204340858ec6827f04340858ddd1bb6428c0bd81b9027e3eec1528fb700be04247d8875100f221445d49271137a29947c3417b82123ec40dc813f1f760a9c7df82a31f720d341528fb703c21d44068885101e600ac8e4917504b205ec2fe852f25863f0a09fc13f1f6e00a4085810d1bba376c7de831b0baa08d209fc1b90186007409f823d225a3e1a09fc63d0ea206e406881091f6201e401585db1f8e11e409f8f870ff616ec5e6c42308091fee31e80c3236248347da413f8ea2017c0848fb100f221448db91ef03720344015813f00da103420145db83720434085802b0bb51fb67d986470fd9176e06885da8ea304245e645db9bba376c27890a3081506e60dc8fbf016a0e3c18c8fbc83731d44086810b1bba376c2e9802b0ea215240848fb100f221440dc85db1f6e017c75292310ea603cc01482631f72078465e83630ff53a967078fc708ea3f0c6fdcdfb1d69383e2788eb48ea315247e48751027e04247d8807910a206e42ed8fb700be2ea438882c50056383c7e39021080e3f0c20d853325223f02707c02b187d2ea6085810908f211dc7e38fc3216a40823a8cfc90b7604247d881b90bb63edc02f88510052098c7dc81e1069a1d443fd8fbd04ca05447c384731bca08ec5d48fb48ea301e442880f30ea247248c7927102f611dc29790b11f85176e7078ea48bab17542ed867c9d4b00a411848519d4a0a3401482311d4a3c347e482a110a13c36752828d00521b52763cddd1bb6174a752cfb7052e3ee4146802904c537ee23f8f60977307045dc83191f7d13ce7428f8708e2152420d8fc11f3a3a4437786f90f7e1e0c2b387f90a5e112c85944a980b611c42a48f1283e313946ee8ddb0c5e3f1c0f781f109ce3f147e481ed1f720a6c03d84730a9200b400f8dfb080a3ff420684231f823e1c02d848f216212a487784f31f5e06fc789448f88e63f0c089884d0bfa0ea42474dfb9f923ee414d807b0a92031423d83f91f8617f437080731f0d1b86239805b082a33b46ce8cfb19fe338424985650dc11396016840b20423ad4203846d1f863f242728fb703da3ee42fe842308363e1c7e08f2b0752123c3fc44e588da13923eec1b50b8d1396206842308363e1c7e08f2b075200e43fc91ab0f2e08ec2b68fb50876079c2fe8fb88773076c016801f1bba376c2dd83b906060bdc9e3822f09da3edc272829f04563e1c8bd86ef0a923e746fd8fc11f6a16dc20d89a307de100c39084c701a20314233864d21390ee62dd8029003e02d46ee8ddb0a920ee47d7814922f21a840fa81eb21de3ee47da8fb709ca3e1c3ee8ea4877316ec1dc8e4f0a92076c01280b5053e3b1c03d807d1f723f0c15181e708f63ed473b8f8704761f741124ec7853e0174239854903b602d48db91fb04560c1c7de8fbf054e2f3a727c1b11f65379e0de91ef00ba15247298fb90dde003c3c4829d1f6e172c7bb4da1837a01742a485d907621bbc8f78249026e04c426b800f17d609147e443b18a9237746ed8f9d1f820ec4033840d082a3f1493e85d109ce101a2ecc1bd00ba15240018005006e04c47da919d1ed617647e48beb88e60a848db4bbb80be3ee403d86ef0f122b267df81b31f652a6e11e8fe891331e44206854911323f1c23881b50fee1234323844b1f9242cc2e4852f2042135c2b348999f82108c44c8f871f9200e43238de6913310342a484830572108c2e48bf11f0e03c47e08f9d0dea1be439b8783109a02145f58bbd17760762426c5491f86044c237848c8e7f120c05a82a91cee006c27246d189b2017c03e81b508e2152405a82910da21c447b18f0103121e448688fb08de7135c2978566886b0a6c21a41d183a2125601084e51f7638d47d980e507663f0c03e83ab1f8200ac231811308de36dc7e2840f091a22643cb87950ada1e2472f9291035e3efc29786d31f61074682c81d1077317447db41d18902100c2788faf09d6135c82c85bb1f6602d46ee8ddb03a215242e285c91f920a7c7c98e8307723ec47df8049010201cc5e08a9a877341642dd84810806135c2788faf036212547df85491bca3e4c7dc83b91f61074623981d0892b0c1c94e914a83a34a3c7e440b583a23e1c05a840d01823ef40ae8fc5274e103c7e041d1816a10342a481d11f6e033c20a84111f8a3f045f88df1259216ec2e484d709d23f1c7e48faf1c9e0a7c7418f931f7e07147d8443f924a07267ce8fc0816b07447db80b508e23f1c0e68fbf03963ebc1838fb3038e3c342378fc30a92))) (q (ReplayFast.packedGroup 6 0xa9c31b825906e63efa12ac43b05463ee40f08fbd1f76016405a80b915920a9c1cd80d300ea0b9c17080851f9219141328fc30bfa095221dc2a31f72078414b80491f0e3ef42a48fbb00b2016c068846d090211ec2418fc71f863f2421b8bb9037e3eba21bc5fd00f61c4491887770ea618c421a864504ca0b92151c0491f0e10ec7de823b1f6a15247dd805b016a3ca41518437252e120423d84830c8a0e6c7e08fc71f863f247d98fbf082201f414f81b30b8d10ee2a48fbb00b202d47de843f1e5210ec236848108f6120c7da8fc71f863f240ee807d235a0a7c89a848f0ffd10fe7de85491f7601640248f8700b602d47dc807b052e471c8fd9135091210fc069846d090248c47e3848f9772461c7d7443f9f720214420843f1f8512267dc807b0a9201247c3805b05520a9c7e48fbf15922faa21fc5c91f9217f4421443b9f7601247c380b51e520a8c94b847b0c8a3f047e180ff8072104407f42a385463b3a21bc2a323750df6811834f0511044e208811301fe0ea403586190dde1de421d405980b201d47e484891f6e16ec1be8e851f8611dc03e829f00923e1c02d80b50a9210dc1518f2905c2120413a8fc71f6a08ec01b8e91231910de2a4805900ea3f242448fb70b760df47428fc308ee01f414f80491f0e3ee40f085fd074e3f041d58bf1080e41641678fc704ca10d437087531f8a461c3a043a78bfa11dc01c841102260ea48d488190b4a28da1bec40d09123edc02c80751f920a7c20d8fc1086e02d47948fb900923e1c01c854909123edc23983a7010a034c153837c874f11cc2a480491f0e3f0c08983a90bfa10ec665878c80b312247db85bb016a0164322864b05ae0b6c7e4829f074e103420d8fc1086e3ca40698fb9010a123a21bc48108f63f1c7e1807d07e90e9e2a480b508e601247c3805b092a3a142408fc31f8e01f47178fbf0d8a070438887771e2e2a847dc405989123edc2dd80491f0e016421b82e51f92034414682a705463ee45f88fc1007210fc2028e85074e3f0c23b80491f0e15242088cfb103110fe0248f87081a1524239837d977610fa02cc4891f6e16ec0248f8700b602d4169854906fa106c7e0803900b23ee403d829703c20fd47e3848101a6020401380851f62102c7e184f108de0ea49368fae87eb106c7e080491f0e3a4425440598836012405880b504ea3ca402c83f507f21394850437d85a616ec2448fb7016a3a1424a848106fa120c7e4437d9f8e3f0c237807d0a920e440248f8700b60a7c7178fbf0d8a0704918809306fa087c51f8a3c892b034c0138404891316ec024831d1f0d089e113803710790ede877823284cf3a247d741f184ce0b320e8c0731dda1222024c0491f92108c24a928e809311cc30b80491f7638d42a48fb3137a3ebc0d884231f7a07447db81f100f601f403c8fb91f863ec43908e8509ae16ec4ee8e831f7e0c0c70141f1884618742a48473137a3ebc02e80491f7638d47d981b10e221e4430b8fbd03a23edc2118647243e112c0f88fc30e421bcc85941f180923eec4de8faf1f661b4475e41d1884637746ed85d11cfe3bb495881f1076e1024255823480933ef46d48fc101de108c039815d00423f1420781d11cfe162c024461d83a23f1a024c9f900923eda2edc1f10c3904e618e84811bba376c7dd85db0816135c278862f1f5e04e43778249046a08cc18182b1026e06f47df45db8bb63f1420a8549005a0e9c1d583b31f823f0c2378f77241e3ee47e486471031176e20f8edc863b4ad4189cfbd06060c6c18b831d06263ebc6d08fbe8bab00dc21fd4151f650d3611e863d10d907261d5863d0926191c4928fc882233f0401c8415047a044407f8fc30df21e0c23d8e8517e222647d941b99f5e06f4387417b8756249209ac61505c904261528108821b06d47ae41099c0208c2058c1091f5e393c0848faf016206e47db8fbd060e3efc0bd8f87026a04342dd830310a202d40e4834d179e3eea1a6c1091f5e05ec7c38135021a16ec42880f3005618f411e834d09061d0c854813309ae100c206884725c50d36428863d026a04342dd817b1f0e08f46f28fb902123ebc05883071f7e0c0c21f8cc7069a01e41c88dc2887f191c7e4434d8c7a331c168801123fa1d6a0e4c2a7055a3eec7dc863d047a37920dcc5d1021905ee2118109005600740e88073018a100c85584ad1b6e13d209fc4711f8d04d608684730b923f22086c1091f5e393c08641118c8a191c3208fc8821b00ac086840b021204d47c3854909ae3ebc0798133022242a423986f5087e3f2209ac02b021a2f32088c02b021a1014206840b09ae04247d7885101e604cc78090a900063f9a086c1091f5e2144079846d090211ec7e38fc3037e01f42a48f010a9204247d7805d08da12047e381bf10a211ec7e1807d0f121bbc01584d709b2101c7e2841908423f047ce8f86816302c42408fc702123ebc23681bf0a9203cc428847b1f8601f460240b1805602c420285bb080621442a481111f8e138c7e281d11f0e04fc09a84151f761c8c854810d226a1bd47db8067000e08aa09fc02b0162100c0888fc709c63f1442881350e4642a489a84150dea04e409f8fb68223152401580b1080a16ec20184ad09ae04247d7885101e637746ed81bf08e2479c03c89dd1f623edc08785d48163044485486f50372) (q (ReplayFast.packedGroup 6 0x4360378faf00b23ecc0d880d5018a01247c3805b0f1246343778005007220e47808fc11f8a135c6f84075802201bc7d7805901aa03140248f8700b608f411d8fbb1f6a3ef41cd8fb3036201d43c486ef1f3a04347e080051e02135c088c3ab13dd01d60378faf1f6606c403d80791bc201d2086c05901aa03140248f871f3a019c7e084150b6e015c7e288710a1637c2008c06f1f5e016406a80c500923e1c02d8fbf037a00447dd81111f6e0c1c635810d1f6904460088fbb02223efc09cc0491f0e0d3c7da803700b20c740378faf037a035402d8ad3204607bc7dc85cf1ca647bc1d84011822201247c38011047e08f40b98fb503ca3eda008c05901aa01247c3806f1f5e3efc0de801123d23eda008c11100923e1c00880371f6a079402c80c3046100460378faf1f7e06f40248f8700b6016406a918d02223efc0378faf00b2030c03d800300223ee409c8fb503ce05cc09f86ef22f606e43fa8fb683730c1c111417380b2030c0248f87047a08c47db413f80b2035402480651f0d04e6088806f1f5e3efc0248f87047e04e47db8307107d04e6773811182223edc024805901e201241898f8682230c0c0378faf1f7e06f402c80d5018a01247c3805b23d231ac11e8fb51f76043603a8789236e301437791fb00263e741158fc10b762fc203ac05900de3ebc06a80491f0e01ec0078fb902624a5c8548fc10dea3e72037c075028a01bc03a80491f0e04347db831d0d4204e2086c0591f6601d42788fc7036a11c42748fc500923e1c20a858b0222035402d810d02e60ff44fc8bc9113e04fa0b9ca2917c6218c09fc21b0f11043602c8fb300ea13a4278858b1f8e044426b80d500923e1c02d85bb09e63f0c086821d0442272a09cc05900ea030c6ee8ddb09da464a088c06f00ea01247c38ddd1bb604447db831d0d4204e47e284e121de2b4c0888e42827301d402c80491f0e01bc0888fb7063a1a8437780d5017e02c46ee8ddb082a17547ce8fb51f820d3c0f283251c7d04463d886ef00b23ecc03a84d701aa01247c3811104763ed47de81551f8a1054a0a8f9d0a0200c47e084b5022716dc438411180b201d406a804903723e1a03ac32d016202d40a48059018a01246ee8ddb00ea3f240b4831f062a396a03ac07500df01bc7dd407580923e1c7e28415016202d40a4805901aa031405f8ddd1bb605a418f83151ce6502c66086ef077200bc018806680df012402c82b901e1016609c805909023a447e3405980923e1c02c80751f6e08f409c806f1f5e06f47df80b5036e3ec404081bf1f8e2ef47e486471e2a3ee408882910c7a04fc37786f722f61b7c8e382cd1c2616ec1328fb52216102a037c11100de016403a8fb7052201247c3823d016202d40a48303027e1bbc8bd8745044608a47dc80070b76020c810897101a63f0c7e082af02263f2209fc11100923e1c02c80751f6e08f431e806b00da3f04206922c822301247c3805900ea3edc11e863d016a04fc7df8f151f7204442dd91c722f61bbc0b981b989d220e47e2417380923e1c02c80751f6e08f405a813f1f7e3c547dc81110b76471c8bd86ef00d63f041fe81391f5e06dc0df8fb11f8e020427584e301a6264c3ec4111827e3efc09c80491f0e016403a8fb7047a18f40b98faf037e3f1c2718fc5082a01b45f8811082e7135c03780751f6e016431e80491f0e13a42788fc51f8e1054279834d1f861e6424681c91e5504fe09c81bd0382099a09cc06f00b201d47db829100923e1c11e863d016a04fc7dc808302723f0401c841100d605cc42386ef0dee01f400885bb22f61efc36f8fc31d0a4084111847b1e2a034c7df82af1f923ba41b78e98827304fc7dc808300de016403a8fb7052201247c3823d0c7a016c05a83ab027246dc03e8fc308f63c540698fbf055e06e42dd8635108e09562068720837301f47e1847b17e104e609f8fb90106016405a81390372101478a80d308063efc1578634837301247c3805b00b218f403a8fb7052211ec7e1823d09023f1c7ae875709063f2432382d1072204fc7dc80b5037238f47df41b980b201d47db82910c7a01247c3805b08f63f0c11e84811f8e3d743ab84830fda3f2209fc06f00b201d47db829100923e1c11e863d00b602d403d81e11bca3d9c8db85bb0ea61dd48f7806b1f820eac09c8e85234a10147e18fc901a217f4323903704b218cc1c8836b12de3efa09cc0491f0e016403a8fb7081a0d32035c039082201aa037c4711f8e016403a8fb7052218f40248f87047a01bc0dc8fbf08e611bc7e48fc3010a2ef2037c0b1016a01bc0a484f1027d01d609c807505563ee41598fc901a2016431e80491f0e3ff42e88fc11d0a0e9c7e1413980ea0a341558fb900f601247c385d107ea04e47e341f1851e07c203ac5d10bb6174405a848322bd01660248f871f7601647db85d1063901667dd80b508760164239846f1f923f0c15493fc80b3095421d82a31f720a5c03d80491f0e3ef42a48fbb00b2016c05a91b723f645fc18184371f920aa403a876701a510de7dd805905463ee414b854900923e1c02d825500f646dc8fd917f06061c443c8843b016202d421b8fc3010a034c1538fbf060e3ebc0a484d709e2388c7e344379f7601641518fb9052e15240248f8700b6095403d91b723f645fc91887530e221ddc0f084370bfa) (ReplayFast.packedGroup 6 0x1df23f6c5dd0f8d1f662458d0a8f8f358c1e28d0a8f6351dc1c74121824204a4017478d8e86148c285851d09ee19ec85e877724d20ef43becd6304ea35246968d668eef15642648129024e118c91784608d3b06bc34e44a98d1e12a214bc55b052d0e2e0d7838a862b00e418a476780f6492a134c47304d105f6014817c8cc711346d3422f8a4208ba317c6630c5d1d6e132880a8eaf1834654475381ae41023a8c2db20291d1e29392e88e8b141c72c470f8d4e1c3a1ddc60f07751d0e2a68e2c8e831284889473f838644a21c9c60f07251c8e239942488cb11b4232417d803a05f238ac12728bd1c3e3438ad48de7155445346e185ee4f1a36ac45f07e51b4639084668d67014c86b469d81b245f2342c1b7220518fe23a844d252250e43fc463d80a20eb422b83ec8c6f071478a4635855e3852319c1c10d8a43f2317c66b0cf219c415546238852474a30ec2b1046d176e2908e508bb34c8c35745d58c1e330a2e7c6990b22171e10f85c0868b0d145bf45c385721fca2b9c60f05b609b41dd450d8ab6459a255c189192d0f7e30691d0845f04a41ef84d083ef08bc0fb4345895615cc1a28b99286e23ea255c345173214342af84ab172e1a1434f869b15da2e6c5c7932f0c42207c3e385c28ae70d1475b8b988ae31a3c3108d43265d0dae28e8e24868b2e6c286855f10ca43e4902880706ca1db4581836b16360e8c1aa834514ae15c479d85770ae6171a2b8c50d0abe15d42b885c796ca433c5b945b38e42060a2d5c4ff1025149634d8e868a1b12ac5cb85891b621554597848b168513ce2c892b68957325c255914289c30f249b493410b5112ae2798b99095621942d9864f09c2149459785ab16aa13ec5b285750aee14342e345ab89c213dc761452589c213dc2798b9909fa13fc5b285ab16a913862798b9909c220143d4855f0baa14942b985770b9d17562798b9909c220143d4855f0aea15c42e7cb6516e61a2c9db4525895616cc3278865218614922d9c6170b65171e86188fa8b672e6c2799469173116ae25585530d0613cc5cc857509422e6c26690f91732157c402907321ca0d9491386c28a4b38a49be44f38abe13cc34e8b9b137e178c5c785e9170e149430b85770aea12ac432943716360d6c9a28a568a4b1644766943715da2c6c95b882121a913ce2f18b6509e6146c5aa84990a4a2cbc27b855f171e437c3d592290bd233f45c344f38bde2cbc27985e9170d13ce5b284f3168615262aa858c89e7178c5c785910d2a438c3e4879f0b8226fc10f8ecd15d9139627f8e708957183c25544e1a1b22e6a255d24714ad080e11c81dd04e2036c01e82028953165c31485be892b326c08b8940891f17ac04a44898ab2133221fc07b240d10ee02a907e886f1414205c56f0b150ede2cc93b4865f0cbc19882b1076d0fd61a98a7887c300fc1e5877d011d0bf619d8f7a84db0834108860f250d088624282b5044207340d3826d0c7e020417e943287730d4c4ef43b198360d4c598426d856a09b21d3c48523710c960d881d4844315442ab92a8830b11f4110417f82fe06140e38542802311dc008431f863e0c94502436f9982100a1a6cb23065b0f24592432593ea0c7c1e189fa863f27cc4fa431d8c36506218ac4131fe247c4a0a4313a05e1c544b94307820e4d2a171c60f23a10b3608181808597013405342ab9982101a151c5231b290a5e2a9829706c22e1214bc55312fd09d62d98d9484cf1f2c3b091530b55096e2ac93ca84b30f242d4422b87c649a2114c747217d088e30a828a84430eb4961421d85b60e7a0f7c077051e09ac8ea41ed89420f820e9c50b1c99072630985b8827304e461d41b98916308a0b9c3ed00a206aa09fc717023904e61a98b5e821b13ec9b441099e5e03c61de91d28177197c74740b586aa2bf2059c1cd0b0102c630a882a80eb11c40e0878880df115c55d405982063ffa024c0e717dd00461d48f1e800f001c18180b300ea3eda003c04900b203c40598fb7000e01bc7d7805901763efc0088fb917623ed40f28108802302ec7df80b31f6e00440378faf00923e1c02c80d5016202d40f6810d1f62206c01880371f6a09d410540bb80b202cc7db801100de3ebc0248f87000e02ec05b80d5054217647e480650dde379c8f1410d9e96096c8838551106102ce7de806f1f5e01247c3805901aa02cc7da8037000e0a747df82911f760e6c00880b1016a0434181881b1f623d2c8d79106821b0cfc35981608167001c14e8fbf05223eec1cd82971f720a7c0598fc88023001c0248f8700223edc148829f053a0a5c11d8fbb1f923efc7dc8fb51f7a0e6c059c64b04ea0b8a008c007017601247c380b31f7e0a4c7dd83130271001e003806f009211cc7e4846f1f860ecc947841f02c1001e00880071f6e02ce700807580b2030c412400780ea01bc7d7805901aa01247c3810d1f7602cc1c880070dea1bdc39b86df1f660b2c0d8836303a5001e03a805901aa01247c38065027e000c00340b380ea00440598007027f01bc7278fae800f04347dd807500de3ebc02c80d5018a01247c3805b0f1246dc8c68c1d0dde47ec00384d700da08942068622816701bc7d7805901aa01247c3807b00f202cc7dc8fb124b2446a086c075002201bc7d7805901aa01247c38fb30362446c7de83030736043403d80791ba9)))) (q (q (ReplayFast.packedGroup 6 0xd544c549c586a627125ccc99b136d2e3e34186b7094619f2432d20306891eb61428865050d1b7605786dc899f465c26747418e8214141f687ac96ff0d4c6284af386a63182425c2f9109529e61ae8361162d28a61c180d2942b04548b74a05852603a46e649f587923cba4e5d0d327e924560d48b328f4314143d641a9835244041ab81a914091ab61d283a11d8a07348a141a9835229e492a8c171832164c34389ca83532cbc5fa81a916fe4954356837313e61e8427b89bc8f431a34753855f22e627d41a98a3f16451ab635683651c4228a2356cb8f0d5a157c8a1469399ba158466d45a7814615740d341a996664b745bf81a9146e169c1a98b3516621a4c27b812702e51a4e1b986928b4f169c0d4417382e6028ca2f45a7965e30520d4cb33035228541a98b3516622b841b985a70d274c541a245a789ee26f49f741a9946e305c6078c1b17462bcc60f869306c20bb487c8915100e20140d48c130b4e13dc27d8ab9182215bc3d045a78fbe28fc7368c0d077a36e42168c190c3651120d4c76d09361b6c5e185a7077a0f2413381a918192e5e30d89fa835304540d44b8f89ee2ae460f89bd937a48120d4c55d03512e1e0fa82609397272c5794b7f95c20d4c5d147b78f921edca0c424d849a382226ac4d5089e11347ea44d5a0b6114c7eb41738ab6133c26a84a502e52dce36983a2935f26bc4e94b65850a0a2407682e696ab19ec1b74b43838a0692597c55b06d6049c28e85870a7a069258dc36112912c0e581836106c6291a581c8eb06be2352055c0ed01552bb6219906295ab1f5495b4ac98fbe1f52496caa1125a0d845854aa186b20d744754a9798e6043463b4a7986a62caa532c2470572449a52ec65704b1295e30a89a0947f4e9471b453983fe47020d4c0a31b7206a42168538946f28dc51449af86a626ba51bc35506a6291a514ca6706be2bca50ac35325bd281648a836115e5280630a80a3051127ee37392950c9127e61a9834493ef00a4a0849f586a62c924f9c353165927be66b8ccf19e927761e48c74939710bc4e943d387a612224dfc597288526f62af87a0932708e46d949878a9a39824b8d17b0dde2a6a0bbc0f90a5e05da4b7c613198525b634486190fe5088e051822291ef06d40ea48df847e3e6226dc8df11ee294a156c2ad09b5105e2c8841692d7156c26a49678c3218024b1c7c1256d253e0238072925f14442c5432792ce0c9a493cdc123b615540c1484390862db2492ccef1a61004622580109237186c69142978d160a5a048c46f089e123491a809091ff14642a984d489a30484268489f89f6285244cc4730c8e124a3c2d2a50e5e16e22d6c5910f4a105e3dc87850f8216b420b823b0b8121c619d869f194121b63448e0c90cb013c1084777a6de0d643bb486386ae0d4c47f447fa0e23642222c47f088907462118e7f0ba200b40e880c30465214604192ca904f01e4413484d89b21a12423c59103fe16b2421cb850ac22d7a420d3bb1b0518062268600907f416484a483d89fe2a5a41cc36106be4782415c1fd03fe2972412d2c10be1068e0d191af0e7d208e03d828f236d207e0e3847d221200ac962481b88ce49cc23048138b22438a405c4a10a1613344058e448f7b14540a281630f7a00a408283fd1cb9202e1d590588fff12840e9850b02420eac26647fb8036443a3fac1f903911fbe19f8162850701fc14147ed852203a49bd823d23851f1e4b184ff129d1ef60a281632016011c096411380ae044a3d7c0d714011eb62508e9e8f5717145f8478d85ce0a0a3bec679065d1dde1b0892e8edf0a7414c903c8e870d844c34729838a4f222fdc7290f79136e33786670cea19ec3f7449da60a0a8e1a98361124d05fe0858ea8827305fc2a340cb8a3a51b427b851d0a161484390840309021d0c06582f7054604e45e990d9100a1ea4621849d0ac2136a175c2eb15f20d5c47842eb86c20d4c48d42a38a161484390840309021d0c065840705ee0314291850b0a4214746b58d8d1ab233c45f3849d0d320a8c6c090bd0bba41946c842a38a3a14842918cf105d619ec2c9876f0f7216a487183bd1a2e1ddc93442978d1a1a1c5ea40cb8efa142c29084030196048439085230a3a13dc17582a30f8e1e34345849d052e33cc3d68561217a136c67493130f550a5e3be851d0a42142c291840301960484151878d093a1a2c27b87c7080e1c84175867b096a17ec14b84d3077a1ebc69d859322791ebe85e85dd1a32122c6c945fb893a1a2c2b084db0f561ebc3b689cf104647742fd90668f1b13dc3e384070e4219ec6ad8cdb0d0e1e346a990bd0bba34242458d568f1b34941de83c524d23422348c68312d50a8e6c68721080612043a184f705d61fb424e827505461a443c684db1a2e1eac85e93131b011fb6620835316d11f1e6c78d550ac21a1c24e8e408f1b12743c647ad99e2336c6798ced199a1a1c24e85610f1b1eb482a477d8efa142c29084030e4212043a184070a4613dc3c68ce719b2339434587c719c2177466f907b13ee07fc59447c78e86338c9728ce08f1b1df428585210806032c090872109021d0c20385230a3a13dc6b68d491ad61d0c33d8d670f1a17749728d688f1b358c69683bd24d21f1a3bec50b0a42100c39084810e86031420385230a3a1e3466e84f70fb235a466e87ed0bba) (q (ReplayFast.packedGroup 6 0x2ce400c868d04a61aac40687c112d617741ae85c696732d2c00c43058d1a1aac40287a9101a1f0459b8b39060a2d025a5c6a7091d2c463718da9051523f61ae88fc9503094c00c8a81152f176c7e94a8192d6094c4f4c35115f9171e47c85c7116520c61ae88f487832f5404a401984a620c41e0835900322d8427d8b5080331a3435588070fbe1f2c2c98f2f20fa38441de804303f227a427d82591672006430393e693d31a342c9907d1e5e010c35588070fbe384400c8987969613f45928fd1105331845a743c19062094c1e0896b260e1a3435588070fbe164c692907b1c22010c00cc68d0d56201c914880506ba24c4414801911e10f064c38bb0803312641e0816f00321b6a4c3c8310d1a094c355880706b241ec0fc8d25077a1f7c2c983510276181c6d0496b86b2094a45bd2bb212d20c612988311fa613dc3468127165e25ac1de8f2f1a5920c61298831165e3f4a418c2531fa634b4093868d1a4a0ef41ac8831277e261c24b8843247920c61a8835915f1194e41883610ca62c72254c8b7095224e2129c2531b7126b64968d59126d20c645b893d282e24e2329c9ad282e2c621b5c55703560274376836b0a3a455c4b5425398121a3435588072452194c2ed89e9152e323c5408557034a1a9c04a85db191e04ec771868d0d4e184c376883104a62c4463b8ca30916320a588d229093242e4588933684a7094c98f4b118b1e2bc44e74a818d1a1aac4039229022a05bc8768c7716220ef41e1835f1906474c5404a978aae1a9c2938ce9022a05bc5e949e997f2176e2ab81270a3a176c0d2896b1dc60f9c9ef8d868ca71a3435588070eda1f2c6048c7513d2325464f86530dda04ea329cc8f2452194c54b4c9f9812155c34686ab100e1f2c3b68c7513d232540d28ee30d4e149c3f74c958d1a1aac40387df24521f2c08a8d2302de164c8a290bf0792320c4c08dda93d3302434686ab100e1f2c3b68c7519261a3435588070f9642fc91489e9161d31d62ab836b024e147488e8497034a25ac0b583bd228a329ca1e853693cf17ac64c89e70bc2505c64a4a979926327c63d93f9190d194e91487cb18ea194c54b4c759902512c63a4ddd877a04544b54ddb96220d7c5404dd58f420ef48a28da69b9b0d749b94935a6e224d2578c2ed15e1370e1af834492834d3404a44a9843e12a44a045c78b2e171a6dcd2ef25c136de95a900f0c9d0d2611e83489b4f0d649834da195ee28fc57a49e586c24daa4f1d145077a164c34689e30a1a27942178b1493cb279c51f89e493c7164c4f1842f289a2c324f1c9e52896278a6cad38913d607f452249e983fe0bfc4f3816f13d1364e4d69375256d317662e8a3f1849339667286c9173d363e6018b1895e30bc45784d59a8961dda69ad321162d0c1624c868d0609299669a83591ab22c924c0c1f9077a181a4b6c0e724910c162cb91ed0b820c1426e486d90da29944b644ab8956260241fc599107d2266074889883af039c0eb4d8d838a45526b6c577125d05f6015817c96ef1aec5bb417f864605fa6b5c28b0e5a0a226b1c6bb008a011c0d542038522080a40cc05b231907be237881881b7036c0f745b580ba16d26adc0e51cbd01260da804895870a7474142278476089a14cc28f1c25075e0da81d683c70a640f1483d907a2b0a4dfc695137d35662c99145217e512c8ec83bd03f2181c59b41a98d4e06a2303ca010c0e36e247ec8e911fa34244804d579e6e0d12556cb45161a2b8c6848b48907b20f45564653a3b2194c437466d8cda2d526aac0a100aa11aa6a9d0f9172e20326a7c09924d5352e30d87f1103a3f743244d4996ae0d4c6194d4386aa0d7c582499193224f9269dc5191d5534d69a48b50980f34d46038b1c9a6b0d448bb4d2d86b22dea5d8cbb118020d4c58b4d23993e05bc6494d098c36514267ac345163250045ca4cef854e4f82674c7ef1dc60692673c1cd1d893396978834485d309ec1744cbd82ce29e475448e7997a239c4664b6396a613ec5b148e786aa239a46cc36111b1318627d8b5e919f0d8463088ce99c7353c25e4a7982d204040b3493794f24e3c49b434985220d2266fd35f1631300e1a983591805336ea178d34979b183c5e6875099b34e046954aff86be0d5457f48b186c20d7c4584cd799ae22c41af88b299af0d841b1898a94f70d8c53d4ad995b23b42667cccf06aa0d4c5204ccf94be0d7c56e4ccb94e21d6e57f835514a504ee09d875b1cfa2912319c4790c65331e029802e997b0d8c654c357148532862908e8a98d70f246464c6186be4e5a626cbcd050904e609c8e7898872fbc620ca5906aa2c120e9c50b094215641e9812103a5307e65b838e983b49345ba4bb99772252260dcc9309fe31ea538c35306be29c24cfc99f06be26ea609c15b07410cae7bb832a980b013c02981aa979f12b45e74a5594aa0d545804bfb968a0d142198b7497df0d7c81c4a0b819a270606082e487730ee44e0432b865608ca44fc89f14152f8e86c8807245239a49268d4a97ab0f7495d432b854a0a120a0c337070605041954bd397f62c424add36312b52f3e3528c4c979b4de41434bbb8a1607b241fc59b107d2ee61b08b2a97630d441ac8afe9753152c3614ba3803a02a25cdc8411ac5151e28e8ec28273128c2a681390206151a4c7cb9b06a60d7c4c74b9b9356) (ReplayFast.packedGroup 6 0xdba474c2b5183d1a4e3498cf290bf33ec42f489181be0762436c61b0c32358242fccf91a01215e30c91be8feb03448ef4777878e502467e474f99ee33fa363c3a50bb70e8476282a71381171e3e587df228a500ca22436b824e0daa2d4cef50b3f167c5e044dda19a176a00cc01909ba2b7c1a98ba089bb0d641a88adc881714b482642f58dc60a2a129c7cb245216a40bac6570985006600c8864821329745e140f189f628fa00cc13b0032094c34680f10d56201483982f4803303c40ba801902122eec12985c709ba144420545c78d1a1aac4038359100a41cc91486ed11fa04542f085c716b650045ab45c78b8e500459a87f516f1171e5ba87f51661094e2e388d31696094a2e3c17501e2094c35389411fa512a6041807f05110bee3718f9684a704ec084c17501e23f4c3468109176103c609d8db90032094c07885110d1a1b1c35540f182ea157407882fb0d6e2f8217dc2fb003205d412980f10d4e2eec30a84a90bc2324419f85c685f71a3400c817501e21d3c35584f705f61bb23a7cbbb17f1122628584a109111b1e60386c71815194e2c98f2f130242fa254c68d0d5620143a7886d1961094e09d80f10d4e123c6dc40f1803205d4129801902ea24d434682530d56201c65787cb01e24512129c5110a9105d600c825302ea12a4288868d151e2a2c36386aa895305d4469825302ea0064288868d0aae161c2af84a90d56201483990d5151d12a63538fd1012a4334346940d11d2432a1aec5970c524ada17ac359262250049874175895205d434686ab100a41cc6059401180d05d617a86130d1a12a435588070eda48a400c82530d4e205c477865312620d741ac83510eee23cc0ba85eb09fe2a82329c6530f411fd627f90c885eb006412984a90d1a1aac403885f0fea0bd41ac868d0d5620148398857169250045a248578d1a1aac4029073100e1f2c43c885728022e2242fc7cb219a37523fac4a904a600643fa885f12621ddc34686ab100e1f2c43c8da690bf1a34355880520e6201c3ef87cb0a22155c7e885870abe435453288571a3a453c66848578d1a1aac40387cb10f2506a3fac60f0952094c00c90cd0f421fd4329cabb10ad15be9c285970c52258c40644a98ade224400c82530a221a34498877711e234d4329892d09fe0f0c354880724524934254848b20d912a634686a9101a1f04353833f1e9e177442f84a90a960d8458946538bc217ac34686ab101a1f0432948f192621a344fa456f84a6224400c868d0d4e15bc7e880950d561444403922911de23c43638c8d193632b42d58c7e91e3326463e8c8b0b5632aa363c80520e650f4363474f8e9e3262477d3671b391d3e58e8cab0e9e32fa2b7c25311221a342b78c87190247647e88c728adf094c2ab8891003214443468fd107d223a46498c1b18f60f0c2c3856f280e2bb465348e99e5e0f144ee489184a600643d083bd219a4f8c69a861307ae10dc8438857998a20be1c3801684a72a0c1298dcd126a094e26e825285eb0d441ac8af684a7094c00c90cd0d4e3244346882f0d560c142f090cd0d4e32444028857162a0bd46584857901a1f0486689e6905f1a3465786ab0b26201c3e5882f04b23212417d38b161d1fd6285868d1d160ef41ac8f2f260d05d624d90c9249a41dc2198535008203dc0dd81748e9f165c24d939084a7094c26ec35913d1094e09d8253126913062a6933285eb165c9c8849b1949094e34686a9100e48a4402825300320bd45788305077e126c92686db0b2e363c2f08bf50786127e586835317ed0efe5fe8b12860b184c80942fb901a1f0440392290ec21a0408a811f024a131425f90c9077a125c32b83050d6e154484c8e31039207e410382fb25264d3c6c98b18860b2c4c448934f1c621fd217ad0cd17f1094e09d80190d1a094c17a8d35126228fc3bb42f597621a3435488070f96278a129c2650032433434687770d5224dc4038d250f960ef44d68ca10d1a34941df907b00861aa440387df0b262014182836106ae215c589843304a6127c17a86da860b1a3469283bf20f6010c35488070fbe164c41788e912660d4c8f98433093e094e70894451c120a6c3a7401992d60c1400c825309822a5c26e835d126213ec47844dd8982261c27d84ff1fa22c9a260c82909822cac5ea8dcc898313f45af430584a63f4c26e801904a61a9c40b830515163424547430584a6006454084dd060a25ac353881711de1bb408a8967093203c4260496796ce34245b548fd8d1a1aac402907319ca21b467a48ef96ae34245ad430595020064129896712d623f42f588ef0d1a1aac4039229155a17741824aad86ba23c49fc88ea91df0d74477496784a6006454084dd12d620c434686ab100a41cc40392290d4e2ab458289671a122dac59a93f916b5259e5b3896716ad2c16293833f0bc2339431c8cf50c324182418c6a7102f3f4404a44dd84a613744b5883089bb1374540801902761844353833f269a14b42e3c5c70f5316dc8e945c7814609940c4822323a60df440b44dd8b8e1a9c540852d0d1a1aac40287a9100e48a44b58b4f16be05bc08a833f02c604bc26e4967a7f22cc22e3c5c71502006412983590bc21a345a786ab100e48a45af90b906a22c1434686ab101a1f0459c89670b2e2df259ccb41282e26c24b3c6ab100e1f7c4b38b7c8b8f))) (q (ReplayFast.packedGroup 6 0x257225ec8f911ce08bc00c88d10c261a041c987591bee1a34354880521a623d4a2788cf0c2608bc00c8df71b4a12f426285e11a06122c66944c58d4e17dc31c893b084a1fcc7d6823f207512f61de86a9100e1f7c9148613097a493432b84c51a1a344418892ab0c0513161de86a9100e48a492684c50d4e0bfc48385e109163372483c5f70c721094532903a91f308bc00c88d10c261a041c988e70eb237dc34686a9100a434c47a944f119e1a34354880705da23e41de81c90b1e16644e7868d0d5220343e08907093634c2483cd7d1af20d746ba490593ce343a47cc68d0d52201c9148d31249a35a247ac671002e07241b28da527ea0e248fb8d1f0e0d23ce55c85e113dd23ae309859d1c62027474d48e791b6234246fc35307e1236e182822e91af0d4c53648d187260d7c1c988d100320d4c56c87d714e9234646790390725233e5a5822e91770d7c9224831906208ba1c9c68d072608bc00c88bb0f8e0d14a2985e11459232e60e8b568f8f184c6fb83450d02513c4c086710eb21f1c0e480170d5636941b288050e1641cc5fd84331d262d2245dc3931175230e524835515e922f6527835515f522ee00c834515b21f5c62047c796ea1f5c5bc4393845e1a9c1e080191b2e0e4c2ee87c691732d3c59e8b2b07862a323e3c34527e6203456c8a550f820d722b7c4f71d5514d60ac89e2816b02d452842359b2e0e4a117c535045e08d46cb92eb0726230211ac22f0a6a365c97583930ade08d4467456f846a14d41178d9725d60e4c54b4235a5d608bc29a8d97046a0e4c4734235a5f614d42ee822f25d615bc3e392eb045e14d42f5868d0d52201c1b0880521a648a42ee8d97046a182c340898111860b6c1dd86e31172237c28888bb043e3f2c71048bb92ae252c1e18be2917322ec45c83c31179230e1af88d511b60f0c46b47c78d1a1aa41b0880521a6232c4c2821f06be4fd447183651c4115be2ee84ff06c217ac4a588b9129a15bc3e34535893a14d446188d106c22b8c1a2836114821a04309898115ca10cc47592bd15d523ae2f0848b15c1234648888e5120e233c34086131302242c21988d1257a243a468c5e109162412461c8c30a6a0d8457348c3921a14d64758361045e14d434686ab101a1f044af89511212178424589448a6b23ac34686ab100e0d84461880d0f8248a43408535117625641af941711ae255c30985990bc226040e4894312a60ef452e453591d60d845458c9711d61a343558361101a1f04a0b8353124616642f088eb0d1a0d4c1af8361118623440e483bd0d56201c3b692290d02184c4c0848b128e126c926843309ee50f429a48c391d60d844aa88c311d61a343558361101a1f044bc941712ee1784245894891d723ac47a834511d6230c451835715422a0c59e48eb868a23cc4bd88a311d60d5c550836306ae1a9c8f58613148523ce54783450d1a25ec45188f311d723b447c848b0bc223aa479c3bd06ae23cc550c5e1160123ce355822f06c6201c914868115422924591861309fe26044794aa18d560d8c4038357068a1db491486811486184c4c0848b1652126c83b819309852a3e117834513662cdc4518b530bc2122c5924a79885210940b48a790e5d29061b18a4091b723041b0835f1302236a481c36106a6240a4bdc8b306ae26aa46dd24d11b523ce59b924d1675233658184ff1181166e527836311e508be4bd83dd119a184c0e486770b3616741174a2d9702228c5be422f845e28b454748c786c2231a54bd39714812a3e29084d09187230c4dc497b919a4bac2a38a8f12f6177416d83a306ca2a5c34686ab100a434c9fa836120492a5e1b0890c92f72a3c4bd854706c225524bdca8f0a8e2c6c2a38a8f09160d844bd4a8f8a8e4be2545c3531169230e1b088c291bb1f6c46b48cd9516237465488cc95170d7c4734a8389162caa46ec54706c2237246cc48b167920e641c88e6918323649cd47db86c60d8452447af8fb61eba125c29f049522f6460924d11792a06212852c845b3ddc1168b6494f7270416580c304c529969948d6694bb13fc9264a2f945e29ec4954a2f86aa0d5c47146d5837e1b523c6c08300fe02fc064878c945b020c4e049f58a1639523dbc7b7217d168e0f585a293df314c4d6c8a318a90ba602782e892bb30bc6188c3311462e9a178c2f11bd9242645e895d282e2422457cc5d186122a68958ac9282d228e88c9395282d22262c98eb315a902ae055864e909f227c5174837935a27ba045c8af106e222442788a3011622a24f4c02f060e040427a49e7a49a3412052c65d014916fe2c885be87e330b427d8c3a86cf0d9c9f883f093bb4ea43148eb31039246e48d8d2092c313e44b0493b93ba34fc49d436798b632e41b38be893c720540d549dd9a8e35046a249c195820a124d6c9ad1a720f0c1e38d1a935b0f141e38d06930f419467849818d6e2ea24b5c0472119259e69583c31a25258e1e283c7153925061e283c71a0523be35d86b70d72005c91388ee926b06bc0d8839513e21122499c0e7158517162bb85752185139e2e284e687df00ac1f74931945a122c501485f854e0b923a7c85f0e9d237e46f8fa31f2a08f481448dfa08a237c80f48fd852223f2496c0d922b109be80d8fcd04de40f247ec0e1047a0b46168927f00c923c665e83a091df11ac75d436f8b9a) (q (ReplayFast.packedGroup 6 0x292c0868253072629321f3c00d21b6003457f4193931e2b640068ccb0d0e064c1af93a30689064e0c98adb14a10f5e1e483270b61064e0c9800d039e269c1cfd0f9100e335c4cf836306be26cc4d8856f27490d8e3e589951316265c084c3c902110ac632b8bc28327064c1b1851d1d560ac41af93c08563147475582b086c7064c006941f10560e7c1b18f8528560f24a1d439f94c62aa4559868d07923cca1b1c7b9101a0cbe355835f15dd0cb63e5835f065a16c2158d14911c5064e0e7800d21f2201c3e5819305622bfc1af8f851fa20cb6196940f166d0cb6a1a832c8563064c86d90f9100e3f44158432b879216c2158c7cb0562094c54884ff22710ac65258a9303fe258c2d84253879213942d881ff148d064e0c990f9100e1f2c26d835f045b3e141b188c1079223b20c9d0f9100e48a43e590c7045a2304293823506c21f6c0c9810d0a9638645264235a50a4a642d84193a1f2201c3b683610fb6166c1e4849b04a6064c29b855f1b6108b687c8807119a230489c8b02839f2cbc41c41c99282259a0bcc23705620e7a09ec2b5074500360068179027a0fc42cc81c90c2617841168b4707ae1a040e787590b7608d4588896f002e0e24385916901121532116c13d0b320fc40e486130bc24fdc6b58051138d073e35b903f09462f020cfc04b02c104f611a83f10c260f9c0bc800d065e04f420d83e6827b07243c6822d0ce22f840e4859d0cd619e433b8613065638c409e81cf066a067c3a68288865f17ac1f34147828e0cba195c09d024a34f2116c22d0655024606e809087e305e409d43e7846a1a9c24785f68783013453d42478942142c268423582f24baa0bec495164105e60be85e102fa05e45ea84bc82f3003425e817d1fa21df43c9861307ce0d940bc82b9060a08d41e083bd07e21c3c3548807101a201491486e720e6091a1e0c613066e16e480e866b0b3a212c74d807f11d5091e38787bd249a42e46718d511d26353211ac3370d0214543528145046a1cb43014179801a0f9c3c986130efa12f419b817d1fa20f041428247055a499c8748429084a1c3c0bc8fa1113d05e63549057100e48943ef817927d20ee21f8d07119b60fc41a9834506962d8a3dec93b0c9235223c9c4bd02fa3f4405a477d8bd605f21e0c61307820a12396c6770ce21df2301c4290b7112f697e854702fa178425e82b9001a05f430185eb07261c3c24e87f3192e24ec27d886c8c0720e40be85e1097a0b6c15c86030d0e1a249988b948c071aa44068c97093a1b9c3eb86490c32215c1ab8c6487cf458c00643c1839216743a64393866e1ef20bec17d09ee003435384bd0c060254755872d0c260b648f593a707260f9c1eb83c100fe09dc09180290f251cb60be84f70c061a9c04a8eab001a0c4435389251a5e1f5c9ab4311866e049c38a881502d105f630184bd001a1a9c04a83110f8e184c16c91eb274e05f4396479391d600bc0fb85f68783184c8f582d9274e0f042fb472d866e049ca2e873f02bd05f630991eb07ae0f9c34086b702fa40fc25188eb178217da2c7cba322d90cce00b839b07110c463538603012a12f415c800d06061a043e3861305b247ac9d383bd27ee42dc1998e9b010e12c4188946c88ab0d4c62d4311a1b2201c3c9922908aa0c442c743338c260994340944f13021b645bb872d00de1c0c00b870b23ea077c8a3816d23420e5438d8449066610d23e3c6a70c06025425e82b918862b64188873d91760d12351c5572261180e25e800d0c06166441c82d9039237a49d3873d0783184c14480830b3207243518681168e0f5ca3b8e9b24ce2e3c3ac91f5078207d239ec8390c26180c2cc81c9097a0b646f4828905a64fdc131422f828a08bc288896b02cd180e25e86a710720b6c2fb454d8e0e1b6438586250dfa01f449a846f275d07de17b81f684c31a8c897873d04c2097c5c381f301a24b1c2768b5489bb202c2a684c78942142c35281450afd13163ac8016845f144411744bda2e200321e0c4c70d850e4e27b8ff9046b0cdc805422f828a058a006c235001a2b9c1a98baa801b08bc00c86810aae20c41e083930c261b0c6fb87590ce2005c0e4836511d231bc6d28eab07121c2c36c86251a3e200c03e8477126a1c1c26e800c878308d41178305199d0e4e6678235845e1a9c1c984c5046a0f0425e458f868a4ffc1a98c24897b163c1dc4235803212f42628393046a163e30185e10b1d08d611a83b888ab249448284551b1610cc6b446038c060d4c4dc460393aa122c4e9458f82f2276480289c4816b2b6c05a44c5845e15bc418822f0aae1a3434086a9100a434c25e8613098a00643ac86c31bee19c400b81c906ca23a463787c71b4a3aac17693f507121c2c36c8625061a0e6c401807d08ee06c438384dd8b764eba262c8db097b263c1c9c68d045e0e4c25e8019098a239c56d86131bee1d64355880521a623d44b744c5845e137425ec3930d1a08bc34088d10c26239c00c87591bee12f426286ab100a434c47a944f06a623ca262c8cf11ce12f427b822f07260bb475589250bc2163c1a984c48b1f362c6b4933d1b0912f646888cf072612f40e485990b1e0d4c4ae458f8d1a1aa4403839305da234425e81c90b1e273c2cc86810c26239c3ac822f003237dc40290d311ea23e4a27849b1ace228c6b244c58bc2) (ReplayFast.packedGroup 6 0xba103c6130b3a081c2dc477d8d6e153c52b477787ee0482396c6a50e591db65d2815e845f1444755822e8ed3154c3ff46778aba184451241e583ca19da117c547045d1d66558811711c11d460ff87768b5b16b467e473d9732266c0fe8a4e8e5b0be453947198a3643721c1c38307411c361e38b3689f3126427c886e87eb218c583836112510d561fa8a5b06aa2c1a1fac35f07e91b9e4c38d908daf16946ca46ad97220d12351c6e300e6012c235468d828a402c4a781628cef483c7b5864e8507033406786428107020c141466b812e0062311c03d0b4303645d743d39806337a091c3d30245166e30d8e930b8e2072197c55d24d6069c08f86d284a744fc1d040978622025c1298c9d065d163e2018481228515360fe898e861b11e435942538622025c197854d04a61a9c2d2858f104a0c322c7c0a304ca06242fc8623081a1654386858f24b5165621291d28b1f373c3f58e048a9b028c2ae81a705b638847019126865f094c39e854d100e43e41978ac48a9b16943e58327217d027e092809e8a97441c08f926a861b237c414425384a6166c04b42538622025c2a4917309ee157c18682530d5e201c3e5835f0a9642fc922454b8b4a4e649218ea70b410c360518e2104424eb2129c311012e152427b8aef0d52201c3e591730c1a417c2ae83450d5a171c8a2887d0c2e0ef40e3864f0a9a1d5a04bc19303f20c4404b84f7061a094c2a5831120fa433414b454b8ca21aac40382671bba3c6a129c30d04a60d4c611830d032607e412983530a9619443558807021230b22a5d3090a950c3604b84f7032607e41888aef0d56201c3e585b1077a4f340c981f915de1aac40387cb0b62025c27b83111d562cf41e48b4e812f064c0fc80970d5e201c3e585b1061a0ef418885a5116d0c360c981f90b4a1abc403830d244619441a987cb217e22ba23cc02d26390c360c981f90d5e201c3e582eda17e0d12129c3110b4a025c129421b838e450a10cc6a30b1e441a04bc3110b4a025c0c9863325660b6c17183a30da6517204bc6450cd60b6c0c983a303f20d9404b946d0d0e43e483a9205100e201423c87cb0ec2434c85f8a2b068a2f9417693f5269e4e4c83e85b1202e0c3410d8219008203d42ca86310fca467436b8ff5114a28fc45040978cd60b6c18883a30326169442a8557180a15cc04b93ad177a450a335c5a50c6708340c9431186224baa184c36106110fc61f881ce862318cc18883f08c67073c188c83921f220341888615192e2e5c24e83110c031854196459b8b4a166a2ecc779250116861a98a5e8b371bcc84b454d88fa430a2a5d07d0d1a2fa229bc3c714b914761b289ca86230c441b0831109a207e41ab8d570d1a2b72188c51d09a207e4188451d91ca1a3426881f91aad0f061e08d6a82cb15840b244db8d1603c2261c3c9098513460c992ea872725d41b08b7a845f0e4c11783a4894b00ac5e741f78b4207da1e9c4a507a512f635b90b1002e120495386bb039a1c62251c2a10c65125607387dc83df0ea40f7445585b62f321b5c36b034d09fe8b6827f289d0dae0d581030da50c4618886ab100e1f2c1b1d0bf192d0c463468902845b08b497642b186ae22ca0d4c3611515064e0c982b108aa06a20c9c495062200341b18192862312541b582b1035230a41a98311186d125615881a907e30d841a9892a86d70ac40d4800d15e50ac60d4800d05622dfc87c88070f960d4c4ec932d18a90d8e69d836a85630d8c15843e786a630821ebcdcf1e6a08fc77242b185624bf21cfd0bf184904263e58108856306a40068547045a0ac41a98361122d0ac687c88070f960d841a98919116a4ae41e482b0845b0d4c1b08920835306a45c2822d035200345a48b8d165e2d6c188c3c90ade1762116c1a9039f24041ab8b088353073c0c981a906220e7c1a2822d167a43e440387cb228a0ef43ef859328960b5495d8b30845b43e440387cb045a2cf21cfc193039e06a41b1c311001a094e35382528623064c16d860f07460d943b441a9a1f2201c0d4834506c62cf43e58345228a164c1884363a1f22034307832d85b64e0c7ef422d90f22d3a0d4c1a9045a0d12188c7df093a0b5630d8600845b1f5c24e41a98c1e0b6c3a883bb1b8206a466292670e0e1b6437e823912f506a616d9171001a06a4476835715e906a697984e5079206a48ae85e515d64eb4580861721e1073e0c9822d001a2dec0e7800d0d4e08d4129cfd10bf108d616d9170845b00345bd800d167e064c00681cf045a3aac2938b8909162cb2116c5570ea238848e283651c0621f44de41cf801a4bb20c9cad907ce064c11681cf06be0b54129835f133a20e41af90f9100e1f2c1a981ff0b620f1411a8a6684a72cbc1af88dd11620d7c87c88070f9607fc13385b106c204541de83c511fe23520e7c22d07ce094c0e789b921f2201c3e590c50689073e0e7822c84a7073c52842358a420c42116c19321f2201c1f3800d045a0d7c1b1835f21f2201c3e5835303fe16c453583c914d108b687c88070f9608d4116825313620f5c4d94253a1f2201c1aa87cb1f0a2bdc1e488c2845b08d411690f9100e0e7c0fe8fd1065908d611690f9100e1f2c5248a4b1316094c7e883d6845b43e440387cb19ae08b41af8361046908b687c880707e21f2c11643f1a1f2201c91487cb1492))))) (q (q (q (ReplayFast.packedGroup 6 0x10fe1498295051e411c828843f1f9a024494882ef0a5e14cc0c48d8d200110fe0758f9720a202340bd90490072113403583a90cc60f3411f87b687cb023406a848d089e11347e6904901da410c14a80da8003413c23880011f9a03ac076904307b23e5c806808d01aa016c3cc879523de0124001806687b3023406a84931132093e3228db520a100068278471011a0354062807700023fcc02e81bf0f121c443ca8791091a112c229844f2092412c859852f0ace092e26b84d91be24132000c0012019036e0bd9050812305ec824400180ee413c238808d0186036c26b824b0092016c0008f9701de410c127904b01220994138826b2036385481e424f80b63e5c03887208497023406a86ef0f2a1234229844f2092412c390841d20823e5a06dd04f036a01dc238808d01aa092c3c494210f2a14bc246844b089e036a125c08d00b63e5c038889b113a13a42c5408d818a3bdc77c840d011a413420a840f1f2e412407780eb075605ec8218fcd201a100c828864709ae0a541ec904f049e06d4852824b09da01747f943d9811a413420a8f9701de410c207904902f6414414a8473081a03141d5840309ae40340758fcd00ee191c06a80c114723fcc02e81b1243e0e3c8a8844f07333f94156c3d12095093e046904d081e412420a8f9700960eac05f947701de162c156839d06ce411a125c47100ee035490f94210896113c29780dba166412a046c40d018a02340bd87dd0b9213a4271824b1d0a3fcc82780ef01d613547e7805d20863f34806824f0df6012414783992079023620680d5018a3bdc77c905108e60f94827843f20922fc41d58df10f5616ec27385cd09ae13a426f8ff300ba06fc0468f9701b6410c0768fcd201a01dc1c78fe509920154a3082ad0e5e411c0c482a10cf90e3e0ca914d1f3d0ab606080c3017e1ec206dc05d209e414406a80c1018602fc15c864701b63f340289477201a0e3c1ce9047112e128a06dd0510c8e0a5415c904f037e017423980d5018a3bdc77c8077230e128c3ba90470c620ab481e906901b63d841ec8fa0811b11cc06a80ef01d6410c7e6900d052a01dc93b808c887f11cc06a84111f2e03bc07590431f9a40343238453287e093a1f2c473081a035496492792092412c208807d089a3e5c07780eb02a640348218fcd1fe6093c14a805d036249da1edc1531fe50f56062844b089e4f64825408d8096093c225844f20960eb404683eb09923f92127d23702b23f92046c24f011a16dc80d43d183120634800810324c50a2e73a904685131d4c7cb42778a7e1cfa12bc1a31b79093e1f6843b089648dc7f2424b9f2e10445f8904884731e5439880e103b20b1c95041bb81461f120b8c68127a105b64e18361119102b63c9806f8d76184c03780ad0b6e09e423540ad80de499c05892d123221adc33a86710cd219cc225861304ca11541ed83d51622424436c86fd00be02b414583d123ea00f499f87cf0e3606ec12540ada4ce1bf402f86b704ca09dc3838239015a4a3c38d40ad8c2e191c391864f144605c44ef406f8ce20f9435b80b10c2609943708289015a095c0378da9002e47d4381870b0db2093c36b8365234205b40ef846f18de11242fe829b00ba10fa370c6130d6e1aec2db90b108c11b5e49a862481631ea4058855d0d02028c30986ed0b4e040c04f8e31184e16e2058c08501611b4e3698c6282eb16bc3d381748777155c1dd8c050ae51b4e1a98b928cfb037c8a844558d0216e435c867c858b1a5c3478bf2856b16dc1f4422195ae0882118c52f0af5082e3ac8a5a802300445c541e1980a082a008c01115d24f1452d401194662ba45654009804200ac013802d0d6e002433686d70c8a08c437e805f1c3a005c38591f5070e2adc3fa874d0da601f438383910e063e6c92881e108f2442c1328011056a2ef45ef8713230a466c23a875e80230994381871b086a16dc2f487550e120254162801108a908c635c8ad304620acc32746d78dae172431c46d78dae008433686b70dc242c48fa46e1804219b436b86fd0e360a7c02f802d0e0e387400b870b0e9a11dc38192510c4a466c0f085fd221624d4132843e8daf1adc0168f110d2342c400b466d8dc601cc0628ab711dd134e9b08344894f07e40c94431964e0d4c60843df92b625f21ecc67d03d6043c55f431781be01b2130c29104724872101c1dd040608e49d8420f8dae27ac58b81fb150905ce5578a0d16a1048e02b80511ad5033e091812704c216940b984f70d5e201c3e580cf062e0ef410743178ab6134c25381a4819f048c0938261219a16940b984f70d5e201c3e585210ab61a0c0678b43259a005c10783bd0cda134a0b9c5e502e509862d2820d032604ea107c5b1228a07e41a2819302570d640ff89ec82470f7c130812b0c1a156c2d290eb0cd60f6409186910dc2179400b80b1222e083c1c48431062e47d2370d3bf00de1c521ecc6830dc242c400b80b1225e1ffa130c5a50cd642c41ec860d277a156c875906b0ce61a0c05882610fff08340fb47e589d642923c9c6810f251f762e48f3e8fb711bc22687f88f8f01ec7bc47bd93ee07aa173c52b27d5033606680c105cd0fbe00e83ee8f27184483c42879c7a493c143478d8c2a028c2ae8a248a3f147c86e42338c263ddc119901d01863132315c62b02bd051e3529477028e) (q (ReplayFast.packedGroup 6 0x7643fb9001057e209a048c05b036a11c403d828f0ece208c24a873723de0764163831680eb0004061807480ef000c827900d036a11c404680d5012212343cd873703aa01dc7f2900d007a03040c4818d087d024622983d5209101de001904f201a11c404680d50076065404d904907aa509c047407583e6097201ec52f007a01d480080771f9a063480640778006000429780751fd6400401e8189201a062c7f28105199101d601e8189000203049e4403da01a00f47e68003209e11c4000808d01aa06d403a904701223fcc04d904900ee000c82780c50495026e229942705dd01d6001904f036a03540ea8003209e06d4238808d0e621ce43df87830ad21fdc362824e807b000c82784710002023406a80eb01da3e5c821900d00b600f40489047073a0e5c14981d70e620a2403a8db1112502460da817f09ae01de2b387910e72075201ed00d01da410c0758f97011a03540628ff3064a1cd439c91ef0f064dec44c904917e21724828400380020354001900d01b600f482480911f2e4dec37a873703aa000c2c180b71f9a403403b900103163f940008105007a41240488f9726f61bbc3bc809b0a5e4a4482583b31992032c7454077807a41240488f9726f61bbc3bc809b00020304087818125aa01da05bc03d209202447cb937b0dde1de404d900d000203040c680b72002412c08781810a5e4a42048c09b007a403400080c101d63f34048818d032a40047f2810f0302011c09681591d15024601e904901d63f3404d80010006403406d82ef0df602f4048817f0e52160c7f9817720010246077809b011a01c4048409b807a41240008003201a036c04680d50312026c0c4803d20920004001900d01b60354085cf97157a4dea04dc0ef01d6410c7e6845305de1c0438287370f0609a4828822105150246821900d208e0e7494f403d81363e5c0758fcd00024034060803d031206349e49000807b026c7cb8091075600f2048d00d0002000c06d809b1f2e03ac7e680ef208602446d640db836606c4823817f1fe500f60758fcd000219bc33d80bf1dee3be401e803b20363f940828f8e8137018404d92c902cd02de0ca83d08137018404d92c902d1026e00080030182042c0a482f702fe411c806814f23064134825807d08de026c0c4872f0272160a04dc1b3158e40bc11c87352086026c0768fcc81230004061826504e209ac80d903d03d2097203bc52f01b5000e00084d7000641240488f9726f61bbc37a86f904921cdc3c184f11fe601dc3429047200206f408780b72019036e948904a816f4b643ed818925aa412a048c0032092135c04680d501d63f3480684e309e241347f981b1071e3f9402380910dfe1c048ce87b50e6e1a142808325200212d40c4930081230bbc0c4818d1d2e4002001c00308e6036a001c0030122000405f804b075651dc55b4091800600047cb80911fe60c8c55b4091a01a03540d88efb00ef40340d884d7011a035470387e9060600141c383911fc1000e806904701223e5c077839d01223e5c0779043072e0a4c0d980031f9a023403b892d1d1a2232048c1b300063f3403b84d7011a035402d80331fc2505437786f504921e2439b836d0d3a4b6409b9001031236f47f94003811a035407580ed1f2e410c80683970366138c82682bb1fc2000c11c4001811a035400082cd1f2e0ab47e680ed208640341c6904902220ebc04880b7282a411c37a83970366414a1d7cef71df211cc2379051209613ac277845722d502de08882ad1f9a0e348248051016e41341668f97201a03b48218001011a035477b8ef901225054a3586f90c8a191c3c19051091a190422583af0ba502461ec9051071a02421ecc0050006044426b82ad1f9a4034076904300020a5492f84f11fe508e602d81b31ab608e2088c38d20920314088438d859a3e5c1568fcd201a03b48218001011a4dec37a86f90e6e1e0c44c87db20a2412c1d983d9017222441c88397208e0e3495185c9187d0e66237904a855b0ab4806436f9dee3be436142ad859a3e5c0198001011a505437886f50df2475c39b87830d3a40041cc9049055a112c227836e855b023406a80c1246e023c2468fe508de0ab21ccc2cd1f2e00cc04694150df21e0c37891d70002030422982ef0fb648dc1cc43d187a23f92166c001011a035406080eb1f9a4034222904908a611240c48195031a3f9480083d1059a412c297846f0bb24a42224c0eb1f9a11148248453201a023406a82ef0e021c1439b8783091a02e481744458002031477b8ef9075610743f28402887f0b3480043e5a0020dbe87a904a833306645ee428986ca0e5c6ad839d111d02de00080c51dee3be4271841f06de3b5204dc08d23de1d4a000d04f08e200041f2904b076602dc7e680eb01da3e5c8218295051e0f64828903d0f3211148f7809b08ae18d48248fa100d502de8278471011a02dc37f870523de1e0c1ec904301de0a2205bd04f00020f9482583b3017e02dc7cb80ef2086403414a828f20a240f4222844b21623eac91b854f20363f948ca81e7198d02de1f2904b016e11c404680d51dee3be4806843f0dde1bd437c87bf0e6e1e0c2468493089642cc29785670ad2135c313902120a2174c2a08ff1031a400221fc08d0ea50f96238808d07ca1e643cb91ef0efe15b48eb843f208603b407782891f99) (ReplayFast.packedGroup 6 0x62419291510e661ce4146856d0f06034c33184910906187c82840b7a6f60b043ed4077808e3f948248001209a01dc7f980f5201a162c0d88313032a062c7e69001038e37142c640779d56162c8069049209a103c0238fe5097605a403b8423128901de0e580471fca00040ca818b1f9a400402280a71b8a3fbc05e4047809a02e408280eb2092011c7f9810100ee3b0c0a58f9701ae03e2023c0b71f2e011c081900101d6412477b8ef901964dec23986ef20a209242eb84d70d0902de02384230002013408280eb0172162c24081030056041c2018fcd1c920b2c85885550179011e09780b9009a02dc7cb80470a8e04b205bc105016d03e66648fcc81e700e4a0a40eb81e6132c05c80eb0e5d03ce082858d0099035e082904d082a1d4c37c87830dea1cdc06b80b9091a11c4237904f20964b5407c900081d70eac082904d000203cc08081031fe640040db810b1f9a106c07581330e4a1e0c0878111a74e3e5a087c0b900020b2c082904d01c6105407d410b8756106c083c1011fe6040c80081b701e6041482680eb0266467439a80f8820b02e40268ef71df2041c085810f2092015426483ab0e5e20d474e81050aaa18443688e650b3235fa087c10b02b23e5c065847108de413c93c904a820f013400080b9059615549e781070a32141426485b2820f013400080b9059615549e781591f2e041c8248183019611c4827852724f1041e05c84190e5e040c08390008217149c02640cb817201dc9bd82c10ff102e60c480b91f9a06748069001035e032c82480e703aa1cd48f7937b1f2e042c0ac904c821715bc02640fb8896115c1cc848c8197032c02640b9809a02e406590488067035c3a980330dea413c39b88f68197155c2c692c92285030e7cb841509d2413205cc0b901b2403205cc0b9209a05640c48bdd1f2d02e60658ff30172030c80084130ea61bd439b80f98d3a403205cd00d0102032c7f98101007e062477b8ef90172112c04787010e6e07540da81b3209e411c2788481096e05fc19481252816330429e859e81734034040803f03120004229808f0df61c043bc873703aa02e40da81b3209e411c24091810c6e2ef482590690fcd032e01f818908a6023c3808737064a403204dc75301ae2f6a048c829170501e614680d28067039c01987530de21bd48eb8737011e3c9c34e844b07c9013603c90490836013203cc091209a013420680cb209e11c480680791fe6052c7cb937b062a1be40c4878300ee1fe203cc1b501ce11c426c80790ad6159c297809b200203e442689890e4a06243c180770919026e081809b00ee060424681c50f3216d4823919d06ea04da04dc189033a026c7e6407981ce1dcc3c8879b0e72123403c832481b7376434240cb81963fcc0e5848109e21602065c0cb1f2e108c02640cb825e024405bc06102cd024620f804c80f3062403bc0010896114c1658fcc809b4034065807701f6053c7f981b101b6145c00081591f2e0244824803900b613dc08a8ef9016e4dec21886ef0de209243b8810b009a4f3c1658cc92602112c0799001026201e434c810f2096116452b410f8ef20ea43319291079a0f2c3678593093643241798868821741240cc8fcc81f7032c0ac8f97012241240c480fb17ba3f3207dc189033a40040d7815901ce042a06dc0cb0122412403b852d02b240347cb80fb0c8a036c01c80df00ce1be43c184e30fee413a07dc0912092032c03b81591f2e00e480680df029e3fcc29684d709ee045406d80670dde1bc412487711c0e1fa400a80fb0bf216948e783cf089612fc3d3880f20de1b9a06dc0cb012202dc82440cb8122412482680db1f2e104c0658077021e3fe4000868d1229032e8268077021e4fbc1ac835f019632448e2883c819701dc048810f01b641248268f9708263fe477b8ef906be0d8441e87eb040e184c7e691eb00fe013418385f70d42032c1ff86b2821f02448248001021e3e0c4a7857b0a5e3e5c9bd86ef0ef24a44825847d28fe1602087d04f1f06413404890490e42412c0878f9708261a4c297863e821f0244824814b1fe6136420784308197041403b8ef71df20442048c05500ee3bdc77c883507560fac22580cb200202443978029020a04047f9810f022316646bf94610d363fe4205410f87563a14203840520b2225482584d701a211b482786850a661c742b6843d04c641a2083c1011fe606dc083810507563bdc77c90a521461ff42368481080e412c82784d70a66117c34240cb80ee015441a83ab07d6184404081031c621e14048c07700aa20d41d583eb0c223bdc77c908080ef024482680770196049c5dc40eb89ae13642018481209d036e000894e81970004207841520923e5c02a80728187052c7cb4077812201dc20d90491d16108c7cb937b0df21e0c3ed904b204242cc2e4844b20a211cc3fc407781222edc20684b50002108c20d8f9720923a2c286803926f642cc16586f1209613543b88076817b118c0c191da812314842858090816f10440ac8f968123132482484b502b21c847cb904b082200e49bd844d075246f4378408d84e21eba03bc3a9079501d684f830c807b0374a3c808e8007114c1f0400180ee3f340758f9700b603b48218003209e40340da803d08e2000404680d50182024481e807504f23e8418b86ef0dea1be439b87831e12))) (q (ReplayFast.packedGroup 6 0x412c03e81b3054200f47cb83a9008e3f9425d8041236e49c46fe87170efe472439883cb089611447e680451b8220540c48265017a25cc82180131eb210d481e403d80b6104c06f911f01e5003e006904d209e000c82580471fca000401d80e71f9a01fc5de9051001e3e5c01a80b7082a5054a3590490dde1be432380510e961e0c82180fb01523d641748265207a406c0ef8434801f00ec7e6800d01ce413c019800100fe2ef482881cd0006412c240800f01a63c5414682a7207a410c44c86470f3a07bc3ba90490c620eac20e8bb280674134023840d081e412400aca3902c50036006904e801f000c0008ad7039a3c54834400d883e011c27192c90902100c1da800d1d7e01da006c4e30902100c0108047000201cc0af81cb0b01000e0238fe5201a000c0198fcc800701e4006800309c6000c806800d008e3f9412a90b30e424604297842120020e2c7cb4003a01a039c0238fe5209e06d431680032092003439a873123de003c9bd8f9708421c82007c00d0492138c06b904e8007011c7f2800f00063f32007c00d084a01440008457014e27f41d68ef907d625bc31e400d808e01947e68015008a00348248457083a00f2006c00f00ca3f3400a8045001a400482680471fca000405384572246412420784bb011e140428184d70d4e01dc02483de811f011c7f280f70f660d1c4b980498316403200ac049209e10b400a4049809201947e6807988b611641b74049808e3f9480c904908fa003480080651f9a41340248021008a110c7cb852f08260e2c8064049a03241240328fcd0002029c007c189201a011c7f2904d001a400407b81af06250036006904f0a7e071c007818922a9003e82680651f9a0034827847d0a7e466482480471fca12ec020800f1fe625b4806400f801a09dc827400d80ca3f3482680471fca023c80681b50766039c0ea8735233a3fd47f981c3001a412422b9364801b039c0da81d50e6a1c5c3988085085a011c7f2800112e6002c007800d00f20122047c0651f9a062421680151b8211648ed861506dd00567cb80e3002901960238fe50007066c001403b808e3f94019c19500050056826904b008e3f947cb8035082a11c403386f90f06063c246400d88f6412a001c0471fca000c07a8ff301ee400404382568007000c01980471fca00ec00a800d00ca3e5c04d87530fd6112c3788265068e047425a808f0b6e084a047c265010e00040688aab04dd01960328002807b0eb491f90b2802b005400180471fca00ec826904b089e00f47cb80658002369201ec41501350056001803301ba011c7f2803b002a3e5c01e904b089e3c9c04d86ff081a47bc38b919d07564b24032811d0236413c25a80d700ee044c20384030a5a406c06885df03fe4f745cd877d07d100f60618002802b000c80681531fe606c40238fe5011e0394825844f2455000e0238fe5007600048248bdd05de3e5c37f87170006103c82680151aee046c17f901a800741245ee8f9708a6011c7f28087007a413400184b50842023c03b872108c6333200ac0471fca03d41ed400385de1bfc38b80dd0076000c00a811c807b0bbc37f871701ba12ec4b98015000500ce06e80471fca00ec06d904d0066412420784bb05de000c37f8015027d00ce32280dd008e3f9401d80eb0756036c8268645008e3f9401d800d0066413c238803d28d6112c7cb90b30096107491f4033801a036c023900d00663e5c20e80cb02c5036e06d80f9011f03740238fe50076108427184e9209e3fcc06b80f50e3a475c1a382ef011e0474824844b096a012c4e340f981b6191406e80471fca00ec210872101d7412c227846f287e023a06dc0471fca00ec7cb8bdd2092036c04d844f2096030e06180e588321c8206dcf9717ba412432280dd001a0eac82584651e4e113ca1f40d7808e3f9426b84e90c123fca068cf972036410c7d09448818710941d684d7008e3f94006927909d2413c7f981bf07e61c7485491d70dea1d4c7cb804b201a142c9209236801b1034000800d01a20442006c40d0002413c06193a70019030e20683ad0e42035c859852f0a76135c0238fe508e2030c36a8ff28187103402384e90186393402583ea81af103439084d70002112c22b8fcd01ae3fcc9d380c281af011c7f281bf07e61c748eb80d6801b3e5c068840d0e42135c0238fe5006a4004006844b08ae030c7e680dd1fe6064406d808e801b3a141d68721216639247f583eb07d2015c2ef800d0bba1b9a068c40d24f2105482640cb89e21c8205ec0e51ce901de00080771b4a01dc1d5841b0e42412c05e8f9701c6000477b8ef901a2424c3cb91d701d6032c7e640eb808e3f9406bd2372019034603b81130756106c390904b017a4f4c8289447080603440008ef71df2191432390430196035c1f4800d0bbe246a06bc555026a1b42065c3ab00a23c1483c83ea817b112c22783eb00a23f3205cc0471fca072c0e38ff3201a40040c5832480ef412403b80b9019602f47cb40cb835a41240238fe508421c84825807d08de1134806815301ce48ac7f98fcd00ba249c0c4832522a21ccc39c856d0f06198c248861f0c8a32dc82840bd816e412c20f8720817301dc824900d01723e5c05b904b0a4e1c8205cc4210e420f6c824904b089a11bc03e80e7008e3f94000805d036248ac7e6807f124e) (q (ReplayFast.packedGroup 6 0x216c42e861b091605945958b6d0bce03445be807f01b5040e05a86150ab22e1406583730b3502ee5af919f017613e459e8b2b016a1df42f389b916fa2e1442185708177467c2c9935d10f213843e484f70f3e149405d89b882034d7404b92cf170503ee2ee8b7a81f3467c1e38b5f264e16b207bc59121c61f243cf808f0b9e467c4388ae681e702c497c40eb81964bdc0588b3d1702178454140e58d5620148398b8116fa2e147a1862101c903665be80cb25ee4e4c35380d9077a03748e985a5064d03761a2859317062e14253930881b345745c140d1877a0f149ce8e8a8177505c5be40b98172315c05d80d115f9032e06580dd18b1032e05c8c5701762bf406180d118a1030e05d80d8817302ec57e80b90bde17940618c5281772bf405c80bb0bde31642f285eb18a6276497f8c50817703e457e80cb017503961b285c326d9032e62b8391060621d443b8c5518b6501430d8809140a41d205cc0b90196315c57e8361123e02d405880ea81a303cc4ec40cb81ba02e457e8361012a247a061c0e513b102e66288afd0172029c62c92fd018604543768ec88187316c87c880701a2099a053c0c3019619fc053833d211d035e01e92fc8197314406b869f019502e64ec8afd01f603dc62c8c1518a2308c24580b918ad03ee07b80f998b22bf434f835901962ffa07bcc51182a308c1e28afd18b643e440387cb01a216c2079c6a701ca314c1af8a6f0bc230541b0891f016206e2075cc2309163052072c0bb01d6039462b40eb98b22eac10f80b5270a0b6c402851d0745039662c89ad1755037606186cb0195036e8e587cb0fe21f2483986211e864cbc90b88010c91036657e80970175035e57e89d90cd6316405cc0b90bc6314a068c1ff13b1032e0538e8681872bf405dc35917fd02e65d58697043e516c0ff939318b202ec3b580b9061502ee0ff8ea281730d941b380b5067a0872053d2cf187613dc2958523182a467c05c80a718a61e9434a87c113b202ec62885e918ae26fc62a40bb878e105a053c4f7233e126425f8115014d02e657e8c15233e02ec4ec40a793b20cf496780a7017230ec2958523182a467c57e80bb18a6030c5d5861d0025030e05c92cf1876029c2958c1513b20cf4291919f15fa02ec33f8409080e18bc0628021076a01cc1c4876c81734b3c61d80a70a5630544ec8523233e2bf405d9163017102ee2ef875118a102e64ec8bab067a314c10f8001256a0e72053c33d13b243742928bab18a6087c00080a5a56a05e204dc4a7217d023e67e9341102501fe2798eaf239501de3eb834480bb009400d930c80834c641a2402d8c520d7441086c8804f1774020802700ba162c28884072286182c03b802d004248ec975405da8e20104013892f0fb901066d880278bba009c2f58ed4804f009c2ee80410b8a182c1d183a70c9d0106013807f0aea15dc3058e290082177456840418bd215d42bb8e29102e010430580d31b323132013c0250036008c01385eb0bba469a020c5e9102e45cc2aa860b0d0201742ee89810d8602ec33986710cea01bc22a8185008101762aa860b0d021b0c037805c80ff17a424788d280f301bc5f04077a88e18bc2dc40658d020eda02ec60d0b6e1774a14804f0149012653089a9131a08044e64047a77228d456681fb171901160088ed680831834233865d103500f62ae8615037500ce620803300822e04858804480672e7c87c8807245200f40198b5700821ab42f08b3109fe232c1e18b4501621272022c03d0c262e7c340907506ca005ca27849c808300f43408b811a8626043098a58807b2e045c4803d16ce00cc5ab84fb242a201c914804119fa2cc2020c03d16ce00cc5ab84fb17124854403922926d21bcc5a2403d97122e04603809700770cdc11740338a8e2e0200acf2f0689004e10f8000801f26d40fe8a4c801b15542ab84d080170e9442f83a080071a241624001a01a00ec7e6800b0002016c17d40018002039c001904b08ea06d403e80471fca00340cb9150801b0034824817b20a20a54821803b1f9a003482480511dee3be414d903d08ba3d62006c00b00763f34001904b016e0bea005c00101ce000c8258475008e3f94206841b209201041d4844d016e12347cb879908421dfc7f6904c8003000c825846f001a413c019801320a2003c82381b3209e000c825807d008e3f94000800b1f2e00d406f9415007a1bd43b7873701722142005c01320a2003c823800d209e011c00080e7001601143b7804910a1002e006904d209e000c82580471fca01740058ff3002a412425d80648093072c0b14045a09e004c8288485001e411c0d98003209601f40238fe500021e24398803b1f9a01fc022818b2002071c06982a9210a410a022c1b30006412c03e9150807b016c01e4013801a413c019800f208e0a840d98003209601f40238fe500263e5c02d803501be00f688f94148027004c824800d209e011c00ac41d0029004e0079047054206cc006904d0006412c03e80471fca12ec01e8f97002601740058ff300923f340228065889a000c82583a9008e3f9402083cb0ef61e043bc844708720474297818903164ce4800404988a22b3a009c003209601f4006904d001e411c0d982a1007a3e5c0238fe5002601147e680d908a24eac9384045881a1b8a009c00d209a003c82380e70006) (ReplayFast.packedGroup 6 0x4f6154813c8337025c11641998712347c07541978fba193a0c7c2db22e2063a0c8c2af2636190a0c7c61305b6193c2ee828306d23882049c09306f105de2c88017101a1f0490c40bd83660a4c05e873702ed05d61ac8174831b1f2c1af81530b623e144d78047136613944d8417594a6292c52684db149101f619b813a80771adc3c9401780fa00ec00b90f9219a28ba01dc03b0319024e0498174807700ec35786ab0d1243e4353935707fa36220c6d0f9181501ee03d9150831701ec6ad418780f620620c2c07b17d5060603d878e82f301ec92f417780f627220bac07b246105a624280b282170f240ff810b0cb2196c2d79341098504ce957813282cb17c409085f282c732ec6358c9a80df184c03784c482a70d341e2870c828f148c0894141a6a20d1209fc129117904e65ba8353189504de9aa935280272f646b78013144104a61af88d682470d841ef41218a56044a064c557034e086c8b640bb8146372205ac7a726d1028602f805b048501ee050807b21f202d203ec10f0d5d01ee03d80c9100e01f405d40c981920d4c05086a701ee009c06d40c9910a009c065407d8fbe3844090407b80f64afc1a2807b816a028403e807b0c09028605080c8824327e444040c990e621641a88852817721ec1a98860816b02d444540a18176028405fc529022502ee45680d1017502d61a9886a8143219c1a9888680eb2c341a88af480cb0d4c1ac8bf680ab099405a4029870228a200dc5530036005c28281ed0f4210dc55d882f17c1006e00b90cd0035007617182db16e5006e49f8311126d005e00e80170036142c7228481005201541ff80650d6e1f8c95385490e8101961ff86a509421a0c0f5909f256638fc12340559c8a1204341880b080a1aec8d940299c8a1204285801d002e006c35284a10d060ff41fb85a30d6e1aec02a87e2803b007420d8028803b007428590cd00361a9425086831caa133409486c10d7612a44e08cc103ea0482014c01d0a16051400b89a3206a1fec1d58121033e00ba00ec50b028a12845db86150912287c1f184a9002e006c25084c9030e0eac240905907da007435b87e30a924a9a00ec4a10d0600742d440178036005c8ad8029028a142c41f40298052006c00b915b0b3a1284352874507ba141c40884c1029a15fc06387768053006c00b915b0b3a128403240178a161aec9998671168e01bc35b84a1099a2aec00b802900a20c64200818700ab163495340518712445403940298d76202a00dc2fd005219e400d80550c262d1c02887a105ee433428580750bba08cc26e814125d501d62fb83ff28ee02fc44183370d1900a602a801b0f420bdc3a280290eed0156866805480a3006c17b805080ab006c17c82f70cea1a9425086830a1612244fa84cd00ea1b041e040518ab2185423481d280370bdc33a801b0ed202fc064803b105a4a0c662401b80360bdc17c8029075600ba014c0c7207e131a00dc2f70142015402b80510246006c3608509035600a2050c4a10c2a028411580531ad5006e010801b0942133c3608123048d04d608992ea805313441fa402387ce2cea00ec029004600ac090801d0d4a04d40ad89e9083612b417c83ef094a12f47784135826a04da032c0651cb904de396802b003a00a401186a513d212047fe413585f200a4011802b095a007428a843b02b21a041c48065028d04ce81192b50509044e19e81128263096432b84c2825b07fc0fd8aa2821707fc1e483010ec61d943dc8174801f042c0078b60821707fc08541258d2e1e7c2e0411d8dfa046e6b1866c809b0134818823b1f51044e36586b482232ef41d1410f81ae151c08782eb021e13ec97a410f8ade035a085c1fb1569041e19c8388820b0b1ca0241038aae2f82080c55d034a49ac371921105ce145c77140bd836602f207dc05f0f8d03e634591d881ef00cc5ce40798cc24b4435c86bb1d02078413d8a25038a1adc3d1821100f22fb2079c35913c903ae35b800914fd039601b897104c103764f98c1681b70d4c03f40d9a8ae2f9a06bc07f01a30d4c06540958b2e42ba03fc0bb17064d7403f8b81012a035c04b80fa812b02ec5c1935d00fe2e0404a85eb01a1025605d8b8301ae4d7404b8b7b25fa02ec03f80951701035e05a935d00fe08d45c040d181b22dea05dd35d00fe2e044dc8b8501762cac0688b7d0d1e4b3c5af85e916f603e407b92d3167a19a412d40d180fe178c5c040bb80fe17bc5c0407f868a02d405d8b7b0b262e1430d807f0f721f0c4fd91450c2a0b5459e407fa6ba01fc0688b830672437427b80bb16f61e9406b8b3d09162cac28f8513233e4da45af40d7816a2e1405d80d716f5034605d8b7b016a4d7435380dd0c2a354c5c240bb8176191407580b4817702d4309868100fe19149ae8b7d0c3202ec5c1833921ba17b427b8b850c721a3c7ab8d4b24524bf40588cc3096222e205dcb7d00fe19149ae868901c901fe4dc80bb170601fc5bd8ae711462df42f08b2b11b202d403f80f316f502ee03f8b7b01762cf42f68a82817702ec8cf807f16f62b9c05a877d16da26e424d85df16fa165c30c869705e2032a05dc0b500fe2dec30980bb167a01bc68a40bb816a01fc5bd861323a22db4219807f16f62b9c2ef8b7d115226e203fcae726ba025c5c1810116be02ec5c2869902062cf42c980b504ca)))) (q (q (ReplayFast.packedGroup 6 0x21c02d82731dad016e022867f0d061afc340815b0356016c1f484d1002220dc76f405b808a009435f86bd0da1012636883e8808b0c3c02d8089066e01241d091a10c56018402281930de6035a022c05b01120cdc0248681008a02bc2e8816480c3014c1b8405b8092085c06e802505721a0433f8683046e408c1a792890bca016c03080a10e8e02b45ac8b69068a024424c93870af202d40088a010cfe0fd205ac229048102b633f81ff1dd60d4c05a40a180c21afc45386810cfe3602030c05b0572012410b80250d060a5c08786a9101a1d24120880724520224340809701ba08dc2f2867f00c203dc6ae8d3705fe05ba030c05b0572012410b8025052e1af4944810f0d5220343a48241048600dc03080a101120d3c0c98681012e037411b85e515a6076c20686bf01c6448437891ef0e7602b4212846b01da0b941328595040a12ac1b09405130502b601281b901b63d7a02dc04901ba08dc2f28089004a0ae435f867f0d060ee4453884f00b60a5c34080970fe628d430d8a3080b71a0c01286810cfe1af450889c31466286c51d816d09320d7c9d089a5140e028c1be40498846016c04486bf114e107c3408165015e083432580250cfe1a0c0568049019a037c765809701b102b619b8f4d019a3b5a02dc42300b616ec044840d004a1afc340867f0d061af43a3811b0182031406a80ed05b202b40a188f1150211ac319804482870c0c0008dbf044e3b5a08dc05b01ba02241d0811b07f62f7a08dc41f02cd016e35f88a701120e6c19b80250d0219fc34184230836172420f805b0122037c1a9809718b1016e6e78f6d1ebe016c071937b23de036a06fccd91b01037604480250d7e19fc34182a7054a0aa416983a1083e0cdc211858d0092034404840db9d823e040d9818481131afc340841f0b1a01d404440cd8d0219fc3418091109e2f440ff8cd91abd02d66388c6d0c3631a2044c67f163d00960448145004901f67608f031ebe3b9406f829d00f902b6340909f1e760832012c0cd011202b4012865f0cce0cc41cd92c6808b1a0433f820d0089025635f86bd0d45022604a80ad004a16ec26b86810cfe02bc16b82df041a0c3c32580b50736033420080d30286036c044801081b73a847258edb1dd63b2c2398932819b174401240b5804a179401680ad0d0202bc106867f0d063b5c008809702e613fc7a680ad0d0202bc106867f1dae00440c984e322e6035a056c0b5015a0e1a05ac67f015a0cfc7a086810a8a19ac2fd40ad815a1b7406640ad8cce02b415382a5246502b63408095015e0b3c1068c351cee259405683271b5d02b604a80af12ca00940a283fd015a00b493283030d7e02d420a8ec102b606ac46940b5804a0ff40168681041a499426b8683016a37ac72584150822381c7728edf0e3a056c1f491d71c36112c91b40b592ca1a0419340ad8d0208341938ed6812b00941fe878a804b1a0433f80250be101f60ee823b18ce35c2012c0250d0219fc21185f4809f1be43c187f6804b1a0433f85f50d0202bc03e820d009e009435f867f114e025400880d91d9502560578089812e0222024c681041a3d347728f031b9e3e0407184730736012411d8047006e0a7c0c383771ebd02263408cca80fb013c01280af0d0219fc106833f2136000476b823b1321013e01280af0cce43a49198337068100960578025009e1454340867f0be90096152927b01de007c0128073046e0b8487983f90051013e15280af046e01f4805403d881a1e2a016c02d015a02fc5fa402d816a02b433f807f06c200b42588948805b01fc056802d17ea0cf42ef80dd135e051c1b0835f03fe4b3c34d867f0d2615ec7a99031213e4acc23c87bd09663e3c1088fa9009e1fac7ed402d99d64b7401e802d146e02248e28bf481130cec056403d805a16ec51b86390e9e02b405a803d28c617cc05881c2807b0cec7ab402d8b7600b431c874f007a046c38d403d816a02b49a380ad016a518c01e802d0112330c66685bb0e9e49546768cdd0b2e025403f919f0fc2126c3e64089816a401c056403d8b7600b43a780b5015a2f2c01e808928c62f22044d13b01d500b6056802d0112157c61e8bc8811302b405a8a37200e00b45e3925501b618a42dd85e901ba1644099868f226e27742198089283a2f12016d25501b618a405685bb146e26bc2f480dd016a04cc10f8889005a047416d946318f1036e05685bb146e26bc2f480dd016a04cc8038bcb19c2087c08e85d519aa126c29c8344807b0ec492a8a37016200f406e40b597ea26bc51b861301ba02b435c86c11a6618540e180ad022613dc287851b0862134c2c980db265a0d4c3e88c0f016a303206dc0ad022613dc59184e1164902b6056815325b902b659980ad0cd6005c40387cb166a33fc06d90be82a707340568b330cd6005c40387cb09a645141de86870fbe28dc3298b2302a6400c1d893bf0ce617520e6c0ad1666134c2c98687085e26ba056d2dd015a28dc06e80b117ea063c0e1c0cb037f0d4ca2940ad81ba06fc5998345004e0ec44d78b35020a02b458541bf81ba0d4c60c802707622fd4056cb330fae4952037c0ad060a040c1d182e900dd036e0ff89ae818713fc8cf40759762036c061406580ca01d20dec55521d506ee49889ae83730e6c65e41b7a18202642a541af84f6064a0cfd2b30325) (q (ReplayFast.packedGroup 6 0x1ce208802c80af1744043404f81c20b4201ac0830042007c35e864f00ae013c039814501c600d4322808b005a145487f80890749022e010801f0d7a193c02b804f00e600d4208817b09d23db2039c65f0cca1d74016817b0822398a027c057006a007c3228073081a020c0278e6f1cd61094731937b0df21e0c3fb8e46809f020c00f8073081a1914045842502aa3d147a88eb1009e4dea045c08301c6007c039840d006a19147a680899efa11c40a68e3909260b04a40408380ae00d46d184871b9d01ce00f80210d7a065a036c01f0c8a00846dd80ff1e61015e097801f00421af432786810cbe19fc33280570eba01862e485f480af008400f86bd0c9e1a0402b847900b7120c4f04057806a007c01086bd0c9e016c02b812f00421af432786170d7e1a0433f868300c217d4036807314221b4c34a859109c2281c51d85c70faa16f2039c0210d7a193c30b812f00c219fc34085f500da1a0c38786a9101a1f040398a0f0b2216f2039c681025e0184387867f0bea01b4078807309a236c4010870f0d52201c91486bd0c9e1afc02a899d21720a141de8191030501ce0108db100aa26741118a0280db1a044dd8361118a3f44513406180421af432786170d0217942e5802d00c226ec1b08a2722862312030c67f0d06018450884f91475018632f86670d0619ac19a8365220a284c07c8a3c80b7007c01086bd0c9e1a0433f868300b617942e5802d010e285c50d8a09143228741e3920080b719fc01a80210d021a0c02d8a17143626d4504870f06c228fc45f89ff06be088c4cc405b8042007c35e80570c9d00f601083d6806b007c01086bd0c9e1afc32f867f0d06199427b8585006a04bc27a884f007a015e1228086807b13dc32f8665006a04bc27a86830d7e161433f801f00423fe42f286810d7a193c23c8eb4806b008401a80e301d236ea01ac6bf09ee161401a8dd3007a368c02b879b0e6e016c03680611b3d01b633f8683023212ec26b8dde80c30084899403580c2007c20a802d006a015c3cc879b23de1cdc9bd91210ea6520403680731c2e05347234073836a2242036c6810d063d1476b8df914f2083423c80a31bc500d67378415005a179435f84f70b0a01b47a880211e72191435e814d066e38ec6db803511fa3c1a036c6670cfe1a0c7a8833f06320c6c035d2330c7501861c886bf09ee16141ac935c80b71a0c8cf935d1b4636fc0a68dab1b3e06d408b902e80af11c400f86450d021a0c2498491081a1054207844b262d00f634193db233d00de27d8118803f01cc01086810cfe1ba42dd8057003e00dc6dd8f0f1de6038c03091c6806f007c02b86e900e600dc01e805a80c345ec377806100d900f6071803d005a1af40108681041a1eb40ed85bb00da1bbc8bd93b100d5016e00f83b901121ba200fc6e900e61a0433f8087003e020c2fc85c907fa107c6eb8dcf0c8e016a041c6810cfe08f42fc806b881a276c77e937b0df21e0c2e488991e15007e02b86bd00421a040398087041a1eb400f86e90cfe36ec7878ef301c617e44b48039081a1a0495985bb004217241fe8f3d08e6019c377917b01f645fc0d683030292395c0d88eac80af0084340808b041a079c93a82651ba2015c0358dbb1bea0254796406b80d6022c0f38dd100ae1a04106826524ea01cc041823d1bde3bf404ac4530822349a041c08b24ea079c6e880570d02083413286e90cfe366c6e38d7b08a61c142fc8783081a09a4041406b811649d40f38dd100ae1a0410682650dd20ee404a80890c8e01ac2e48f7080d701ac37891d71af617247054095804236ec6fa8f2d0d9a01aa045c021006e3b4c0398ef303ba36ec071867f010e1ba42dd86810bf210346b886ef22f608942e493d4806f01cc04383b90dd200dc044c647010717246eb40378dd201cc04383b9006e191c2e48f0a806f1ba403980870772020c01b85bb278645ec377803d1535020e3238082810f021c0448daf047a3b2a044c23f1325021e0108dbb1da608ec77940838b923baa039c6810cfe17442f84061881a17e202dc6bf0cfe1a0c453847e809308fc7f440458042020c35f8665189e19fc35e81bd20be1344045404380b6371c0218dae804b28441e48a068043008402286810cfe192c2fc4021808a1a0433f85f500c20124022802d004a1a0433f86830bf202bc10685d10e4200846eb8daf1b66372c23b801100be0a7c0ee8a95008e373c6df868702aa056c3c38da31b56367c1d4804301ea039c0d8818080431a041068045004a19fc07793b30dc601cc04a8021010e100c16e82cf0c660042030c025008a012435f86810cfe1a0c35e85f9015e083403086d107d2021c16e8011032605d410740878092011401680250d0219fc3418a9d154e2a8c55280f9153d01263408265041a012202dc039006e3b7a024c05b04ca011401686bf0d0219fc341804901de36a437180951bfe20dc20784d10a6a3812024c26500b601246cd8daf0d02099433f80110d06011c87c8807008a009435f86bd0e424ddc2308dcb1b8e0c7c0c6844d025a2cfa024c045005a009435f86810d061af40308411009237fa030c0450d0219fc2fc864b008a00b4208841501da011401286bf0cfe1a0c35e872126ee11847b680a9015614b4010858e80b7016c02280250d7e19fc341858d1ff209cc772405b84ca) (ReplayFast.packedGroup 6 0xd600f8007007a04dc023800b0b7617cca0e8353188a308401a8c2b0baa04a201ac01f026e002c01e802d011e4b3c61c400b803e002c2f18036801704e400f800b0bbe00da005c035000a001c00f803d026e002c0228645008e0ce41c183a504fe06fc02140478672044c0838d63222e0e82022c00506720e0c3c6400b803e191409b8339000e0e0c02281b70015011609b801f0672001c1c18045074a45b40768218808b00f43ec802c807b007c0038eb7007a007c0908ca480871694053801f807a007c1df403d86a20d6457d401f8fa6494c00f8097007a05dc09c87d3003e025c11a8042807b011c01e87d3003e025c00b88070f96001c022819303f242fc6bc8d731a1a033c0848d28808b01143e9801f012e005c40387df0f96494c34380070ca60502023c045007a1f4c00f8097046a2dd2022c7d3003e010e0218096807b00f401c4043802e201c3e5873d217e1eec176403d807a1f4c00f8097002e201c3e5932d26a100de5b88353188d007e01a813f006e00f41a9801e807b1f4c03b9252803f1f4c92980370c26001c00f8005289e1f5c624401f800e02c468587d324a600dc6b3834b0916007c6b24039936e0d4c4eb4037831e04e201acc4506a62dba018c48b005900ae1e3802c804331142f48c4a803f17840164011a59e2d72003c00706a64d0a003c91d06c22bea002c005006a1e2a002c02b006a001401086bd00220bd40034011a8aa0012003c0050dc60014018815702ba00b400f86bf0cfe1a0c0d58037000e00447508deb1dca06544b081188023007c340867f0021001e0108e1b1c4e09c40034037805a0014340867f0d062b2c558820b078e011c719401f80721214010803700ba011400f4037807200f408a8043009200c419b800500e205440ae86170abe202424286830cbe199c5de83350566034c0e3916102fa012c01b92da809700847af8f35072e3b02024c00500e200c40a8815d004219fc3f786eb0221010e01e802d008600c400280210d0219fc0ae8f350bea1b8ca2a85bb0b96381477282031e05010e27e8118807b00c400286bf0d0600d4016815d02ae38e42c680c2807300c40028039007a05740218683000a1a0432f867f0cca05440ab875d1c72033406f86551051010e0028683005a010c06181571c7100f601e80050d7e04540d586e3006200140ae840d007a04540c480390d06185c01086810092014c79a8ec11efa03a40da8471233e075439887390f0612341e488ab1b06062c882403d806200140ae8031009e00f401c86830c2e0084024804b00a63cd47608f7d01d211c48cf807f022e20cc4bf80bd2209014e34184bb233d012e0278683000a197c33f86651c7201fc0a8875d024501263418049233e012c01b8e32809f055c002404b88520012024c00508523db201ec0390d0600c40028681005a030c021803d1eda011e025883480870574002403d8d061a048cf83c7072500e601880050d7e05742c34031806200d62118004806300c435f86810d061af4016817b0b923d147428461039100c600286bf25d210ac2e48edd0b1100ae01086bd0c9d007e35f86610102021406380fc800b015c01a855f003e0084340867f0d7a00142f2864f0c2e00ac1bf8f77008e36ba015c00500ae107c6e780210d7e199c33f86831b56163401583a3041201ac84d402b80ae008400f86bd0c9e17941d38034800b015c206801f0c8a008435e864f01c6179420f841b000a3db479a803900563b9401e804901fe1bdc7ba86df03e20644790402b80423cd400f80570bca103432286810d7a08340f2826506923c0a002c05b09ae015c010801f08361a043418119000a00ac0188039008609b4719820d2566019c952402b800a016c26b811900ae008400f841b0bca038c35e86810d06013c37782490056083495981e504ca01b402c92a500ce014c136406781464d9a02cc01f0c8a008471387ed1c3d00ae0028057003e008435e864f0c2e179401a855f0d0219fc0158191008f0a140088809008d00ae002805b09ae046402b801f083600ac01a86bf1c36392c3428e7b2302071c29f80592851013e02b840d00cd001602d84d700ae106c015806900ae038c206804f0f3247bc002806680d3008400f86bd0bfe193a027c057003e038c20686450d02013c1068265000a01b40348057081a007c3228021108a3cc2036c057081a007c322802100d90016010800500723cb477e8f691cc611bc14881791d7101b679683491df901a61a488451dfd013e0718043010e013c036808300ae103404380690dee1b7c377917b0492007c3228e671dc23bfc34280e505323bbc47e8e9506063c747ad83910709013e02b840d0042010c043801f0c8a3cb477e829106920d6c027405b80ae008400f841b083e179407186bd0c9e1034340867f0d06016c122902108f2010c04380690df21e0c03e92e9109d020e02b840d01c6021c03486f90f06007c322884480fb015c206801f0c8a3db44228f74805700d402b840d003e0084340867f0d061af40e584f10c9e107c02d824508f200ac043814906061d1c0b4884f00f9015e02b802d082a015c016801f00421af4327840f02f6371a02bc0570106373a02bc03500421a04341848100e6020c79a8f6d07d24ddc1d5887f089638143958057011a3b92041c035003e008435e84e3032d))) (q (q (ReplayFast.packedGroup 6 0x45bc1de914502560d12021c029002e201c3e5800d03f216c41de93bf25d500de00b88070f9616c41de800d217e00a41768267142a23ea014c017100e1f2c0068021032607e42d883bd005245bc176811504cd00a600b88070f9600840c9802583f20d8a00ac049012e005c40387cb0042064c0fc90bf0051003633580210b4a005c40387cb2452009401b8043002a012c098810d06560bfc0068af880970054024c02100c9005601b8017100e48a43e5804902620f2412c832b0ca20bfc00a40498042064c0108017100e1f2c02181f9073d01160108192808700dc0128017100a41cc40387df0042010c02286870092012c1a88c8b1d260d0c18e404b86a23222024c017100e0f240848014808b010c8e680430042005c40387cb0b4a45141a88162808727e400b88070f96008404d4037a5ea006c985800b233d009600b88070f9600dc0fc90bf004a219201bc025002e201c9148037005a010c00385372615010e00d80210086134201bc02109a23f4401285a500e900a64fc8c24804b08d400d4021804200a40108037004a19ac00b88070f960112014c029006f00943358017101a006c3008c96804319ac0128021002e201c3e5803700924cb464b4049804a00843358017100e1f2c00d86150b4a231c85f8d530611011685f88fa806f0094010866b002e201c3e583b903fe42fc3a14029804a03cc010402580361bb400d80210cd6005c40380a3022a099c0fc8049004500863358017101a006c30a834500420cb43358345003618540198d53002e0d1400d88070f9645141de82ed03f21f7c2c98607039d00863358017100e1f2c17681f90fbe0d1400d8593228a0ef430392ea8037006c012401d806e001a00dc13b012e005c40387cb217e07e48a283bd003a1f7c0c9802100aa0d7c862801b0ead008609d8097002e201c3e590bf0b4a490c1ab928501ae007409d8097002e201c3e590bf03f2064c3069145077a1574234804522861d5c75590e708fa207c0148c1328c9007609d8097002e201483988070fbe1f2c1818391003a00840128593217e07e40c993b90d0e186c87b831d1d2651142af81c103c610b436d84970a6249740034025803a20ea010c01d14ee0d4c019401f8a86001a00ec13b012e005c403835f0f961534176401b885a09344d5400d80ea04ec6b686a70036051428886a50dca1b0435d800d0aae220c9598479254a05840e880211b820a1c92b401380161ae435b86bb000e007c0098223050a45c41d183a50fea380c9538ebb034a055c2be4013803e1adc00380490146009400e8013072a1c4c2998726803b1aec01281a5003e012435c86b70ce219a4339800b02ae1b8c0a583a10242180c0258ce70eba00747a9404b803e012405186b90ce21b8c30186bb004a06940ab812102b251740a5811500161adc3348673070606bc7a7857f18be4d6c68b884f02160242012c01f0092028c16986710d7219cc005921313e2012c37181211fc6180c02783371db2109c0128f46809f1adc90d8690809727c490986b70cd219cc009815f0e260cdc19e81af03321d7413a40498d761ae46b58e81034d007e35d801f0d761adc0058189072245c41d187f515320dac95380a304f23aec02486250dae1c1c37e87130e16466c905805f1eba0ada024c6bb0d6e0e8c1b58279001645c41d28c050d7219b40ab81a502d63a0490d82150f5a04f40c785e12652094200fc27b00f2069a009c6b7280e0cca005c5571d6e2cbc7e8804b0026012441b800b03260cdc8b88383035e09f400f404980963f44597801307d23adc02485f880973f442ab8be1060a0324037809d0096002484185110b1d012e19b8050804b07e40c98c5f0af207fc0124049806a0eec3718708808b183400840438c1e00da01ec5291d6e04d2002c0050ced00e600282aa806f00142584035800a47fa011c00524b500860028f8e803f0014512401d84ea19ac5cd4011800a1b0a005c66b17620044005809714e10046008801d012e0e4a00ec00b012e2bcc0168011003e067c353801d0186008200ed45d003a17e2010c005005a004486c88072452007c04b90970c1e12c4689919f0b56001a00fc6a70146027c2b985f88023066c00880130aae007c08a8dc9035e0e8c1b291112409007e0cd801121f2201c3b080130016025c1a98bad094e4d3a009c0050aae185405d925b0146169c6aa8e81042235aa008c00b012e2bca005c005012e425c03f819b068a1d6c8ff83bb0d6e002437180a3000e421c3858433167d001e09b8007003e002c0a3919e8017002c00880388017001c0058bd68023004401e802d078612d4225801f00160cf41d2802107d2008c16d85e3041a0294009873d2055008e0038011007a00b42458d688043004400f800b007a00b42f485df014a000410f848b1ae9001e00f8eb7000d00460088023003e001c005803d067a4494080832f0d8e06742d34011807a007c2f48113000e002c19e9125238a178c30e820d00261cf40088101283a056436c401182522cea005c007003e00f409b8047001605c400883e7003e00f400580110b4a00b4245835300410046003801f007a04dc023800b02e217a40168b7509162cea005c00b0b76001c00f803d026e011c01685f3283a00d45b78b3b078a204c3e887a7006e2d3485d8010806f007c09b871901ad) (ReplayFast.packedGroup 5 0x4b3c20440079f523e447c68f89036a188a002c015024200541d083a5054e004c05f825f013e4b3c2ae800927ba0b945058f7f1be6353c04c811f000a00dc106800f0be616040fb802f000e007a007c013074a176c004c015004e003c2ae941d008e449404f80090749003e00883a50c9a00548e292cf017e009c2f4801d041a00941f48231008a0c7c0079031233e508c4204011a38a00541d2864d224a02fc2f4820d02261ac426b8025004e0fa42f18033008e0e0c4d080110086011401c831f02fe0102022c20d064e40aa021c3210071010626b8231109600dc020815f009a0684390856109aa3462020c6e328cd00ce00a912509ae009c2f187f50811006e00a80bf00fd002600a833d02261ae400491170035004e00980228053005401e807e804f048400a4025828e005200dc01513421fd4673801b004e4b142be40218bbe005200dc1c504a500662f380158042006400d802106a60054012401f8066007a008c029002100ee01d80bf003500ee75b800b004100b6031802c806f14bc88340078882001a019c4af000d00a62a88006804f1adc003401980360094005807e800717bc01280030041003600685e30041003600685e3000500362f1802480070b6c3078003031e0184327400380324eb42f28e21074e36c416d83a5066e063c00686170c1e009c75987d5000600a42df400d801a317a014c00d01b1009e00686d2804b003458f4021801a0d5200dc00d07e90066020800d8032003403f83530171006600d801907e200640058c0a80372b6400cc00d0032009c010801b192d0086151803280371f5c9758019801a009c00b80190036002c7e8802d180e002c43281050916127a00dcfd10032009487c880520e61a1c00b802d003620ec08294051d26122c91c8a7c8033005c010801900370b0c6e1401980420034058801b002e00643eb883a803343e4402907300324f5c9be40198052006418180070aca158c5448105280a212452282c9057a0d4c0494029a1f2201483986871d262a22010c00d004e02c40104025801a009c010cbef0065006e01d800d80360034116401b801a2ec400680d70016332a00bc9d1002e01fc4c789ab00160ac200bc9d106a6263c0d480158016032a006c66b002e201c3e58021001a0094268400d8cd6005c40387cb001a006c2ad8029002a0bb41338115006e0a040d5401583f20114432866b002e201c3e58015001a512c8a2942d005900a601486731986003201bc00d0cd6005c40387cb002a42fc2d882ed077a0f141338359005a045447f8045196500a63358021008613440068127006e0034010804309a200a400b88070f96)) (q (ReplayFast.packedGroup 4 0x1340188032809b00540588613001616ec181821f0266012e08e8103003500be1ac8028802300fc0028029005e0024008402f8052005c2c8821f005e211c09287c8805f14e410f81ff0d2e12e413387d506f5006e0178031003500fe2a3807f0a8e0342008c3590021007e01f801e8083055c00f40098012007e00f803d807a035a00fc041003d00461a98010800300046c740158bd20052024c00107a5011e0008c02808b00045d84043800204ea020c6cb002900fe87d8014807b14a400a403b800232c201cc001127100de0008bf6806700045da402f80023212016c0011279009e0008cbe804b00045df401f8d6a005200ec001150d006e0008cb480270004489401180022e82007c0011801002e2f6801480130cec00a400780024baa002d30b0003005419e8015007a006c97d803b000a009c00481bb000a001c0138025056a005496783a5000a001c17480270e3e0e841538189022600040a781a280031c848d187dd0002017c26a800b005a01cc808905b1fee417423b81b1053e01ea005cf8d1f4a3e247c5803f03621682003c0070016034400d400787420e941538009221a00540138025000a003c1f483a500124f741d08cef0312006c96780bf01660114390831f09aa04b400380b72059003e00a85df002a0e9400493dd004e) (ReplayFast.packedGroup 3 0x40108007009100060148359007e01140028007000600ac00c80008007000c02180090046028c3768b7700821c22004c02906c20d4c0094003800600a41a980368007000c0188007005200640234003800e00240018019004d000e00180098052002c004803d06c23aac0164009800e00a40068009001e00d41af801c801f001c01483610071002e00d8007001a00ea004c009003d001e0178007002200a41a9800e800f010c003802f002e16ec00a800b0c2602c401980090266009410f804a80670024019401f803e03aa019c017001600bc02180070162)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43546 : (runProg 6 (evenMask 217) (s43546,get4 s43546 0) p43546).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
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
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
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
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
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
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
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
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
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
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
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
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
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
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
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
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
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
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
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
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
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
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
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
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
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
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  intro h28 h30 h40 h48 h64 h76 h80 h84 h90 h93 h99 h104 h116 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u94 := (R u30 Z1500 30)
  have u35 := (R u99 Z1765 99)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s43546 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3840,(R Z7322 u28 28),(R u1 Z3 1)⟩,⟨Z882,(R Z5140 u84 84),Z882,Z882⟩,⟨(R u99 Z1808 99),(R Z5515 u93 93),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6078,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4407 u93 93) u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1121,Z5238,Z1121,Z1121⟩,⟨(R u99 (R u71 Z2021 71) 99),Z5598,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6244,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4951 u90 90) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5335 u90 90) u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2264 u12 12) u48 48),(R Z5706 u127 127),(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨Z3376,Z6428,Z3376,Z3376⟩⟩,⟨⟨Z647,(R Z5043 u117 117),Z647,Z647⟩,⟨Z1584,(R (R Z5400 u48 48) u90 90),Z1584,Z1584⟩,⟨(R Z2452 u127 127),(R Z5841 u48 48),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3637,Z6698,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3884,Z7503,(R u65 Z23 65)⟩,⟨Z935,(R Z5166 u84 84),Z935,Z935⟩,⟨(R u99 Z1853 99),(R Z5534 u93 93),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2830,Z6120,Z2830,Z2830⟩⟩,⟨⟨Z292,(R Z4539 u117 117),Z292,Z292⟩,⟨(R u7 Z1149 7),(R Z5261 u48 48),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2112 121),(R Z5621 u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3058 121),(R Z6294 u80 80),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4973 u93 93),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1378,(R (R Z5351 u90 90) u127 127),Z1378,Z1378⟩,⟨(R u76 Z2283 76),(R Z5748 u117 117),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3427,Z6478,Z3427,Z3427⟩⟩,⟨⟨Z696,(R Z5068 u84 84),Z696,Z696⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R Z5418 u93 93),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R u121 Z2548 121),Z5960,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3707,(R Z6829 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4172 u84 84),Z7574,(R u1 Z44 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5193 u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1902,(R Z5557 u93 93),Z1902,Z1902⟩,⟨(R Z2876 u127 127),Z6168,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4913 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1193,(R Z5292 u48 48),Z1193,Z1193⟩,⟨(R Z2160 u58 58),(R Z5647 u117 117),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u126 Z3207 126),(R Z6334 u80 80),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4990 u127 127),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u30 Z1448 30),(R Z5368 u90 90),(R u30 Z1448 30),(R u30 Z1448 30)⟩,⟨Z2339,(R Z5782 u127 127),Z2339,Z2339⟩,⟨Z3501,(R Z6534 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5085 u84 84) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1720,Z5441,Z1720,Z1720⟩,⟨(R (R Z2637 u35 35) u52 52),(R Z5992 u28 28),(R (R Z2637 u35 35) u52 52),(R (R Z2637 u35 35) u52 52)⟩,⟨Z3754,Z6893,Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z141,(R Z4291 u90 90),(R Z7765 u28 28),Z141⟩,⟨(R (R Z1074 u93 93) u117 117),Z5216,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z1971 u104 104),(R (R Z5576 u93 93) u127 127),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u121 Z2950 121),Z6200,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4935,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1229 u84 84),(R Z5315 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2219,(R Z5683 u117 117),Z2219,Z2219⟩,⟨Z3328,Z6378,Z3328,Z3328⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z5019,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5384 u90 90),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2413,(R Z5810 u127 127),Z2413,Z2413⟩,⟨Z3564,Z6588,Z3564,Z3564⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5114 u84 84) u93 93) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1755,(R Z5488 u48 48),Z1755,Z1755⟩,⟨(R u116 Z2695 116),Z6036,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3805,Z7086,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3860,(R Z7399 u80 80),(R u1 Z7 1)⟩,⟨Z909,(R Z5148 u84 84),Z909,Z909⟩,⟨(R u99 (R Z1816 u67 67) 99),(R Z5519 u93 93),(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R Z2745 u61 61),Z6092,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z259,(R Z4416 u93 93),Z259,Z259⟩,⟨(R Z1127 u94 94),(R Z5243 u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u40 Z2036 40),(R Z5604 u117 117),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u57 Z3020 57),(R Z6254 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4956,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1362 u28 28),(R (R (R Z5339 u90 90) u93 93) u127 127),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2271,(R Z5718 u48 48),Z2271,Z2271⟩,⟨Z3384,Z6440,Z3384,Z3384⟩⟩,⟨⟨Z652,(R (R Z5053 u117 117) u127 127),Z652,Z652⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5405 u90 90),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R Z5846 u48 48) u127 127),(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,⟨Z3661,(R Z6721 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4057 u90 90),Z7518,(R u65 Z31 65)⟩,⟨Z942,(R (R Z5173 u48 48) u84 84),Z942,Z942⟩,⟨(R u116 Z1860 116),(R (R Z5541 u93 93) u127 127),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2836,Z6128,Z2836,Z2836⟩⟩,⟨⟨Z296,Z4644,Z296,Z296⟩,⟨(R u71 Z1165 71),(R Z5267 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2121 121),(R Z5628 u117 117),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6302 u80 80),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4977 u93 93),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1386,(R Z5355 u90 90),Z1386,Z1386⟩,⟨(R u76 Z2287 76),(R Z5764 u117 117),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3443,(R Z6496 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z5073 u84 84) u90 90),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u1 Z1666 1),(R Z5423 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z5968,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3716,(R Z6845 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4201,(R Z7589 u28 28),(R u65 Z64 65)⟩,⟨Z1025,(R Z5197 u90 90),Z1025,Z1025⟩,⟨(R Z1923 u117 117),(R (R Z5562 u93 93) u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z6176 u80 80),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4919 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1201,Z5300,Z1201,Z1201⟩,⟨Z2177,Z5654,Z2177,Z2177⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6348 u80 80),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z545 u67 67),(R Z4995 u48 48),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R u30 Z1455 30),(R (R Z5372 u90 90) u127 127),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2347,(R Z5789 u48 48),Z2347,Z2347⟩,⟨Z3512,(R Z6546 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u71 Z748 71),(R Z5091 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1729,(R Z5447 u48 48),Z1729,Z1729⟩,⟨(R u116 (R u99 Z2645 99) 116),Z6000,(R u116 (R u99 Z2645 99) 116),(R u116 (R u99 Z2645 99) 116)⟩,⟨Z3775,Z6900,Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z164,(R Z4308 u90 90),Z164,Z164⟩,⟨(R u30 Z1078 30),(R Z5224 u93 93),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z1975,(R (R Z5582 u93 93) u117 117),Z1975,Z1975⟩,⟨(R u121 Z2954 121),Z6212,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R Z4939 u90 90),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R Z1234 u84 84),(R Z5321 u90 90),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u99 Z2224 99),(R Z5687 u48 48),(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨Z3337,Z6392,Z3337,Z3337⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z5027,(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨Z1555,(R Z5388 u90 90),Z1555,Z1555⟩,⟨(R Z2425 u48 48),(R Z5820 u48 48),(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3572,Z6606,Z3572,Z3572⟩⟩,⟨⟨(R u65 Z845 65),(R Z5118 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1759,(R (R Z5493 u48 48) u127 127),Z1759,Z1759⟩,⟨(R u116 Z2703 116),(R Z6044 u80 80),(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3823,(R Z7133 u28 28),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3864,(R (R Z7445 u28 28) u80 80),(R u1 Z13 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5155 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u40 Z1831 40),(R Z5523 u93 93),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u126 Z2815 126),Z6104,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z270,Z4440,Z270,Z270⟩,⟨(R u7 Z1135 7),Z5247,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R u40 Z2054 40) u48 48),(R Z5610 u48 48),(R (R u40 Z2054 40) u48 48),(R (R u40 Z2054 40) u48 48)⟩,⟨(R u57 Z3030 57),Z6262,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4962 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1366 u28 28),(R Z5343 u90 90),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u76 Z2275 76),(R Z5731 u127 127),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3390,Z6452,Z3390,Z3390⟩⟩,⟨⟨Z657,(R Z5060 u84 84),Z657,Z657⟩,⟨Z1606,(R Z5409 u90 90),Z1606,Z1606⟩,⟨(R u57 Z2509 57),(R Z5850 u48 48),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3670,(R Z6796 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z35,Z4092,(R Z7528 u28 28),Z35⟩,⟨(R (R Z964 u67 67) u84 84),(R (R Z5179 u84 84) u117 117),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1877,(R (R Z5547 u93 93) u117 117),Z1877,Z1877⟩,⟨Z2848,Z6136,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z306 7),(R Z4904 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1172 71),Z5275,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2128 121),(R Z5633 u48 48),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u116 Z3105 116),(R (R Z6310 u28 28) u80 80),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R Z514 u12 12),Z4981,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1391,(R Z5360 u90 90),Z1391,Z1391⟩,⟨Z2306,(R Z5771 u48 48),Z2306,Z2306⟩,⟨Z3469,Z6510,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5077 u84 84) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1695 65),(R Z5429 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z5976,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3725,Z6885,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4252 u127 127),(R Z7596 u28 28),(R u65 Z68 65)⟩,⟨Z1041,(R (R Z5201 u48 48) u90 90),Z1041,Z1041⟩,⟨Z1931,(R (R Z5566 u48 48) u93 93),Z1931,Z1931⟩,⟨(R u57 Z2939 57),Z6184,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4923 u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1207,(R Z5306 u127 127),Z1207,Z1207⟩,⟨Z2186,(R Z5662 u127 127),Z2186,Z2186⟩,⟨Z3318,Z6356,Z3318,Z3318⟩⟩,⟨⟨(R u76 Z580 76),Z5002,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5376 u90 90),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u126 Z2384 126),(R Z5795 u127 127),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3522,(R Z6558 u28 28),Z3522,Z3522⟩⟩,⟨⟨Z761,(R (R Z5102 u84 84) u93 93),Z761,Z761⟩,⟨Z1739,(R Z5466 u48 48),Z1739,Z1739⟩,⟨(R u116 (R u99 Z2649 99) 116),Z6016,(R u116 (R u99 Z2649 99) 116),(R u116 (R u99 Z2649 99) 116)⟩,⟨Z3782,Z6976,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4319,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1088,(R Z5229 u93 93),Z1088,Z1088⟩,⟨(R u40 (R u7 Z1986 7) 40),(R (R Z5586 u93 93) u127 127),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u121 Z2958 121),Z6224,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R Z4943 u90 90),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R u57 Z1248 57),(R (R Z5327 u90 90) u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u99 Z2233 99),(R Z5691 u48 48),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3352,Z6404,Z3352,Z3352⟩⟩,⟨⟨Z615,Z5034,Z615,Z615⟩,⟨Z1564,(R Z5392 u90 90),Z1564,Z1564⟩,⟨Z2429,(R Z5827 u127 127),Z2429,Z2429⟩,⟨Z3609,Z6626,Z3609,Z3609⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5126 u84 84) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1763,(R Z5507 u127 127),Z1763,Z1763⟩,⟨(R u116 (R Z2714 u84 84) 116),Z6052,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,⟨Z3827,Z7206,Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3880,Z7489,(R u1 Z18 1)⟩,⟨Z919,(R (R Z5161 u84 84) u117 117),Z919,Z919⟩,⟨(R u99 Z1846 99),(R (R Z5528 u93 93) u117 117),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2826,(R Z6112 u80 80),Z2826,Z2826⟩⟩,⟨⟨Z288,Z4469,Z288,Z288⟩,⟨(R u7 Z1143 7),Z5256,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2086 57),Z5614,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3034 57),Z6278,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z460,(R Z4969 u93 93),Z460,Z460⟩,⟨Z1373,(R Z5347 u90 90),Z1373,Z1373⟩,⟨Z2279,(R (R Z5737 u48 48) u127 127),Z2279,Z2279⟩,⟨Z3417,Z6462,Z3417,Z3417⟩⟩,⟨⟨(R u30 Z666 30),(R Z5064 u84 84),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u30 Z1620 30),(R (R Z5413 u90 90) u117 117),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u121 Z2535 121),(R (R Z5871 u117 117) u127 127),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3691,Z6814,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4121 u84 84),Z7553,(R u1 Z39 1)⟩,⟨Z971,(R (R Z5187 u84 84) u117 117),Z971,Z971⟩,⟨Z1893,(R Z5551 u93 93),Z1893,Z1893⟩,⟨(R (R Z2872 u117 117) u127 127),Z6154,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4909 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1182,(R Z5285 u48 48),Z1182,Z1182⟩,⟨Z2145,(R (R Z5637 u48 48) u127 127),Z2145,Z2145⟩,⟨(R u126 Z3197 126),(R Z6318 u80 80),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z519,Z4986,Z519,Z519⟩,⟨Z1427,(R Z5364 u90 90),Z1427,Z1427⟩,⟨(R (R Z2320 u46 46) u61 61),Z5777,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3475,Z6522,Z3475,Z3475⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5081 u48 48) u84 84) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1703 65),(R Z5436 u48 48),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2611,Z5984,Z2611,Z2611⟩,⟨Z3735,Z6889,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z87,(R Z4263 u90 90),(R Z7737 u28 28),Z87⟩,⟨Z1049,(R Z5205 u90 90),Z1049,Z1049⟩,⟨Z1959,(R (R Z5570 u48 48) u93 93),Z1959,Z1959⟩,⟨(R u57 Z2946 57),Z6192,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4927,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1222,(R Z5311 u127 127),Z1222,Z1222⟩,⟨Z2196,Z5672,Z2196,Z2196⟩,⟨Z3322,(R Z6364 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u76 Z587 76),(R Z5008 u117 117),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5380 u90 90),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u126 Z2391 126),(R Z5800 u48 48),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3546,Z6572,Z3546,Z3546⟩⟩,⟨⟨(R (R Z783 u12 12) u48 48),(R (R (R Z5108 u48 48) u84 84) u93 93),(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨Z1749,Z5482,Z1749,Z1749⟩,⟨(R u99 Z2658 99),Z6028,(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3789,(R Z6997 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4396 u48 48) u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1108,(R Z5233 u93 93),Z1108,Z1108⟩,⟨(R u7 Z1997 7),(R Z5591 u48 48),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2962 121),(R Z6236 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4947 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1277 121),(R (R Z5331 u90 90) u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2244,Z5699,Z2244,Z2244⟩,⟨Z3359,(R Z6412 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z623,(R (R Z5038 u48 48) u117 117),Z623,Z623⟩,⟨Z1574,(R (R Z5396 u90 90) u127 127),Z1574,Z1574⟩,⟨Z2438,(R Z5832 u117 117),Z2438,Z2438⟩,⟨Z3620,Z6664,Z3620,Z3620⟩⟩,⟨⟨Z864,(R (R Z5131 u48 48) u84 84),Z864,Z864⟩,⟨(R u99 Z1796 99),(R Z5511 u93 93),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u116 (R Z2718 u84 84) 116),(R Z6062 u28 28),(R u116 (R Z2718 u84 84) 116),(R u116 (R Z2718 u84 84) 116)⟩,⟨Z3833,(R Z7253 u28 28),Z3833,Z3833⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3854,Z7339,(R u1 Z4 1)⟩,⟨Z885,(R (R Z5141 u48 48) u84 84),Z885,Z885⟩,⟨(R u99 (R Z1813 u67 67) 99),(R Z5516 u93 93),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6080,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4408 u93 93) u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1123 u94 94),(R Z5240 u48 48),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z5599,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6246,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4952 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1341,(R (R (R Z5336 u90 90) u93 93) u117 117),Z1341,Z1341⟩,⟨(R (R Z2268 u12 12) u48 48),(R Z5710 u48 48),(R (R Z2268 u12 12) u48 48),(R (R Z2268 u12 12) u48 48)⟩,⟨Z3378,Z6434,Z3378,Z3378⟩⟩,⟨⟨(R Z649 u93 93),(R Z5046 u127 127),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1585,(R (R Z5401 u48 48) u90 90),Z1585,Z1585⟩,⟨(R Z2453 u127 127),(R (R Z5842 u48 48) u127 127),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3641,Z6700,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3885,Z7504,(R u65 Z28 65)⟩,⟨Z938,(R Z5169 u84 84),Z938,Z938⟩,⟨(R u116 (R u99 Z1854 99) 116),(R (R Z5535 u48 48) u93 93),(R u116 (R u99 Z1854 99) 116),(R u116 (R u99 Z1854 99) 116)⟩,⟨Z2831,Z6122,Z2831,Z2831⟩⟩,⟨⟨Z293,Z4548,Z293,Z293⟩,⟨(R u71 Z1158 71),Z5262,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2115 121),Z5622,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3059 121),(R Z6296 u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z473,(R Z4974 u93 93),Z473,Z473⟩,⟨Z1379,(R Z5352 u90 90),Z1379,Z1379⟩,⟨(R u76 Z2284 76),(R Z5752 u127 127),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3428,Z6484,Z3428,Z3428⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z5069 u84 84) u117 117),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5419 u93 93),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R Z2556 u117 117),Z5962,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3708,Z6835,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4176 u84 84) u117 117),(R Z7578 u28 28),(R u1 Z45 1)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z5194 u90 90) u93 93),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1919,(R (R Z5559 u48 48) u93 93),Z1919,Z1919⟩,⟨(R (R Z2877 u117 117) u127 127),Z6170,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4914 u48 48) u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1195,(R Z5296 u48 48),Z1195,Z1195⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5649 u117 117) u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z6336 u80 80),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u76 Z526 76),Z4991,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u30 Z1449 30),(R (R Z5369 u90 90) u117 117),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2342,(R Z5783 u117 117),Z2342,Z2342⟩,⟨Z3503,(R Z6536 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5086 u84 84) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1723,(R Z5442 u127 127),Z1723,Z1723⟩,⟨(R (R Z2638 u35 35) u52 52),Z5994,(R (R Z2638 u35 35) u52 52),(R (R Z2638 u35 35) u52 52)⟩,⟨Z3756,Z6895,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z160,(R Z4295 u90 90),Z7804,Z160⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5221 u127 127),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R Z1972 u104 104),(R Z5579 u93 93),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 Z2951 121),Z6202,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R Z4936 u127 127),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R Z1230 u84 84),(R Z5316 u90 90),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u99 Z2220 99),Z5684,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨Z3331,Z6380,Z3331,Z3331⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z5020 u127 127),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5385 u90 90),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2415,(R Z5817 u48 48),Z2415,Z2415⟩,⟨Z3568,Z6592,Z3568,Z3568⟩⟩,⟨⟨(R u1 Z828 1),(R Z5115 u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1756,(R Z5489 u48 48),Z1756,Z1756⟩,⟨(R u116 Z2697 116),Z6038,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3806,Z7091,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3861,(R Z7402 u80 80),(R u1 Z9 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5150 u48 48) u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u99 (R Z1817 u67 67) 99),(R (R Z5520 u93 93) u127 127),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R u126 Z2809 126),Z6098,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z267,(R (R Z4419 u93 93) u127 127),Z267,Z267⟩,⟨(R Z1128 u94 94),Z5244,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u40 Z2042 40),Z5605,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u57 Z3021 57),(R Z6256 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4958,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1363 u28 28),(R Z5340 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u76 Z2272 76),(R Z5725 u48 48),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3385,Z6446,Z3385,Z3385⟩⟩,⟨⟨Z653,(R (R Z5057 u84 84) u90 90),Z653,Z653⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5406 u90 90),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R Z5847 u48 48) u117 117),(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,⟨Z3663,(R Z6754 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4060 u90 90),(R Z7523 u28 28),(R u65 Z32 65)⟩,⟨Z943,(R (R (R Z5174 u48 48) u84 84) u117 117),Z943,Z943⟩,⟨(R u116 Z1864 116),(R Z5543 u93 93),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2837,(R Z6130 u28 28),Z2837,Z2837⟩⟩,⟨⟨Z297,(R Z4649 u48 48),Z297,Z297⟩,⟨(R u71 Z1167 71),Z5268,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2123 121),Z5629,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6304 u80 80),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z484,(R (R Z4978 u93 93) u127 127),Z484,Z484⟩,⟨Z1388,(R (R Z5356 u48 48) u90 90),Z1388,Z1388⟩,⟨(R u76 Z2288 76),(R Z5768 u48 48),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3445,Z6500,Z3445,Z3445⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R (R Z5074 u84 84) u90 90) u93 93),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R (R Z5424 u48 48) u93 93),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z5970 u80 80),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3718,Z6852,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4221,(R Z7591 u28 28),(R u65 Z65 65)⟩,⟨Z1027,(R Z5198 u90 90),Z1027,Z1027⟩,⟨Z1924,(R Z5563 u93 93),Z1924,Z1924⟩,⟨(R u116 Z2911 116),Z6178,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4920 u84 84) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1203,Z5301,Z1203,Z1203⟩,⟨Z2180,Z5655,Z2180,Z2180⟩,⟨(R (R Z3234 u61 61) u64 64),Z6350,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z574 76),Z4997,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1458,(R Z5373 u90 90),Z1458,Z1458⟩,⟨(R u126 Z2377 126),Z5791,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3517,(R Z6548 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5095 u48 48) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1734,(R Z5450 u117 117),Z1734,Z1734⟩,⟨(R u116 Z2646 116),Z6006,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3776,Z6920,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4311 u90 90) u127 127),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1079,(R Z5225 u93 93),Z1079,Z1079⟩,⟨(R Z1976 u104 104),(R (R (R Z5583 u93 93) u117 117) u127 127),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2955 121),Z6218,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4940 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1235,(R Z5322 u90 90),Z1235,Z1235⟩,⟨(R u99 Z2226 99),(R Z5688 u48 48),(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3339,Z6398,Z3339,Z3339⟩⟩,⟨⟨Z599,(R Z5029 u48 48),Z599,Z599⟩,⟨Z1557,(R (R Z5389 u90 90) u127 127),Z1557,Z1557⟩,⟨(R Z2426 u48 48),(R Z5821 u48 48),(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3574,Z6608,Z3574,Z3574⟩⟩,⟨⟨(R u65 Z847 65),(R Z5121 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1760,(R Z5498 u127 127),Z1760,Z1760⟩,⟨(R u116 Z2704 116),Z6046,(R u116 Z2704 116),(R u116 Z2704 116)⟩,⟨Z3824,Z7141,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3866,(R (R Z7449 u28 28) u80 80),(R u1 Z15 1)⟩,⟨(R Z915 u90 90),(R (R Z5156 u84 84) u127 127),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1833,(R Z5524 u93 93),Z1833,Z1833⟩,⟨(R u126 Z2816 126),Z6106,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z271,(R Z4443 u48 48),Z271,Z271⟩,⟨(R u7 Z1137 7),Z5248,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R u40 Z2055 40) u48 48),Z5611,(R (R u40 Z2055 40) u48 48),(R (R u40 Z2055 40) u48 48)⟩,⟨(R u57 Z3031 57),Z6264,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z436,(R Z4966 u93 93),Z436,Z436⟩,⟨Z1369,(R Z5344 u90 90),Z1369,Z1369⟩,⟨Z2276,(R Z5732 u48 48),Z2276,Z2276⟩,⟨Z3412,(R Z6454 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u30 Z658 30),(R Z5061 u84 84),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u30 Z1608 30),(R Z5410 u90 90),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u57 Z2512 57),(R (R Z5851 u48 48) u127 127),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3672,Z6797,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4093 u48 48),Z7533,(R u1 Z36 1)⟩,⟨(R (R Z966 u67 67) u84 84),(R Z5181 u84 84),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1879,(R Z5548 u93 93),Z1879,Z1879⟩,⟨Z2849,Z6138,Z2849,Z2849⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4905 u84 84) u90 90),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1174 71),(R Z5276 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2131,(R (R Z5634 u48 48) u117 117),Z2131,Z2131⟩,⟨(R u116 Z3117 116),(R (R Z6312 u28 28) u80 80),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R Z515 u12 12),Z4983,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1392,(R Z5361 u90 90),Z1392,Z1392⟩,⟨Z2310,(R Z5772 u48 48),Z2310,Z2310⟩,⟨Z3470,Z6512,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5078 u84 84) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R (R Z5430 u93 93) u127 127),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u116 Z2589 116),Z5978,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3726,(R Z6886 u80 80),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4259 u90 90) u93 93),Z7601,(R u65 Z69 65)⟩,⟨Z1044,(R Z5202 u90 90),Z1044,Z1044⟩,⟨(R u40 Z1937 40),(R (R Z5567 u48 48) u93 93),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u57 Z2940 57),Z6186,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4924,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1210,(R Z5308 u117 117),Z1210,Z1210⟩,⟨Z2187,(R Z5665 u48 48),Z2187,Z2187⟩,⟨Z3319,Z6358,Z3319,Z3319⟩⟩,⟨⟨(R u76 Z581 76),Z5004,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5377 u90 90),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u126 Z2386 126),(R Z5796 u48 48),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3524,(R Z6560 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z5103 u84 84) u93 93),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1743,(R Z5474 u48 48),Z1743,Z1743⟩,⟨(R u99 Z2651 99),Z6018,(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3784,Z6981,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R Z4371 u93 93),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u30 Z1093 30),(R Z5230 u93 93),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u40 (R u7 Z1987 7) 40),Z5587,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u121 Z2959 121),Z6230,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z387,(R Z4944 u90 90),Z387,Z387⟩,⟨(R u57 Z1250 57),(R (R Z5328 u90 90) u93 93),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u99 Z2235 99),(R (R Z5692 u48 48) u127 127),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3353,Z6406,Z3353,Z3353⟩⟩,⟨⟨Z618,(R Z5035 u127 127),Z618,Z618⟩,⟨Z1566,(R (R Z5393 u90 90) u117 117),Z1566,Z1566⟩,⟨Z2431,(R Z5828 u117 117),Z2431,Z2431⟩,⟨Z3610,Z6628,Z3610,Z3610⟩⟩,⟨⟨(R u65 Z854 65),(R Z5127 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1764,(R Z5508 u127 127),Z1764,Z1764⟩,⟨(R u116 (R Z2715 u84 84) 116),Z6056,(R u116 (R Z2715 u84 84) 116),(R u116 (R Z2715 u84 84) 116)⟩,⟨Z3828,(R Z7217 u28 28),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3881,(R Z7491 u28 28),(R u65 Z20 65)⟩,⟨Z922,(R Z5163 u84 84),Z922,Z922⟩,⟨(R u116 (R u99 Z1847 99) 116),(R Z5529 u93 93),(R u116 (R u99 Z1847 99) 116),(R u116 (R u99 Z1847 99) 116)⟩,⟨Z2827,Z6114,Z2827,Z2827⟩⟩,⟨⟨Z289,Z4477,Z289,Z289⟩,⟨(R u7 Z1145 7),(R Z5257 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2089 57),(R Z5616 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3046 121),Z6280,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4970 u93 93),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1375,(R (R Z5348 u90 90) u117 117),Z1375,Z1375⟩,⟨Z2280,Z5741,Z2280,Z2280⟩,⟨Z3422,Z6464,Z3422,Z3422⟩⟩,⟨⟨(R u30 Z669 30),(R Z5065 u84 84),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1637,(R (R (R Z5414 u90 90) u117 117) u127 127),Z1637,Z1637⟩,⟨(R u121 Z2541 121),Z5954,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3692,Z6818,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4123 u84 84),Z7563,(R u1 Z40 1)⟩,⟨Z973,(R (R Z5188 u84 84) u117 117),Z973,Z973⟩,⟨Z1894,(R (R Z5552 u48 48) u93 93),Z1894,Z1894⟩,⟨(R (R Z2873 u117 117) u127 127),Z6158,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4910 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1187,(R Z5288 u117 117),Z1187,Z1187⟩,⟨Z2151,(R Z5642 u127 127),Z2151,Z2151⟩,⟨(R u126 Z3198 126),(R Z6320 u80 80),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u76 Z520 76),(R Z4987 u117 117),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u76 Z1430 76),(R Z5365 u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2330,(R Z5778 u127 127),Z2330,Z2330⟩,⟨Z3489,Z6524,Z3489,Z3489⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5082 u84 84) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1704 65),Z5437,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2613,Z5986,Z2613,Z2613⟩,⟨Z3737,Z6890,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4285 u48 48) u90 90),(R Z7742 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1070 u93 93),(R Z5206 u90 90),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1960,(R (R (R Z5571 u48 48) u93 93) u127 127),Z1960,Z1960⟩,⟨(R u57 Z2947 57),(R Z6194 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4929,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1223,(R Z5312 u127 127),Z1223,Z1223⟩,⟨(R Z2210 u35 35),(R Z5673 u48 48),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3323,Z6366,Z3323,Z3323⟩⟩,⟨⟨(R u76 Z588 76),(R Z5014 u48 48),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z5381 u90 90) u127 127),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u126 Z2393 126),(R (R Z5801 u48 48) u127 127),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3547,Z6578,Z3547,Z3547⟩⟩,⟨⟨Z811,(R (R Z5110 u84 84) u93 93),Z811,Z811⟩,⟨Z1750,(R Z5484 u117 117),Z1750,Z1750⟩,⟨(R u99 Z2659 99),Z6030,(R u99 Z2659 99),(R u99 Z2659 99)⟩,⟨Z3792,(R Z6998 u28 28),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4399 u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1114,(R (R Z5234 u93 93) u127 127),Z1114,Z1114⟩,⟨(R u99 (R u71 Z2016 71) 99),Z5592,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u121 Z2963 121),Z6238,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4948 u90 90) u117 117),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5332 u90 90) u93 93),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2245,(R Z5701 u127 127),Z2245,Z2245⟩,⟨Z3372,Z6416,Z3372,Z3372⟩⟩,⟨⟨Z625,(R Z5039 u48 48),Z625,Z625⟩,⟨Z1577,(R (R Z5397 u48 48) u90 90),Z1577,Z1577⟩,⟨(R Z2448 u127 127),(R (R Z5834 u117 117) u127 127),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3632,Z6672,Z3632,Z3632⟩⟩,⟨⟨Z875,(R Z5132 u84 84),Z875,Z875⟩,⟨(R u99 Z1797 99),(R Z5512 u93 93),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨Z2731,(R Z6064 u28 28),Z2731,Z2731⟩,⟨Z3835,Z7308,Z3835,Z3835⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3858,(R Z7358 u28 28),(R u1 Z5 1)⟩,⟨Z889,(R Z5142 u84 84),Z889,Z889⟩,⟨(R u99 (R Z1814 u67 67) 99),(R (R Z5517 u93 93) u117 117),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6086,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4411 u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1124 u94 94),Z5241,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2023 71),(R Z5601 u48 48),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3018,Z6248,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z421 65),Z4954,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1355,(R (R Z5337 u90 90) u93 93),Z1355,Z1355⟩,⟨Z2269,Z5714,Z2269,Z2269⟩,⟨Z3380,Z6436,Z3380,Z3380⟩⟩,⟨⟨(R Z650 u93 93),(R Z5050 u127 127),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R Z1600 u93 93),(R (R (R Z5402 u48 48) u90 90) u127 127),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R Z2501 u104 104) u128 128),(R Z5844 u48 48),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3656,Z6708,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3886,Z7508,(R u65 Z29 65)⟩,⟨Z940,(R (R Z5171 u84 84) u127 127),Z940,Z940⟩,⟨(R u116 Z1858 116),(R (R Z5538 u93 93) u117 117),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2833,Z6124,Z2833,Z2833⟩⟩,⟨⟨Z294,(R Z4575 u117 117),Z294,Z294⟩,⟨(R u71 Z1161 71),(R Z5264 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2117 121),(R Z5625 u48 48),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3060 121),(R Z6298 u80 80),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4975 u93 93) u117 117),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1381,(R Z5353 u90 90),Z1381,Z1381⟩,⟨Z2285,(R Z5754 u48 48),Z2285,Z2285⟩,⟨Z3430,Z6490,Z3430,Z3430⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z5071 u84 84),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R Z5420 u93 93),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨Z2560,Z5964,Z2560,Z2560⟩,⟨Z3712,(R Z6840 u28 28),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4192 u90 90),Z7584,(R u65 Z62 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5195 u90 90),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R Z1920 u117 117),(R Z5560 u93 93),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2878,Z6172,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z322 71),(R Z4915 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1197,(R (R Z5297 u48 48) u127 127),Z1197,Z1197⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5651 u127 127),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3231,(R Z6340 u80 80),Z3231,Z3231⟩⟩,⟨⟨(R u76 Z529 76),Z4992,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u30 Z1450 30),(R Z5370 u90 90),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2344,(R (R Z5785 u117 117) u127 127),Z2344,Z2344⟩,⟨Z3505,(R Z6538 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5087 u84 84) u90 90) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1724,Z5443,Z1724,Z1724⟩,⟨(R u116 (R u99 Z2642 99) 116),Z5996,(R u116 (R u99 Z2642 99) 116),(R u116 (R u99 Z2642 99) 116)⟩,⟨Z3757,Z6897,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4300 u90 90) u117 117),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1076,(R Z5222 u93 93),Z1076,Z1076⟩,⟨(R Z1973 u104 104),(R (R Z5580 u93 93) u127 127),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z2952 121),Z6204,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4937 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1231 u84 84),(R Z5319 u90 90),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2222,Z5685,Z2222,Z2222⟩,⟨Z3333,Z6386,Z3333,Z3333⟩⟩,⟨⟨(R u76 Z596 76),(R Z5022 u48 48),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1553,(R (R Z5386 u90 90) u117 117),Z1553,Z1553⟩,⟨Z2417,(R Z5818 u48 48),Z2417,Z2417⟩,⟨Z3569,Z6598,Z3569,Z3569⟩⟩,⟨⟨(R u65 Z840 65),(R Z5116 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1757,(R (R Z5490 u48 48) u117 117),Z1757,Z1757⟩,⟨(R u116 Z2698 116),Z6040,(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3821,(R Z7097 u28 28),Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3862,(R (R Z7413 u28 28) u80 80),(R u1 Z11 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5151 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1818,(R Z5521 u93 93),Z1818,Z1818⟩,⟨(R u126 Z2812 126),Z6100,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z268,Z4421,Z268,Z268⟩,⟨Z1129,Z5245,Z1129,Z1129⟩,⟨(R (R u40 Z2052 40) u48 48),(R Z5607 u127 127),(R (R u40 Z2052 40) u48 48),(R (R u40 Z2052 40) u48 48)⟩,⟨(R u57 Z3022 57),Z6258,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4959 u48 48),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1364 u28 28),(R Z5341 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2273,(R Z5728 u117 117),Z2273,Z2273⟩,⟨Z3386,Z6448,Z3386,Z3386⟩⟩,⟨⟨Z654,(R Z5058 u84 84),Z654,Z654⟩,⟨(R Z1604 u127 127),(R (R Z5407 u90 90) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R Z5848 u48 48) u117 117),(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,⟨Z3665,(R (R Z6783 u28 28) u80 80),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4068 u93 93),(R Z7525 u28 28),(R u65 Z33 65)⟩,⟨Z954,(R (R Z5175 u48 48) u84 84),Z954,Z954⟩,⟨Z1871,(R (R Z5544 u48 48) u93 93),Z1871,Z1871⟩,⟨Z2839,(R Z6132 u28 28),Z2839,Z2839⟩⟩,⟨⟨Z298,(R Z4667 u48 48),Z298,Z298⟩,⟨(R u71 Z1169 71),(R Z5270 u48 48),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2125 121),(R Z5631 u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6306 u80 80),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z491 u90 90),Z4979,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1389,(R Z5357 u90 90),Z1389,Z1389⟩,⟨Z2289,(R Z5769 u48 48),Z2289,Z2289⟩,⟨Z3446,Z6502,Z3446,Z3446⟩⟩,⟨⟨Z705,(R (R Z5075 u84 84) u90 90),Z705,Z705⟩,⟨(R u65 Z1692 65),(R Z5425 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z5972 u80 80),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3719,Z6880,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4224,(R Z7593 u28 28),(R u65 Z66 65)⟩,⟨Z1032,(R Z5199 u90 90),Z1032,Z1032⟩,⟨(R u40 Z1925 40),(R Z5564 u93 93),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u116 Z2917 116),Z6180,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4921 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1205,(R Z5302 u127 127),Z1205,Z1205⟩,⟨Z2183,(R Z5656 u48 48),Z2183,Z2183⟩,⟨(R (R Z3235 u61 61) u64 64),Z6352,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4998 u117 117),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1461,(R Z5374 u90 90),Z1461,Z1461⟩,⟨(R u126 Z2380 126),(R Z5792 u117 117),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3519,(R Z6554 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u71 Z751 71),(R Z5096 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1735,(R Z5457 u48 48),Z1735,Z1735⟩,⟨(R u116 (R u99 Z2647 99) 116),Z6008,(R u116 (R u99 Z2647 99) 116),(R u116 (R u99 Z2647 99) 116)⟩,⟨Z3778,(R Z6961 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4313 u93 93),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u30 Z1081 30),(R Z5227 u93 93),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z1977,(R Z5584 u93 93),Z1977,Z1977⟩,⟨(R u121 Z2956 121),Z6220,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4941 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1239 57),(R (R Z5323 u90 90) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u99 Z2230 99),(R (R Z5689 u48 48) u117 117),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3341,Z6400,Z3341,Z3341⟩⟩,⟨⟨Z606,(R Z5032 u117 117),Z606,Z606⟩,⟨Z1558,(R (R Z5390 u48 48) u90 90),Z1558,Z1558⟩,⟨Z2427,(R (R Z5822 u48 48) u127 127),Z2427,Z2427⟩,⟨Z3579,Z6614,Z3579,Z3579⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5123 u84 84) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1761,(R Z5502 u127 127),Z1761,Z1761⟩,⟨(R u116 Z2706 116),Z6048,(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3825,Z7169,Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3868,(R Z7457 u80 80),(R u1 Z16 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5158 u48 48) u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u40 Z1836 40),(R (R Z5525 u48 48) u93 93),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u126 Z2818 126),Z6108,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z273,(R Z4453 u117 117),Z273,Z273⟩,⟨(R u7 Z1139 7),Z5249,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R u40 Z2056 40) u48 48),Z5612,(R (R u40 Z2056 40) u48 48),(R (R u40 Z2056 40) u48 48)⟩,⟨(R u57 Z3032 57),Z6270,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z440,(R Z4967 u93 93),Z440,Z440⟩,⟨Z1370,(R (R Z5345 u48 48) u90 90),Z1370,Z1370⟩,⟨(R u76 Z2277 76),(R (R Z5734 u48 48) u117 117),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3413,(R Z6456 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z663,(R Z5062 u84 84),Z663,Z663⟩,⟨(R u30 Z1609 30),(R (R Z5411 u90 90) u127 127),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R u57 Z2515 57),(R (R Z5852 u48 48) u127 127),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3689,Z6802,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4108 u117 117),Z7535,(R u1 Z37 1)⟩,⟨(R (R Z967 u67 67) u84 84),(R (R Z5182 u84 84) u127 127),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1885,(R Z5549 u93 93),Z1885,Z1885⟩,⟨Z2850,Z6146,Z2850,Z2850⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4907 u84 84) u93 93),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1175 71),Z5279,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2136,(R Z5635 u48 48),Z2136,Z2136⟩,⟨(R Z3120 u128 128),(R Z6314 u80 80),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4984 u48 48),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1393,(R (R Z5362 u90 90) u127 127),Z1393,Z1393⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z5773 u48 48) u127 127),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3471,Z6518,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5079 u84 84) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5432,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u116 Z2590 116),Z5980,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3727,Z6887,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4260 u90 90) u93 93),Z7654,(R u65 Z70 65)⟩,⟨Z1046,(R Z5203 u90 90),Z1046,Z1046⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R (R Z5568 u48 48) u93 93) u117 117),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2941 57),Z6188,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z334,Z4925,Z334,Z334⟩,⟨Z1212,(R (R Z5309 u117 117) u127 127),Z1212,Z1212⟩,⟨Z2188,(R Z5668 u117 117),Z2188,Z2188⟩,⟨Z3320,Z6360,Z3320,Z3320⟩⟩,⟨⟨(R u76 Z582 76),(R Z5005 u48 48),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R Z5378 u90 90) u117 117),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u126 Z2388 126),(R (R Z5798 u48 48) u117 117),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3525,(R Z6566 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R (R Z780 u12 12) u48 48),(R (R Z5104 u84 84) u93 93),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨Z1744,(R Z5480 u127 127),Z1744,Z1744⟩,⟨(R u99 Z2655 99),Z6020,(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3786,(R Z6993 u28 28),Z3786,Z3786⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4393 u48 48) u93 93),Z194,Z194⟩,⟨Z1103,(R (R Z5231 u93 93) u117 117),Z1103,Z1103⟩,⟨(R u7 Z1992 7),Z5588,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2960 121),Z6232,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4945 u48 48) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1251 57),(R (R Z5329 u90 90) u93 93),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2238,Z5696,Z2238,Z2238⟩,⟨Z3355,Z6408,Z3355,Z3355⟩⟩,⟨⟨Z620,(R Z5036 u48 48),Z620,Z620⟩,⟨Z1571,(R Z5394 u90 90),Z1571,Z1571⟩,⟨Z2432,Z5829,Z2432,Z2432⟩,⟨Z3611,Z6658,Z3611,Z3611⟩⟩,⟨⟨(R u65 Z856 65),(R Z5128 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u99 Z1792 99),(R Z5509 u93 93),(R u99 Z1792 99),(R u99 Z1792 99)⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6058,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3829,Z7232,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3882,Z7492,(R u65 Z21 65)⟩,⟨Z924,(R (R Z5164 u84 84) u127 127),Z924,Z924⟩,⟨(R u99 Z1848 99),(R Z5530 u93 93),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2828,Z6116,Z2828,Z2828⟩⟩,⟨⟨Z290,(R Z4485 u48 48),Z290,Z290⟩,⟨(R u7 Z1146 7),Z5258,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2095 57),(R Z5618 u48 48),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3047 121),Z6284,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4971 u93 93),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1376,(R Z5349 u90 90),Z1376,Z1376⟩,⟨(R u76 Z2281 76),(R Z5742 u127 127),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3424,Z6470,Z3424,Z3424⟩⟩,⟨⟨Z683,(R (R Z5066 u48 48) u84 84),Z683,Z683⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z5415 u90 90),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u121 Z2542 121),Z5956,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3694,Z6825,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4124 u84 84),(R Z7568 u28 28),(R u1 Z41 1)⟩,⟨Z976,(R (R (R Z5189 u84 84) u117 117) u127 127),Z976,Z976⟩,⟨Z1895,(R Z5554 u93 93),Z1895,Z1895⟩,⟨(R Z2874 u117 117),Z6160,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4911 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1189,Z5290,Z1189,Z1189⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5643 u117 117),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 Z3204 126),(R Z6326 u80 80),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u76 Z522 76),Z4988,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u76 Z1439 76),(R (R Z5366 u48 48) u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2334,(R Z5779 u117 117),Z2334,Z2334⟩,⟨Z3498,Z6530,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5083 u84 84) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1712,(R Z5439 u117 117),Z1712,Z1712⟩,⟨(R (R Z2634 u35 35) u52 52),Z5988,(R (R Z2634 u35 35) u52 52),(R (R Z2634 u35 35) u52 52)⟩,⟨Z3738,(R Z6891 u28 28),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4287 u48 48) u90 90),(R Z7747 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1072 u117 117),(R (R Z5207 u90 90) u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1968,(R (R Z5573 u93 93) u117 117),Z1968,Z1968⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6196 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R Z4930 u48 48),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1224,(R (R Z5313 u90 90) u93 93),Z1224,Z1224⟩,⟨(R Z2213 u35 35),(R Z5680 u48 48),(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨Z3324,Z6368,Z3324,Z3324⟩⟩,⟨⟨(R u76 Z592 76),Z5016,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5382 u90 90),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u126 Z2394 126),Z5804,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3548,Z6580,Z3548,Z3548⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1752,Z5485,Z1752,Z1752⟩,⟨(R u116 Z2693 116),Z6032,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3801,Z7033,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4403 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1115,Z5236,Z1115,Z1115⟩,⟨(R u71 Z2018 71),Z5595,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2964 121),Z6240,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4949 u90 90),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u30 Z1293 30),(R (R (R Z5333 u48 48) u90 90) u93 93),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2250,(R Z5702 u117 117),Z2250,Z2250⟩,⟨Z3373,Z6418,Z3373,Z3373⟩⟩,⟨⟨Z632,(R Z5040 u48 48),Z632,Z632⟩,⟨Z1578,(R (R Z5398 u48 48) u90 90),Z1578,Z1578⟩,⟨(R Z2450 u127 127),(R Z5836 u127 127),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3633,Z6690,Z3633,Z3633⟩⟩,⟨⟨Z877,(R Z5138 u84 84),Z877,Z877⟩,⟨(R u99 Z1799 99),(R Z5513 u93 93),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2735,Z6068,Z2735,Z2735⟩,⟨Z3837,Z7311,Z3837,Z3837⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3859,Z7366,(R u1 Z6 1)⟩,⟨Z897,(R Z5146 u84 84),Z897,Z897⟩,⟨(R u99 (R Z1815 u67 67) 99),(R Z5518 u93 93),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6090,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z247,(R Z4415 u93 93),Z247,Z247⟩,⟨(R Z1126 u94 94),Z5242,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u40 Z2031 40),Z5602,(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨(R u57 Z3019 57),Z6252,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4955,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1358,(R (R Z5338 u90 90) u93 93),Z1358,Z1358⟩,⟨Z2270,Z5715,Z2270,Z2270⟩,⟨Z3382,Z6438,Z3382,Z3382⟩⟩,⟨⟨(R Z651 u93 93),(R Z5051 u117 117),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z5404 u90 90) u117 117),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z5845 u48 48),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3658,Z6713,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4056,(R Z7512 u28 28),(R u65 Z30 65)⟩,⟨Z941,(R (R Z5172 u48 48) u84 84),Z941,Z941⟩,⟨Z1859,(R Z5540 u93 93),Z1859,Z1859⟩,⟨Z2834,Z6126,Z2834,Z2834⟩⟩,⟨⟨Z295,(R Z4624 u48 48),Z295,Z295⟩,⟨(R u71 Z1163 71),Z5266,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2119 121),Z5626,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3071,(R Z6300 u80 80),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z479 76),(R Z4976 u93 93),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1384,(R Z5354 u90 90),Z1384,Z1384⟩,⟨(R u76 Z2286 76),Z5759,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3441,Z6492,Z3441,Z3441⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R Z5072 u84 84) u127 127),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1659,(R Z5421 u93 93),Z1659,Z1659⟩,⟨Z2570,Z5966,Z2570,Z2570⟩,⟨Z3713,(R Z6844 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4200 u93 93),(R Z7588 u28 28),(R u65 Z63 65)⟩,⟨Z1023,(R Z5196 u90 90),Z1023,Z1023⟩,⟨(R Z1921 u117 117),(R Z5561 u93 93),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u40 Z2888 40),(R Z6174 u80 80),(R u40 Z2888 40),(R u40 Z2888 40)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4917 u84 84) u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1200,(R Z5299 u117 117),Z1200,Z1200⟩,⟨Z2167,(R Z5652 u127 127),Z2167,Z2167⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6346 u80 80),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z535,Z4994,Z535,Z535⟩,⟨(R u30 Z1452 30),(R Z5371 u90 90),(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨Z2346,(R Z5787 u127 127),Z2346,Z2346⟩,⟨Z3509,(R Z6540 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5088 u84 84) u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1726,Z5446,Z1726,Z1726⟩,⟨(R u116 Z2643 116),Z5998,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3763,Z6898,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4307 u90 90),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1077,(R Z5223 u93 93),Z1077,Z1077⟩,⟨(R Z1974 u104 104),(R (R Z5581 u93 93) u117 117),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2953 121),Z6210,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R (R Z4938 u90 90) u93 93),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R Z1233 u84 84),(R (R Z5320 u48 48) u90 90),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u99 Z2223 99),(R Z5686 u127 127),(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z3335,Z6390,Z3335,Z3335⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z5023,(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨Z1554,(R Z5387 u90 90),Z1554,Z1554⟩,⟨(R Z2423 u48 48),(R (R Z5819 u48 48) u117 117),(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3570,Z6600,Z3570,Z3570⟩⟩,⟨⟨(R u65 Z843 65),(R Z5117 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1758,(R Z5492 u48 48),Z1758,Z1758⟩,⟨(R u116 Z2700 116),(R Z6042 u80 80),(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3822,Z7114,Z3822,Z3822⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3863,(R Z7430 u80 80),(R u1 Z12 1)⟩,⟨(R Z913 u84 84),(R Z5152 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u40 Z1829 40),(R Z5522 u93 93),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u126 Z2813 126),Z6102,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z269,Z4423,Z269,Z269⟩,⟨(R u7 Z1132 7),(R Z5246 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u40 Z2053 40),Z5608,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u57 Z3029 57),Z6260,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4961,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1365 u28 28),(R Z5342 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2274,Z5729,Z2274,Z2274⟩,⟨Z3388,Z6450,Z3388,Z3388⟩⟩,⟨⟨(R u30 Z655 30),(R (R Z5059 u84 84) u93 93),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5408 u90 90) u117 117),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2507,(R (R (R Z5849 u48 48) u117 117) u127 127),Z2507,Z2507⟩,⟨Z3666,Z6794,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4069,(R Z7527 u28 28),(R (R u65 Z34 65) u67 67)⟩,⟨Z958,(R (R Z5176 u48 48) u84 84),Z958,Z958⟩,⟨Z1876,(R Z5546 u93 93),Z1876,Z1876⟩,⟨Z2842,Z6134,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z304 7),(R Z4716 u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1171 71),Z5271,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2126 121),(R Z5632 u48 48),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z6308 u80 80),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z493,Z4980,Z493,Z493⟩,⟨Z1390,(R (R Z5359 u90 90) u117 117),Z1390,Z1390⟩,⟨Z2295,(R (R Z5770 u48 48) u117 117),Z2295,Z2295⟩,⟨Z3449,Z6504,Z3449,Z3449⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5076 u84 84) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1694 65),(R (R Z5427 u93 93) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z5974,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3722,Z6884,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4248,(R Z7594 u28 28),(R u65 Z67 65)⟩,⟨Z1038,(R Z5200 u90 90),Z1038,Z1038⟩,⟨(R u40 Z1928 40),(R (R Z5565 u93 93) u127 127),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R (R Z2928 u104 104) u128 128),Z6182,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R u71 Z331 71),Z4922,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1206,Z5305,Z1206,Z1206⟩,⟨Z2185,Z5661,Z2185,Z2185⟩,⟨Z3317,Z6354,Z3317,Z3317⟩⟩,⟨⟨(R u76 Z576 76),(R Z5001 u127 127),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1473 u61 61),(R (R Z5375 u48 48) u90 90),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u126 Z2382 126),Z5793,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3521,(R Z6556 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z5101 u84 84) u127 127),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1736,(R Z5463 u127 127),Z1736,Z1736⟩,⟨(R u116 Z2648 116),Z6014,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3780,Z6965,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4316 u93 93),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1082,(R (R Z5228 u48 48) u93 93),Z1082,Z1082⟩,⟨(R u40 (R u7 Z1981 7) 40),(R (R Z5585 u93 93) u127 127),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u121 Z2957 121),Z6222,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4942 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1242 57),(R (R Z5326 u90 90) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u99 Z2232 99),(R Z5690 u48 48),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3351,Z6402,Z3351,Z3351⟩⟩,⟨⟨Z609,Z5033,Z609,Z609⟩,⟨Z1560,(R Z5391 u90 90),Z1560,Z1560⟩,⟨Z2428,Z5823,Z2428,Z2428⟩,⟨Z3591,Z6618,Z3591,Z3591⟩⟩,⟨⟨(R u65 Z851 65),(R Z5124 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1762,(R (R Z5505 u117 117) u127 127),Z1762,Z1762⟩,⟨(R u116 Z2709 116),Z6050,(R u116 Z2709 116),(R u116 Z2709 116)⟩,⟨Z3826,Z7203,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3875,(R Z7485 u80 80),(R u1 Z17 1)⟩,⟨Z917,(R Z5159 u84 84),Z917,Z917⟩,⟨(R (R Z1842 u35 35) u52 52),(R Z5526 u93 93),(R (R Z1842 u35 35) u52 52),(R (R Z1842 u35 35) u52 52)⟩,⟨Z2825,(R Z6110 u80 80),Z2825,Z2825⟩⟩,⟨⟨Z287,(R Z4467 u127 127),Z287,Z287⟩,⟨(R u7 Z1141 7),(R Z5251 u48 48),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2083,(R Z5613 u117 117),Z2083,Z2083⟩,⟨(R u57 Z3033 57),Z6272,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z459,(R Z4968 u93 93),Z459,Z459⟩,⟨Z1372,(R Z5346 u90 90),Z1372,Z1372⟩,⟨(R u76 Z2278 76),(R Z5736 u48 48),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3415,Z6460,Z3415,Z3415⟩⟩,⟨⟨(R u30 Z664 30),(R Z5063 u84 84),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1614,(R (R Z5412 u90 90) u117 117),Z1614,Z1614⟩,⟨(R u57 Z2518 57),(R Z5868 u127 127),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3690,(R Z6808 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4116,Z7538,(R u1 Z38 1)⟩,⟨(R (R Z968 u67 67) u84 84),(R (R Z5183 u84 84) u117 117),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1888,(R (R Z5550 u93 93) u127 127),Z1888,Z1888⟩,⟨Z2851,Z6148,Z2851,Z2851⟩⟩,⟨⟨(R u7 Z314 7),(R Z4908 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1177,(R Z5284 u127 127),Z1177,Z1177⟩,⟨Z2140,(R Z5636 u48 48),Z2140,Z2140⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6316 u80 80),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z518 u12 12),Z4985,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u76 Z1426 76),(R Z5363 u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5776,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3472,Z6520,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5080 u84 84) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5435,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u116 Z2602 116),Z5982,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3732,Z6888,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4261 u90 90),(R Z7693 u28 28),(R u65 Z71 65)⟩,⟨Z1047,(R (R Z5204 u90 90) u117 117),Z1047,Z1047⟩,⟨Z1957,(R (R Z5569 u48 48) u93 93),Z1957,Z1957⟩,⟨(R u57 Z2945 57),Z6190,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4926,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1217,Z5310,Z1217,Z1217⟩,⟨Z2189,Z5670,Z2189,Z2189⟩,⟨Z3321,(R Z6362 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u76 Z586 76),Z5007,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5379 u90 90),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u126 Z2390 126),(R Z5799 u48 48),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3545,(R Z6568 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R Z782 u48 48),(R (R Z5107 u84 84) u93 93),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1746,(R Z5481 u48 48),Z1746,Z1746⟩,⟨(R u99 Z2656 99),Z6026,(R u99 Z2656 99),(R u99 Z2656 99)⟩,⟨Z3787,(R Z6995 u28 28),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4395 u48 48) u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1105,(R Z5232 u93 93),Z1105,Z1105⟩,⟨(R u7 Z1993 7),Z5589,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2961 121),(R Z6234 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4946 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1276 121),(R (R Z5330 u90 90) u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2242,(R Z5698 u117 117),Z2242,Z2242⟩,⟨Z3357,(R Z6410 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z621,(R Z5037 u48 48),Z621,Z621⟩,⟨Z1572,(R Z5395 u90 90),Z1572,Z1572⟩,⟨Z2434,(R Z5831 u127 127),Z2434,Z2434⟩,⟨Z3613,Z6660,Z3613,Z3613⟩⟩,⟨⟨Z859,(R Z5130 u84 84),Z859,Z859⟩,⟨(R u99 Z1793 99),(R Z5510 u93 93),(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨(R u116 (R Z2717 u84 84) 116),Z6060,(R u116 (R Z2717 u84 84) 116),(R u116 (R Z2717 u84 84) 116)⟩,⟨Z3830,(R Z7249 u28 28),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3883,Z7497,(R u65 Z22 65)⟩,⟨Z926,(R (R Z5165 u48 48) u84 84),Z926,Z926⟩,⟨(R u116 (R u99 Z1852 99) 116),(R (R Z5531 u93 93) u127 127),(R u116 (R u99 Z1852 99) 116),(R u116 (R u99 Z1852 99) 116)⟩,⟨Z2829,Z6118,Z2829,Z2829⟩⟩,⟨⟨Z291,(R Z4487 u48 48),Z291,Z291⟩,⟨(R u7 Z1148 7),Z5259,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2102 57),Z5619,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z3048 121),Z6292,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4972 u48 48) u93 93),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1377,(R Z5350 u90 90),Z1377,Z1377⟩,⟨Z2282,(R Z5747 u117 117),Z2282,Z2282⟩,⟨Z3425,Z6472,Z3425,Z3425⟩⟩,⟨⟨Z687,(R Z5067 u84 84),Z687,Z687⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5416 u90 90) u127 127),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u121 Z2547 121),Z5958,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3696,Z6828,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4131 u84 84),Z7572,(R u1 Z42 1)⟩,⟨Z982,(R (R Z5191 u84 84) u127 127),Z982,Z982⟩,⟨Z1897,(R (R Z5555 u93 93) u117 117),Z1897,Z1897⟩,⟨(R (R Z2875 u117 117) u127 127),Z6166,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4912 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1191,(R Z5291 u127 127),Z1191,Z1191⟩,⟨(R (R Z2159 u46 46) u58 58),Z5644,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u126 Z3205 126),(R Z6328 u80 80),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z523 76),Z4989,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5367 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2336,Z5780,Z2336,Z2336⟩,⟨Z3500,Z6532,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5084 u84 84) u90 90) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1718,Z5440,Z1718,Z1718⟩,⟨(R Z2635 u52 52),(R Z5990 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3750,Z6892,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4288 u48 48) u90 90),(R Z7758 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5208 u93 93),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1969,(R Z5575 u93 93),Z1969,Z1969⟩,⟨(R u121 Z2949 121),Z6198,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4931,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1228,(R Z5314 u90 90),Z1228,Z1228⟩,⟨(R u99 Z2217 99),Z5681,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z3326,Z6370,Z3326,Z3326⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z5017 u117 117),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z5383 u48 48) u90 90),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2401,Z5805,Z2401,Z2401⟩,⟨Z3550,Z6586,Z3550,Z3550⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5112 u84 84) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1753,(R Z5487 u127 127),Z1753,Z1753⟩,⟨(R u116 Z2694 116),Z6034,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3803,Z7083,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4405 u93 93) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1118,Z5237,Z1118,Z1118⟩,⟨(R u71 Z2019 71),(R Z5597 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6242,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4950 u90 90),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u30 Z1305 30),(R (R Z5334 u90 90) u93 93),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2256,(R (R Z5704 u117 117) u127 127),Z2256,Z2256⟩,⟨Z3375,Z6426,Z3375,Z3375⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z5041 u48 48) u127 127),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1579,(R (R (R Z5399 u48 48) u90 90) u117 117),Z1579,Z1579⟩,⟨(R Z2451 u127 127),(R Z5837 u127 127),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3635,Z6692,Z3635,Z3635⟩⟩,⟨⟨Z879,(R Z5139 u84 84),Z879,Z879⟩,⟨(R u99 Z1805 99),(R (R Z5514 u48 48) u93 93),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨Z2738,Z6070,Z2738,Z2738⟩,⟨Z3839,Z7316,Z3839,Z3839⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43546 ok43546)
