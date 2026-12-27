import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s37834 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178801) (lf 882806692772347936) (lf 57349)) (node (lf 6375612447) (lf 8412634115505134338072) (lf 6375612447) (lf 6375612447)) (node (lf 7084410014100092207262) (lf 126459138850916) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 16711852233) (lf 7674593206973476683784) (lf 16711852233) (lf 16711852233))) (node (node (lf 1155085) (lf 3539301) (lf 7453340386469849055280) (lf 1155085)) (node (lf 1482915) (lf 1053965468576776220) (lf 1482915) (lf 1482915)) (node (lf 7822338331541218279556) (lf 87970862596116) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15504007363) (lf 7231844329804901122060) (lf 15504007363) (lf 15504007363))) (node (node (lf 10403094675) (lf 1116978478555529244) (lf 1071971067906293840) (lf 10403094675)) (node (lf 3288719403) (lf 8855464076158700388406) (lf 3288719403) (lf 3288719403)) (node (lf 1053962173398212802) (lf 1103503965637296166) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 131407411994799) (lf 7453277320681902964756) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 101715094462613) (lf 1026943869403299936) (lf 101715094462613) (lf 101715094462613)) (node (lf 1098979476296319124) (lf 9150611991234194735176) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 132506252353743) (lf 134703731245130) (lf 132506252353743) (lf 132506252353743)) (node (lf 3187075) (lf 7453340372176197894166) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597575) (lf 3244351) (lf 8781541979780278698016) (lf 1597575)) (node (lf 14966841503) (lf 9150593950447406153752) (lf 14966841503) (lf 14966841503)) (node (lf 141300197744801) (lf 16443277380) (lf 141300197744801) (lf 141300197744801)) (node (lf 15101305051) (lf 999900281473581064) (lf 15101305051) (lf 15101305051))) (node (node (lf 918828891648401540) (lf 3473785) (lf 936856486981271620) (lf 918828891648401540)) (node (lf 10847144907794593103878) (lf 128655344107564) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 127007083520195) (lf 1103473178237517846) (lf 127007083520195) (lf 127007083520195)) (node (lf 57731273252903) (lf 936849886958714892) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 83418980732527781374738436) (lf 1080963975187660854) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040452267) (lf 1026943872825852000) (lf 16040452267) (lf 16040452267)) (node (lf 121510062301381) (lf 1103489672657010736) (lf 121510062301381) (lf 121510062301381)) (node (lf 132507191877809) (lf 891794097059708948) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1269787) (lf 136355146424440) (lf 1269787) (lf 1269787)) (node (lf 135802505322663) (lf 8855464088253328293964) (lf 135802505322663) (lf 135802505322663)) (node (lf 1745107) (lf 7453115184498247565320) (lf 1745107) (lf 1745107)) (node (lf 3195149) (lf 999881587628425238) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10000375941) (lf 3342663) (lf 1071957877524906022) (lf 10000375941)) (node (lf 123705863954589) (lf 7822230220953321111580) (lf 123705863954589) (lf 123705863954589)) (node (lf 14161584323) (lf 1103486371437723656) (lf 14161584323) (lf 14161584323)) (node (lf 123710025195679) (lf 8191246156226359771144) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 1695879) (lf 810731504870522904) (lf 7453367415764194721854) (lf 1695879)) (node (lf 1450121) (lf 105565196386356) (lf 1450121) (lf 1450121)) (node (lf 44535120437257) (lf 1103489671180615706) (lf 44535120437257) (lf 44535120437257)) (node (lf 57731273498697) (lf 1071933684510949388) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 6641530511650192507012) (lf 954873081225707592) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12953460911) (lf 116561118134336) (lf 12953460911) (lf 12953460911)) (node (lf 6375989319) (lf 13960151120) (lf 6375989319) (lf 6375989319)) (node (lf 1728691) (lf 828750302432985110) (lf 1728691) (lf 1728691))) (node (node (lf 981871590655615122) (lf 9150287705672744402968) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12953526453) (lf 9150611997831264501844) (lf 12953526453) (lf 12953526453)) (node (lf 14295916693) (lf 5903633718300100444168) (lf 14295916693) (lf 14295916693)) (node (lf 3293463) (lf 909828290133966874) (lf 3293463) (lf 3293463)))) (node (node (node (lf 9739988966106397196292) (lf 3490133) (lf 7453340383171314171946) (lf 9739988966106397196292)) (node (lf 8265006124671624773784) (lf 7822320292945868685340) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 117111478853827) (lf 1103473177566429196) (lf 117111478853827) (lf 117111478853827)) (node (lf 141302345490641) (lf 6124994649384040972300) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 9731940489) (lf 10201653272) (lf 999906876395864132) (lf 9731940489)) (node (lf 837765199746654370) (lf 8486529193584326639668) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 12175202411205714526218) (lf 111061412429856) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 130857656139978) (lf 828750302298767380) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 100615985504407) (lf 119860995194891) (lf 100615985504407) (lf 100615985504407)) (node (lf 12148170899) (lf 15705047104) (lf 12148170899) (lf 12148170899)) (node (lf 53331750412361) (lf 1103492972534120516) (lf 53331750412361) (lf 53331750412361)) (node (lf 25233924200) (lf 7453250300183650320406) (lf 25233924200) (lf 25233924200))) (node (node (lf 121506840682651) (lf 8265006119719660945432) (lf 121506840682651) (lf 121506840682651)) (node (lf 104466155389082) (lf 136355147104376) (lf 104466155389082) (lf 104466155389082)) (node (lf 14966907031) (lf 6272613635771236352008) (lf 14966907031) (lf 14966907031)) (node (lf 3244321) (lf 828753601639006240) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 286731) (lf 3309873) (lf 999900283084193824) (lf 286731)) (node (lf 4228112407) (lf 8486457120597125791768) (lf 4228112407) (lf 4228112407)) (node (lf 864796144030826654) (lf 136354743648356) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 122610379350219) (lf 7453250292487068925960) (lf 122610379350219) (lf 122610379350219))) (node (node (lf 81000834017446539126980612) (lf 3342697) (lf 7453376415266868084784) (lf 81000834017446539126980612)) (node (lf 1482925) (lf 8486529180390187106332) (lf 1482925) (lf 1482925)) (node (lf 8412670172896167501956) (lf 12349243412) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 8634112179769926238370) (lf 720652913172807692) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 12013723795) (lf 954862086109429812) (lf 12013723795) (lf 12013723795)) (node (lf 3154468903) (lf 128655746875456) (lf 3154468903) (lf 3154468903)) (node (lf 42336231399437) (lf 96768432144426) (lf 42336231399437) (lf 42336231399437)) (node (lf 1080995317913600174) (lf 891813891221798932) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 10805780631) (lf 15033491552) (lf 10805780631) (lf 10805780631)) (node (lf 170428463505430) (lf 126457259802696) (lf 170428463505430) (lf 170428463505430)) (node (lf 132506252353741) (lf 13959495760) (lf 132506252353741) (lf 132506252353741)) (node (lf 3318163) (lf 7674728322658879438870) (lf 3318163) (lf 3318163)))) (node (node (node (lf 873787397950718084) (lf 3350935) (lf 8781559994178788212768) (lf 873787397950718084)) (node (lf 35736342732825) (lf 8855464059666025971736) (lf 35736342732825) (lf 35736342732825)) (node (lf 141300197630113) (lf 1103463281693196296) (lf 141300197630113) (lf 141300197630113)) (node (lf 15101305045) (lf 7305766411889671651336) (lf 15101305045) (lf 15101305045))) (node (node (lf 253969) (lf 3219847) (lf 909835988728627270) (lf 253969)) (node (lf 15503515811) (lf 109962706092076) (lf 15503515811) (lf 15503515811)) (node (lf 13893165251) (lf 1103489670912180246) (lf 13893165251) (lf 13893165251)) (node (lf 127008828350631) (lf 7305793435686459179020) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 99516339626131) (lf 126456320548966) (lf 99516339626131) (lf 99516339626131)) (node (lf 1450033) (lf 128658162794596) (lf 1450033) (lf 1450033)) (node (lf 936861435992506508) (lf 1103496269726875696) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 132507124760752) (lf 909808495569223700) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1270031589404983306) (lf 16107233392) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 9076653869361651925142) (lf 9150621000632472748108) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1794259) (lf 8781280757807751200776) (lf 1794259) (lf 1794259)) (node (lf 3211535) (lf 7305631313796454940698) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13221666949) (lf 3195211) (lf 7453376409769309945894) (lf 13221666949)) (node (lf 88521223381137) (lf 8855247889082935050268) (lf 88521223381137) (lf 88521223381137)) (node (lf 15235342531) (lf 1103492968507588616) (lf 15235342531) (lf 15235342531)) (node (lf 1008928926708908190) (lf 8191264170624869285896) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 927837191354318982) (lf 918817895927611416) (lf 891817186803892286) (lf 927837191354318982)) (node (lf 1400875) (lf 109963242962996) (lf 1400875) (lf 1400875)) (node (lf 12101532530700077006856) (lf 134700510019610) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 66528037642341) (lf 6493929535256949604372) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 7822230220957683957892) (lf 1026930675263766600) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16174686381) (lf 14631305280) (lf 16174686381) (lf 16174686381)) (node (lf 14027448519) (lf 134706147819630) (lf 14027448519) (lf 14027448519)) (node (lf 2007253) (lf 7674566193072293806102) (lf 2007253) (lf 2007253))) (node (node (lf 1286173) (lf 94568200896536) (lf 1286173) (lf 1286173)) (node (lf 16711622837) (lf 126458065109076) (lf 16711622837) (lf 16711622837)) (node (lf 14295802005) (lf 7305586267904576503816) (lf 14295802005) (lf 14295802005)) (node (lf 3490073) (lf 882790196339834906) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9740205143287027277830) (lf 3277151) (lf 7674737340853250474026) (lf 9740205143287027277830)) (node (lf 1335331) (lf 1053954473460334620) (lf 1335331) (lf 1335331)) (node (lf 125908377182403) (lf 1103486371706159116) (lf 125908377182403) (lf 125908377182403)) (node (lf 15101304993) (lf 7305586270103599759372) (lf 15101304993) (lf 15101304993))) (node (node (lf 10805715081) (lf 819740903148535836) (lf 909835983359918150) (lf 10805715081)) (node (lf 1053944579064422562) (lf 8855473082258443518004) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 129206509478091) (lf 10738270240) (lf 129206509478091) (lf 129206509478091)) (node (lf 1071985919098699946) (lf 7453205263087864905748) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 12282159251) (lf 1080980467862077524) (lf 12282159251) (lf 12282159251)) (node (lf 12550824099) (lf 8486421118188385828936) (lf 12550824099) (lf 12550824099)) (node (lf 62127843418185) (lf 122058944790596) (lf 62127843418185) (lf 62127843418185)) (node (lf 2105589) (lf 7305703369191469744150) (lf 2105589) (lf 2105589))) (node (node (lf 121506840682645) (lf 8855301930079440338968) (lf 121506840682645) (lf 121506840682645)) (node (lf 35738356211743) (lf 8855464099248444571744) (lf 35738356211743) (lf 35738356211743)) (node (lf 1745097) (lf 7305631303900850290696) (lf 1745097) (lf 1745097)) (node (lf 3227943) (lf 7674593220167616217120) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 548899) (lf 3473717) (lf 855771897110446112) (lf 548899)) (node (lf 10805829783) (lf 116558433779736) (lf 10805829783) (lf 10805829783)) (node (lf 175926223028272) (lf 136354877866086) (lf 175926223028272) (lf 175926223028272)) (node (lf 122610245066907) (lf 7305703361494888349704) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 112710479126669) (lf 3309935) (lf 7674755358550294872112) (lf 112710479126669)) (node (lf 1876149) (lf 8855473069064303984668) (lf 1876149) (lf 1876149)) (node (lf 56630151028807) (lf 108861583835156) (lf 56630151028807) (lf 56630151028807)) (node (lf 195720049893444) (lf 7305676342096147333132) (lf 195720049893444) (lf 195720049893444))) (node (node (lf 7748434236364146507923) (lf 1035926879402246196) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7449468967) (lf 119860459159628) (lf 7449468967) (lf 7449468967)) (node (lf 1495239061920104460) (lf 1103492970789290026) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 62129856913489) (lf 101165002719252) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 88520954912905) (lf 1117018060974129252) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015777091735) (lf 131954818023496) (lf 105015777091735) (lf 105015777091735)) (node (lf 132505178546321) (lf 5460866824533992112136) (lf 132505178546321) (lf 132505178546321)) (node (lf 3547567) (lf 8191246163922941165590) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630585349) (lf 3522881) (lf 7305676356389798494246) (lf 4630585349)) (node (lf 53330676293657) (lf 126454038577176) (lf 53330676293657) (lf 53330676293657)) (node (lf 1153027620231053472) (lf 1103466580228128776) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 14832803997) (lf 7305793433487435923464) (lf 14832803997) (lf 14832803997))) (node (node (lf 647215) (lf 85770966892555) (lf 1071965575314260038) (lf 647215)) (node (lf 127005875364007) (lf 15704883244) (lf 127005875364007) (lf 127005875364007)) (node (lf 1646665) (lf 1103496267982045206) (lf 1646665) (lf 1646665)) (node (lf 1108016365720846534) (lf 7453376395475658784780) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 99516339658901) (lf 1523847) (lf 99516339658901) (lf 99516339658901)) (node (lf 62126769446957) (lf 15436562534) (lf 62126769446957) (lf 62126769446957)) (node (lf 1695823) (lf 130853695766576) (lf 1695823) (lf 1695823)) (node (lf 2007267) (lf 1071938082557460500) (lf 2007267) (lf 2007267))) (node (node (lf 102814874558611) (lf 7084252369413516525592) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115288719541) (lf 131955086458956) (lf 106115288719541) (lf 106115288719541)) (node (lf 14698569875) (lf 6493920521460625080328) (lf 14698569875) (lf 14698569875)) (node (lf 3326223) (lf 7453232287984164061210) (lf 3326223) (lf 3326223)))) (node (node (node (lf 188423) (lf 3457357) (lf 7674755353052736733222) (lf 188423)) (node (lf 123705863938193) (lf 1116994972639232028) (lf 123705863938193) (lf 123705863938193)) (node (lf 1613893) (lf 1103503963624030216) (lf 1613893) (lf 1613893)) (node (lf 193520556818464) (lf 999873891047030792) (lf 193520556818464) (lf 193520556818464))) (node (node (lf 3288473613) (lf 119856969080856) (lf 909831585313407038) (lf 3288473613)) (node (lf 1342097980609806346) (lf 8412670159695316156468) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 114912455614601) (lf 96767761055776) (lf 114912455614601) (lf 114912455614601)) (node (lf 13282196226605860044900) (lf 7674521155976508391444) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 30238650343447) (lf 1117002667811340360) (lf 30238650343447) (lf 30238650343447)) (node (lf 12953460881) (lf 8855446067257749012544) (lf 12953460881) (lf 12953460881)) (node (lf 14966972619) (lf 111063425695806) (lf 14966972619) (lf 14966972619)) (node (lf 16712130743) (lf 828753600967917590) (lf 16712130743) (lf 16712130743))) (node (node (lf 18143888187405) (lf 8486313005409049673752) (lf 18143888187405) (lf 18143888187405)) (node (lf 16711622809) (lf 131955623329876) (lf 16711622809) (lf 16711622809)) (node (lf 1728663) (lf 675614717875765256) (lf 1728663) (lf 1728663)) (node (lf 3244315) (lf 8781541976481743814682) (lf 3244315) (lf 3244315)))) (node (node (node (lf 10268844169) (lf 3440993) (lf 8191264189316566958122) (lf 10268844169)) (node (lf 1466531) (lf 1053958871506911260) (lf 1466531) (lf 1466531)) (node (lf 125908377215173) (lf 1103490769752735756) (lf 125908377215173) (lf 125908377215173)) (node (lf 17248821409) (lf 6272586616372495335436) (lf 17248821409) (lf 17248821409))) (node (node (lf 14027071633) (lf 954848891969896476) (lf 8781587036667273412678) (lf 14027071633)) (node (lf 1351106279510458380) (lf 9150666023434607001652) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 120410416439491) (lf 1103486373450989606) (lf 120410416439491) (lf 120410416439491)) (node (lf 1648379043718479918) (lf 828753600833699860) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 18143619768341) (lf 123159933149280) (lf 18143619768341) (lf 18143619768341)) (node (lf 2523189) (lf 9150539933640156676168) (lf 2523189) (lf 2523189)) (node (lf 101553310987325458780586000) (lf 1103492972668338246) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17249018097) (lf 855785094336987158) (lf 17249018097) (lf 17249018097))) (node (node (lf 990879889489084564) (lf 7822320290746845429784) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1432179319744348190) (lf 126458870415456) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 2040033) (lf 720650714149552136) (lf 2040033) (lf 2040033)) (node (lf 3162411) (lf 7453250305681208459296) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1335429) (lf 3424567) (lf 882793494874718240) (lf 1335429)) (node (lf 12819095707) (lf 8412724187497681911832) (lf 12819095707) (lf 12819095707)) (node (lf 106115691389089) (lf 16442785800) (lf 106115691389089) (lf 106115691389089)) (node (lf 999920078253867162) (lf 882806691161735176) (lf 999920078253867162) (lf 999920078253867162))) (node (node (lf 112711552835717) (lf 3252619) (lf 909831590682116158) (lf 112711552835717)) (node (lf 1026919682631024772) (lf 9150666010240467468316) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 12027736542807803314182) (lf 1103503964429336596) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 134155788370116) (lf 7674638245168773726220) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 46731190542357) (lf 12080021515) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819243183) (lf 128657089052756) (lf 12819243183) (lf 12819243183)) (node (lf 114912724082829) (lf 134702523875376) (lf 114912724082829) (lf 114912724082829)) (node (lf 1657386792662138928) (lf 882786897804951572) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 12416393365) (lf 1117019160485757030) (lf 12416393365) (lf 12416393365)) (node (lf 105015642841255) (lf 14631403596) (lf 105015642841255) (lf 105015642841255)) (node (lf 8855378520966094717072) (lf 6493884492663606050824) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3260681) (lf 909809595080851478) (lf 3260681) (lf 3260681)))) (node (node (node (lf 9463472261) (lf 3211591) (lf 8781442903887011250214) (lf 9463472261)) (node (lf 87046201075363972919820304) (lf 9150666008041444212760) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 5033730115) (lf 1103475376321282056) (lf 5033730115) (lf 5033730115)) (node (lf 1576312652513787934) (lf 882780300735184904) (lf 1576312652513787934) (lf 1576312652513787934))) (node (node (lf 1433745) (lf 123154362793995) (lf 114361558171728) (lf 1433745)) (node (lf 1368201) (lf 12483723316) (lf 1368201) (lf 1368201)) (node (lf 57729796874311) (lf 93468823470106) (lf 57729796874311) (lf 57729796874311)) (node (lf 1108016365720617126) (lf 7674755338759085572108) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 99516339626117) (lf 128655746457664) (lf 99516339626117) (lf 99516339626117)) (node (lf 11216124835161333678096) (lf 16644522104) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 7449747535) (lf 134703463465030) (lf 7449747535) (lf 7449747535)) (node (lf 2023635) (lf 7674539171474529533974) (lf 2023635) (lf 2023635))) (node (node (lf 120407194820755) (lf 8412417942723020161048) (lf 120407194820755) (lf 120407194820755)) (node (lf 106115288719513) (lf 123159530176596) (lf 106115288719513) (lf 106115288719513)) (node (lf 186922681532436) (lf 7453151213295266594824) (lf 186922681532436) (lf 186922681532436)) (node (lf 3162391) (lf 7305703371390492999706) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1237127) (lf 3342673) (lf 891813892698193962) (lf 1237127)) (node (lf 123708011454617) (lf 1053947876390469660) (lf 123708011454617) (lf 123708011454617)) (node (lf 55531042054213) (lf 1103464381473275916) (lf 55531042054213) (lf 55531042054213)) (node (lf 123710025212113) (lf 7305577262904345001996) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 5435957257) (lf 1035911486239457304) (lf 891820485338775620) (lf 5435957257)) (node (lf 129204227498147) (lf 116560312827956) (lf 129204227498147) (lf 129204227498147)) (node (lf 13490495625) (lf 107762877497376) (lf 13490495625) (lf 13490495625)) (node (lf 131407411962059) (lf 7305604288900155785236) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 10256632915856673923078) (lf 954875280248963148) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 8855301943827497320592) (lf 1053967670015983680) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16040845519) (lf 134702925938750) (lf 16040845519) (lf 16040845519)) (node (lf 2039929) (lf 747680008495218710) (lf 2039929) (lf 2039929))) (node (node (lf 1279038238836817932) (lf 1035930179077980184) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105015911211163) (lf 128658163056740) (lf 105015911211163) (lf 105015911211163)) (node (lf 2023623) (lf 7453178234893030866952) (lf 2023623) (lf 2023623)) (node (lf 3440925) (lf 936833391868379162) (lf 3440925) (lf 3440925)))) (node (node (node (lf 106507) (lf 3391845) (lf 891813893100847152) (lf 106507)) (node (lf 15235080355) (lf 1026940572277702684) (lf 15235080355) (lf 15235080355)) (node (lf 117111747289221) (lf 134699570495500) (lf 117111747289221) (lf 117111747289221)) (node (lf 15772459235) (lf 7453178237092054122508) (lf 15772459235) (lf 15772459235))) (node (node (lf 1543675923) (lf 1008892084880637963) (lf 8191291228506517274698) (lf 1543675923)) (node (lf 11611234445) (lf 119859251167286) (lf 11611234445) (lf 11611234445)) (node (lf 981897982156300482) (lf 1103492970520854566) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 132507192090799) (lf 7305676346494193844244) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1261025489527685140) (lf 136354072559627) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 12416622771) (lf 9150593976835685220424) (lf 12416622771) (lf 12416622771)) (node (lf 114912858317001) (lf 134703462809670) (lf 114912858317001) (lf 114912858317001)) (node (lf 17248952513) (lf 936849887629803542) (lf 17248952513) (lf 17248952513))) (node (node (lf 1302559) (lf 9150485864056349065240) (lf 1302559) (lf 1302559)) (node (lf 106115691372719) (lf 131956428636256) (lf 106115691372719) (lf 106115691372719)) (node (lf 2039961) (lf 7010510420318724866056) (lf 2039961) (lf 2039961)) (node (lf 3309867) (lf 7453277327278972731424) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 155653) (lf 3211569) (lf 891813892027105312) (lf 155653)) (node (lf 2080595991) (lf 8855355973274968883224) (lf 2080595991) (lf 2080595991)) (node (lf 864796144299327662) (lf 15705342052) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 14295834777) (lf 747672311913824264) (lf 14295834777) (lf 14295834777))) (node (node (lf 42334217805837) (lf 3178857) (lf 7305793455477668479024) (lf 42334217805837)) (node (lf 1876131) (lf 8855446047466539712540) (lf 1876131) (lf 1876131)) (node (lf 8412634141899923931268) (lf 1103473178103300116) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15504007331) (lf 7305631306099873546252) (lf 15504007331) (lf 15504007331))) (node (node (lf 12013707411) (lf 10469212171) (lf 12013707411) (lf 12013707411)) (node (lf 3288719399) (lf 125356540198966) (lf 3288719399) (lf 3288719399)) (node (lf 1679437) (lf 134701315325990) (lf 1679437) (lf 1679437)) (node (lf 1080995317913796814) (lf 792714905257377812) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10268893333) (lf 1035951068658057312) (lf 10268893333) (lf 10268893333)) (node (lf 1499191) (lf 125357748158536) (lf 1499191) (lf 1499191)) (node (lf 123709085556937) (lf 13556842570) (lf 123709085556937) (lf 123709085556937)) (node (lf 3195139) (lf 7674701301061115166742) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335443) (lf 3277119) (lf 7674755349754201849888) (lf 1335443)) (node (lf 8191210140627843104918) (lf 123155503644696) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115288670369) (lf 16443375696) (lf 106115288670369) (lf 106115288670369)) (node (lf 14832853205) (lf 101164197412872) (lf 14832853205) (lf 14832853205))) (node (node (lf 918828892453732493) (lf 3506553) (lf 999906881764573252) (lf 918828892453732493)) (node (lf 10847144912193109417990) (lf 1116994973712973868) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 13893181639) (lf 93468555034646) (lf 13893181639) (lf 13893181639)) (node (lf 61029808136231) (lf 101164465848332) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 86321931657363) (lf 1116992772206690358) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819226791) (lf 128657894359136) (lf 12819226791) (lf 12819226791)) (node (lf 114912724033677) (lf 1103490772168654896) (lf 114912724033677) (lf 114912724033677)) (node (lf 141303419117745) (lf 8781541973183208931348) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10404098780955983101962) (lf 1917063) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 135802505322647) (lf 9150611993433217990732) (lf 135802505322647) (lf 135802505322647)) (node (lf 14698586323) (lf 7674476113383164837896) (lf 14698586323) (lf 14698586323)) (node (lf 3244301) (lf 1071939182069088278) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1155205) (lf 3408201) (lf 7453340380972290916390) (lf 1155205)) (node (lf 106113677910169) (lf 8412526031313100505116) (lf 106113677910169) (lf 106113677910169)) (node (lf 15235326147) (lf 1103489669972656136) (lf 15235326147) (lf 15235326147)) (node (lf 15101321375) (lf 891787499989942280) (lf 15101321375) (lf 15101321375))) (node (node (lf 1433759) (lf 819738704125280280) (lf 882809987549134910) (lf 1433759)) (node (lf 1515657) (lf 7527172400960118521908) (lf 1515657) (lf 1515657)) (node (lf 57729259970569) (lf 1103490770692259866) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642343) (lf 5903633724897170210836) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7822122132367603810436) (lf 119860190306376) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16174686383) (lf 1026940574693621824) (lf 16174686383) (lf 16174686383)) (node (lf 7449731143) (lf 134705074077790) (lf 7449731143) (lf 7449731143)) (node (lf 1108019663920054450) (lf 7231844335302459260950) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 981886983952629915) (lf 85772107743256) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 106115288703129) (lf 125358553464916) (lf 106115288703129) (lf 106115288703129)) (node (lf 117112149942421) (lf 6493929528659879837704) (lf 117112149942421) (lf 117112149942421)) (node (lf 3326231) (lf 101165405372442) (lf 3326231) (lf 3326231)))) (node (node (node (lf 79791760533807327459983364) (lf 3539285) (lf 7305793452179133595690) (lf 79791760533807327459983364)) (node (lf 8265006124671624773776) (lf 8855337961075482624028) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 125907571876035) (lf 91268860657676) (lf 125907571876035) (lf 125907571876035)) (node (lf 123710025113761) (lf 6272568601973985820684) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 10805715085) (lf 10200743947) (lf 1071964470836527172) (lf 10805715085)) (node (lf 1053937981860438178) (lf 8855464075059188760628) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 1486230763019452426) (lf 1103496268653133856) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 130857656139946) (lf 7010483405318030360596) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 10671562903) (lf 1026937272333533268) (lf 10671562903) (lf 10671562903)) (node (lf 12550856883) (lf 9150666030031676768320) (lf 12550856883) (lf 12550856883)) (node (lf 62127843434569) (lf 111063828348996) (lf 62127843434569) (lf 62127843434569)) (node (lf 16712130745) (lf 7674611229068567592982) (lf 16712130745) (lf 16712130745))) (node (node (lf 86322065875085) (lf 8412580072309605793816) (lf 86322065875085) (lf 86322065875085)) (node (lf 102816283967642) (lf 1917146) (lf 102816283967642) (lf 102816283967642)) (node (lf 16577519767) (lf 6493974564656153624584) (lf 16577519767) (lf 16577519767)) (node (lf 3277089) (lf 7231871362397781671968) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 548875) (lf 3375413) (lf 101165808025632) (lf 548875)) (node (lf 6375596055) (lf 1053958871238475800) (lf 6375596055) (lf 6375596055)) (node (lf 860289795624386718) (lf 15705358438) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 122610379350171) (lf 7674611221371986198536) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 95117487743109) (lf 3211631) (lf 7674737344151785357360) (lf 95117487743109)) (node (lf 1417349) (lf 1053967667600064540) (lf 1417349) (lf 1417349)) (node (lf 1630279) (lf 1103486372243030036) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 7305658327697637818380) (lf 1876069) (lf 1876069))) (node (node (lf 14161207443) (lf 954862082686615563) (lf 14161207443) (lf 14161207443)) (node (lf 4228243499) (lf 12886425664) (lf 4228243499) (lf 4228243499)) (node (lf 44535388872717) (lf 12349423658) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080995317645164718) (lf 909828289731313684) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 101715094462601) (lf 15033171979) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015777091763) (lf 1117021363871088712) (lf 105015777091763) (lf 105015777091763)) (node (lf 123709085556881) (lf 130855843250256) (lf 123709085556881) (lf 123709085556881)) (node (lf 3449251) (lf 882787997316579350) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1089541) (lf 3408193) (lf 936836690403262496) (lf 1089541)) (node (lf 53328528777241) (lf 9150611964845915668504) (lf 53328528777241) (lf 53328528777241)) (node (lf 869299194036617376) (lf 81372987424776) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15101305037) (lf 7453340364479616499720) (lf 15101305037) (lf 15101305037))) (node (node (lf 385041) (lf 3416479) (lf 936857586492899398) (lf 385041)) (node (lf 12282355879) (lf 128657491591212) (lf 12282355879) (lf 12282355879)) (node (lf 15503777987) (lf 1103490770423824406) (lf 15503777987) (lf 15503777987)) (node (lf 135805726941383) (lf 7453367388276404027404) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 117108525670547) (lf 15704997899) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737416622125) (lf 1080989267377651812) (lf 35737416622125) (lf 35737416622125)) (node (lf 990906280989769868) (lf 1103503966308384816) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1153054011731607728) (lf 8781559987581718446100) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 87421711769747) (lf 16107044875) (lf 87421711769747) (lf 87421711769747)) (node (lf 9076626847213796245654) (lf 1117021364139524172) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728707) (lf 5682263782215928414216) (lf 1728707) (lf 1728707)) (node (lf 3244303) (lf 7453205266386399789082) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1613957) (lf 3260747) (lf 7674737338654227218470) (lf 1613957)) (node (lf 106113677893785) (lf 9150395794262824747036) (lf 106113677893785) (lf 106113677893785)) (node (lf 14161633475) (lf 111059801817096) (lf 14161633475) (lf 14161633475)) (node (lf 1843297) (lf 909801898499457032) (lf 1843297) (lf 1843297))) (node (node (lf 1187857) (lf 918817891967762443) (lf 8781541996272953114686) (lf 1187857)) (node (lf 10994466657705893576714) (lf 8855355988668131672116) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 114912455614661) (lf 130852219371546) (lf 114912455614661) (lf 114912455614661)) (node (lf 62129454227529) (lf 828744804740546580) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 7822230220957885309060) (lf 1035937874518523976) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 106114751766673) (lf 8412724209487914467392) (lf 106114751766673) (lf 106114751766673)) (node (lf 14966989007) (lf 15973417070) (lf 14966989007) (lf 14966989007)) (node (lf 2007221) (lf 8191075027137100775446) (lf 2007221) (lf 2007221))) (node (node (lf 18143888236565) (lf 837768496938385432) (lf 18143888236565) (lf 18143888236565)) (node (lf 136901614280857) (lf 1080992567657365588) (lf 136901614280857) (lf 136901614280857)) (node (lf 9003002017000365523092) (lf 7453160220494521352200) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3522841) (lf 7453376403172240179226) (lf 3522841) (lf 3522841)))) (node (node (node (lf 9731907717) (lf 3318163) (lf 891806191687614506) (lf 9731907717)) (node (lf 2886000675) (lf 9150503880653881835548) (lf 2886000675) (lf 2886000675)) (node (lf 117111747322053) (lf 104463000387596) (lf 117111747322053) (lf 117111747322053)) (node (lf 123709890896033) (lf 7453160222693544607756) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 11879456905) (lf 900805696441352220) (lf 8781560015069509140550) (lf 11879456905)) (node (lf 1417261) (lf 9150620987438333214772) (lf 1417261) (lf 1417261)) (node (lf 120410282221763) (lf 1103478676869480486) (lf 120410282221763) (lf 120410282221763)) (node (lf 1957999) (lf 7674566191972782178324) (lf 1957999) (lf 1957999))) (node (node (lf 12282224791) (lf 1117009264881107028) (lf 12282224791) (lf 12282224791)) (node (lf 12550824083) (lf 1053954476413124680) (lf 12550824083) (lf 12550824083)) (node (lf 62128917192781) (lf 134703328591940) (lf 62128917192781) (lf 62128917192781)) (node (lf 2105565) (lf 7453277321781414592534) (lf 2105565) (lf 2105565))) (node (node (lf 121506840682637) (lf 9150449835259330035736) (lf 121506840682637) (lf 121506840682637)) (node (lf 11732417495893667069982) (lf 9150612004428334268512) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 2040021) (lf 7453205256490795139080) (lf 2040021) (lf 2040021)) (node (lf 3260711) (lf 747685506053357600) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506485) (lf 7305793446681575456800) (lf 77978150488493595035746308)) (node (lf 12819112095) (lf 1026940572009267224) (lf 12819112095) (lf 12819112095)) (node (lf 175926223028256) (lf 16108044400) (lf 175926223028256) (lf 175926223028256)) (node (lf 122610245001371) (lf 7453277314084833198088) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 112711552868493) (lf 3342703) (lf 909823888732012592) (lf 112711552868493)) (node (lf 1876101) (lf 126454307012636) (lf 1876101) (lf 1876101)) (node (lf 56630151012419) (lf 1103492969312894996) (lf 56630151012419) (lf 56630151012419)) (node (lf 23891583044) (lf 7453250294686092181516) (lf 23891583044) (lf 23891583044))) (node (node (lf 1220629) (lf 128654941151284) (lf 1220629) (lf 1220629)) (node (lf 7449600047) (lf 128656552181836) (lf 7449600047) (lf 7449600047)) (node (lf 1495239061920055308) (lf 111062083518506) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 62129856913457) (lf 7453340371076686266388) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 101715631349909) (lf 15301927012) (lf 101715631349909) (lf 101715631349909)) (node (lf 135802505339063) (lf 136352864600136) (lf 135802505339063) (lf 135802505339063)) (node (lf 132506252353681) (lf 5682227753418909384712) (lf 132506252353681) (lf 132506252353681)) (node (lf 3178761) (lf 891795196571336726) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409392645) (lf 3547567) (lf 7453250308979743342630) (lf 1409392645)) (node (lf 53330676293649) (lf 1080992563630833688) (lf 53330676293649) (lf 53330676293649)) (node (lf 1153027619828400288) (lf 1103469878763061256) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 14832738461) (lf 7453367386077380771848) (lf 14832738461) (lf 14832738461))) (node (node (lf 81605370723245044590002182) (lf 100064618266635) (lf 936859785516154954) (lf 81605370723245044590002182)) (node (lf 8486322024707295297670) (lf 136350985551916) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120453701) (lf 114359276273686) (lf 44535120453701) (lf 44535120453701)) (node (lf 1108016365720846502) (lf 7674737324360576057356) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 117108525703317) (lf 1523723) (lf 117108525703317) (lf 117108525703317)) (node (lf 62125695672337) (lf 131957100331120) (lf 62125695672337) (lf 62125695672337)) (node (lf 5436465227) (lf 134702926594110) (lf 5436465227) (lf 5436465227)) (node (lf 2007251) (lf 5903651740395191353366) (lf 2007251) (lf 2007251))) (node (node (lf 120407060603027) (lf 7379400274593406222360) (lf 120407060603027) (lf 120407060603027)) (node (lf 12416639157) (lf 136353133035596) (lf 12416639157) (lf 12416639157)) (node (lf 1744981) (lf 828743704423596040) (lf 1744981) (lf 1744981)) (node (lf 3178773) (lf 7453250302382673575962) (lf 3178773) (lf 3178773)))) (node (node (node (lf 319495) (lf 3490125) (lf 936839988938145830) (lf 319495)) (node (lf 123708011454621) (lf 12483526684) (lf 123708011454621) (lf 123708011454621)) (node (lf 42336097181763) (lf 134699302060040) (lf 42336097181763) (lf 42336097181763)) (node (lf 1585320401457250336) (lf 1071931485487693832) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 5435957261) (lf 119856968171531) (lf 7453376426261984362564) (lf 5435957261)) (node (lf 102816082665643) (lf 8486457135990288580660) (lf 102816082665643) (lf 102816082665643)) (node (lf 13490512009) (lf 134702523744288) (lf 13490512009) (lf 13490512009)) (node (lf 13282160193960349040712) (lf 675621314945531924) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 84022336846697872777953286) (lf 13422362631) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16174817457) (lf 9150593972437638709312) (lf 16174817457) (lf 16174817457)) (node (lf 16040714443) (lf 1103496270666399806) (lf 16040714443) (lf 16040714443)) (node (lf 2023655) (lf 7305658333195195957270) (lf 2023655) (lf 2023655))) (node (node (lf 10477894764999764770828) (lf 8855247886883911794712) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 9150449853405433594008) (lf 136353669906516) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1827015) (lf 5903651732698609958920) (lf 1827015) (lf 1827015)) (node (lf 3277083) (lf 7674755346455666966554) (lf 3277083) (lf 3277083)))) (node (node (node (lf 13490069641) (lf 3490145) (lf 909820590197129258) (lf 13490069641)) (node (lf 1859747) (lf 8855392004271011168284) (lf 1859747) (lf 1859747)) (node (lf 117111478853765) (lf 108861046964236) (lf 117111478853765) (lf 117111478853765)) (node (lf 141302345375905) (lf 828747003226963980) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 14027202705) (lf 954848888546885643) (lf 999907975907491910) (lf 14027202705)) (node (lf 164929764409356) (lf 131953475846196) (lf 164929764409356) (lf 164929764409356)) (node (lf 129206509461699) (lf 1103489671985922086) (lf 129206509461699) (lf 129206509461699)) (node (lf 13503521126143398363182) (lf 7305658332095684329492) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 13745439023113) (lf 123159932829707) (lf 13745439023113) (lf 13745439023113)) (node (lf 20669964308) (lf 116561655005256) (lf 20669964308) (lf 20669964308)) (node (lf 101553901283135817486237712) (lf 1103496271203270726) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 17249018081) (lf 882806692101259286) (lf 17249018081) (lf 17249018081))) (node (node (lf 990879889489084556) (lf 8265042148516679974936) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 106115691405495) (lf 1117021365481701472) (lf 106115691405495) (lf 106115691405495)) (node (lf 1843353) (lf 8781370829800298774536) (lf 1843353) (lf 1843353)) (node (lf 3195179) (lf 765699904562872352) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1597573) (lf 3522871) (lf 7453376406470775062560) (lf 1597573)) (node (lf 14966579355) (lf 8486511163792654336024) (lf 14966579355) (lf 14966579355)) (node (lf 141300197744825) (lf 16442884116) (lf 141300197744825) (lf 141300197744825)) (node (lf 999920078253801626) (lf 891813890416492552) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 112711552966797) (lf 3408249) (lf 104465953521726) (lf 112711552966797)) (node (lf 30239724199971) (lf 131951865233436) (lf 30239724199971) (lf 30239724199971)) (node (lf 12027736546106405347334) (lf 122055723565076) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1892455) (lf 882806691430170636) (lf 1892455) (lf 1892455))) (node (node (lf 46732801155093) (lf 900819990092513334) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040468655) (lf 14228602964) (lf 16040468655) (lf 16040468655)) (node (lf 121509793849541) (lf 12349472816) (lf 121509793849541) (lf 121509793849541)) (node (lf 1657386792259289136) (lf 7453376399873705295892) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 10805780617) (lf 15435874311) (lf 10805780617) (lf 10805780617)) (node (lf 105015642841239) (lf 9150593979034708475980) (lf 105015642841239) (lf 105015642841239)) (node (lf 8855446076609906966672) (lf 828739306377019400) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3293449) (lf 8781559988681230073878) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10000343173) (lf 3227975) (lf 909828290939273254) (lf 10000343173)) (node (lf 87046201075363972919787536) (lf 131951596797976) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 5033746499) (lf 1103478674856214536) (lf 5033746499) (lf 5033746499)) (node (lf 192420910841886) (lf 8781532959386884407304) (lf 192420910841886) (lf 192420910841886))) (node (node (lf 1695889) (lf 126452897726475) (lf 122058139566174) (lf 1695889)) (node (lf 12416589991) (lf 7527136372163099492404) (lf 12416589991) (lf 12416589991)) (node (lf 44535120453641) (lf 1103478676064174106) (lf 44535120453641) (lf 44535120453641)) (node (lf 9076870067985174806694) (lf 8191264172823892541452) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 117108525670533) (lf 12886007872) (lf 117108525670533) (lf 117108525670533)) (node (lf 11216124835161333661712) (lf 109964048269376) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 5302214727) (lf 134703731900490) (lf 5302214727) (lf 5302214727)) (node (lf 2023603) (lf 6125039690877872898070) (lf 2023603) (lf 2023603))) (node (node (lf 120409073901723) (lf 8486204919017992585240) (lf 120409073901723) (lf 120409073901723)) (node (lf 136902151184567) (lf 8486529211176512684116) (lf 136902151184567) (lf 136902151184567)) (node (lf 186922681532436) (lf 7674512142180183867400) (lf 186922681532436) (lf 186922681532436)) (node (lf 3211543) (lf 7453277323980437848090) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1368199) (lf 3391829) (lf 909828291207708714) (lf 1368199)) (node (lf 123708011454609) (lf 8855301932278463594524) (lf 123708011454609) (lf 123708011454609)) (node (lf 55531042086981) (lf 82472767504396) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101321425) (lf 7453151215494289850380) (lf 15101321425) (lf 15101321425))) (node (node (lf 3288604689) (lf 128653062103064) (lf 8781541999571487998020) (lf 3288604689)) (node (lf 129205167038635) (lf 128657491656756) (lf 129205167038635) (lf 129205167038635)) (node (lf 14027399305) (lf 1103490771094913056) (lf 14027399305) (lf 14027399305)) (node (lf 131407411962027) (lf 7453178241490100633620) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 10256632915856606773254) (lf 119860458258443) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12282405043) (lf 125357211287616) (lf 12282405043) (lf 12282405043)) (node (lf 8781650092566125297862) (lf 130854635290686) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 25233924200) (lf 6494019608349008805910) (lf 25233924200) (lf 25233924200))) (node (node (lf 1279039888305586188) (lf 128655343943704) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 102816351084699) (lf 15302606948) (lf 102816351084699) (lf 102816351084699)) (node (lf 1630359) (lf 7674539163777948139528) (lf 1630359) (lf 1630359)) (node (lf 3490077) (lf 8781587012478017601562) (lf 3490077) (lf 3490077)))) (node (node (node (lf 221195) (lf 3424613) (lf 909828291610361904) (lf 221195)) (node (lf 12013887651) (lf 14631010332) (lf 12013887651) (lf 12013887651)) (node (lf 125907840311429) (lf 130851279847436) (lf 125907840311429) (lf 125907840311429)) (node (lf 15369789635) (lf 7674539165976971395084) (lf 15369789635) (lf 15369789635))) (node (node (lf 1812111379) (lf 1026906486007955484) (lf 936859780147445834) (lf 1812111379)) (node (lf 11879686285) (lf 12483739702) (lf 11879686285) (lf 11879686285)) (node (lf 1053955576194228418) (lf 111061815083046) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 132507192058063) (lf 7453250299084138692628) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1261025489527685128) (lf 1785863) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 101716973740181) (lf 123158724870216) (lf 101716973740181) (lf 101716973740181)) (node (lf 123709085573325) (lf 1103512763877933126) (lf 123709085573325) (lf 123709085573325)) (node (lf 17248821441) (lf 999900282413105174) (lf 17248821441) (lf 17248821441))) (node (node (lf 2214846491) (lf 109961363914776) (lf 2214846491) (lf 2214846491)) (node (lf 106115691372703) (lf 136354475212896) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101239497) (lf 7231871349203642138632) (lf 15101239497) (lf 15101239497)) (node (lf 3391789) (lf 792721502327144480) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 286725) (lf 3244337) (lf 909828290536620064) (lf 286725)) (node (lf 4228112411) (lf 9150503878454858579992) (lf 4228112411) (lf 4228112411)) (node (lf 864796144299327646) (lf 9150666049822886068324) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 16711852185) (lf 828755799051681800) (lf 16711852185) (lf 16711852185))) (node (node (lf 80999653353768227677749252) (lf 3228009) (lf 7453367408067613327408) (lf 80999653353768227677749252)) (node (lf 15369347235) (lf 9150593952646429409308) (lf 15369347235) (lf 15369347235)) (node (lf 8412670170696942895236) (lf 1103478675661520916) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15772442819) (lf 7453205258689818394636) (lf 15772442819) (lf 15772442819))) (node (node (lf 14161191059) (lf 11543085067) (lf 14161191059) (lf 14161191059)) (node (lf 4228259887) (lf 15704965174) (lf 4228259887) (lf 4228259887)) (node (lf 44535388921925) (lf 1103512761730449446) (lf 44535388921925) (lf 44535388921925)) (node (lf 1080995317913796782) (lf 855785094202769428) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 88520954929289) (lf 128657893941344) (lf 88520954929289) (lf 88520954929289)) (node (lf 34638307581975) (lf 8855473093253559795784) (lf 34638307581975) (lf 34638307581975)) (node (lf 132505178579145) (lf 122059750096976) (lf 132505178579145) (lf 132505178579145)) (node (lf 3227907) (lf 7305793441184017317910) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597587) (lf 3309887) (lf 8191264183819008819232) (lf 1597587)) (node (lf 1318945) (lf 8486529178191163850776) (lf 1318945) (lf 1318945)) (node (lf 141300197695665) (lf 2007144) (lf 141300197695665) (lf 141300197695665)) (node (lf 14832853197) (lf 1071957875511640072) (lf 14832853197) (lf 14832853197))) (node (node (lf 918828892453707908) (lf 3539321) (lf 107764488405060) (lf 918828892453707908)) (node (lf 88859811120685952352403462) (lf 12483657772) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127007486189767) (lf 96767089967126) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407143526599) (lf 7305766414088694906892) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 99516071190675) (lf 12214919222) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040452263) (lf 15033909344) (lf 16040452263) (lf 16040452263)) (node (lf 121510062301325) (lf 108863462883376) (lf 121510062301325) (lf 121510062301325)) (node (lf 140753663541456) (lf 7674755343157132083220) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 10404098780955983101962) (lf 1916939) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 7010591510958326464662) (lf 125358016593996) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14295916739) (lf 8190984947447971807240) (lf 14295916739) (lf 14295916739)) (node (lf 3293453) (lf 828750302701420570) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221601413) (lf 3490121) (lf 7305793449980110340134) (lf 13221601413)) (node (lf 123705863954585) (lf 8486313007608072929308) (lf 123705863954585) (lf 123705863954585)) (node (lf 13624729795) (lf 1103490769484300296) (lf 13624729795) (lf 13624729795)) (node (lf 14967070927) (lf 8781541966586139164680) (lf 14967070927) (lf 14967070927))) (node (node (lf 1695903) (lf 864774700399067160) (lf 7453376422963449479230) (lf 1695903)) (node (lf 12416589961) (lf 7822320306140008218676) (lf 12416589961) (lf 12416589961)) (node (lf 57729796874249) (lf 1103492969715548186) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129454243913) (lf 6124994653782087483412) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 7822230220957885309074) (lf 119860189790219) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 132504104607919) (lf 1035947773948379200) (lf 132504104607919) (lf 132504104607919)) (node (lf 7449862223) (lf 16443179112) (lf 7449862223) (lf 7449862223)) (node (lf 2040053) (lf 7305631311597431685142) (lf 2040053) (lf 2040053))) (node (node (lf 981886983818403986) (lf 8412490000317058220056) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 136902151184565) (lf 8855473099850629562452) (lf 136902151184565) (lf 136902151184565)) (node (lf 14832804037) (lf 828744803935240200) (lf 14832804037) (lf 14832804037)) (node (lf 3408153) (lf 7453340374375221149722) (lf 3408153) (lf 3408153)))) (node (node (node (lf 9740205138888510980100) (lf 3162463) (lf 7453367404769078444074) (lf 9740205138888510980100)) (node (lf 8265006124671624741008) (lf 109961632350236) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 117111747289283) (lf 1103478675124649996) (lf 117111747289283) (lf 117111747289283)) (node (lf 141302345490593) (lf 828744804203675660) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 11879456909) (lf 810733703893778460) (lf 7674755370644922777670) (lf 11879456909)) (node (lf 1053944579064430763) (lf 9150611980239078457396) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 113813212455107) (lf 1103503965234642976) (lf 113813212455107) (lf 113813212455107)) (node (lf 130857655943338) (lf 7231844334202947633172) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 12282175639) (lf 1035944471588290644) (lf 12282175639) (lf 12282175639)) (node (lf 12282388643) (lf 131954281152576) (lf 12282388643) (lf 12282388643)) (node (lf 62128917192783) (lf 114362363281476) (lf 62128917192783) (lf 62128917192783)) (node (lf 17249018041) (lf 765694407004733462) (lf 17249018041) (lf 17249018041))) (node (node (lf 121506572230805) (lf 8486367048604578218008) (lf 121506572230805) (lf 121506572230805)) (node (lf 855786745484361882) (lf 16107913328) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1108007568218308758) (lf 828750301493461000) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3162407) (lf 7305658338692754096160) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 286739) (lf 3391797) (lf 1071957877122252832) (lf 286739)) (node (lf 6375858207) (lf 8855392002071987912728) (lf 6375858207) (lf 6375858207)) (node (lf 1581121) (lf 9150666050922397696102) (lf 1581121) (lf 1581121)) (node (lf 121510733373595) (lf 765686710423339016) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 112709673787525) (lf 3244399) (lf 891809490222497840) (lf 112709673787525)) (node (lf 1876141) (lf 8855464061865049227292) (lf 1876141) (lf 1876141)) (node (lf 43435608825923) (lf 1103489670777962516) (lf 43435608825923) (lf 43435608825923)) (node (lf 195720049893444) (lf 7453232280287582666764) (lf 195720049893444) (lf 195720049893444))) (node (node (lf 12013756563) (lf 119858847449099) (lf 12013756563) (lf 12013756563)) (node (lf 7449468971) (lf 1117002671233892424) (lf 7449468971) (lf 7449468971)) (node (lf 1495239061920104516) (lf 104465013653546) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1076488969238724782) (lf 936849887495585812) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10268893321) (lf 1035953267681312868) (lf 10268893321) (lf 10268893321)) (node (lf 101717107957927) (lf 15705112648) (lf 101717107957927) (lf 101717107957927)) (node (lf 132505178579089) (lf 134705073422430) (lf 132505178579089) (lf 132505178579089)) (node (lf 3482023) (lf 7453376400973216923670) (lf 3482023) (lf 3482023)))) (node (node (node (lf 872488965) (lf 3440961) (lf 1071944679627227168) (lf 872488965)) (node (lf 53330676293661) (lf 125354526933016) (lf 53330676293661) (lf 53330676293661)) (node (lf 1153027620231119024) (lf 1103464381204840456) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15101304989) (lf 7674701293364533772296) (lf 15101304989) (lf 15101304989))) (node (node (lf 647185) (lf 3383707) (lf 999907981276201030) (lf 647185)) (node (lf 15503581351) (lf 123156845821996) (lf 15503581351) (lf 15503581351)) (node (lf 15503843527) (lf 1103492969447112726) (lf 15503843527) (lf 15503843527)) (node (lf 135805726941351) (lf 7674728317161321299980) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 117110136283283) (lf 136351925198968) (lf 117110136283283) (lf 117110136283283)) (node (lf 62126769446959) (lf 15302344804) (lf 62126769446959) (lf 62126769446959)) (node (lf 990904631520952460) (lf 134701986414640) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 140753663295664) (lf 936830093333495828) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 102815008792731) (lf 16644104312) (lf 102815008792731) (lf 102815008792731)) (node (lf 9076653869361651826838) (lf 15705145420) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728659) (lf 5903624711100845686792) (lf 1728659) (lf 1728659)) (node (lf 3260687) (lf 8191075029336124031002) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1105927) (lf 3293515) (lf 891803992664358950) (lf 1105927)) (node (lf 123705863938201) (lf 98966515908636) (lf 123705863938201) (lf 123705863938201)) (node (lf 15235375299) (lf 1103496267042521096) (lf 15235375299) (lf 15235375299)) (node (lf 53332689952801) (lf 8191291192222633558024) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1140957193) (lf 954846692946640920) (lf 7674755366246876266558) (lf 1140957193)) (node (lf 10994466657705893576714) (lf 9150503893848021368884) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 13490512069) (lf 1103473178908606496) (lf 13490512069) (lf 13490512069)) (node (lf 66527500738633) (lf 7305586274501646270484) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1237015) (lf 128656283328584) (lf 1237015) (lf 1237015)) (node (lf 132504104607917) (lf 8486511185782886891584) (lf 132504104607917) (lf 132504104607917)) (node (lf 16040730831) (lf 1103489673596534846) (lf 16040730831) (lf 16040730831)) (node (lf 16712130791) (lf 720658410730946582) (lf 16712130791) (lf 16712130791))) (node (node (lf 18143888236557) (lf 7379508360984463310872) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953526425) (lf 15705210964) (lf 12953526425) (lf 12953526425)) (node (lf 1827027) (lf 7674521149379438624776) (lf 1827027) (lf 1827027)) (node (lf 3162395) (lf 7674737332057157451802) (lf 3162395) (lf 3162395)))) (node (node (node (lf 10268778629) (lf 3342687) (lf 8781541985277836836906) (lf 10268778629)) (node (lf 1368227) (lf 8412670146501176623132) (lf 1368227) (lf 1368227)) (node (lf 125907840344261) (lf 1103489670241091596) (lf 125907840344261) (lf 125907840344261)) (node (lf 17248821457) (lf 7674521151578461880332) (lf 17248821457) (lf 17248821457))) (node (node (lf 14026940553) (lf 900805692213133323) (lf 8191291226307494019142) (lf 14026940553)) (node (lf 26941055131661) (lf 126455917625396) (lf 26941055131661) (lf 26941055131661)) (node (lf 129206375243971) (lf 96768163708966) (lf 129206375243971) (lf 129206375243971)) (node (lf 62129856897071) (lf 8191075026037589147668) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 6715326495144419672198) (lf 14228185172) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 6863008549520194945170) (lf 9150503904843137646664) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 62128917192777) (lf 13154189380) (lf 62128917192777) (lf 62128917192777)) (node (lf 2007261) (lf 7674638250666331865110) (lf 2007261) (lf 2007261))) (node (node (lf 121506572181645) (lf 105563317338136) (lf 121506572181645) (lf 121506572181645)) (node (lf 1432179870104141854) (lf 125359358771296) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 1745049) (lf 7674566185375712411656) (lf 1745049) (lf 1745049)) (node (lf 3309863) (lf 828755800662294560) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1106053) (lf 3522869) (lf 7453367399271520305184) (lf 1106053)) (node (lf 14966595743) (lf 1117012564556840984) (lf 14966595743) (lf 14966595743)) (node (lf 175926222913568) (lf 16644915320) (lf 175926222913568) (lf 175926222913568)) (node (lf 120410684874907) (lf 792708308187611144) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 95118293049477) (lf 3457393) (lf 936845486496284720) (lf 95118293049477)) (node (lf 15369347205) (lf 1117021360918298652) (lf 15369347205) (lf 15369347205)) (node (lf 12027628456416746422278) (lf 1103496267847827476) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 195720049893444) (lf 7305703363693911605260) (lf 195720049893444) (lf 195720049893444))) (node (node (lf 15944596496403) (lf 1116991672695062580) (lf 15944596496403) (lf 15944596496403)) (node (lf 11879702699) (lf 1117004870257147980) (lf 11879702699) (lf 11879702699)) (node (lf 114912724082885) (lf 134701583761450) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129856716849) (lf 7305793440084505690132) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10805780629) (lf 128658296594534) (lf 10805780629) (lf 10805780629)) (node (lf 101717107859607) (lf 8486457149184428113996) (lf 101717107859607) (lf 101717107859607)) (node (lf 8855446076609906966728) (lf 5903588682303826657288) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3211529) (lf 7674755344256643710998) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630618117) (lf 3195205) (lf 7305703377987562766374) (lf 4630618117)) (node (lf 87045020344130017658339344) (lf 1117021360649863192) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1597507) (lf 87970057289736) (lf 1597507) (lf 1597507)) (node (lf 1826911) (lf 7674728314962298044424) (lf 1826911) (lf 1826911))) (node (node (lf 1187975) (lf 112159246352395) (lf 999910180299456586) (lf 1187975)) (node (lf 1450151) (lf 128655344173108) (lf 1450151) (lf 1450151)) (node (lf 57729259987013) (lf 134700241584150) (lf 57729259987013) (lf 57729259987013)) (node (lf 1071983720075411622) (lf 891789699013197836) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 117108257235077) (lf 900825487650652224) (lf 117108257235077) (lf 117108257235077)) (node (lf 11215908654132681342992) (lf 1917114) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5436465223) (lf 134703329247300) (lf 5436465223) (lf 5436465223)) (node (lf 2007219) (lf 7305604289999667413014) (lf 2007219) (lf 2007219))) (node (node (lf 120409073885339) (lf 7822122132363240767512) (lf 120409073885339) (lf 120409073885339)) (node (lf 101717107974297) (lf 128657491918932) (lf 101717107974297) (lf 101717107974297)) (node (lf 22817710148) (lf 7231790284410349322248) (lf 22817710148) (lf 22817710148)) (node (lf 3195157) (lf 7674611231267590848538) (lf 3195157) (lf 3195157)))) (node (node (node (lf 581639) (lf 3178833) (lf 7305703380186586021930) (lf 581639)) (node (lf 106113677861009) (lf 8412580074508629049372) (lf 106113677861009) (lf 106113677861009)) (node (lf 46734412161093) (lf 9127657480) (lf 46734412161093) (lf 46734412161093)) (node (lf 193520556703776) (lf 5903624713299868942348) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 2214731785) (lf 1008889888475185176) (lf 7674737355146901635140) (lf 2214731785)) (node (lf 129204361732267) (lf 8855392017465150701620) (lf 129204361732267) (lf 129204361732267)) (node (lf 14027399365) (lf 12349341728) (lf 14027399365) (lf 14027399365)) (node (lf 13282196226605860044872) (lf 828747003763834900) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 10256524826167014998022) (lf 13422878792) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 16174686353) (lf 123158187999296) (lf 16174686353) (lf 16174686353)) (node (lf 14966972615) (lf 114361960628286) (lf 14966972615) (lf 14966972615)) (node (lf 16577781943) (lf 7453232285785140805654) (lf 16577781943) (lf 16577781943))) (node (node (lf 1279039888305635348) (lf 9150395792063801491480) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 105015911276715) (lf 15034171488) (lf 105015911276715) (lf 105015911276715)) (node (lf 2023647) (lf 828747002958528520) (lf 2023647) (lf 2023647)) (node (lf 3293467) (lf 8191264180520473935898) (lf 3293467) (lf 3293467)))) (node (node (node (lf 13490135177) (lf 3514795) (lf 936842187961401386) (lf 13490135177)) (node (lf 11476983971) (lf 9150539909450900865052) (lf 11476983971) (lf 11476983971)) (node (lf 125907571875973) (lf 111060070252556) (lf 125907571875973) (lf 125907571875973)) (node (lf 9445746397716005126304) (lf 7231817308207136849932) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 7674638256168252833928) (lf 119857237516316) (lf 8781650087062056714310) (lf 7674638256168252833928)) (node (lf 11879686315) (lf 136351522422836) (lf 11879686315) (lf 11879686315)) (node (lf 129207314800843) (lf 107763280150566) (lf 129207314800843) (lf 129207314800843)) (node (lf 132507192090855) (lf 7453232284685629177876) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 18143619768329) (lf 126458468032614) (lf 18143619768329) (lf 18143619768329)) (node (lf 20669964308) (lf 1117012567778066504) (lf 20669964308) (lf 20669964308)) (node (lf 101553901350691461298487312) (lf 114362497499206) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 17249018049) (lf 891813891356016662) (lf 17249018049) (lf 17249018049))) (node (node (lf 990878240020267148) (lf 8412616101106624823320) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115691405487) (lf 15705309280) (lf 106115691405487) (lf 106115691405487)) (node (lf 2040009) (lf 6494001586253917896712) (lf 2040009) (lf 2040009)) (node (lf 3244331) (lf 828759099197227040) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1204359) (lf 3162431) (lf 7674737335355692335136) (lf 1204359)) (node (lf 12819095703) (lf 1053965468308340760) (lf 12819095703) (lf 12819095703)) (node (lf 106115691323553) (lf 16443113520) (lf 106115691323553) (lf 106115691323553)) (node (lf 990912328639266970) (lf 909828288926007304) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 774704907479523460) (lf 3424633) (lf 891820490707484740) (lf 774704907479523460)) (node (lf 56628540203047) (lf 136349911810076) (lf 56628540203047) (lf 56628540203047)) (node (lf 12027736546106338197510) (lf 134700107366420) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 61029942616135) (lf 891813890684928012) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 46732801187861) (lf 1026920779659116598) (lf 46732801187861) (lf 46732801187861)) (node (lf 11745452199) (lf 15705260218) (lf 11745452199) (lf 11745452199)) (node (lf 112713566560397) (lf 1103486374122078256) (lf 112713566560397) (lf 112713566560397)) (node (lf 141303419363537) (lf 7674737328758622568468) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 12416458905) (lf 15436144742) (lf 12416458905) (lf 12416458905)) (node (lf 100617327796375) (lf 123158993305676) (lf 100617327796375) (lf 100617327796375)) (node (lf 8855446076609906933904) (lf 7231754255613330292744) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3326217) (lf 936831192845123606) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1122437) (lf 3260743) (lf 936849888703545382) (lf 1122437)) (node (lf 88521357631641) (lf 136349643374616) (lf 88521357631641) (lf 88521357631641)) (node (lf 13356277955) (lf 134702523547656) (lf 13356277955) (lf 13356277955)) (node (lf 15101321435) (lf 7453376393276635529224) (lf 15101321435) (lf 15101321435))) (node (node (lf 1302663) (lf 702645113813434392) (lf 130854232637544) (lf 1302663)) (node (lf 11879637129) (lf 8486367063997741006900) (lf 11879637129) (lf 11879637129)) (node (lf 57729259986953) (lf 96767358402586) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129454243941) (lf 909804097522712588) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 117110136348821) (lf 12885426187) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879702701) (lf 112163071557696) (lf 11879702701) (lf 11879702701)) (node (lf 6375989323) (lf 13557497930) (lf 6375989323) (lf 6375989323)) (node (lf 1859795) (lf 6272613643467817746454) (lf 1859795) (lf 1859795))) (node (node (lf 120409073868947) (lf 1053928084912439320) (lf 120409073868947) (lf 120409073868947)) (node (lf 12416639129) (lf 1053967671358160980) (lf 12416639129) (lf 12416639129)) (node (lf 186922681532436) (lf 8191020976244990836744) (lf 186922681532436) (lf 186922681532436)) (node (lf 3227927) (lf 7674638252865355120666) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1630343) (lf 3424597) (lf 101166479114282) (lf 1630343)) (node (lf 7084274890716363292816) (lf 9150449837458353291292) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 97926681079912863791333380) (lf 84671790792716) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 17248821471) (lf 666609717644263436) (lf 17248821471) (lf 17248821471))) (node (node (lf 5436088337) (lf 1080947482513244184) (lf 909834883848290372) (lf 5436088337)) (node (lf 129205167055019) (lf 14631206964) (lf 129205167055019) (lf 129205167055019)) (node (lf 936859236700815496) (lf 108862389141536) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 131407411765419) (lf 6125039689778361270292) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 100615582834835) (lf 1026932874287022156) (lf 100615582834835) (lf 100615582834835)) (node (lf 12550840499) (lf 126456722931776) (lf 12550840499) (lf 12550840499)) (node (lf 1712209) (lf 1103490773510832196) (lf 1712209) (lf 1712209)) (node (lf 25233924200) (lf 7231889371298733047830) (lf 25233924200) (lf 25233924200))) (node (node (lf 88521223397525) (lf 1080966175351767064) (lf 88521223397525) (lf 88521223397525)) (node (lf 104466155454634) (lf 15436824678) (lf 104466155454634) (lf 104466155454634)) (node (lf 2023575) (lf 693629116385280008) (lf 2023575) (lf 2023575)) (node (lf 3178785) (lf 6272640670563140157472) (lf 3178785) (lf 3178785)))) (node (node (node (lf 352267) (lf 3457381) (lf 101166881767472) (lf 352267)) (node (lf 15235113123) (lf 8412724189696705167388) (lf 15235113123) (lf 15235113123)) (node (lf 125908377182341) (lf 1103464382010146836) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369789603) (lf 6493974566855176880140) (lf 15369789603) (lf 15369789603))) (node (node (lf 1812127763) (lf 1035913685262712860) (lf 8781650089261079969866) (lf 1812127763)) (node (lf 96768634470540) (lf 8486403093894271664182) (lf 96768634470540) (lf 96768634470540)) (node (lf 1053962173398221003) (lf 1103496269055787046) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 132507192058031) (lf 828759098391920660) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1261025489527668744) (lf 1785991) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 12148170901) (lf 8486529204579442917448) (lf 12148170901) (lf 12148170901)) (node (lf 132505178595533) (lf 1103496271471706186) (lf 132505178595533) (lf 132505178595533)) (node (lf 1157561459784024256) (lf 101165136936982) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 2214846487) (lf 7822338305145354944536) (lf 2214846487) (lf 2214846487)) (node (lf 105015911309487) (lf 8855473108646722584676) (lf 105015911309487) (lf 105015911309487)) (node (lf 16711950549) (lf 7305658325498614562824) (lf 16711950549) (lf 16711950549)) (node (lf 3440941) (lf 8781442900588476366880) (lf 3440941) (lf 3440941)))))) (node (node (node (node (node (lf 548869) (lf 3260721) (lf 936849888300892192) (lf 548869)) (node (lf 6375596059) (lf 8412670144302153367576) (lf 6375596059) (lf 6375596059)) (node (lf 864796144299262110) (lf 131956697071716) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1117015867118911640) (lf 7305676339897124077576) (lf 1117015867118911640) (lf 1117015867118911640))) (node (node (lf 81000833945388945089052676) (lf 3309929) (lf 882802290967740464) (lf 81000833945388945089052676)) (node (lf 15369412771) (lf 123155772080156) (lf 15369412771) (lf 15369412771)) (node (lf 8412670172895966150788) (lf 134702523645972) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15772442787) (lf 8191075021639542636556) (lf 15772442787) (lf 15772442787))) (node (node (lf 10403111059) (lf 900818890580885556) (lf 10403111059) (lf 10403111059)) (node (lf 7449485359) (lf 9150666024534118629430) (lf 7449485359) (lf 7449485359)) (node (lf 44535388921869) (lf 130853024677926) (lf 44535388921869) (lf 44535388921869)) (node (lf 8855513644349823500462) (lf 882806691967041556) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 101715631349911) (lf 1117015861950873696) (lf 101715631349911) (lf 101715631349911)) (node (lf 170428463505446) (lf 9150620998433449492552) (lf 170428463505446) (lf 170428463505446)) (node (lf 114912724066449) (lf 134704133898320) (lf 114912724066449) (lf 114912724066449)) (node (lf 3252619) (lf 7453367393773962166294) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597603) (lf 3326271) (lf 909815092638990368) (lf 1597603)) (node (lf 53330676293663) (lf 1053967667331629080) (lf 53330676293663) (lf 53330676293663)) (node (lf 141300197695649) (lf 1103458883646619656) (lf 141300197695649) (lf 141300197695649)) (node (lf 14832853149) (lf 7231979435594699227144) (lf 14832853149) (lf 14832853149))) (node (node (lf 139275) (lf 3187075) (lf 1071964475802632260) (lf 139275)) (node (lf 12282290339) (lf 105564659515436) (lf 12282290339) (lf 12282290339)) (node (lf 15503794375) (lf 134702523662358) (lf 15503794375) (lf 15503794375)) (node (lf 131407143526567) (lf 7453340366678639755276) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 117108257235091) (lf 109963646132296) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040583343) (lf 1035953271103864932) (lf 16040583343) (lf 16040583343)) (node (lf 990906280989769924) (lf 111062486171696) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 140753663541424) (lf 8191264177221939052564) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 1270031589472165898) (lf 1117024658043895920) (lf 1270031589472165898) (lf 1270031589472165898)) (node (lf 9076653869361651925158) (lf 8855473095452583051340) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14295916691) (lf 630578721601978376) (lf 14295916691) (lf 14295916691)) (node (lf 3162383) (lf 7231844337501482516506) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1220741) (lf 3162443) (lf 882796793409601574) (lf 1220741)) (node (lf 123708011454623) (lf 1053941279320604700) (lf 123708011454623) (lf 123708011454623)) (node (lf 14161600707) (lf 108860778528776) (lf 14161600707) (lf 14161600707)) (node (lf 14967070879) (lf 7674755336560062316552) (lf 14967070879) (lf 14967070879))) (node (node (lf 1695919) (lf 900803497418096664) (lf 7674737351848366751806) (lf 1695919)) (node (lf 101166882275464) (lf 8855337974269622157364) (lf 101166882275464) (lf 101166882275464)) (node (lf 12101532530700077023240) (lf 111061009776666) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 66527500755017) (lf 6272568606372032331796) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 7822230218758660702340) (lf 1008916276754251848) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12953460909) (lf 128657491755072) (lf 12953460909) (lf 12953460909)) (node (lf 14027448523) (lf 1507432) (lf 14027448523) (lf 14027448523)) (node (lf 2007269) (lf 7453205264187376533526) (lf 2007269) (lf 2007269))) (node (node (lf 981886983952621714) (lf 9150359763266782461976) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12416622745) (lf 9150621005030519259220) (lf 12416622745) (lf 12416622745)) (node (lf 14832803989) (lf 7231799291609604079624) (lf 14832803989) (lf 14832803989)) (node (lf 3424537) (lf 7305793443383040573466) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9740205143286557491204) (lf 3244383) (lf 7453376411968333201450) (lf 9740205143286557491204)) (node (lf 8265006124671490523280) (lf 8486421093999130017820) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 125907840311491) (lf 134702523580428) (lf 125907840311491) (lf 125907840311491)) (node (lf 15101305041) (lf 7231799293808627335180) (lf 15101305041) (lf 15101305041))) (node (node (lf 14026940557) (lf 810733698323546123) (lf 8191264204709729747014) (lf 14026940557)) (node (lf 1053944578930204834) (lf 125356405981236) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 120410416455883) (lf 134700912672800) (lf 120410416455883) (lf 120410416455883)) (node (lf 129207784521898) (lf 7305631310497920057364) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 10671546515) (lf 128657088634964) (lf 10671546515) (lf 10671546515)) (node (lf 12282388627) (lf 136352327729216) (lf 12282388627) (lf 12282388627)) (node (lf 53331750395977) (lf 1103503967650562116) (lf 53331750395977) (lf 53331750395977)) (node (lf 1153058410315284664) (lf 7231916392896497319958) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 88521223348365) (lf 1053947876122034200) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564735) (lf 16644784248) (lf 1564735) (lf 1564735)) (node (lf 1843413) (lf 7231844327605877866504) (lf 1843413) (lf 1843413)) (node (lf 3211559) (lf 7453232291282698944544) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 548883) (lf 3424565) (lf 7453340377673756033056) (lf 548883)) (node (lf 10805829787) (lf 9150539907251877609496) (lf 10805829787) (lf 10805829787)) (node (lf 35738356162593) (lf 131956831289446) (lf 35738356162593) (lf 35738356162593)) (node (lf 122610245066955) (lf 7231916385199915925512) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 95118293082253) (lf 3285391) (lf 8781541988576371720240) (lf 95118293082253)) (node (lf 1482885) (lf 125354795368476) (lf 1482885) (lf 1482885)) (node (lf 56629748359235) (lf 1103490770289606676) (lf 56629748359235) (lf 56629748359235)) (node (lf 23891607653) (lf 747674510937079820) (lf 23891607653) (lf 23891607653))) (node (node (lf 14161240211) (lf 1026919680147488820) (lf 14161240211) (lf 14161240211)) (node (lf 4228243495) (lf 13423296584) (lf 4228243495) (lf 4228243495)) (node (lf 12248998395249496195084) (lf 1103490771766001706) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1974385) (lf 999900282278887444) (lf 1974385) (lf 1974385))) (node (node (lf 12416393367) (lf 1080989263955099748) (lf 12416393367) (lf 12416393367)) (node (lf 101717107957911) (lf 9150666034429723279432) (lf 101717107957911) (lf 101717107957911)) (node (lf 132506252353737) (lf 134706147213416) (lf 132506252353737) (lf 132506252353737)) (node (lf 3514795) (lf 7674737329858134196246) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1409359877) (lf 3506497) (lf 7010528451209908797478) (lf 1409359877)) (node (lf 53328528744465) (lf 8855473066865280729112) (lf 53328528744465) (lf 53328528744465)) (node (lf 1153027620231119008) (lf 82472499068936) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 14832804045) (lf 855758702970912776) (lf 14832804045) (lf 14832804045))) (node (node (lf 647199) (lf 83571943604235) (lf 108864000032838) (lf 647199)) (node (lf 15503646887) (lf 125355869110316) (lf 15503646887) (lf 15503646887)) (node (lf 8486430125394151096454) (lf 111060741341206) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407143297191) (lf 882782499758440460) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 86321931657349) (lf 1523719) (lf 86321931657349) (lf 86321931657349)) (node (lf 35737416605713) (lf 1080990366889279590) (lf 35737416605713) (lf 35737416605713)) (node (lf 990906280989720716) (lf 1103512762401538096) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2023669) (lf 999880488116797460) (lf 2023669) (lf 2023669))) (node (node (lf 120407194837147) (lf 16643981323) (lf 120407194837147) (lf 120407194837147)) (node (lf 9076653868811560468630) (lf 9150666036628746534988) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14698569923) (lf 6124985639985762959368) (lf 14698569923) (lf 14698569923)) (node (lf 3293455) (lf 720660609754202138) (lf 3293455) (lf 3293455)))) (node (node (node (lf 73735) (lf 3391821) (lf 8781541983078813581350) (lf 73735)) (node (lf 106113677893777) (lf 128655343976476) (lf 106113677893777) (lf 106113677893777)) (node (lf 8338874188302428700867) (lf 114358336749576) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 193520556818512) (lf 936823496263729160) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 2214731789) (lf 954846689523597323) (lf 8191264200311683235902) (lf 2214731789)) (node (lf 1342097980676988938) (lf 112162266251316) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 14027399367) (lf 1103478676466827296) (lf 14027399367) (lf 14027399367)) (node (lf 66528037642313) (lf 7453160227091591118868) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 30238247673875) (lf 1080973870792310856) (lf 30238247673875) (lf 30238247673875)) (node (lf 132503030833297) (lf 1053965470992695360) (lf 132503030833297) (lf 132503030833297)) (node (lf 13893198023) (lf 1103490773108179006) (lf 13893198023) (lf 13893198023)) (node (lf 2040055) (lf 6494001593950499291158) (lf 2040055) (lf 2040055))) (node (node (lf 15944730714125) (lf 8412526029114077249560) (lf 15944730714125) (lf 15944730714125)) (node (lf 16711688377) (lf 9150666041026793046100) (lf 16711688377) (lf 16711688377)) (node (lf 1728711) (lf 8191029983444245594120) (lf 1728711) (lf 1728711)) (node (lf 3195163) (lf 891797395594592282) (lf 3195163) (lf 3195163)))) (node (node (node (lf 13490004101) (lf 3408225) (lf 7674755355251759988778) (lf 13490004101)) (node (lf 1400995) (lf 8486457122796149047324) (lf 1400995) (lf 1400995)) (node (lf 112713432342661) (lf 107761535320076) (lf 112713432342661) (lf 112713432342661)) (node (lf 15101206689) (lf 675616916899020812) (lf 15101206689) (lf 15101206689))) (node (node (lf 11879587985) (lf 918820090991050763) (lf 936857581124190278) (lf 11879587985)) (node (lf 164929965760554) (lf 15704948788) (lf 164929965760554) (lf 164929965760554)) (node (lf 129207314784459) (lf 12349390886) (lf 129207314784459) (lf 129207314784459)) (node (lf 13503521126143398363182) (lf 720657311219318804) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1253401) (lf 14227767307) (lf 1253401) (lf 1253401)) (node (lf 1482805) (lf 112163608428616) (lf 1482805) (lf 1482805)) (node (lf 53331750363153) (lf 1103512763743715396) (lf 53331750363153) (lf 53331750363153)) (node (lf 17181868252) (lf 792716004769005590) (lf 17181868252) (lf 17181868252))) (node (node (lf 720662262378037388) (lf 7527172385566955733016) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11732417495893667069982) (lf 8855473106447699329120) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1843401) (lf 8191075019440519381000) (lf 1843401) (lf 1843401)) (node (lf 3326247) (lf 7305676353091263610912) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204357) (lf 3359031) (lf 7674728328156437577760) (lf 1204357)) (node (lf 10671579287) (lf 14630977560) (lf 10671579287) (lf 10671579287)) (node (lf 106115691389105) (lf 136355548954736) (lf 106115691389105) (lf 106115691389105)) (node (lf 999920078253867210) (lf 855785093397463048) (lf 999920078253867210) (lf 999920078253867210))) (node (node (lf 112710479093893) (lf 3482023) (lf 891817192172601406) (lf 112710479093893)) (node (lf 15369412741) (lf 15704752156) (lf 15369412741) (lf 15369412741)) (node (lf 98531217785703672605851654) (lf 114359142055956) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15369789637) (lf 7453277316283856453644) (lf 15369789637) (lf 15369789637))) (node (node (lf 29139004497941) (lf 12080701492) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879702695) (lf 13691732044) (lf 11879702695) (lf 11879702695)) (node (lf 121510062301387) (lf 130853293113386) (lf 121510062301387) (lf 121510062301387)) (node (lf 62129454063665) (lf 7453367392674450538516) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10268876937) (lf 1080990363466727526) (lf 10268876937) (lf 10268876937)) (node (lf 135802102669463) (lf 9150539935839179931724) (lf 135802102669463) (lf 135802102669463)) (node (lf 8265082710607389065360) (lf 6124949611188743929864) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3227913) (lf 8191264178321450680342) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630683653) (lf 3162439) (lf 7453277330577507614758) (lf 4630683653)) (node (lf 87046200935750735069642768) (lf 15704719384) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 4765294659) (lf 1103473177297993736) (lf 4765294659) (lf 4765294659)) (node (lf 1576312652513787934) (lf 8191237149027105013768) (lf 1576312652513787934) (lf 1576312652513787934))) (node (node (lf 1302673) (lf 116557292929035) (lf 111063023288394) (lf 1302673)) (node (lf 1515687) (lf 1116994974249844788) (lf 1515687) (lf 1515687)) (node (lf 40136939708425) (lf 130851950936086) (lf 40136939708425) (lf 40136939708425)) (node (lf 1108012517094375590) (lf 8781541968785162420236) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 117110136316053) (lf 1035933476472012864) (lf 117110136316053) (lf 117110136316053)) (node (lf 11216124826914795126800) (lf 16107651184) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6376005711) (lf 13154844740) (lf 6376005711) (lf 6376005711)) (node (lf 2023651) (lf 7453178242589612261398) (lf 2023651) (lf 2023651))) (node (node (lf 102815008776339) (lf 8264843990133075312664) (lf 102815008776339) (lf 102815008776339)) (node (lf 12953526455) (lf 14631469140) (lf 12953526455) (lf 12953526455)) (node (lf 22817710100) (lf 7305577260705321746440) (lf 22817710100) (lf 22817710100)) (node (lf 3227925) (lf 765696606027989018) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1122439) (lf 3244369) (lf 7453277332776530870314) (lf 1122439)) (node (lf 123705863905425) (lf 8486367050803601473564) (lf 123705863905425) (lf 123705863905425)) (node (lf 55530505183301) (lf 81373255860236) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101321437) (lf 828743704692031500) (lf 15101321437) (lf 15101321437))) (node (node (lf 3288473609) (lf 1026904286984699928) (lf 8191246189211708604484) (lf 3288473609)) (node (lf 102815948431523) (lf 9150539922645040398388) (lf 102815948431523) (lf 102815948431523)) (node (lf 114912455598217) (lf 1103489671583268896) (lf 114912455598217) (lf 114912455598217)) (node (lf 13282196226605860028488) (lf 7231817312605183361044) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 10256632912558071889926) (lf 13422362635) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 132504104607889) (lf 8486529200181396406336) (lf 132504104607889) (lf 132504104607889)) (node (lf 16040714439) (lf 1103503967247908926) (lf 16040714439) (lf 16040714439)) (node (lf 2023607) (lf 7674593214670058078230) (lf 2023607) (lf 2023607))) (node (node (lf 1279039888305635340) (lf 98966247473176) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 105015911276699) (lf 1035953273251348580) (lf 105015911276699) (lf 105015911276699)) (node (lf 1826967) (lf 7305604282303086018568) (lf 1826967) (lf 1826967)) (node (lf 3391773) (lf 909811794104107034) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7379382255801213173892) (lf 3539297) (lf 882806693846089776) (lf 7379382255801213173892)) (node (lf 12013854883) (lf 116558702215196) (lf 12013854883) (lf 12013854883)) (node (lf 125908377247941) (lf 114358605185036) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504023779) (lf 7305604284502109274124) (lf 15504023779) (lf 15504023779))) (node (node (lf 1204243) (lf 119857236639755) (lf 1071965570348154950) (lf 1204243)) (node (lf 97318390292621) (lf 864793395250855990) (lf 97318390292621) (lf 97318390292621)) (node (lf 129207314768067) (lf 1103490771497566246) (lf 129207314768067) (lf 129207314768067)) (node (lf 132507192090831) (lf 747678908983590932) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 18143619751945) (lf 136354072682616) (lf 18143619751945) (lf 18143619751945)) (node (lf 20669964308) (lf 14631370824) (lf 20669964308) (lf 20669964308)) (node (lf 101553901350691461298454544) (lf 1103503967784779846) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 17248952545) (lf 909828289865531414) (lf 17248952545) (lf 17248952545))) (node (node (lf 990879889489035404) (lf 8855337958876459368472) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 106115691405471) (lf 9150666047623862812768) (lf 106115691405471) (lf 106115691405471)) (node (lf 1646745) (lf 828753600028393480) (lf 1646745) (lf 1646745)) (node (lf 3260715) (lf 7305703374689027883040) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1335431) (lf 3211583) (lf 891800694129475616) (lf 1335431)) (node (lf 14966579351) (lf 8855446045267516456984) (lf 14966579351) (lf 14966579351)) (node (lf 141300197744817) (lf 2007224) (lf 141300197744817) (lf 141300197744817)) (node (lf 999919527894007962) (lf 936849886690279432) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 918820095555379332) (lf 3449251) (lf 909834889216999492) (lf 918820095555379332)) (node (lf 10846928735012479320070) (lf 98967589650476) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13490512067) (lf 1103469879702585366) (lf 13490512067) (lf 13490512067)) (node (lf 61029942616103) (lf 909828289194442764) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 83417800140907063963435012) (lf 1035927978913873974) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819226795) (lf 1786042) (lf 12819226795) (lf 12819226795)) (node (lf 121509793849485) (lf 104465416306736) (lf 121509793849485) (lf 121509793849485)) (node (lf 141303419363505) (lf 8191246162823429537812) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 6789122479188201341064) (lf 15435874315) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 105015642742935) (lf 8486529206778466173004) (lf 105015642742935) (lf 105015642742935)) (node (lf 8855446076609772716176) (lf 7305541231908302716936) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3178765) (lf 8781587010278994346006) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221568645) (lf 3293511) (lf 101166210678822) (lf 13221568645)) (node (lf 106113677910173) (lf 7379508363183486566428) (lf 106113677910173) (lf 106113677910173)) (node (lf 13624713411) (lf 12349145096) (lf 13624713411) (lf 13624713411)) (node (lf 123710025195727) (lf 7674737322161552801800) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 1433735) (lf 702645106632753163) (lf 7305793463174249873470) (lf 1433735)) (node (lf 1515697) (lf 8855301945472603127860) (lf 1515697) (lf 1515697)) (node (lf 57729796874309) (lf 134702523695130) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500755045) (lf 936825695286984716) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 117110136283269) (lf 918844284206678088) (lf 117110136283269) (lf 117110136283269)) (node (lf 132503030849709) (lf 1053958873922830400) (lf 132503030849709) (lf 132503030849709)) (node (lf 7449731147) (lf 134704134553680) (lf 7449731147) (lf 7449731147)) (node (lf 1859763) (lf 6493974572352735019030) (lf 1859763) (lf 1859763))) (node (node (lf 837756402579759250) (lf 8855139800492854706200) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16711622839) (lf 8855464092651374805076) (lf 16711622839) (lf 16711622839)) (node (lf 14295916741) (lf 666607518621007880) (lf 14295916741) (lf 14295916741)) (node (lf 3277079) (lf 891813891624452122) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1122313) (lf 3473749) (lf 7305766430581369323562) (lf 1122313)) (node (lf 8264866511433774596240) (lf 105563585773596) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 112713432342723) (lf 87970325725196) (lf 112713432342723) (lf 112713432342723)) (node (lf 15101321377) (lf 5903633720499123699724) (lf 15101321377) (lf 15101321377))) (node (node (lf 5436219409) (lf 1116976279532273688) (lf 936856481612562500) (lf 5436219409)) (node (lf 129205167022243) (lf 123157382692916) (lf 129205167022243) (lf 129205167022243)) (node (lf 1663051) (lf 1103492970118201376) (lf 1663051) (lf 1663051)) (node (lf 129207851638955) (lf 6493974571253223391252) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 10268893331) (lf 13690830859) (lf 10268893331) (lf 10268893331)) (node (lf 12148170915) (lf 1117021363334217792) (lf 12148170915) (lf 12148170915)) (node (lf 44535523156041) (lf 108864805060676) (lf 44535523156041) (lf 44535523156041)) (node (lf 3080313) (lf 7305676347593705472022) (lf 3080313) (lf 3080313))) (node (node (lf 88521223397517) (lf 12483493912) (lf 88521223397517) (lf 88521223397517)) (node (lf 104466155454618) (lf 131957100593264) (lf 104466155454618) (lf 104466155454618)) (node (lf 14161600663) (lf 6125039683181291503624) (lf 14161600663) (lf 14161600663)) (node (lf 3211553) (lf 6494001599448057430048) (lf 3211553) (lf 3211553)))) (node (node (node (lf 614411) (lf 3506533) (lf 7305766433879904206896) (lf 614411)) (node (lf 1417379) (lf 8486511165991677591580) (lf 1417379) (lf 1417379)) (node (lf 8412670172896167502018) (lf 1103469879568367636) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15772475619) (lf 828750301761896460) (lf 15772475619) (lf 15772475619))) (node (node (lf 10134659219) (lf 128653330538524) (lf 999913473465630800) (lf 10134659219)) (node (lf 1433647) (lf 109963377180726) (lf 1433647) (lf 1433647)) (node (lf 1053962173263995074) (lf 114360350015526) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 131407411994831) (lf 7305703368091958116372) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 88520954929301) (lf 1785867) (lf 88520954929301) (lf 88520954929301)) (node (lf 12416622741) (lf 8855464086054305038408) (lf 12416622741) (lf 12416622741)) (node (lf 132505178595529) (lf 114362765934666) (lf 132505178595529) (lf 132505178595529)) (node (lf 3162371) (lf 1071957876451164182) (lf 3162371) (lf 3162371))) (node (node (lf 4228128799) (lf 8265060162915189489688) (lf 4228128799) (lf 4228128799)) (node (lf 105015911309471) (lf 9150621013826612281444) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101239449) (lf 7453232278088559411208) (lf 15101239449) (lf 15101239449)) (node (lf 3506477) (lf 855785095008075808) (lf 3506477) (lf 3506477)))))))
set_option maxRecDepth 524288 in
private def p37834 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c1437383e10e7a187c57c5297a0764a561c28f76a527229c3e6529181f205c40a9528f804a121a946c21101914a2e0ae8110a35746ac168528986421c32943c05305414a1606f853701654a0e02b92828f5b1eb405952838be617bc03b52818392068a93fc0f30a92032293ec0f324f7152c06452798682032293bc343019149d60b98060a4e720dc3c95271a35a20e2937c1c904b949b61de83a6a4d718d42f251b9a37202ca934c3092329499e41c884991522122930c31501910d3e1a780c8907702cc3d387ab114e22643c9883b24c21252932c39f0815498e02d831701914976102807b24b949860038064a4bf0e148cf525d81fa0e148f0525b85a200340d15259805a022292bd1ed0fe9474e06b85410d42474a2b9c8550ae549562c680c88f631ec405952538f7a493a928c0b30f4e229c3c98064a49f013c0ba8154a48702dc92151d3897a013c8e9524d8f4e02ca8cbd1970541492e2919249887a172424051a3a3461fd2923d1ed100949163c988a70f720552921c523013d49060ba80d5247f013c034523d82ea0354181919ea477013c8c75239809e00c42618062a46f103c19c51c98c9a15da8cfc04f239221ac3f6829f001a00148cf51c9809e1e6c3e091c8a37346e41515235809e05d40ac4823911e208a919d1c10fa148c643587f8a45f0c6c386522d818e1672914c20500f648a2915c0ff23ed21064148840a4530fac0d18825244f21ac3ea52258f5202ca911c31b0e4948869068414a43f47bc11a521da3da1e8a90dc0fd02a5486618c8406859701f41655217841e07da90ac88f0fed484e04292118ff221ac3d2520f81ca0bec8ed520d913a20b2505ca0b022e046c5384a0b941604744de520b831217923c7c78f10c148262cf8650913b227c44e47af8f5e02ca42dc8ab10b5481e15a83a6a40b162439552038432102a900c6bf222147fe071918ca3fb153406451fb8ab219228fcc0e10f1147de02c821d072205b28d5c0b323561fca8fac8a70fe147ce0ba8060a3e322643f451ef8fc247b644c8796a3bf014c8ef51e180a247828f5c0f123d319bc13251e7818a102a8f2c40b044217928f1c37122ff45fc3ae51e181661eac3c3c7870f7a056a8e2c7f3238a0cda8a1c03b2285477e01780608f4322a43d05191a3220cda8eec0e723b7010c04e51d980fa014c13591cd059a475e3f391bd91521fca8dcd1bd0fd11f9602991cc8f1300e404e47818fca1fb43c087890f2620fc8dc51d58f5602ca8e9c0b30f4e1eac3c087870f2620ec8dcd1b900c9474644c883aa39f1fb4435883ea39b09ac15051cb887612728e4c0610006054a8e3c085066a1e848e2c8a91005470e2a380c8a37f46fc05951bba37602ca8e0c8990f7946fe3de91bd91321eaa8ddc7ad2282054a404c789101146e60038496a31b079c8c651b7914e1ee28d3c051234d463e03080b3231e1e4a8dac88f0fa5466e8cd87e4a367080c0a951b186460eaa8d7c8a70fc946b645487ce906f229c41b51ab91521ea28d4c7d3111e212a8d3c0fd234b02cc3d591a38f0e1ef40aa51a181fe05b23dfc7bf111e1faa8cfc15300c246763dc919b914e1e4a3dac8a90f6946663c487eca32f1fb405987890f5d4656135829ea327041c0e35191816620048c7c8a70f4d4636020809c912b02dc3c6c0b9081510163c68894880710140618402a3171cb42a6870c903715b436791548f231e4440d518984ee09e43a151618c6645823c7c78f1145461e1158650a30b05941d55183812214ba8c0c6c70eb545fe44d880d915620328bdc74b22f51e2e44e878b105a10428bec0f104c545ee1ad8380a2f31d143b88766a2ef44ec014482f90e61e3c4178412915b08c42094817915a205a8bac22d0825203e40784130f1620b209bc74906ba04dc1c051738c4a1dba8b8c7d910bb227c42e47c98f1e1f228b7c3df07c20da4171516da2ce1d0a8b5c7d922d3227c407435786ae0d1406451678046009434451658c66024412881f2a2c709f419082e2a2c3093c04881f2a2bf1cc488b515d863e0b828adc31d05c5456631784770a4d455e31284ef0a4d45563ad91538c9e167e44e889f10e116562ca80bb0b3d1a663a38698a2a3005c0128480a29f09c413783e2a29b0f7c1f1826f22970c7c1714ba986fa040c0a0466b888a19aa5d3c54f088a14025d0cba1174e1af43648ba8974f2ebc35f8ba697432e8c5d086c3173d0006002800106060a8419b87e5114e20028a4c0b70176192240ec8a71039451e05d80c504bd451602e8753095d450e02b80e9032201da8a0c88f0f7d44fe10a8648a27b0304014513b84e209cc3a151398aa2140289bc19d0c0d44d60748211030a0972899c7250e5a0c6c898c559019144be315852aa25b03a4108818504bd44ae0ca860690cb229c432512981fe050a893c62b0a5d099e05a80bd04c5098613380b704c1449633191238a961672339c31b0e1519ae2a784f88cc319cc335876e8cb3198432c876ea243152c2ce80b70c91446e21f911aa23f152402e84cb087a12ba88ec2150cc6152c324511b8a2a44662a384f8852f0a5c1438028a22f18cc3b7511586420b92889c27505c144463ae868f221f226c43cc8ab10f14436315876ea217043c0e051098b4a169c014510786621c6a882c275063a0aca881c33105dd2e6e2b4856d1735) (ReplayFast.packedGroup 6 0x2dc92288a90f9e1fcc168919f001a4a02922c81f07d943460bb81cb21a208d267cc07d060a062c0348cf904d649140b7818702fe496c44c87f505a1496e3cb8e1d1e16494e06b91dea48b09ac108830500b205b400b802501ee042407f83e5156a3b6c922820d0bae3f52922cdd9005e035c135807d060a0164168921b84d6014c03e87f50fe6226445487850f2e1fa43d4801300ca4734059848f09621a6c29884af1f952ad607187cd0392027c12f825d0ef618ac3b7874b0e921cc464986e714162ad267cc18b00d237fc7d88cf92427061c81d4cf9840a0844071805902da03dc07f8ef519f2412601780d7009e084403e840d04ba09940e481a30fa222643cb80650bb619bc82484bb20a133e601780f7002e081406b804f19f2038c03e830507de07240d187d10f9e226445487970f52200c03280b3067212c4298870f0ac64a6c82843ef81c6027c12f83ef04b9062e0c582c320f5418603d80f701fe068c0e78f00831701a4246818b20c147ce050863303e1468e213876ea25b17bc132418b860a01f4135912d0316468c73c8fab05da476e16687f31152200c15051a384d60c141618e9f200a463606882ed039a1e22410c0f701fe1f3441081cd0396396a410ce85039e3ba23c4c07d05a21fe443587a50f9a000c04242a1860a0a820c5c82104d601f4182820505a21fe443587d5034e038413581c90f120bac0c587f31152200c18290050543036c207833483171fcc45488030fea22643f4803901c2014c1828059031601dc150918d01be036c811902709a21a8480d518d860a0cd419b840f204e1a8438b901b09a2408a89ac2cd0fe61fe4454886b10061e9419a8085081a49ba896c059030a08440b680f704d60c1489681c910421f3603e82050f9a068a896d135225a1dec161842ca1a301f43f187df111e22a43fb87cf24b5430690982ce87df1dec886406980d20fbc86047878f0e4342860c2c321311e1e35090c487df0fbc7dd903720ae3dac03d820501fa014c187826b070a1e1a1f7c48d07de4186161905a90430b0c7e043ef84d601f418282d10fea22643f48053060a0fbc8ca47ab840a014c1c2921a8aeb01448d1448d858640ea1f7c2c3252d01a61f7848d208642047e290611c563e04029830300f609ac06b820300d205bc0ba8173201e3c4c07191da80d303f410180d704d601ec1818053248a3c4c03485750f56403a2bac0e3231a0bac4104069a48a3c4c020820301ae09ac03d830300a607240f3900f0f7201a42ba80e7219a131486847b981fa080c3c988a70f72493a2bac0d700d212c42ba82cd0fe622a43d487df100602cc11b83370a62192c2b0870f0b3a43322bac0d700c200c4860806905d602842818523219a15d425d91f3219d491607e820315ef035c029924523bd1eae3d591d9059a1a6c3fa87f3113222a43cb87a91006018403480b3066e00c42488af68f5705d406b830300a60bac021809d014a039c28190cd0aea433c92988990f5602cc29a91f38ba6431242ac027004a0a648ac81488aeb4a1429b864d0f4e229c3ee885504760cc42ba51db83ce463422982eb219e0b343f988a90f52200c9428335219a103433782609043468c16647d380f62082246c3ef091a40dc8198dff1f623d5403e820501fa1f4c0d4519f80fa0b3c17591da8fa7035c027807d060a1f443e98899111e1e5c3fb82d1059e0014175919f23e63f9a8cfc04f23fe49d477a47bd81fa081403e83050352013c03e87d10fa6226444787bd0fee486c167817502e60bac7f391ff1de912361f78053061e123494b83851e6e3dac6e58f6100f6081413582d10fea1fe444c886b0f2e1f548cf529d80f607240f381a301f63b3a94dc66f0b39467e06b807b0352069c07b800301f607240308ecf02de2be6020837f028112361878053091a37647dd8fb31e6e035c03e826b041248f48ca919f1f561fa40b988991db61fd48ff82eb05991236187805300f61234102830f20ae3d84704923d01ae3fc48cf80e302de05cc77d81e715f2114e10a865f04bd0fbe1f78452a44f197c130478785a21e1c3fa448d84d60b443fa88990fd24652229d04321023f148308e2b1f023a9c029830300f609ac06b820301fa00b417682cd23b21fd43f987f90d362264454886b0f0a1e5c3d488030f4a004c03280b3066e0224229848d15ef158c86090c5223e43321f7d22707de3ec47dd8e791f66014c187807925390fbe913807b040a4a6c102807b061e0fbc82b8f6b04d603f4410c1a90f9b485416843ef861e014c10287cd081a4a7c07e83ef0f0e20823f6c5a90c3d1f3657c87cd07c22bda3e6c30f00a6081403d840f253e03f43f68e091d263fc406b919f005a08540b7865f04c209940e480f1034a41bc3e887cf0f9a226445488a70f2e1ea43cf80650166157c04352a38c924a862d4861c8fdb0c3c029820500f61fb294fc30f00a601ec7b08e6b253b465417691d7059d489e9138fb1070a3cda913c07b040a489c94dd03720663d54746830501fa0bb40d482cf242b48543e95227840a01ec029830f070a3dac6e58f611cd6035c135802d05da0b443fa87f30ff22264454886b0f2e1ea440187a500c201940598337066a02140448229096214c438785630a063d1c7ca80f10b31209643588248fdb46540d492270fd94a663b5842c95f3)) (q (ReplayFast.packedGroup 6 0xb448de881e891b0e0c2464ba98eae0e9a57ccba90fd522ae07d87cc875b0c2c3f343a5874a1cec1d648558546473c24b480383460c0c03483830fcf09ac246c7a9059f1f9c8de82d0834701a41c18fb1208640cc81b830b040a123474681a305da034416787f50fee46f491891ed2382208c40187a50f9e10342078fe72076064c1618dff005a21d404281c90f7a3d54108825d01e2414419b856900c91ef607e815a891b3ec4821820520660c2c81b8069070612346ff80d70f7a3d5402c8af91fce103c1f588ab103e3bd48de804101fe0b441678269001a0bac01492290392467c05280e710aa0dfc81d4af99f621ef47aa92131f621ef47aa8211040a33e457c81e71de92be67d882050f7a3d541088af919f3038c185825d233e10343fb8ba990460faa57ccfb101f6038c3de8f55040a0c2c0e49049245122ae0fd90d09153081c8d3485580362152453c053232d227e02991b891330c0c8e9478180aa1e023e6c30b0f99225e29b91c891270c1491b48918a8a18ea447c30f24b9222629e91ca910f07f4948488580ba49fa43ec1fd249d21ee0fe923c90eb01e492c487386124762032c04f00c90186027806080cf013c0334063809e018a14fc053053d022603c8088834b01ec0d241a980f606a224cc0550931125e02a8496810b01e4042449580aa125224ec0550939126e02a849a834f01ec0d342a580a60a92151c0530545056e028815a82ab01440aa415780a2055a0acc05102b1054e028815289c301fc270408780f2021a286c56b0a190b4603e82d089c701fc27142cf80fa0b3a40cc89f10311f1e44f87c690db227c43d484f9156213a3fdc8ab0ff51f5e45587d680272264009486b913222123dbc8990f6d211e453924c8eff229c3bf4833914e211a418c8331061205641988148f9720cc3e5486990ea21ca430c87510c1214e43a8852908b21d442247db90ea1f6a428c89710a1216644b887c905320a4449483590522222410c82910d91fe641488588fe721ac44847e390d6221a3eec88f10d11f5644787e28f0722a43c14785915220d2009c78500251e0e3c180128eff1dfc009449381aa013c24947cf840a0c2c1f547a980a649a23d3c0fd00a246ca3cbc1fb0f4d1e2602292428ecf011c5d445cb81e24492159c05b056512be02e84ae82db01640b6407780ae01da2afc7490b950e063a58380859b1d143b34239830248aa0c5c05b220902ce19391fc80d33544034818b047202cc7dd903720ae3a5c03d8205061e09ac16887f910d61f54830907b022a3fe40e681a6822b0164108818702d902ce182811501663ec473c8fb31f5601e4176826b23b502ce182807b040a0b3402980b31c1234447498ff101ae00b420781cd0fba471c77d82eb0926416c1bf816f008e03fc02c85db0ba217740a3913b0b920a64014867b089d124e90f80608167014c102807b060a016413587cf10420b440b687f50fe61fe405b80c5043e2264454886b0f2e1ea440187a50f12035c059855f09262be22afc0d700a601ec57c802d05da07340329259066e12c4281855f0e1e16648114af99d7615043f4c5db1d611e261828deb231a3682249c2ed0f110b3603d8305206637fc7f38e8d01ae073401682ed21810456689817f04220c1402c807d09263b6c7d88dd91cf200bc029826b01ae0bb416687f50fe61fe444c88a910d61e5c3f488030f4a494c8ca8335010a05bc08a83e902da009490d449380fa05fc108830500b208140d1826b05a21fd444c849302da05bc0c3925a89270c1403e826b05a21fcc45487a90fea22643f487970f0a014c102802501ee1f3457c80d701664734298869b19f2073c017801300ca124c25884af1d6133e634d85311cb600b40098065092612c42578f1a95f336e40e78da0834701f47468ef505da03ec0e782cf242a068a0bfc21100b205fc8d0423980d208e47dd903720ae01ec102830f04d60b443fc886b0faa41ec1f28ff90f4e3c040c087a71e0203fc03d8af90392069a3d3c07b01f6072c0d143e580b208440c3816d002e03dc08480ff07ca2ad211cc18b00d208e47d987a71c111fc634280288fbb035c0bb81cb243e477a3d3c20500f640cc18285db0bae419c83891d320e508e60c5806919f208e43d387cf1bb23eac3f88edb03023f023e7c26b00fa0c1402c820525020b443f988a9103e1f3c0c0924520091f3e102830524dd1e9e1828dff1f623f9c06b8205081e434477a8181207508e602c87cf00a649d46ec8fab0fe23b6c07f816d1f82087c7ea80c5016e03fc020840f03fe035c03e830515f207241bf8147250a02cc3d388a70fba200411c92370c9619343878fd30bd21672942c5410bb63f2a3f8c40f03fe035c135805300fa0c140bb91df0f261e5c45388990f4e1fc43f0880501660b3411d8235246e0bac2b281c923ba3f4a93ac26b00a601f41828059040a0b443f988a90f52207c940927501fe05b410f928501ae02cc94d840f204a15042ed901aa537081418283eca50b081418292451bd54a06182807d04d60b443f988a90f521fd444c87e90f2e1e14102805301f61f340e58deb01ae00bc05991cd00260194298869b086a123c25884af203549d6182807d04d60b443f988a9103e0814937cee9248b103c1f647cf80fa0c1402c8dff1f623f9c06b8205081e434477a80ff02da) (q (ReplayFast.packedGroup 6 0xbac050852324d23c5a7d8d19d254d22a620d876e8f73331c7d880e323a633ec03485750f7206640b791a71afe22a40a692aa915305bc065830100fa3b3c07e91970a6e22a28d3c3012466494a8cbcf27233e032c91f84bb0ba63c6a3dcc0cb2562010411c87b902ea32b47ca919705d6469c0f692491f0e00c47cc80cb060213149198064a4930dfc2e481470046041408182990d2e1d0c3b78393253d465e13591c50e2e3e623dcd2b1047201040659197254a4abc95980911f321ee4030923f006212c425d90dd249243a295ac43d09014ace17591a786fe469a952c239232e0bac0fd826b06023e541bf80fd25494ac60fd80cb00a60c0403e8d7f256205dc0ba8ecf0bb63c6c29a84bb10754ac66c192af81960c04262923f246749743c951d38fd23eaa7d8cfb119f60b0c8ce92331bb2474c0cc8edaa4673ec48ce8cfb0aea010c0cc9232a32f07ec06d826b00a60c0416591970fea3e54956d1c101fa21f2919c1fb01b605bc13580531afe465c175809d039209ac0fd830124663aec955c18f1d9d48ce13581fb060247ce07e9214a33b05bc67d826b06020b0c3f48dd91f56064c9198eda9f6333ec1618069254e3ec46628dd923a63b6c11c8f3702ea21ec1c1919d03da47cc7eb51d384d60c040bb92329f634a9c67d80690aea010c7d85197860201f416591c50fea46f48f692250ac648fa7d8c1fb04d60c048cb823923a636047cc80fd24b23ec28e9c23903f6036c1358053060201f495581751f2a131438b91c505d6028428185730a6214d429c85371f1a3e6c8e98f96a557472c175809d014218cc8f9c23901b60dfc8f9923f098a35f47ca887b0ede0e0c94f51f384d60c0493451979b0607ec06d822504d60c0403e91f302ee05d47678059232e176c45386a11e3547ce8e582eb23e60272953ccfb04d60c0416180690fd233146ec8fab042610641f78edb21023cdc0b99233a4d2494a913c6a110e515ce42385729fcf008c14c4e4982520a040144c9393ce0cc451945758fd233ec2ba80e101ce391c06d81fb04d6014c180807d235614dc29a8e490ba638f22bac06919f61fa464981fb05863f9c0b782391b9603f4020826b060215d41759259013915d613583010ae93f9e0348cfb0fd2324c16181fb0472372c07e8c4906020dfc7d881ed0ede3f9c94f4fb1808209ac04e919d05d60e0c7d8521b864e1c2a8e9c22100ba474a8e6c155246606928cbc5311e4a14dc29c8f271e5608848e94ebb81f64852649c26b0602324c1684ce18dce19e4343829899271fdc8da82c30f2e36e23f4cce11926473406b8cfb060201a48cb80f10fd205bc92e879300c2486c01681931d3d1fa606b826b06024a9c3f490b31d3e0bb401682cb238a1fd491891ed0f4a01942b488748fd31fa406b826b0602106411c925d0f3e1e4c75d82ed005a21d48e280650ad235fa75dc26b00a63ae4735820301fa01f416887f7237a46d491281a50a6e07249138eba8fd3035c135830124ba1e4c9558e5b1d7200bc0b980651cd612ec3f452ab8f261e7c06b82ed005a21d404291c500ca073c2b48f24a55301840168e9ea54f035c180925d0f26018491f802d1d72131475e525d84d6497290dc0d724a601840168e5aa32f324c8e680d719f609ac180806924364a9c0b781931d3e0bb40169196a54f084c06b826b060244d474f821304d6014c03e84190472099473582030cde197c75c8ebb0a6e46aa92bc4c50cde3ae28e5c0d704d60c0443982cb238a1fd436291caa437324c8e68cfb243605bc0ce9256a43733ec13591cd00d2084c89a8c9324363a7a89ac0d7060201f4176802d2269495e13583011d3e3c2c176925324ae0b2a90dc2130832099490d825ca54b49648d351dfa332477a7f3c3831fce1ea294fc41b0eca0f4a92cc1c9242b069490a82d0a33b0dfc021809f0ece052c1f1862f233a1dba649cce1239a33ec0349259192634f294dd13b05314a461c1928580ca4a068cd87a8992705bc07182130832099412e862d03ce42046498173195a493a93fd1ed00c949d62ab926f887a12ba92cd259033a34f292cd2591a793c5e06b925300c200c478b5259842609ac180841924b249a63c9925da3ea0b4292dc74b0e8a0f4a92cc0e304ba079c132862d24a6324e649924f8ce21dba926d0b70d4242a2840c391210149163308262a4871984132523d843a48de07f816ca457080c07e8154a43f163c396521b8c5a07d2909c5850e59471618091c5059547368e68c4aa4230c9c20351df8a821eba8edc02302120e0414c515f88da457c34c51d9995a1dba8e9c327019147361618d3c9d2f03f40fd8e970f3d472e8f6923ea39347b403051c783f6072c0178492a373039c29180a0a36710f424251a78082052c0a0809d014a008c073915905314686030919f8f2646dc43e519d8836100a8cbc2cb24ae01828cac08524220b2a2bac575059546368e08154a24b46740305105888611043a150d1840e211a3d3c061233a1e9a860c32708110fbe0c983eea10347dc084907b87c6100a830c06110071e4c0d1d1b702a901a603481a31006415c840826b06161232828c1cf1155200e4018d12a09303c42cb5043a382056a7f3c7eb2282056a7d8c2cb1eab1fd48f887a89deb197c33790710a6e41ba74bd29303490fbe02081e707dd3a363ab83ae99f3) (ReplayFast.packedGroup 6 0x1e2494b90988f13108c0c9826124b61982246d0cd0f563e52053c00d189633ec03480a701b2035405480ab091a3ba4811802f01f609ac92c8319204e3ec4247c4c3097a405480d87891109123606c80a90156032c2468f0b216602ac07d826b01524964109841d019619bc131448d883a084c6c1848f091a4852247c213083a3b3c8ef848d839240ca053c00d1896036406a8cfb04d6029c0558053091a3ba481180fb005e0b443fa91ed23e2004c21a80670fca12c4247869b2552406a246c00d1896036405380ab019633ec03492a7057e3c2c07d802f091942a6214876e891b09ac02982d10fea47b48f8801300ce1f9421a84b1091e1a6c95490a887cb09ac24683e4a553152425752a784d6433479280fb05a21f343fa81c923821eac7ca8eab21654a9674f80cf2009485607d826b24294a7e80280dd216541be109906ea5270b0470e52918f520e0c0bf4f55891a05fa689c3831ea9226616285559c5622ac6dc44d39b72072c6f5400d801a344a248c4d300ed003667d8069189600349468491057e4a42248c49120e6039410381fb015e07e418c83092462409402c929311323fe42aa90292046406c35184bb0f021f92919c7930a6e211a248d23309214a46184925d0f264aa2919c30924664a42949c059043a0322948c06100060c241359259241d00360068069251b0afc7e04491861209ac248527d808e03fc1bf8181028149269248e9e9d57084475552699cd64144767524b843e05b2755c423030e0972006c00d040a3542006ccfb18960c24135800d09230b44184807d00a61fd48de91ed23e24894030923f0fca14c4018802d0962124434d8eab24de3ac2006c069001a312a8cbc71f0edd00366a89197001949268288f0a9d77372c70e82391d7636e23dcc417047236e416887f7236a1e5c3dc8deaa47319e434c523183f6080c7a351f3861209ac03e80532355477e184826b040647ca8eccdd9058a3f02625c0690582312a8e9d2970f51472e16887f7236a069a8d3c7cd01f63c2a8cec7211f75465e0e4920ea32b01649465135840a07ec80751318e461dba849c0cd005a0182848c0c70b2d198e33182628f9f103421187cf070605fc94b50818c5e1dba006c00d0f26018400180050f990036185929323ea419400682d0a0e7084c838c41d20df0c6482b5065840a069282bc40708120d8c1f1503787ee03227fcc319044249f27f8c22111313eee38587090cfe1b9a7d9c43709293cae37b80c89e0315044534efb80961202059c21d00b202ca3efc237010e1e843ef4ef5a20a1212688c02d039a124a649c55924350e8e1d1839b0e8531d6181869f0e261bba44cc32722611fa633c86e68f6f1edc3d147a58cfe1ada2bac7a923be42a20d1c5db215103468f7823680d334f469381a300d233ec18180d101b61e947d98e7904d60bb416587f523da15d476d82391e6e0b0c6ec802d02ea01822bac0db03a200cc2ba47a58fd2344c181826b18ea00b43d247e98fd20b0c70447e991321fa41618da11b9600cc11c8db8913309ac18182c301fa07ec6d081cd24291fa613583030f4a0b0c6d047a581b607342bac2ed2329034667d8303034601a42ba8fb31cf23eac13582ed01a2084c16587f5246247b43d282c31bb200b4030806510ea47140b78569226a03c47e9457599f60c0c02981a300d201ec3f48e931fe203441618e090aea324c7b085d70bb641c48338207113241ca649c16f0832084c03d820302e63bec8f58e93005a10648378c93108e1e4c79580649927084c2988ef50a6e098483881e9254515d61618e09005a10640688d1100c21e543cd87a10f6a1f8c2ba8f610722061c11c81151df6008c00b80f7021604240e7811f010a0dbc17583d30eb21d3c14c90730e861a2c34b867920ca324c261870f0dad15d601683ef80c21e4c8db922a834701a416183ef206e3eec82b8e1321023fe42ba81a31e024242842c371101a20ac2084f018aea03540fd807b061209ac780926900c13c06073830904d6014c0158031210a148c05082eb059621cc3fa91bd0d3647b4912911f247e1244844457582ee05d478082391ed5068e06a81fb03463dac11c8f01005e15d20d1c0fd03461e4c91f84c5212542067dd90571b063dac10180fd061209ac20c821324b2038c819c19d04b93ec6919806695ef15242cb457581b20c24919806087df0b0c0348575206634447d98e0900a60c0c06b8af71df608e47b0820301fa0fbc7f881751f6241bc83982391ec2035c4018041247e48e425884bd20ca492c8334fb184723d847d9820300f63ec429a853720ce174c8384fb182ea211c3c9923f1e57131483943ef84260fba57bcfb315ee3fc40bb92530f264a4c3cb4af79f6603ec6c18f61040605cc57b4f178f26494a6c1c4190f73061c84041ed81ce07b4292809e8aeb331c3dc8fb101b633ec03485751b0608e478b816f02ea3e6411c804101ce3cac175809d014207b4291837f23b23e1c94f803109864a42795c26b06020b2c43991c50fea1a6c35086c523da3e34032911f00623e1a78bc23901ce32bc11c8f1706020104175809d039207ec13591f29e2f09ac18082cb23961fd49568f989b0707ec06d80e704d60c0403e8d8302ee05d47678059043a175c2ed8f271e36150445386a301663caa6c1c04301ce09ac1808d832396)))) (q (q (ReplayFast.packedGroup 6 0xfb682187f4875b0b146f54239819609ac0b7842304ba072444c418183da0c24135805300fa0034625866103023eac0bb81751f823b6c79b82390bae3f147ea81ff0bb63f2c2a091aa8303198462581ed0612014c03e800d02de01a424783ad03020fb43c380ff047208740b690b5200a0e0c2ed82010ae91e1e184826b00fa48c43c380c50f5e05d47cb8f990fa6229c34f87ce8fa715143e7ceab1f351ebe3c380c524620c24135807d204a409c75590290a8a1a7c4534787a4620c643c381751f2e47cc2a088851f191e1e18c830904d601f44428e5a87db175c110923107da05d43e991f287db0c6407991f3200a105c81385d32036150c350902910e61c8481d418180d200340f68c4b0cc20eb4247830900a601f489a83ed0f9e088c0c090cf0fee1ebc8cc87e50bb61e1a0c0c3ad091e1f3c1119135061209ac029818105a21fd48f885db0fce32bc2a2854121d532be873854321f91f9e39080c50ce61a6c94347cf82de1f9c3e747f78bb6150486247cfa26a09ac0298e8503021f3c0ba8f970a8a15047cd8f8d063622121f6c661226a01a400681ed18960eb4247826b00a6152c1f680c3043e3a140c08ee902ea17542e98f8d0a863e6c39087a58e161e9438447f18d0e1fc21f6c16f07da1f9e07f816d07060c243f343eda26a03cc184826b00a63a140c082d10fee208c3e7817507da10342e98f8d0a863e6c18d872106b23e6417592268fa7196c2a580f30c924a8c2e986251f1a166c2a187211f351f3e13583090fa63d1a1d6c3ad091e1f3c65782391a7932be9188caf02ea3ec48f94cafa0de47ca3e7c5d7246232bc8f943ad891e44d41d687cf043e354413580530302176c789cf130a6e15048724f13a1f214d487347cf891e0eb489a826b00a63a1411181811dd205d47ca85350f9d3c2e35286ab0e853ba6135830905a21fd48e08f4701fa0e140ad43ad82de3ba407f816d07060eb46a84ee9a26a0c2413580531d0a060477487d31f613ba61358e85226a014c0c08caf9dd205d46574ee9a04614d42e9901a9d0b403c0ba8f808f9f174c7c6448f861209ac3e78f0b202a3c4c83987cf061209ac0298ee905a21fd48f6919d0186087c79380fb02ee00bc82887cd204e3a140e4848f00c93c9e13580531e4e1f3a8ced1351dd2060429880f30f9e01648ce81770bae40940648545063640a28cec7cf0bae3c9e2ed8f269e27014c1358309202a3c2c3e78f1320e70c6482dc21d07221022789c7cf226a3ba40c0905b043e3c4c0bb906fa04614dc812505b8a621f3c02c905b02ee41448118e850a720394814831b0191416e3e785d71e254056785841720293c2e78581772009405620691351dd23f5e16887f710460fb2789cfd71e493ba67898177201d1f3e3e78f4702ee3b3a3e7c17302ea3ba2330c069251a01a462581ed001a19843e7906f00d200340f68c4b0cc21f3c15f901503f20844184826b0fa63dda80ac0ef02de09740e49015213140ee1758358a02b0c24135820523951f3e184826b083a1f3a780c6890e853af63a5876e8f9f108c3e790988cc31984819821120e219848198211202a3af4077830904d6014c0b79099040a060416885310fee46d455a903b1e02492255ac26b156a4922330cebd01de05bc21186610846416c135816f03f2084483980fb02e63e043e6866f03920982839c30904d61f4c767505b81de05bc8f44f279e263c9c78d82050a82060281dc0ef02de030c8f44ebda0e63af2819d0151eed3af615f826b2132492415f909901de05bc55a903301863af2819c16f057e426455a826b01de09740e491a6956b09ac18482d10fee208c102840d07d60f841c192951e1608440b680fb002e2ad280ac1731e153f5e29b8f269d7b0c24135805302de08140c082d10a621fd43fb91f1236a3af47808211042a3ec67ca85371f2d3c0612e80c900b24a7275ec3850f513aee07e81730f9a3c4a755c31923391556318876e89a737ac0fd8db909a605c475d855499f301dc2688cf89cb7409c80d90250d42081c7804cf9861209ac92682cf859e1f923e9c0fd0fa51f3e67c87ce99f70b040344cdf858a3762662c449088e1d0a3d5c21123d107b60f6903a8cc3084c8f441ed857e01a20c0c07d061646aa006c069001a029a055c2fb23fd029e15f905a801b003405480ab019633ec034826b1896035406c80cd014e33147d58fd31cf2060476d804123fe079c0f682eb0cc242a4165924504c21fd41098211032647c48e98fc4830300bc0c083190426221492e8fcb0f26019c25e8fd683033f140c08f371f8208446628423030e490a0c0c38501f21ea43df8152814f003462580cd01aa02ac0658cfb00d2029c74281810f563a9c66f8e9e8c731f7431c4cdf8426107411c81931cd609740e491de8f5709ac16887f5238247c43d592911cd5060672d80fb03023a9c017925d0f26019c74f8213083a3af492b848d833a09920c0c26b0f9a0b440e487f523821eac9348eab2491029e0068c4b01aa032c03480a7030212344eec2bf2009123620e821303ce065412e4181814e01040068c4b01b2035467d826b015601a4246900f19be408c0f682d10fea47b48e091f10f561f947a390050302483c0e487cd07c21dbc001872300ce27743629026891b09ac8ff81e705d60b2c3fa91c123e21ea41c1817f091a) (q (ReplayFast.packedGroup 6 0x215e18892868ae315c493f8856a68b00e40708076a68744f425753418aae12ba99fc0c501760624132533d8dfe19fc35852658646499299dc51d109b10fc27c47f389c21bbc3f9884ca673027488b80a0a66f083418983f08f7b080c3de533581c6077c04e53338b5611343a1533186120a92997c0490b92121a996c1e30295473631284e707d921ce10180fd039605c48e6433380fe09ac453928710e61fbc19988290ddd2b462a986d9089a13ea4e7c9cf148626e408d8a6c9487045c08e8a06939f273c521811915a14cae45e88cd023a2302472d32b11ca046c478532b8232045c48453298b424c9e3ab8742a64b1dec3b752dda5ba16e2991c81506e94c861da917aa63f16a430b91350bc94c7622b931b8d9a1a32408c81110b21a3a408c81106e94c661099290a62f0f3c97c531589de14b2989c6770d31439634c804b21c94c463b584e90a554c3e04d82fca61b118c23a8028a51f005c947530b808a0292867d0cf11014c264068374a60f129c35b5305a0ba3a8c176907ca60707a48545301822616da97fc77525fb1d3c1664d1183f6344297dc74d05994be63ba82cca5ef096421952f588b61a32979c8610b694bc6319852aa5df0d4c3964ed58dea1c9a72bcee11daa073472b52ed82364ba2975c11d25d30dcc973c81525cb22943af52e39e4e1942970c11706e54b7e2db92dd86e6205443152db8b46187296cc6770e851e461c4875f0f22229296bc2c108654b567d585b6a5a71e3c2db52d1808a028213dc27b04fa1d0a967c74304fa0f8a966c53f08761a8c24e52cb89f61404964c6251d4d4b1e03f853d108d4b1602092c381ca0bdc05052c184320f640df52bf81de4af610980c8a57703bc95cc21501914ade18a82f5256709bc17052b1807a01da5c2c6cd0d922e125bfc6c30d8e1afc5bf52af8d924ab634a910fa21e1d724aed2ad127e11644ae52ad88b611544a452ab8e324a9e20288a08aeb15d424a43ef82e60fba952c047028d4a7e35782b2a53b02e41325297840603f40d25295a43a02121f7c02d019a0fba949d1ad03514a4618f80c8a51b1b8c5d351a580a24692165c26b059549ee0258028a4d303a40cd8076a4bb1a043aa8742a4b3150c34e8496a37f1c5419c51358a9e44d20acc1fd237e0562200c21907b20c7c200525787b24572926cf270c9d492620383d720ad49162f385ef0901490e07280a0a46345a44165227885e48560f4876ea4070fcc1b183dca3ff18cc04d81f6a3e70c6420551e98ab219ca1e5c3cb0701477e43c868ea3b30d1c21951d382620e028e5c7750edd46d6314876e829704040df41458296005c0a251ab8fae21ba8d3c31f08114676073859aa26b111425744898ee21dba23fc47f0036122287ec0e7014143e6022851d21cb10fc24050cf902a0dc2866c8790d1942d62d1855ea133189404d9073836a07d2838c4770abd41be0b290518eae1792821c757075140ee3bc83530e4d40ce3bb876ea0531cf434c804b08821202812c75702ca0ea2811c2db07c5405633c86e0a01f094c21750058c4a13bc30b4fd58c4e3f160da86189f8319542cfc59f0ebd3ec623886989f572184451875e9f371de41a984329f030c7c2034f5591361d7a7a3c7470edd3cde3bc876e9e4f21bc792c85b0b6d3ba611886549db711443464ecf8276157a75dc67d0cf600a275cc5a30c2d3aae0da8ea78b5218621a7c33f069d3a663af920d08253a1612882410191396e19882f09c5704740ec4e1d8e621b826e5c2db0dc5360e0cc81f09a270b6c1ee4cfb84de0b8a657ccaf0fb114462b5851099f301ec03c8cdf845a075a657c89d0ebd312e2a58ab58b2603224eec31f07b2480a004c053107e47448cc91d500124a1a455c07f0a7e211a44cc0e301912096312861c8fef011404f47f589fa140421f91268cc703c433147e78f4220e23e9c0d9019a035c74c47cf892e1f3693980648f730854078927a8f5f46dc3cf47ab83a202123c4c03101ae1e1e26180648cc319fc37043eb904a0faa308c62d03ed15d6939806289a7188431581c1002e027a1f6c6450b52185a1f2c217020e06fa1d6c611221508e6086835d037d07b62e8861683031d0c89d80290cf60a62055c40f03fe124a054c209070a054a053c5a90c4218f430b4069837e070c0878616801b01a4053800d00d207b40c080cb0152035406c80cd13ba0eb41f28fc107ca08e40558e9e84730f940b79033042208e484c8ab523d10f960b7842307ca39e41f68edb02e61eac79b43e588460c2413583e507da134c7aa8e6a89a705bc07e866f04ca098410981c90f9a3a9a1f6c30904d647fc0f382eb0596344c3c443e584d605bc3d5816f0cde0994130821303923aec76788ab1f010eb675c90b31afa05bc21183ad1f2a05cc79281e704c219a492743ad9fa60c246c183e5219902a603491d9015206040f6800d00d20eb41f682bf1c3a060406581ed001a05bc01d8cf8891f19b43b743ed861209ac26982c509b6032c0b7807700724a921d6c0a9030201a494f83ad058a037472340a980d202a49494239842241c2054c1ed061209ac0348cdf01523d54034818103da0c24135800d0152084411c82c50f7102a60c080a9019607b4184826b001a05bc034842319f6372c07e83ed0426123a1f6c0fd061209ac715838507da0b42247d25904b9) (ReplayFast.packedGroup 6 0x4eae36386cd13194e8600e8015028e050c8aac74b222d211642288a2992322ac3c94995861e497a35ccc91132a15bc8aa86b909624d9406080b500b24e540cc86070e92171c9d584b72742437c9d8859ca7574d94303874900ba030405a805921de3e4c2ce93ad275e407a35cc05d09624d9402c84c3097a4ed49ca819921ae3e142ea8175269a1ae28aacc91132a15bc25893ab22aa130c9d993b4a76f09942908f36a76b4d9406080b500ba4e540cc8d5d21aa404c303859d0b8e4eb29d9c4c309624d9402e8059272a06647c2817511be1b1c46c51558962017487780c1016a16746bc80591f264d940cc86070b8e4eb480f817522aa237a9d5cc91132a15bc2589365018202d402c84b7097a4e849d58d6b21be06642ce85970c0e18bc9d8d3ad20324ebe0ba88e0a75b3cdc24653ab99222654258936527294ea68aa8998a7434e547c54c918ade12c406080b500b6324425b84bd27463cb477b8f190b3a165c28a85210e1e140c794853b08764e9c9d08f30a74f1c743b74947809a251c0fe918ea74b10ec29d869b2722127235cc8df0d9a235a35ac6b90e6e1ad2648c05d1921123605e80b509194e8e01080150e921d1c2428c8c932b01744ca8f09097a3c429d0c3110d461fca800cf7302ea40024cac4b126ca01744ca86070b924dd69ba939f898612dc8575375a13a12f48525059a1563ea625b90a0932b15bc25885ed1f5212f485c84b1018202d42cb859d097a12dc02d80570042005485284850a2a4e5c81f82c70d2e1c84370899521793ea602e90ab215a030405e8649018202d42cb859d00ba016c69c80570c4a212689882c68adf017402b88490ade386c73bc4c5215d311e82c82ed20f11ede0e887b6919323247d481cf1d0523260e881cb1ced15be62384c1109212c49b2805d00b215bc0b788c926ea4e547c2817520254dd69b280bd016a097c13281e9084e181c3a4876e919315bc62384c51092017402c88c902e63e4a464c849188e131402e8f208adf311c424856f26ea2324262805d00b23e4c790819d005e03e48d0901ea73700bc07c91a09193130426288490ace12c49b2805d11be23243b0889b10f21a349cd88d6a73b1684838c62f20e14e6e86c84770c0d4e5e3a9934ca71313bc3705375833223820acc385061e0562623c05d1092015c6234969813614ba424d3650ada21244d384b90ec2228c434889b10b612cc25d84b100ae388c9c18e39272a36fc4b485ed271125a6259856d0b6a25a2424c4bb097215842b384b126ca030405e805726ea388c9cb860702de21229cbc4b90976015c9b284b1096638e49ca8dbf26ea4e0c06080bd016a17b49cd877904ca4e5a9cdc057097212ec2598e390b8a4e66629876ea72f1e140b888498c9212e425d805726ca12c42598e39272a36fc9c18c5326ea02f405a88490f0a067412f860704ca18c48d1539583321724303484983fa03e443981551bba1eec3098849271e392a4cac6a313294e4e9048760a723499c270538f887613829c6c0bd003a445c0e0538b9136374e40683709b570e148dd4c2b80ae30aa6c8cd931b5a36440e68daa9b27364c6ca81cf1ba5364e0e881cb1b254e269b781710ca11ede04387b702414e069bc8e1aa6cb4dc449a93650bea17ac4aa80bd016a05bc132801d002a4e043c2938302e24e140a383c9270f017402b8e1b0972388a9c2c05d00ae36fc25c8db68f9f004400287cea707017402c80571ba212e46e4538180ba016426284bb1f2605d480f478580ba015c6f884b91bd1117622e87850f294dfe4a0811d11d54df63128ebca6f701749bd84bb09823c529bdc05d00ae36dc2598db4a6b7016402b935aa6f312ec260909ca6ef1e4c41b84948fcf1f9c04343bb8ea20eec97c537580ba015c9b990f3098a39029b9c4bb097239429b8c74f262d4dbe46a856d11b94db6867868e9b9f491c19b4935a6ca17d449a8dcea6b74cac9ad8db300b2015c9b5c1711b894d6e02c932b00ae3792995d32b02ea05dc765532b9dc245ce0b98f409bdf445c47e494b9b9a05c46dd4935818202f432485eb0baa1d149b58def0eca4db41e7917302de017402d8021002a12049b789352056407480b8fe926b61a844a0894b269a257249ac16f00ba01640ba932b12694dbe02e80571bda393c71f8e35096a24d29b6c0c1016a45cc2cb536b817a17540b780b504ca0f3c6f7536982e63de26e7c5eb1b9d3bb60ba90089b9f17d49b2874f1b9e37be0b780c1017a02d416692f90ee209942ce934e9b9f17d49b2816f00ae1d1406080b5003a00543b2936b1bde39346e78597222e050a6f7c3cf02de007400a8eed26ce37ba776c05d00b23e847c88f4b097a24d26f7c17302ea3bb26e7c05900ae373c9b48deea6d705bc05e80b5079e09929b4c1711b794d9e1e48146a6cb17e447053638c4e06d40f84ec582364d624a3c05d00b601640ba81771d8a3b343508ed2926b251c463823112694d861c29010a6bf03e48d2535d82ea05dc768535ba02e130c815535986e645a4438532b9f1e12f47ce48e591ca4caa9abc6270edd4d561b183aea6a7017402c80571eea386c0ba9002a6a3016c02c835b07554d3e02c80571ef2387c0ba9006a69b017402d934b8cee1ada9a4c799107a12ec24a800700c5229e18188a68f031e04943534786c60f7a93fc62703ed))) (q (ReplayFast.packedGroup 6 0x8b43ab88bd027a0f4a781c5fd098613040c993549dff05d4068c0d100c13bde00e80150b8e050c31686069cbb24c472e45fd832624c402e85fd12fb435426290d88bfb01744988193213a3c5402c8f851aba12c406080b50bfa165c2ce897d02ea39dc809497d80ba43640cc8d5d12fa237c3b28dafa74225c62e3876e8bfb01744988193213a3c540cc80591f0a007400a866f202605d44b8897d11be17f49b3497d8d8e1b3446c931311ad25c6498819300ba43620c9c971097a12dc498897d096e24c40c9866f1b5e05d466c41939b5e05bc25e84bb096e24c425880591cba3c640c981751f15064e72680bd016a3bdc80b81932346099277bce4d018202d42ce90191cef064c9d64e5d80ba4dd26d7c93100ba4dd449884b7097a36bc0cc8f189b5f1ae449884b7097612f44be820b0a8236bc86f88af00ba016c02690472766421c39086b520b2438a6d7c931096e12ec25e80c1016a12c46d7859d21bd36be2f885e711be3cbc466497d80b23e2a4b8c4bb096e3594498c4b1018202d4010801512fa24c424085c912e212ec25e89471e5925c602b84b10042005424085c9018202d49c28dbb128f49142cb493192621ae44be84b1130239dc4a3862b1b5e12f42478f2c928f39dc35c897d12e212c46d784bd128d36e6212876e928f36bc28185411302030405a805b00b23cb477b8ed30a421454291859d1e52397403f843b005a03349c8849d259a3cc43908f030606251c9d68eee9b5f015c281854100b601346dd8daf0a2a36e421d93991b7d39de4be8057097612e46df497d80ba015c73b89311e3a49346db493192e21ae431a84b10042007400a85c9033212049a381430ed625f475589309de7017402c8ecd8e7a1cdc2f24e77896239dc3338981091d39de258805d12e2260435c8635018202d402c859d0b2e148428a8e771d9a3c6c105853d1de616fc30b85ed00ba016476680571b6e4eb4773817511a13bce02e80c1016a165c73b85231cb201e429089810ede017402c8ecd00b63bcc02b8db7018202d42ce804d0eca1c8c3038eff02de4eca73bc199272a1d949a349718962260406080b500b6015c4b88e77091e2126424859ca7331a849c888889cef015c73b9399277a387a9ccce770976015c61f4e7780ae017470d8e77215525c625886b900ba008400a876b0b8a120431585210c4a4f1c9e28f0921564e640ca89710c9a400a9e3c057004200542e284810ed61894290862b1c3e36cc9cc819512e219346f253c58962008400a85c50902148425d93bca7871d049dfc73b0bc91e3e3c785b4a77308b432a4193817a02d40f4819304bd4ed605f80bd0ef610229d9c0d70606211c8d28793000601829d7cd73098235723f2c3090fc94ea64ca904ca74f082492f53a5870610229ccc021002a4ea28bfc62b0901416635188d89c6b45fc1b94981804200543a4874709091ae635c89810962017402b8021002a416471a865b0cda388472081991ca212d49d78e36a68f17249d04e35a0b21ae44c08057274a38d472889810d7241649d28e350cae19749a34e4d803a00543a58e4ca68f015c9cc4e4d8e92051a4aec1b5268d25664ae895908ae258a71ac4b100ae008400a84b9096a38d47268e1f0b92120432e93b2a74b25f482c805700ba1ae431e8e40a0b31ae44c093a50bce12dc26184c108a2017482c865b21e5416602e801d002a4e9c82c53a58d72260402e93a50cb64ed40cc93b921564ef625e90b8a773017425d8e76a76b260435c93a50cba195c2f3801d002a3af40a353b383324e829d7c5c927534e8424053a580ba007400a93a521ae42b42e493a783320dfc0a353a5896212ec25e90ff0cce19b42f390e1004200547a38484a747388c25a8e189e5f3cbc3b0535580ba43ba615c75726a91ae635c89889303017402b8c2b1b6e260478e924d898a3c82797c89b10b616f24c0cc2b0d72260278fc62f1b7b16842af498180ba3c7c790865b26ca261c36386cd130130ae35c84b1018202d402d8c2b097612dc25e93a31e5a3c6477b8f2f0cb616742cb85030a2a148479493a513061a8c9d38f309303260c9cb89808f8f1e3c3ad46b980ae192c2b786b926ca1f1c6dd93a900ae016c6d78dbd00ba36dc2588021002a17b42ea8dbf096a1a846da8485269a49329d4c4b1018202d42cb850300ae181c317939d0b42157c28a8db900ae016c6d7805d1b6e36fc9d286a1275626623e3c64b26ca1ae42b784b1018202d402e805b00ae4ea43e38e3f188a386c2ce81990c0e171c79b93af27721ad446c8937846224da9d7c05700ba030432580b5096238fc2ce81990c0e171c02d805d00ae37f472193b90d3e39129d4c6b90ade12c49b280c1016a1f1c9d993af277a4efc2ce93c1276a1a8c9d453c18dd6017402d869d0d6a2364118903b126d4efe2b786b927664ebc9de84b126ca016c02b8e010d464e549dd93a8a77b12c49b280c1016a015c9df859d272a4ef29dfc4b126ca015c9ca86070b8e38ec9dc93bd9c9e4eee25a8e349c77394c25a8e3aa7731d249d353b580b6015c70153a98dd64d942b7805d00b61ad49d453af8d72015c9d753b38d72015c0cc93af9c4612c402b86b90ade016c6fb8021002a12d43508e190b9212149cb924da49a25923e3c0570ca621c444e87c702fa4ebc9d8c75f11bd4ebe0cc81951bc9) (q (ReplayFast.packedGroup 6 0x17402c8f92845f08bc08f800900b201747c780f902ee208606a802f23411f7e07c919e859708bc08f800902ee035405a805d00b200540e481d103961f7c7c78eb31f9a07f404e82eb241e007402c805d1f1e016c825908b114e494c92f8793218e47d496082cb20d11f7e08f805d00b213147c9811f098a017402d904d0012072408f84c50fbe074402e88211d6922ae8cf925290f718942954821845e047c004920f03fa007405e81bf098a05dc06a805d114e21ec45588210a6643a243dc8a7016a005404f80bd003a070431281fd098205dc06a805d0a3a184c9d7908321ae1dbc43d864d0a6e497c1c18821217e4ed445c48ab80fa01fc83383d924be4312453c05d003a0c0c187830920fe4b0482a482183fa05dc06a802f009a463a3efc1cb00ba3f3a3dbc1fd1dfd158e0e5929689a707f406a8efe845f08bc0fe805900ba08047c88cab023e002432c805900ba05dc06a802f0962030405a85970a063e4c2618f8500c2148c3ca8e690f420faa117c11f001205dc06a802f0962030405e80b500ba007411785970b3a140c2b184d30f6e1f7c31986250a42070446488210986229c3d183eb1d69229e0bb80d5005e4722410c05d00b23aa47c28fc71d2e0faa3efc50302ee0354017805d009a1dbc898871d0fbe130c03087930f2a1e841f58e951d6e3aa4181851511563ac23efc177005e3ad484683eb243a494a3dbc1130962017402c87470eda26046558d5d18e207dc07c81d10f6e116447d44d3818202d4258859d0b2e017429185190a4a134c3c1cd5d098635e2269c17701aa00bc02e804d0ede44c438e84d306221e0c26190d3192201823c1c31102ee035402e804d21d242344558f168ac7030405a84b10b2e047c02e800900b6158c7458523208a130c826456380b2017402d8f5301f2030405a85970a0600bc1f587a3238221f2269d0db098643da117c11f001205dc06a802f09a608ba247c667091d134e8e487e0845f192c08f800902ee035411b80bd0392007402e8009045e23240e0862103a20174638848e845f072c0e480bd016a007400a809f0c56146411780a7038108be02e8cc3091d047e02e80570012386c1178de9023e134c71f866700ae0174622848e89a7192c02b805d00b237240fe80f902e205548e087e10f86208462280bd016a037411b81c903a2072c6cf8dd709a61dbc32e8e410a6e18da08fc05700ba01646e480091c3608bc6f481fd01f205c40aa91c10fc21f0440487bb0962047c71f80dd0ade08dc0e481d10ac6367a2b7c64d0add158e06e805700ba01646e481fd01f205c40aa87c11012450402d8dfd016a013400a809d05d61f7c703878305ee15b42b18e1111720c0c3d647df80ae017402c8dc903fa03e40b881550f7646f402d8dfd0f6b0c24165411f80ae01746f480c1016a165c2ce870f023e1ed401980371b3e148c71847b58a061e8402b805d00b2372407c805b1bfa01341f58d9f0a4638c428c87831c7a381c21c87228f0702d400a809d05d6016c02e80571bfa0bdc708830301b60cda1f5c1d107d5047e28187b50f42015c02e80591b9237a40b880f900b637f408980bf009a005400f81c923fe1ae46cf85230a3238c471e80370872047c391836f1c0e0b8c91c82988e4701f413587828d7300cc1f5c0cf010d08be02e805700b2372407c822f091a103402b805d00b2372420c8e290412016c6fe84231c220c0c1c2815b07d61f02117c05d00ae01646e4867101f21ae4316805700ba08ba35cc19d00b6017402b8dfd00b2372405e80b5003a114c12e825f1c82108c20c866f041638447148e3f0606037c1c28537111e47846eb88b3185606fa2fec021002a18a48bf422f988a1dba0c9c1d10fbd002e34c873d0abd002625880c1016a017402b86b91262064c4628f2f0b2e167479885fd001236dc02b805d1cee37a4721819900b637f400587230e3a391434f822e8e4706646d7422f80ba016c35a8727130623643bc8936801706643918dae801317f425880c1016a167402e805b00b2015c2a0822f1b6a37ec6e38e39033239dc10586a11bce002470787210d6a38ec9e0898280131a8418180db001212740058011114d08be25885410bfa030405a85970b3a016c02c8057086e12d46df8dd1033239dc1058df11c0608bc38e8dae845f017402d80570d6a38ec02683110d46260c46c88bb093a474411791d4a02f3c7c3034f31832624c477bc05d00ae3bda797c93103263c82794c05d00ae379c6f684b31bd13c8602e8057189e3c847184c4f9e06313a790ce3f097e390a462c1931262017402b88c51def4e8c70d48c5832624c402e80570bfa231477b8e311c86015c02e84bf091e38fa78cc05d00b63c563a986b69def24c40c98ef7118b007400a86670c5218b4462819902853bde49881930bfa015c3b7866d1dee3c0e25c93ba92b312c44ac4ef79262064c2fe876f0cda015c627cc4f1cbb12cc71c48c580ae4dec6dd45fd80ae007400a874b0e9230a40cc8146832717f426181931e062314336866700ba35e43b748c59e0617f426181930962030405a805d0b3a231472e8d791e4239dc80f48c59e0612c42fe84c3032624c435c805d26ea017479080c1016a16742cb863500ba01640cc8f9302ea23143b285eb274123160cc88d51c9a017402c8ef70c0e3cdc2e088c50bca) (ReplayFast.packedGroup 6 0x15c66185030d7230d23f9c79f1066138235cc03301f2251a117c19d02de03e4258805b00ae1ae42fe8da11b2a365c03f853b0fe608bc6cc47f3887614ec2588cc30a06015c02d85fd1b2e32446d3870f0e421a846d483110fe51ae60ce816f01f2016c02b8e471c0237b429d843b03fa05543e18841093a1a847274037802612c40108015006e17b424041938dea1ad201bc4b1002600dc0448153033a05bc00480f900ae140c28e8821032637b40fe86b883270024019808902a606740b780d30f0a07f42b781929043022408f80571b4612e46d3422f860608ba2b1c613038100de28a8cc2802702240a9819d02de002407c811f0962030405a80571b3636bc2b1882103fa004c2cb85030a3200dc6ce86b983a224dc35c40378962030405a85970a32140c0fe80f900ae00dc25a8db50f420fac6d347ab8e661cbc2f2401382de067445a882101f2192c32d85ff0f5610dc01b801312b21d1c247401383fa015c2818519002602b42a081931b49004e02d8057009a21246fa80131b3121260fe80f900b6015c06d81931b2e21246d247ab83fa016c02b8dfb1c1e38dc18180db0a8246922b1c11f011236bc45a8d9b02a606740b7800901f2016c02b804d0ac61eac29d889f1bf6379c7078e27060607f406d8daa913f015c25a8df1096a015c70a84b501f2016c02b889f1bf20c14117489f81b607f407c8057009a0c0c8dd83851c5d1eae02b88b68ac7047c0448d9b02a606740b7800901f2016c02b804d003e227c6f58dff1c66384c0fe8437006e036c6da91ad0f421c8c70487ab24ae158c6ec47ab85d60be43d58da0845f07f4117489f823e054c0448daf116a366c0ce816f001212c406080b500ae227c4be85970a5a1dac3b686330c4a4e346c988f492fb199c33685ff0ede015c3a38c430a5a256244fc53b01f2016c02b889f0cb6123c6288c33186e30ec424c20b1091227e29d84b1018202d402b85970a4a227c6db81fd1b7a25f46e3c0db1c2936f602d80571c2a0c0c7014db780ae37c24bec53b2349227e05f80bd00b6015c25a897d1bf6379c707876f0d4207f406d830308364e9444f48b59b6e01fc02b88b50a3222de71984b51c9522d625880c1016a015c2cb88b50bfe123c45b8455188536de03c80571b3a12d46d34db58f7605526d7c0891e41366e15f8152992312c406080b50be616724becc53096a310a410c0571bce12d46f8408982a6067408f84b1096e12f44be8821011217f480c40899042047c25e8153033a016c7f58153057e20844be8153033a047c0048c910112033406b8e7c811312c46618503033a05bc07c80c1016a36bc9298793236e099c0448d9b1d0e1c3c32d859c9987030405a8021002a165c2ff84808113494c3ca87a1005e330c0444daf897a3fea6cdc4bd24a60c0c3cd8809066e3a24661c2eb01f2494c3c991b701521e543d084bd005e007c04382ed039e3ebc80892571fe53246410811f097a12dc0a9819d20312086004816f1041260e0fe80f9130647043f0823703a23aba615c0d50bfa44944c1c26721c117f64c085fc92fb047c0048153033a05bc41084bb097a40aa410c0f9104124d6434865490930c0c117c0db2349054e004811302a64d6c0b78057023e12c402c88491b8a329c25b84bb1ee608bc9b448498012054c0b98ef700ae054c0048173096205bc089935b187a2124117c0c1017a02d43378597276e16720a9c057045e054c424d3871c3d1e8e2ff825c82a7047c02b8153045e4e8a0a9c057045e016c61e84b1018202d449a852112fa2122009c03300f203e40fe83eb019e1e8c3cf91c10026211c14d815292fb24d4281800900ae08bc2588c3d0bfa366c01980591b8a03e43378de5128f07f41f58937a31a1e8a49ac4b1018202d40108015128d17f606080b50a46165c2cc87770bfa1dba117c11f0962030405a805d097612f411780cd01aa4dd485c8ea32016148c3378596845f00240178061023e12f425d84b1018202d402e879310664dd485c822f0cde165c2818515216e22ee29d938e845f08bc00480590f2646dc08f84bb200e3de43dbc1fd0f0703e40aa422f80ae00240898059033e12c44c087950f42047c25d802f018202d4247859711aa140c2918783045e18d449a915327611e0e7a083eb1cc908be0048793236e03e4117900904cf082c0aa422f8fbe002208fc05d023e1e0c9ba811f0012016402e87831eea05cc69c822f005e12c406080b5215e1314855866f0b2e167428185210a463a7406680610f2a1e8404381c91e6e099a3c1c4b10f062604004811f045e23643db48038416054a3dbc19d1176017402d87b702e603e445789370832123432f897d098a412c84590ed24a6082c401497d82e6017402d804d209a43bc84690f306060364929820b246524de3db805d00b624dc82690ef211a432418180d9274d24de02e805b098a412c84590c70606035c9d347b780ba01643db4783845e047c02e84b10f06236446249318c6236f247dc3310829236606080bd016a0674337825f0b2e167431993ac91771e0c45d48c592fa130426190ee9177108c24686690846493c2464783896201744c087829167130c6ae48ab84122652117c22f114f017466e47b79f1e13147c942cb81f222aa117c22f0ade047c26282cb0012035401787b7114d15be325856e914f))))) (q (q (q (ReplayFast.packedGroup 6 0x1dba584c11d1dfd09d6755859d07ca1dbc3988275263e2c2439086b2961309bc1748a4f86421c9a18ec4e71d56391430a86251c2639dc781831d15de2c245274eff845a19548d581d496131d5c5848eff0bee0f4a18ec3e51e2d09d613a831d05d13c5e26785e49e071d143b74eff823a08b47704efd899e1ad2709ceab068e384a77bc019002e0ba406181be9d5702e405b82e9004606fa74bc9850c4a14bc64d8b191d0f2bbc2288e86829304040a44e87949e39f608e92dc9cef083c1314c9b8c2a189427581bd05ae1dbc64d8e49851600a2719c04b0a5d326e3978e32930b139c27585190132024c64d89851646390616981bb0191326e64d8e411631391618f92c1043200740644e41837a0b5c71dc9670051326e5778c9b037a2cd264dc1491c6e06fc1078a4f023a326c64b864d190138de16981bb13460322719c05900ba179270ac3210e11384e218842d041e0f3412f457181b215c2708c28f1c91383e07f91da8fc3154c3f04e0981b24d22703c0df237d22e62ae88b89bff05dc8b9472380a61c8a6fdc4bd1e0537e610381a89beb189498a4def8e924ca25c2c6bf1709376618c92be9b7b1ddc90f4db782ee471a44bc0dd112d224e06d8892911301544444c918c4e32425bfc62316fd1dfe10d877e8ac7086c2b140378ce200da1f5c03307d525a631989689b6b08749324daf864a4a7a6d5c221218136a63138eaa8cc70854331488780a2221a43ac0cd10e936961ae83dc9b4704c499043ad84360eb26d0c6db22c5367618e9112985f30bc6ca80a09b37010c14c44fd89fa13ec2d18d99887e157a6cbc4fd09f6009c2258fc505cd365600c801b1b270b8c06384fa99871a8c3c04c91836a186a62ac1b5189f18643a083e2985f02e405d82e3004e13ea615c559064203225ffd16b06e52e1e2b5864e96ff06d444f4b7d8ffa45a41b84b2786c60e9a4cac73f0d6d261e0ba899493071c6c95387609303035c3c0497d8e820eaa4acc35d07bd1f3e2a983210dba1c1a3c0c7cf0f01251e2ac89378442192249ac26b266123d6023814891b31b243618b2691ab28a4501845b1419233636586c50d9e2ffa45cc4bb118922de1f182f5229922d635e86cb0d922e1a457cb8116fe2df23c7c02d0f1d227e2d1861890af086c0a548498d0600a2410c3e308151f8636e92ca8f6709d48ad478f819a4a540304785821e18540e3477f8aa2184c3244705820e47da381c68509da1b8235cc62d206517f63a986b0845f09b415941538e06031c38241219dfa0b046d9411f808a0272068c6bf2559004e35188568013016402b801302a6047c258800901a230b46e088d9045d034625884b70d7212f402c878f11b23d32004c0d100b2004c08f8009022612c41128121096e12ec25e86b90efe17f411d87851f3a016406080b500ba016c2ce876f0e3a39bc7ac8fa30d6a074435188fc8f0b01643c285211f1517f625884b7097a01643c785fd1f151e3e25e84bb0f0b01647ce477f896212f425d8059018202d42cb8f9c847718cc0fb412180ae004c02c8c2e81a3004c08f80090242034411d46b980b2260465440d1897a196c337805901a20b2c1008fa0859701647a640d1897a19bc02c8f4d097a12dc258805901a23e2c02c85fd1cdd03460bb80d5005e192c0e880d08477048402c8057002630b4247412180b2004c02b8121045f4e0c6e641218026016408f84bb1965004e08f822f096e12ec25e812121be004c0a984b10476236433787490e8a181a11dc013001208bc0b988af023e12f425b812101f2044c25880c1016a016c11d859d0b2e3c7c30393652032411c105854101aa0b2c8d2908706221c84871456f8c5e157a11dc009045e05cc08f84bd096e00bc09080f90962192c32d901901aa30ac4c1422f8242004c0048153023e12c402b822f02e208ec35c855d0cde30cc2b746b982423c822d9c1df013d15be2b784b51bcd08ee08984b1018202f405a823b0c0e16842af86310c5e097c2cb8f28847712c406080b500ae1d143b285eb26ca313c31a855d0b2e3bcc78c85b282b303e401780d520c1048609084b11302004c0a9811f0012030405a805b00ae08ec0ac81730ade1dfc2f586b90f0a377c6f686a113324eac23b85e70b2d1e162e284b11302016c02b88d91c021a844cc86cf132e179c9d646b982e612c402e805b0d6a1e1406080b500ae1ae401b8ded0e3a16723c2c17309621dfc2e289810edd1dfe4c080570042005424284810efe4e5c2d9477f8eca181c35cc66d0ce237b22d9c05b00ae15bc2d986a11c0223646ef45b392ca04646f7456f80ae393c46c8df082b305642f58159047604842288013119a17c446a85b5091b216c437865482b3004c22888df091a0564466448d802608ec09085e711aa4ec414dc935114508ee0048171045f004c47041598f1e1d7a0aac85b0b69048608f8057097612e462a408980ae30d201bc4270919004e08f800902a602240098037024212e402d80571c0617cc08f800902a602240098037024212e429a819d02de03e402685f90f0a07f406e856f02aa22e44c391c102b246943f0830304761e2c3b04121833a05bc07c84b100b6015c0268021002a08bc03c80331042391c7008ded0a7610ec0fe81d1019e1ae428184810b6604849af87b3236e1dfc14d8886904308bc258819d02de) (ReplayFast.packedGroup 6 0x24e61a9842c891b488c396433fa45e1cb20a4c149067e24e42468a96927318940da86190e824532246c33f0c4a24e42c489670eee12343a38f370392326c75385f30376097264dc0ef0e592c261b18a958eaa0eaa49cc33f0c4a12343a38f3716c22bbc0a4833f0c4a2a54919848d039224e43a38f3717ea08b408e81c9182a2e3475381a10bf2326c584814504c212fc777493988da1614297869923f21cfc49c805d0e8e11b429786990e7a1cdc02181809e07030c12e49b3823626ca246c48d1b522a5a6cad38b0ebd2d7e1aa80c88fb706d46ca448d867e2bbc31292eb091a2d7c7818c14891b1894601848d0b12259c11287da891b04749578377023a3d4c22c8b8d17ea484c116848ca55f1dc460a4b5f8ef21dc45af52a78ee24a7a3edc11d06ee4b7440984510fb614bc04081da90c7218c3e5817ca4ef0d5493b529f8ea20efc1664c55a19e1a4a19fc33f17992e2e02180a4867f0cfc6278b8b152d313e3138c5497172bbc6278fc709f6151c2a98b8b24bf1dc43925231856a1ca28edc75325b1472e16682bb0e4d471e2c787249b2b1864399876e867f0cfc5e64c4f95de04746018bad08b64b725d5c36307e60f7a523c755164d0cfe62781491b2a2eac19f8a471b52472a8ddc11325a9291e6d48a46989f05246278c151b2b1dc46ca84fb004e293e1718315149d36563b885471b27154c3924c4f82922eac19f81c923762bba5d5c023004a364a54ad2eb15dd0cfe6ca8fc709f609bc89e42958086027a0a4c149189e0a545d58e870c1a0f841f18363238e0cfc54a8408a38f02dc06284fb0036027c8e34bab97562f3274bd32311012eae0a48c4f152e2bbc5c5c11d25aa305219fc0b9018e0cfc27d82fd0036027a54ac779069a0bf4396828b01ce027a4d0c44d0d110a5691882d70292268414a8bcc93431dc49574295a4621d1c92982d70292313c57792a717562a5408e829524be268494f8b5e9343497c54a811d17e608b48ed848d86523a5a14ac74724a62fcc4d0876b0ef248cc5af8295045a2e2c22a8567091a16f2953c14924624a9c16b92afa4be0d248ed52a7829248c45778c4f254e2a5a14ad30d0d32113414a8028a54f1dac3bc874724a63a9c0d08b61023a32bc5fa529f869a476a92fd25f004a0bd492684faa52f3f1c27d52659e4e195292fc6770d320a5421f913d09f5494e3bb924f8c421dba926c5470aa61caa919c5b1037a1862918cbcd0292313c54b8c0302922bbc5d6845b1cf9487e2a384faa3c31afc3ae51db8e5a1c9c2a392889ea73d4c40951cb982a46ee3af91bb113547261b1925ca37f0f543a151bd888a153c27d51bb90b616dc2da811d1516116c5344c4f8c4e06d430c8c4f0e6616c422582d71e6e1dbc27d87770176031489e809503ea07cc0978264a34b0a148de41498292189462781bb234a18548dd805900ba02fc8df83dd20a210228e3c34905f946fe3128c4f00ba016430a93bea37705242738625189e06ec0de84eb237546f61a7802901320bf28ddc34f05fa026413f8028a34b1de41a682fd0a321cb250cc22d045228628d1c12b0051298e36486cd14c5468628085470a5d366601481411b31467e093928a93c7278c52a518d818a10228bfc22d13793b3e31784791d9d45ce1db83a4a2c718bc23591630202157a8b8c00912a945ae0048950a2c718bc235855f0c0605028adc1bd05ae168c317802908f2454e023855ea2272e4460786c1180d43b6011802505d2031c28050d78432101a86ac0250036051a83fc023038d161e2c380c88ee71d143b9876ea0c316ac0145059a4421d7a822c23d019140ae15786b4a02303c40f945bb8b763fce430887e9f8f113421f86989f8b0ea47d5c217020e07027d0c0f10b3932be657831c9f17203c1b94f8587ce3a627acd3330a013d4e43085ba9e631d3c3a14f2f823a046c4e14f29889600943a2874f0bca4ccc1b1816c829305245f14eab823a3aaa790c02906d63c5e2d687429dff17940af86069def16b40b490509d5708b474bc37324621052743c7450911259e3bb86748293259c0a44e419f5616f24b3c4eb0c4a026c6d48e4103ea18642d8826f008e259a720cda909d606cc137828b12cd38de3a291ca930b030c13241498c4a0524753496785d202fc01449398b0a11b426e414982922cd416b81bd09ce189427589a31c8200a42c580931c65244e10780c8829305245fa4275823604744db4149930a09d40a48b3491ff0024483414985ae06f4275814912ce39220a4c2d7037a052427384eb122623fc49c859d016a392249cc14909ce161c71b48ff8aba068427387790b1a390447f8b091271244e16b81bd09d6244c7244e7788b24aba0a4c149163205243128e870a5d278e11589e29c8b0c843944e3b9e1a3b843268f0e929b13640cf41498c4a14bc27581bd05ae052471d8e451c25052616b81bd0c4a14bc275814908da11ec46d802891d7002447548db801225320a4c6250a5e13ac70981bb05ae0f640de86250a5e11440d084eb08de052401488db1272244c64d88fe91b71144489805900ae39dc212842926b6067c46d4e77816a39dc21585f704bd39de1e688e525b9391623d8029128300244a04e3b88de38ea709c04b0909326e08e831d22e216f218ec22d03a909d664d8b1919363bdc74b814909ce189418e82750e5e)) (q (ReplayFast.packedGroup 6 0x1952a12c3a70756087420354238356048c11e81eea8431d5c2d683670e853a364a38649043e3a328c2c7572309507e04d92f0a83b05941d2506fa0de181aa0dc16b20a12ec65c885671761506608181050e85505e05d80c504c941161249044a82b084c20354138c6614b2a08c6270c2d503608081f2a06f16c430c4acb8c8605ac2f24ac79596159c56343f587ea40daa05c62d26490d2e047834b05f94faea078be2a7cb1d4c3594ae98d7e1b245745301836a18726cbc62d0ee50bc617885e710ed303605c80b708112ad62c08ab4976b4ac41634adb8d823032178c87705e21dec3168bb515b62f7e39a876e95b72b6c5f14bb590ee0bc4555c77b15552b6e0da93e527d51f6e1e08f9a85e35034178835d28222b6a178c2f1176a1f6c5f14bb590ee2d1e3bb8aab8c5a3af23edc1b50fb6502c1f18d97234d0bc6a088bdf282250345a38bb5155621dc31682f0968f50445a3489d8b564ccc22742f186621d7c44d889d26020bc23c5c78b0ebd5046a0788768b17116c2c5540d90ee50345f0940f8c7a36a2a06c5f110ed4fae43b877b04a618b48a583e303e64fac00c92c31b0610caa05c8770c5a06d48a58019276e0f8c3d9802727d636a431f84fb0306066430e87390755365e43b862d018a19046cb8c90995f06b4657530190b64c023edc8770eee06d43ed801f22951f6e31681b50fb60f7c1f191650c7e190494853e5836a0f7c1fa83f710ee06d48a59165003e0324273863f1921162e22c8b6c8af7162c2bd80c890ef21dc6ca93e4a45303ec91454098ef20d5c2195407814207caa02c7530e8621263408848a7931a0c9e45403836a0f7aa00c4650abd4ffe1db89398ef224e29fec1b51b52191c8d353fb85020a3c01453f988124fde19383230d6921de43b8c14a7eb0f347cd53c78eae4f1a9ecc5ab24b94d9e39f85fc95b7365456d52d3a5a61d829b2c3550b221ca2593c36326ce2c9a930c097047521de43b8be2a2c3046c1b94877a2c221da438c86d10e145869f985f90e9e1dd43a281b50c4e36a42d486350c8a191c30e92cf26ca0dac9ec916101920fd41f09261079e10b29ecc4fb003617ac9ec53f38e9e0f1497c53f186d6452a7f3c0471fcd4a763198e8690ef21dc5f1516f86624ef243bc745036a189c43b874f1b5216a4322861d259e13ec1ae836b00364edc2f585f9028d21de31381b50e8a1d3c6d485a90c8e18d4412936509d64b3c1b19391012e45bc43b929d03e54b3e967914a90ef04bc04b81f48f971f2c43b45878032008c0a345798af2161a96dc631036a4b6a9f7c1b527314fb616084dca7d7006401193d8a7d307c40f98041028d4f9e08d92dca4471a6426a9222a7cb2bbc5f1835d036a45329f1c0c50b2d4f86062859aa7bf16ac24f844ea7bb0f0c8e953db8b561d0a9ecc147276d4f5e9db804503e94f561e882cca7a74c3434c53d1856e1ada8d3c3e3234e0f7a6c1c19d1b050cbe197832b0f594f3e18a83dca2df10248b753cd8aa213ea9e5c753260d4f2615486b6a78f0ef48c253c5877240929e0c4a70bf94efe3aa9306a77b08c420a53bb90a2217a9dbc1f103ea038c0504d9987e636629dacb9d08aa2dea9d9c46d0d314ec600488c6a75f4e441ee4ac38ad615b456153ad8b3e193a9d5c6b70d620ab438453a7817a192477953a180ae017405a80c127414e9625086b4a74710bc15f8430a743166c26e5399a71e0f7c9cbc21303e14e561ef939186d20dac014538f83e207d40718264a3434684296538787ba36843a15385887e13ea9afc74706d219f43a15297856e0b326ccc757164d32be061822122dd326e164935e85e31ff44168411082a0f9c11283dd03ee0b2404082f0901f203c1b84bff823a0dca5d6c6cf13052dfe5ff81da8bff21742db446b82da17920a4c14917c50c761168650829305243a486231e6e0524311831d0eee168c30c81bb24662dfc6cc858912ce17fc64d825c863b0c742f58148863b052431187491e6e2bbc0a48b7f08d6188c2d18619034248cc5d68c150c46168c30c8b7f152e2fd45b081a1195e045c51b860306392eb694b843f08e211f446d8029050a30545fa8b61152e1d7c44d87d7175a337c55852979f8e13ec06093292709456e2a3929688d74e1c0a481330b46188c5bf861908d6139c275923322b62fd457786230b4618640d0831d96c230546018a97171a1b343b0889b0fae0c7408b85ed146d456e2d1862308d6236c23b915b2626157c2978041013a02e4072938d8e1a1ca29c3c1490c46168c30c813316fe14542af811303422fd45b08c15195e2a5a9c2c029270719f434c537b810607629bac7550d061d0a9b4c04101ca02729b3c7b307b9452e1f1914b07bd04ce3a4862f1e6d002e099800aa6bf0f9c1f053558e7e0f729a4d2090ebd46961b18dee83b3045c5ff81d899bf020c66f515b8376456c8d251638ea61d0a235c46b22c616142af80410a5d36669a484fb004e008400d85ff1b314d2605d85470f46259a9a3c4510226157a998c36307fa0f72994c6230b46012c8a953238e8a0d8c3a88742a6431de4977531f88120f72979d2f310fd460e31991829e5317e47944b6b88b611645b55315823616da96cc4590b694afe1128e98a55f116c8664a47855e291a0a4c14917c548be08c89d6a4470afc3964f5386aa1cb20a4c1491799) (q (ReplayFast.packedGroup 6 0x533e3a789ad122e25b43af889b101a00241b9811b11c225562fb8954a6a31d5c1d99350a99305cc0b88df0a827016c02c873f0e6e0eaa995c779069a1c9a980c75526a14b366e582db26a9381e1838e068f6f05c43db4f138c6a3c4a943c09b2825473e3139300a06f18849954e098c4e40da43ec6a3259a473c15145758fd61e640308005250d000e0ba8e090976450443e800f000615d2a60c5890dea13eaa5dc6b910ed527602491510285526601d8076a91b1a64141930ca8df0124240544186c20e02a1fc0f123f94f6e08b92e8867f0cfc3924f19817202ec384418181860314384400b85220a34a608181052618cc141800b08ee370c34c873d0abe04ac8b880288017002c3034effa26a4aa429341ab82d20eaa0afc3a9056e0eba005c1810c66057c23b800a82bf45c4149828327b61a6439e873f0cf651049ed86990cf61cfc39e82831e32060414980290246057c34c8633052606ac083867b0e6e1cf4989943f0a4e15f49548efea88300a409181b302bd3bfe3248efe82bb05741d5543f974e44e42f254258e82410aa11c4ad0df617f2a08c3430dfa1ca29edc18105260a0c2338029024618cc9ed85b10366209487c81f4a7b73c645f1538da856510278cc1810cf23c649c1c4770d313c660c08f19050619e434c847b28c643e428a84e9242e45c4a3a9423019241141aa94baa42f0d0c37c87289e3321dc0c086790d3211dc30381810cf21a6423d8467050645c49c88029024606c42d6815e83030a340c040e181c202826e1c67b08d21a624eec627282106069c18181262611a44ee949d0cee0a4c1418dc328b63c640144dc393ba060498993830b9216fc2348293050619dc3188747276e4f6c0869162830353240c048db82ee05c46e14181850627743a393830c62509446d82932212485c34c855f0e7e1cdc0958180a42f485c9c189dd0e8e18c479b9425052617242f6949903ee4e3405c94cea84b18c433c869908d211f4141946f22e200a42e4943ea42f27741a98343242e5094a4694c98bce4e0aa12c699056a0afca12548da9924e0c234847d291a04ac46d82830051534615d83aea9971cfc39b83a8a91b11f41aa83530c6217b4a675217a706179c1418293270618c48b892170d321cf433d91a30abd485e1a982bf05820a4c4ee834306aa4e0ca6586310b9245c4050948d282e485aa67c0a1276e07dca66c20f04c9532e2f69382a9930d0c1aa938313ba19e434c847d25a20a0ca37946309ea45c431894750192172481b81b3042a07baa4cc0a121fa5262a56d1ad0f2952360f7947f297d4e0ea4682930d3219ec4ee947b270645c4a568be2a98f1ab43a154c584a61842a61c199032e0b1aa60c7770c5a3d1aa5fcdb313bd52f62f983d2a97319dc15792c305264ad2a5bc221080d485e064921703e952364ee869721ca518c59a5411a82218741f6821b0191514e2a38596a5871d5435b49dd8e8e1ae443b86790d320a4c14189dd0c6211a479b91712722514a4eec7470d7221dc33c90e505262774814869923721b9c961872d0ed64c04a5b49dd8e8e1ae443b867921ca1b9c80a83210dee1a641498481004251448a889dd29721dbca46871d297a52cca5893b7035a0f6c13280e926d6062c1e982c6a97b41140f981ad019252ee03880f4a973189ca5bcbe72747365456e49dda2a21de41a9942d049e4e8c9fa83f313ba52c40f754538c624424a298028a84b1cfc39b9424930b02e44c254b5841e071aa59c1f703e60404952538da82e41249c654b18092051aa57c367038d52b6a2d8028a957084c0f742e9a56e0ba405c80c70642165c39454a98bb23312a53c02903624e52a52c5ab089d057e0af8110a9474f8c32453db838e02f4014536b8eae4f6a995c63d1d4d36ce9958de526d636caa50caed0d8e2b22a4fc4690b4a157aa39c6f50dc551bea31946f28da09bca394f178ea63c5aa4ec6790dea1b8ca4dcd9d27c941fe83f82e0a93350c439454978c921dfca4ac22107bd3bfe33e8efea92750ac9935037836640da993c5a9264d524618a831b0dc5523e33c86f5256e1b8aa46c6790e8e1dbc38f948ba1ca4052a44c31505c14f8e05b93e2a90f50c4393548580961a62a41c26f05cd52061ae8380a8ff085ca3ec10702d951ee33c90e528c551e610c81c6a8ef0d749ee5475887e00a2a39c0c705c151c63788829104d51be33c86e30dce1bdca36cfc709f13c4e29e8f12a8d70c7c1745469889613e2914c30b2451519e193870ca74f06ac0f8821102213bfe39b873d1dfe4e9aa32c1c703e1518e33c90150dce09bca1e4ba986b62ea2a30c35b264d517e2758526a74f44f49d38028a8bb4aa49a08728a8b7189c2d881b328ae51669e6861ca8af189ca08861909f606cc89e5455835e1862a29c12b036204440f881892731514637a9014a85b1cb4a168726a89f1d54a158742a89b0c5c359544b805e018aa24c43d2871511e173943d20294dce05c80b7080d43fe879937321fd511625c84c51c35510e2e685d5227551063ab8f16a87f06cc9db543d8dce1be4170543b825200a2a1cc35f06c200a2a15c365285546e602291b8a86f0e3c3a15433a866067c0b181c6a86b17742e88742a867057c0cf5431817202ec386542f8b525042a16c54d0b2d50ae1b38028a853152c2cb433386220ccaa13c2310ace) (ReplayFast.packedGroup 6 0x1b7424e853b1c8d1eee3b887250e5a1bdc246917116bd195e2eb85d3034e195c25e84b91b99195e2eb85d3034e195c25d8dd081bb45c43b887250e5a174c0d386570976037471783551fe103762e981a70cae12ec71191710ee21c9437b848d0e5a174c0d392bb0cae12ec6f880dd0a6a0d5415d91331c06086c4478ddc8caf1dc439682bf2171087e2e981a7043e37ec29990df096e393a299c4bb1cb9087e3b8872d0ba6069c162821f217212cc852421f896a12e485041a7a2e21dc439286f7091a1cb45af81a721de14cc72180d90ee21cb40fc821f044208547c990c9203e05d485782bb275114ce0d387710e5a0b1485741a78ee21cb40d385f901d601dc162803f213a12fc85541a7a2e21dc439286f7091a1cb495d89871c7e37a425f8e31034e17c406e8649128e087c10d8e291b92375c15a80fd1bfa54f41c285330f7a38f43dd933b235a367c0e69064834f1dc43968725091a1bdc71f9171257637a40d3865704360d548994657a54213bc56885eb03f7439423f41a781ba171432b851b056a38f46fe85332a7a189c312860b1bae07ec025920f0902367c21a81cd09c646a40d3553d8c92251c10f821b1c5237244478dd6930f45c43b887250dee123439692bb0e8a2314262901d01aa1dbc2e28657056a412ca9e8649128e07e410f90c7130e3e3aa9ec0d50c4e189430591511f9a07ec025920f1d6600b40e681a70fa247b4030816f02ee050c78e451b8a361824a9e558d804e1212ac5c5a122c5562615782c6ab0f020c62b55858ef63af2ac1c02d0dae39d441a879cab03020c289557f9ffe05d47b84f0582e63c12abec4bd11893966247872c988f311c74e48c99192396294bc6770e9a4a5c35b557b8cee3c524cac73b132949c62e484849bf30abc35b873f074d222644492711bf155e689a92a90a5555de013802506d936c601285af104a36c430b5575805206f49ca557389ce18fc30b4ae398a62b8c6c35571864e1b8aab7c5532435487690e8874aaab1d143a4874b15e255545e7556d81d24ac2574c4bb09822ba2983c7310e5e4c1aab5c7690e59557e35f8a2e95d3557c6bc4ae3897635e2570cae915c21b0c571556981b2035c6945263a4c61acaab3c0f902ad55960da8baaa19f433c34a520d8a32039c2a38598a3c30b6c9015175a2ea48348f0555f9ad6012caaf4d2f86220c0c69747f7a4e6019a3f3c5230fed034e06982e50a0e1f9aab1c25927e955863c18cb4aabf1d1c3a491b2aabb1d1c3a2874917822f3c3658b7094eb1b0c5144a4b94ea046c5254bc797822f3c35e8bc6aab71b8c59a55598e8a1d1c6044bc58d861b245dd4bbf977e1afc5e24f538ed216447a955578b221cb2aaac11b1471554e37e8726aaa31d541d7554f8bca17a49a0503fa07e3df41c2909aa92b0f0449c43ad87b60eb49c3538d8ba61ad22aac7490aa9112e225860f0a01215e42b861684f709ec1715307855e4c1a81cc0e904bd3d2e9c68028992313bc64847d384365252186c6250c2d07ae3a381ea840f1f4c01692508407080c0fd82071e950c261868309060240e28cfc5a306c606f48cf4a898d922a22070c7490c461dba01cc03901c151ce02190fc8ac70b6c1f083dd0e7e04342b186e69f4f1564aa14fa58cfe51ca739cfa71f4a39caaa6c519008243f2aa5c101020a1862aa4c6310abd551e37a86609f6f0c84a1f4fa783a239ca76cc30f05453a0603e807b1f6d330e3a993c92a1a00a222ec543198510e601884390a12117473ac0cd00c9073e73a81cf03963a0273ace7503a23e9a72cce591dce073476c4e739cfe072c7394fa5839e3e92aa2c1d1039e3ebaaa1c3270e1155060118140aa7f09ec170406984320f64034553d8aa22132a9dc443090554e63508780aa6f0c3c4235531816e03142cc53858a8e4e12a71c0172a6136c610d81be91b7538c46d8db0aa6b012c01484692a2d54ce34b9516aa630094241552f804e00941b6910494ff0c0419c4a5794fe26ec1188a56aa5b03a41088264aa574e3c10881f0aa5300ec0a3552781d20992a92d52516aa27b41158a5eaa4b5494543822914455496118822d1385548e2778824aa43035c6e78064aa3f0c94117551d84964fd2a8dd50d28564612a8cc89b2613046c984551780960a62a8ac6fb0d65544e1e492fcaa2350e401481250701543e35a84d1058d543634084ab0d6d542e3649110aa1304f48bd55078e7a186430e844d279954163138e8690c7218c2de55038d3250f428a947aaa0343248468eb522ba0bb483554ff8cfe1aca926d24d0dee1b82a7ec24307f610aaa7dc4f70c2d53e61d8917aa9ef1de421854f5809651d28cec519233953ce02c9395020e00a2a78c6a30d3e42ba4c0c303130153be1ef8735222d53b616e82d310ed53ae10780f1238553a610781be83d707ac3b754e783be083c0df801d11314946027925085cb14ec21d849484fb0b94170827d0dc1061e108818704bd5396210876e8f5f0fac3d788869c2b1b7470a54e382ee05d476454e18cf21b8a44fc623113d537e06b8064a2bf457c9d054dd80ba016c35a54db8cfe372aa6cc1b529af1d041ef53ef877a0e92776c0df0829255600489549c433dec7768e20a3df189c9f742358dba13ea031c0d5046a47bc03154d5896e437aa67d4cf241317a48b85181a4124602a69c2252691)))) (q (q (ReplayFast.packedGroup 6 0x23363a594390e8522be45788cd15b61b343638bfc95b72334602868b119a2b6a887d31b0d9a443aa57c02705c20b9c1908702a9571a1c965548d832e127271ecba71c7a3e92886c777221952263bb91b4a8ab012c91c5437a91a0a4c75d4f2b8ef20d34396456f8df23caa23cc4790add50a63b5852ea70b011ca7c43b586b60ed481252b9894e40aa903c68109561ac28c2c35b076a46121d8c35b0762481c2164ad5887e1402539c02500360502524ca730232046c5244a7394e6045c56a51a98aa24ae254cca99022e2bc2705ce0b020246a4705804727095096a129050a70b382c3bf83a50202016ca1282a70052111482851a98ef6403ca1b81c09c1746a41d28e0b041e4e1281cc20f207146a68d49385a70a410a8d4d4290776532c062820f085e1da43bc9421235207141b19042a3531dac1d2805b284a47f499d855f0c0e46a4821849f0cd6025ca1554298ef650a4a1bc20f085d50a6807877b03820d9c1d4842f085a1cbc33490a8a753086c0e3538586c652ba807c77b201d4d8680a953b0dc14d660799122a66b1de475e441b85b61b9a1c9c39308361022965c4ef0dcd4af604e80b901ce455c17152bb805244242329548a4f71dac293852d24b3039c04e522f8e7e1cdc1d348478a6e08344234ed980864cd2443c32725791efe0b781451b6512461c288870f7e3b6201dc03b092147f63b581f6a38b0864a554b8586361c841ac48b58a3243f400d921e915f22bc5c288b5171d46a68ce84dd0c0d46560a9870b0aa61b9a001c0d50005447628c80a2a1bf025ca5344e989d2198283dc60b03814026027883a9fff196c80b94289fdb14542cc439d8976376a13bc277073a0aca7d7d1af106e004c00892589f27063c0b685d10bba50da797c5990c561672771c201258d0b3e13582ce8fdf03cc3f7429fa9be001414f4ec3870a0a7a3d6c7ad1d4f1f7431d4e73a3a20b9272ec50109f6189430c46a78d4e531a72bc7370dc139562a986d925951fbe18d91fc80cf1fbc8d788410f26125c0038066831306248f54e478e42167271ec67f0dba1aca716c0ef2329382e15e842a866714fc19941ff83fe0c144234e0180fa0c2c8ea4dfda20a49ea6edc0d900c9112e2a8844a9baf1a8c2a191d123e2125c00880129b9b14549c24dad8e2a36b267bc2fb237124d632f85e48733023c0fb4207840e1abc1928557226a12bc22486e70e19081e2e7820684f345ec0238142840f1abc103822104f2155c192870d07fe0e6410c8b1f0c3e3a9c36c876d264d178e2d0954e84f3133c10382191b5e09dc13c872d06a641ea1c6ce731cad09e63bc907a840f1abc192855704f2111489a870d0db233dc49a87690ed61de43bb871f0e3a081c0b585df0bc646246d742078d5e155c192870d0db2081c6e6838d1b91373619286af0aae1c3436c8daf04ee37262ec85cf0e8536b606f91c4840f1abc1929135088a081c10a820f1d4e19ac117805b2086338413b835b08de17dc2978261012a366a103c6af226a12c422281f900b636b46e68ce11b92174c0218de51fda3ffc80390091cfe01f41858537040d3736357951e9b93016c0378ce09b5b1abc89a8445064a016c117904319c20d6c2fb85e9008652cca924cf780b61a6423a822f056e33da6cfcb5f142133de0b58ce1a856410a49ac6af04f244d415a893495fb189ca2a4a458c66149a4ddd0011c3109e635783250aae1c34373873f0e6e09e4159816b02bd24d6267872c911f363c6bc86a31a0520862ed8173194d1f0e02584868f771eec34f86a11af51eee682869d19ed198e21f84848b9b1d34292c6f529fd003e00784948a370f8c10c83dc87df26ec537811b14890d163a2877101ba19643a785eb0ede17e4a21852510421c9c3dd86f5068a223c3e186630ba6175c2e682cd07de0bf436d82db0e864a7c6d5952505860de41b69577002e0a34242851a87df1dc43a782cd079203743a286590e9e1dc42f585f90bae208439387bb068a1be449a92a728861bd444787c30cc6174c16682c307de545ca92851b828a2d7c7778ee31dca3b747738ec31b5a130c1c286a115f90fbe3b880dd0e8a19643a782cd0bd61dbc2fc85d710421c9c2e6834505861f0c0a294430a4a223c33185d30eb21c3c345867924720a4ca8187430a3633841ed952507de2d7c72a8ee71b5a12f4ac14b5f9e5e48bc52643ef9be23bbc7d78e8907de3d3249ac77104424a7c204452581ce1494a14482181ba1dc43a286590ede152c39080f32852189428b86490dc21b9439f86870fa60d24a4446099e9a4d847f543458ee203743a286590ede17342a5917107761824393932b01e60d5c1a294290a2e1b84372873f0fa609f2304c7450cb21d3c3b8876f0a961be439089350c8e182c31290490862102c4108609130d208639f86db1041261e3a183d50dcd24d688e89470861223e2fc888f01ba17ac3a286590f86157431a8a1115b22ee453b864f022e4d62447c7712a251f0e3a286590a96541494e94a28f771be437a85cd0e8a462495382b28caf04340df449d81da5262152c647163d087ea4881a78df21c9a06ec0dd16ee191c3dd40dd8ee21cb410f80dd01d600fc2fc807681bb1dc4392872d0ba6069c32b80dd097a12e43dd8221043638b46ed82b51c021a8418783850f7a1f043e19199108224d41528e0b0022) (q (ReplayFast.packedGroup 6 0x16c4d18193133925b64b691bba2e217dc470496da41246ec4b6561d86ba500a8ddd6212c3a46ec9ad5621ac2e26b2b0fc7771d79587605e80b502de564c132561b827a55243a083809377016402b89baac33016402b819f1b664ec2b0bc5f522e151862ae8982a827504c02c805b12fa518281fc05b00b240fab0ac4712471584e9c4873d2009584635e868cac1f1d04ae7960d85be0f8a6e5c2db20460f8439f8363044243046e5559f8e860f6ca9f54d5879a567a12ac255086514ce2998e4f29aa43ba45cc6e10dce0c84a9f4533917214cc72152558afa49529afc74726be3c82b05c7492832170c8bb5609804a007470895de9c9742ec85785412c11000e7898e4b21f643a481380031f315826857900b21723df40018e22ac0f1da439356058ed21c92b01c7330e6a0442b00c769086551a63bc87269cf301e403f8e788c1f183c2a894689f2f44242af4f4ba6d63d2a7c6cf971f1a14f47c84f978a8214ec7cb55ff8e86573e2d885af00513eb639e95ce83fb05340fe820304163eb238ac5390e2a15daafec6790cc256baa56c41b0aa6372a3cbc797295a57926d6c26b1b5957ee2669134abf31a1c16c86e2abef196c2ca4f059e0a385aa90c2db05f908d62a98234a31f06f4868c5b102212e7e03d90d087af08641eb8656972b035c02783070a86463a000c30301ae0004a904b6996d22e5422c8b9e9b9f035c6e78788abeb02dc062859cabe71d2484055f182923ae2af7d1350dc957b6100820b1e99425634284f70dd1274e52489bf023a274a83ad0751d7e0bb484a55eb9822305c35e8c08a063100c9c891a69d173a2c81a82ed206157a610e816ca4ff49fc0f755e783de07dc3139478abcb00bc06a817700c149fe93f9192a4cf03cc2ce42e5a4ce0b92af1c7770c561624af0c72d0a56039408f55df876645ea2d3c5a50b4e4feaaeec45b0b764bd208fc52b023e149a945c3672515576e0e281c31f56043c01280c52bb312bc2f255d78436070aaeac54d0b39367e21b839c96bf50ac01486871bdd1f1e36687c725b126a68db87b69327154c27c492580b6016449289a9135a264c364860894972d7c6cf8a4b14ed574e16a86e4a36305a408846618e021982670d42b19c1392613f8e4899c31d5c8d88ce095af29943668a8e9497045c56c49d593aa292c08c811715ad275650789c1023a2752ae8cb2d24022cc2ae7c11110912a6654c8a38ab9b1cfc9f255cb84c252faadfceef29923d328b6c65722da06fa5a7c8130f9221a40be84c50ca928767678b4f150208a450e558f943e27a411689be8567062c159832529c104d6ac7861c824f049c09a8028ab6703c4adf4e55889a3952761c30f1d8548d60fe92348a6712e4299558b8e92562a6d8c4eb1b6155ce06b923ea8b7008ca2d5533899e56ca723c0f31c8d481e3a992068077065c01d4b8581e62e120c4c211031150063179400aa5b1884ab9427384e654ca73ac02d1ce906160c2952caa1b1d4ca86519d8a8e467270ac5531c2953f61dc94fc9d73188c75c409f83ce027aa46c4db29194bbe0ee92eea327085c8c947e781ce1f9a174c26f05d1525e2a8949693bb16a44ee4e8d8ab23a32794c4451e5121f6188887ca9831beca60545b802e516a707c0171c1d517e312945ea8c31d2ca304acb8eae2b2a9bac36526e956ce2a495aaa70308bc16345b381c616ca8bbc04722ed41fe022843f0a3a120a7f6c5471fd90e661ec80b7017251e483f8101073141ee10d810103ca41ea9a3c41f0edd44e63099138a6570c8436e8cfa90ab0c4442a497d8e7225f28d1d381215545fe09d812b10913b3e767822b04622962767d17f13cd1c663b0889b10f24ba49a3868c8ddb116c956432d865a1bb438c467d88ee370c34c873d0cfa552476791a29e574cacad98f2aa6971d3415b934aa99b53340fa55c9823216daae3c77901c157161188650a5574aac3ae55c38ab21c22ae0c11925a556fe2a68886a97352e49894ff39fe61a32adec325058d52263a49488ab7711dc98955b9ab46062c1ee558d8096563414c40dd81ba0cfaadbc47f090a0114897557faafe385a7bfd00d1efe05d47124e478a9a391a42ac5430d462152adac29509de070a57ec64715f956ce2a689391f3603c444355b18cf24ecc00555af8dce1b84ad6c3210e15560e2e49582ab5719bc8245271809249c2ad4c3bd07660512ad3c0ef04c955deabb8cc4ab4b3f847a881751bed568e19182b2ab430864204559f84aa565aacec5a92009566e965873d2a4553de91786b2a3130d5ca7b46ad8fe21b9a1b6c2af0d5a1a9c8c4836cab331b2c3648b92ab2f0d4421955958ea61e92ac9c5ef22e14f4e39f836706ca4f4aac8ca730d12459c00c8140a57b19e49658df504de010c17c92bc95ab154456a544980ba5122ac7c1bf038a086c30b558380924354242554f8032008c0a14f0381723c0aa9ec13902522122569c0491de927461bf92a487df0fbc5698119023a2742569ca09022e2b4aa9dc4ef2712455c43d873f008a3bd29bbc52f0c4a140429447cd896e1f321cec39d0a6a4ddaa8fc1f3008207c2a89c047008607d23e6c7cd05c941860829060aa070ef415583f9283953fe944946707b9215e42b92a0a98f04040e052ef8202083c0e0409f81c6010404f4bfd8ed64bba56dc62317c50a5e2d885af052d) (ReplayFast.packedGroup 6 0xa74805449b811200dc1a983291246247449086c913050c3e004803704a602241a981eb0652017402b88df11ba167ca3084dc84a700540f580d9003a051c0048453011200dc1a38353003e0a64165935b0852094c8af42cb83d6237c6ca88c081b317a4004404d83d6237c2cf903f1185002601b804d0e92114c318932508a601343188749006e02246dc916b011200dc1a981eb0652002446e88c726de2eb2004c009011200dc229804d0c621d249a3916b009a114c02c805701b23dc470b8f0502e604f497488fe81b345ac02c805b011200dc1a9894f0182499c4c4832900ba015c1658f751ea237147bc830f01b2159422e953925550b2e4c4805900b60e9448d8089006e0d4c4a780c124ce01343a4845300ae0e14ad2903d085215ac88b893e809b07ac30381eb2762114c8b58571006e094c0f58059003a00549ad8113028e504c00493531282246c3af889b1146250c42d87c90c7a0b2c0264453811200dc1a981eb0182007400a8637078214d446f89a70c9e114c24d89510286179c4c492670ada4d3a29ac1eb11c2022432780c1006e0d4c0f5801d002a18dc1e084530286015c2f392670b92017429a85330aed126e0f5801d002a18dc01b83c108a6050c05e80b504be18a4ac24453816a0e049ad84530935193e01b8637078207ac00e80150c9e1e462f481428c6f005400e81eb0282022401b863711be240448a811722d6193c21185ef131208ac640464f817a02d49ad85ef04bd18de32781eb276217a432781eb0c6e2302327c9170c9e17a49ed88ea8c9f07ac31bc8e525d1167e0f58089006e0d4c46e86c90522235a0f5c1eb13590a76148803706a6167c14e898d0b3f1afc36489968aef022401b8353129e0a44a8589488a6b0a4429a86cf0d92252212cc3c30ef609642174535806e0d4c4a786cd053b00dc1a98291131d07ae2f985ed0bee250496a89890c6e14d2044c089006e016c02b83cd058d022602d8057058e022446f8577122a1e440f5855d00ba01642f4896b02360dd4409886912ee17bc4c494cf0b5249ac32740898f2215dc0f585ef09aa17a42ae80c1016a2624044859b0fba005400e8147003e167c9d686550c6a08947798699053247fc14e4089a99e26242f4803700ba016c02c87790b3e4eb432a86351de6179491186b70b521f7404488d08fbb365448440898ebe226c42d93150b6e243c48886bf01111e462bb916b1b2a23fa31bc3cd006d07ae2bb81ea8b7318acac245b38ef21cb22bbc03700b6015c1e082c683d726b48b8805d00ae15dc3af889b10b617a448481eb0b6915de6ca89ac8ae300dc00483cd07824ec448393db128623ac493940f0c0d14d6004803702265864112824b26924dfc31a88ff0702126e02e805927850cb60ba817118510b2e0a88f7b040205e2026c64b006e016402b801d002a013478782cb1c4101362a0804c8597094c0a14193827a55220bdc6232169022602c805702e205dc6e84037a37645c42f7893b2c4226241188089059624ec4c48231017a255405a826502f600dcb1091710326002402e80570bd20cb46f68de90a6a37c43508965093620f443187dd023624449a8891f02a218ec9a4432d82f6262405e8955016a099449d8231059645c42f4803702e6229c4b6801d13a222c48b885e92c42064c7208964859745c402e805703d7114426e417b806e2554004893b017a02d402e805b00ae564c4c4826504623f946ef81731dba05ec7f481eb1fc600c46cf41eb92aa25b400e85c913a105ee4c49621011315747e0404d8c6e219c8e88fb30b7100de02d8059006e45c44aa80bd016a05ec8968f3a806f24ec8b8883b03d602b4058804d032600dcb108759011225544b680090596228c3e48179005e01943c991af05460e0c1e989290f220d741f3940312e90b2e3af962083d7013401b962112aa002405e80b500ba01640bd959304ca3d144c0875f244224ea0bdc93b107645c2026c93b22e220ec8b88955017a02d402c8057225a370201bd171127620ecb10893b0ebe229441888a30f92228420280890392255400480bd016a017402c804d002a05e40bd802f006e3d1413291eb0cbe192c7c78f9101b214dc6ed85710f261e543ce85030f421fe42bb86c311f602141968e69173e16cc79a403792da588449d875f11461f240bc817b005e22944188089039245c44aa8009017a02d402e805900ae008400a86a124120b2c13291eb006e192c7ce84dd01b214d46ed85710f2a1e7428187a10ff2121c2bb81eb11f60214737483b846217bc4c44089a2e2064c4aa893b017a02d402e805b003a005412e85f50bd217bc0a18989011208b441d899911be25ac08c8edd1dce22c63508eee907745c42f78989011224ec11680bd016a255412e800920b21d7c44d88a3114a1f5c434883119f20c7432a84130a6e037c182820d134502268b885e90bea2554478890101120a7647292d4811345c42fa89010bd225b42f78989032623f449d8955117a08c49a4875f114621a432a85371162007400a8143017a02d412e800900ba016c02683b311d230d40a8808902e6036476e8ee7053a20ea044c0bd016a255412e8088986b02f405a895504ba017402d80591e763d143508f4c9347017402b8cdd201230d20c9c69b0326016c02e86b5133b030405f9594931b1b0c4c6419380ba))) (q (ReplayFast.packedGroup 6 0x2dcc5b7845b171a2c3c129829714ca158c165caa901062e2c6374297961e01345bb95052c3a0a5c5c94253961e01346108b8d1e6e2cec5bb8fd50c3229940dd825316f608b466c826301c603bc637952101062aa2129d033009905465bb85a9009a2e340a8834505c905460a8847f16e62e0c5b7845b171a2ddc5878253059613dc30682e5075a006420f873f0dbe0f8a20fcc21009a2e345879323083e3e943a691be883f2e2489a95a31abe33d43508d6c875b00245328b6f171a2c3c9c89023155202940418c6e85cb11fc5b98b8316de116c610804d171a2c3c5c980d1171219fc7d28753237d0b2e0048d69171a01345bb8b0f2a8e187c6b181bd07b214f435686e500364d046af843b05ca138a129cb8d009a2ddc587861907b23a1c7d28b9301a22e220a8c47f16e62e0c5b7845b184201345bb8b0f0c4e541435c8fd51e6e2e4c5bd86350442094c06886070ba62b245c48da327f101360048b0f16ee2e340a8804d0b46188c165831d083e0eb427b861327290eb600485a30c4619e418e84290ac61d243f490150c3a0b7c16e83ad0ab206f4014870b0d5611a42274429801206d496d84f72729107e0268b770b46188c1658b8d063a0544587923301820da416f83dc863b11f48a9430f814a4c2c020855e85972e445c1804d0bd60c72026c00902a22e345bb8b0f009a19e416584ef0dce107c16f92bd08f6119cae78029037a548a165cb8d009a0b2c5bd815117222c3c5b785950ad60c3c214856314ca2aa40418b8b18ed10a65c6867916ee2c3c872841e861f0544165859516f62e445b7856b1aaa01346c2820d16f62dbc2b58b8d0cf22ddc58790e51b0a19e43a387e91afe1fb41ed853d1b9218ec6ba8e7310cd01365bb85a917222dcc1658b83009a0c3c5878b8d02a22ddc277841f0ac6299418e84290cfe2e2435e8453159204744084453961e2ddc5c682cb009a2e445bd8b83061e0c740a884ef083e158c21487372a462aa453287450c4a369471b83ad167654ec11683310b964d646684429aa461d1427786e727120b74acf85590e9a1c2a20fd4d9239d0c76a858b92861f2e34ace8b7685972ddc31e800917222e345bb8b0f05961d1c33c830f09de401464886e70e721d0495e82df08f657fa187cb9105962ddc310831c859700245bb8621171a2c3c5c182cb09de401430d873d0b5e06ec37382dd0af656dc8ab42cb96e60b2c5b78b932b321bb20f5c42907b2548a0a8c1eb0bd605420f5c41f04420c3c5c68b77161e114c33c84990c4a13bc21481eb2711126e2ac92a289330c3c5bd8b9116de2e342298b73083e18d45c3886f08db216c2da84512471114e20f830f171a2ddc587804d0c4a13bc21483d9254110a627792cb0dca19fc649441f82a217ac1878b0f16ee2e340348b7b172201345c6867916e62dbc2b58b77161e0c743138a65083e11442da885f10a2143428984df0106106c554441fa4722e3218ecb8d0cf22ddc87290290c2d01a68028c910e7a01a2026cb8316e62dec5c88b6f0b2a11fc026430f82a20b2e5bb829d8c421dca0a8cb9302a20a5e6ca8ac884a72ddc58792d50226047453294d326c507ae2ac83d9254505465c98b912a160a445c140bf8c4e02fa0a7c009052d02fe00481b5017e3f5409c960e809b15ac02640698c4a13bc96580690c3503665b8858b1701030600495cf29f600a205fc35d036a3244a899023276d02f618e91ab19bd02d63a1808980121fc202ec12500b1016e1e482cc80b300249fd405780120a049fd86852bfd013622d8d64806f20bc32a40218012313c7ea82d72b9d007ea5a81f6803b002409c943a802b1ddc8e34009ac2e0174a6e801501b207ac00e814f028e114c044802104a60024b0e892d053a4442004c037002a07ac06c801d029e051c1e0808900b601648b9804d003e002405a805709aa4d3c229900f131205441a980c1017a1924710864d12490176044803706a6030405f805d00b65654339402188a602d400a80d900420544243863303d6053c7268089268e00da129c0d9029e05444b18991022602d42288e4082a300540f580d9003a053c1488146829f022415f801f26b60b2c00f814f016a036401b84530112008400a83c129f20a449ad84870c664d1c026401f816a036401b84530112008400a8429003e0a448aa8486803f00dc22980890852053c05a800906a6030401094cf003e11b49a686970ede189c27c95af17c5007e01b8089068e005400f8298829f022401b8347002a007c3a58747053102d604482bf00ba016c02c8253016a3dd47a88f7d0d42053ca6e805d00b6022401b83531339053e044829d133102d602e800900ae0224129830f09ba157401b829109620d4c06080bf00b602d47118e191c3637dc3508437029e126c42a93010e1638920a7c05700b637dc02e8e1b001212c422981c9011200dc1a3801f070a053c0a884991c2e20e441f91ad23321f947029257034a375205ac0570112094c18780370e96114c02d805902e602d4ad28ef1083a10a491340b5861e002401b82530522015c02e808909ba15740ba853509361d2c229835300b20e1405a900f2afe4e842149116816b0224129830f0e9600242588037068e02d400a841d083e26ec9a9900b086e1a8424c88410f3a39d499c8e7e8a6b022401b805b00b245cc980841d135a) (q (ReplayFast.packedGroup 6 0x19fc2fb85e916de2f2c5b88aee96df0ecc5b74b718d924bb497589be946728cc4d986cd009928ce5b889bb0cfe2bbc4d986c9055e129c4ca93c7137619fc2f48bcb13661b249768a3298430d8c1f98fc517552eb69768a3a973f04b40144b918e7a1aca5c3c75506320c6ca7b415d86ce05725c0c1b321a12dc6aef82af2a1a12625b7c2af2a1a1d5498389bb094e4ae439f867f0d0648bc7d395430a9a3bdc89e806f118213725afc74926524a6a5a7c12b1245291e1f983b7148d2bfe1308cd49367301c3618c010d9e01344d98c0295930a3c144874b06c61d5415783ab1c1e01644248cc525852ad608b8b4f06e52aa60b4805893bb0d6ca7c805901fe0eaa4e6c5cb122926ee15793be93670abc33f93be92d3507c4b489ad8096198a46ec3c129020d74140828f05121d2c47089a711be237433f812d024a26624d3c8e122c5268e2d588de933b096cacb499986ba0f044cbc28f229a52044c8c1010285263e276927a931b0fd441d498986e62bba4c3c67f2b15260e1ae93fc93031bd481d4977a92a1f6c4bac21312db1e3412f496b89ee1b824b2c09b0c6607ca4b1c77b25ed1846906861092ab18ac75e49518dfe1c04064494f88fe121421f912e9293020c62f4943879a23c247dc5a111bd1e8e11488fa8a13044423c802884bb02ec062825c8a0f1e8c13140d38066034a282c5091286141c2828e9a9287427c2858e9e8a133a8485985092141007e00f81f4928304f4a40493faa5e120a49dc21d0bc924b605b92d092530c6cade492784324e5a492c2cb136521561a8885480130024b05492380123e5a490c0091855244e0048912923f002492a491d801257fa48dc0092b9d245e0048fac922b00247a5491180124d7a487c00916bd242600491768b4f00242d3490780123922093c009024d24060048ce091ff002481848fd801245fa47ac0092b6519f6004867c91e3002479548eb801249da356c0090d5923a600493d291cb00248d448e180124182424c0091091237e004940491bb0024a9e48d78012546a466c0091199234600491888adf00242b748c78012437a461c009238523060048dfc917b0024a7a47ef80121fba443c009110d22c600492ba914f0024a274899801255d2445c0091d75219e0048f2090ab002493c4851801254d241fc009198520f60048fb6907700249d7482f801250fa3f8c00929d51f7600495108f930024a1b47b98012529a38cc00920891bc600489dc8c9f0024a3a46378012524a1fac00907e918a600494388af700242bd460b80122ad22e5c009285515e600485788b3f0024a04458b80124e422bbc009272915c6004930c8acb002498c456380124a4229ac0091bb10d3e004834e8a27002444c450d80123a12271c0091895137e00487b889330024708448980123fc2229c0091ff10d5e00483568853002489940c980120322014c0090051107e0049108863b1d2c88642cb823a04644e6420588b627ba0a8d1bd0c3d02f608491f6809b00245878b77171a01340a883d5017a168c311831d040a06f420f84f7272200a416f83dd00122e340268151161e2ddc10281bd07aa02f431186790b460c7420f84f700520b7ca7086f90e8e4e440dd8f370595107e00481bd0c46168c18e87e905be370c014420580122c3c0268151171a2ddc1ea80bd0c46168c18e861d09ee4e441f1800916ee2e34587804d02a20f5405e86230b46187427a84f70e8e19e418e93910e86451479b889f1b962aa45b7870f05be1b741d694a7005229945c580f70106317463d8c6b18e6150c18986f1040a4a4c44543d5801219e427786e705be0f54ae7847b24710f5600484ef0cf21b9c16f8253052e11ec2339574817b2ddc2d48b77017a189c5328b6f171a054433c8747009a2c3c1ea860b0c1a1fa4a28841b05be0b741ed83d915522e2cacf808318d61d3c5bb8621171a054433c8747161e372483785dd15fe56e462d838518c50f565c681510cf243945bb80bd0c4e29945b78b73171a054433c8747161e106c30f8aa901062e2c1ea895907be2b241b5811d11ea315a1eac5d5130d02f65bb85a902a22e345b7867907aa43945878b77036a29940d0804d02a21d1c5c68f37167619e430b841b0c6a2aa481980bd16f50f560a88b8d0cf22ddc872861c82a32c3c0268b7702a2188c5c687490b462e0c1ea841f08523e946d28b891592114c2448b9288a71afc38c4429801205445bb8429171a13dc58783d5037a0b7c994802888532c3c5bb83d5036a2e340a88eb9009a551c5c4863514ca188c3a48f3716762e0ca448e8716f62e4c11686bf2725107e5878b77036a299402681510c462e343a48f3716762e0c1f383d929123a1c7d28b7b172645d45c443d5961e2ddc0a8889f07aa2564564804d171a36541a28b9287ab2ddc5c681510c46227c587804d0e923cdc1d683e30e7e0d8c6d586e2875b227c11086230b4618743a48f3705ba0f5436f82cba64e10220a8cb770b522e340268b7702a213bcaa38b8917062c3c802829708a20d140688b92852f0024a9181bb09de455c2c692550ade0b7437242538012548c0de900509de0f6435686e51fe21634046887a82a32dcc5c18b7708fe054414b85a904a50a5e5b7845b171a2ddc587862714ca0a5c30682cb05cb0b6c9aa841a852f2ddc3138a65161e256473e8ac884a7) (ReplayFast.packedGroup 6 0x179c03841619b861d1c34c873d0e6e0582158c06f051a01bc038875900160ac41488d9529411ac63a3910c85634c4ca5c84670eee0ac4396920f18b64c4c02587570cee1ac43a38c6f0c6e1fd4af142b18cee0ac43ab86b10b12164c8148c6f019212ac56548e982565522038c0710bd201bc146806f00e21f2401288e918f60a0c00b8757156a2cd263dc7470cf2508255ac74710ee19e443348e980de0a44038806f0f9205a455a8025002e0a0c4748747028a273433c8b35231e2f8a5b9c0f50add2ad62fb807092af0b8c18a8e4492a73c9c8c3459f8dee2132158c7550dfa0ac435942558ed61c92038c06f0e1e1d64005807104aa2dcc2cf82912a4a0ee4a508ab513f6254c5328b7b12ae06a255ac6c714622a4c55a8bf09437295c114822d1435167e3bc83b706a640ec39693e30a9a41242cf4b738bda01bc148875900de01c400594a118f61b1c5b992eb14c931ee5e492eb152531be77d8698989716fc3a14b838432484259dd3e322f9280614a82fc938b00a4445890188ce1a6212ac25500e21d64037800b0c0e370c23b862f273a1d5c34c92391dfe011c3b3888b02d23bdc480815f07ce549474c83b8920305a43ab815f07f240ea12ac5ed00de01c412a87570eb2002c480846708f6172c14193c7077a00a415590250b5a271483794b70442247c500855928ce19e44884a018e4a1ca43b5835511d60d242a8811e938b44d488f945d26821c941aa83490ed6047a480c1650eae01c403787590d3248e439e873f0cf64f1c0af82ab056a51748378221123e1ca41fcc55928cd0ee65ae86c7167509561dc847b08ce09542be932087730ee43bc81650d3248e4a6583f906a6462c81d43fb8176031413140718eb201bc989804b0cee1d1c03886071b86168445342558b960ee40b2902512020fec12a49b3a2ce50620edc9b91402020c4e2406f80de17bc0ed406f989601bc3638b8280df01bc6258c008ae7459ca10439f8c9247ec2a5872483b726cc63786c7073e17a45c141a98ebe229441888a310d2226c3eb8231230e195482c84130a6e037c1068305232215cc912808319be46b40ed80fb035126ce6618c7b06c631bc363839f13662e0c5168bc325da2b9c3a583b305123374147828104f224546688bda99bb0d8c3a583b329020a2414782810932336643b8685122933461b18757004a06f40b4889912020f8c1d583ff185636849184cc398de1b1c1cf85f7170531ee1cf8b2c98df0e7c0378c00873f01bc1cf86bf18de31ec66185e91895330e5f88b5d146208c45e492ed15da0ecca4081131e4e571431a8cd517ba36a41304c7b8d7e01bc5984c779236187a637c5f7189701bc35f86cd17110e7e4d9839f16bf0fcc9ff439f93661de41cf8c7b07f20fec1db83531f36096c06485810e590e7e4d9877918de31ec1a9839f0fb623d4396439f936631ec63b8c6f00de1d641db88f106a60fec1fc877918961cb42d087490eae153406480ed058e4a6c5af839f0036251c2f14c4b86a61de43968c4b0c0d31ee9ff89b298ef0ee44d9835329fa31bca8182550dee2cd2639c5a10bc931be81d89b298d7227c2a8885695fb16a457e435789aa157a13ec27d0dc909563bc835704aa032242bc5a30c46215a358c6fb095a1ac2631c77906ae554c0644c5f8b52191ca0d4c5d951e2abc0418ba498b71bd43924c4b87f60fe46154c358e92168c3a14c2b8afe16440644b9f973e1ca25e5c3fd07fe03225cfd56b0d4d2dc609f8b9e9593189443d8617011a246a4eec5db132926ee3bb86670e49177e2c9872c80df1d544d982af2a1a01c403783b706a627744789589007a172c14c83ab0d06177c4dd956d2c024a6a037c2af136601bc5b88ac90eaa14945774b7180e22dc2564c06f159230aa56bc76b0e4d2b264d98ac900e201bc61a85e725da312a564c06f18b626cc0388c3504620abc56486b52b9a1d542ed8f85075d177e39e85df25852b264d986fd00de01c41578ac9179631747468ad70bae554256bcc5b186a08c41f384071f16044c08b91ef15ad2f2e15785d313292b264d9806f00e230d49768c4b179616843a482af2a1a1d542928f0b1dee20fc56d8ac8979701bc4d98071186a4bb462585a1055e54343aa852506ce172c56d87491593012c0b0c9090abd01be4d980710eaa0abc29284a7260e4ae40b093c9132a1bf4564806f18ba2bbc06480731366164447584dd0bd223049479517012603d411285ef0c6a2f2c5a08b5513da046c9714c5d8c86191c7464bcb9366032447580730b2213742f485d71182545c1d7928f01260f9c95f80f480df4ae437e89bb0e7a0abc0b084a71dee506c41f80c900de164446bc04b09b901c6157875502ca0ef49e388d7283a01c458495cd00da1bf4a0a8047033d2dc6157875516e112961a48dbc82c31bec25286b480e30edc1a99589007a0abc3aa815d02c253f4038884907f254540644b7186b60ecc5e54ac9855e1d541ad83b315920eac5b883a698b72fb43668b7a98972dcc3668bc2986b28b436689fa98572cec3668b5a981f168c5af4bcb95920e9c1d59373043a48645da4b71843a486420395890dfa5044268902a82c30ef4157875524da37e41d295cd0aae058437e80c911d601c4ac44a33844203224d9ca3313661b245b7c6bf181d28ce4d986cd009a28cc4d986c91376)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa1623b862f293e46840218923050a027405d80e70a02456218ec50d2a3d093692e8849114d008651382910c061d7444d880d131a2cd418e802115de180c71a8113049a4d8c5f1402180420a445134021966a0084301875d1136203443b898d93b62632513cc030c064442010c28900420c74301875d113620342f6898c93b717b418e402193b600824c4c4550099008618e86030eba226c4068021022604c44c440218c061d744518869166a2f8c0108bf4847308e470846ed8f721bb40144a1d88ee05ea506c027120d11e623c838093cf168ca2c889e91131884b0f47a38452278a376c1b1124e23fa18ecb05063a2d8437688890c061d6c452883118262ac454b87a3146d222614486ed0c061d6c44d880d0eb20f4c57783731416179c50e8afe8ddb2d8418e86ed1112276e9f58b349113180c3ad88a5106221dc5998aa113b645bc59146ed851228fa304c74b0efa445a18eca3f0dda222430482910c060c745069111177a570451348898bce182659a86030eb6229441889e711121bb450e841307ce098451f8da512b21ecca3f86088ddb28fc14886030eb6226c43c8889147e29246ec86ed1652503c5ec46ed8e960bc488686030dda2c62524c6030522179c43b8b291db6064a4f3c6030eb6226c42d89e71492296452a95c9167d295652486030bce37f2524c8891bf528fe3ac83d31c9128365348a8a936726cc0a146ed8dda2c4a4e9c9d314922832492c49d096e388a165c2cb124a28fa289cf030a252866615872c8327169c0c949e394b608c4541471594aa28644f18b4a88f31d0423c4317862e2e1a06fc0df0e292b2e2588ae88b87170c5654ef18b12449a76ec62720e536c63128db09d770094a2d49018cf6240273cc07b1cf116962d294009d430baca80439d89760e723e6c0310f990a7e181829e83ff036c0ff4ae9898a2ba222ec31108b9295652a89b9046229f2746d0a5215e12cc85c4a7183620162534c60314d21bb45384e4d85123932728c51b263d38be87090f3096e39426fbd0c91c5e12dc8614d858ea61cfc746862898d7215c27d80c5029631aa4fec45908ae27f25cfc6772b1503a612f80e901e22e7c1634d6d92720d4c6fb8d8496d711fc5e68c0316d635b274cc35d290204b447d4e8d89561aea742c5a911bd39ce1ad875507660abc1d5874b02d24f6402c4e4d9d0a39342f38b3505e239ca726ce4d1d0b269c59a4e738c062f3454b95c1146d2b565d38ad50bc939363018b3511ba21dc6fe447986be2dc423c862897df0f1c5f74e498c06351a272c4e5275537f61308a1d19d12cbe3be80e096572cbc35f8b2a8043189c9b19073044a025432886350041367e156846b8302570c23546039b3e180a5f7c7dd004601625b7cb6f180d2fa634094a485f70bec9214a8daabe28a202ec3c700ba5202544ca8d0d862a22548cbe90d7e2fba546ca910d7e2a326b4c22b24c9180e3018c130d92300a668c6bf166131de4ac8da5035a53b406446038c0622261448ab481fb03f44444c0b837631da4c6cbcd15de2ffc54b48e9837623a430d87410fa523a60dd861c8df71f4c8d346038c0637f437d41618c623ec423881610e7a23a44454473878211ca301cd690bde01bc6b48cd10df6180c4c6829104c254943ac83d319a926364c686fb8df6302a4c6cd6919a2370c1498fb10df6392481d83531b4216cc2bf898c9c9350c49b24cd18df61d7c44d885b18162f342db8a97023a3342605cc0b0d7e300a722c1bd27e138fe1b5918e9c4b0d4c163822f064a51a270bc3d7043238460a5838088e704f4b0d838108e6118431446418c8223aa6fcc28f050237e2702cafd0b5238242354b918d6a46f45c84dfd8e8e52ec59a46fb8df637ee1788b349bf3007431483809bef0d4c3bc89390866084c20586fd055a543ca084b918c2e1ce45c84dd990ee2cd237dc6fb0bde35a237dc6fb156a35a40378b351bb237dc1e3835d25ca5494418841307ce0f743d9828119f6255c37e8efc9bef1bec5b04dd986ba52046ea914d02021bf415693a500b137561ae896d2b4245324b6c35d19f60f7218cc319279d1bee55a8d6900de1f6c1e0949506a6084c140828f0df625b42fd841f04be02e42c880731bb125b6a4a87db042637544cc896c8df70d4c3bc807529aa0b1c1568c2b0df603226edc0c305c60fdc6d24dd988160b1c1ae8b9e9bab1f6ca4a82130b1e558ca088999081526364c68b34884306c43dc81f507c607c4088808f0ce2108499f856496d311545b446fb8df61ca247dc74911f53716abe8dfb1c6212fc71f4dc1a88a387c25e90aa8caf168431186170c3a30d432386569b7306042054da99c12316a6b4cd691b3f0a4455a4825923606e44124d85881635fe05c82ad176935a602686cd1805269e1e3874b06ba5204140828f024a21244d34d6590921aca6b1c6fb095a1ad26afc2b905860eaa625c7470d2e312a6aac0bb06b133d618d82c699c350640a14cdf812614aa66ec043008e07da668c29115dd31be34b942080e3246c30b406f80de330c63780710d86302a038c07100de304c661c7570e8e19e491c8c7b051a0a0c62d88bd118211041b188b898df1d1c33b82af2a1a508462dc283052600a2565c10529612ad66ca8aee8feb02e4063859a85633c64aea407180e217bc1584161802e11f40b042b18562) (ReplayFast.packedGroup 6 0x91c2f38143004a12140268efd04f3221451b42438d5224d20cac3c125fe0a24143824306b64e14a7c819507821d2c1488281055a0ec42b98279230a0ad43ab8ef5122a268493d912b08650ec61ad874b270a0a0448a82b18d0a2fbc30342ad850e090c14882810eae0d6c9c294f9032a37bc096808913421a24232927b07620fcc59a42879ce6090e12183c1055a3892121c28704860654158896d226a0f04148828905020a3c8d9927b163125b614383c1095625b479a838092db0a1c15883c10d531d2c023837d0502268c35482c685630a1c0ca83c116660ac41c0920f06c23c3c294844500b10ac60ca8243050e0ab489a8341068e4da4148828f236614a4afa8884855b0a1c12183c1055a0a0414787dc855b0a1c2558f34850f065412182870ef24df41e087db292a084c89594810c0e3c845348648850f090c143819507820ab41c080470502181c5f782b1058e4e04adc95a3018e36c4215913f1e410ac61e082ad0702011c3038bef05020a241a08351056225b46e08eae92db25b44f991cd07e90ac66d88b1e855b0f041ae835f0c0e0a3c5f78db105620b1c9c095a30186031c15642b186ba181c1478bef1b620d441588e1116390ac61e08eae850f0f0414387db06a6525446e8213058e0c8c20542ad885619247904287848606541e088dd009a0a24140828f15fe0e0439f83610c52181ca57899526ce0ad41568287056238d450f4287878214cc1438dc516524a6478c811e95ff1d2c1be8d848487090c0ca85a10bda0f043a58aff0bb2405c096890906fa33124bacdd91c45090e0ca862f266a17b41e08aff202e04b4121828100b227fc1a08351182657d4891816d118631cc39b94a4848706541e08aff0b4223747a286831b62113c2768b1c832b06541dd819507823d2c1ad87570e9633149c294f9050239cc9a1812d0fb906569f983c112ea0d041a88f4b032a0a0414782430fbb1d2c3038dc908921f72121c3c106fa18a425480c90c0e176c121819e832b3d2c1e08281051e2a8421e81950b2a39da7b8c1830bc93d4677385329e970f040ca85951d5d3d16341958b1e6b0d8402c4f2788fe304a781c47f1db525d60ca8595078225d4148804d08fe28da6c2c8e111be04943034975832a16541e085ed1e4e5204140804d1b0a25d44ff4d85a28e29a42154975851e0e0431484ab06c20a04144948112ea367415692070a6622f47dd497587020d8439f873b290216842f6874b1b0a25d445e86571e0610ac45c8b3f0e113c0e31483612bd23c0a4bac5a10abe1dac94c897508653c9e1be8f269e5701342e48a829e4f04b409f85ed078223ec14089fe832b4dc41a981949e4344ac1c087410e76482a787c28f289125c68de8fa5226906563bc83c1086625c4787819529f13c3e3bc83c1086625c421682131e1e102c534832720921caa787c77908660654a4049718ef21d2c3038f0f12e253e2787c779078210cc59f842d0426102c1e087790c0e1d2c4b89480873b00b41ce4f0b82fe51040b64ee78b92527276bc51d05fa1b7c8764ed3ab7e05dc0ba8ed290e736fc4398df09ba337242994d918cfe268a464cdc90d6d073e4648d91096e073c62b8dd1039a3b5a4d1cf17134600a2736ce6d1ec60bb47b64dd19dca12dc77348739bba21cc6e84f05804a1212781c73b1b0a12ac4a38c7296f347f4af3843088f304f423c4b6d971e2db42b58b7891eb10cc47a842c9dff53246e84ddbabe6120a4fbd2ef12b127ce1ae914b1bb6531a4f7c9f713de15ac4f94efd8cde14ca50fd2b30dcd280e147843f154127fe1638b192702568c3bd8ebe8ad3280c50f856913fd3bee27880c88c171f6c1238353292a0a043a595a3064635b41ae860b2b461a9c3944ef394721b2c5154edb9506013275fcb3f08553abe558804c954318a45504a038ace15b45014ead88ca2dc273bca3700993926317852c9c6b13b45f74e118b3a15343818bee9bfb11fc242843f0e06009434286e706420b840a194809bf73dfca7895a49bb34e7c8004d11898634426e2c64f0dcd344625b901f1f9e344475a4dc18b2a391c3814db9a32a1b8a4dfc32105c126d64df89b9138239dc4da4da581121b8a609c53300990f161e2877508652e1e024848487870c0c5c3419187861de41608191086610b48bd94810486304c39483270815304e47a903a980740647e48eaf1a2238e25ecc51728a52ef606680d51cfd2ebe28b921e970f035c19c924700c10f2e1e192f9032e1cec1e54b61a9f24e144c88baa9697009400d8142967f02e459f478d94d257d43c6859c967f030c12f4b338a92499a143c8bd087e0a1c2424b29864e36e2591c02f005a315a58cc2c72b4610b2299cdc50a652c4e58984c1098a3aba589cebf09863ab2582c43312ea10b251bca37160a131425f8e18960b388c26090a4933b1dec4ce4ab19b822ac2541d1a315063ea470f4aff8b9211e6232847895d311dc2ca4a278e96289a558ce23217212ec8574a2786ba520451386838e7e1a043418aa196e20e0254bca3d17f608ac54e4a8b8ace2eba541d37909663862534c0c723cd296e078859a94ab0e040239128949342c482086a1217906460c892d6947f01249388025028528de85c8e1f09864282513c5c10e851f2e3e5817c8b7716ecb0849db8d7a577202dc74d00b5263644585cb1bdd)) (q (ReplayFast.packedGroup 6 0x10ce0e68499025206441be8281051e1d2c25082f2878b01cc16342f391c220fc3a98d911b3e481a164c9f708550a1ea918be6839b0a1c14780fd083a050c080895906fa0f8c18f82c9039a0a244cc83c111ba0a040898291032217d44ff807323f25234064825f08661dac98882f31742114caf58a890b720f12229c4f507d90f161e28a8d1522114c115850b1cfd0bce179839987322aca179c75b113621e43fd868f18ba0bcc5574399953a2a5c4a48bb2850f03f41e08b050eea0a443b5841d051e050c0898b1f2a9618d422d828716722a2446c839888b70a04147874b06fa364459a441d8bd2064207ec37d05020a44144828f07820644160834106a20ad407e84730932116c43b8479019213cc094808903221d2c24f88e12a1a10743a1844f08a206442fa812908f205b4089874b0baa13549818e4b094657ac2dcc6c90d862f5a251c3c52bd511e60d681cc88b703f424c835106822c7c20ecafd1df61bc21ebce23032b402c0ba8f7c81fb065402c810106820d4407e8191094603240e684a7052217d414383d711b22ce21ebcb2b16710a1e1488b2d23be226c3ad8b38839b0fdc4ac40fd832a0164080810507820a241488e0f05020a3c55082b506820b0408981910bea073414385d501fa114426a932f25922c7c4ac841d07ae57ac72543d79c960ec41e2ce41177d03f61a082b507820a24148819500b2383c08281cd05020a3c5508101241e0d4416083290226064420684dd0aba0f1458f8959083a0fdc3f788c30af20f5caf580fd180628ac502845b141d0f5e1eb8a890762114e5468a911ad22efa1ebc75b1142101438d80fd11aa300a07ece211f8642bc85b8dfb01fa3df21e2c1012a961fb49648baf09ea166a143c341056a0f041448291032a01647078105039a0a041478aa1032217d408082c106520df4089874b0bca18d414383e312b20b2422984dd08a20f1455982ef0ffa21b41e5c69318110f161af8a8907320ec636186c918010e665468a9112a62efa1afc75b113621e442d86910b7a2f0a143d1e906a20d0495b828719c21b948b342878aa20a9406441cd8ea61ad42f285590f4906560c8828f004a1e420c8c191032a0f044ce85f3256106461e081950e9606440e6838329f24e141ad875705820ae48a1842b078a46141d583e707e64d1403b849d02d20a44144828101760164460915d122a39cc90d8cc526661a14457828706be41ac82690f7211a3a846d6435f86be12cc5c6435fa08e437443e90e2850f440482990fb10fa43ba0e6c191039a06440ca8df9004e00941af824b28ee0f2c09882910512013416082b9086610ac1438b792a1a1dac8ae803903e229a4a3c921b212a13aca2f942f08a218d460a910f17da206c603435f9bf2006c0128191032a4d14ab68077017202dc1a8843308561dac20581f3051221dc46e81b5073202246dc41918fb606540c8956c839b0a44144819505720b0401e8281039a52041c0873f0c5254341af915d14d2486caad435fa4d210aa13cc077112a10aa0e6c19525fe0a04160803d228610cc3b581cd032e1d4c8fc849d0bb201344578e8d1dce14ac756866284b72e6c5458bf2839b06540cb874b032a00f4140837d0582450c21592ff093a01dc05c80b70816237445781cd1542181a0e6ccc5220a3a340264195832a2aac0e68195078254246d183bb0c0d07a606b87cc839b06545558289052206541e081cd04b61de42168433049e07a453488870e4d07a6a4081e91d79096e0ca83c104b60e0409e8278850f1e34215425b839a06541e0835d04b6092c098819f085610cc8fe81630bae1dac02181f1081618a4a1980b9285e13ac050425b87820a1c12d42ad80361cfc39d8741294a17943bf86490c4e13ac9db428786be0d741b0873f0e7607340ca83c10bd618c409e961b1406013422884791e1e4f5ca3f8c730c6a086c0e383ed058e090c9d595a3115e10ac1128c150eb6443c45188691642301c2b686528487367450f83250dd107360e68243032a0f0413cd3dd04b74bfc3034243839a0df41ae83610e7606541e0834106a20a3c97c86070496067c0b1927f01920bec8e6863328c907360ca83c10c6204f4b0d894107020a3c23c8483087e0d041a8836105f61bc400f4195839a0f040ca82430ef610b41f98e1704b340dc58f4243839a06543bd83c10e9646d42f9875706b6295415a83aa839b0f040ca824312c61dec219825b039a0a0414782790702238412c427987820654121877b0866096c0e689630e8209663058bb484870d4c0e6c1950ef60f040e689630866091c785824307021d0439d836106be24d43bd83c100b212ac58c4243832a073402383c112c61dec21982471e160a044708b190ea6090a0e6c1cd032a17cc1e08195070226741a0836100b2096420e83d705220ad4a869481241e1dec20682790b720ab213cc5f1009a179c13c847f0c5619d432191f284f322bc29985db1b6621cc60189b516261304aa28f2c84b31cec3a0877b04b210bc12380c91e1612a449a41cd832a0a442f381cd0b7211fa0e6c1950be60f040ca8287083a179c1a08291008e0df490785f1081a29540a18101076223741fb88af009a09e44ba8c03136a34446d38df1039a37721d8c19507820a1c2dc804d146e0ab6a9891f2850f0d040ca83c10522011c3bd8259085e) (q (ReplayFast.packedGroup 6 0x1d6374806b00ba009c1ae86912b720a2407487db0fea165403a82c701e60d623edc6e900d60174013835d026e0a3ca4082910bee11fc02681970fba14ca3c8c0d117851a4603589a70dd11a26344869117811e365df8bce89cb1a045d384e48dd31ba42fc806a8e3717dc03546e980d617dc3748b388de31b9c4df86e08dd30a440268b2d0d531b34888469188aa11645d1468988ae11645cb41518ba605422dccb9b16d913f62d286230b7204d427884fc8ccf2f94a858bda80d701ac2f786668c3f186430f8baf1b263972334c2b91329199e07482612a4a335207ec0fd2bd5096e115822916a5096635e8a38847344449698bc2839f2cb46688b38814b288411689ea80d7073c95880b701d201ac12d80a504720d74a408991234d08e611c825886470c8c77941cf839e0d74a40828f05220a0414480a501d21d2c12d814316962e1c080914d234e364406284af08661ddc3b786671db510ce06184d12701073e14481ce86832cb459c86cd0865073e05281cf06820e0432f86690e820d84a748619163d1a0e1088f0a839f0d041c0836105020a3c39f873b0522096c05280e90e960134a5f85db02da073c06180c508fe37f488684d127564e020e7d47f0bb605b405b809d039d0d061a085f1014918a60108c14868303a4164825b014a553c58f90370c4218f4080828f01810c8e36786cd14510b260108b3884b7179c052c289014a096c191835d132d096e052825b064603a41ae8dd501724ac41a18281059256e41634323814a2cd212dc0a501d2096c1ae94811baa04b4061841d0bd62cba164c753144d096e16492b1016e08e4140828f1542029478c80ed05720a44074832307021694ae685eb00420134457825b21710c8e05b80bb0e960df419185d5113e2c72191c025198a4ccc42b832285930a041478aa1004a107c1648b1f0c4605ec3278134859303a41488281051e0b2405286290ea60d02314c37d01d20a44140828f0592107c0528629068317ac1308341115e0f5a314c74b0d061d0a1a0c02114690ab60638d54814b0a2405241c5895656ba052c1c5014a04162fe8606814b0a3c05281cd0702071452a8291050237f4074874b028604140809523004a181c3a78d910d5209f42f2912122924ac41a041cd86ba18a4a5782ac814b073405285fd8ee24bf2052c29101d2073414780a5038a0a046fe874b0e9e1a24348862900520e046c885ad02021aa42fe804c8d53469c06287d32bb117f614885950d524ac405d84af0bf91b0e59886c116591aa62ca8a830ba644d43f68b1e84fb12bc9a09135018e09f2348c04d01d20a3c012814329021a142ca8291050237f434895cb256202e412146918956543415c85328d130984a3f8a551c1e176c1ae837d02da02dc9588663839e2c3a239cfa50cfe1bd4a4d41cd8c0e07161478291050203a43a5841f1542009434281cd0cae071495882c101da02dc396876b0cc60d7420e84730e85198e39486f5004a1a14324860b009a11142fecb31165a1b0474641c5839a0a3c1408aa1038a0d7414786570d0a0a0474c85fd2b7213dc07086e10e3e0b1a32bc465131e57ca2fed48101d20d743a586851b92009420e93e31e5507160e68281051e2a843428025083e03a413085b9009a07143248a0309da111405281cf05020134147841f0e960df46c885fd0172194e1aa93808c9350f4370460b8c9e50f49b045fd8d0a37242e4844f150613cc27685968b730094311850b89ee04d20e6c0e905020a3c5508025052207341ae85b9256202dc28545b981d20a04148828f039a0d7474c8aa12b72009416384d10a17107426bc62308f1134606180b706b110760e091a6878351fc91e83de839b2a840e683810e762c7c34284f70cad0b26550802528fe492c44f8b1e839f073c52941cd95421a1420f82610e960df41648d910e861d3c02688af0bba277c1eb92b101da02e405d82e10e1607349468a031d190ec650d89e486832a0c587432382da192463942c989ee215a156c73f093218a207ec3b116dd03a607485f7032103a607485ef032103a60c883c105120a3c07494f907025204314836101fa0d4c7cd893912ee08fc1278a6902da35b44438e250e52135c26882ac81fb0f04074838106c20a24a7c828f0c521cec3a094810502064424f82c901fa29a4191834123e605b422d82ac86831cec3a08221127503f61e0819105020a2414780e929f20e04a40862906c20b2439d849f0e7e1d0407e8b350e7e090c06180c702da0ab432795ae81fb127c35b80fd1b3e17f2164c73b093e1cfc3a082c922ba29a419189952436369459a43239b6a0c8c8f242c9966a0b2424f80fd04850b261a08ebe84870b846dc40fd8d6e4cf415a82b91b3a090c2158499087e296c26e40e981d20f0420e80fd07e6257416482b51751128e0448914883b03a420e8b6101f9126627686e681fb0f04074841d0eae4be408980fd167210ce9698b1a81fb01bc59c40e9878203f449c8f9b04260d4c3bc819106fa0a3c140874b11c2485412f8b3f01d201cc9c041cd8d0a1ba207ec2890502073400e828f11c2126443b80fd09ee473a07ec1cd09320a2407e837d0502007421995b903220f0416488770d0a127c22d94a509e60f141fa4499839a2c7c313812906fa2cd423cc28f05021d2c02b84738baa030222dc4d9058d) (ReplayFast.packedGroup 6 0xf2e1e4862887830de44c343b9803e0f241c0c3c70c0d0df61ae898686bf0d7c6fb4361809a2c6c59c8b2d08b200840688473166109f689a827d004e169a1afc35f1c4e12f485f435f898612d4714420593e208144fa43418d121fb43638b6886331b0c58d8b2d08b20bce59c92ad165900fe01f807685934ccc01441cda8fe175c44f407594a62c6c03a8340838b19fc3308a1e82630fec7d040758232277a035d13504fa112425495ae8073246c30c401f807201ac316874b206600e42f780e90072007c01085f11829007e098806b003e5204094828f01120d748e980e900720a441448df9128207142f8804d115e0b2438180752562303484d4075852211fc1ae82812b720b1c18c80748263007c1ae83e707ba0b74035948102520a3c0448df9038a474c01c8291051225043a585f1009a22bc164870308fe01d424e8dc91d1901d614480e90e964e041ac80f31ba1007e01c85f100ea00e42f8806b1bf201ac00f8381027a04a414782910502071401c862d026207341798b39039e016a0e6c06b003e0e0409e829107720132098c63d0181007e0358df900361cec01c862d02620df41448361003e07349db80a1016e071a164c1c501d20b22179c45f09da160c522405b8eb6016c44d41c580d61d2c0e291d307020a0414781291bf212ac17941c5807217cc0358df900d600e43a9874106c2481c255950d064a11ac1af829103890d7e00d874b039a13b4247941e838b17bc25585e70e96123c1af4131814e18f46fc84450be6381201cc03905020d7403589411bf2474ca4083c1051221dc34281310e060714370828f0252369427992072b721d2c1e5844502260a440748265020a4d9463b80a10aca10040f98ad70582111c5188443147a1afc51644479bf62f72221c4430eb6226c43c885b0b6e1a3c50343cb836a189c2d784f70c39071601c835d0e9601ac6fc828910ee1a144a0826501d204c44c192070522520408980fd03890c36063918c84cb16ac79841c584722f9a098c1310bea00e41ae828900d621dc0e28131290203a43ed86f904ca15bc0d683e3265637e434281130522250424f94a508a20c345e985bd10be21641e5444387ae2852186c75f1136216c2de8791179109960398652838b01ac01c948106ba03a43a5877d038a09941ae82890e9637e443b8685051e0a044d141c587be07943b7413180d600e46fc835d051221dc342828f0502474c4a080e90e96071409889a30593182c95886e884cb486c193918c838b00e41ae806b23a62504303403980d600e46fc4131a2f2041439d91d2807300e459a407581d218a201cc0390d0a01d4370405b965a2c6c9578b10807301ac132830d007218cc6fc843d0bfa111c8aa871d0a4d00e60358df900d609941868557004e11246d7803900b604c48bc873b0e9a0e04a18870d007633d2098c0e90591016e1448648807309940138daf00d6155c22181c502a61c24250805b063635fc1638289026200e40cd91fc838b112418685570389110e1328443088f12ac0a9444380d6110c144874b04ca0c34224844723a61cec45c444384ca127c0358265087a586c303430d888a37e2132c06b04ca0c3422191550e3a29146fc86091669110e0358df900d60994186844f0cd2054c3a68681004a110422193ab018e17e4235468182a618cc2938df90a9a1a049d546698bfa37e4304c02708860a2437845fda50e13966fc8685295e1262227c0e900d61824132430d84ca01ac186929d00d603a41328df909da00842758be0861b01ac6fc84ed09d6054c186874d09c90c36074860884cb09942fe82650bea0994148830d00d619a46fc8be9089d19a62f5847e8c1702e405d870a889f1d2c2278381051e04a430586911bf1182e044815284cb09942fb806b04ca0a448e9830d0c16113e39f8741089e37e2305c5ed08fd169e342864889b30c6c1ac426580d637e4144830d04ca16ac2d384d9089e1a1459a45a784ca16ac074830d0cd21f1c01385a70886192459a45a7889e1374342857f170a56f438642658f8e19a400d8025004e01ac0748607027a586c31885a707021a0c221860b276e1cec2f2943104364b4413281f68f8f19a4186954716691a0e341816d125a49fa374c9290e1635549c0466985222ce459691110d922cda219c995083b0ae455843b9965a2ce43e38b1a86bf19a4793430d80d637e403a8b3485cf1b74173407589ee2c7a035c06b0dd2017403a835d0e9652a203ac06b0be61ff403a86e900d601740139481051e03a4470830d0bea117c22786850c510c36374806b2902065c3fe86e900d60174074828f051201d43fa8737294a11443a7874b2902009c470802506ba237c2ea835f061a10721afc0e90dd201ac02e802706ba56e43fe80752902044c148813705120a3c0618433181637543818be706be0b1c194872107722ac482c8b7b045a29923fec0750dd201ac02e802505120d7414780e91c6a13ac6ea80c308391fd6a40802711c20d743a59333220a3dc493d87d3234e41ec3b747ed8d8e1b345dd47dd8d8e1b34600471b856a1c9a03ac06b0be61c6c03586e900ba0d743a594a90dd201aca4081970dd201ac02e802706ba01d44d395b9052204dc0748289058e0d0c1aa8dd50d0a11fca5284f30b2e3c0a3edc6f50dfa375203ac06b0bf201d2348c74f1139)))) (q (q (ReplayFast.packedGroup 6 0x4964293415181d20ed48c285a90556367420394b721ae031462f85f725921c2caf78150827b03446a388d9165503461d9800280eb04fc32b8b7080b708a40ea4003852204f403a800301a2007c1e48b39165a1ddc4449489094a255402686cd00b504f607480750006034400f83c9167200845a38a53078e277c23981cf027a08a43ae88a5106210541948dbd29120d8209ec07501d22c2a068c289003e0f240748075078e03445528b2513be2ce4585823115f624cc49783e90ebe416445188690ca2195429b8ea7065d034600f83c900ea2ce400f80e900ea0f1c5858b250ebe229441884130462277a05fc6f50399020612d83cb04622a1203ac289052203a4200808101a203a400f83c706ba000c1e4874b017e1ae403a8631027a064c9cc8281051e1bb422881b1116211845f3875f113621e40db920126362e220dbc75f114621a40268ba517da28b4a138b5a80eb020400f83c901d202fc5f380e90102000c05f835d0ebe226c42d81db036e1be472882df0dba1b6c1798075089e4f7c22883818b6a2eda03ac0e9010202fc089875f1136216c03a42f3800603a42c28633148a11bc22f84470dd906de00181db0e96020435c801f078e03a40db936506fe0a3c15f80a115ae1c9ca6691fc83b7007c1e4874b0102000c35c838083af1d7c44d8879078201320dbc74b00061ae41ae801f078e03a43818633088e29c49cc408181a203a40db81d7052202020ebc35d29fe031c1794081810217a40eb808101d20d7400f83c706f20f241bf8be71c7e135a0ebc0d103ae01343ee911083af075c074801f078e000c040948904c203441ae83790e2a01343ee837f05862e2c22181db1d11075e00f80e900060204a4480d1036e0d7437c8e510dba0f1c1bc862f2be61c74293837f058611440eb910f0099075e1308a2d088606a63ee804c810302045c580030772007c15f8dbd01d20f1c13083c90732000c1dc801f057e36f407484b101a20f1c38781d72402267c5f88a93133628c40d48b5c83af111c00183b9003e0afc0db80e906ba1be472886db0dba0f1c1bc874b1b922f6c71f805908f252943b584d50e59020600f83c901d2000c1dc82bf1b7a0a3c0db835d0df2394436e82df078e1614909876b24f614ac08f845108be020405b8c0d234e22640d08be70ebe226c43c86930fae1c540eb8a788773007c001874b07721ddc15f8e58836f0a44074801f079218a40db80d101d2007c1e3835d06f2000c1e4801506fe0afc22b87290aba2f9c3af88a310d2127c9008bdc893f1c5432a8bec836f007c1e480e90c52000c3a581b7137640ca0dbc00301d2007c1e3835d06f20f241bf8281051e0afc56b872908ae181c491841f22361b8437293610d0a022416e8509036e247a22bc28f1c7e0164044896a880b452c1be94c6879727ac12d8a5c86fb030c171851a81a3007c1e480e90c52000c37a867f2782034218cc231006d034600f83c9078e000c3a586f50cfe4f9415d8ad720660df43034003852203a400f83c90c52034418c8003003e0f240748b1f01c217ec3be40d18512007c1e483191672007c1e48319079603a407e875d1136228443c8405163e2a945988b3716362c2c59680d1220e4bd4228855d22ae2c5a18cc0e9063202fc00f83c908ae2f9a05fc35d036a1bec05f44578796007c1e480fd22222f6a227c28f05020d7407480590f7206c460691a7014247121bcd47f234e08741ef4319800617bc1e5801f078e0f24074826101fa549467442f399f639420e6c67f278101d62db8bb6800703a400f83c90c52007c16181cd00ea18b400f83c9079622bc32580e90e96111c026831905020a3c1bc82f3093e1bb422b8435220a10fc2ee85d50bce43fc23f8f130a061dbc33895ed0006138431c884a85e7114445782f2863301d40c981cd0c5a111c074801f07920f2c026874b05020a3c1bc844f0dda0c62227c6851ba2113c33786112949113e342844e80eb007c1e480e90c52007c161828900e9128689a92750dc101d6074801f07920f2c03a81cd078e0a3c250845788ae0732250c49f06f21144457874b05e6128483f930b013a18ac3b780b7017619748d395af28fe3b32250c5e7129d127e2f391b2889f44d42a495ae80eb0134223801f07920f2c0e683c701d2115c3a5807506ba14cc89a88af1ba21a1405385db095e0974221844f147911ae2e48a3e80eb179c03a43cb803e03a41e5801f0e960a0414783791b21115e3a5848e888f0dfc00f43c197324c745ed41cd803e0b0c0e6437b896601320e6c01f07920f0445783c7039a181c0c9845105e6007c1e480e9039a260c3338be6839b007c1e483c1115e03a41e382610772111c026862906f611ac59c89df165a2cc422180d1039a115c588446b915e405c22882f286f71df43a5837b027e04b484085c90b2a14cc2ec8dc9198a1a1c9a14447877203a400f83c704c20f241e088af0e960d74223828f0c5211ac51e844328fe50d48d38167011111ae3a5801f079203a43be83b9078e0f04457835d088e18a48408595009a098423585c529c611e4333446b82f614cc2ed8443089f4444509444786ba1df43a5813f025a17242238c15210202242ca8dc91825029605289c0888f00840269081011216546e48f5088873b4c77f8dbe878303a400f83c907720f043144401803e) (q (ReplayFast.packedGroup 6 0x44c429544a98b5a46c2252c0c3018a1c32251c0170366048c9db449f8dba1ca224dc0ef1225126631980971c65113e04d863323fe113c0f94091a25e1b843738091124111e60d883e2839b0734370447589da00a2235d13b0051118613f828b169e241a20ac4210e7a105222fc6271c12030222bc4ed08be1a149ef444f820252c2223ccdd053108ee3438685118e1ee422380490475111e34386850e7e18cc1ee88c70dbe14b2210c4ef239d105631984ef271232440da88e90935104e6fa81c686970d2c1fa43e99d1e1a8c75a43b385b60fa41d9836b120d101627786250b5247349509005043610142958093019215bcae944058e3a574c48f4401923e337a1ffc4ef08360b9439e806887d30b6ca6d87011ca10f1e0018d9507fe103488883e9078d0ffe6ca91110d920ffc1f48abe87ff444435f86c90796180a1feca9313022a6a1f4c6cd0042013435f8003017e2bb21e5c00315e6260457643c980062b9a1e3c6c915e508164fe82048783292c64442658e8a09921dcc62313cd0ed600b882487671a1424c43ad804610821b6c00306d90ea6001929a84a70f641d641eb881a286a034c25303d601a21ccc0c72bf90df620d94ad09f10d863bc855486bb03b4a1640718c9e01c217dc6790dce167ca7042f388fa11a44c642c9934600a43a084ab0bc90ac61f9946a854f11d423187b8853706c49eb429184560a6a147d21d21250a2610d80c884af1d4c4334245848a095c2b74287831e1792142d4ff069e1ca2140c77b249d096e3108618847302dc9f041b7811e40420b2c53309ba01320a8d1050249050e3b5950682731ea48eb87b4825b44d49a086e4824b44ec78040e9aa264eda068c04305f501d639f891680d71cf4370405d943a0a1202dc0f30b2d007e91c86028007000c739874b00b60f242f8805d1bf2007c1ae82650512054200fc05b0792017400f828909ca2cd202ec05b0bf2016c02e80030e961d3c1ae83c90502520414788e10e8601d41448291003e26cc4c883e3253e17d436f846b24f50176001805d00d604948c2406b80060d6c02e807500b61d3c1e4816505560a248bc8291003e03a43a5828f02864a7c2d6876b00d615ca03ac5eb00b50176001805b079245ea02dc05b0e9604b41ae800305020a3c48a805d2c12022460a405d80b63054001828f05020ecc8bd88e10512007c02d807500ba2644143409d8af644ba035c757028603fc1d49373080e088404e941b00d61334267852e80b30b2493d4057a15e42944928e8c803f1d2c068805700b20d746fc828905020a3c09c801f0be233620a8c68510ed04e602b80d100b20a3c140835d1bf2016c3a5801f122a1a1460a405980b22cd2094c3270451016602b80d10e96007c1ad95df027204a414084a280af034402d805906ba5204144828f00ae45340a889910bf230520a8c05700b617ac60a405780b20d74068801f051e1d2c14089150eae05441448b8b00b603a402e8057037a40dc1f182610dbe4a843b5929f0731054606880592902044c1ae8289051e0a44140874b080a007c48a87570d0a2a840a89179176e2e645ed8bdd13b62f920a8c05b17cd04fe39b8739036e08a202ccb1f01a2007c1ad828901d204b4953875100b20ac40a881652a9e0aac52a828f20860b343b58238825b016c59c405981a2007c3ab8b1f06b61d2c179812d027e096c311805882cb007c1ad8a550755049609282a70556059206cc68901b10cbe15382ab04850bce06882b1a2f6007a13ec73d0d0a120c2af425b98d64ccc42b4207a6ba252a0f2d1190e49016e144805a827b236c76f8de302e63cfa09bc56913dd016e14880d1027a016c726801f0eaa0abc292405b827a03443a5800306b6081c12d9481229a0a04147810100520df43ab9333164e23041fe81e5080a016c312891f0a4d016e00180d104b652041ad8207229a04f40f281a1022601bc074827d026e016a0f2c35b290245343a5887703ca40ca13ec2070006096c068948106b64534147806f132217dc5b5425b840e2cd20b2c75706b603a43a5828f076a0594a5b891511c200a422485e48473246c114420780060344103828f05020d6c3a58757122a0eac3428aa8840f0a041478207000603441ad874b122a1a145b8917a840f0ad400182ab051e0a0409e835b01a21d643a5820729022454044810107be0f8c1ff8da10e361ca43bb8c2b0561081e3a5828f00060d6c1408915056a04f43ac820704fa02243a5835b122a3bdc158865d1cb1081e3a5828f00060d6c14089150d0a1cf46ce82b5055608e409e80d101d237e43ab835b14aa410ca5b84070bca133c10387288473017400141118ade1b8a02ec35b01d20ed48c2816504720aac01281250b5a044402e90d684730a3c1ad874b230a0a9c2514229a1ae52dc30c41db805213dc35641d5811225ac01441cfa2221c5202cc2811236142c02c41b7864e0c7c371413d80060d6c0db813d1c9a19fc6f7413d800603440db950906b604f4a408281051e04b40ea81cf08090756068813d290206dc1408113026e000ca84806f06b603a40ed81d52295076e0db862301a204f4a40828116e20a3c20f8113026e03a4001950900de13dc30e81d58342016e3ad889b0fae44445478a2d00b62d6a0e7c0891bdd06de00195df022606da0e6c5592b5d06de03782388327) (ReplayFast.packedGroup 6 0x213402582510c42184c24d896684a3190412d82831235087e2a3915b0cf248e4128884d087e09542c787770b2607ec10f889f11860e060dc8c5a85cf4adc393425585ce09548ad43778e8e18da173c74722b619e491c8547109a012c21f863705061d1c8ad86792472151c42681fb0b46094444f82950e9e002c3a981a10b2e03cc07690490d121c3c45e85ed0202041c0de8003051a4e041e982e70886000c1c0837700990e0658a8a5115464dec55b43778d8e0ff49ed83ca85cf013451e89d90d8e1d6c44d880d06e2272a14ac7432276043445e4251a472012c3a3843f0cf2094414a8255068a183c31a85d52886219c466855d16724eb46ca8ade852b1ddc10f84e284ab135491c42518a8e48e4323884c81c7038c14a424984821a6433d8679243e1372120d239237903763b880dc83ef07dc0f981012a5107ae0b78a5703d608ac5a6423d93c608ac3d18b5083af0abc961843d0096229a091c06f222102fe1378585017e1a7423780430a5214bc9958254817f161405f40d184de075c01e858509321a7405fd3b30cf2255a01ec1d70bde034434e8047008602fc13781d70d7a53b409185f50079048e3bc812303de495c0d688d11856079637b872482471de411f824f0c1100f6068869d008e010c05f94ed007a012c0eb81230ed21dac8fe9513041e0f6c61585f72b4e0b9a091c6bd017e53b4068869d008e010c0eb8123017e53b435e81d7047a0ddc0f2423d849208f20f2c003044a1af4068869d008e010c05f8edd00360794aa3825129da00f402581d7045e0a9c163832906aa08f4a0b824112261d7c1ef889b0e7e20343708b850a0a41641b88aba847b1c6411e857f0b890dde06880bf06ee0d8ca76869d007a012c0eb941704820f7c10789131856569c7a982e68483034434e8043008e075c12091c50a6a1dac50c42e789ba0b9c3944377817e1af4a7680d10d3a011c021812303ad0b9e6d08dc8854f000c0ce83d284a3034434e8047008602fc76e8be6824747f40f781ad185628641aa85c4817f069c06881d729061dc459c80bf2ba103463a386b903ae1af491c84d503ae1af491c826f01a20a9c95b82e70e51034635e81d704de48e42b8846302c20f9c18f925702461bdc128876b0e5a0ca4068853503de044c00e8bfd0bea0e043c58411105620341bb8af487032d9c96a8b4084a348e42b8804b0cf21d1c3b78f3701d2465ca0c8251016e084ca034251a18215bc1c983a10789048e39287290ed61de406880e903e6048c10995a6848309bc92b80e883af075c3168777034e3d1c34e801b0096011c0218cdd1dba3bc4128824107023b745f143818eee40cc0f2856f1c39075e1c0826f0d7a000c0eb82e1034e02e406180c7242e1dac2cb95b10d3a545c6cd80170826544a0ebc381001653b42b28003070209bc2668d9b1dba075c5f346c3a6824aa43924565870218cc2b2891f001606b4a89869c8d7b21dca41456584de255c24c95b10d39079636e81e487031dc41c081a70e8a52ec88b85550cf248e4a2a8481087a45441a286b920521dc43a292fd057e1d8c39685e527c63e4a1c0c771034e17c41c041a784de0b8495b81a729050e0635e92a70d3a010c023803d0096006c00b87710e8a21dc16e8555222e3b749f191192a8e4aa411786c302da4bf415f83cf285a10240788381088604f4026835f0aca103c356c6ad096a130c6f4456596861b045a2438193f628b410283810aca1b0450446c3aa3a0f441639179170a395a35ec7710e5a1aee15f92fc8d3b09bc00182988843408c39f841a8123189c2778421192223a4399873d0cb20242133c7e907324aca003d2390d16403480a8267000e400a133d239202a5384137804b0cf2334c1339015247210fca70826f201a012c33c868b2016334c34e93e504ae0a346ce469d8316128488f8fe10962401c188869f0e2214e437786d310d62232133c43f1399001e2a1900b19a6001c6f282b91fc20b047fa8c75111a375c25884b9200e03b42a3911b0a2a3fb49298596800f1a7425e80070da61c4c3888ff5200e0ad467b8fe1177a1172003c69d0a86220c41a88370f3a125c0038faf1fc20ae415a8de529be3fd2007d1b7106e150400782668a2f145c3b746ada02612f46f34695802e3c12348d33309f11a3ea0b8fa08d1302e484846839dd637b40b98f488d034d14a949143281919a63b591fd03ea083ca9346678a9a1c2a330c8850d75195e01180170531194e7c0921905f919264a6869883571d5c0d546398a9a56ba254c3670951091633c82452915028e4e38a05028a275405195871381182661585c48bf70a0c3a386790bf618222b4c5a90ad118461418293138918261418c7b28c622f491c45698e8e19e42b442e7a22a1b6c17394468bfb19e49c445fb86c61a6402589148b97247c297447b951e17ec573446788ce11ec2e545fb823a2f0a2e2c56f0e4916e659c956517cd16d604980f48b5b11642b2459f8006167c95241ab86ce06aa2d3c16b042a50922d2ca730b490ac617e826f0561167e1b380ff09ad160e57886bd15d515ee1b18d128ad313bc45c4565a5e61a4a299c04d25b21b2c7f943818d2a21fc43083808a17182c26c45098ed610ba276c5b917ee2a2c5c744e5941a00a20c9c62f03263922270d00509de073226bc2af1529133602382988967))) (q (ReplayFast.packedGroup 6 0x13ac48340f5844a13bc242844b09d6139c30986250046005c1b588990fa60f8c2b1834f05a6024c2c685cb07fa1da43bc88ff091a18dc3ab816901ea1a5c09282c305722c22246c36b0fa6005c01188990ef223fc3bb8261091a4a2a1fec0170c4a3d1c90983fc891b0dac3e98017004622643b4877911fe09848cf86370eae1a5c2fb8ad2844b13bc24284eb09ce184c31a8625013642644b28113044a08541a7930f229e544c16980290a1a172c0958451179a16f442d886f0ca22fd2242c4850c4a48cc30b87330b5e093c04c84e4849f1894474887b0966093c48f448587fe000c0a444818b8e07ca237c95129b5115e8a395aa8873188430b869921ca1454a969005067d10be00189d683ef4d140fb423384663bb432a412382460f1a0f1c0410202078c0a04299804e006c14c41b995c206e2216c62b0ee50ff66ed8e1287f708bc192871a87cb4a0473a43d999de53c452443cb81720c6c93143bb87b251aa0ffc89303fe20021d8c6dd22290e4e3b892fa87030b04396425984b229d451542598d7e09620eec0ff03b90696001814481f703ec0d24377993a1dba187c91f10f50ac6158842c85e3026c6fa82f1271257e439f87310e6e230212dc1b505b6096a178c1b30b62548a165c41510ed09b613f845e84c70b2c4f88a61022e2b1211ec23d2b1d07ae0f583b084b7372c6274255928e525c372425185ae0b7c178424f85a60bf20edc1bd03b505860b0800a8497045c1158b7e84770edc8ec421f967207861e38b2c83bb1724a5841b98b062b92033c5bf0909004e00c95408023150c35180670026004400287f7092d053e58383c71601044614686790e8e029c3ab8c7b18b616ac45c8fc718b5034e4578f10814f0fcc1db814f01a6403c3ab80a71841034e0a78a4716be480c16e82df17560fcc1dd81e1035a034c0888cc3115e15e422b88c725e104460f080d30c662eac0d8814f076e0d8c90182df07e60444216842b0ed2077c3ab88c10a5904460f080d30c66053c1db83630006480c16f83f3278a1d5c6a290a904762454088874281a7034c1f983b7037210aa069c1e1077616e45d581e1076e36640ef8b5f029e01bc06985950962135415c9111216e429471184391d45034e03783b721720d8c1db83f303c2092c821920305ba2eac127891303be07740e4814f23c20eec10f8da10aae37bca1a86071a76319c69c8c870962034a10fc5d70bb6156a0f0c36316be053c1db8a4717560fcc10f929904a21b84a6585d703c109461db842b041e182c9e2825e843f0edc0dc41e18e7a1cdc30b8c20829f07845d5920306c6053c36f95650ed20fcc1db93c5043d090691c869c843f50d470541e186c60edc1f99043029e1da490186df06c62eac9938faa83730ad46cc414fa4062d7c70a83b705ba2eac1f9842f085a1fc41a888e503720edc1f9842f17560e0c0f0876f1a92350c69f8d331a8a1c440a741b987e60edc2178bab085a083c42a84f50a9e480c16e835111ca442c7d59050829f0c4c2a29471266d052e12780c88287073430b40598052441402c4111a4c2025c2e1852c813b21ec04e91488147098477040738ba64d2a01ec6592945001e10f82511f8e01cc27f84f9247202ec062855300960bec2e2872904de4adc17a82c1007a1de42bb94f307f60afca63819f2a4a001a039cfc7043e1d1c05187290aa62b4427d86990dea012c039826d0c6e0aca039c21f01461cb43b587710e522b4434c811108e2002c7e382350aa613ec37a8073009620ec2d98251051a227c31a84710b460c3c5878b31164a2a945298b390d8e460483a822d0ace2cf2088c21f014616cc3948fc7046a1cb43b88ad10d32012c41d8111090201cc0a1814b08a21dac1468c5b09462c6c5298e7d1571052e1e9845a82871a64025872d0ed6053c46685d50c31044610f80a30e522b4434c804b1f8e0dda039c21f01461ca456886990e5a1dc4039800b02220a34985411184a2087c051872d0ee201cc00585b30e523f1c2a984fb0dea2b4434c90e5046a012c41d877f0bda09842e482fd02220b0c0018b0f154a2cc452989df164a4c1471d86c7022e2bd2088c0f507020442039c21f01461ca47e3855309f609443bf8c5b1c1206e42b785b307260a340398b8b01e9028e7e3825102861dfc30680a30cee0ad40a586f527c9052e27d85531721028e1a9814304a21dfc7e38da906920f2c0a1860d1f8e0ff412d8381029644d405182408297052c1f28fc704a2087c13190e528f62b4427d802124be0fec12a4263843e4fb4051c3e502964adc12887470d2e000c743919726ca0b0415f94e104c619246d980210145096e1f282b504b50ff60a1860d04a21dfc7e383fc882703e440143cb82861834128877f1f8e0f2c1fed23318b50f2e1418fc7256e050c3068747232e538427d80c5017646f43b787791d0e4ca415a861504a21dfc10f802928ae141caa5810702f611c412a802104b70afc1d2425585820afc0cf8db3156227e2111c7370e7e5344a65414384463f1c39e8679279a050c30f4223843e1d1c12d919717fa096c38f8fc70aa60384872874726ae094412a8c5b11d6059c11183938bee098212dcfc7043e1c9412d876b0aa218642d88c5a84b713ec33c92390dc6012c2bb92b684ab191c2a888ea84a3087c3bb872d0e4a12342a98ad10d32) (q (ReplayFast.packedGroup 6 0x37bc4c386870d0a00ec2f380a50bd2010481182db0af6146c09680a7005205a412a8ef6814f005c02593292a920702020c5e9007637bc4c38757014e18c431183fb09520102053c5eb0bd217b4052803b0bce37bc3428687130e1d5c2d087490abe1dbc025827d014e02d41fd84a9005102d62d0855f0bce026c8ff88b1274e47acad38ed70a55029e202877c814b17b44c38def0cf200ec05385eb0bd202940b487571abe0edc47888af01a63df4711817313bd02966f780418d0a241a01dcdef0d0a1a1c0018757007616843a48127016a04ec27d403b8bce1d5c6f786850a1a261c3a485e90bd6171c052815f008237bc34289871dee00ec096415f800637bc09584fc814b04040b4867905d63cdc45780a5044610341c188a929ca41f47be900b1f86036c3de87c110120cd4180830720ba1b6c85e403b8eae37bc34386850a1a04ac2f38169024e0b5433c89870e923bdc2f485eb0b8e12bc05d80c5228e00ec0af8f37115e0f5a111d34704450f5e4ef83b707ad057e0b48757080e057a020c2210d0a1a1c2038f810ca64dcc90c80c700824cb449b80292b3604ac500450d8b421d2481185078202242212ac5a10e92141c81182db04aa06f40bd804b0169141e11084071f02194c9b980c7064e24dc372890721a206ccada44fd8eae1d242d085ed09f605a439f815e89f729cc48444e980de02043568b92814b0edc8214081810202920d2c4e90b92069227cc323009913a60118025024e17dc8a88695002e008c27144e58e8e31ba271c74708ce1a5c48a44cda0f2425c2079002896719eca5244a385be1276643876e893702e491644998106092a029c0532a6d02f61f180bd07c1125e0848f16891b1b040264485836a0d8c0f983e305f2453212cc6c1181106e612c80030372046c24285e9115d12163c68bc5178d096612c8a2f144a1b2460844538db61c1a225c86f1dd111067a18de702e63b92201c5c112110b762f3804d019e438c01a82dd0b2a127472984b721ee176c57b8fa301e605d40308793236e48d41c1946907a50b76871910109820b0c729425d85ba077c12e43d380060f4a05fc0bf202a1de42018006887301bc3ae44359d2e1a4a14bc6ad052d0f5637a83d485bb083c16e40678882019a20ac2130b4d0fd62d183f487ff039c88e4091812210521dac02307690ff637f84e885931d4c1644287850e181a02bc4b100ad09f633c827c868312c41a043fbabae576a1fac02509f90fa60b98f9c87ab1d343b891cb0b990e7606384f886fb19bc347434fa2c20ca6409886126290c3e1f48ec085f7314c173cd79096e35aa16fc9d5078e273a16ec1df0a250b2e3018c10852f407c80c84b71be1098e08b8a8481eb478c4eb408d81ea0232122c5a3205107960f2853d0a8a43aa0f2d0e70a7e43d20c9d29f07f50486810840f219502360468be281cb011c0a0408d8d6219e43a38003011a1ae407283290326551c80a841b0e422e2c34c82c100960afc2f385f3028a17bc92284a1086a2ac41318c5702423c341ce8f088327039404681930c4240dc0dd845311d5064e3bb946d0b020792072c6790eee4934072946d01eb1d1c92940e58eee3b546de80e5011a000c2f886790dce405416e80f50ade179c34c804b25064e040c98247048a0f4a0c9c11f297a4e0208fc3f7086103d63bb85de81cb1d1c046867906c64dac993837d0bf5023633c86990bde1ddc046867901ca18f42f385a9087103963bb82fb051a069a05fc2e729c10236a478ed4808b03d400180bf00b2023400c8363229601143098148808b02fc02c8625008a010c29640bf808a16a414b408d817e1dc43bc862880b3000c02280f5017e1ddc165834f24f5011607a80bf0eee0b2c3b480e5011a064c16f83f5008a246ca9181bd07b6175402c40e5817e1dc43bc8625061e23a41ff80e5008a0ff429540e58c4a02fc18780f50eee0b2c1ea8769089621ec08f80e50e5250c424283691d09121607a830f017e1ddc16586250896047c43d80e507aa1ca4a1888490ee21de43b4891b03ae18a2225c3ff0c4a02fc18788e90ee21de41fec3fd123d0ffe07a83d50c22012c34e430f800603d405f87710ef213ac1a78149003244e4187914a87eb1894277808d11d214ac16e891e87ab008c722434f817e1de43b480f5029216a432384ef09d644e42c592cf0eae469a0c9c625017e13bc046961311d20b7c38e8ac90add02fe07a8193017d093e3a391da8327189416581b50122093a05fc6251d7a03d40c984ef011a0f5434e80bf05324ca41fa430f86c618a2127c76f0e6a45320c9c34f032603d43128ebd03da0a6489c824f04e709bc527419381ea07b43128ebd05325784187874902664ca40c98c0f04e618dc3a7862887eb0c3c7098526869f03d43128ebd03da0a640a495f12bc20c3e2c28e1323ba14b20f6c6251e8d07760c181dc83b7175c0f6409d8ede1cd41ee408d8c4a13bcacd94ab0dce1b940ed81bb0e7a1be42b7891f0c2e023404e424f8ede1cd41f140f581ea1894127876f07fe23a42428e87069e0b4c17c830e869f0d2439a82fd07ba024c244872b0afa2f2c1fa8628849f08943b480f50c4a093c474834f07fe3a1c3bc809301920ff6998862887db2d9c5fd822d15390d3e07a862507d9089607a86250ed2093c474809305a60fb406440f581ea) (ReplayFast.packedGroup 6 0xd4313898b011226ac04d808f0ad6257a047c07b00fe01f47e98fb505ee38547de8fdb0e263f62044d19d254100d601a897f035e06cc069808f012a022437086e705b2248422f40e18a22257a052c089083500d604d877f006a0292069c1b5125500d63bf809504da1dfc04d80350efe464c33587450e9e4f0c2f28691018a1e1201ac09b006a02540d681b11e5200a2053c36d0f49029649581ad036a3ca427f407580ea17c44d7409385b60d2a03ac075012625e400185f90eea1d1403c890d11a617ac2fa8961128a046c052824b12b6445c47b40a580fe01e4053409392e601d64d7809300061dd43a280a526ae01d2052c7751c6e038431280a501a617e446740d380f601e408e8e2b0fb221742de85f50bf2262446540a58bf2275a049c0030eea1d1403d8079012638dc9ab8625014a17d4069822b0232074c2ff87d881a701fc03c88e711da23bc08d80a78ace11542de93bb0a1d029603d807915be076447c40938eea024c0708bb88127000c3ba874501c201e4485824b26ae23ca03ac5f9117d015e3a48606808317b41e9403d840e1a0a01dc53d0c7500d6013868705b2049a006c5e90bda0a342f5804100761d5c2d0874900ea024c006812502a23314aa483b706c2015a006c075051a010401d87570b421d240a880930c621d5c02080d308c20b0c3a48cc51826024c3a486310eae00ec02085eb051a01d4096846126664a1c6f785a12a92179c2ca93e3001a01bc608815b0149003604987490c621d5c02085ed01a604b4001846126664a1c2f385950e1e33142d09549056e0afc161838305d6038c01e85310a9631cc1c8803505f2078c09c804d009e3a04053835f03fe003484387cd211900d62f680d3058617ac3ab804101260afc3a48631025a11849998cc501c6029c01e854b18e60e4494385e70b2a15540af870f0b42552415b81c907060bac01a813a814f03546e3403d8e92024c3188757007601042f585ed01a604b42309333057e0b0c66280e3250e179c2ca855502be1c3c2d09549056e09fc0e4838305d6165c065808f036e029c17e813b25b60eec01e8035809a0d7c71793370626151440f882710461e8441488070de60a841879087006a0212096c075051a010401d87570b421d240a880d3012618c42f680410eae1d242f3941708c24ccc66282c3250e06fa069c09300ea17b4146804100761d5c2d087491bde44ec0928151134211242f39549250e034c8a19417037d034e049828d0b4218c43a48757008217b489d803b00ea05446f789a1250e55242f38125089215cc2f580d3025a01bc4578c11014a2bf40add507090a4cb405340d3a5624d146af82b9291a02dc05d81f3074e076ca3c828500af015c5c6409380ea17b414685eb008200ec3ab85a10e92024c6f7913b024a05444d084490bce09840ad80032b2216942af817b0ed6034c16092b1268a357c15c80b9017603b417e8fab0e5a1414229838d07b2299a069c26101a604b68058e23215e42dc09690a482b7024c2f687490b421d5c01d8041051a01d42f581510bce37bc0928449227626841618261057e034c07181cf0101038e8138df12032407c0f48ffa81a7098427440b5852e0132049c075032217b4146804100761d5c2d087491bde0544ac8803b0b42157c78f876b01c501d614582af0b4201043a4925d0eae44ec6f785eb038218bcaf981c702d206ac6af83af115202d403a80d30bce024c6b1877c81271d243ab804102d20ebc31781ab115217b42f382610b420afcaf9925d227617ac01d83830efa549404982f928d608948d04093820203dc34d82eb07c6024caa581292719024e3878f59126e149c38e8093040607f47994093812637cc6ef8deb1bc20ccc6f1409381263f747f18feb1fbe0c246e7409381260a8c3f591f1228220140ad8f3f01ae0cda049c30306223ff203ac0411bde1d243ab85a1227649740e095f3038e0abc0b483af0c5e06ac45480b50bd600ec2f3855f00ea069410c8093037a1df432984070a465042049c21902d21d5c56a81c326621df448f852b0126358c5e540b582d218bc2f680410b4204ac1d68b810169071e02088fa83831684020874924ba1d5c14684830382157c48485a100821d2492e803b02020ee45f141c180762b6a071c23b076e0d1c07182b0834b1d5c0b484a907760eba09dd02d05ba3b0209cce0d0272380a096c0d50f99034e2d087491bde093447e81a480af22bc02b40a786920ba417e404180760d8c59a403b800600ec1b28367008204b409d80a70c9e00a42f3844509e617a40699143037f41240b240d380761684053812d06ca0d9c014844509ee034c00180410bda050431881f3027617a432785e709e6023c2cb93451825029e02085c900761cfc1b28367025a00a4a5285d31d72029a0afc71d0b2904ee23a80290bda29cc232928680830104096d329014e00ea093c6e313261b9a069c36706c64ea4a0d81c6808300ec39f836506ce00a41b1804101a60fd458f40d38b4218c4aa481f50c9e0be437340a786c62c7a052c25916e9010601d836706ca0d8c39f87570b421d240148041043605aca0d82c90bd210f40bd954907f5010601d836506ce00a41b1873f000616843a481bf0bd218c4aa485eb293e075c020806f18220964586404196721d8444d880d06e22ae201dc7570b42))))) (q (q (q (ReplayFast.packedGroup 6 0x33c2ed90ab1e2602f4789818f0a6e15046b980af0a6218d4070803b1caa50d4084816d23ee030c86382772096129436e906904d60242070cd7307060e541c78169209650d48348ad10962017c26e851d07ca3aca05ecd7300be174405e838f1dee235c12640bd9ae602f401d8e55132a50d205ec5d1031e017c02986a7021213741b6843f0fc202f2067c5410a6e151407140ab8a8214dc2a280ab023202ac067840d0a821514175818901c2133c8589021031e04948fb8121057e423a092c5410c6a07942a2801701fe00d479180331d6d047e2ed81e481c315042a282eb0bb6047c75b91b901c1047e2a285410bb610340c4902100663c8c00181dd01c3436c09690f6819f02ac2a28cb6815714f42a085370c6a047c09280ab015a0bac0708f6b1ed2133c89a869b0d5e3dbc7a7932b1eb61f948d78793019e3d9c0188786819f3da47b584450a2a012c92280ce81c314c417580e11f1a06ae26781ad1cd646e40d541ad899e32b417582ed1ec209bc6d089bf0356012c0ad41ab9f3204b47c3415b887a451443340e185d6038409cc13926563d7a09cc2eb05da054473440e1899e111495491450d5e056c36e8525241a04e409680e10a2a012c922859482b70bac45a8dcd2656038409681399eca0bb473740e19cce0bb47ae40ab824a047c29e85410156068c07082eb265604e42ed8c46827310340c480e70166176c09c9002806705dc01940ab824a047c206853d0a8218d40c4815b0bb602ac0bd41a189860f920bdc2eb1b423fbc80d8ff705da2b4428c8e828157063c2ed82eb1b4205ec5688e550a2a14640d0803b0e0a0e0c09c905521063a5405583e5098642320bdc40d211204e4193905a82b7056c2ed840d031e062429e854119b6406c7fb817b286a0e3c08483d31f2617d42f884a527c61b7428c8fef05da3a0a0d2c1c907fd05ee0c48cdb031e50d424b838f1f260f4c2fa85f127c6407c28a812d202504e620781392189056e2ed840d02b614f42a0817b2112103c862417b881a056c2a081391a4905a636e92888273103c09c415b831e0e448fb925b021250d209cc2eb02723a940a8c043006904e617582ed2656417a092c11f0a7a150429b85310c6a04942ed90ab1e2635cc845818f0ba217740a88743021204ec8fb813882a310341758da11caa41a438282ed218e3acc207825d203904ee1c78109022904e6863840f203904962068f6d1ef23e547c78331024a1a943558f9d0b9e129c0968f8919620bac99582951cda43e444f933a825f1f949958f62825b130c02641259f3a32c47b682eb2bf644d47c484b10bea17dc2ec85cf0f120f4c3cd806f0fc61b5c345932b0752010c736411f881a14dc1758b85023e0afc7bc411f85d62e142a08537057e176c85541199f3e038e2ed90f081c3176c83c40cf9eda3dac7b484cf12e21652055d0351ed23ee4029c3950077063ca3f403381c208040e880cf2bca1e643ea82370c9a1e4c432881d23ea00cc249840d23da1e3c175804f0f2e0464055811f025a04bc092805301c61ecc36e803b1a4d014e00e80531156150465285db1a49049600e8b85057633fc02988ab0a8204942ed8d74825f080406781d10f1e57943c98033092610343cc87d5046e19340708797023202ac08f82eb1a822e1468d412d85d604b45c282bf1a8104b6684830b1c020fc41688541070609a41358d251b5e038a08fd1f505d6352c6988ccb023e345c18582d1056a09ac683411f803a362c07983150576341c02988ab0a62049410b80c882331e5c07081d12bca08040678793236e1e3c17580330926013c08f82ed06563b8c3db812d023204bc1378ccb24ae356a08ccd0d19720464651412f84de4cac6a89257198d04b66a58d0b265634f208fc0e10402074406795e50f321f5411b864d0f1e00cc249840d05d6047c6a08d1b170a352a08fc20103a2033caf287990faa08dc3c7803309261044416881910561fec3cb80e10c9a1e4c8d791b7081a047c4d483890f520bba092ccb7170a32ca08fc2eb070e104c07182bb194a347c65e81198722063c10e947c81c733b467f8b851a0d038610095e50f26219444840d3848233ea04dc003149502564ea806f05bd02461858fd6811f152c144408987ee06b408f81f103e653bc96283e080ff57cc0a2807d813652ca03cc00b149901d60ce867104c1007603a875f003901d6001938b123100764bf807d003a26bc03a893d00f201fc4c5407980f233e412587d911c645a45ff860512dd01fe14e89ae803b0074481407d8006246200ec9af00ea17c400e897e80f7046c5dc401d9266007443b8091127a262c482807f00f201f4a8289ab1cb61ffc42980e0806b146487e401d92fe00d4044825b0bd606d473c807b00fa01e473882d705a600740018edd036a39e431381f300f601f403c8e7105ae0b4c75d809521aa4f3404740958e3204bc278913c803b189c0da81f31dba0a3427384eb0e3200742f5808f042a137c06491830bea2e1a047cedd1c124a92044c5eb0006022401a808f035e269403f807900fa13bc6fa82f125e23a4c41e85f9089d023e73c84ef134902263138e87006a262c04481f31356257c73c807b00f224ac2b584f514b639ea044c92b0112184c01a86270e8a1dbc03f80790eca3a7a044d42f09ee06cc4834035806a54144bf403592fe) (q (ReplayFast.packedGroup 6 0xd608e8bff102621842db401b93a21d2448440198a7a150429880ab00c6024405780190036068c07982eb0636000c5c285db118638b40598217200614247df8db71e12060c07f954d03e6039200dc2bb0e420c6c2ed85dd0f49006629e85410a620bac00d85db003200d40a88058806b1504298853d0036176c0678035071e014c36c9434806b1504298853d0036176c067818f05d6006402986d90bba00d48fb803b02da04542e880ad016e030c1f080d30e3a029c33340d3815a123c218876f07a617d45ec40ad8ed210c492d403585d6005c084810b006a01643a140538bba150431a85310a7a006c2ed82eb019e006445a8059015a0c940298e550ba250d4084827700060db47c98149030102b629885410a7a006c2ed80cf05d6006445a8059015a1adca1a8109094a3e4a056c5410c6a14c429e801b0bb60bac0678019116a3a2c6e680ad1caa00ec1c180e101a6415484681a12105038675a8e911d5200c4261928481a718d429885410a7a006c72a8217020e2b44281844d0e7a176c06782eb003222d402c8dcd031e02b401682ed20d6418c48487891df21e5401980d30f4205ec04380f10392097a069c5410a6214f400d85db05d6006445a848f00b331c468782ed1a4500662ed8da106421b741d882e30f6600640138501046a016478a87ce819f0bac99582eb02a2311a00dc1a30bb6422400d801701ee042408581071f9617746b882eb0e86368483382ed1d62039c8dc92590166434c0e490c520ca43a43e891ed0f11006e2ed90890036034c2ed90891ae20bac2e885dd019e419c1768eb1008611aa067c5dd0ba2063c8fb85db1ae2368419080cf2a7e3e4cacf901b12b205ac7e5848f01c657d407093e281c73f2c80d85f507a610c46db876b1e364fa40a240e19ae21c7488b81451b6e3c6a069c5db1ae2063c17585d10bba179c2f485eb01a6419c6d083212a7e3e4c8d295f527c604cc1e940d39ae20bac1768eb1237251cc4848f1e8037038400d8027083e176c6b882eb0bba179c2f480d320ce36847c994a508ca4f8a070c5db1ae2063c17585d10bba034c8338da11f26529405b84d5091e165c30385210eca1dba069c01b1ae20bac1768eb1237212cc1d440cf842220f2057c09100c602ac2a085450c6a047c05780cf0a82151417585db2162063c06980e10312408409280e307a605b42fa85f12be9038e2a285410bb642c40c782eb03124084092838f072e4ccc07181511d6d038e2a28541216200cc791840313a103862a285410bb642c429880e10a8a176c2a090b1031e40841db803b1fa20bac0928db71e4655344e8848124f9038633780f1084e145c2cd40d38bb6423c38780d31e4651a40178189204205dc1e1904f00a636dc7e840d385d6553475b82ed20da034493e40cf819e15142a082bf2161033e2ed8090815f176c6bd40918a8a32dc031809105d614c431a8f8d099e14f47bb80af03563daa05ec15b01a502be6568b850e4203cc2128f2f0edd0246031854105d602446558f75015e3da45c287ef0e42109428b848f047102be17581388123018c04884cf2269024635786ab00c614c431a84cf0b9e024433780f11f422f6437e8e3d0fe21862048c2eb0156018c04880bd0d5e1aac34d80af019e03847a640cf805e018c05580af05d6038464f8f3b01c6033c79e40e3815a0bac3f291af0f2601942618f432372397c15f82ed1e7d03860bb802f2bca00cc2498793039246bc1ff8c591cc21f940678e62817b00bc05780bd1e8237fc0198493034a399205ecf7d099e54cc28a812d1ee5024635286ab088a02446538ecb2832173c4844091888a133c0488c7d01c219b4a60920d18ae02f476487ef0a2e54c2070ce471d9202f462b80e70a322bda05ec2eb05da4cac76340918b9e1a94355844501221d2405e40cf8642033a048c2eb0332133c22280910d3202c64e8837f1fcd024628a946e80c702ac29e85410a6e151431a80911ef23e547cf8f8f00c63b442228cb10bb2173c05880bda8322422058ccb10a0e3952031c5370a8a3e7c2a08f8f0a7a3e54658853105d618d403180b11e9202f43528dc8817b1114afd8dc915a21b6472a8ed926ed02c67ca8f9d196205dc07191351b9217d42fb86d90c0628f2031c02f022614dc2a28f9f0a823e3c29e8f95088a3e7402f80ad015e02c429882eb0c6a1cec05e80e11e9200f407191352bf6178c25885f50bee018c51e806f078e007c521842e81c71a6c3578f572bca466c09740e18e7e1cec3a0802f1f3a32c417580e10d361abc7ab812f235e1e4c03284c3052a3e22070c19d0e7e1cec3a08f9d196244d4afd85f501c61b7407040e3841e2e9c8de860d0d3206e4022852f03be45b2070c20f1f3a48e40dc80e10df215bc1b194e701de39b205ec741088a3ce472e86dd1ec636dc7a480bd033a1b747b1873b088a3e7489a95fb0bc617d491c80e107060e2c1ad806f1f0627540e4922881c30f4c0dc842708461cb205ec69b0d5e0b3c7ab40918bb602442a085370a8a02b405780b10a6218d485590f11e2635cc05e803b1caa50d4855803b1f9a04ec80e805f000636dc78e81dd1825033e36e827a817b0e541c8838f072e412c05e83831ae60bac2e88ef7286a4dd41268da1005641a494288c1118902f6863904b070605a48348af90f5102462a085370c6a) (ReplayFast.packedGroup 6 0x32a4191860702ea19bc66b41498e8e1cc43978745115e0adc359413b809a1d1c3a28d6b115e0adc34d85db195204ec191837d02ea335a09dc0151a4233cc18180d702de530c0ce8575191a335c8a087b682731d1c3a4843f0a2a121a097c7470e92132c8d94125802a1da447a41219a6a148c633411980be039417340eb85f6039607288b31889039625a84bd1885026663c8c71097a309a04ac7470e6a1d146a187d3043d022642080aa802b022404c80150e621cbc2ed86b6811302640448095002a1cbc39a83ab082e554204cc089055e0052044c2b5002a1cc4397812f012a21543988015279601340728099012a02241e685f32bea0462044c0150e621d143a493cb0c0e005404a80990e624f940c083470eda1da412386430cea0afc044409d813a130c090409d8882310c0bb8c8c81131db43b487490e96027404494b302a20712072c09506a2026400a87310e5e1d1415e82c527961adc6a284ad10aa0394a4c809d00ae4d14a6240e5809a1d1c3a485f300da57d48d98d3f097e34d204ec76d0e8e1da43a287490e960514251409986a6025600a872f0e8a025404c8c1f057614943144099802a1cc404c82b52795026604c801509a203941ac80eb013a0254026811924b617cc09c804d024a04ec1e385ad2ab904ee3a38c06824b1d1c3a286cb0d9e2fac2b68c228233351469f84c518790396398872f0275027626887310e5e03cc3f7944d06b1026604a80150eda1d1c3b487450e921d2c04c809d0426086410e82210f56129c09283d300ae04646698ca70cea13e4a98817112ca0392092c01501321da404a809d044208743d584a7009a12ac10c821303f21db43a387490be62ccc0a4815902b634fc24e84bf0249056e110821904261db43a387450226249c6a18cd3197e056c69f415982de01343b687470e8a0b146c1819902b230c46268c3318a230a40adc64d03962a145318a7c82b313146718c9502b232c20a4c16f0eda1da46738cc9196a48ac6a29141058a06643cc8c532bca0dda092cb871a69027619e8408813302543b687690e8a026459c82f5013902663a387350042344c0f04095824a05ac0628383002a1db43a387310e6a1da43a287490e960abc98384d7278e5544162853504420864a8693e50c0e19d43909531170a140c4b2827f2b52580c014802b013205240b4815b19ce025463f41698e8e1d143a4874b196a025463e415b81aa1d1c3a281750f4e13e46644149984e30cc61687af1851049600a87310e5e049409dc0c70795049600a87310e5e049407782af019204be25686b6824b005439a87450e920abc98393c7025e181c3b68769024a19d2097c7310e5e1fbc3304125802a0abc398872f0ba61ada072c1450939005600a87470e8a03f46124015802a0b1460f4015856a1d140928015182228f41a48139057e1db43a387690e921d2c61e8cef0cae1a849528d391042127200ac2b50e8a04941a9834306921d1c39887350e921d2c09c813b00de180c39083d30dc63524677812f2566039434f801506f209841e387bf144904ee3a483550e8a0d243b687470ed21d2cb02813900de180c1e9856f0cae4a9424e82df01a2249c04e821e82730afc6a241258bee04941a482bf025f01343a387490e96351461e8299098612f49548e13213904963a2812f18225814aac85f7009a1b04092412fac0a1d1c2fb804d035204965718c531b0e49d42608d6a824330b41968c3280b3016456f411f86d2583208cc3d31a8903761318ade817b0fa472740738cee55ec95a8698803f007c3ad4045823e046403980bd0bea19141a280dd008a2cd208fc5f5017a01cc3b88345094a1aec3934073817a1dc403992fa823302f43b8808d073d037605e80dd068a1dc4046859700b6521a05ec0bd0ee21aea05ec7710e5a02f426d80ed0bf24ac205ec1190ee21cb426780bd1202517498985151daa173c290861717c502f614987710e5a133c1418727051a02343a38689285a047c05e87e902424c4ca184121899e17ac95a40bd8a9a069c6d080bc823f4cac4b84119a54e1dc494b811f079e0464092812f023204943b8872d0a2a0482097c771011a50b46068006824b1dc4396921309aa092208cc5f50ee24a5c08c81218ee21c9c39692a7252e047c1e783d12472048434c867b0e7e1cf414682730ec61d1c2f2947f0c3e0494a5d8b1c824b51fc8ee927d07c6198a08cc7710e5a1354141828d011a047c08c867928aa518c3b1874710ce0094480826527c63e4c9e14121894a47aa08fc77103260b1a08cc7710e5a1354393854d011a0464344870c82331dc439685211d0d042e3a386770e9a2472038d23300e1039617a80d081c70234160835d0701007600e81fe81c300745ca40d3803a4022067c01d108d030e00e923a815f007492840ab803a1ec2053c01d23a902466d9819f147901665618ac680a70cc48428c9b16fa440a01dc05917ce00ec2fa8b768077014c02c803a80c72f9c02cc0032745014e0018add00a62f9c50b875f1136203402c92e114f501660298be70006016456e806317b605845f286cf23c5018e02986a917cd01660298be70006285c56e92ed176d014e50b801d0e9e000c56e897b262e17c45a48bd5046217ac5db811b26121f14415886f02f24ef445682331dd2571410583050ac21eb201dc5f917cd))) (q (ReplayFast.packedGroup 6 0x642a080511ad635647d9820d060a0222028c54100a235347d992730f1101462a080d7041a0c14069401981ae013c6ae8d791a9e1e24106830523da373c00c80a68037003c00280010036350c0288cd300ae164400a8d19009e1c3c3b484cf0e4e34e42a080b3003a34ca02bc05119a6350c00d800f000a00043a38749009a015c2c4847f1a6a12dc2ed8d3880af013410080151a32035c027876d0e8e1da43a2874900ae060c2ed8163093a34e425b8d3508fe14542818121123e34ec1f582ff258e1e7a028c001000a006c0c480150ed20494393401b800a1eac267804d001e006c2618d44803700143d584cf0e8e1d2407c8d34801f003c62880050aba000400a87470e5e1da43a287490f56122c2a484cf009a006c2c4847f18860364028872718a603ac1a085250c0501460378439108a131a00dc4cf185a1d143a48607187a05bc267820b00a2005461d80cd033230cc61480db0f061f048e088092332005461d80010e1e1da4393801b0d361bd437e86af186e0c0c3f2833718720bac67d401b800200543b487271876517489a802718920ef46d7853d186e0c0c053400f98a2005461d800500021da43a28749001e176c62280550a82006c30384b10b2215fc26a872718a6310c7d980b310823104182820d0156036c6198189042220bc631856f064a180c0428c36803700043a387490b1e1624026847f00230394629400f831e30f2002c001002a55aa000c00f000204bc61287171845000600a809d058e00043a2874b15e600540078c192ad204ec097809d0e8e1da43a480050606004420683b7079a10c419c814f07ce20148f68065005e00c41ba880b102e0e249208c7f19ae43540a280b1089e1f0a008c12f001e027409d8c190002001418187450e962bcc3a4801124b601fc00d8b63168227a4a8c843880ff1db43a387690e921d2c673806f2aaa31fc86a80b105d601fc6e787c319ad006e3a58af3009a1d2400d8bad17a1006e3a28a3d046217bc5fb40118e8a305c0078c19025e027409d8001000a0c0c1de804d0e962bcc3a391e3180e1afc07e4005802a55a467e8ccd0022006c01780050332320a00dc0650f261e6c3ce91b710121fe4449889719e2340400d83bd1b563414183853901be381c11380ae8037496c1c18391246a3282008cccd009a00543988769081a0f34218800500ca1e6c3ce88090ff2381c44b8d051a024f2c64940058e8e1d243a5802b005e00c40168c8319e631840a3814503c602c44b2928e800300540078c192ad204ec097809d0e8e1d140ac801b081a0edc1e68419029e0004175800519e20c1419c880523da39d4032802f01e900163a3874b06060ce440291ed23e239d40328005005e04e46458657070a045463e4001802a55a4027876d0ed20cec402880123da47c473a8065000a00bc07a8303000204e464a8c8b070a033c1bb8c7d1932178400841398e921d2c0a2817f03ce31647618c6881eb1d243a58c610272320a00dc159013a1d1c3a4801b1a0603d4175815324b602c403795551905054e0ce815881eb056404e801b1a06003c00a8c192ad204ec0ce87490e96496c0379555190605140e481e718c200b494a8e748037056400a800f183255a409d812f0606006c19b880523da47c491f829f02de054a00dc1590e8a1d2c3a3872f0e660bac14c865702b603d40b48b07077a006caaa8c1a82d31d140ac8383054d03d63a3806f01e9056e3a58af323c61d1c3a28c050e964db45794159802a027416341538706496a0a8ca3b02362f4209dcc19001e2b2c611413983ce0512097c015183903f625880152ad21d1407e86d5078e1b4a07ec86b106a20143ce83392ae610340b783d281f3012c8d940f5878e301a075c6af1b5e009c25740cd8e8a1d2433791368153005406b80cd18c9003e398872f0e8a307c007804b025e04e415b86b701523044075854d2b5e307c00782b70e5e1cc4025812f0d6e1d140548c1102a603ae3dd888e8153307c00782b70e5e1cc4025812f0d6e04e400a87470e921d2c054860302a635e46c08c531a5a340c6c78d2f0a7610ec06b86a30f0212c423f8e130a06148c14c8c7905d61fcc43a40a98e6218e4370409d856e307a007c09d0e8a003c3a380fc813b027460f84a701d502163508c108023323c3508c82801f0274267809d0962307c00a876d0ed2314c6968d6b1af200c421b801106ee003c65a818f056e02143ca94de810b005469680d71af21db43a387310e5e1d143a4874b0d6e340c22e8d8f010a34549428723070603dc08a947f27d20b7a042c54d2b59004600a8d2d01ae1d1c3a4874b056e066405881451a06274417581c929be03dc3ca87230f42345404282f918f1003e6bc80eb001e0adc681400f82e6005469680d728961e4c0078d8d236e03e400880a91b1e324c6ac40eb8e621cbc9e8409d809a03ac60f813b013a314c15b80310e8a1d243a585db196a0524303866f19ce05d407a8a3c8293005469680d70eda1da40b794c3033a01841bb87df19cd027609d8549183e013400a87470e8a130c4578149056e1a6c61b85db185a02741de94c3033a0f346148c330922310419385f32bea102204ec04d183e1db43a387690e8a1d243a583230c0e19bc04e89d10162051403f8101036e166209dcc1f009a1d1c3a28749188635ac09d85db079a) (q (ReplayFast.packedGroup 6 0x4fd202bc00105060a3414986792a8e11cc7e3825680ab2cf45a08aa714be2d5422a85672b0100461e3801116050146000940a80730004140803a805b1d441664025807600e4011c0010cf2009437192390046118c1379485005a226495b86370566116c91c402d8cf20094371831f005a0a34959402d800248e401184630cf20094371826f0dc213d42b8831f00a200b43b5948500e2162c3e980c900aa0fcc9a382b3078901560de90370ef9014633c948512361dac91c8779045201c40de858b0fa631ec8d3402580461dac33c94852472009414187c9123601443bc805700e204a2028d56f0285009691c802308c6013c33c9485004a001c37c87e904de226414682e0804b48e401184630cf25214141828d1132090ca48832508b5008e1418001009e0914011802d0ed619e4a4292390c9e03040ea87e90c3a050c00581352582106c1ed85d5270d008e0278679247252140129245009e091433c876b00a2185c91c8619290a008c0388e0922a2128401680550bda01943bc8007170602fa032c04d0efa165455882c1207209e202ac001009e008c122876b00a2185c91c8679290a01c430c829500aa041c1d28111027d015633c82b307420a34003832e80a3008c0288c7b0565014633c94852472013c8a8824500aa01448f4860b058e17b403b4051809e1de402b800700a1015e63d8daa80ab0a3491c804f22a2008c33c802d0dc61b8431e8055000e094c8ae4055800219e4a4280252472454401184a1009a16543be81110bda2ac4ab682c100ee10ac44a85d510cd01463b586790c3a04342ea8c34809f1dac33c9485120213bc2fe92cb064209bc48d80292a4640141da81bd0ab2248437884012b5d00e601d804f051a19e402a80511b865214122876b24720a0c02b81c508e60004026875313460a5401c85d32bee10ca02bc0010cf2095a02ac679290a240427781c50506226448d806880a300043b58679048a4394aa383990fd218743a9959e809f000433c94850506268c33c92392c2a4ecc14687c900061dac086810327ae17dc1e0402d853a1dac2fa8679290a0a0c48d8045005a13840a185eb21c900b633c948505060a3402292390e9a042c2f580271202162c2b44027809a01cc2ca92b508390076362804c80370a0c318841f293e248c838829b18b5006633c812701a24acc1ce8266802b1164026401180063d541c183c71ba62b9a007c00f02f9000600082c3183d003e98487c4800b2ee413a8ade80030014008800f000200543b4956b1ea6152c00c8726800b1cd400283df0e5e007400785d7075e009a002c00f000a184c01d4005800a00440078001002a1da439687270b220c84047400580361cc4397801d0d6e1d143738005188a30dc02a8c52800b004401684d5000900b600080152ad6003c10d87350002004400d87310e5e007435b86e7009e0fe41ee802d002a1d142c8808f05fe175c1d780511a4634b467580558d420b2a016c02f006200b4646932d18d9014606b8001002217dc258870f29be1e6c4048339081a496c60f404f80020054b03401d803a000400880050b22003c2a58635002a1da42fb8727064a00640648215015a0252013c7470e8a087a00ec001002200142c8800f0a960aac064800f0e6a1f4c1524019864e28ca008c0190036013400880190e921d1c23f801b188a015400a8c3b001e000438787690e5a1c9c28a858d1892122429d8c41003a30f40668c328033006400dc5d3001d006600c804d0e8e1d2423f81188033013408c8503001e1d1c3a287490e960064002865b0a46181c638816f051e0bacac640198e8e1d24027804d001e000400a8769097600642c4865f240a006cadb8d7d0a76009c67180151a52003c000870f0e8e1d2ca8b85b5003a12246a9401b8e8e1d244d64019800a1d143a4804d097a181c0b7800f0bae000400a87690b1a145429180a90e4e34b404c8cb51b021224016853b1ab20c1410480c2801f00643a48747001e006c399872f0e8a0014000847f0b1203e4143400f800a006c00c80cd00a20134007800100ae130c0328ce70e921d1c0268589098612dc0188d790bb632d40ba82b7029208145164065803201340078001000a006c028805709860334673801b00321d143a48607033201340078001000a014402b84c30eda1da41bb8051040200643a287490c0e05bc00d87330e5e0a1c2ed804d001e00040028057098657943c991b72ac1015e06680150e5e1d143a487331a42335c06b80570b120a1c30385db02de0664654939b1919015e0668cd70e5e1d143a4873300ae0a1c3038af70332039c646803318d9015e02b80650a8a14f46b78d61226a1bd48de4065819a335c02b85db195205d42c08593002a3484026804f0e1e1db43a387450e6601946b78d6b003a353419380c9043218646608797191a066451e86cd1425019600a87690dd61c9a02bc1190099014600c800f1b1a01343a38749097a130c6bb80f91acd006600d800f000a000438780150ed2164426784d50e4e00646958d671b1a035c3c4879b10121eac00a8d2b0166355c1828893067233942068188803300543b4872709aa133c2c2858f0b2212c438787ab029a02cc00c8d211a46347401884370a82083424a8839108246b43ce806501aa02a46678187013e07240ef8c8501f632ea00cc04f01ae) (ReplayFast.packedGroup 6 0x17a42f580550b42019c2ee8167111600a4138801080cf02dc01f93e300164c84033405b8ed60cfc344805b0e1a2b5a03ac5c90bd648e4041407187a60984040900680df16540608d4080d717ac04f40658bae01d202ac5eb00aa0a4c03240418082018c068406580ca015463d808280cb01540418dc3121d015600180db0bd6027c2f4807f06c601540898007102204a44c3808280ab16842f585ed0abe001c067845100aa01fc3498881102a00e41ba40558bd600ec04f4051800601fa01dc0e300e6004c035808900a2047c038803b0e8203741ef83e300520c7c18e403b80e6197401d405180d60144072806480a301ac044805100e6004c02a808d007632bc33281f32a3e023c1f1806f0b1602e407480a0811f30bc8b280e90ac615da046c0550e820f8c128914a811301cc073812680d701cc009805510ee023404480f500ca03ec2ac806a811b53b41f183e10e7e55c2044c07300aa21dc038811f011207c4a8f858b00520f8c04780dd01f61b7c2ea8022811301cc044877d011a019410a92a2811b0224039808d01de03c405b805510ee024424f90568123127c1f0408d8192239410994d70075022611f814a80e3037c01080fa80ab038c02a862d024e01540288dcb01050156041807301c60b6c210801307c203d402a80930ef901be1f183e104424922032c0e300e603f202bd0a7024642c2025c07f023a0252020c0b1022e02ba01cc07f022e0252006c715020208f2004c5eb0bce002426a812b000e040405440098096003426a8003007201943a98041001219dc038400989aa0034032804100721d4c00180710072508c26a800d00ca01043a9870f0d361a2c0468469051a02cc9f186892092165c02d8c5b00ae520c435840b019603b4402800900de024415b85ed0122033c1e9813d081a0ce453f8303060a40ba020c0390ea6168402084690cee2442020c5a10072538c2418041240e1c7406d8bde80cf09841e985c90121019601c85152a8e020a006c4d500721d54025806508ee00340334065855e543424184e518b500e62f585e7007204ac2f481288073000c2f585e7013a01fc0448039015a033409484770016029c04a80650932033a066c00300fe114423881328113000c2f5807f08a2033431880d70252001c21a8113011103362f580030bce01fc22880cd0267315400340cd812a03343f3847108ee0a3459d80a7129202b2044c08906ad04be606830d0b3904ae2388ae88253030c246800681b3048485c407981b201e200fc01f01f203f2093c0d900750136264804c824b12e40264123896e0132090c4bb00990466260804c822b13140264111897a0132085c4bf0099040e2b6804c82031b2c026403b8c3200ea07ec61b007503ee30e803a81f313bc01d40f589ea00ea075c1bb007503a6275803a81cf18fc01d40e58c7a00ea071c1b50075037e2d7803a81bb16c401d40db8c4600ea06cc5a90075035e022816080bb212402e40ab81da4ac2034c069095d018e2b3804c80ab000c02a83e7010600e4031807f0156203c12d80cc810b0dac23c405580aa00ea01cc03901a602144a1860681a7571c01d4085810a020c16d809e810b034c1a687792426021450040d3869a1de4aab4007800e3022068c00701b902460038090819f001c51e4081800e0202066c00707d9030e0038c108183001c27640bf800e2a62059c0070da102c60038acc815f001c53540ad800e2aca055c00716cd02a60038c16814f001c5d9409f800e2ce204ec00717f502660038bd2812b001c54e4083800e305203fcaf5000f020c03f80070872226c406800302460dc4573408f9c1200ea044c5a30075008627b803a800f020c0108089000e31ec1799238811317a404140858ef20162041d2e706e2000c577800315b21d7c44d812308da0f2203fc5e9000d016602c803a80f3185c01d4075913e00ea039c6270075019e0258067009d000600088c880e3000449f406f8002125a034c0012aed017600082c880b300049ab40558002494a027c0010751011e00083a28083000446f40258002445a011c0012831006e00091c880330004662401380021dba008c0010e85001e2f38011000e1654001804d1b2a2bcc02c86cf1b1100462f680190006004400d805d008e004c3b3814102020a348a58b34803711dc91c4019802200840118003004a0104141847d08d218c4428812b003603a40d980188083004491c8020804b0a3400840238cfa0042003c0070043000c55a401f8c4a00ea003c01100ae0044003803b009e07b2003c0110cf21d64003808d0042012c95a81fb202a551c01d8023003e0f34303401f802219e4003802100961d640fd9547202a0a3495a803b00460b0c15f947b00162e2c00f872d0ed601d44748b72803f1d7c45188691136213c2ae80070eb20044046800b009a000c02a8d95003e4ee456f40238df20234026802301c62ac47239380804348e4008401f80221d640018d9500f1001e008828d0022007c0108759000e48e402b867909424e0c02685ed07a62ac401280e2800f015c33c9383011a4f8c3448409000e40540af8e4701c601049c0401f826600443ac800b00ca4c842ae8003003e36544eb807905221d7a00fd32123ba023456f8a8714462e74556811706e2020c40a8c57114a172400f4065811a40ec990854d2092)))) (q (q (ReplayFast.packedGroup 6 0x5c04a807f0046040c0574023809e005c02280b28023013c149801701ca02e43b5800701ae025403f8083008a000c33b931308a2009c3088023002200ec6a0805b0116040c9f380c280b7032c08180cc8077011400195f50a4602ac09980eb0f7e0e340674027a626001c0228026802f025403f804f002e01a400186770d321144022801f0076040c5e88af30106054496e403b802e037c027867700fe011402d86110022240414682830d3252146a0803b0a2a15dc3788b3480d3011406e95bb00b5005e00b80070106000c5188aed069e2f2200bc04f008a01fc00180e5012a020c14180b900b61dac4808611002e023c03b80910316568c15a822f1076031c09e849b00d200e42664091858e04a405384af07b101de9a28077057255e430583d8811f0a34027408980e6023a035c1411dc1013e062806b012201fc04a801f020a013c6038103000e02a45e1404f812a04140278089012e4db404840c5812a03cc062810581ca0492079c0831459031604180679476001c0338a10812f00748894091812a0224035807f00062b9c048808313ad0246246801f000605bc003810515b22bcc00a81030d1a21c47744089812a0224027808314610226027800318022bb40038089179101ae0278003000e039404a808301ae049403580c5017602f4044c01527cd01ae00380d70106000c06480c1016202cc08d806a80fb0474044404f812a01fc09c804f00b716540488d40809f001c087807d0aba25a4001958d0106157406f80b928524d1404b805b0b9e013a03ec10f027201fc06f80b90ed6000c6a080f3010601f2079c07f0272350424d810f01be02e43b5800301a6020c09981f7058e0aa422340d381e6034a087c07f0272001c041800d8006292c00640518006001c041805080fb04cc03e400d800603440a28f11001a3b82086d0a5213a044470c403fa13a00fc70d4011821e0434008412f82060012048c091003d019603a8a6e80770194097400d80ca0032016c065007500260168008828f01941d9414387aa00220a0c06503d501160228008827f01945c1413d80ca2612098c065026104ee032837c82730e4c0044135885a0022099c0650d1d04ae032866882530194285412780ca0c32092d1790011047e03284d8823b019438a411780ca4862089c0651d9d03fe94f800881fb365c00440fb80ca061207cc0652a5503d6032937281e3019460640ef80ca505a075c065271d03a603291ea81cf1d4400440e58e9e002206fc74d00110376300800881b71dc400440d980ca2d6206bc0651681034e032835881a3019413040cf80ca26c2066c06513d1032e03289e0819301944f640c580ca2af2061c065157d03060328ac0817f019452c40bd80ca279205dc06516ad02e61668008816701945b240b180ca2d6a057c06516a902b63b2800881533b1477440a780ca0ab2051c07514d902863e58654813f01d4520409d80121d3435a93f70f490266257800721a902562fa8008812703fc00395288123040c5d8408f9d0e002200fc009003e1dc40228bed011e12345f8874d00064f54511800717720054045408f800e002400f804517da2ee400a8003219e2b7a045cbb915be017496e401f8006001c0478bb90122022c22893b50c664c4c5928bf501c6007a045c00917722b7c9f3808a81232ee456f8bf917da005408090ce811f2b7c5438007006a01d2046c01525b9022e2fc8a228113002403285f10145020e2fc80088103040c18c407580ea2ee403fc5f1001101ee1df800880eb01940048b41045a192c2fc8065000609840a28a4b1901014603289d300a101c6953800880df0464007406b802a16ea033c0150a65013602690cd108501969b8800880bb01ec56f405b80b6045408581251c61016e02d8e3906f6390a02dc11902424362020c039008242ba02ac0e307bd01460018261047a0514770404b822a112a007c11b001d010608a90aa807b002423f80450b29007e07c801f01f61cf40e640098012027a01dc5950a06499c07980c706b20bac1474039807204440928e1e80730364711402986f6046470d40218e7e1cec35985571329002e16d83e1001603ac16d92cd05ca154c237867301f22802005c2db07ba0b9404580210b15002601d800900a2001c96f809880130144003836f00960262003c5eb0012001c2f480290202002c05440298bd60024003800326da01fa005c5ed01a617ac035803b0bce17ac02a826107a6020466a40098bda00a416185e900ea179c9ce80090b2a17ac0608c97008201542f5802907a617a403a939d019e002c2e98191007a030c5cf8283051a00e4318893127ae11f4086805c808317ac01485e900ea179c9ce800901821654020803d01862e7c15b8994807b17a403a85e7273a00242ca85eb0182033c00580bd00aa00a41e9803d084e064400e8555017d002e02a800a808336ec79681111e3900a62f485eb00ea179c9ce800900dd002ea3f8064801301d49ce85e70bd217ac02a85a11b8600242f693130d3248e42af805b0e7e1cdc3b580bb018a1b0ca16800b18e651fc45b809e80173ffc21440098bd217ac0058075273a179c02a85ed019e00a402080090156115c221404180164c8406783d304c202040388ee100060102014c0290bda01542ee816d0212312a014c5ed08fa370c03a939d0bce) (q (ReplayFast.packedGroup 5 0x167c0954001812a004409c8001000a523407681310b3a1534003801d0046006408e4023800611ec770401d802204e4002855d01da1674003801d0b2a0ff402f8101179a0054026401d802204e402840058022020c6a080010272000c0038051028a040c56f8bb9000a023403e4001801a039c33b94850d320ae40008467004d006600680e7055e01b40ae8d648023006461f8083012a4d14003800d000600243b580110d0204aa008c105010602540038003028a0044028801d1e22020c003809a80330034038800d01ce008c04a8029255200641b180070006020c86a85db00be04eca5f40298046176c04180950006350408c80291ee600ac0828137200205cc07780991e0d00ae0068071012a44d46a085d3005618cc03c402b810602540038003028a01440978f06805302546a081150046174c2ed800701060034073926f01de065409281370052000c85d900b1efa3c44525864d005e07242694029801a020c04a80070006161cac1804909c5008e02f809500463abc00680e7024a00c40158083012a001c00185950052148c591858709c6560a014c05f012a0432011c0950052048c09081111a82008c69b803b012a001c01e85150a4206542eb80788047025401481211a8200ec088805f0106001c00680e7000604942ca8503007201843c98795236e1e840198f7d004602d429181dd1cfe3b8404381c91495008e00680950052048c08881211a8200ec07381250b2a00e40308793236e00cc7be85d71066126c333803f00ae428c100802301c200b483b403f801a025401481110242350401d80e7024a165401c80610f2646dc0198f7d0bae02542ca85210a2a01e201cc05f177a035429180b48067017c0418095000e00341c180032ace48d40ab80b51dc203dca584029801a0e0c01485d71eea00e401d900301aa48d40ba9124805300a40068ef700be025400380330c2200f47574033808a017c04a8edb0c221652014d0ad012a00e4014803b2006020c04a80070006560c23f85231e1200cc74e403b8106003420a80e88073017c04a8eae8053427409690ae8047140c0918e9b241a22ec84f40178ed607c2008c0d100060fbc035400d820a00442ed8083012a01fc011800d016e57d400b400d8022020c07280b90ed601fc014947f012a001c91b80f9001900a600885d10106025403f8023005257d424d816d02120a34069824f270100a600885db012a3abc011c011031a51fc0018093000e01fc04a80fb268a07bc02880ab1a82040c1c6800315be2ee41a789b6802f00e46a08029008200fa008c04f01060254022807f051a004400b8d41093602ac0699380802f) (ReplayFast.packedGroup 4 0x292c00983e700162c6a009c0070002002408d80d700fe2f4404a800701020172004c007001205bc0008a4b07ce002c55c4009812a01fc56f800915e62b7c081803701810006001801b00022bba008c00715b1002e003807300aa038c1b5800d27d1002611880c08003000c00d8ab90002007416d80092a42004409a80fd140203c40054011803a005ca90804305b600240088013010a241c052843f088a46740b24013aa420b6c004800b01e2049c500814724350046a90804305b64b343728da501e20214500851f0022004a00ec01d0006001c00d8ad900fe006c56f8a9f01820cc49de8f25105500760018af30037001c00d92df01ad006e003801b06e6204c4348bd100fe2ee477480950205006e1948372803308c40378ee880030afc000401785860002008c0ad00010036000819d001a01fc068400d800202b402c400980f6000603f8000800b01d453b40018002004409c800d055e562418b8005074a135c58483672b9a265401080f5256e047c7dd8445120d00160068011055e001400095890272005c0048117008e0e6c00d867f116e041c2ed8907014e027200bc16b0019002600680e7074a27741d34005801a17444be400180220004002818d032e066c00680ff055e135c00b93ef161204fcae64005800e02549a2800d0012))) (q (ReplayFast.packedGroup 3 0x4405d814301b10046008800101120012008c011012a12340058015219d004604a8011001203ca008c00700122f0c0058009023602c403f801f25ba4c24437801880170254060800101b6011404189d700fe2b7c0058011079200540128acf00c63ba40aa886e8017001c060808313ae01fc56f8231012a027c068814500163bbc009812d02160282009c2310b7a218c42d804a8017001c0418a4a80130114000c083000100160038004800301fc0008a3b0002000c0048013051a275c00389c90662288c5088eab13be002c4e1401380020322005c0e300a500260008a2d012a019a000c003000e0004004811b02de) (q (ReplayFast.packedGroup 2 0x440028065002a020c003801100ca002c1f792dc800b01fc0028017028600340058015003239f40038a810106282c00989bc8033002c73e800700162a040418113141605147774017812a000400b800701ae00540058e7d000e035c00a80190286022405f4019800e035c008800b01064f9c05e40178002) (ReplayFast.packedGroup 1 0x25400180090002022404180070022001403f8a7d001a005c00580a3139e26e40a2811d001e3bbc09680128023001c00280a3006a002a002c001000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37834 : (runProg 6 (evenMask 217) (s37834,get4 s37834 0) p37834).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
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
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5911 := (m.poolC false [23] [57, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [39] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 10] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 46] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6187 := (m.poolC false [10, 20] [60] 0 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6211 := (m.poolC false [10, 36] [60] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6231 := (m.poolC false [10, 54] [60] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6251 := (m.poolC false [12, 23] [60] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6291 := (m.poolC false [12, 54] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 54] [60] 0 0 (by decide))
  have Z6451 := (m.poolC false [20, 23] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6459 := (m.poolC false [20, 30] [60] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 54] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6499 := (m.poolC false [23, 30] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6531 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6583 := (m.poolC false [30, 39] [60] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6599 := (m.poolC false [30, 54] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6607 := (m.poolC false [33, 36] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6619 := (m.poolC false [33, 46] [60] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6655 := (m.poolC false [36, 39] [60] 0 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6667 := (m.poolC false [36, 51] [60] 0 0 (by decide))
  have Z6679 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6687 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h61 h64 h69 h82 h84 h94 h107 h108 h116 h118 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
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
  have u63 := (R u62 (R u61 (R u57 Z3125 57) 61) 62)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s37834 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3545,(R Z7445 u28 28),(R u1 Z3 1)⟩,⟨(R u7 Z714 7),Z4853,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1600,(R (R Z5856 u63 63) u127 127),Z1600,Z1600⟩,⟨(R u108 Z2282 108),Z6813,(R u108 Z2282 108),(R u108 Z2282 108)⟩⟩,⟨⟨Z247,Z3783,Z7699,Z247⟩,⟨(R u84 (R u82 Z892 82) 84),(R Z5038 u53 53),(R u84 (R u82 Z892 82) 84),(R u84 (R u82 Z892 82) 84)⟩,⟨Z1760,(R u61 Z6111 61),Z1760,Z1760⟩,⟨(R u121 Z2547 121),Z6938,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4114,(R Z7848 u116 116),(R u65 Z418 65)⟩,⟨(R u7 Z1132 7),Z5496,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1923 u69 69),Z6438,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2864,Z7122,Z2864,Z2864⟩⟩,⟨⟨Z575,Z4650,Z575,Z575⟩,⟨(R Z1337 u94 94),Z5696,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2064,(R Z6666 u116 116),Z2064,Z2064⟩,⟨Z3318,Z7259,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3609,Z7473,(R u65 Z27 65)⟩,⟨(R u71 Z751 71),Z4887,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1642,(R u61 Z5923 61),Z1642,Z1642⟩,⟨(R u126 Z2377 126),(R Z6845 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩⟩,⟨⟨(R Z296 u69 69),Z3862,(R Z7743 u28 28),(R Z296 u69 69)⟩,⟨(R Z940 u20 20),(R (R Z5231 u29 29) u53 53),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1794,Z6182,Z1794,Z1794⟩,⟨Z2623,(R Z6996 u28 28),Z2623,Z2623⟩⟩,⟨⟨Z462,Z4358,Z462,Z462⟩,⟨(R u71 Z1171 71),(R Z5566 u29 29),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1961,Z6502,Z1961,Z1961⟩,⟨Z2914,(R Z7156 u116 116),Z2914,Z2914⟩⟩,⟨⟨Z599,(R Z4714 u53 53),Z599,Z599⟩,⟨Z1385,Z5740,Z1385,Z1385⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6725,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3373,(R Z7290 u116 116),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3651,(R Z7596 u28 28),(R u65 Z66 65)⟩,⟨Z788,Z4942,Z788,Z788⟩,⟨(R u65 Z1694 65),Z5994,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2431,Z6866,Z2431,Z2431⟩⟩,⟨⟨(R u71 Z329 71),Z3986,Z7770,(R u71 Z329 71)⟩,⟨(R u84 (R u82 Z1008 82) 84),(R (R Z5351 u63 63) u127 127),(R u84 (R u82 Z1008 82) 84),(R u84 (R u82 Z1008 82) 84)⟩,⟨Z1831,Z6262,Z1831,Z1831⟩,⟨Z2669,(R Z7036 u116 116),Z2669,Z2669⟩⟩,⟨⟨Z487,Z4474,Z487,Z487⟩,⟨(R u84 Z1213 84),(R (R Z5616 u63 63) u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u7 Z1995 7),(R u61 (R Z6551 u28 28) 61),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2963 121),(R Z7192 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z647 u69 69),Z4749,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u84 Z1431 84),Z5777,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u108 Z2166 108),Z6749,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3428,(R Z7356 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3713,Z7654,(R Z162 u20 20)⟩,⟨Z807,Z4992,Z807,Z807⟩,⟨Z1740,Z6050,Z1740,Z1740⟩,⟨Z2488,Z6904,Z2488,Z2488⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4046 u63 63) u127 127),(R Z7815 u116 116),(R u71 Z361 71)⟩,⟨(R Z1070 u69 69),Z5403,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R Z1893 u45 45),(R u61 Z6327 61),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7072 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z525,(R Z4559 u45 45),Z525,Z525⟩,⟨(R u121 Z1271 121),(R (R (R Z5649 u53 53) u63 63) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2035,Z6606,Z2035,Z2035⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z7232,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z682,Z4831,Z682,Z682⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5833 u45 45) u53 53),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u107 Z2233 107),Z6781,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3471,(R Z7413 u28 28),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3550,(R Z7450 u28 28),(R u1 Z13 1)⟩,⟨(R u7 Z722 7),Z4863,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1604 u127 127),(R (R Z5862 u63 63) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2323,Z6823,Z2323,Z2323⟩⟩,⟨⟨Z270,Z3800,Z7712,Z270⟩,⟨(R u84 (R u82 Z901 82) 84),Z5042,(R u84 (R u82 Z901 82) 84),(R u84 (R u82 Z901 82) 84)⟩,⟨Z1764,(R u61 (R Z6131 u28 28) 61),Z1764,Z1764⟩,⟨Z2556,(R Z6944 u116 116),Z2556,Z2556⟩⟩,⟨⟨(R u65 Z427 65),Z4274,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1141 7),(R (R Z5517 u29 29) u53 53),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1931,(R u61 Z6451 61),Z1931,Z1931⟩,⟨(R Z2875 u127 127),(R Z7130 u28 28),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u108 Z579 108),(R (R Z4670 u63 63) u127 127),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R Z5701 u63 63) u127 127),(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨Z2070,(R (R u61 Z6683 61) u116 116),Z2070,Z2070⟩,⟨Z3326,Z7267,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3613,Z7478,(R (R u65 Z34 65) u69 69)⟩,⟨Z770,Z4891,Z770,Z770⟩,⟨Z1652,Z5958,Z1652,Z1652⟩,⟨(R u126 Z2386 126),Z6849,(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨(R u7 Z304 7),Z3868,(R Z7748 u28 28),(R u7 Z304 7)⟩,⟨(R u84 Z947 84),(R (R Z5257 u63 63) u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u107 Z1802 107),Z6202,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2655,Z7009,Z2655,Z2655⟩⟩,⟨⟨Z472,(R Z4402 u29 29),Z472,Z472⟩,⟨Z1182,(R (R Z5573 u29 29) u53 53),Z1182,Z1182⟩,⟨(R Z1973 u118 118),Z6514,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R Z2927 u116 116) u118 118),(R Z7161 u116 116),(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨(R (R Z625 u29 29) u45 45),(R (R Z4726 u63 63) u127 127),(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨Z1390,Z5745,Z1390,Z1390⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6730,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3384,Z7300,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3663,Z7612,(R u65 Z70 65)⟩,⟨Z795,Z4949,Z795,Z795⟩,⟨(R u65 Z1701 65),Z6006,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2451 u127 127),Z6871,(R Z2451 u127 127),(R Z2451 u127 127)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4006,(R Z7780 u116 116),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1023,(R (R Z5362 u63 63) u127 127),Z1023,Z1023⟩,⟨(R Z1844 u44 44),(R Z6286 u116 116),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2677,Z7042,Z2677,Z2677⟩⟩,⟨⟨Z491,Z4490,Z491,Z491⟩,⟨(R u84 Z1221 84),(R (R (R Z5631 u45 45) u63 63) u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u71 Z2010 71),(R Z6566 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7197,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z652,(R (R Z4783 u63 63) u127 127),Z652,Z652⟩,⟨(R u84 Z1435 84),(R (R Z5782 u63 63) u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u108 Z2177 108),Z6757,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3437,(R Z7375 u116 116),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3754,Z7668,(R Z166 u20 20)⟩,⟨Z811,(R Z5008 u53 53),Z811,Z811⟩,⟨Z1746,Z6066,Z1746,Z1746⟩,⟨(R u108 Z2493 108),Z6910,(R u108 Z2493 108),(R u108 Z2493 108)⟩⟩,⟨⟨(R u71 Z365 71),Z4062,(R Z7821 u116 116),(R u71 Z365 71)⟩,⟨(R Z1075 u69 69),Z5409,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z1900,(R (R u61 Z6343 61) u116 116),Z1900,Z1900⟩,⟨(R Z2771 u125 125),Z7076,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u107 Z535 107),Z4578,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u121 Z1279 121),Z5658,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2042,(R u61 Z6619 61),Z2042,Z2042⟩,⟨(R u126 Z3200 126),Z7241,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z691,Z4835,Z691,Z691⟩,⟨Z1559,Z5840,Z1559,Z1559⟩,⟨(R u108 (R u107 Z2270 107) 108),Z6786,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3501,Z7418,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3568,(R Z7459 u116 116),(R u1 Z17 1)⟩,⟨(R u71 Z736 71),(R (R Z4867 u63 63) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5868 u63 63) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2334,Z6832,Z2334,Z2334⟩⟩,⟨⟨Z288,Z3824,Z7718,Z288⟩,⟨(R u84 (R u82 Z905 82) 84),Z5048,(R u84 (R u82 Z905 82) 84),(R u84 (R u82 Z905 82) 84)⟩,⟨Z1771,(R u61 Z6143 61),Z1771,Z1771⟩,⟨(R (R (R Z2584 u18 18) u49 49) u58 58),Z6975,(R (R (R Z2584 u18 18) u49 49) u58 58),(R (R (R Z2584 u18 18) u49 49) u58 58)⟩⟩,⟨⟨Z436,Z4294,Z436,Z436⟩,⟨(R u7 Z1148 7),(R (R Z5534 u29 29) u45 45),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6470,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2884,(R (R Z7135 u28 28) u116 116),Z2884,Z2884⟩⟩,⟨⟨Z583,Z4686,Z583,Z583⟩,⟨Z1373,(R (R Z5706 u63 63) u127 127),Z1373,Z1373⟩,⟨Z2075,Z6713,Z2075,Z2075⟩,⟨Z3339,Z7275,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3619,Z7571,(R u1 Z39 1)⟩,⟨Z777,(R (R Z4897 u63 63) u127 127),Z777,Z777⟩,⟨(R Z1656 u94 94),Z5966,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u126 Z2393 126),Z6856,(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨(R u7 Z316 7),Z3899,(R Z7753 u28 28),(R u7 Z316 7)⟩,⟨Z961,(R (R (R Z5309 u53 53) u63 63) u127 127),Z961,Z961⟩,⟨Z1818,Z6214,Z1818,Z1818⟩,⟨(R Z2660 u116 116),Z7016,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z478,(R (R (R Z4418 u29 29) u63 63) u127 127),Z478,Z478⟩,⟨Z1197,(R (R (R Z5580 u29 29) u63 63) u127 127),Z1197,Z1197⟩,⟨Z1977,(R u61 Z6531 61),Z1977,Z1977⟩,⟨(R u121 Z2951 121),(R Z7172 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z631,Z4738,Z631,Z631⟩,⟨Z1421,(R (R Z5751 u63 63) u127 127),Z1421,Z1421⟩,⟨(R u121 Z2128 121),Z6737,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3390,Z7326,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3675,Z7618,(R u7 (R u1 Z99 1) 7)⟩,⟨Z799,(R Z4977 u29 29),Z799,Z799⟩,⟨Z1712,Z6018,Z1712,Z1712⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z6881 u116 116),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4018 u45 45),(R Z7785 u116 116),(R u7 Z337 7)⟩,⟨(R (R Z1049 u29 29) u53 53),Z5376,(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,⟨Z1851,(R u61 Z6307 61),Z1851,Z1851⟩,⟨(R Z2688 u20 20),Z7048,(R Z2688 u20 20),(R Z2688 u20 20)⟩⟩,⟨⟨Z499,Z4506,Z499,Z499⟩,⟨(R u84 Z1225 84),Z5635,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u71 Z2018 71),(R u61 Z6579 61),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3048 121),(R Z7217 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z663,Z4794,Z663,Z663⟩,⟨(R u84 Z1440 84),(R (R Z5787 u63 63) u127 127),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z6762 u116 116),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3445,Z7382,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3760,Z7675,(R u84 Z184 84)⟩,⟨(R u82 (R u65 Z845 65) 82),(R Z5017 u53 53),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1752,Z6074,Z1752,Z1752⟩,⟨(R u108 Z2499 108),Z6920,(R u108 Z2499 108),(R u108 Z2499 108)⟩⟩,⟨⟨(R u71 Z369 71),Z4082,Z7826,(R u71 Z369 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5415,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1908,Z6414,Z1908,Z1908⟩,⟨(R (R Z2849 u53 53) u63 63),(R Z7097 u28 28),(R (R Z2849 u53 53) u63 63),(R (R Z2849 u53 53) u63 63)⟩⟩,⟨⟨Z547,(R Z4622 u45 45),Z547,Z547⟩,⟨(R (R (R (R (R Z1310 u18 18) u25 25) u28 28) u30 30) u58 58),Z5670,(R (R (R (R (R Z1310 u18 18) u25 25) u28 28) u30 30) u58 58),(R (R (R (R (R Z1310 u18 18) u25 25) u28 28) u30 30) u58 58)⟩,⟨Z2052,Z6630,Z2052,Z2052⟩,⟨(R u126 Z3301 126),(R Z7248 u28 28),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R Z701 u94 94),Z4839,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R Z1579 u29 29) u63 63),(R (R Z5846 u63 63) u127 127),(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z6791 u116 116),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3517,Z7428,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3575,(R Z7466 u116 116),(R u65 Z22 65)⟩,⟨(R u71 Z745 71),Z4883,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1638,(R u61 Z5875 61),Z1638,Z1638⟩,⟨(R Z2344 u125 125),(R Z6840 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩⟩,⟨⟨Z292,Z3854,(R Z7735 u28 28),Z292⟩,⟨(R u82 Z915 82),Z5054,(R u82 Z915 82),(R u82 Z915 82)⟩,⟨(R Z1789 u43 43),Z6158,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R (R Z2607 u116 116) u118 118),Z6987,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨Z453,(R (R Z4311 u63 63) u127 127),Z453,Z453⟩,⟨(R u71 Z1163 71),(R (R Z5547 u29 29) u53 53),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1954,(R Z6494 u28 28),Z1954,Z1954⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7150 u116 116),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u108 Z588 108),Z4702,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1378,(R (R (R Z5731 u45 45) u63 63) u127 127),Z1378,Z1378⟩,⟨Z2079,Z6720,Z2079,Z2079⟩,⟨Z3355,(R Z7281 u116 116),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3644,Z7587,(R u65 Z62 65)⟩,⟨Z782,Z4901,Z782,Z782⟩,⟨(R u1 Z1666 1),Z5982,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2426 u43 43) u63 63),(R Z6861 u116 116),(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩⟩,⟨⟨(R u71 Z321 71),Z3947,(R (R Z7761 u28 28) u116 116),(R u71 Z321 71)⟩,⟨(R u84 (R u82 Z999 82) 84),(R (R (R Z5339 u29 29) u63 63) u127 127),(R u84 (R u82 Z999 82) 84),(R u84 (R u82 Z999 82) 84)⟩,⟨Z1824,(R u61 Z6247 61),Z1824,Z1824⟩,⟨(R Z2664 u116 116),Z7022,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z483,(R Z4454 u53 53),Z483,Z483⟩,⟨(R Z1207 u20 20),(R (R (R Z5586 u29 29) u63 63) u127 127),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u7 Z1987 7),(R Z6542 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2956 121),Z7183,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z638,Z4745,Z638,Z638⟩,⟨Z1426,(R (R Z5773 u63 63) u127 127),Z1426,Z1426⟩,⟨(R (R (R Z2160 u41 41) u44 44) u58 58),Z6742,(R (R (R Z2160 u41 41) u44 44) u58 58),(R (R (R Z2160 u41 41) u44 44) u58 58)⟩,⟨Z3422,Z7346,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3696,(R Z7645 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z803,(R Z4987 u53 53),Z803,Z803⟩,⟨Z1726,Z6034,Z1726,Z1726⟩,⟨Z2482,Z6894,Z2482,Z2482⟩⟩,⟨⟨(R u7 Z341 7),Z4030,(R Z7801 u116 116),(R u7 Z341 7)⟩,⟨Z1056,(R (R Z5381 u63 63) u127 127),Z1056,Z1056⟩,⟨(R u108 Z1859 108),(R u61 Z6319 61),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2757,Z7061,Z2757,Z2757⟩⟩,⟨⟨(R Z518 u43 43),Z4514,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1232,(R Z5639 u53 53),Z1232,Z1232⟩,⟨(R u71 Z2023 71),(R Z6594 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3071,(R Z7225 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4821 u29 29),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1487,(R (R Z5824 u45 45) u53 53),Z1487,Z1487⟩,⟨(R u108 (R u107 Z2223 107) 108),Z6773,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨Z3454,(R Z7390 u116 116),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3776,(R Z7690 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u65 Z853 65),(R Z5030 u45 45),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1756,(R Z6094 u116 116),Z1756,Z1756⟩,⟨(R u121 Z2538 121),Z6926,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4095,Z7834,(R u1 Z389 1)⟩,⟨(R u82 Z1108 82),(R (R Z5423 u29 29) u45 45),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R Z1919 u69 69),Z6426,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2855,Z7111,Z2855,Z2855⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4643 u45 45),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u82 Z1316 82),Z5691,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z2057,(R Z6646 u116 116),Z2057,Z2057⟩,⟨(R u126 Z3305 126),(R Z7252 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z705,Z4847,Z705,Z705⟩,⟨Z1584,(R (R Z5851 u63 63) u127 127),Z1584,Z1584⟩,⟨(R u108 (R u107 Z2278 107) 108),Z6809,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨Z3524,Z7438,Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3546,(R Z7446 u28 28),(R u1 Z5 1)⟩,⟨(R u7 Z716 7),Z4856,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1601 u127 127),(R (R (R Z5859 u53 53) u63 63) u127 127),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u108 Z2283 108),(R Z6816 u116 116),(R u108 Z2283 108),(R u108 Z2283 108)⟩⟩,⟨⟨Z267,Z3793,Z7705,Z267⟩,⟨(R u84 (R u82 Z894 82) 84),Z5039,(R u84 (R u82 Z894 82) 84),(R u84 (R u82 Z894 82) 84)⟩,⟨Z1761,Z6118,Z1761,Z1761⟩,⟨(R u121 Z2548 121),Z6939,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4119 u63 63) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1135 7),(R (R Z5498 u63 63) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1924,(R Z6442 u116 116),Z1924,Z1924⟩,⟨(R Z2872 u127 127),(R Z7126 u116 116),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u108 Z576 108),Z4654,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1341,(R (R Z5697 u63 63) u127 127),Z1341,Z1341⟩,⟨Z2067,(R (R u61 Z6667 61) u116 116),Z2067,Z2067⟩,⟨Z3319,Z7260,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3610,Z7474,(R u65 Z31 65)⟩,⟨Z754,(R (R Z4888 u63 63) u127 127),Z754,Z754⟩,⟨Z1649,(R u61 Z5935 61),Z1649,Z1649⟩,⟨(R u126 Z2380 126),(R (R Z6846 u28 28) u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨(R Z297 u69 69),Z3863,(R Z7745 u28 28),(R Z297 u69 69)⟩,⟨(R Z942 u20 20),(R Z5233 u29 29),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u107 Z1796 107),(R u61 Z6187 61),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2632,(R (R Z6999 u28 28) u116 116),Z2632,Z2632⟩⟩,⟨⟨Z467,Z4362,Z467,Z467⟩,⟨(R u71 Z1172 71),(R (R Z5568 u29 29) u53 53),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1963,Z6506,Z1963,Z1963⟩,⟨Z2924,Z7157,Z2924,Z2924⟩⟩,⟨⟨(R Z620 u29 29),(R (R (R Z4718 u53 53) u63 63) u127 127),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1386,Z5741,Z1386,Z1386⟩,⟨(R u121 Z2115 121),Z6726,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3375,(R Z7292 u116 116),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3653,Z7599,(R u82 (R u65 Z67 65) 82)⟩,⟨Z790,Z4946,Z790,Z790⟩,⟨(R u65 Z1695 65),Z5998,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u107 Z2434 107),(R Z6867 u116 116),(R u107 Z2434 107),(R u107 Z2434 107)⟩⟩,⟨⟨(R u71 Z330 71),Z3990,(R Z7774 u116 116),(R u71 Z330 71)⟩,⟨(R u84 (R u82 Z1010 82) 84),Z5352,(R u84 (R u82 Z1010 82) 84),(R u84 (R u82 Z1010 82) 84)⟩,⟨Z1834,Z6266,Z1834,Z1834⟩,⟨Z2671,Z7038,Z2671,Z2671⟩⟩,⟨⟨Z488,(R Z4482 u45 45),Z488,Z488⟩,⟨(R u84 Z1215 84),(R Z5626 u45 45),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u7 Z1996 7),(R Z6558 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7194,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z649 u69 69),(R (R Z4750 u63 63) u127 127),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1432,(R (R Z5778 u63 63) u127 127),Z1432,Z1432⟩,⟨Z2171,Z6753,Z2171,Z2171⟩,⟨Z3430,(R (R Z7360 u28 28) u116 116),Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z163,Z3715,Z7660,Z163⟩,⟨Z808,Z4999,Z808,Z808⟩,⟨Z1741,(R u61 Z6051 61),Z1741,Z1741⟩,⟨Z2489,Z6905,Z2489,Z2489⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4047 u63 63) u127 127),(R Z7817 u116 116),(R u71 Z362 71)⟩,⟨(R Z1072 u69 69),Z5405,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R (R Z1897 u45 45) u53 53),Z6330,(R (R Z1897 u45 45) u53 53),(R (R Z1897 u45 45) u53 53)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7073,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u107 Z526 107),Z4566,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u121 Z1274 121),Z5650,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2036,(R u61 Z6607 61),Z2036,Z2036⟩,⟨(R u108 Z3107 108),Z7233,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z683,Z4832,Z683,Z683⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R (R (R Z5834 u45 45) u53 53) u63 63) u127 127),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u107 Z2235 107),Z6782,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3472,Z7415,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3563,(R (R Z7451 u28 28) u116 116),(R u1 Z14 1)⟩,⟨(R u7 Z723 7),(R Z4864 u53 53),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1605 u127 127),(R (R (R Z5865 u53 53) u63 63) u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2325,Z6824,Z2325,Z2325⟩⟩,⟨⟨Z285,Z3820,Z7713,Z285⟩,⟨(R u84 (R u82 Z902 82) 84),(R Z5043 u53 53),(R u84 (R u82 Z902 82) 84),(R u84 (R u82 Z902 82) 84)⟩,⟨Z1765,Z6134,Z1765,Z1765⟩,⟨Z2560,Z6964,Z2560,Z2560⟩⟩,⟨⟨(R u65 Z428 65),Z4275,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1143 7),(R (R (R Z5520 u29 29) u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1937,(R u61 (R Z6455 u28 28) 61),Z1937,Z1937⟩,⟨(R Z2876 u127 127),(R Z7131 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z580,(R (R Z4671 u63 63) u127 127),Z580,Z580⟩,⟨Z1368,(R Z5703 u53 53),Z1368,Z1368⟩,⟨Z2071,(R u61 Z6687 61),Z2071,Z2071⟩,⟨Z3333,(R Z7270 u116 116),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z35,Z3615,(R Z7481 u116 116),Z35⟩,⟨Z771,Z4892,Z771,Z771⟩,⟨(R Z1653 u94 94),(R u61 Z5959 61),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u126 Z2388 126),Z6850,(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨(R u7 Z305 7),Z3875,(R Z7749 u28 28),(R u7 Z305 7)⟩,⟨(R u84 Z948 84),(R (R Z5288 u45 45) u53 53),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u107 Z1805 107),Z6206,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2656,Z7010,Z2656,Z2656⟩⟩,⟨⟨Z473,(R (R Z4407 u29 29) u53 53),Z473,Z473⟩,⟨Z1184,(R Z5574 u29 29),Z1184,Z1184⟩,⟨(R Z1974 u118 118),Z6522,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R Z2928 u118 118),Z7162,(R Z2928 u118 118),(R Z2928 u118 118)⟩⟩,⟨⟨Z626,(R (R Z4727 u63 63) u127 127),Z626,Z626⟩,⟨Z1391,(R Z5748 u53 53),Z1391,Z1391⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6732,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3385,Z7301,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3666,Z7613,(R u82 (R u65 Z71 65) 82)⟩,⟨Z796,Z4950,Z796,Z796⟩,⟨(R u65 Z1703 65),(R u61 Z6007 61),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2454,(R Z6872 u116 116),Z2454,Z2454⟩⟩,⟨⟨Z334,Z4007,Z7781,Z334⟩,⟨(R Z1044 u29 29),Z5370,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1845,(R u61 Z6291 61),Z1845,Z1845⟩,⟨Z2678,(R Z7043 u28 28),Z2678,Z2678⟩⟩,⟨⟨Z492,Z4494,Z492,Z492⟩,⟨Z1222,Z5632,Z1222,Z1222⟩,⟨(R u71 Z2012 71),(R u61 (R Z6567 u28 28) 61),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7199,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z653,(R Z4785 u29 29),Z653,Z653⟩,⟨Z1436,(R Z5783 u53 53),Z1436,Z1436⟩,⟨Z2187,Z6758,Z2187,Z2187⟩,⟨Z3439,Z7377,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3756,(R Z7671 u116 116),(R u84 Z179 84)⟩,⟨(R u1 Z823 1),Z5010,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1749,(R u61 Z6067 61),Z1749,Z1749⟩,⟨Z2495,Z6911,Z2495,Z2495⟩⟩,⟨⟨(R u71 Z366 71),Z4074,Z7822,(R u71 Z366 71)⟩,⟨Z1076,Z5410,Z1076,Z1076⟩,⟨Z1902,Z6406,Z1902,Z1902⟩,⟨Z2825,Z7077,Z2825,Z2825⟩⟩,⟨⟨(R u107 Z538 107),Z4582,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u121 Z1280 121),(R Z5659 u53 53),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2044,(R Z6622 u116 116),Z2044,Z2044⟩,⟨(R u126 Z3202 126),Z7242,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z693,Z4836,Z693,Z693⟩,⟨(R Z1574 u29 29),Z5841,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u108 (R u107 Z2271 107) 108),Z6787,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3503,(R Z7421 u116 116),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3569,Z7461,(R u1 Z18 1)⟩,⟨(R u71 Z739 71),(R Z4877 u45 45),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5870 u53 53) u63 63) u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2336,Z6833,Z2336,Z2336⟩⟩,⟨⟨Z289,Z3825,(R Z7721 u116 116),Z289⟩,⟨(R u84 (R u82 Z906 82) 84),(R (R Z5050 u63 63) u127 127),(R u84 (R u82 Z906 82) 84),(R u84 (R u82 Z906 82) 84)⟩,⟨Z1777,Z6146,Z1777,Z1777⟩,⟨(R (R (R (R Z2585 u18 18) u49 49) u54 54) u58 58),Z6976,(R (R (R (R Z2585 u18 18) u49 49) u54 54) u58 58),(R (R (R (R Z2585 u18 18) u49 49) u54 54) u58 58)⟩⟩,⟨⟨Z440,(R Z4298 u53 53),Z440,Z440⟩,⟨(R u7 Z1149 7),(R (R Z5538 u29 29) u53 53),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z1950 u46 46) u54 54),(R u61 Z6471 61),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2885,Z7139,Z2885,Z2885⟩⟩,⟨⟨Z584,(R (R Z4690 u63 63) u127 127),Z584,Z584⟩,⟨Z1374,(R (R Z5707 u63 63) u127 127),Z1374,Z1374⟩,⟨Z2076,Z6715,Z2076,Z2076⟩,⟨Z3351,(R Z7276 u116 116),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3620,Z7572,(R u1 Z40 1)⟩,⟨Z778,(R Z4898 u53 53),Z778,Z778⟩,⟨(R Z1658 u94 94),Z5970,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u126 Z2394 126),Z6857,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨(R u7 Z317 7),Z3915,(R Z7754 u28 28),(R u7 Z317 7)⟩,⟨Z969,(R (R Z5312 u63 63) u127 127),Z969,Z969⟩,⟨Z1819,(R u61 Z6215 61),Z1819,Z1819⟩,⟨(R Z2661 u116 116),Z7017,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z479,(R (R (R Z4419 u29 29) u63 63) u127 127),Z479,Z479⟩,⟨Z1198,(R (R Z5581 u29 29) u53 53),Z1198,Z1198⟩,⟨(R u7 Z1981 7),(R Z6534 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2952 121),Z7173,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z632,Z4739,Z632,Z632⟩,⟨(R u84 Z1422 84),(R (R Z5752 u63 63) u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2136,(R Z6738 u28 28),Z2136,Z2136⟩,⟨Z3412,Z7337,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3677,(R Z7625 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨Z800,(R (R (R Z4978 u29 29) u63 63) u127 127),Z800,Z800⟩,⟨Z1713,(R Z6022 u116 116),Z1713,Z1713⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z6883 u116 116),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4019 u45 45),Z7797,(R u7 Z338 7)⟩,⟨Z1051,Z5377,Z1051,Z1051⟩,⟨(R u108 Z1853 108),(R Z6310 u28 28),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2689 u20 20),(R Z7051 u116 116),(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨Z514,(R (R Z4509 u63 63) u127 127),Z514,Z514⟩,⟨(R u84 Z1226 84),Z5636,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u71 Z2019 71),Z6582,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7220,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R Z674 u46 46),Z4796,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1443,(R (R Z5788 u63 63) u127 127),Z1443,Z1443⟩,⟨(R u108 (R u107 Z2220 107) 108),Z6764,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3446,Z7383,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3762,(R Z7676 u116 116),(R u84 Z186 84)⟩,⟨(R u82 (R u65 Z847 65) 82),Z5018,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1753,(R u61 Z6075 61),Z1753,Z1753⟩,⟨Z2500,(R Z6922 u28 28),Z2500,Z2500⟩⟩,⟨⟨(R u71 Z370 71),Z4083,(R Z7830 u116 116),(R u71 Z370 71)⟩,⟨(R (R (R Z1101 u18 18) u30 30) u54 54),(R (R Z5416 u63 63) u127 127),(R (R (R Z1101 u18 18) u30 30) u54 54),(R (R (R Z1101 u18 18) u30 30) u54 54)⟩,⟨Z1909,Z6418,Z1909,Z1909⟩,⟨(R Z2850 u63 63),Z7100,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z548,(R Z4623 u45 45),Z548,Z548⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R Z5671 u63 63) u127 127),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,⟨Z2053,Z6634,Z2053,Z2053⟩,⟨(R u126 Z3302 126),(R Z7249 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z702 u94 94),Z4842,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1580,(R Z5848 u53 53),Z1580,Z1580⟩,⟨(R u108 (R u107 Z2275 107) 108),Z6792,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨Z3519,(R Z7432 u116 116),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3579,Z7468,(R u65 Z23 65)⟩,⟨(R u71 Z746 71),Z4884,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1639,(R u61 Z5883 61),Z1639,Z1639⟩,⟨(R Z2345 u125 125),(R Z6841 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩⟩,⟨⟨Z293,Z3859,(R (R Z7739 u28 28) u116 116),Z293⟩,⟨Z928,(R (R Z5055 u63 63) u127 127),Z928,Z928⟩,⟨(R Z1790 u43 43),(R u61 Z6159 61),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2613,(R Z6993 u28 28),Z2613,Z2613⟩⟩,⟨⟨Z456,Z4322,Z456,Z456⟩,⟨(R u71 Z1165 71),(R (R (R Z5550 u29 29) u63 63) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1955,(R u61 (R Z6495 u28 28) 61),Z1955,Z1955⟩,⟨(R (R Z2904 u54 54) u64 64),Z7152,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u108 Z590 108),(R (R Z4705 u63 63) u127 127),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1379,Z5736,Z1379,Z1379⟩,⟨Z2080,(R Z6721 u28 28),Z2080,Z2080⟩,⟨Z3357,Z7282,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3645,(R Z7591 u28 28),(R u65 Z63 65)⟩,⟨Z783,(R (R Z4902 u63 63) u127 127),Z783,Z783⟩,⟨(R u1 Z1672 1),Z5986,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2427 u43 43) u45 45) u63 63),Z6862,(R (R (R Z2427 u43 43) u45 45) u63 63),(R (R (R Z2427 u43 43) u45 45) u63 63)⟩⟩,⟨⟨(R u71 Z322 71),Z3955,(R (R Z7766 u28 28) u116 116),(R u71 Z322 71)⟩,⟨(R u84 Z1001 84),Z5341,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1825,Z6250,Z1825,Z1825⟩,⟨Z2665,Z7024,Z2665,Z2665⟩⟩,⟨⟨Z484,(R (R Z4466 u63 63) u127 127),Z484,Z484⟩,⟨(R Z1208 u20 20),(R (R Z5597 u63 63) u127 127),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u7 Z1990 7),(R Z6546 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2957 121),Z7189,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z641,Z4746,Z641,Z641⟩,⟨Z1427,Z5774,Z1427,Z1427⟩,⟨(R (R (R Z2161 u41 41) u46 46) u58 58),Z6743,(R (R (R Z2161 u41 41) u46 46) u58 58),(R (R (R Z2161 u41 41) u46 46) u58 58)⟩,⟨Z3424,Z7347,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3708,(R Z7646 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z804,Z4988,Z804,Z804⟩,⟨Z1729,(R u61 Z6035 61),Z1729,Z1729⟩,⟨(R u108 Z2485 108),Z6895,(R u108 Z2485 108),(R u108 Z2485 108)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4034 u53 53),Z7802,(R u7 Z342 7)⟩,⟨Z1058,(R (R Z5393 u45 45) u53 53),Z1058,Z1058⟩,⟨(R u108 Z1862 108),Z6322,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2758,Z7062,Z2758,Z2758⟩⟩,⟨⟨(R Z519 u43 43),(R Z4523 u45 45),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u121 Z1265 121),(R (R Z5642 u63 63) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2024,(R u61 Z6599 61),Z2024,Z2024⟩,⟨(R (R (R (R Z3092 u44 44) u58 58) u59 59) u64 64),Z7227,(R (R (R (R Z3092 u44 44) u58 58) u59 59) u64 64),(R (R (R (R Z3092 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4822 u29 29) u53 53),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1490,(R (R (R Z5827 u45 45) u63 63) u127 127),Z1490,Z1490⟩,⟨(R u108 (R u107 Z2224 107) 108),Z6774,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3456,Z7391,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3778,(R Z7691 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u65 Z854 65),(R (R (R Z5035 u45 45) u63 63) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1757,(R u61 Z6099 61),Z1757,Z1757⟩,⟨(R u121 Z2541 121),Z6927,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4098,(R Z7835 u116 116),(R u1 Z392 1)⟩,⟨(R u82 Z1114 82),(R (R (R Z5430 u29 29) u63 63) u127 127),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R Z1920 u69 69),(R u61 Z6427 61),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2857,Z7112,Z2857,Z2857⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R (R (R Z4645 u45 45) u63 63) u127 127),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1317,(R (R Z5692 u63 63) u127 127),Z1317,Z1317⟩,⟨Z2058,Z6650,Z2058,Z2058⟩,⟨(R u126 Z3306 126),(R Z7254 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4848 u63 63) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1585,(R (R Z5852 u63 63) u127 127),Z1585,Z1585⟩,⟨(R u108 Z2279 108),Z6810,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3528,(R Z7442 u116 116),Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3547,(R Z7447 u28 28),(R u1 Z6 1)⟩,⟨(R u7 Z719 7),Z4857,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1602 u127 127),Z5860,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u108 Z2284 108),(R Z6819 u28 28),(R u108 Z2284 108),(R u108 Z2284 108)⟩⟩,⟨⟨Z268,Z3795,Z7706,Z268⟩,⟨(R u82 Z897 82),Z5040,(R u82 Z897 82),(R u82 Z897 82)⟩,⟨Z1762,Z6126,Z1762,Z1762⟩,⟨(R u121 Z2550 121),Z6940,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4251 u63 63) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1137 7),(R (R (R Z5505 u53 53) u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1925,Z6446,Z1925,Z1925⟩,⟨(R Z2873 u127 127),(R Z7128 u28 28),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z577,(R Z4658 u53 53),Z577,Z577⟩,⟨Z1358,Z5699,Z1358,Z1358⟩,⟨Z2068,(R u61 Z6679 61),Z2068,Z2068⟩,⟨Z3321,Z7265,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3611,Z7476,(R u65 Z32 65)⟩,⟨Z758,Z4889,Z758,Z758⟩,⟨Z1650,(R (R u61 Z5947 61) u116 116),Z1650,Z1650⟩,⟨(R u126 Z2382 126),(R Z6847 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨(R Z298 u69 69),Z3864,(R (R Z7746 u28 28) u116 116),(R Z298 u69 69)⟩,⟨Z943,(R (R (R Z5234 u29 29) u63 63) u127 127),Z943,Z943⟩,⟨Z1797,(R u61 Z6191 61),Z1797,Z1797⟩,⟨Z2651,Z7002,Z2651,Z2651⟩⟩,⟨⟨Z469,(R (R Z4366 u63 63) u127 127),Z469,Z469⟩,⟨(R u71 Z1174 71),(R (R (R Z5571 u29 29) u63 63) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1965,(R u61 Z6507 61),Z1965,Z1965⟩,⟨(R (R Z2925 u116 116) u118 118),Z7158,(R (R Z2925 u116 116) u118 118),(R (R Z2925 u116 116) u118 118)⟩⟩,⟨⟨(R Z621 u45 45),(R (R (R Z4719 u53 53) u63 63) u127 127),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1388,(R (R Z5742 u63 63) u127 127),Z1388,Z1388⟩,⟨(R u121 Z2117 121),Z6728,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3378,(R Z7297 u28 28),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3658,Z7605,(R u65 Z68 65)⟩,⟨Z791,Z4947,Z791,Z791⟩,⟨(R u65 Z1698 65),Z6002,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u107 Z2438 107),Z6868,(R u107 Z2438 107),(R u107 Z2438 107)⟩⟩,⟨⟨(R u71 Z331 71),Z3998,Z7776,(R u71 Z331 71)⟩,⟨(R u84 Z1013 84),Z5353,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1837,Z6270,Z1837,Z1837⟩,⟨Z2672,Z7040,Z2672,Z2672⟩⟩,⟨⟨Z489,(R Z4483 u45 45),Z489,Z489⟩,⟨Z1217,(R Z5627 u45 45),Z1217,Z1217⟩,⟨(R u7 Z1997 7),(R (R Z6562 u28 28) u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7195,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z650 u69 69),Z4778,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1433,Z5780,Z1433,Z1433⟩,⟨(R u108 Z2173 108),(R Z6754 u28 28),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3433,Z7364,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3750,Z7661,(R Z164 u20 20)⟩,⟨Z809,(R (R Z5001 u63 63) u127 127),Z809,Z809⟩,⟨Z1743,Z6058,Z1743,Z1743⟩,⟨Z2490,(R Z6907 u28 28),Z2490,Z2490⟩⟩,⟨⟨(R u71 Z363 71),Z4058,Z7818,(R u71 Z363 71)⟩,⟨(R Z1073 u69 69),Z5406,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z1898,Z6338,Z1898,Z1898⟩,⟨(R (R Z2769 u118 118) u125 125),Z7074,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u107 Z529 107),Z4570,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u121 Z1276 121),(R (R Z5651 u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2038,(R u61 Z6611 61),Z2038,Z2038⟩,⟨(R u108 Z3116 108),(R Z7236 u116 116),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z685,Z4833,Z685,Z685⟩,⟨(R Z1499 u125 125),(R (R (R Z5836 u45 45) u63 63) u127 127),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u107 Z2241 107),(R Z6783 u28 28),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3498,Z7416,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3564,(R Z7452 u28 28),(R u1 Z15 1)⟩,⟨(R u7 Z725 7),Z4865,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1606,Z5866,Z1606,Z1606⟩,⟨Z2330,(R Z6827 u116 116),Z2330,Z2330⟩⟩,⟨⟨Z286,Z3821,(R Z7716 u116 116),Z286⟩,⟨(R u84 (R u82 Z903 82) 84),Z5044,(R u84 (R u82 Z903 82) 84),(R u84 (R u82 Z903 82) 84)⟩,⟨Z1766,Z6138,Z1766,Z1766⟩,⟨(R (R (R Z2581 u49 49) u54 54) u58 58),Z6965,(R (R (R Z2581 u49 49) u54 54) u58 58),(R (R (R Z2581 u49 49) u54 54) u58 58)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4283 u45 45),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1145 7),(R Z5530 u29 29),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z1945 u46 46) u54 54),(R u61 Z6459 61),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z2877 u127 127),(R Z7132 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u108 Z581 108),Z4674,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1369,(R (R (R Z5704 u53 53) u63 63) u127 127),Z1369,Z1369⟩,⟨Z2072,(R Z6702 u116 116),Z2072,Z2072⟩,⟨Z3335,Z7272,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3616,(R Z7488 u116 116),(R u1 Z36 1)⟩,⟨Z774,(R (R Z4893 u63 63) u127 127),Z774,Z774⟩,⟨(R Z1654 u94 94),Z5962,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u126 Z2390 126),Z6851,(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨(R u7 Z306 7),Z3881,(R Z7751 u28 28),(R u7 Z306 7)⟩,⟨(R u84 Z950 84),(R (R Z5297 u63 63) u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u107 Z1808 107),Z6210,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2657,Z7011,Z2657,Z2657⟩⟩,⟨⟨Z476,(R Z4414 u29 29),Z476,Z476⟩,⟨Z1191,(R (R (R Z5576 u29 29) u63 63) u127 127),Z1191,Z1191⟩,⟨(R Z1975 u118 118),(R Z6526 u116 116),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R Z2930 u116 116) u118 118),(R Z7165 u116 116),(R (R Z2930 u116 116) u118 118),(R (R Z2930 u116 116) u118 118)⟩⟩,⟨⟨Z628,(R (R Z4730 u63 63) u127 127),Z628,Z628⟩,⟨Z1392,(R (R (R Z5749 u53 53) u63 63) u127 127),Z1392,Z1392⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6733,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3386,Z7304,Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z88,Z3668,(R Z7616 u116 116),Z88⟩,⟨Z797,(R (R Z4951 u63 63) u127 127),Z797,Z797⟩,⟨(R u65 Z1704 65),Z6010,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2463,Z6875,Z2463,Z2463⟩⟩,⟨⟨(R u7 Z335 7),Z4010,Z7782,(R u7 Z335 7)⟩,⟨(R Z1046 u53 53),Z5371,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u108 Z1846 108),Z6298,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2680,Z7046,Z2680,Z2680⟩⟩,⟨⟨Z493,(R Z4498 u53 53),Z493,Z493⟩,⟨Z1223,Z5633,Z1223,Z1223⟩,⟨(R u71 Z2013 71),Z6570,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3046 121),(R Z7200 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z654,Z4787,Z654,Z654⟩,⟨(R u84 Z1437 84),(R (R (R Z5785 u53 53) u63 63) u127 127),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u108 (R u107 Z2216 107) 108),Z6759,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3441,Z7378,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3757,Z7672,(R u84 Z181 84)⟩,⟨(R u82 (R u65 Z840 65) 82),Z5015,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1750,Z6070,Z1750,Z1750⟩,⟨(R u108 Z2497 108),Z6912,(R u108 Z2497 108),(R u108 Z2497 108)⟩⟩,⟨⟨(R u71 Z367 71),Z4075,Z7824,(R u71 Z367 71)⟩,⟨Z1079,(R (R Z5411 u63 63) u127 127),Z1079,Z1079⟩,⟨Z1903,(R u61 Z6407 61),Z1903,Z1903⟩,⟨Z2832,Z7079,Z2832,Z2832⟩⟩,⟨⟨Z540,(R (R Z4586 u63 63) u127 127),Z540,Z540⟩,⟨Z1282,Z5661,Z1282,Z1282⟩,⟨Z2047,(R (R u61 Z6623 61) u116 116),Z2047,Z2047⟩,⟨(R u126 Z3205 126),Z7243,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z696,(R (R Z4837 u63 63) u127 127),Z696,Z696⟩,⟨(R (R Z1577 u29 29) u63 63),(R (R Z5842 u63 63) u127 127),(R (R Z1577 u29 29) u63 63),(R (R Z1577 u29 29) u63 63)⟩,⟨(R u108 (R u107 Z2272 107) 108),Z6788,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨Z3505,(R Z7424 u28 28),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3570,Z7462,(R u65 Z19 65)⟩,⟨(R u71 Z740 71),(R Z4881 u45 45),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5871 u53 53) u63 63) u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2339,(R Z6837 u116 116),Z2339,Z2339⟩⟩,⟨⟨Z290,Z3829,(R Z7725 u116 116),Z290⟩,⟨(R u82 Z909 82),(R Z5052 u53 53),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨(R Z1787 u43 43),Z6150,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R (R Z2586 u18 18) u54 54) u58 58),Z6985,(R (R (R Z2586 u18 18) u54 54) u58 58),(R (R (R Z2586 u18 18) u54 54) u58 58)⟩⟩,⟨⟨Z441,Z4306,Z441,Z441⟩,⟨(R u71 Z1158 71),(R Z5540 u29 29),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1951,(R Z6486 u116 116),Z1951,Z1951⟩,⟨Z2888,Z7145,Z2888,Z2888⟩⟩,⟨⟨(R u108 Z585 108),(R Z4694 u53 53),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1375,Z5712,Z1375,Z1375⟩,⟨Z2077,Z6716,Z2077,Z2077⟩,⟨Z3352,Z7278,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3633,Z7581,(R u1 Z42 1)⟩,⟨Z779,(R Z4899 u53 53),Z779,Z779⟩,⟨Z1659,(R u61 Z5971 61),Z1659,Z1659⟩,⟨Z2401,Z6858,Z2401,Z2401⟩⟩,⟨⟨(R u71 Z319 71),Z3931,(R Z7756 u28 28),(R u71 Z319 71)⟩,⟨(R u84 (R u82 Z997 82) 84),(R (R Z5336 u29 29) u53 53),(R u84 (R u82 Z997 82) 84),(R u84 (R u82 Z997 82) 84)⟩,⟨Z1821,(R Z6226 u116 116),Z1821,Z1821⟩,⟨(R Z2662 u116 116),(R Z7020 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z481,Z4422,Z481,Z481⟩,⟨(R Z1203 u20 20),(R (R (R (R Z5583 u29 29) u53 53) u63 63) u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1984 7),(R Z6538 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2953 121),Z7181,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z635,Z4741,Z635,Z635⟩,⟨Z1423,(R (R Z5764 u45 45) u53 53),Z1423,Z1423⟩,⟨(R (R (R (R Z2157 u41 41) u44 44) u46 46) u58 58),Z6740,(R (R (R (R Z2157 u41 41) u44 44) u46 46) u58 58),(R (R (R (R Z2157 u41 41) u44 44) u46 46) u58 58)⟩,⟨Z3413,Z7338,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3689,Z7636,(R u7 (R u1 Z101 1) 7)⟩,⟨Z801,Z4985,Z801,Z801⟩,⟨Z1723,(R (R u61 Z6023 61) u116 116),Z1723,Z1723⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6886,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),Z4022,Z7798,(R u7 Z339 7)⟩,⟨Z1053,Z5379,Z1053,Z1053⟩,⟨(R u108 Z1855 108),(R u61 (R Z6311 u28 28) 61),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R Z2691 u20 20),(R Z7058 u28 28),(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4510 u63 63) u127 127),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u84 Z1227 84),(R (R Z5637 u63 63) u127 127),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u71 Z2021 71),(R u61 Z6583 61),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3059 121),Z7221,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4797,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1484,(R (R (R Z5822 u45 45) u63 63) u127 127),Z1484,Z1484⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z6769 u28 28),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3447,Z7385,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3763,(R Z7680 u116 116),(R u84 Z187 84)⟩,⟨(R u65 Z849 65),Z5019,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1754,(R u61 Z6079 61),Z1754,Z1754⟩,⟨Z2504,Z6924,Z2504,Z2504⟩⟩,⟨⟨Z386,(R Z4090 u45 45),Z7831,Z386⟩,⟨(R u82 Z1103 82),(R (R Z5417 u63 63) u127 127),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1911,(R u61 Z6419 61),Z1911,Z1911⟩,⟨Z2852,Z7101,Z2852,Z2852⟩⟩,⟨⟨Z551,(R Z4630 u45 45),Z551,Z551⟩,⟨(R (R (R (R Z1312 u18 18) u25 25) u28 28) u58 58),(R Z5685 u45 45),(R (R (R (R Z1312 u18 18) u25 25) u28 28) u58 58),(R (R (R (R Z1312 u18 18) u25 25) u28 28) u58 58)⟩,⟨Z2054,(R u61 Z6635 61),Z2054,Z2054⟩,⟨(R u126 Z3303 126),(R Z7250 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z703 u94 94),Z4843,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1581,(R (R (R Z5849 u53 53) u63 63) u127 127),Z1581,Z1581⟩,⟨(R u108 (R u107 Z2276 107) 108),Z6807,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3521,(R Z7434 u28 28),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3606,Z7469,(R u65 Z25 65)⟩,⟨(R u71 Z748 71),(R Z4885 u53 53),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1640,(R u61 Z5911 61),Z1640,Z1640⟩,⟨(R Z2346 u125 125),(R Z6842 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨(R Z294 u69 69),Z3860,(R Z7741 u28 28),(R Z294 u69 69)⟩,⟨Z935,(R (R Z5056 u63 63) u127 127),Z935,Z935⟩,⟨(R Z1791 u43 43),(R Z6162 u116 116),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2619,(R Z6994 u28 28),Z2619,Z2619⟩⟩,⟨⟨Z459,Z4346,Z459,Z459⟩,⟨(R u71 Z1167 71),(R (R (R Z5562 u29 29) u45 45) u53 53),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1957,Z6498,Z1957,Z1957⟩,⟨Z2912,Z7153,Z2912,Z2912⟩⟩,⟨⟨(R u108 Z591 108),(R (R Z4706 u63 63) u127 127),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1381,(R (R Z5737 u63 63) u127 127),Z1381,Z1381⟩,⟨Z2081,Z6723,Z2081,Z2081⟩,⟨Z3359,(R Z7285 u116 116),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3647,(R Z7592 u28 28),(R u82 (R u65 Z64 65) 82)⟩,⟨Z785,(R (R Z4903 u63 63) u127 127),Z785,Z785⟩,⟨(R u65 Z1689 65),(R Z5990 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u107 Z2428 107),Z6863,(R u107 Z2428 107),(R u107 Z2428 107)⟩⟩,⟨⟨(R u71 Z327 71),Z3974,(R (R Z7768 u28 28) u116 116),(R u71 Z327 71)⟩,⟨(R u84 Z1002 84),Z5347,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1828,(R u61 Z6251 61),Z1828,Z1828⟩,⟨Z2667,(R Z7025 u116 116),Z2667,Z2667⟩⟩,⟨⟨Z485,(R (R Z4467 u63 63) u127 127),Z485,Z485⟩,⟨(R u84 Z1209 84),(R (R Z5607 u63 63) u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u7 Z1992 7),(R u61 (R Z6547 u28 28) 61),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2961 121),Z7190,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z644,(R Z4747 u53 53),Z644,Z644⟩,⟨(R u84 Z1428 84),(R Z5775 u53 53),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6745,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3425,Z7348,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3710,(R (R Z7650 u28 28) u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨Z805,Z4989,Z805,Z805⟩,⟨Z1735,(R u61 Z6039 61),Z1735,Z1735⟩,⟨(R u108 Z2486 108),(R Z6899 u116 116),(R u108 Z2486 108),(R u108 Z2486 108)⟩⟩,⟨⟨(R u7 Z343 7),Z4038,(R Z7806 u116 116),(R u7 Z343 7)⟩,⟨Z1064,(R (R (R Z5396 u45 45) u63 63) u127 127),Z1064,Z1064⟩,⟨(R Z1867 u116 116),(R u61 Z6323 61),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2761,Z7069,Z2761,Z2761⟩⟩,⟨⟨Z522,Z4530,Z522,Z522⟩,⟨(R u121 Z1268 121),(R (R Z5646 u63 63) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2030,Z6602,Z2030,Z2030⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),Z7230,(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z679,(R Z4823 u29 29),Z679,Z679⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R (R Z5831 u45 45) u63 63) u127 127),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u108 (R u107 Z2225 107) 108),(R Z6777 u116 116),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨Z3469,Z7411,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3780,(R (R Z7695 u28 28) u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u65 Z856 65),Z5036,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1758,Z6102,Z1758,Z1758⟩,⟨(R u121 Z2542 121),Z6935,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4102,Z7841,(R u1 Z398 1)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5449,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R Z1921 u69 69),Z6430,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2858,(R Z7118 u28 28),Z2858,Z2858⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R (R Z4646 u45 45) u63 63) u127 127),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u82 Z1322 82),Z5693,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2059,Z6654,Z2059,Z2059⟩,⟨(R Z3315 u127 127),(R (R Z7255 u28 28) u116 116),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u7 Z710 7),Z4849,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1590,Z5854,Z1590,Z1590⟩,⟨(R u108 Z2280 108),Z6811,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3530,Z7443,Z3530,Z3530⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3548,(R Z7448 u28 28),(R u1 Z7 1)⟩,⟨(R u7 Z720 7),Z4862,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1603 u127 127),(R (R Z5861 u63 63) u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u108 Z2294 108),Z6822,(R u108 Z2294 108),(R u108 Z2294 108)⟩⟩,⟨⟨Z269,Z3799,(R Z7710 u116 116),Z269⟩,⟨(R u82 Z899 82),(R (R Z5041 u63 63) u127 127),(R u82 Z899 82),(R u82 Z899 82)⟩,⟨Z1763,(R Z6130 u28 28),Z1763,Z1763⟩,⟨(R u121 Z2551 121),Z6943,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4266,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1139 7),Z5506,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1928,(R u61 Z6447 61),Z1928,Z1928⟩,⟨Z2874,(R Z7129 u28 28),Z2874,Z2874⟩⟩,⟨⟨Z578,Z4666,Z578,Z578⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),Z5700,(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨Z2069,(R Z6682 u116 116),Z2069,Z2069⟩,⟨Z3322,Z7266,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3612,(R Z7477 u116 116),(R u65 Z33 65)⟩,⟨Z768,(R Z4890 u53 53),Z768,Z768⟩,⟨Z1651,Z5954,Z1651,Z1651⟩,⟨(R u126 Z2384 126),Z6848,(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨(R u7 Z302 7),Z3866,(R Z7747 u28 28),(R u7 Z302 7)⟩,⟨(R u84 Z945 84),(R (R Z5246 u63 63) u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u107 Z1799 107),(R Z6194 u28 28),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2652,Z7003,Z2652,Z2652⟩⟩,⟨⟨Z470,(R Z4374 u29 29),Z470,Z470⟩,⟨(R u71 Z1175 71),(R Z5572 u29 29),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z1971 u118 118),(R u61 Z6511 61),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R Z2926 u116 116) u118 118),Z7160,(R (R Z2926 u116 116) u118 118),(R (R Z2926 u116 116) u118 118)⟩⟩,⟨⟨(R (R Z623 u29 29) u45 45),Z4722,(R (R Z623 u29 29) u45 45),(R (R Z623 u29 29) u45 45)⟩,⟨Z1389,Z5744,Z1389,Z1389⟩,⟨(R u121 Z2119 121),(R Z6729 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3382,Z7299,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3661,(R Z7610 u116 116),(R u82 (R u65 Z69 65) 82)⟩,⟨Z794,(R Z4948 u53 53),Z794,Z794⟩,⟨(R u65 Z1700 65),(R u61 Z6003 61),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u107 Z2440 107),Z6869,(R u107 Z2440 107),(R u107 Z2440 107)⟩⟩,⟨⟨(R u71 Z332 71),Z4002,Z7777,(R u71 Z332 71)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5360,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R Z1843 u44 44),(R u61 Z6271 61),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2674,Z7041,Z2674,Z2674⟩⟩,⟨⟨Z490,Z4486,Z490,Z490⟩,⟨(R u84 Z1219 84),(R (R Z5628 u45 45) u53 53),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u71 Z2007 71),(R (R u61 (R Z6563 u28 28) 61) u116 116),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7196,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z651 u69 69),Z4782,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u84 Z1434 84),Z5781,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u108 Z2175 108),Z6756,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3434,Z7370,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3753,Z7667,(R Z165 u20 20)⟩,⟨Z810,Z5007,Z810,Z810⟩,⟨Z1744,(R Z6062 u28 28),Z1744,Z1744⟩,⟨(R u108 Z2491 108),Z6909,(R u108 Z2491 108),(R u108 Z2491 108)⟩⟩,⟨⟨(R u71 Z364 71),Z4059,Z7820,(R u71 Z364 71)⟩,⟨(R Z1074 u69 69),(R (R Z5407 u63 63) u127 127),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1899,(R Z6342 u116 116),Z1899,Z1899⟩,⟨(R (R Z2770 u118 118) u125 125),Z7075,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u107 Z532 107),(R Z4574 u53 53),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u121 Z1277 121),(R (R Z5652 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2041,Z6618,Z2041,Z2041⟩,⟨(R Z3119 u116 116),Z7240,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z689,(R Z4834 u53 53),Z689,Z689⟩,⟨Z1553,(R (R (R Z5837 u45 45) u63 63) u127 127),Z1553,Z1553⟩,⟨(R u108 (R u107 Z2269 107) 108),Z6785,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3500,Z7417,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3566,Z7455,(R u1 Z16 1)⟩,⟨(R u71 Z733 71),Z4866,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1614,(R (R Z5867 u63 63) u127 127),Z1614,Z1614⟩,⟨Z2332,Z6831,Z2332,Z2332⟩⟩,⟨⟨Z287,Z3823,Z7717,Z287⟩,⟨(R u84 (R u82 Z904 82) 84),(R (R Z5046 u63 63) u127 127),(R u84 (R u82 Z904 82) 84),(R u84 (R u82 Z904 82) 84)⟩,⟨Z1768,Z6142,Z1768,Z1768⟩,⟨(R (R (R (R Z2582 u18 18) u49 49) u54 54) u58 58),(R Z6969 u116 116),(R (R (R (R Z2582 u18 18) u49 49) u54 54) u58 58),(R (R (R (R Z2582 u18 18) u49 49) u54 54) u58 58)⟩⟩,⟨⟨(R u65 Z431 65),Z4290,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1146 7),(R (R (R Z5531 u29 29) u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z1946 u46 46),Z6466,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2878,(R Z7134 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u108 Z582 108),Z4682,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1370,Z5705,Z1370,Z1370⟩,⟨Z2073,(R Z6710 u116 116),Z2073,Z2073⟩,⟨Z3337,Z7273,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3618,Z7569,(R u1 Z37 1)⟩,⟨Z776,Z4895,Z776,Z776⟩,⟨(R Z1655 u94 94),(R u61 Z5963 61),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u126 Z2391 126),(R Z6854 u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R u7 Z315 7),Z3895,(R (R Z7752 u28 28) u116 116),(R u7 Z315 7)⟩,⟨(R u84 Z952 84),(R (R Z5302 u63 63) u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1814,(R u61 Z6211 61),Z1814,Z1814⟩,⟨Z2658,(R Z7014 u116 116),Z2658,Z2658⟩⟩,⟨⟨Z477,(R (R (R Z4417 u29 29) u63 63) u127 127),Z477,Z477⟩,⟨Z1196,(R Z5578 u29 29),Z1196,Z1196⟩,⟨(R Z1976 u118 118),Z6530,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z2949 121),(R Z7170 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z629,(R (R Z4731 u63 63) u127 127),Z629,Z629⟩,⟨Z1393,Z5750,Z1393,Z1393⟩,⟨(R u121 Z2126 121),Z6735,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3388,(R Z7305 u116 116),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3672,Z7617,(R u7 (R u1 Z89 1) 7)⟩,⟨Z798,(R (R Z4975 u29 29) u53 53),Z798,Z798⟩,⟨Z1706,(R u61 Z6011 61),Z1706,Z1706⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6876 u116 116),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),Z4011,Z7784,(R u7 Z336 7)⟩,⟨(R (R Z1047 u29 29) u53 53),(R (R Z5372 u63 63) u127 127),(R (R Z1047 u29 29) u53 53),(R (R Z1047 u29 29) u53 53)⟩,⟨(R u108 Z1849 108),Z6306,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2683,Z7047,Z2683,Z2683⟩⟩,⟨⟨Z496,Z4502,Z496,Z496⟩,⟨Z1224,(R Z5634 u53 53),Z1224,Z1224⟩,⟨(R u71 Z2016 71),Z6574,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7216,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z657,Z4793,Z657,Z657⟩,⟨(R u84 Z1438 84),Z5786,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z6761,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3443,(R Z7381 u116 116),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3759,Z7673,(R u84 Z183 84)⟩,⟨(R u82 (R u65 Z843 65) 82),Z5016,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1751,(R u61 Z6071 61),Z1751,Z1751⟩,⟨(R u108 Z2498 108),(R Z6915 u116 116),(R u108 Z2498 108),(R u108 Z2498 108)⟩⟩,⟨⟨(R u71 Z368 71),Z4079,(R Z7825 u116 116),(R u71 Z368 71)⟩,⟨(R (R (R Z1098 u18 18) u30 30) u54 54),(R (R (R Z5414 u53 53) u63 63) u127 127),(R (R (R Z1098 u18 18) u30 30) u54 54),(R (R (R Z1098 u18 18) u30 30) u54 54)⟩,⟨Z1905,(R u61 (R Z6411 u28 28) 61),Z1905,Z1905⟩,⟨(R Z2848 u53 53),(R Z7080 u116 116),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z546,(R (R Z4587 u63 63) u127 127),Z546,Z546⟩,⟨Z1288,(R (R Z5662 u63 63) u127 127),Z1288,Z1288⟩,⟨Z2048,Z6626,Z2048,Z2048⟩,⟨(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126),(R Z7246 u116 116),(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126)⟩⟩,⟨⟨(R Z699 u94 94),Z4838,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1578 u63 63),Z5844,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u108 (R u107 Z2273 107) 108),Z6790,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3506,Z7427,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3572,Z7463,(R u65 Z21 65)⟩,⟨(R u71 Z742 71),(R (R (R Z4882 u45 45) u63 63) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1637,(R (R Z5872 u63 63) u127 127),Z1637,Z1637⟩,⟨(R Z2342 u125 125),(R Z6839 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩⟩,⟨⟨Z291,Z3830,(R Z7734 u28 28),Z291⟩,⟨(R u82 Z910 82),(R (R (R Z5053 u53 53) u63 63) u127 127),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1788,(R u61 Z6151 61),Z1788,Z1788⟩,⟨(R u82 Z2596 82),Z6986,(R u82 Z2596 82),(R u82 Z2596 82)⟩⟩,⟨⟨Z452,(R (R Z4310 u63 63) u127 127),Z452,Z452⟩,⟨(R u71 Z1161 71),(R (R (R Z5541 u29 29) u63 63) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1952,(R u61 Z6491 61),Z1952,Z1952⟩,⟨Z2897,Z7146,Z2897,Z2897⟩⟩,⟨⟨(R u108 Z587 108),Z4698,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1377,Z5715,Z1377,Z1377⟩,⟨Z2078,Z6718,Z2078,Z2078⟩,⟨Z3353,Z7280,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3642,Z7582,(R u1 Z44 1)⟩,⟨Z780,(R (R (R Z4900 u53 53) u63 63) u127 127),Z780,Z780⟩,⟨(R u1 Z1663 1),Z5978,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2423 u43 43) u45 45),Z6860,(R (R Z2423 u43 43) u45 45),(R (R Z2423 u43 43) u45 45)⟩⟩,⟨⟨(R u71 Z320 71),Z3935,(R (R Z7757 u28 28) u116 116),(R u71 Z320 71)⟩,⟨(R u84 (R u82 Z998 82) 84),(R Z5338 u29 29),(R u84 (R u82 Z998 82) 84),(R u84 (R u82 Z998 82) 84)⟩,⟨Z1822,(R u61 Z6231 61),Z1822,Z1822⟩,⟨(R Z2663 u116 116),Z7021,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z482,Z4450,Z482,Z482⟩,⟨(R Z1205 u20 20),(R (R (R Z5585 u29 29) u63 63) u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u7 Z1986 7),(R u61 (R Z6539 u28 28) 61),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2955 121),Z7182,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z637,Z4744,Z637,Z637⟩,⟨(R u84 Z1425 84),(R (R (R Z5767 u45 45) u63 63) u127 127),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R (R (R Z2159 u41 41) u44 44) u46 46) u58 58),Z6741,(R (R (R (R Z2159 u41 41) u44 44) u46 46) u58 58),(R (R (R (R Z2159 u41 41) u44 44) u46 46) u58 58)⟩,⟨Z3415,(R Z7341 u116 116),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3691,Z7637,(R u71 (R u65 Z115 65) 71)⟩,⟨Z802,Z4986,Z802,Z802⟩,⟨Z1724,(R u61 Z6031 61),Z1724,Z1724⟩,⟨(R u108 Z2481 108),(R Z6891 u28 28),(R u108 Z2481 108),(R u108 Z2481 108)⟩⟩,⟨⟨(R u7 Z340 7),Z4026,Z7800,(R u7 Z340 7)⟩,⟨Z1054,Z5380,Z1054,Z1054⟩,⟨Z1857,Z6318,Z1857,Z1857⟩,⟨(R Z2692 u20 20),Z7060,(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨(R Z517 u43 43),(R (R Z4511 u63 63) u127 127),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1228,Z5638,Z1228,Z1228⟩,⟨(R u71 Z2022 71),Z6590,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7222,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4798 u63 63) u127 127),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1485,(R Z5823 u45 45),Z1485,Z1485⟩,⟨(R u108 (R u107 Z2222 107) 108),Z6772,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3452,(R Z7386 u116 116),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z189,Z3764,(R Z7689 u28 28),Z189⟩,⟨(R u65 Z851 65),(R (R Z5020 u63 63) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1755,(R u61 Z6083 61),Z1755,Z1755⟩,⟨(R u121 Z2535 121),Z6925,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z387,(R Z4091 u45 45),(R Z7832 u116 116),Z387⟩,⟨Z1105,(R Z5418 u29 29),Z1105,Z1105⟩,⟨Z1914,Z6422,Z1914,Z1914⟩,⟨Z2854,(R Z7105 u116 116),Z2854,Z2854⟩⟩,⟨⟨Z557,(R Z4642 u45 45),Z557,Z557⟩,⟨(R (R (R (R Z1314 u18 18) u28 28) u30 30) u58 58),(R (R (R Z5686 u45 45) u63 63) u127 127),(R (R (R (R Z1314 u18 18) u28 28) u30 30) u58 58),(R (R (R (R Z1314 u18 18) u28 28) u30 30) u58 58)⟩,⟨Z2055,Z6642,Z2055,Z2055⟩,⟨(R u126 Z3304 126),(R Z7251 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R Z704 u94 94),Z4846,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1582,Z5850,Z1582,Z1582⟩,⟨(R u108 (R u107 Z2277 107) 108),(R Z6808 u28 28),(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨Z3522,Z7437,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3608,(R Z7472 u116 116),(R u65 Z26 65)⟩,⟨(R u71 Z749 71),Z4886,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1641,(R u61 (R Z5915 u28 28) 61),Z1641,Z1641⟩,⟨(R Z2347 u125 125),(R Z6843 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨(R Z295 u69 69),Z3861,(R Z7742 u28 28),(R Z295 u69 69)⟩,⟨(R Z938 u20 20),(R (R Z5207 u63 63) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u107 Z1793 107),Z6174,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2620,(R Z6995 u28 28),Z2620,Z2620⟩⟩,⟨⟨Z461,Z4350,Z461,Z461⟩,⟨(R u71 Z1169 71),(R (R (R (R Z5565 u29 29) u45 45) u63 63) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1959,(R u61 Z6499 61),Z1959,Z1959⟩,⟨Z2913,Z7155,Z2913,Z2913⟩⟩,⟨⟨Z593,(R (R Z4707 u63 63) u127 127),Z593,Z593⟩,⟨Z1384,Z5738,Z1384,Z1384⟩,⟨Z2082,Z6724,Z2082,Z2082⟩,⟨Z3372,Z7286,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3649,(R (R Z7595 u28 28) u116 116),(R u65 Z65 65)⟩,⟨Z787,Z4940,Z787,Z787⟩,⟨(R u65 Z1692 65),(R u61 (R Z5991 u28 28) 61),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2429,Z6864,Z2429,Z2429⟩⟩,⟨⟨(R u71 Z328 71),Z3975,Z7769,(R u71 Z328 71)⟩,⟨(R u84 (R u82 Z1007 82) 84),Z5349,(R u84 (R u82 Z1007 82) 84),(R u84 (R u82 Z1007 82) 84)⟩,⟨Z1830,(R Z6254 u28 28),Z1830,Z1830⟩,⟨Z2668,(R Z7029 u116 116),Z2668,Z2668⟩⟩,⟨⟨Z486,Z4470,Z486,Z486⟩,⟨Z1212,(R Z5613 u53 53),Z1212,Z1212⟩,⟨(R u7 Z1993 7),(R Z6550 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2962 121),Z7191,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z646 u69 69),Z4748,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u84 Z1429 84),Z5776,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u108 Z2164 108),(R Z6746 u116 116),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3427,(R Z7355 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z141,Z3712,Z7653,Z141⟩,⟨Z806,(R (R Z4990 u63 63) u127 127),Z806,Z806⟩,⟨Z1739,(R u61 Z6043 61),Z1739,Z1739⟩,⟨(R u108 Z2487 108),Z6902,(R u108 Z2487 108),(R u108 Z2487 108)⟩⟩,⟨⟨(R u7 Z344 7),Z4042,(R Z7810 u116 116),(R u7 Z344 7)⟩,⟨Z1067,(R (R Z5402 u63 63) u127 127),Z1067,Z1067⟩,⟨Z1871,Z6326,Z1871,Z1871⟩,⟨Z2764,Z7071,Z2764,Z2764⟩⟩,⟨⟨(R u107 Z523 107),(R (R Z4551 u63 63) u127 127),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u121 Z1270 121),(R Z5648 u53 53),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2031,(R u61 Z6603 61),Z2031,Z2031⟩,⟨(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u59 59) u64 64),Z7231,(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u59 59) u64 64),(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z680,(R (R (R Z4825 u29 29) u63 63) u127 127),Z680,Z680⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5832 u45 45) u53 53),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u107 Z2230 107),Z6780,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3470,Z7412,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3782,Z7698,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 (R u82 Z891 82) 84),Z5037,(R u84 (R u82 Z891 82) 84),(R u84 (R u82 Z891 82) 84)⟩,⟨Z1759,Z6110,Z1759,Z1759⟩,⟨(R u121 Z2544 121),(R Z6936 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4106 u53 53),(R Z7846 u116 116),(R u65 Z415 65)⟩,⟨Z1129,(R (R Z5453 u63 63) u127 127),Z1129,Z1129⟩,⟨(R Z1922 u69 69),(R u61 Z6431 61),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2863,Z7121,Z2863,Z2863⟩⟩,⟨⟨Z573,(R (R (R Z4647 u45 45) u63 63) u127 127),Z573,Z573⟩,⟨(R u82 Z1328 82),Z5695,(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨Z2062,(R u61 Z6655 61),Z2062,Z2062⟩,⟨Z3317,(R Z7256 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z713 7),Z4852,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1591,Z5855,Z1591,Z1591⟩,⟨(R u108 Z2281 108),Z6812,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3533,(R Z7444 u28 28),Z3533,Z3533⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37834 ok37834)
