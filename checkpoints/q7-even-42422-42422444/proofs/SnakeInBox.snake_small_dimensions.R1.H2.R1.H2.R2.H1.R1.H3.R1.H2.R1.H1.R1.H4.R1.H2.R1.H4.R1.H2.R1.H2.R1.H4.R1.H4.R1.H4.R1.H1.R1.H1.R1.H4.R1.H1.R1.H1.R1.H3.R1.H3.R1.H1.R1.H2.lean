import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s26046 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8855256896282189807644) (lf 155653) (lf 155653)) (node (lf 1351817) (lf 981890277923356730) (lf 1351817) (lf 1351817)) (node (lf 5839151171) (lf 1130507970141470742) (lf 5839151171) (lf 5839151171)) (node (lf 1720444884026638398) (lf 972858889278324756) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1269899) (lf 954863182198259756) (lf 1269899) (lf 1269899)) (node (lf 1466419) (lf 8855392024062220468288) (lf 1466419) (lf 1466419)) (node (lf 120410684874907) (lf 1130507971483648042) (lf 120410684874907) (lf 120410684874907)) (node (lf 3391803) (lf 122058139484192) (lf 3391803) (lf 3391803))) (node (node (lf 117110136283283) (lf 1035953265466703916) (lf 117110136283283) (lf 117110136283283)) (node (lf 69823216705591) (lf 116555346788436) (lf 69823216705591) (lf 69823216705591)) (node (lf 13208400242012121219110) (lf 7231754255613330292744) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3506547) (lf 8781541999571487998020) (lf 3506547) (lf 3506547))) (node (node (lf 4228128799) (lf 9371972909123995729972) (lf 4228128799) (lf 4228128799)) (node (lf 98531217785703672605851654) (lf 1130493675550572552) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175177905) (lf 1071957875511640072) (lf 16175177905) (lf 16175177905)) (lf 7114014731))) (node (node (node (lf 1597575) (lf 9150449837458353291292) (lf 1597575) (lf 1597575)) (node (lf 95668988559498) (lf 136347495497786) (lf 95668988559498) (lf 95668988559498)) (node (lf 121510330671253) (lf 1130511268944838682) (lf 121510330671253) (lf 121510330671253)) (node (lf 3416479) (lf 8781532965983954173972) (lf 3416479) (lf 3416479))) (node (node (lf 647175) (lf 7114014764) (lf 647175) (lf 647175)) (node (lf 1098977826827436180) (lf 9372026958916594040896) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 53332690034775) (lf 1130525564072607792) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260747) (lf 7969885242734605287460) (lf 3260747) (lf 3260747))) (node (node (lf 819742003734659206) (lf 819754093999734836) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1144019320927797406) (lf 9372062998708729348180) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 2040039) (lf 6124994647185017716744) (lf 2040039) (lf 2040039)) (lf 3473791)) (node (node (lf 4362346513) (lf 864791189785149494) (lf 4362346513) (lf 4362346513)) (node (lf 58829979639883) (lf 1130514566271811592) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023603) (lf 8781623031379431981064) (lf 2023603) (lf 2023603)) (lf 1035947770123173978))) (node (node (node (lf 2483200005) (lf 9371900838335818137628) (lf 2483200005) (lf 2483200005)) (node (lf 3154468903) (lf 136347495612474) (lf 3154468903) (lf 3154468903)) (node (lf 53332287348821) (lf 138003205521440) (lf 53332287348821) (lf 53332287348821)) (node (lf 3244303) (lf 7305649325995941199894) (lf 3244303) (lf 3244303))) (node (node (lf 3288473613) (lf 119852807815212) (lf 3288473613) (lf 3288473613)) (node (lf 9076626847213796245654) (lf 1144030862041055304) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 139653010940062) (lf 1103500668712976446) (lf 139653010940062) (lf 139653010940062)) (node (lf 3277151) (lf 7969849217236121141290) (lf 3277151) (lf 3277151))) (node (node (lf 1269787) (lf 1080962874132086836) (lf 1269787) (lf 1269787)) (node (lf 13624713411) (lf 8412724223781565628506) (lf 13624713411) (lf 13624713411)) (node (lf 62129856929871) (lf 909801896485847048) (lf 62129856929871) (lf 62129856929871)) (lf 9060401196)) (node (node (lf 55528894341157) (lf 1144014369366540342) (lf 55528894341157) (lf 55528894341157)) (node (lf 13758980293) (lf 134702523580428) (lf 13758980293) (lf 13758980293)) (node (lf 8121147447) (lf 6272568601973985820684) (lf 8121147447) (lf 8121147447)) (lf 1117024658312331376))) (node (node (node (lf 581639) (lf 864790088797028396) (lf 581639) (lf 581639)) (node (lf 8781505959783715651750) (lf 136347495776314) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 66526963769417) (lf 1130534359360454692) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211559) (lf 7453367393773962166294) (lf 3211559) (lf 3211559))) (node (node (lf 12013707411) (lf 1144030862041055276) (lf 12013707411) (lf 12013707411)) (node (lf 34638576050203) (lf 1117015860944044104) (lf 34638576050203) (lf 34638576050203)) (node (lf 15504007363) (lf 1130534361642156102) (lf 15504007363) (lf 15504007363)) (node (lf 3391851) (lf 972885284000301124) (lf 3391851) (lf 3391851))) (node (node (lf 1286173) (lf 8265096207105371308084) (lf 1286173) (lf 1286173)) (node (lf 97926681115941660810297348) (lf 1117019159479009382) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 139654084813030) (lf 8191102041038283653128) (lf 139654084813030) (lf 139654084813030)) (lf 100062672109575)) (node (node (lf 15503646887) (lf 9371954895824997842998) (lf 15503646887) (lf 15503646887)) (node (lf 7449731147) (lf 1103478675661520916) (lf 7449731147) (lf 7449731147)) (node (lf 25233924184) (lf 5682272796012252938260) (lf 25233924184) (lf 25233924184)) (lf 7084360458003596869660)))) (node (node (node (node (lf 286731) (lf 85766739279900) (lf 286731) (lf 286731)) (node (lf 1515657) (lf 1080969471201902650) (lf 1515657) (lf 1515657)) (node (lf 14295916691) (lf 1130514567211335702) (lf 14295916691) (lf 14295916691)) (node (lf 1148555360443678910) (lf 7231871355800711905300) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 42334217805837) (lf 100062672109612) (lf 42334217805837) (lf 42334217805837)) (node (lf 3959840787) (lf 105560230510656) (lf 3959840787) (lf 3959840787)) (node (lf 9224362949183415074970) (lf 1103500667370799146) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3350935) (lf 972885277557686304) (lf 3350935) (lf 3350935))) (node (node (lf 117110136283269) (lf 126450951569452) (lf 117110136283269) (lf 117110136283269)) (node (lf 96114251522628260181950494) (lf 8855419056655101018196) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15504007367) (lf 5534689829625983565832) (lf 15504007367) (lf 15504007367)) (node (lf 3424633) (lf 7969903275824812474438) (lf 3424633) (lf 3424633))) (node (node (lf 6375596059) (lf 864791188308705334) (lf 6375596059) (lf 6375596059)) (node (lf 15436669062) (lf 1130496974085505032) (lf 15436669062) (lf 15436669062)) (node (lf 974931) (lf 7305793433487435923464) (lf 974931) (lf 974931)) (lf 139647305891898))) (node (node (node (lf 1335443) (lf 85767678918684) (lf 1335443) (lf 1335443)) (node (lf 26941055131685) (lf 116554004594746) (lf 26941055131685) (lf 26941055131685)) (node (lf 9003002017000365523092) (lf 1130534358689366042) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3547567) (lf 7231817313704694988822) (lf 3547567) (lf 3547567))) (node (node (lf 1187975) (lf 105557948629036) (lf 1187975) (lf 1187975)) (node (lf 11437512784544503578662) (lf 1026932871938015304) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 69825364451415) (lf 134703463465030) (lf 69825364451415) (lf 69825364451415)) (node (lf 3375445) (lf 882806693175001126) (lf 3375445) (lf 3375445))) (node (node (lf 819742003734659206) (lf 8855256909476329340980) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 35738356162593) (lf 1144034160575987798) (lf 35738356162593) (lf 35738356162593)) (node (lf 136355549855972) (lf 7305586267904576503816) (lf 136355549855972) (lf 136355549855972)) (lf 136348502523915)) (node (node (lf 2617548835) (lf 864791191127326774) (lf 2617548835) (lf 2617548835)) (node (lf 99740291233317385855918090) (lf 1130525561388253192) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1859795) (lf 6051198665889813790732) (lf 1859795) (lf 1859795)) (lf 1144034161180262490))) (node (node (node (lf 11074084997) (lf 1080949679992782876) (lf 11074084997) (lf 11074084997)) (node (lf 7449468967) (lf 1144034160575987770) (lf 7449468967) (lf 7449468967)) (node (lf 53332287348809) (lf 1130496975964553252) (lf 53332287348809) (lf 53332287348809)) (node (lf 3227927) (lf 7305658333195195957270) (lf 3227927) (lf 3227927))) (node (node (lf 9731940489) (lf 7114129452) (lf 9731940489) (lf 9731940489)) (node (lf 136901614297269) (lf 126450683002952) (lf 136901614297269) (lf 136901614297269)) (node (lf 193520556818520) (lf 1130512371275055172) (lf 193520556818520) (lf 193520556818520)) (node (lf 3490145) (lf 7969885246033140170794) (lf 3490145) (lf 3490145))) (node (node (lf 50031738707987) (lf 8486367063997741006900) (lf 50031738707987) (lf 50031738707987)) (node (lf 14161600707) (lf 8855473103149164445786) (lf 14161600707) (lf 14161600707)) (node (lf 69826572574767) (lf 6272631650169745866760) (lf 69826572574767) (lf 69826572574767)) (lf 123154631229484)) (node (node (lf 125906229436579) (lf 954863183674900534) (lf 125906229436579) (lf 125906229436579)) (node (lf 130305886871749) (lf 1103490769752735756) (lf 130305886871749) (lf 130305886871749)) (node (lf 7986798679) (lf 7305586270103599759372) (lf 7986798679) (lf 7986798679)) (lf 85765799641116))) (node (node (node (lf 1630343) (lf 981883680853491756) (lf 1630343) (lf 1630343)) (node (lf 62126769446929) (lf 918839882200711232) (lf 62126769446929) (lf 62126769446929)) (node (lf 136904298930389) (lf 138001058676774) (lf 136904298930389) (lf 136904298930389)) (node (lf 3162411) (lf 8191246163922941165590) (lf 3162411) (lf 3162411))) (node (node (lf 14161207443) (lf 131948912230444) (lf 14161207443) (lf 14161207443)) (node (lf 483373) (lf 1080990361923141704) (lf 483373) (lf 483373)) (node (lf 195719848542276) (lf 1103503968992739416) (lf 195719848542276) (lf 195719848542276)) (node (lf 3285391) (lf 1071965575314260038) (lf 3285391) (lf 3285391))) (node (node (lf 15944730714125) (lf 9150539922645040398388) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111747289221) (lf 1144050653250650218) (lf 117111747289221) (lf 117111747289221)) (node (lf 1144046262788341934) (lf 7969759126551875895304) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 105557411708939)) (node (node (lf 11208532105) (lf 9150611981338590085174) (lf 11208532105) (lf 11208532105)) (node (lf 16175079629) (lf 1103490770289606676) (lf 16175079629) (lf 16175079629)) (node (lf 2056411) (lf 6493929535256949604372) (lf 2056411) (lf 2056411)) (lf 8486313007608072929308)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026906483658801180) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 32438747488291) (lf 116553870278714) (lf 32438747488291) (lf 32438747488291)) (node (lf 1531272257522516036) (lf 1130534358420930582) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3195139) (lf 855785094202769428) (lf 3195139) (lf 3195139))) (node (node (lf 112710479126669) (lf 4832313388) (lf 112710479126669) (lf 112710479126669)) (node (lf 12282388643) (lf 9371927879724791709760) (lf 12282388643) (lf 12282388643)) (node (lf 14832853149) (lf 138001058758704) (lf 14832853149) (lf 14832853149)) (node (lf 3211591) (lf 999907975236206624) (lf 3211591) (lf 3211591))) (node (node (lf 954862087049461892) (lf 131948912394284) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 140200686117039) (lf 8855473099850629562452) (lf 140200686117039) (lf 140200686117039)) (node (lf 16577781959) (lf 7231790284410349322248) (lf 16577781959) (lf 16577781959)) (lf 3539321)) (node (node (lf 10671579287) (lf 981884780365168694) (lf 10671579287) (lf 10671579287)) (node (lf 48933166964745) (lf 138001058430984) (lf 48933166964745) (lf 48933166964745)) (node (lf 1666396739890462770) (lf 8781532959386884407304) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 9060401224))) (node (node (node (lf 1089541) (lf 1080949679992668188) (lf 1089541) (lf 1089541)) (node (lf 24741897609229) (lf 1080980466318344250) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232641470535) (lf 138000520839200) (lf 52232641470535) (lf 52232641470535)) (node (lf 3227913) (lf 101165136347158) (lf 3227913) (lf 3227913))) (node (node (lf 1433739) (lf 1035933474257109036) (lf 1433739) (lf 1433739)) (node (lf 105015777091751) (lf 116554004594760) (lf 105015777091751) (lf 105015777091751)) (node (lf 105785658228184424395685918) (lf 134704671424600) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3359063) (lf 999900283486847014) (lf 3359063) (lf 3359063))) (node (node (lf 2214780937) (lf 918833285130829876) (lf 2214780937) (lf 2214780937)) (node (lf 12953567416) (lf 1117018059967332438) (lf 12953567416) (lf 12953567416)) (node (lf 1630361895557480490) (lf 828747002958528520) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 98959536521227)) (node (node (lf 11476983971) (lf 954863182198407222) (lf 11476983971) (lf 11476983971)) (node (lf 112163810721930) (lf 1130484879725854732) (lf 112163810721930) (lf 112163810721930)) (node (lf 2040053) (lf 828743704692031500) (lf 2040053) (lf 2040053)) (lf 1117015861950873696))) (node (node (node (lf 13221601413) (lf 8855464061865049227292) (lf 13221601413) (lf 13221601413)) (node (lf 12819243183) (lf 1080989262411497530) (lf 12819243183) (lf 12819243183)) (node (lf 5973401673) (lf 1130507971080994852) (lf 5973401673) (lf 5973401673)) (node (lf 3195163) (lf 7305703369191469744150) (lf 3195163) (lf 3195163))) (node (node (lf 1450129) (lf 112155958018092) (lf 1450129) (lf 1450129)) (node (lf 12953526453) (lf 139646433149000) (lf 12953526453) (lf 12953526453)) (node (lf 123709958095064) (lf 1130525565414785092) (lf 123709958095064) (lf 123709958095064)) (node (lf 3424613) (lf 7969876242132420296752) (lf 3424613) (lf 3424613))) (node (node (lf 85232590957989897410068490) (lf 954862082686779444) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8338874188302428700867) (lf 9372026973210245202010) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 69826438324303) (lf 7969732104954111623176) (lf 69826438324303) (lf 69826438324303)) (lf 136348770959404)) (node (node (lf 1026919682161262724) (lf 1008906378532274230) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15906480325) (lf 1130525561656688652) (lf 15906480325) (lf 15906480325)) (node (lf 16712130743) (lf 828753600296828940) (lf 16712130743) (lf 16712130743)) (lf 85767678689308))) (node (node (node (lf 4899086345) (lf 98963160465452) (lf 4899086345) (lf 4899086345)) (node (lf 11216124835161333678096) (lf 1035933474257174592) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 16644776148) (lf 1130512369261789222) (lf 16644776148) (lf 16644776148)) (node (lf 3178801) (lf 882796790993436704) (lf 3178801) (lf 3178801))) (node (node (lf 5704425491) (lf 1035947767908483116) (lf 5704425491) (lf 5704425491)) (node (lf 532509) (lf 1144046255204073544) (lf 532509) (lf 532509)) (node (lf 15369789637) (lf 5460866824533992112136) (lf 15369789637) (lf 15369789637)) (node (lf 3408241) (lf 7969876249829001691198) (lf 3408241) (lf 3408241))) (node (node (lf 86321998758028) (lf 1026919677798563892) (lf 86321998758028) (lf 86321998758028)) (node (lf 1026932878448541828) (lf 1103463281693196296) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 202317723713584) (lf 7305703361494888349704) (lf 202317723713584) (lf 202317723713584)) (lf 9328836666)) (node (node (lf 1450151) (lf 1080963973644107830) (lf 1450151) (lf 1450151)) (node (lf 16107962572) (lf 1130534358286712852) (lf 16107962572) (lf 16107962572)) (node (lf 2007261) (lf 7969669061156398088212) (lf 2007261) (lf 2007261)) (lf 819740897981153308)))) (node (node (node (node (lf 1335429) (lf 1144000075715264540) (lf 1335429) (lf 1335429)) (node (lf 90068884478223274941366282) (lf 125351037042746) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119311307530389) (lf 1130496975293464602) (lf 119311307530389) (lf 119311307530389)) (node (lf 3285391) (lf 999900282278887444) (lf 3285391) (lf 3285391))) (node (node (lf 918813498284261508) (lf 119852807700524) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3557072917) (lf 8855473088855513284672) (lf 3557072917) (lf 3557072917)) (node (lf 14832804045) (lf 1103490772168654896) (lf 14832804045) (lf 14832804045)) (node (lf 3457353) (lf 7969759141945038684196) (lf 3457353) (lf 3457353))) (node (node (lf 3691241495) (lf 1144050653250650156) (lf 3691241495) (lf 3691241495)) (node (lf 864796144030826654) (lf 1117009263874359380) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 131407143297191) (lf 8191020976244990836744) (lf 131407143297191) (lf 131407143297191)) (lf 3359103)) (node (node (lf 14966579351) (lf 1116992771199549494) (lf 14966579351) (lf 14966579351)) (node (lf 1477229061188648968) (lf 1130511267736879112) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 2007251) (lf 8781541966586139164680) (lf 2007251) (lf 2007251)) (lf 119855827861590))) (node (node (node (lf 4630585349) (lf 954848888681562140) (lf 4630585349) (lf 4630585349)) (node (lf 3288719403) (lf 125351037157434) (lf 3288719403) (lf 3288719403)) (node (lf 103367511405016791359471638) (lf 138001863180320) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3293453) (lf 6272631657866327261206) (lf 3293453) (lf 3293453))) (node (node (lf 783713206245867654) (lf 1144019866924613676) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 105015642841239) (lf 1035944469373550664) (lf 105015642841239) (lf 105015642841239)) (node (lf 140202833862815) (lf 138004682702958) (lf 140202833862815) (lf 140202833862815)) (node (lf 3391835) (lf 7305703380186586021930) (lf 3391835) (lf 3391835))) (node (node (lf 5972959253) (lf 1008905279020417076) (lf 5972959253) (lf 5972959253)) (node (lf 4765294659) (lf 1144040757645852758) (lf 4765294659) (lf 4765294659)) (node (lf 131957302001868) (lf 792708304429383688) (lf 131957302001868) (lf 131957302001868)) (lf 3892674571)) (node (node (lf 15235113123) (lf 1035927976699035702) (lf 15235113123) (lf 15235113123)) (node (lf 1679437) (lf 1130493675819008012) (lf 1679437) (lf 1679437)) (node (lf 2023543) (lf 7969660049559096819724) (lf 2023543) (lf 2023543)) (lf 1144040758250029158))) (node (node (node (lf 1105927) (lf 1116978477548781596) (lf 1105927) (lf 1105927)) (node (lf 16040452267) (lf 1080990361923141690) (lf 16040452267) (lf 16040452267)) (node (lf 6510288981) (lf 1130512369127571492) (lf 6510288981) (lf 6510288981)) (node (lf 3277089) (lf 972878684648833046) (lf 3277089) (lf 3277089))) (node (node (lf 1812127763) (lf 1008922871206674476) (lf 1812127763) (lf 1812127763)) (node (lf 1116998273120780468) (lf 1080983764853276744) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 6778806339) (lf 1103500669249847366) (lf 6778806339) (lf 6778806339)) (node (lf 3408231) (lf 891817192172601406) (lf 3408231) (lf 3408231))) (node (node (lf 8043492070650799079562) (lf 1116991671688036404) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 55530505183301) (lf 9372063005305799114848) (lf 55530505183301) (lf 55530505183301)) (node (lf 110621361574202983892762670) (lf 828753600028393480) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 819754091852234763)) (node (node (lf 10847144907794593103878) (lf 1144014369366655030) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 130305886822541) (lf 137998641659924) (lf 130305886822541) (lf 130305886822541)) (node (lf 2039929) (lf 891813890684928012) (lf 2039929) (lf 2039929)) (lf 85769020866588))) (node (node (node (lf 221195) (lf 100059450884140) (lf 221195) (lf 221195)) (node (lf 12953460881) (lf 954868679890862144) (lf 12953460881) (lf 12953460881)) (node (lf 52232909840411) (lf 1130534359494672422) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309873) (lf 104465953177632) (lf 3309873) (lf 3309873))) (node (node (lf 5704687637) (lf 1026943867054456876) (lf 5704687637) (lf 5704687637)) (node (lf 1564735) (lf 9150611993433217990732) (lf 1564735) (lf 1564735)) (node (lf 9003074083391570215076) (lf 6124949611188743929864) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3359091) (lf 8191327250706466537534) (lf 3359091) (lf 3359091))) (node (node (lf 120956816359564) (lf 8265123228703135580212) (lf 120956816359564) (lf 120956816359564)) (node (lf 56629748359235) (lf 1130488177992351752) (lf 56629748359235) (lf 56629748359235)) (node (lf 1974511) (lf 882806691161735176) (lf 1974511) (lf 1974511)) (lf 126452897726522)) (node (node (lf 12416589989) (lf 9372062982216054931510) (lf 12416589989) (lf 12416589989)) (node (lf 1728595) (lf 1130494776001740822) (lf 1728595) (lf 1728595)) (node (lf 69826438225983) (lf 792714901499150356) (lf 69826438225983) (lf 69826438225983)) (lf 8043600157037493141532))))) (node (node (node (node (node (lf 286725) (lf 9150404801462079504412) (lf 286725) (lf 286725)) (node (lf 12416589961) (lf 1026926274868150330) (lf 12416589961) (lf 12416589961)) (node (lf 5839151123) (lf 1103489670912180246) (lf 5839151123) (lf 5839151123)) (node (lf 140204310388927) (lf 999880487445200916) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1400971) (lf 100061329932332) (lf 1400971) (lf 1400971)) (node (lf 3691421747) (lf 9371900858127027437632) (lf 3691421747) (lf 3691421747)) (node (lf 9224371956933029675210) (lf 1130511270018580522) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211583) (lf 130854232637472) (lf 3211583) (lf 3211583))) (node (node (lf 99516339626117) (lf 125351439925292) (lf 99516339626117) (lf 99516339626117)) (node (lf 96111964126363120197550110) (lf 1080980466318360660) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 13208400238163494748198) (lf 7305541231908302716936) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3252619) (lf 7969903274725300846660) (lf 3252619) (lf 3252619))) (node (node (lf 6375612447) (lf 9150620987438333214772) (lf 6375612447) (lf 6375612447)) (node (lf 98531217821735768159698950) (lf 1103473177297993736) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175177905) (lf 7231979435594699227144) (lf 16175177905) (lf 16175177905)) (lf 9329000506))) (node (node (node (lf 1204363) (lf 9371810766343270563868) (lf 1204363) (lf 1204363)) (node (lf 11678343306) (lf 139646433034298) (lf 11678343306) (lf 11678343306)) (node (lf 9003002018649834406084) (lf 1130512368456482842) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3449251) (lf 7969885233938512265236) (lf 3449251) (lf 3449251))) (node (node (lf 385055) (lf 131948912001068) (lf 385055) (lf 385055)) (node (lf 1098979476296204436) (lf 9372062987713613070400) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 69825498701915) (lf 1130534360165761072) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293515) (lf 828755801064947750) (lf 3293515) (lf 3293515))) (node (node (lf 86871553228934) (lf 8412535051706494795828) (lf 86871553228934) (lf 86871553228934)) (node (lf 1581121) (lf 1026940568519524438) (lf 1581121) (lf 1581121)) (node (lf 1974501) (lf 6493929528659879837704) (lf 1974501) (lf 1974501)) (lf 3506559)) (node (node (lf 6510092321) (lf 8043645207327418089526) (lf 6510092321) (lf 6510092321)) (node (lf 58829979607107) (lf 1103500665089097736) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056419) (lf 5534689831825006821388) (lf 2056419) (lf 2056419)) (lf 1035947770391609434))) (node (node (node (lf 4630814725) (lf 981870486714236956) (lf 4630814725) (lf 4630814725)) (node (lf 4228243499) (lf 139646433148986) (lf 4228243499) (lf 4228243499)) (node (lf 48934106603593) (lf 138003608223776) (lf 48934106603593) (lf 48934106603593)) (node (lf 3260687) (lf 7969732112650693017622) (lf 3260687) (lf 3260687))) (node (node (lf 2214731785) (lf 123151745351724) (lf 2214731785) (lf 2214731785)) (node (lf 9076653868811560468630) (lf 119852807929928) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139652943790238) (lf 1130525565012131902) (lf 139652943790238) (lf 139652943790238)) (node (lf 3318163) (lf 8781505956480817807402) (lf 3318163) (lf 3318163))) (node (node (lf 32437673631771) (lf 1116991671687921716) (lf 32437673631771) (lf 32437673631771)) (node (lf 14161584323) (lf 9150593986731289870426) (lf 14161584323) (lf 14161584323)) (node (lf 62129856929839) (lf 972852292208558088) (lf 62129856929839) (lf 62129856929839)) (lf 9328836652)) (node (node (lf 55528357404677) (lf 918834386655871030) (lf 55528357404677) (lf 55528357404677)) (node (lf 14832738507) (lf 1130507969470382092) (lf 14832738507) (lf 14832738507)) (node (lf 8523800679) (lf 6493929530858903093260) (lf 8523800679) (lf 8523800679)) (lf 1144050654123114616))) (node (node (node (lf 1122439) (lf 98960878764076) (lf 1122439) (lf 1122439)) (node (lf 1450033) (lf 139646433312826) (lf 1450033) (lf 1450033)) (node (lf 6510288969) (lf 1130496976098770982) (lf 6510288969) (lf 6510288969)) (node (lf 3227943) (lf 7969876227838769135638) (lf 3227943) (lf 3227943))) (node (node (lf 14161191059) (lf 119852807929900) (lf 14161191059) (lf 14161191059)) (node (lf 11584834533905444192282) (lf 1144037459110920264) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15504007331) (lf 1103500669518282826) (lf 15504007331) (lf 15504007331)) (node (lf 3441003) (lf 1071964475802632260) (lf 3441003) (lf 3441003))) (node (node (lf 18143888236565) (lf 8412670159695316156468) (lf 18143888236565) (lf 18143888236565)) (node (lf 117111747289283) (lf 9150666050922397696102) (lf 117111747289283) (lf 117111747289283)) (node (lf 1144046262788341934) (lf 6494019600652427411464) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 100064618692662)) (node (node (lf 8486322024707295297670) (lf 8486529194683838267446) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6375989319) (lf 1130500273425743892) (lf 6375989319) (lf 6375989319)) (node (lf 16711884985) (lf 675621310113693716) (lf 16711884985) (lf 16711884985)) (lf 810733699665920028)))) (node (node (node (node (lf 286739) (lf 954848888547131420) (lf 286739) (lf 286739)) (node (lf 828759099600830600) (lf 1116998268757737530) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14698569923) (lf 1103500666028621846) (lf 14698569923) (lf 14698569923)) (node (lf 1148555360443547838) (lf 8781397857995132813332) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 80999653353768227677749252) (lf 1080963973643681836) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12282405043) (lf 1080969471202082880) (lf 12282405043) (lf 12282405043)) (node (lf 15101305051) (lf 1130525563669954602) (lf 15101305051) (lf 15101305051)) (node (lf 3195205) (lf 999906875724562464) (lf 3195205) (lf 3195205))) (node (node (lf 810733704834072708) (lf 1080990361923141676) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 106115691372719) (lf 9150593983432754987092) (lf 106115691372719) (lf 106115691372719)) (node (lf 16577847527) (lf 666607513789169672) (lf 16577847527) (lf 16577847527)) (node (lf 3449251) (lf 8191327255104513048646) (lf 3449251) (lf 3449251))) (node (node (lf 4228112407) (lf 100060390441014) (lf 4228112407) (lf 4228112407)) (node (lf 126457193447558) (lf 1103478674856214536) (lf 126457193447558) (lf 126457193447558)) (node (lf 811091) (lf 7453367386077380771848) (lf 811091) (lf 811091)) (lf 105560230330375))) (node (node (node (lf 1597587) (lf 981870486714122268) (lf 1597587) (lf 1597587)) (node (lf 3288703019) (lf 1008922871206674490) (lf 3288703019) (lf 3288703019)) (node (lf 9003002018649834291348) (lf 137999715434528) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3383707) (lf 7305604289999667413014) (lf 3383707) (lf 3383707))) (node (node (lf 1302673) (lf 954868679756480556) (lf 1302673) (lf 1302673)) (node (lf 11437512784544503578646) (lf 1035940071326974024) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 69825364451407) (lf 138001998348358) (lf 69825364451407) (lf 69825364451407)) (node (lf 3391829) (lf 891813892429758502) (lf 3391829) (lf 3391829))) (node (node (lf 2214780949) (lf 9371765743541136310324) (lf 2214780949) (lf 2214780949)) (node (lf 106115691389105) (lf 1026943867054456918) (lf 106115691389105) (lf 106115691389105)) (node (lf 61030076604459) (lf 7453160220494521352200) (lf 61030076604459) (lf 61030076604459)) (lf 85771235459100)) (node (node (lf 2885984291) (lf 8855301946572114755638) (lf 2885984291) (lf 2885984291)) (node (lf 99740291233317385788735498) (lf 1103512759717183496) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1859763) (lf 6124985642184786214924) (lf 1859763) (lf 1859763)) (lf 1144034161448697946))) (node (node (node (lf 13221568645) (lf 1116978477548617756) (lf 13221568645) (lf 13221568645)) (node (lf 7449600047) (lf 1144037459110920250) (lf 7449600047) (lf 7449600047)) (node (lf 66526963769431) (lf 1130500274499485732) (lf 66526963769431) (lf 66526963769431)) (node (lf 3277079) (lf 6494019608349008805910) (lf 3277079) (lf 3277079))) (node (node (lf 11879456909) (lf 131948912115756) (lf 11879456909) (lf 11879456909)) (node (lf 12953526455) (lf 7114244168) (lf 12953526455) (lf 12953526455)) (node (lf 15101321437) (lf 1103500669115629636) (lf 15101321437) (lf 15101321437)) (node (lf 3514795) (lf 882806693846089776) (lf 3514795) (lf 3514795))) (node (node (lf 85231410240267290920763402) (lf 864790091615698996) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15235342531) (lf 9371981937213971415130) (lf 15235342531) (lf 15235342531)) (node (lf 69826438324327) (lf 6493992579054663139336) (lf 69826438324327) (lf 69826438324327)) (lf 126450682658827)) (node (node (lf 12148056197) (lf 8855392018564662329398) (lf 12148056197) (lf 12148056197)) (node (lf 112713566560397) (lf 1130512367516958732) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986667575) (lf 7969669056758351577100) (lf 7986667575) (lf 7986667575)) (lf 864776894657429532))) (node (node (node (lf 1122313) (lf 1008905279020367916) (lf 1122313) (lf 1122313)) (node (lf 11215908654132681342992) (lf 954868679756546112) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 136354476007636) (lf 1130507971215212582) (lf 136354476007636) (lf 136354476007636)) (node (lf 3195179) (lf 828753601236353050) (lf 3195179) (lf 3195179))) (node (node (lf 12013756563) (lf 136347495612460) (lf 12013756563) (lf 12013756563)) (node (lf 483357) (lf 1144040757645852744) (lf 483357) (lf 483357)) (node (lf 195719848542244) (lf 1103512765085892696) (lf 195719848542244) (lf 195719848542244)) (node (lf 3309935) (lf 999917876880851032) (lf 3309935) (lf 3309935))) (node (node (lf 18143888187405) (lf 9371900851529957670964) (lf 18143888187405) (lf 18143888187405)) (node (lf 125908377182341) (lf 9372063014101892137072) (lf 125908377182341) (lf 125908377182341)) (node (lf 139654017630382) (lf 8191120055436793167880) (lf 139654017630382) (lf 139654017630382)) (lf 9060286522)) (node (node (lf 1368229) (lf 9371972910223507357750) (lf 1368229) (lf 1368229)) (node (lf 15101173905) (lf 1130512368053829652) (lf 15101173905) (lf 15101173905)) (node (lf 2056429) (lf 828744804740546580) (lf 2056429) (lf 2056429)) (lf 8855247889082935050268)))) (node (node (node (node (lf 1106053) (lf 85769020981276) (lf 1106053) (lf 1106053)) (node (lf 58827831894059) (lf 5771952186) (lf 58827831894059) (lf 58827831894059)) (node (lf 1531272257522515988) (lf 137999044313114) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3219847) (lf 882806691967041556) (lf 3219847) (lf 3219847))) (node (node (lf 112710479093893) (lf 112155286781996) (lf 112710479093893) (lf 112710479093893)) (node (lf 12282388627) (lf 8486529200181396406336) (lf 12282388627) (lf 12282388627)) (node (lf 15101305045) (lf 1130507971886301232) (lf 15101305045) (lf 15101305045)) (node (lf 3227975) (lf 6272640672762163413028) (lf 3227975) (lf 3227975))) (node (node (lf 954862087519248516) (lf 139646433312812) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 140200686117023) (lf 9150621005030519259220) (lf 140200686117023) (lf 140200686117023)) (node (lf 15503777959) (lf 7305577260705321746440) (lf 15503777959) (lf 15503777959)) (lf 3187075)) (node (node (lf 12819095707) (lf 1026920777309962294) (lf 12819095707) (lf 12819095707)) (node (lf 48933166948361) (lf 1103486371437723656) (lf 48933166948361) (lf 48933166948361)) (node (lf 2023669) (lf 7453376393276635529224) (lf 2023669) (lf 2023669)) (lf 123154362794056))) (node (node (node (lf 872488965) (lf 1116978477548503068) (lf 872488965) (lf 872488965)) (node (lf 3288703013) (lf 1117009263874179130) (lf 3288703013) (lf 3288703013)) (node (lf 52232641372183) (lf 16443179040) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178765) (lf 882787994900365334) (lf 3178765) (lf 3178765))) (node (node (lf 1302663) (lf 105560230330412) (lf 1302663) (lf 1302663)) (node (lf 105015777091735) (lf 981901273039798344) (lf 105015777091735) (lf 105015777091735)) (node (lf 105785658223678075989245982) (lf 138003206307928) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3424599) (lf 7305793449980110340134) (lf 3424599) (lf 3424599))) (node (node (lf 5972959255) (lf 954862082686664756) (lf 5972959255) (lf 5972959255)) (node (lf 12953567408) (lf 1144039658134208598) (lf 12953567408) (lf 12953567408)) (node (lf 16175177957) (lf 7969687068957837836296) (lf 16175177957) (lf 16175177957)) (lf 98965375057964)) (node (node (lf 12013854883) (lf 100061330079798) (lf 12013854883) (lf 12013854883)) (node (lf 119860459298954) (lf 1130485979237498892) (lf 119860459298954) (lf 119860459298954)) (node (lf 2007269) (lf 7010429357724455305228) (lf 2007269) (lf 2007269)) (lf 126450951569415))) (node (node (node (lf 11074183301) (lf 1035913683316555804) (lf 11074183301) (lf 11074183301)) (node (lf 16040468655) (lf 1117018059967332410) (lf 16040468655) (lf 16040468655)) (node (lf 8120901719) (lf 1103489671851704356) (lf 8120901719) (lf 8120901719)) (node (lf 3277083) (lf 855785094336987158) (lf 3277083) (lf 3277083))) (node (node (lf 1204243) (lf 112157300195372) (lf 1204243) (lf 1204243)) (node (lf 136902151184565) (lf 1008926169741606984) (lf 136902151184565) (lf 136902151184565)) (node (lf 1859683) (lf 1103512763743715396) (lf 1859683) (lf 1859683)) (node (lf 3457381) (lf 7453376415266868084784) (lf 3457381) (lf 3457381))) (node (node (lf 120407194837147) (lf 98961818452020) (lf 120407194837147) (lf 120407194837147)) (node (lf 1613893) (lf 9372063002007264231514) (lf 1613893) (lf 1613893)) (node (lf 69826438324271) (lf 8781388844198808289288) (lf 69826438324271) (lf 69826438324271)) (lf 139646432804871)) (node (node (lf 1368103) (lf 1026920777310191670) (lf 1368103) (lf 1368103)) (node (lf 13758931085) (lf 1130534357749841932) (lf 13758931085) (lf 13758931085)) (node (lf 17114783975) (lf 7969759128750899150860) (lf 17114783975) (lf 17114783975)) (lf 981870486713892892))) (node (node (node (lf 9740205138888510980100) (lf 1080962874132037676) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12953460911) (lf 105560230395968) (lf 12953460911) (lf 12953460911)) (node (lf 16644833497) (lf 1130514568285077542) (lf 16644833497) (lf 16644833497)) (node (lf 3211569) (lf 891803990382395424) (lf 3211569) (lf 3211569))) (node (node (lf 3557007381) (lf 119853881704492) (lf 3557007381) (lf 3557007381)) (node (lf 434221) (lf 1144050653250650184) (lf 434221) (lf 434221)) (node (lf 15906676933) (lf 5534653800828964536328) (lf 15906676933) (lf 15906676933)) (node (lf 3441009) (lf 8781532989073698357310) (lf 3441009) (lf 3441009))) (node (node (lf 120956816408724) (lf 1035926877187522612) (lf 120956816408724) (lf 120956816408724)) (node (lf 1026937276495052932) (lf 1130484879457419272) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 202317723713584) (lf 7969786148149640167432) (lf 202317723713584) (lf 202317723713584)) (lf 119855827861562)) (node (node (lf 12416508041) (lf 1116992771199942710) (lf 12416508041) (lf 12416508041)) (node (lf 15034056848) (lf 1130488178931875862) (lf 15034056848) (lf 15034056848)) (node (lf 1941725) (lf 8191029990041315360788) (lf 1941725) (lf 1941725)) (lf 819740898920677404)))) (node (node (node (node (lf 1597573) (lf 864776895194464284) (lf 1597573) (lf 1597573)) (node (lf 90068884532267570048622602) (lf 126450682888250) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 121510599237829) (lf 1130500273828397082) (lf 121510599237829) (lf 121510599237829)) (node (lf 3293443) (lf 7305793440084505690132) (lf 3293443) (lf 3293443))) (node (node (lf 918820095555379338) (lf 123151745237036) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 99517816152213) (lf 9371981922920320254016) (lf 99517816152213) (lf 99517816152213)) (node (lf 14832803997) (lf 1130512369932877872) (lf 14832803997) (lf 14832803997)) (node (lf 3490121) (lf 7969786163542802956324) (lf 3490121) (lf 3490121))) (node (node (lf 5838725143) (lf 819754092120686644) (lf 5838725143) (lf 5838725143)) (node (lf 1144019871287656622) (lf 1144030862041235540) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 9076870067985174806694) (lf 5682272789415183171592) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3383707)) (node (node (lf 14966841503) (lf 1144014369366425654) (lf 14966841503) (lf 14966841503)) (node (lf 1663051) (lf 1103490769484300296) (lf 1663051) (lf 1663051)) (node (lf 2007219) (lf 7969903241739952013320) (lf 2007219) (lf 2007219)) (lf 123154362794070))) (node (node (node (lf 1409392645) (lf 8412670146501176623132) (lf 1409392645) (lf 1409392645)) (node (lf 3288719399) (lf 126450683002938) (lf 3288719399) (lf 3288719399)) (node (lf 103367511432038939215052822) (lf 138001997414432) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3326221) (lf 6493992586751244533782) (lf 3326221) (lf 3326221))) (node (node (lf 1187857) (lf 112155286896684) (lf 1187857) (lf 1187857)) (node (lf 105015642742935) (lf 116555346772040) (lf 105015642742935) (lf 105015642742935)) (node (lf 139653010940122) (lf 1130511271360757822) (lf 139653010940122) (lf 139653010940122)) (node (lf 3440987) (lf 7969786166841337839658) (lf 3440987) (lf 3440987))) (node (node (lf 5972860937) (lf 1026919677798334516) (lf 5972860937) (lf 5972860937)) (node (lf 5033730115) (lf 136347495776342) (lf 5033730115) (lf 5033730115)) (node (lf 1957999) (lf 101164196823048) (lf 1957999) (lf 1957999)) (lf 9328607276)) (node (node (lf 8338730055520019054755) (lf 100062672257078) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 42336231399437) (lf 1130494775330652172) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523817079) (lf 8191020978444014092300) (lf 8523817079) (lf 8523817079)) (lf 1144040757645852683))) (node (node (node (lf 73735) (lf 9372026939125384740892) (lf 73735) (lf 73735)) (node (lf 12819226791) (lf 1117019159478976570) (lf 12819226791) (lf 12819226791)) (node (lf 66526426865737) (lf 1130514568150859812) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195173) (lf 999900282413105174) (lf 3195173) (lf 3195173))) (node (node (lf 3422773267) (lf 1026937269984591916) (lf 3422773267) (lf 3422773267)) (node (lf 4228341803) (lf 1117012562409111624) (lf 4228341803) (lf 4228341803)) (node (lf 6778806307) (lf 1130522267014070342) (lf 6778806307) (lf 6778806307)) (node (lf 3424615) (lf 972881985465417790) (lf 3424615) (lf 3424615))) (node (node (lf 981871590655615114) (lf 1144013269854912564) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 55531042054213) (lf 8855473108646722584676) (lf 55531042054213) (lf 55531042054213)) (node (lf 140203907735783) (lf 7231871349203642138632) (lf 140203907735783) (lf 140203907735783)) (lf 98959939239947)) (node (node (lf 10847144912193109417990) (lf 981884781439172662) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8707854107422429315212) (lf 1130493676355878932) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 206716307161176) (lf 7305793435686459179020) (lf 206716307161176) (lf 206716307161176)) (lf 1080949679992438812))) (node (node (node (lf 352267) (lf 864791188308672556) (lf 352267) (lf 352267)) (node (lf 16174817457) (lf 8412670166292385923136) (lf 16174817457) (lf 16174817457)) (node (lf 1558297154224275530) (lf 1130500274902138922) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3359031) (lf 107764488110112) (lf 3359031) (lf 3359031))) (node (node (lf 46732801187861) (lf 1035951066443415596) (lf 46732801187861) (lf 46732801187861)) (node (lf 35738356244535) (lf 1117004865827848268) (lf 35738356244535) (lf 35738356244535)) (node (lf 1892455) (lf 6272523563778688778248) (lf 1892455) (lf 1892455)) (node (lf 3391859) (lf 8781623061066245931070) (lf 3391859) (lf 3391859))) (node (node (lf 1302559) (lf 9371927873127721943092) (lf 1302559) (lf 1302559)) (node (lf 56630151028807) (lf 134699301470216) (lf 56630151028807) (lf 56630151028807)) (node (lf 16175194289) (lf 891813890416492552) (lf 16175194289) (lf 16175194289)) (lf 126450682773515)) (node (node (lf 1450149) (lf 105557948629050) (lf 1450149) (lf 1450149)) (node (lf 5839167571) (lf 1130496975025029142) (lf 5839167571) (lf 5839167571)) (node (lf 1720444884563640414) (lf 101165002129428) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 8412535038512355262492))))) (node (node (node (node (node (lf 548869) (lf 9371765730346996776988) (lf 548869) (lf 548869)) (node (lf 1515697) (lf 1035933474257109050) (lf 1515697) (lf 1515697)) (node (lf 14698586323) (lf 1130511268676403222) (lf 14698586323) (lf 14698586323)) (node (lf 140203773386943) (lf 828752501322055700) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1663115) (lf 981884780365135916) (lf 1663115) (lf 1663115)) (node (lf 3959857203) (lf 1026926274868330560) (lf 3959857203) (lf 3959857203)) (node (lf 9224371956933029675162) (lf 1130512369530224682) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3244351) (lf 891820483057057824) (lf 3244351) (lf 3244351))) (node (node (lf 117108525670533) (lf 1117018059967332396) (lf 117108525670533) (lf 117108525670533)) (node (lf 96114251527134608856825886) (lf 1117009263874195540) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 13208400242012120989734) (lf 7969624018563054534664) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3375481) (lf 8191327254005001420868) (lf 3375481) (lf 3375481))) (node (node (lf 2080595991) (lf 9371981916323250487348) (lf 2080595991) (lf 2080595991)) (node (lf 13356253318) (lf 1130494775062216712) (lf 13356253318) (lf 13356253318)) (node (lf 1974449) (lf 7305766411889671651336) (lf 1974449) (lf 1974449)) (lf 136348770959418))) (node (node (node (lf 1335435) (lf 918820090991411228) (lf 1335435) (lf 1335435)) (node (lf 11476942986) (lf 954875276826345530) (lf 11476942986) (lf 11476942986)) (node (lf 9003002018649834406036) (lf 1130514567479771162) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3482023) (lf 8191246162823429537812) (lf 3482023) (lf 3482023))) (node (node (lf 81605370723245044590002182) (lf 136347495383084) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1499191) (lf 954875276826345544) (lf 1499191) (lf 1499191)) (node (lf 69825498701911) (lf 138001461477438) (lf 69825498701911) (lf 69825498701911)) (node (lf 3342667) (lf 828759099599880230) (lf 3342667) (lf 3342667))) (node (node (lf 100065692762246) (lf 8486322028001467220020) (lf 100065692762246) (lf 100065692762246)) (node (lf 4362592305) (lf 119853881704534) (lf 4362592305) (lf 4362592305)) (node (lf 2040037) (lf 828744803935240200) (lf 2040037) (lf 2040037)) (lf 125353386082315)) (node (node (lf 87046201075363972919820304) (lf 8412580088802280210486) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 99739700883462732043010058) (lf 1130522262853320712) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056403) (lf 5682263784414951669772) (lf 2056403) (lf 2056403)) (lf 119853881704455))) (node (node (node (lf 9463472261) (lf 1026906483659030556) (lf 9463472261) (lf 9463472261)) (node (lf 7449468971) (lf 1035947767908483130) (lf 7449468971) (lf 7449468971)) (node (lf 66526426882133) (lf 138004682096672) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293455) (lf 828753600967917590) (lf 3293455) (lf 3293455))) (node (node (lf 3288473609) (lf 125351037042732) (lf 3288473609) (lf 3288473609)) (node (lf 106115288719541) (lf 123151745466440) (lf 106115288719541) (lf 106115288719541)) (node (lf 1843297) (lf 1130534361105285182) (lf 1843297) (lf 1843297)) (node (lf 3342687) (lf 7305793452179133595690) (lf 3342687) (lf 3342687))) (node (node (lf 50031738724379) (lf 1144013269854797876) (lf 50031738724379) (lf 50031738724379)) (node (lf 15235326147) (lf 9371972930014716657754) (lf 15235326147) (lf 15235326147)) (node (lf 69826572574823) (lf 999873890375434248) (lf 69826572574823) (lf 69826572574823)) (lf 119852807585799)) (node (node (lf 10773132750418740527108) (lf 954863182332723254) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15906480331) (lf 1103489670241091596) (lf 15906480331) (lf 15906480331)) (node (lf 8523800663) (lf 828744804203675660) (lf 8523800663) (lf 8523800663)) (lf 810733698323677212))) (node (node (node (lf 1237127) (lf 918833285130780716) (lf 1237127) (lf 1237127)) (node (lf 62126769446957) (lf 1144046255204073530) (lf 62126769446957) (lf 62126769446957)) (node (lf 8120967257) (lf 1130500274633703462) (lf 8120967257) (lf 8120967257)) (node (lf 3260711) (lf 8191237156723686408214) (lf 3260711) (lf 3260711))) (node (node (lf 10403111059) (lf 125351037157420) (lf 10403111059) (lf 10403111059)) (node (lf 532539) (lf 1144039658134208584) (lf 532539) (lf 532539)) (node (lf 1876069) (lf 1130525565817438282) (lf 1876069) (lf 1876069)) (node (lf 3457387) (lf 972886383511928902) (lf 3457387) (lf 3457387))) (node (node (lf 18143888236557) (lf 8486457135990288580660) (lf 18143888236557) (lf 18143888236557)) (node (lf 125908377182403) (lf 9372063008604333998182) (lf 125908377182403) (lf 125908377182403)) (node (lf 131957436235950) (lf 7231889363602151653384) (lf 131957436235950) (lf 131957436235950)) (lf 100062672109579)) (node (node (lf 11879637157) (lf 1026920777712959542) (lf 11879637157) (lf 11879637157)) (node (lf 7449731143) (lf 1130507970007253012) (lf 7449731143) (lf 7449731143)) (node (lf 1121531563521802424) (lf 6051207677487115059220) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 810733700605444124)))) (node (node (node (node (lf 548883) (lf 85767678803996) (lf 548883) (lf 548883)) (node (lf 1400875) (lf 1144019866924613690) (lf 1400875) (lf 1400875)) (node (lf 14698569875) (lf 1130522263792844822) (lf 14698569875) (lf 14698569875)) (node (lf 1148555359906676926) (lf 7231889370199221420052) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 81000833945388945089052676) (lf 1144014369366392876) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12148170915) (lf 1144019866924793920) (lf 12148170915) (lf 12148170915)) (node (lf 14832853205) (lf 1130534359763107882) (lf 14832853205) (lf 14832853205)) (node (lf 3342661) (lf 909835981346619424) (lf 3342661) (lf 3342661))) (node (node (lf 954848892909928580) (lf 1117019159478976556) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115691372703) (lf 9150611997831264501844) (lf 106115691372703) (lf 106115691372703)) (node (lf 16040911047) (lf 6493920521460625080328) (lf 16040911047) (lf 16040911047)) (node (lf 3473785) (lf 8781623065464292442182) (lf 3473785) (lf 3473785))) (node (node (lf 6375596055) (lf 954863182198292534) (lf 6375596055) (lf 6375596055)) (node (lf 48933166964805) (lf 1130500272620437512) (lf 48933166964805) (lf 48933166964805)) (node (lf 811059) (lf 7969876220142187741192) (lf 811059) (lf 811059)) (lf 1144019866924613639))) (node (node (node (lf 1597603) (lf 1026906483658915868) (lf 1597603) (lf 1597603)) (node (lf 26941055131661) (lf 1026937269984591930) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232775721031) (lf 137999849668640) (lf 52232775721031) (lf 52232775721031)) (node (lf 3178761) (lf 7969687076654419230742) (lf 3178761) (lf 3178761))) (node (node (lf 1433745) (lf 105558888153132) (lf 1433745) (lf 1433745)) (node (lf 11437512780695877238806) (lf 112157300195400) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 69825364418639) (lf 134703731900490) (lf 69825364418639) (lf 69825364418639)) (node (lf 3473749) (lf 909828290939273254) (lf 3473749) (lf 3473749))) (node (node (lf 1543675913) (lf 864790088797077556) (lf 1543675913) (lf 1543675913)) (node (lf 106115624272048) (lf 1117015860944044118) (lf 106115624272048) (lf 106115624272048)) (node (lf 1630363545429098570) (lf 7969669054559328321544) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 85771235573788)) (node (node (lf 2886000675) (lf 9150449851752004452406) (lf 2886000675) (lf 2886000675)) (node (lf 120410282221763) (lf 1130534357481406472) (lf 120410282221763) (lf 120410282221763)) (node (lf 1728691) (lf 6272559594774731063308) (lf 1728691) (lf 1728691)) (lf 1026943869403299936))) (node (node (node (lf 10000375941) (lf 8486484144393913319452) (lf 10000375941) (lf 10000375941)) (node (lf 11879702699) (lf 1035953265466703930) (lf 11879702699) (lf 11879702699)) (node (lf 6510288983) (lf 134702523777060) (lf 6510288983) (lf 6510288983)) (node (lf 3293463) (lf 828755799991205910) (lf 3293463) (lf 3293463))) (node (node (lf 1187981) (lf 136347495497772) (lf 1187981) (lf 1187981)) (node (lf 136902151184567) (lf 131948912230472) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101321433) (lf 1130522266879852612) (lf 15101321433) (lf 15101321433)) (node (lf 3375461) (lf 891813893100847152) (lf 3375461) (lf 3375461))) (node (node (lf 85232590831888008332066826) (lf 9150449850652492824628) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14161633475) (lf 1080983764853407834) (lf 14161633475) (lf 14161633475)) (node (lf 61030076833871) (lf 7231862342004387381256) (lf 61030076833871) (lf 61030076833871)) (lf 126453166161964)) (node (node (lf 15369412773) (lf 9150539923744552026166) (lf 15369412773) (lf 15369412773)) (node (lf 130305886871693) (lf 1130514566540247052) (lf 130305886871693) (lf 130305886871693)) (node (lf 17114800375) (lf 972854491231813644) (lf 17114800375) (lf 17114800375)) (lf 85766739165212))) (node (node (node (lf 1140924421) (lf 1026919677798285356) (lf 1140924421) (lf 1140924421)) (node (lf 11216124826914795126800) (lf 105558888218688) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 15034163412) (lf 1103489671985922086) (lf 15034163412) (lf 15034163412)) (node (lf 3244331) (lf 972867685371379744) (lf 3244331) (lf 3244331))) (node (node (lf 14161240211) (lf 139646433148972) (lf 14161240211) (lf 14161240211)) (node (lf 532533) (lf 136347495776328) (lf 532533) (lf 532533)) (node (lf 1603336999258325028) (lf 1130534362850115672) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3342703) (lf 1071975470918910040) (lf 3342703) (lf 3342703))) (node (node (lf 86322065875085) (lf 981883680853770292) (lf 86322065875085) (lf 86322065875085)) (node (lf 1026937276964839618) (lf 1103458883646619656) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1974385) (lf 828759097586614280) (lf 1974385) (lf 1974385)) (lf 9328721978)) (node (node (lf 12416589991) (lf 1035927976967716918) (lf 12416589991) (lf 12416589991)) (node (lf 16174915729) (lf 1130514567077117972) (lf 16174915729) (lf 16174915729)) (node (lf 2056413) (lf 7231799298206673846292) (lf 2056413) (lf 2056413)) (lf 9150395794262824747036)))) (node (node (node (node (lf 1138821) (lf 1080949679992553500) (lf 1138821) (lf 1138821)) (node (lf 58827831861283) (lf 119852807815226) (lf 58827831861283) (lf 58827831861283)) (node (lf 12544182333624451366932) (lf 1130493676758532122) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3227907) (lf 891813891221798932) (lf 3227907) (lf 3227907))) (node (node (lf 702640716170477700) (lf 116553870164012) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 819754100241744018) (lf 9371972915721065496640) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 15101305037) (lf 1103489672657010736) (lf 15101305037) (lf 15101305037)) (node (lf 3293511) (lf 828753601907441700) (lf 3293511) (lf 3293511))) (node (node (lf 1237015) (lf 1117024657037197356) (lf 1237015) (lf 1237015)) (node (lf 140200551833775) (lf 9371981933915436531796) (lf 140200551833775) (lf 140200551833775)) (node (lf 131407143526599) (lf 7453151213295266594824) (lf 131407143526599) (lf 131407143526599)) (lf 3219847)) (node (node (lf 14966579355) (lf 1035927976698921014) (lf 14966579355) (lf 14966579355)) (node (lf 1477229061188665412) (lf 1130507969201946632) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 2056437) (lf 7969885227341442498568) (lf 2056437) (lf 2056437)) (lf 1008918475777507404))) (node (node (node (lf 1409359877) (lf 1144000075715379228) (lf 1409359877) (lf 1409359877)) (node (lf 26941055082509) (lf 1144030862041055290) (lf 26941055082509) (lf 26941055082509)) (node (lf 103367511432038939215151174) (lf 16845832224) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3195149) (lf 891795194289324054) (lf 3195149) (lf 3195149))) (node (node (lf 1433735) (lf 1080969471201902636) (lf 1433735) (lf 1433735)) (node (lf 101717107859607) (lf 1008922871206674504) (lf 101717107859607) (lf 101717107859607)) (node (lf 140202833862875) (lf 138003608961118) (lf 140202833862875) (lf 140202833862875)) (node (lf 3473751) (lf 7969876236634862157862) (lf 3473751) (lf 3473751))) (node (node (lf 5972877321) (lf 98961818337332) (lf 5972877321) (lf 5972877321)) (node (lf 12953518256) (lf 126450951569494) (lf 12953518256) (lf 12953518256)) (node (lf 16175177933) (lf 738665108095631368) (lf 16175177933) (lf 16175177933)) (lf 100064886702124)) (node (node (lf 15235080355) (lf 1008906378532159542) (lf 15235080355) (lf 15235080355)) (node (lf 981896882577490058) (lf 1130488178260787212) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2007253) (lf 7305577262904345001996) (lf 2007253) (lf 2007253)) (lf 126450951569419))) (node (node (node (lf 13221666949) (lf 8855473069064303984668) (lf 13221666949) (lf 13221666949)) (node (lf 11745452199) (lf 1144039658134208570) (lf 11745452199) (lf 11745452199)) (node (lf 53332287332425) (lf 1130511269615927332) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293467) (lf 882806692101259286) (lf 3293467) (lf 3293467))) (node (node (lf 1543675923) (lf 1144026463994478636) (lf 1543675923) (lf 1543675923)) (node (lf 16711622837) (lf 1035947767908483144) (lf 16711622837) (lf 16711622837)) (node (lf 6913040483) (lf 1130534361507938372) (lf 6913040483) (lf 6913040483)) (node (lf 3506533) (lf 7969885249331675054128) (lf 3506533) (lf 3506533))) (node (node (lf 120407060603027) (lf 981883680853655604) (lf 120407060603027) (lf 120407060603027)) (node (lf 55530236715075) (lf 9150612004428334268512) (lf 55530236715075) (lf 55530236715075)) (node (lf 110620845065368920025317422) (lf 6272640657369000624136) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 139647305891884)) (node (node (lf 56628540137507) (lf 1035927976699150390) (lf 56628540137507) (lf 56628540137507)) (node (lf 14832738445) (lf 1130485979774369812) (lf 14832738445) (lf 14832738445)) (node (lf 17114783927) (lf 7969786150348663422988) (lf 17114783927) (lf 17114783927)) (lf 1026906483658686492))) (node (node (node (lf 79174032212100) (lf 1116991671687872556) (lf 79174032212100) (lf 79174032212100)) (node (lf 16174686383) (lf 1116998268757803072) (lf 16174686383) (lf 16174686383)) (node (lf 136354476007636) (lf 1103500667102363686) (lf 136354476007636) (lf 136354476007636)) (node (lf 3244337) (lf 882802288551657504) (lf 3244337) (lf 3244337))) (node (node (lf 5704491029) (lf 1117012562409111596) (lf 5704491029) (lf 5704491029)) (node (lf 434205) (lf 954875278302806092) (lf 434205) (lf 434205)) (node (lf 15906676901) (lf 630578716770140168) (lf 15906676901) (lf 15906676901)) (node (lf 3457393) (lf 7969885257028256448574) (lf 3457393) (lf 3457393))) (node (node (lf 120956816408716) (lf 1080962874132316212) (lf 120956816408716) (lf 120956816408716)) (node (lf 1026937276964839556) (lf 1103464381204840456) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 24696987696) (lf 8191147077034557440008) (lf 24696987696) (lf 24696987696)) (lf 119856096297018)) (node (node (lf 1515687) (lf 1144014369366818870) (lf 1515687) (lf 1515687)) (node (lf 16107798672) (lf 137998775877654) (lf 16107798672) (lf 16107798672)) (node (lf 137455329968348) (lf 738671705165398036) (lf 137455329968348) (lf 137455329968348)) (lf 7822239228152575868956)))) (node (node (node (node (lf 1204359) (lf 8043645193033766928412) (lf 1204359) (lf 1204359)) (node (lf 90068884532267569981440010) (lf 7114129466) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 121510599237781) (lf 138001058578458) (lf 121510599237781) (lf 121510599237781)) (node (lf 3318163) (lf 7453367392674450538516) (lf 3318163) (lf 3318163))) (node (node (lf 253969) (lf 125351036928044) (lf 253969) (lf 253969)) (node (lf 1098979476296319140) (lf 1080969471202246720) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14832738461) (lf 1130514568956166192) (lf 14832738461) (lf 14832738461)) (node (lf 3162443) (lf 7305793448880598712356) (lf 3162443) (lf 3162443))) (node (node (lf 5838921751) (lf 819754093060210740) (lf 5838921751) (lf 5838921751)) (node (lf 1144019871287656606) (lf 9150666041026793046100) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1892581) (lf 675614713043927048) (lf 1892581) (lf 1892581)) (lf 3408255)) (node (node (lf 999903581552459926) (lf 864791188845625398) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 50032947060803) (lf 1130512367248523272) (lf 50032947060803) (lf 50032947060803)) (node (lf 2056439) (lf 8191264170624869285896) (lf 2056439) (lf 2056439)) (lf 131950455947350))) (node (node (node (lf 2483134469) (lf 8486457122796149047324) (lf 2483134469) (lf 2483134469)) (node (lf 4228259887) (lf 7114244154) (lf 4228259887) (lf 4228259887)) (node (lf 103367511432038389123694614) (lf 138002265882656) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3162383) (lf 828752501456273430) (lf 3162383) (lf 3162383))) (node (node (lf 1140957193) (lf 116553870278700) (lf 1140957193) (lf 1140957193)) (node (lf 9076653869361651925158) (lf 1080980466318344264) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123160269373598) (lf 1130512370872401982) (lf 123160269373598) (lf 123160269373598)) (node (lf 3473755) (lf 891813892698193962) (lf 3473755) (lf 3473755))) (node (node (lf 5972959241) (lf 1035926877187293236) (lf 5972959241) (lf 5972959241)) (node (lf 5033746499) (lf 1117024657037197398) (lf 5033746499) (lf 5033746499)) (node (lf 62129856929895) (lf 882780298318970888) (lf 62129856929895) (lf 62129856929895)) (lf 9060286508)) (node (node (lf 1351717) (lf 1080963973643829302) (lf 1351717) (lf 1351717)) (node (lf 182524098199620) (lf 1130496974353940492) (lf 182524098199620) (lf 182524098199620)) (node (lf 8121147495) (lf 8781316788803793485836) (lf 8121147495) (lf 8121147495)) (lf 131948912394247))) (node (node (node (lf 188423) (lf 819754091852234796) (lf 188423) (lf 188423)) (node (lf 16040452263) (lf 1144040757645852730) (lf 16040452263) (lf 16040452263)) (node (lf 5973385289) (lf 1103500666968145956) (lf 5973385289) (lf 5973385289)) (node (lf 3227941) (lf 1071957876451164182) (lf 3227941) (lf 3227941))) (node (node (lf 10134659219) (lf 116555346772012) (lf 10134659219) (lf 10134659219)) (node (lf 4228341787) (lf 1144034160575987784) (lf 4228341787) (lf 4228341787)) (node (lf 7181492323) (lf 1103503967784779846) (lf 7181492323) (lf 7181492323)) (node (lf 3457383) (lf 1071961177267748926) (lf 3457383) (lf 3457383))) (node (node (lf 981870491076804746) (lf 9371864822732938641460) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 55531042086981) (lf 1144039658134257764) (lf 55531042086981) (lf 55531042086981)) (node (lf 140203907735727) (lf 7305658325498614562824) (lf 140203907735727) (lf 140203907735727)) (lf 98965375107124)) (node (node (lf 88859811120685952352403462) (lf 9371927874227233570870) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5302214727) (lf 1130494775867523092) (lf 5302214727) (lf 5302214727)) (node (lf 25233924214) (lf 7969876222341210996748) (lf 25233924214) (lf 25233924214)) (lf 1144000075715149852))) (node (node (node (lf 614411) (lf 100060390408236) (lf 614411) (lf 614411)) (node (lf 132504104607889) (lf 8486457142587358347328) (lf 132504104607889) (lf 132504104607889)) (node (lf 1558295504352788506) (lf 134702523826218) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3408183) (lf 108863999754272) (lf 3408183) (lf 3408183))) (node (node (lf 99516339626131) (lf 1117015860944044076) (lf 99516339626131) (lf 99516339626131)) (node (lf 69823350956091) (lf 1008922871206690900) (lf 69823350956091) (lf 69823350956091)) (node (lf 61029808136231) (lf 6493884492663606050824) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424627) (lf 7969885260326791331908) (lf 3424627) (lf 3424627))) (node (node (lf 2214846491) (lf 9150593965840568942644) (lf 2214846491) (lf 2214846491)) (node (lf 56630687899719) (lf 137997836353544) (lf 56630687899719) (lf 56630687899719)) (node (lf 16175194289) (lf 972878683709308936) (lf 16175194289) (lf 16175194289)) (lf 126453166161978)) (node (node (lf 12416491657) (lf 954868679756480570) (lf 12416491657) (lf 12416491657)) (node (lf 6107603027) (lf 1130500273559961622) (lf 6107603027) (lf 6107603027)) (node (lf 1720444884563640382) (lf 882786895388737556) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 8486322014807327686684))))) (node (node (node (node (node (lf 286727) (lf 864776894657544220) (lf 286727) (lf 286727)) (node (lf 1450121) (lf 105560230330426) (lf 1450121) (lf 1450121)) (node (lf 14295916739) (lf 1130512368188047382) (lf 14295916739) (lf 14295916739)) (node (lf 1148555360443678942) (lf 828753600833699860) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1155085) (lf 1026920777309929516) (lf 1155085) (lf 1155085)) (node (lf 3959873587) (lf 1035933474257289280) (lf 3959873587) (lf 3959873587)) (node (lf 9224371956933029609626) (lf 1130514568553513002) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3277119) (lf 909834881834975264) (lf 3277119) (lf 3277119))) (node (node (lf 117110136348821) (lf 1144039658134208556) (lf 117110136348821) (lf 117110136348821)) (node (lf 96114251527134608588390430) (lf 1144030862041071700) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 16040911075) (lf 8190984947447971807240) (lf 16040911075) (lf 16040911075)) (node (lf 3408249) (lf 8781623064364780814404) (lf 3408249) (lf 3408249))) (node (node (lf 4228112411) (lf 9150666023434607001652) (lf 4228112411) (lf 4228112411)) (node (lf 126457193447558) (lf 1103475376321282056) (lf 126457193447558) (lf 126457193447558)) (node (lf 974947) (lf 7969849198544423469064) (lf 974947) (lf 974947)) (lf 139647037456442))) (node (node (node (lf 1597579) (lf 954848888547246108) (lf 1597579) (lf 1597579)) (node (lf 95668988559498) (lf 112157300195386) (lf 95668988559498) (lf 95668988559498)) (node (lf 9002984002601856041108) (lf 1130525562596212762) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3514795) (lf 828747003898052630) (lf 3514795) (lf 3514795))) (node (node (lf 1187979) (lf 139646432919596) (lf 1187979) (lf 1187979)) (node (lf 34638307581975) (lf 981896874993221704) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232909938767) (lf 134703329247300) (lf 52232909938767) (lf 52232909938767)) (node (lf 3391821) (lf 855785095410728998) (lf 3391821) (lf 3391821))) (node (node (lf 100066162565254) (lf 819754095341912116) (lf 100066162565254) (lf 100066162565254)) (node (lf 4362592289) (lf 1117012562409111638) (lf 4362592289) (lf 4362592289)) (node (lf 2040049) (lf 7231799291609604079624) (lf 2040049) (lf 2040049)) (lf 9060565003)) (node (node (lf 1335331) (lf 8486367065097252634678) (lf 1335331) (lf 1335331)) (node (lf 99740291179273090748661770) (lf 1103503963624030216) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2056371) (lf 666609712812425228) (lf 2056371) (lf 2056371)) (lf 119856096428122))) (node (node (node (lf 10000343173) (lf 1035913683047989276) (lf 10000343173) (lf 10000343173)) (node (lf 4228243495) (lf 119853881704506) (lf 4228243495) (lf 4228243495)) (node (lf 5973401685) (lf 1130494776941264932) (lf 5973401685) (lf 5973401685)) (node (lf 3326223) (lf 7231871356900223533078) (lf 3326223) (lf 3326223))) (node (node (lf 3288604689) (lf 126450682888236) (lf 3288604689) (lf 3288604689)) (node (lf 12416639157) (lf 125351037157448) (lf 12416639157) (lf 12416639157)) (node (lf 53332690018337) (lf 1103490773510832196) (lf 53332690018337) (lf 53332690018337)) (node (lf 3440993) (lf 7969876238833885413418) (lf 3440993) (lf 3440993))) (node (node (lf 50031738740763) (lf 864790089333997620) (lf 50031738740763) (lf 50031738740763)) (node (lf 13624729795) (lf 1035947768177016922) (lf 13624729795) (lf 13624729795)) (node (lf 69826572574799) (lf 6125057697579801018376) (lf 69826572574799) (lf 69826572574799)) (lf 119856096297004)) (node (node (lf 12148056227) (lf 8486457137089800208438) (lf 12148056227) (lf 12148056227)) (node (lf 13758980237) (lf 1130511268005314572) (lf 13758980237) (lf 13758980237)) (node (lf 8523800631) (lf 7231799293808627335180) (lf 8523800631) (lf 8523800631)) (lf 819740897712635932))) (node (node (node (lf 1368199) (lf 954862082686615596) (lf 1368199) (lf 1368199)) (node (lf 62125695672337) (lf 1144050653250650170) (lf 62125695672337) (lf 62125695672337)) (node (lf 8120901705) (lf 134702523793446) (lf 8120901705) (lf 8120901705)) (node (lf 3309863) (lf 7969885235038023893014) (lf 3309863) (lf 3309863))) (node (node (lf 12013723795) (lf 7114244140) (lf 12013723795) (lf 12013723795)) (node (lf 483381) (lf 126450951569480) (lf 483381) (lf 483381)) (node (lf 55531981545509) (lf 1130534361910591562) (lf 55531981545509) (lf 55531981545509)) (node (lf 3244399) (lf 999907981276201030) (lf 3244399) (lf 3244399))) (node (node (lf 2214830107) (lf 8855392017465150701620) (lf 2214830107) (lf 2214830107)) (node (lf 125908377247941) (lf 1117024657037197418) (lf 125908377247941) (lf 125908377247941)) (node (lf 139654084812974) (lf 7305676339897124077576) (lf 139654084812974) (lf 139654084812974)) (lf 100064887128118)) (node (node (lf 12416508069) (lf 8855464076158700388406) (lf 12416508069) (lf 12416508069)) (node (lf 7449862223) (lf 1103489670777962516) (lf 7449862223) (lf 7449862223)) (node (lf 2089211) (lf 6124994653782087483412) (lf 2089211) (lf 2089211)) (lf 8412526031313100505116)))) (node (node (node (node (lf 548899) (lf 981870486714007580) (lf 548899) (lf 548899)) (node (lf 58827831877675) (lf 112155286896698) (lf 58827831877675) (lf 58827831877675)) (node (lf 1744981) (lf 1130525562327777302) (lf 1744981) (lf 1744981)) (node (lf 3187075) (lf 828759098391920660) (lf 3187075) (lf 3187075))) (node (node (lf 81000834017446539126980612) (lf 105557411708972) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12148170899) (lf 981890278997311552) (lf 12148170899) (lf 12148170899)) (node (lf 14832853197) (lf 134702523875376) (lf 14832853197) (lf 14832853197)) (node (lf 3162439) (lf 972886377069330464) (lf 3162439) (lf 3162439))) (node (node (lf 954862087519248530) (lf 1144040757645852716) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 140200686117047) (lf 1035944469642133588) (lf 140200686117047) (lf 140200686117047)) (node (lf 16040911015) (lf 828743704423596040) (lf 16040911015) (lf 16040911015)) (lf 3506553)) (node (node (lf 6375858207) (lf 100061329965110) (lf 6375858207) (lf 6375858207)) (node (lf 40136939708425) (lf 134702523547656) (lf 40136939708425) (lf 40136939708425)) (node (lf 679987) (lf 8191237149027105013768) (lf 679987) (lf 679987)) (lf 1144019866924613643))) (node (node (node (lf 7158066364012550996100) (lf 85769021095964) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3020251173) (lf 116555346772026) (lf 3020251173) (lf 3020251173)) (node (lf 52232775720983) (lf 138000118136864) (lf 52232775720983) (lf 52232775720983)) (node (lf 3211529) (lf 738672804677025814) (lf 3211529) (lf 3211529))) (node (node (lf 1302667) (lf 1026926274868150316) (lf 1302667) (lf 1302667)) (node (lf 105015777091763) (lf 1117004865827602504) (lf 105015777091763) (lf 105015777091763)) (node (lf 105785658228184424664121374) (lf 138002266783818) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3490133) (lf 972878685722574886) (lf 3490133) (lf 3490133))) (node (node (lf 5972877333) (lf 98960878813236) (lf 5972877333) (lf 5972877333)) (node (lf 106115624272048) (lf 1080989262411497558) (lf 106115624272048) (lf 106115624272048)) (node (lf 1630363545429098538) (lf 8191029983444245594120) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 981870490002604060)) (node (node (lf 11476967587) (lf 918834384642572342) (lf 11476967587) (lf 11476967587)) (node (lf 981896882577490058) (lf 1103463281961631756) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 9224480056518695862450) (lf 6493920523659648335884) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1035951068658057312))) (node (node (node (lf 11074117765) (lf 9371927859933582409756) (lf 11074117765) (lf 11074117765)) (node (lf 11879702695) (lf 125351439925306) (lf 11879702695) (lf 11879702695)) (node (lf 66526426882121) (lf 138001058660388) (lf 66526426882121) (lf 66526426882121)) (node (lf 3490073) (lf 7231916392896497319958) (lf 3490073) (lf 3490073))) (node (node (lf 1187977) (lf 139646433034284) (lf 1187977) (lf 1187977)) (node (lf 16711622839) (lf 136347495612488) (lf 16711622839) (lf 16711622839)) (node (lf 15101305049) (lf 1103503967650562116) (lf 15101305049) (lf 15101305049)) (node (lf 3391845) (lf 7305793455477668479024) (lf 3391845) (lf 3391845))) (node (node (lf 85232590957989897477251082) (lf 918833285130944564) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 15235375299) (lf 1144034160576118874) (lf 15235375299) (lf 15235375299)) (node (lf 61030076833839) (lf 7305649318299359805448) (lf 61030076833839) (lf 61030076833839)) (lf 9329000492)) (node (node (lf 125906229436549) (lf 9371900852629469298742) (lf 125906229436549) (lf 125906229436549)) (node (lf 14832738501) (lf 1103500665357533196) (lf 14832738501) (lf 14832738501)) (node (lf 16712130791) (lf 7969732107153134878732) (lf 16712130791) (lf 16712130791)) (lf 954848888547016732))) (node (node (node (lf 4899020805) (lf 1035926877187244076) (lf 4899020805) (lf 4899020805)) (node (lf 91882494649641645491191824) (lf 1026926274868215872) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 136354476007636) (lf 1130511269750145062) (lf 136354476007636) (lf 136354476007636)) (node (lf 3309867) (lf 101166210138144) (lf 3309867) (lf 3309867))) (node (node (lf 1220629) (lf 1026940568519524396) (lf 1220629) (lf 1220629)) (node (lf 532525) (lf 139646433312840) (lf 532525) (lf 532525)) (node (lf 195719848296484) (lf 1130534363252768862) (lf 195719848296484) (lf 195719848296484)) (node (lf 3375473) (lf 7305793463174249873470) (lf 3375473) (lf 3375473))) (node (node (lf 121506572181645) (lf 1008905279020646452) (lf 121506572181645) (lf 121506572181645)) (node (lf 954875284410613892) (lf 1130480481410842632) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 24696987758) (lf 7231916385199915925512) (lf 24696987758) (lf 24696987758)) (lf 116557561364538)) (node (node (lf 11879637129) (lf 9371981917422762115126) (lf 11879637129) (lf 11879637129)) (node (lf 16175079569) (lf 1130525562193559572) (lf 16175079569) (lf 16175079569)) (node (lf 2007277) (lf 7305586274501646270484) (lf 2007277) (lf 2007277)) (lf 9371756723147742019612)))) (node (node (node (node (lf 1204357) (lf 1116978477548388380) (lf 1204357) (lf 1204357)) (node (lf 90067113590792198824411146) (lf 123151745351738) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1531272257522401300) (lf 1130494776270176282) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3252619) (lf 972878684514615316) (lf 3252619) (lf 3252619))) (node (node (lf 7526974222789667537028) (lf 5771837484) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1482805) (lf 1035933474525855808) (lf 1482805) (lf 1482805)) (node (lf 15101304989) (lf 1130511270421233712) (lf 15101304989) (lf 15101304989)) (node (lf 3342663) (lf 7305676355290286866468) (lf 3342663) (lf 3342663))) (node (node (lf 3691175955) (lf 1144046255204073516) (lf 3691175955) (lf 3691175955)) (node (lf 140200551833759) (lf 1080980466318524500) (lf 140200551833759) (lf 140200551833759)) (node (lf 135805726941383) (lf 7969660047360073564168) (lf 135805726941383) (lf 135805726941383)) (lf 3416479)) (node (node (lf 12819095703) (lf 100062672142390) (lf 12819095703) (lf 12819095703)) (node (lf 1477229061188665352) (lf 1103489669972656136) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 2007267) (lf 8191246156226359771144) (lf 2007267) (lf 2007267)) (lf 1008922873824018516))) (node (node (node (lf 2483101701) (lf 8855355975473992138780) (lf 2483101701) (lf 2483101701)) (node (lf 1433647) (lf 119852807929914) (lf 1433647) (lf 1433647)) (node (lf 103367511432038939215151126) (lf 138001460477984) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3244301) (lf 972859988789952534) (lf 3244301) (lf 3244301))) (node (node (lf 1433759) (lf 1116998268757737516) (lf 1433759) (lf 1433759)) (node (lf 105015642841255) (lf 1026937269984591944) (lf 105015642841255) (lf 105015642841255)) (node (lf 123710025195679) (lf 134706147819630) (lf 123710025195679) (lf 123710025195679)) (node (lf 3359067) (lf 7969885243834116915238) (lf 3359067) (lf 3359067))) (node (node (lf 2214764553) (lf 981883680853540916) (lf 2214764553) (lf 2214764553)) (node (lf 1597507) (lf 1080990361923141718) (lf 1597507) (lf 1597507)) (node (lf 15906676941) (lf 747672307484590088) (lf 15906676941) (lf 15906676941)) (lf 3892674567)) (node (node (lf 12013887651) (lf 1026920777310076982) (lf 12013887651) (lf 12013887651)) (node (lf 119860392116362) (lf 137998104789004) (lf 119860392116362) (lf 119860392116362)) (node (lf 2007221) (lf 7453151215494289850380) (lf 2007221) (lf 2007221)) (lf 1117019160485757030))) (node (node (node (lf 13221798021) (lf 9371981903129110954012) (lf 13221798021) (lf 13221798021)) (node (lf 12819226795) (lf 126450951569466) (lf 12819226795) (lf 12819226795)) (node (lf 66526963769429) (lf 1103490771363348516) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178785) (lf 891813891356016662) (lf 3178785) (lf 3178785))) (node (node (lf 1812111379) (lf 116554004594732) (lf 1812111379) (lf 1812111379)) (node (lf 16711688377) (lf 119853881704520) (lf 16711688377) (lf 16711688377)) (node (lf 7181475939) (lf 1130514570432561222) (lf 7181475939) (lf 7181475939)) (node (lf 3359079) (lf 8781623053369664536624) (lf 3359079) (lf 3359079))) (node (node (lf 711654513434574986) (lf 1008905279020531764) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 46734412161093) (lf 9371972933313251541088) (lf 46734412161093) (lf 46734412161093)) (node (lf 110621361578709332299202606) (lf 6494001586253917896712) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 819754091852234759)) (node (node (lf 10846928735012479320070) (lf 100062672371766) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15906480269) (lf 1130488178797658132) (lf 15906480269) (lf 15906480269)) (node (lf 16577781943) (lf 882806691430170636) (lf 16577781943) (lf 16577781943)) (lf 1035913683047645212))) (node (node (node (lf 106507) (lf 1144013269854748716) (lf 106507) (lf 106507)) (node (lf 132504104607919) (lf 1144019866924679232) (lf 132504104607919) (lf 132504104607919)) (node (lf 1794139) (lf 1130525563401519142) (lf 1794139) (lf 1794139)) (node (lf 3260721) (lf 891809487940616224) (lf 3260721) (lf 3260721))) (node (node (lf 5704425477) (lf 1144034160575987756) (lf 5704425477) (lf 5704425477)) (node (lf 368669) (lf 9150539935839179931724) (lf 368669) (lf 368669)) (node (lf 15369543845) (lf 6051162634893771505672) (lf 15369543845) (lf 15369543845)) (node (lf 3482023) (lf 7969903271426765963326) (lf 3482023) (lf 3482023))) (node (node (lf 990878240020267148) (lf 1144013269855027252) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1630279) (lf 1130485978969063432) (lf 1630279) (lf 1630279)) (node (lf 16175194349) (lf 855785093397463048) (lf 16175194349) (lf 16175194349)) (lf 123154631229498)) (node (node (lf 1368201) (lf 9150666024534118629430) (lf 1368201) (lf 1368201)) (node (lf 16107962512) (lf 1130493676490096662) (lf 16107962512) (lf 16107962512)) (node (lf 2089087) (lf 747678904554356756) (lf 2089087) (lf 2089087)) (lf 819740899860201500)))) (node (node (node (node (lf 1335431) (lf 864776897476165660) (lf 1335431) (lf 1335431)) (node (lf 95668988559498) (lf 131948912115770) (lf 95668988559498) (lf 95668988559498)) (node (lf 119311307415701) (lf 1130507970409906202) (lf 119311307415701) (lf 119311307415701)) (node (lf 3350935) (lf 7969876226739257507860) (lf 3350935) (lf 3350935))) (node (node (lf 385041) (lf 126450682773548) (lf 385041) (lf 385041)) (node (lf 1098979476296319124) (lf 1144019866924957760) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1826911) (lf 1103500667773452336) (lf 1826911) (lf 1826911)) (node (lf 3195211) (lf 7969876235535350530084) (lf 3195211) (lf 3195211))) (node (node (lf 84023517546408279781031942) (lf 7822239241346715402292) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1144019871287591070) (lf 9372026969911710318676) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1974503) (lf 6051207670890045292552) (lf 1974503) (lf 1974503)) (lf 3441023)) (node (node (lf 53328528793629) (lf 7822284278442500816950) (lf 53328528793629) (lf 53328528793629)) (node (lf 58829979623499) (lf 1103492968507588616) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023635) (lf 8191327221019652587528) (lf 2023635) (lf 2023635)) (lf 136348502523990))) (node (node (node (lf 4630618117) (lf 8855392004271011168284) (lf 4630618117) (lf 4630618117)) (node (lf 7449485359) (lf 131948912230458) (lf 7449485359) (lf 7449485359)) (node (lf 1777753) (lf 134704670638112) (lf 1777753) (lf 1777753)) (node (lf 3211535) (lf 7231862349700968775702) (lf 3211535) (lf 3211535))) (node (node (lf 2214731789) (lf 5771952172) (lf 2214731789) (lf 2214731789)) (node (lf 9076653869361651925142) (lf 1117009263874179144) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1144037465621479582) (lf 1130514569895690302) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3490139) (lf 7231979454286396899370) (lf 3490139) (lf 3490139))) (node (node (lf 1261056275651919880) (lf 98963160514612) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 13356277955) (lf 1144050653250650198) (lf 13356277955) (lf 13356277955)) (node (lf 69826572574827) (lf 891787497707929608) (lf 69826572574827) (lf 69826572574827)) (lf 116557561364524)) (node (node (lf 55528357404707) (lf 1116992771199664182) (lf 55528357404707) (lf 55528357404707)) (node (lf 182524098150412) (lf 1130500272888872972) (lf 182524098150412) (lf 182524098150412)) (node (lf 8121147479) (lf 6051207673089068548108) (lf 8121147479) (lf 8121147479)) (lf 136348770959466))) (node (node (node (lf 319495) (lf 98959939239980) (lf 319495) (lf 319495)) (node (lf 16040583343) (lf 131948912394298) (lf 16040583343) (lf 16040583343)) (node (lf 8120901717) (lf 1130525563267301412) (lf 8120901717) (lf 8120901717)) (node (lf 3162407) (lf 7305793441184017317910) (lf 3162407) (lf 3162407))) (node (node (lf 10403094675) (lf 1117009263874179116) (lf 10403094675) (lf 10403094675)) (node (lf 3959775259) (lf 123152416637000) (lf 3959775259) (lf 3959775259)) (node (lf 7181459523) (lf 1130525565549002822) (lf 7181459523) (lf 7181459523)) (node (lf 3359083) (lf 891820490707484740) (lf 3359083) (lf 3359083))) (node (node (lf 981871590588432522) (lf 954862082821095476) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 97926090784102505085681668) (lf 9372026978707803340900) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 140203773452463) (lf 7969741112153366380552) (lf 140203773452463) (lf 140203773452463)) (lf 100064886734902)) (node (node (lf 15503515811) (lf 8412724203990356328502) (lf 15503515811) (lf 15503515811)) (node (lf 6375989323) (lf 1130496974890811412) (lf 6375989323) (lf 6375989323)) (node (lf 206716307161176) (lf 7969885229540465754124) (lf 206716307161176) (lf 206716307161176)) (lf 810733698726395932))) (node (node (node (lf 1155211) (lf 918834384642424876) (lf 1155211) (lf 1155211)) (node (lf 1080969475564880016) (lf 954868681233039424) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 122610245066907) (lf 138001058709546) (lf 122610245066907) (lf 122610245066907)) (node (lf 3522871) (lf 118759604551712) (lf 3522871) (lf 3522871))) (node (node (lf 117108525670547) (lf 1144037459110920236) (lf 117108525670547) (lf 117108525670547)) (node (lf 69823350956087) (lf 1026937269984608340) (lf 69823350956087) (lf 69823350956087)) (node (lf 13208400242012121219142) (lf 828739306377019400) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3473779) (lf 8191246189211708604484) (lf 3473779) (lf 3473779))) (node (node (lf 2214846487) (lf 9371954894725486215220) (lf 2214846487) (lf 2214846487)) (node (lf 98530627489893313900199942) (lf 1103472077786349576) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1974509) (lf 999900281473581064) (lf 1974509) (lf 1974509)) (lf 7114014727)) (node (node (lf 1515685) (lf 105558888153146) (lf 1515685) (lf 1515685)) (node (lf 6107619411) (lf 138001058545686) (lf 6107619411) (lf 6107619411)) (node (lf 1720444884563509310) (lf 891794094777696276) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 819740901202378780))))))
set_option maxRecDepth 524288 in
private def p26046 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3c6e0d7822691eb1c4c34748ed8ca21d1638a863e8427084c65c4657814a3de432b46a18bd2056e040815a8c473ddc0b2807f17a518062d3859d00ca019c1608f488427084c03180b5175a188c62242138bce31141098ca306560c6c1598c11040604c45d642139f023234109822918c2180462281fd175a188e35081970c451a862f383210566188e0988c108c33064c483460184263e0464680b704a2328c1148c610c02311430c81fd1759186609b813117e2304406e81208c033e04646821304a2328c1148c61056630440fe8bad0262311218ec6e90cc9084e2f3831d0c02084c18d86230bce17a418e88f70c02084c18f825b06363e147c08c8d0b4e167417c8c1105823d8416785c511ea17f478d8f168c0317a43a38f850156066c0cb819319de304461480d90d42339c79f861884270c8c7c08c8d0bd20c7444c88f304261d1c3a28f8500f618047cd48e387720e923a9c1f106691866670843311c50c767c28f81191a01ec2f386190ea61d544538913042623b418e83231f1a18060568f96863b179c18d86231f02323430c88ed0bce0c7c12d831b1226229c7c28601063a169c2ce8c1105823d8416782c707fe246443b85bf1e2e0a1478f87051f2b1c6c37c48ed8bd2179c0cd8197032633bc6088c2908f2339c79f88ed19c13e367c08c8d0c323e341958cb89f1b0c8c7c08c8d0bce229c48982130ea63e1403d8ca31f1a066c6778c451eea031c7be4f8d8bce0c847c4c2cb066923b621988ec9f03020c7c346199f120c8c7c08f8d1f0a01ec7ca80ad016208dc12d825118f2328c02f86189f2b01942f3832105660cd413c80b9188a17b403f808117a605d461481650e553e461e383b29f133e247c0cf8d0bd2179c7c88f809ec33e5406980d91ec13e6e2f38f9a9f3302141db4f91982201747c68f850bd2179c2548f9100fa11e4614808102be3e1c0698c8d1f2a0c8c7cc8f9b86420b2c65c4f9981023e1405682371f2f094465186198c3231127cac05d0bce0c6c18f82a5046e096c08f8c790c9a06b40eb8f938c3a199a7c8c4a91f1a17a467380851f0e323444b82df18523e3e0af802b076d3e362f685e9015602bc0cd819319de30a462284a908f23ddc67383b30fa20f1c0ba46e18e2e1b827c5c667014a18743224f898bce188c18d4f7f8bd23dfa7c3c25704453e16622817b0bd205f40bf8c29182202047bf4f83835a075a7c0c4c319dd3dfe072815e9efb09ac7bdc0a50ce23de6389863c8c3317a42f380c704d619c433b860f0c3218f432c80a51eea33bc25f84c5034a05847bb815b18511f4e0fd83348d4330a46228f771eea01e42f685e908f21f4c0a6817502e6194c02680990c320ee435083a506760f4c66a4f7782c2058c0b28bf117a6013404a4f758bd20f8c1ef8f7399c23cfc6734f498bce02cc05a8320921b179c05586f5815a0c82300c5250c0118ae39085710c4b189437a46018c02179c48c82f90a46147448a890d0b863d242fe46018c0210fc2f382f911de18ac2de8f729ee30cd418f462b8c0210fc2ed87050c560be447785e71ee23dce28e890e9ee31b5c2f388cf1226137427f837d11d93d9e064807491df16ec7b385fc8c03149447786010a462452300c5e911de23d42f3891905f215bc377862b0e32180425488ea9ec3241c6144f1d839a3cf2483c5e911f302040af48ef85f2179c31088cf0bce33b422788ec8c4316ec78e431d8bce0be4483831d120a16ec2fe87190c561c143104623856632e2310c5e7120e16562dd85dc863b23e42f488ef0bce241c17c85950c021c6438f862b0c461aa4359831d087e11a447288db188a17141ff84370256104a18ecf61063916562f488ef0bce1654483431d91f2179c48382f9110e171c7b88905063a1bec310871d0bf923e62f488ef0bce241c47c84a319de066c25f45958952239218ec5e7063622744438287120e171c2f488ef120616742ca8521120213742c883fd05ae236c23485e486370c7405b831a9ee3221c2f3890705f2171c78e4f6f84be15aa33fc55b0c1118a62308f46836b18a433f41b3836606d42d74f6d85d61f52313c4130d5e177c313870e9ed73d747b3cf670e313da62dd85fe9ec716dc7b14f678c561c142ef4f658b920df421a4f6385160a7a7b0c2cd115f22bc172889c859b17442d882cd0bc93d7e2dd85de9ebb171c2ff467b8e3619ea7adc11d05553d662d882d70bc91bf637e85909eaf179c2e686088c9f189c3274f558d521ade38d86b69ea71aa4358c71b0d6109de13e827701713d4624e809102e93d3e08e84369e9b09541104f4b8bf63d262b787190e361bba7a3c5db0d8f1324384870b0d8d3d162218f4387f610427a0cddd046a3b4279fc085068e0eda79ec5b705a20a7279dc65f0e2619c279cc5e70be9142628485110b5d3cde03483849e6b16c42e685e49e67179c5314f318b9a174c29443af810a0eba797c4cb0be93cb65d0847917513c9e04283411e4d3cae034833f070d3ca603180cf00e93c9e1e083ae8b4b16942cc8f25893a17d2791c2590445087e0d8821e9e431c1c367c7170d9d11f61cf847c9e3f135c2c84f1d8bba17f478dc7051e331c6c38c4f178b7e114c2ef4f158b82177a789c407081200ba2a1c5410a860292788c2650ae9274678889b308c22742788c44b089e26d2787c37d0729) (q (ReplayFast.packedGroup 6 0x2ef20a1c1970142245c7d68213043e08fc0038143033e14ac3d98c1704ce31da3d9c07b00be06b47d882190cc219e638a866a84cf084c003821f0142065c0a1819f0a5617a423c88f2833f01ec0cb89170bd23cfc7d68c2518e633940c481ad07ce19e20a1c07b122e17a479f8fad047e08a4116814304ca099c0cf8c2518e633940c4805f1f620f9c7c547a59f42198a0cfc5e907c214ac3d987d700be067c3d247d787c214ac3d9807b0bd21f5c30b86631f62305c623847903fe0cd454747d78c8202940c4818318251ece03d8bd118be31dc03f804f00be033404c8fb107720f4c3308cd10c260cec7cd4143922e3eb411f814307c214ac2aa86e70c2e198c3d98c770f7b017c7d847b38bd21ef428f87b30fae2d1a3dec5e90f7a2d343ebcfb1033f11e460b414380f617a479f823f18e6017c7d886630c2e19042f48f3f1f5a309411f891719ca0f9c0c4819f0149028610f81430456028210ac53f16950286050814300f6001c2ce85a30a36065c7d6821f042617a42f388f1113e242448782150a5615447c88c73184a051c33ccf79033f031c61e40a1828601ec0038fc10b3a168c28d81971f5a084c10f823f0bda17a40ba884d0cf208b406088f1113e24243eb8215028a028460b8c1311f6067c7bc467980f62eec5da8bb71f62031c0be8f8a814317a433c88f1113e242405087d70a560fa40a283b3184921362f485e707ce0f9430f8bcb19be02141d9822d097e0fa4050c5e71212243c29f80a08287001c7e0859d0b46146c0cb8fad0426087c11f85e902863e046318c8517120f940628f87177a00cc347838f19063c9c6438bbd18323d842f685e902ea30bc0b28fd710a60e7c4264fd782fa0594052808d1fab18f438986329f0f050c7c08b89190a01fc7c3838f190603341e980510131050e0cb85e70286095c18f832105660cd20a1c0071f8216742d1851b032e3eb4109821f047e3d846318c19190a0f940678fcf0286080462481a903b2197c307867110ae2ef47e9c0c1046a09b242bc07f008a02520a1c23f0bd2179c1008c490352076433186170c823f440a188530a7e215a0a1c143028a029413388f09fa3179c52e853f14ad3f3e03280751f9b17b4022804702ed1a3e019800500e60764316800f0c1e1a3c1c0461f87c20f9466b461d8d2e029430f8646800b197c333860f0c3a18b434a80049f0f001c7c38fc10426087c11f8c63190a2e241f280c51f22321c19e83810d1e1a54307861d0c5a199c039800303b13f2e30b8fc98c8202927c3c07f1f0d3f1e052863d0c82183c30b862d0d26001600280729f8b1c0c3494fc384ae31fa7e0c05f00c231c27dfc1d91f73069c1134fb1835a07627c8c07f0bd23e4210fc21f1f622e347dbc0c318613ec61048c909eff179c2d3859d05820cd418d4f49867a10cc1c1421f843e065c7bf421f843e01fc0038c6504263edc7a48c7b1f7202d47bf81ad1f6a092402f85e91f5a306c7df81d909f613f464d8f3f1f623274052852b0c7e184c34f8917194211e41d58337070d3efe7d68c1b1f6a092402f86630c2e190405281891f77245c6504fb9843e01fc2f3831f06420b2c3008f9701713d262f382571e913ede03c807b183631ec48382571f1b00a41134f7f992208247c6421f84263ed40038c650492017c2f38bbf1f0201dc63d821f1f6e3eec7dc80a5064202c4618817d02fe306c7bf8bfc9f7b130c6504fbb835a01dc124805f0bd218fc32086130c2e19ac33181d909fa326c79f8c9d0a5608641188c4b03fe32427dbcfb7177d087e0038c651f0231ec0d68bbf04263ed4124805f054a075c33186170c82087c7dcc07702f63ee210fcc651f0231ec0d6824900be0a940eb86630c2e19045df80771f6a087c7dcc0a51f6f02fc6184fb58bd20f841f28fb3993a3cfc64d421f843e3ec67d68c1b02fa30c27d6c0811efd245e2f485e70985087e5fe817f1861001e2f3825b000e05ec7a440a18bce242c0508910800f084c7d6821f000d19e62f387550e9e152c3a640a18a96245a003c5e7000e0cd418d82bb17fe07dc33c40079f02096c2f381e7056207cc18d83210646066c0cb80a11f1a001c5db8bb302622dba7c6cc31171a04c45fe400780f608b40608006814317a405083e107ce0f947c68faf9e7e337a7d6cf811f393eae6118f3f184909be13780a49f5314ac6574fa7811609ac7d2c6351f471c543394a998bce2a8454e854b153119263248fa18e06190233ccb91026230d210fc1eb043d09be322826f0c3a19e2002c0050701001e11f85e904d63df4338800700ba01843078bfb180e19a479f82190a5630227b0c07900f6306210fc25b0bce087c7b04f9f983206145fd4c4f989e08a463f4f9b8d3e0e9a10fc197043e2fdc6158131189e07cc5c0421f832e087c6188bfd02622e340f98c90843f084c12d807f043e3e740d58193032e066c0bd822903ea01fc2f48bff00ba3e6c7c88cae9f3b07d463f46538dd2194a7cdc24500f617a41f0852b11e6086433586130c7e02940638c1308f2310a7cbc5e701563dc262acc5517020e3c62c4f8d848a01ec64e8c5b187a339411480c707ce3df27c2c5e706560ac418d4f798476017c2f380a51efa190419186170636198c15281d69eef3e0c19182a506353d86190831f05620cd27a4c3211f120c7a78fc7150ca1) (ReplayFast.packedGroup 6 0x1e0c1118c19045207fc60a4f7f9f023ddc7968c19183a2f1c7bf8c131fb72fcc7ecc13116f13cb67bb81931e5a087c64845ff8b8a12942ff4fcf994a079c0f68c510452324a7e1c613197d3f0665f83e119893e6e0408f9a9f5b06bc1124fa18bce3ddc7cfc19306413e6e1128223005202dc4834f7f840607f460d822918293de60c88fac82db02042f480df02da05727bbc25f1ee309440504f698a8a084a796c1930bce098c050825f19af087c7b84c5b826204b45ec47198e361c647b44c59983214ac6124c559e5a2de2624c50d0ad52f6e11c823b18c52f1e2f3819705660c8242bc0c910ad05ae06f861882d305a40b58bb102c62ed20b5c16b02ca2f5a0b4cbd9182605a45db4bb997b604ac5fb4b998dce23ee12f88f38bce1ed62b5851f0acd087e2f3821e8d1f01940cb868e8dcf098c050468f856604820c2c18517e605f45fa460f8c1e23ec5de46698bd2321c79f8c848c9317a41d98613077200cc046463180be3e0c0ed84fd1909185e38186628c1f08d41168c4884db1c0c31842698a5631ca0cfc05d014a192408f40a191e602840038f7f03fe067a10fc31f05960c820cfc26d014217a4104819f1e7e183c604419f841209b4109821f047e067c62d8c590c2e0f9427e8b8118b2017c2f48f911e4e2ee462a868e833f084c10f80a104da09a40cf860f974215360988c3c833f06a4109821f014209b41348007033e17a4042860f09fa184c1db8077046a00ac2a68619169d183e10f86170352017c109823f03b2183c5ce81311875185e06280c11f222dba307c21307ca197c3078633010a087c2f486691f223c9c5b783b3173201dc11a803f0c2d19a632f860f0c6600dc002838f010a17a47c88f27178e0ecc03b82350c2f0ee4047426980be08fc2f48c0917ee2ddc60381a9018a0f9427e81d9000a0e3c7938c04833f001c2ce821f04da179c334831b0b4e0284160819f1ef2335c02e85e706360a94109823f0bd2168c2ce80851e7e146c7bb8257076e318c642802b07ca13f430c8a970f6a076c7cf86630c2e190437380a504d215527bbc5e91e7e02142f3831f03360edc01682271eee318a7bcc5e91f3519a613680a10bd219a47bc8f9b98122fec0428f9a9ef319a413680a1043e001c10985e90b46167466b80851e7e146c7bc8c631f37095c7cac227005a0eda7bcc5a70b3a3e541608fc31ef13e562f48f3f010a017411f82cb1ef2095c1db8c85185e00ac19b83e509fa031c0bf861913da04741c186931ec23f2a7bcc5e91e7e02142f3832103360edc01682271eef321464584fd08662cd266bcf81190d19a600380a1033e3dfa309c5e9010a3cfc1d983c71795067e05080070c262fe40cf8c2c8c27087c104890d03fe01ec13680a1042608fc2f4861304522fdc62d86691e7e05fc62c83e51ef1243606380c516f909b610f890d19ae084c7ca852b04da243447983e100fa087c11f8f7902fe184c11486689533179c54b8a990a8a2a7a334c1ff1855184e0d6805f0bce0864334866b0c1e184c33886611eee09aa7bcc1ad04563de27cac26d121a3e04617813104122e2266bc0c7018a08245be418582fe0614609426d921a23cc10980a1043e09b47c08bfa84db01f411f85e70a5606b410481ff16ee2fdc06282290f66086448985450cd63e8c136490d800e02847bf48fb84522ee2479c00718d2001c616800701422fe40cfc20902622e12050cf810141050e63984fd19ad028605081971f5a084c10f823f000e17a47b08143121a2d3c0cf8c73010a23ec479853d1f223c9c5dd83b318de08b401f83b904da3e940474f7b8e2a18d247bcf7b04d923ce003821f11f6084c47b88f291f703047c88bba91e7084c00385e91e7e31c41f28fc1043e08fc7ca826d0ce2183c47d88f29f2b08a462381ff18d123de2f385451f222eec1168912833f084c00381971f5a02844868b4f02863d8410f85e911ee3cfc0cf822918b607fc65748f7842613f40d6805f043e08fc2f38cd71f36153410c86690cd6183c30986710cc23e0c152831b064609ac0608f948a9b084c27e821f0bd2179c2a6854b1f222f2c47b88a70182051c7bc4f9b842613f410f822d1f2b3e445e54f87854a3e0a5a7c5e9182e309427e8f3f184524360cb8fad014213ec0038213121a305c27e8c2300ca0e22486c2130286087c295822b05be228247dc63d0cd2086410d81ab028e311c0528201018a2e12429c5911f2a1b323ebc2df148d050e0cb8fad1ec20284109821f047e001c2f485e718c6306402f84fd190a3cfc48b87d7190e322c1f0818908f2029431e863f0c82183c30986170ce2194434f86630286214c0eb82a506360c8c13885450a7a2d3a429c5e909fa321479f8c8707c2179c005800f035205341d583a5189205842a580890f562ef4426c0cd04cf013c04a414380be0f8411f80a50c7e184c34f863d0c1e19c47bc826d001e14f41d540a1832e3eb4109821f047e001c2f480a11e7e245c0a18f8118c6322c60c8c8707ce01f43eb805f032e245c64585e70312099c0528f7d0c820c8c30b831b0cc60a940ed47d7818e30ba133c197122e322c23c818900fa017c7d68267014a02ec06280c117122ef47e7885684cf01f402f85e70c7e190430986170ca21a7c33181db03b20a94005800f121a0c840a683a5016205841dc80890136))) (q (q (ReplayFast.packedGroup 6 0xcdc008419d82f602dc05785e91e7e0edc61d802d0866089c08f8c2f0c96090418e8f82822b04540ae82f9181a067281cc2051969303608a806b181a17a42f3903893bb17a42f389dd05f60bfc52449a38bd2179c4d18a910602280281ec4a913fd40ee17083029ed302dc05781a7035a3da281cc4cd097540de646900d18c140d67c88c86a0673f7463d5031848608e4649501d976e05b45ec45198a3215aa183c52b19c9057680e815d060e40be0988c2ca05b0f9c6208f74a057092c6465029865209c280ec307026207d461a501b826230ba80bcc6103ce32e2183c15d028207f40ca81931ef205ec02d8bf917ea30046078ffb018640645fd807b0486029432087030d260c1c1529017181214ac6208c10a02f02dc05980af00b617a479f83b7180e00b419b834103c6301427d8fb9871e0e02183cf79032a303c80c8193180205745fc8ffb17f6090c5fa80c302f6016c03d80a50c861ba43438c41182217e4183832917fe07b45fe4c41816e179c3b4c50f0ad505760ca81931ef205ec05b805b0ed205745fa8c01181e030c12390192036029432087030cc618e605b80af1f06075c7dc8bfa82bb01ac80b815d01862434618415d8ed206547bc817b015e016c2f4901d048e31040988bd9188605b406f8bb702ba01dc0b090270cce1b0c31c5027816e02bc7c181d7204b3ee46175017832a405c811c131188540861f38f74a02f40743b48f790326169c2ce81d3058605040fe8131202e40823d2c7a503b540862f3899b1f3622341078c2ea02f02dc2f385f9188a405c2b3501d8326405280bc57b188927762f485e713ba0bf44c84fe7987a3cfc61d4bb38c861ba43434769a02e05040fe81931ef2016c2f38bf51802030c1238bb30666404c1948fe70ed20c043c74fe79ef22fd40c98c0106520654607901902f602dc2f380a51efa18f43898f9b0ce22fec138820f0ada3f9c5064bb39ef206546079019032630041238bf5018605040fe817b016e02bc02d85e90bce406c052863d0e2618cc80e8bb3006631045ea80df02ba058404683b907663e6c6048bfb0a56407e7ee8c10a03b3de45fa816d026e2f5280dc07b00ee2fec8018bb2a03317a41ef83e318123cfc603501783260a9c80ac131186d404e64982a717f93e7e2f382511f3d3cb67968a068e8b004405287450c2119be361866e9e37312c63d80831e3540465ef8c8b201f03748055009a01230a2806c1af1fd9402e0328199024540261708c8ca00f0934631500581ba1a3a34bc6890d2d400e03f8222a003094c7ee4fff8d8619527eacfd5014923b617080a511da052a7fecc7b05c2324a7fdc08303613fb60418224988304b47f64c0d98823032133c0c3017a30c46158267176d3fe617082169fef12845ab4ff58bce064c128831e9fe701ec10b4ff185ca24fa7f7c2e705da281a31cc6450c7202941ef83e30c9230f2340c7170d01316e48380df1ef2316c5ea8fed826e2fd27a6c66f0d8618e2133c07f0196099a0d8c1b11e993fae33780111fd31b0c30d4fe79ef2179c0ca8567181e17e460846578cae06927f2c6e90c8531066208bf5027a2dda620c13502662df2606cc0d188204c45d24fdd8afa159a5ccc3fd08be189a35cc7170d711c2638587088f671914052477f983e3de460046ab9ef230722b1c7170d5507f60fe85630efe1ecc7bc8b9918023f7461b4fe3876e32fa7f0c1f519493f760988fdb994a08245ca4fad98a23dfe0f38ca49ed3089c6404b999ef23da45cc85a70b3a0afc16589129ed30c8c4894f2d86463eb47bf8f3297330ccc48849138bce228448982fd11651ece3bf856303fa307c2f387b31142244c17e88b305960cba3d9c7b3183d24467d68a068f67179c7ee88a08eff158c7968b991835158e0fe85a70b3a179c3bf8f771fc21ecc7bc8fa10326087c18f82c104f6078448885631ed224223d9c1fd0efe179c3d9831b1fb30cac60e47b383fa3f843bf8f771fb209ec7c08911183207c42f38c1704821ecc27d8fda9fb307f43bf8f770b4e16742f3831f032e3f6410282c09fb33ddc2f3831f032e2fcc60981ef1fb13f862f389128eff1dfc60f88a10b4e16742f3891305fa0c044598889059607c415e4fdd92260c044444fad8bce3eb417d8301153d3eb62f389f505fa26a23bfc2051ef222842d3859d0bce0afc4898889060232920fec5a70b3a179c1748f3303fa1dfc7bb8fad1ef23e840c9821f063e0b0413d81e114be295c7edc5631ed13eb63bf81fd183a304c7bb8203178e3f6a3bfc1fd05d21dfc1028c1c9eff0bfc4cb478183ca0af23bfcf330b4e16747bc8205057e265c1988781140d07f61748f330b4e16747bf877f1ef23eb40fe8c9306663f7450341fd9f5a07f450382d105e624fa0fecfad1ef23ccc2d3859d03fa3f7617f899703ea0b0a0fecf9b1ef230046408229045a31445e181fd02da2e545f2c12d17c93eb67bc8f330b4e167419782bf140e265c3c0c2ff19491dfe60e8c1b05d23dfc60f87831e6617a42f38fdd015a02dc3bf8c15045208d460c8bb5044a096400c8c29013217e461384bf07d2297c1328333140d1dfe1748f7f18363f743c181e703fa2de40628fad182e307c60d823d0f021dfc79985e7183209840d68673843a19b433587030e2a198c3398f831f620bfc27d8fdf84e215b42b04fdd85d2) (ReplayFast.packedGroup 6 0x9be03685e7016e244c2b3800706663fec1378bff1542282454e820f191a32042fc8c8b033204c45fd4bff9ff60ca47e78c8084df01b47fd85e7016e244c2b380071eea0ccc0ae817b00b617b4137832917fe307c043816502ea1f6a137cf610bce09bc5508a09153a15448048cc497ff0ca46628bff07c20f947e14bff82ba01b47fd8f6102f6016c47b491380da3fec6288c0d000e0ccc7ba89128c3f187c67083dd19cd244e2b6815d00da3fec7b0817b00b604c409b8c011f56244c1148bfe9f5740445fd4c019986066460049138bce0ca47bf891304de22e42a88c2898bf18f40524bff80da2ffc0cc8c5f03ce32d27c5cf91197d2ffe0988bf703ce2ffa7bfc32905c2223a628c06d205a15b40ae806d1ff63d840bd805b181a001c7ba80a518a218f4389867120523dfa7bad031047a3202628c0a511ee18f43898671205232041148c50981b3104036464b835a19522a1c5e907be0f8c7d543e7816e02bc0d381ad0c9501b62f380b70f6a01b208fc5e907be0f8c65f8f3f197901b60368197023e0c0e1818249049631aa181cc79048e331208fc54300da065c18180b7015e047c6228cc519de0f9c3c7c2231919188e13d833287cf0574614807902f6016c7ba80a50c7e1c5432880ab015e17a417086230296053c000847919ce0ecc1dc8fd7064f3e445e9411f8a8601b40cb830302ba17a408f8c771986309c1938c8b05c20f9c1f083e50c933ebc67243e7864e322c0d6815d184e01e40bd80af00b617a4052863f0c821c54381866b0d2608742958ce51e7e0edc66f8337068213f47dc8cd0864f0574613807902f602dc05980af00b617a4113802d034e0edc67283e10caa13ec27e838719bd047e2a1806d032e05ec02d85e90bce0f9c6068333064e1e3c03c80a50c821c0c3498649023e30b46358c7318ca3da62fc8f8a9e370ca4548411f823e065c19980b7015e17a42f381a703523da41138f1b0bf230bc6438f8b865211e4548411f87ce05ec02d8079014a19043818663032e0ccc32a81d709fa0a9480985f91f16047c61e847913b9404e27d80b7016602bc65e8c81044e00b41c54f8b8bf2047c1948f8b13b9047e03c83e70bd2179c548811f1f1711e464e478f80da065c19983e702ba05ec05b80af0bce305c60f8c13183630642fc8329044e1e3c0d3811e864f01b40cb8c0d06660f9c0ae817b00f60c9c60b8c1f1826306c0d68329023d30361f3854302ba05ec057805b0bd230340fe8c171f163d8460c8c59014a14ac79f83b70c822d3c611833706821c0c61086931f713e2e0ae817b016e02cc057805b044e400c01681a7176a01dc32a84fb09fa0e1c6114c0d87ce150c0bd805b00f2029432087030d260c9c32486430dd21b040368197016e02bc7c585f9181a11e47f3c223190d3e2e05b80af04463202606c17b015612bc2628bcb8b0a0fda5d9c2dd1491192605b80af00b617a41cd83b7005a0cdc1a082271906318c3eb8668864f0f9c2a1817b00b601e405286430dd21a1c32087030cc61a4c31e87130c6601b40cb80af0bd20c9c79f83b3076e0ee419b83411f222ecc7c58c0d179605943244f8b80f231bc5dd803902ca0232606c05b180b13f47d84bb380b630b461d8c390faf13f47dc432782f617a408a83270fae32fa193c5f905c20c9c18241158bd2045461b490d8a56291a2a1c06d032e0c0c0ae80b70bd2030c05e8c13186e310c6228bb720063e446178115987a0b842958479148d01b603680af016e150c08a46559f1607622a1c06d0606303c80c8bf90a8605745f9807902f602dc02d85e704821954608856b0ace13ec0ec86670d86191405280c50afa2ff232ac06d17f209041818c0f203205745f985e90caa30243ebc4790df714ac3eb465582ba2fcc03c817b015e016c2f48f3f076e301c19b834109fa30141c783810d261c0c32080a501862fd231cc5e71fb90c0e0368199033630045fa830317fe0ca41028bfc860701b40cc8bf90a8605745f98079033630041238bf5018605ec05b805b0bd2179c18181d909f615ac60884fd180e3cfc60483e1014a18fc38a866b0c722fec170852b0439150e05b80af034e06b41138bfa8607016c0368199033630040ae8bf317f22fd4061830300f2091c2d3859d058605ec05b85e70cce197c36187130c8a19c432a9013066609c4488856d0a86159c6084655833201b45fa80c302ba2fcc03c8bf903363004123817b00b6199c3618645014a198c38186850cda02dc2f3863917f606b41708305043a154480f4639816e02bc1114303848e05ec05b80af0c72198c381868506060b8408ac22317f501b608a806c8c9b17a41f083e51fcd0e165d980a480db01b480a431d8bce02dc7ee42678a56320208fc24900b60314052863d0c821c4c38186710cc609c40ec856d0a7a13ec54c406d82620c746218267205e0574609806d023e02dc057805b0bce30d41958c31018a0e14622856b0ace13ec2b682710cea1c0c33181d91f624092325c227185d0e1629d80a084cf04c40ae8115063a099c609431d833630da133c131022a310c191806d186d067638b86fb0b2101b681781310bce0c6c152806d023f09047c08c2e80db016c06c819d187a11e41ef807902f602cc03590270cce1b0c322861b0c9a1954052811f029a2434036843302c230ec13381a9070a)) (q (ReplayFast.packedGroup 6 0x18f4389862d0f0e17e416e8a6314ba14f453283e914961284521478780b6338454e8cd48a9b051c2a68c8c895709b40a39021031201e402d85e9013e12ac7fd8faf17fe02947938aa11905027e042806d017602f404f8227003e02e2255c1470bd209b404284ab1f2a1532339c033011d15362fc81470b3a17a41368f3f0b46146c2f38faf18c613f416e8a5c895702143c7426d88f209b479984790956321c1368237028e339c810818900f2016c17085f90a9a093c64e80c5014a190c37486870c2b0c94182454d828e11e467384ab190e09b411b9021031201e402d8fcf08f231cc0d685f905c2062403c863f0c861c54374866b0d0e19ca255c26d046e051c23c8ce72042062403c805b04ae093465f8c9d0bf2031405286430dd21a1c2558fc3060912ae136847904ae0b7465f426d828e11e46739021031201e4036805b0bce12ac64382450c2a32fc1908fcb014a18fc32086430e2a1c0c374866b0cc61a1c2a6826c8c2b321c2f382e10bf21e243c380b901a218527e7c0a51f97030c61e4fc3865230f2255c14708f2339c810818900f212ac05e900317993cce7bb8cbe8a9b0aec2a68fc284db091403685e718e63ccc65f8321054a09b2799cc73035a09140c4807905c217e4339c21705de0c12255c05b010606c41138c73003e00b40d382490caa13ec1c3814284db016c7c1414780f201b402d85e9028e12ac33980851e7e3e2c1db8cdf19160d046688039071e3e445e880bd04de08dc129825d194231dc11681ad042e01cc136866c84df02142f483b70042179c13785668ce712ac0a3807900b6179c67288f3046e094c12e825f04b2328463b8cc3191603140d681871f960e843398f329f97016c2f38f3b9f2e195247bc5610ada08ac47b4cb584e23cec7c14c6f865632d2255c0790bd2179c0c4847911e602c411b825304ba097c12c84ab19023ee465f8c9307660f041db80c5066e31bc7cbc4fb0d0b15e42b044ab91e6096412e8253046e02c423c8189028e01e42f486851e7e0ecc7c883c1076e0cdc7918f7f0af2016c2f3856109f631bc63884ab193531be02d83e31f9631ba7bfc0c5017a2efa637c05b0d26198c1c0838f1f6231ba791c479031201e402d809f0cd2320c05e803307c63c8a342c25904ba094c11b805b190e327463980c50af212ae0d685e70ac213ec0ec86550cc612ac3818a650cda1a1410b826506093c8e1c78faa978f0e3c2a346358bd202141db802104dd185664e8c8705f2033461e8333179a09f61168f7e84df17a40428fdd076505260418222828f05240a39023181d051e0a2814700f2016c13788f3046e094c12f8259022a320408f8c93017a00cc1168fd50115084601080b8829305241088cc304be2f1c65a421185c23c8c645414980ca09bc0a48fb904be01b42f3831f178e11e47e780850172159c13e8f96829309bc23c8149028a051c03c805b0bd20f8c7f588fb022a32fc05e8033010a0ecc1db83b9066e023431b86350e061c5430a863f002208440524fcf997e097c7e74feb80ca01b42f485e702ba321c64080850766097c2b38fdd87da02e27e7cbc7195d09be170826f1f5e3c8e0418f229f17020c12c8227005a17a41db4c5189f61952137c2e107c611e403c805b0bd2179c0ae8c87185e027c04283b3018600cc1dc8fd7046e08f4819415d8bce09643da406d8bce02dc0ae826f018a02f40368c1b176a3e447ee8c509f0b144c1c44c398bce159c28c857d19353036677843318210e762f485e719022fec6458c8d086617e459441e59f222f4208accc3178611e47c5409f99162ef423c903480db09bc06280c300da30c404f8f851869027e13780c3017a2edc7c88c3d00da3fec6178c0d188a14ac2f48c37013e0b8419d8a4718720e741e98a26813f09bc06180bd176e3e4461e806d1ff630bc6068c450a560314618809f02ba3d8461b811505c2310c0cc8bf501b23f3c0f28c2a9f9f016c01b81ab1fd608727e3cc11198a03641708150987730ec30f81650c250c1e2fc83068c8f191c052421b85c214ac10d4fc3981e11e46044fad97fe3eb27b9c5e91ee53ee62f48cbd19863cfc23c8cbe9f5f19a423c8c8a9f5b32041228cc49f57029431e87130c5a01ca7cec3b9076509be03681f104dd086e17b821a98a301b47fd815d188307f462c8c28980314ac1d5484f8bd2179c2fc8479109d2ffe121902a954318f4389862d00b62a7601c838f00e52a667c28cb49227059440445198bce1462326c24305c20034007815107460872137c26f00da07d4648426f80da3104137454780b63f1a137c26f00da001c61b891300da3fec0038f7504de05747b0817b00b6179c622864d014a19046098c2f06661c0c1708a0d140e1a4c2958546922701b41378007064a30da2a3c64d015e016c2f4854b187a3cfc1db8c3b066e0d041c0838f1871150679f8ce484df01b405b85e71226159c003826f06523f82137c91300da179c05b8567000e0ccc1378a991ff63dd40ae85470a8230a47bf8c8c8a8305740368ffb1ec205ec02d85408a8f05740368ffb1ec205ec02d8cc50a833df42f385410a8e2a7a54cc06d1ff62a6464082291f592a6613285e7016e159c0368ffb02ba2a7450389112012078454c4a9d84ca179c05b856700da3fec54e8a0d0a7e32341149016953b01b47fd820f1f39) (ReplayFast.packedGroup 6 0x23c2044c09f00da17a42f3808909860c1a2a0c5e90bce01b425f809f028217b430f8f911e4e13340ba8cc91876336c1c9882a860f17a43bc902119de0f941f08541192d02260a3809f00da17a42f38779011231dc63c85f901a229243d487ab01720b848034089830e01e402d87790606029432186e90d82027c2f485e70c960ddc79f808917960b84523830714912f2e034806d1796322c662c0d119892f2e0c3809f0bf212bc26280d1179519360b2884e8113061c03c805b014a18fc38a869f0cd6194404f85e903623dcc06882e1035a19341d28775029e085c1dc808902c2026c5e9464b8606027c2f485a30b3a179c28d8c970c9613f45228b4b05c217e41368c8a8c9718fc38a866b0ca2061c04f80790c9512ce2fc84b316960df456e464b83620b840d6864b029d33463488ccd8e2a1a7a662c083049a02e21d9c0850765325e2f485e719be33842fc8a4905c209b46424c6f80b6029431e87130c5a01cc0018654976717e45d944b38bf212ca628c187013e01e4006833d02a20b8408a4c498f1e2ffe2f3825f00da335a5e3c5e7046e1ed2550c1410bce05f40c28c3705760c82531c5e91f3129662b685e714c615147e88a5895330a9c532c52b132d292e6178305176d244e04285e9076e0d042f3806d097e0ecc17082f90ef23e4426683e90666244c5258a1f112209944fd4a4b87220e3c66649138bda05040ba8c97177e30c41c789128a33097428c47d78652281a3bcc5e7200118562f386148ed3016c628464b85ee085a31ac1430c95185612e876884df02142f483b7068201b41cd82f9028217b43348c8307ca0e3c6468f9104de2ef40ba8253185e0ccc0b28c7b0652206a04fc147013d153604186410e06198c125806d00b6089401481a703ae0a941538121180d151e0e282ed04d506c632087030cc6323404181b118f20be4181806d00b640dc12681a9044e075c00f8029054a0a9c0908c1089570ed40ae8c84876b0f7408a421b847a091c63241e58bce0964624414b80b631c4642808304b23efa0a3c5e90bce01b4261411582ba321a04fc5e9028e04540a58f3f19be027c0f281dd1986086c192ccef064a09141f2807900b606b427e865483bb079403c818705c207720f2c0bd03c9077667782450bd23cfc66f83e5010a016c052863d0e2618cc0ee8ca11f220c9c5e841dd8bd23cfc6778cdf07ca091402d80a50c821c0c33181f119de091466f806d00b6168c2ce8c770a3606b427e81dd0ef20a9413ac2a7024e303a04fc147022a33bc2f4814b1e7e337c1f2808500f2322c0d88c77049213f404f82751986061c1da409f822a322c0a580c5013e093465043b5876a17a479f854719bd0ed62f48f3f19be0e3c7938cd0829704540a580c520723282182c24d2005052e08a8ce502960c14661432598ee2a640034305828e0454050806d0bce0944637831e84eb01e4036805b0bce020c0d8825718ee089c1908249034e0a940eb86670d861914052821b82fa310a0a5c147022a33bc1f0807900b6061c12580a50c7e1c54328866b04ea3fec645852b05c2086c10e800b029509d60a3811519de0f8403c818700b6092c052863f0e2a19ac63b8275191614ac17081ad043909d608a8c77028e33bc1f08079030e016c12580a50c861ba4343826d194209d42b68149015a0fd41dc82dd0c2a0f84052863f0e2a1a7c29f8545074e003c32a42758496029431e87130ce20c94138426d810609341114115828e01b413684ab04ea0c141da80bd022a096c1088006876b12ac0a3826d04ea0c143c78245010a40840c4807900b617a4052863d0e2618cc1da800719260c9c08a43b584da09d4036824f04210c160c4807905c20c14127820d076a17e47c885e7114e07ac0fa860f19210c16033808500da0c141e5c0bb01710c1612185e91e7e4084036805b0bce029432186e90d0e07c41da85f9060a3c9c31a8a65114e099464b8a23071e326a1dac1f519710c9e1168f9d0ce509d6255826d028e0c9c13a83b5017a04541288a4a876b051c13684ab064e09d404285e9076e0d0419b82372042062403c805b014a190438186931ee2051c3c7805b1f7231ac3eb8cba84eb17a479f820d05f20b84130859d0b46146c2f3854d0bf22974531853d04ea2992193c26d00da0c9c1088a4a864f12ac0a383270bd209b479f83b50796408403c81890f1e091402d80a50c821c0c3318c05014231aa1e5c0a119790ed6136806d042302142f48210864f051c2ce85e904da3cfc2d1851b0956062403c806d0bce0b8419385f914ba298c29e863514c90c9e1da80bd064d0ed663c81ad048617a479f80852042016c052863d0c7e1c4c38a862d0cd6085c2a68ca30f0e08b41a08bd307960ed2108c0d104220eda2a6c205197112ae03685e7095615347fd8c8104b60c8415d8a9da0362fea2a6c14709561e3c13680852042062403c85e90a9a2a7411b8257049a0edc7dc8c6b19260d0427e80c5178e32ea54ec54d04da17a40428f948f1f084c662454d828e3234631824904da02142f483b706823c8a255c26d010a051c810818900f2016c2f484ab046e0edc1a0854d1ff6093c7d78c8318f600e41c780c51f55153613684ab046e1534126878f14973e447bf478f828e16742f4826d1e7e168c28d8085076e0d041d99021031201e402d85e7014a)))) (q (q (ReplayFast.packedGroup 6 0x3fec63f8121190a019c7c2412180023fec64080d90112027c036812113ba0ccc4d141219ff617a42f382b509860e7206cc6150003155c001809f00f2016c2f480010606029431e863f0c821c4c38a87030ce21944335869f0cc6052c06c8121197a31ac3c78f3f197e3ec460084fb06763cac65d4121813e0c0c2ab80790bd20b8452381510016085c1168613024209a463c41218aae01e404f82e102a2034c2f487730bce2924036805b1f063ec4152855302423f1a06cc14b0aae01e402d80010606036465e8c6b190201a41c4808309f6084a06cc14b0aae01e402d80010606029432286c30dd6190c37486c1013e089463c8c7118c6051c0348c77029217e406c84ae844b052c2ab807900b6000418180a50c62020c0a484b3016a13ec342854d070e00b411245538bd2152c2a28553148d1a161c48ce08c63052c00080030112027c2f485e7191a051c3d485f906663c6c61744b38106084a0a5c55700f2016c0008303014a190438186630c7e1c5433586510c7a1c4c316800306ee052c25982e118d630143c744b38b3a168c28d809f00f217a42f38a4714921dd40a8814f148a002c06b81610a96085c5f88787045a01545e98325819a02520a5c0010606155c03c805b029631ac640878f010613f4109c655041b069c112414b813e00042ce85a306ee146c2ab807900b60c0c05286430dd21b042f485e7029631e40a384b318ed052e04f80010b3a168c1bb851b0aae01e402d8303014a190438186630c7a1c4c33880030296020c0a480ad041a15b413889dd044a0a940d381d6841b16742d183770a36027c2f485e7042613f410683248427027c1bb807900b6029431f87150d3e18f4389862d0bd21e1c7938ce7067a084a0a5c3770bd2179c646863109fa29141808b4a8003155c04480790bce0004818814b18d606b43b48684829701e402d80a50c7e1c5433586510006027c2f485e705c229243ba8151029e002c0b08217045a08a4397805b014a190438186630c7a1c4c33885e71f061da417f8fde8003155c000814b197a0794640414b8aae0004001807900b608f405286410e06198c0a5866918c615e403c805b014a18fc38a869f013e179c2b38561015a1da41fa800f11c5155e0c3817d186d000600080892062000c04f807900b617a4052863f0e2a1944335855718d60b843ba8151029e002c0b08217045a08a4397cbbb109a311a2abc6410e06198c02d85e7022b3e5c7d840018006027c03c805b0bd2179c0ae8bc71902061c05280010c7e0e3c38a8c830ca21a7c2bc8f2718a2159c08a80ad04270e941dc83f48007022400180a111f6000e044807900b6324c0c3872f1946092c05286430c8a1ba436186c10dd6000c64d80691926328c1258187013e051c65082130bf231ec257814901b3131405683f70ada155c27d83888007022464981870e5e027c06c8ffb000503660a380d88e5f0224649818702ba000e0018c7a8c7317a47d9455385fa09c210ac19d0db1052e2f3825903ca15ac27d814a841b08545a340d986ee16742d1851b0bd2179c6498c65194632842fc84fd1695000e03c805b011240c4052863f0e2a1944106809f00da17a47fe877302a2034c06c812317f9000603c805b014a190438186630c7e1c54328863d0e2619c4316809f0bce318c6408c6f00e613ec00080030ac205440eb856d05f609c2192c5e90bce2d445a6854b1691084e6498245194506c65ed824118c9022604f806d0bd2179c131808900ce3fec12781b1042630e4192878f01a202e43d585510f4d0c9681088f08427093c1bb82110ef2187a0d8c089049e01b45508089049e3fec0338263013e050403685ed0bd2179c0d8832506420aec61c8213153a034410880b900fe1e9c0ba852b0e5e30f40b28bcc864b06c4044824f1ff6019c131809f00da30e431c890d0aa60c9231cc78f01a208445e580b88aa717a461d43258bd2179c6468c810bf203443d580b8848b17a42f382e10bf229220d8c089049e3fec04f806d0bd2179c0d88321054a1de410982450aa6130c19242458362022403685e7049e0c8415d8ffb013e01e402d8bfb0422091460480a50df6333431f455380f217a42f380d908662c945948553033d06c6044824f1ff6027c03c806d00b618e47d680a50c7e1c5434f8bb30f4601e402d80891ff6093c31c8fad014a019c04f806d0bd206c461dc2e10eea1e925d9cc810f1e084437d8cbe8363027c2f485e7176606c2550c18715412f2e1338cbe921b3fec478c09f00da20ae2f485e709861ea62f48cdf191633bc79f82e1121a33923d1c63f0e2a1a7c0448ffb00da17a42f381dd8986027c03c8cef1916077467286fb867a3002192c3251915180637d8cbe81130224128806d0bce0c7c1958601013e17a43d180d104221de405c8c730426020c3d3852b18c51e8e044809f0ef2084c128806d0bce0c7c19586010bd21e8c6558f3f01a232bc05c80830f4e14ac63f47a38112094403685e7063e0cac300809f0bd2168c2ce83770ef2084c28d84fd0f461e9606880b88f4301b42f38251063e0cac61a464b8f4a0292183c2411f05022604480d1013e01b42f487790f1e0c1c65e80691e7e32fc13380b9049a1bec64042678bd2020c13387a6860f1e3c63585e90b4616741bb84fd0a361e843d18b47148a02e41268c81041e) (q (ReplayFast.packedGroup 6 0x4036800518463de40af80df03c9001604d80890bd202140368f8f043604541cd800100b630a460d8c17169e0f940628a63068230841c78c6f000a00240ec41158bd23cfc000806d00b6179c7c58a6300560d044838c211836308c60b8c1900720e3c06280730c5a1c4c32f8114811302240a18ffb042e17a4040806d02be037c7bc83270112050c7fd82170bd20204036815f01be3de400081fd1ff607720a1c09b0112050c181820d0bd20204036815f01be3de419380890606026c0a1820d1f3617a4040806d02be037c7bc826904250836000806d1852085c60d8c251846305c03e83e104ea0314041800100b6029432087030cc608445f982a7041a075a108c001042203745eb81371825084603680690245050e04481431ff6085c2f4808100da057c06f8f79000207f419381dd829a084429581dc842304b45ef414d829a30420a3cc9d18f614ac6514143864a17a403685e709860224181809b028602047bc85e900da057c06f826f0112026c18181431ef2169c2ce82c31f36050c7bc800306ee187c02d8211028e089403d863482870ddc30f80011852309460b81430302304a0a1c4fd00fa000460d80c500b619540d48c1503fe3072044c615064a01b42f485e70986026c0a1808901023de403685e902be037c137809b028602240408f7900da000c2f4815f003a037c1ce82590056086c13381e5070e0c9c0d6807b0ed20f7c607812d17dd0e762f3856b0a1a0796603812d17d5022610d800100da17a42f38c25182e130c0008c2303ca30640d6807d1836031402d85e70112309c2a1876911ed050e30a81431ef20c9404d80030bd20204036815f01be23cc12c8211064f30240968bec864b000403682758bd2179c136c4c30111084619e83dd00fa086c2f4808100da057c06f8f7900b6029431f86410e2a1c0c3088663042209b4137cbf9025a2f72136c5e9010201b40af80df01a63de402d81ad002200d45ea82a71f0508462f4808100da057c06f8f7904cd050e0008c250c2a026c0008c1b00da17a42f384c30002305c4798259183206b41ee807d047a031402d85e701123cea04fd0311eea31ea04dc00103fa01b42f487790136307c3c7808102be00ac04f852b1fc5027e04d809f049a320204dc77900da026c7fd824f0242084204dc00100da17a40a1809b010a3cfc0a5c3b7184600ac0af409b82861de403685e90b4e16742f3814b1ef2048416184c3049a3de400081fd0bce08941348669013631cc60485f9054e266c107888c84d317a4040806d02be037c7bc800103fa14ac133cbdf025a2fea112c5e9010201b40af80df1ef2084a0a5c26d042d050e03685e90bce130c2ce87790b460ddc28d8303000201b402d85e90bce02240a1839b010a0edc01583370682241c6108c29184e2d3c1c783e50bf20e043dd86930e06190405280bd1f222ed20a1c59d0ef2168c1bb851b060600040fe806d0b4e179c30f82251ef20484161824d028e01ec133852b0286339460485f90295099e2f4808100da057c0698f79000202246088c0d18f20a9c0cf80c3188908962ce85a306ee146c000806d0bce30a460b8c27042e03442fc84fd010609343dc80b8824317b42f48120842f00046204211800207f40368c29042231620a5c4331671051e2ce85a306ee146c645814b028d084e60881dd825a2fc20a6c52b17f5052e64684fd18c5051e2f38c8d18c62fec2fc82a713dd048604086a102be007406f80b9019605e206cc8f50c59027e000806d0bd2307c64080811f1a057a044c18b031e303c7bc8c268003000406180c51862022400080c30f41022600080c5018630c406c809f000202f404485e902422f0c3c78f910c0104862f4806d000202ec04f80d905c21dd43b980b904e622641778a0081b300040628fb7000202f40618a4a81131de40008003818a3eda000c0890002000c050400f80b632d2001c8fb00030004044809f0bd2179c001800f001a03641708a47149215441998c45023f0ca450040d98002003c81085e91f821e3c6618f3f07ca1502007c615000201b42f485e7001e047c2618cc2801f01b448b80d90bd2027c00182e10ee6003c0368c77024209d44c8412185c2027c2f485a70b3a0af41658a010652310a06cc00305c2027c2f485e7149200042568a36801f02246498003000201b4007863907be3eea06bc9dd1345003e000808907ba0f8c64e89131941000e000806d0006408400783e507c2245c04dc5e90c91003e03685e90bce33bc25f84cd188a04f4676400d9f6a328a001c00100063204006866907be051c645400d84de0ed2001cf8b03ca12aa000c08900020284000808917fd00060018089013e01e4036805b0bd2155c0008ffb1eea029431f87150ca219ac34f80d90242077406b878f197a3cfc65f82670a5630041d4800d001e0ee40a6821902c208b45e180cd0135035e7ba855700f217a4170877502a2053c00580d702c2085c11682290296091441541dd824203642ab807900b6000c04480011ff63dd4052863f0e2a1a7c31e87130c66027c2f481dd0f1e1bec65f80851f220c9c5e141dd824203642ab807900b6000c04480011ff63dd4052863f0e2a1a7c3358651013e01b42f485e705c21dd40a8814f0016035c0b08217045a08a40a5824503b9052e5f88bd318c2014c19241218002) (ReplayFast.packedGroup 6 0x169c2ce82c300fa05040fe821b01ae0e841d1839f029a062c02080b7013630c46168c2b054e0f9c81386670d86191430d80a50182407406a81428137062c10d8f790096026c0b681688137026c0a4815f0652183c7be415f977e312c63d8231007a0222020cf790096086c0a680810bd2057c06980df030a30b46158bd9054e06a402081d700223fa433341858bd202040af80df0316086c7bc804b02d305a406383291efa3e6c0958bb904522f7a0b4c12b17c505367bc8bf517fa2fdc0c080c706523df41148f9b17f5051e0008b9506663e6c0a3414b9ff601843c58c070a3205320a3cf7900022e345bb8b7d0652051c0958b72828f00045c48b8d02da2dbc11682db111d050e0208010824300ac00b8372814700045c8400d8006081c006409d9f5232e2025c05d00be2fe2006c14103fa00045d08779175a14ac7cd8b8880070004001800d16f207cc60e400d801a3f84001400d801a0ccc0018ffb0bce012c64e8c3d190e0ca41708a0d140e1854673853f0a96282428f8a048137031c05f8bbe8097000c006833303ee3fec0008b8d0c2a050a006c0030002026c00180010096027400181ef00022eb42c280011ff62e24170852b14be29640f681e10662003204dc1ef1729012e0f78ba08007000c60e800104122de2007c04b1e51000e00180011fb500361708120800b08d40608f7c8007003c00185a70b3a0ccc0b480af016e00146398c9d187a0ca40c28ce503320b0c60482a713120b847f3400582d202dc0578003001e00140cc82230b4e16741618333043600340518c2d185e31145fa82a70135028e06b818700f20ca406389110742053402e80a50c861ba434381470a56028c6314147830e31e464682a7207500360a38ffd1e5900160018333001e00146328c31001a328c650805f029505a60018333001e086c0c3800102d22e846398c9d19ce30f402f8329030a339408f8c9d187a031c03c85ed0bd2179c5e6817502ca208c40f84bf0aa2131432b418580022e840318ce70bda17a42f385f9152228340a288231f9a3d9c0ba41698006003c2f485e7030a130c00240a3854e0b744c4400580060ccc0078005023e00042f485e7175a2df462a8ba9065217e45484005866617b42f38175000a0ca40d181a100be1e342fc8c76800b17b40ba80a30666169c2ce8c45188611e4427800501ae05a4161804701ba0b1c08541a3865206841f0814b17a2059416e8806834317a46778bd308f2059440e40a380022eb45be80a31751061619985e90bce3194618800d1946017c0a58fbc82bb017c0ec414b8436061c03c85e90bce11e42fc8a910346068425780a51fca1b020a1c001175a2e245be852b05c21f5a007c15d001e179c05b87b4801f000c0078c8705c232742f485e7066630f419484c30bd228042f38a0d207a3392007c5e90bce130c00741158c860292007c0030666003c08a811f808a3ca203ac06300e904562f68175022a0b8408f814308f2310c13e8bd0828717a45008899065208b45db411f8bd230c45df8ca102ca11e440741158bd231ec5de8c2f1916059419484791039003e00085e917122e345be8c5505c2047a002c5a70b3a0af419780d68007001405780b700061de41118c408007000c00780011742080c657400f813a0c0c2f685a70b3a0454161800f201a0c140ba820700f200042f48b8516ee2eb45be8b8116de017c15383e1007a059405f87ff1fae0e7c3fc400f8b4e167408a82c3013a003a090c52b1e59045604e80050332081c00085ed175a31545d48b7d048a2e241828175014719345b7409d863a0012001c0010005003e103800e81370b84532400f80022e24170800e800b0014041824d044e007c3d240899faa023a007c001170a2ddc54c8bac800b00143bc800f188101b613980b8801f081c00085e9172a2e845d682e10a56291c48b8c54800b00045c4820318fd000e1038b948003179c03680050006000412d83210576003c0908184801f00040a58004800301b42f48001010a3e3c08a8001828602240028001182e306c7c0800100060274051800500da179c10b8c1904be0c7c1908323054a003c2b6856680070014001809b02971854003409b8006077403680050136000e001808500da17a47c78003022b02240028001182e306c11d81150141000e002800300da179c12d832105620c7c0a5833503bb01b4002825b0241052e002800300da026e2f3825b06420ac40008c1c800700142d3859d0136052c7bc800303633fd47cf832b0581052e06180011825026e002806d0bd2169c2ce85e7013608dc18f8321029602047bc815f058200a4195822703622a720a5c00500da179c11b831f0002305c11d8fd91835026e04d814380da316a04dc089000a0be40008c25182e026c1f08c4881370004612807d000a01b402d85e7014a3e04320821718321c0c12f86631f0e0c82044c005000201b42d3859d0bce094418f832106561aac1604005800a00043bf8c1f0bd20204036815f01be2f92002c09b000201b42f485e7011200140338ffb013e185413685e91e7e0214000806d029617a4042806d02863e3c000806d00b617a42f38c1b17e63d8461480c507ca029432087030d26298c19b834118420e3c1bf84330986309a0a1c06d14c600ac09140058bd2000403685e704da17a40448f3f010a))) (q (q (ReplayFast.packedGroup 6 0x1e8438e87a90ed21d1c04087a70e560514713811d0e851e9e03f808102ee041c3d347a989361e8e175872a8f431e843d182d10f4f0b9c399478780fe02040ba8171092203bc3c387468f471cec3d0c2e905a20bcc3ae478f860218823c6c085010212d4112478b9c720a9c749478787fa104a3b4c085010212343b4477f9bc2368c0b28de28ef7172c7ad477987f6111c20947738b96047422380f5086e3d4c209476d85d21d422a1c07f00460054040854302e11da620282228e9717cc0ba45078a0e16ba397c4d709d51c462e08710836b06d415547118556177c0dac1b50e211c8e03f8081092e05d238ec023015e04a22b9c2630ae51876230876c837318741bf41b7836e06e42d743ab87ba0cf41c18cd107550ec603e83df0761063e123818f1f911c6e06080c719e91c6602680ca8e2f064c0ab45fd8b8617f238ac2ef12011c4e38c87048e1729d417788cc8e0713bc380cf210bb91bfe26b84ec8dfb29fc17788dc8df715c437cc6250e191bde49382ed13511bb611d823f1c151bae23c83a48dd3014c08846e58a560e9a36fc08304ae02e2075c0eb11f109ae27085d70b5d035e11c826b01ae3fca36ec19101ca04a236dc5d105920792065c0cb01311b5e107853f1d851b4e1808f6a8da3094419046cb928a0bcc453462b8c5617f2364c6c905ca0bac17487ca8d931b2440382ef0f911b2617882f7111d1b1626a84ea8d870c9436646c18e3a135436784ea8d7f0e8c39146b7892e1342359c4930419044e06f8156821f044c00b810e8d5f0be419846ab880a0832353c4690d391a9619a863106611a86274837587ce1b8a1b6c36d00360dd234fc0cd0131085e2d582168d3b123420282448d37158c36784e90b16104234cc1cd03dd0d9e1b382168d2b16dc2fa46938dc21a36378856e8d1709ec19a46898e0e177a343c40504351a162ae865c8cff041c13e4673839a07a2335c3c50be919a603e807b0a61199e3a582e90ef5198e16881ee8cbf1c242ef465d87de02e2298c4d70a61002602f86951f8a3e4c7e4800902b9196e24e8f510172140603f8174842b0854280430985c20c2232cc0d900e5195e24b81788cab194476a83931d9d19461c783911da115f6129857d0ac91936075815682b7055c0ad80ed0435192e0cb81228a2f133c2fa45158a2a145c2d746498b6a17d2322c49b0be915360b2854c8c87094413f46418baa09a21a5c34b069216ba31fc07b048623b231ec28b03d118e60cd83188c6b14d42fa463184a2066c3d2462d821a044c07081e88c3f0ce41bf461b868a0dca30ac0dd0245182e302860a8a9b08c42a64613893209120b7c57f0be9025e066816f07aa025a308c33f1e6d183e01683708c1b16c42fa460b84be15a22f2c5e5063118261598607832e049a300c4990be9012602480748bcb097c13445a387ae02622c8c02901ce07cc0e845578d6e11ea2a9c0cd07a602622a8c33f06e5153601e81ab01163d3410c4345868a0d0c2d745438222150624d81748a3308ec27cc0c1007a08d4259c0771f4d001603b8004811301dc04444ab80be1952253c05f0c95122605f8fd6890f011c03a448580f63fe2241c3df1e9110ae03b86728853000462a407380b601ca0ebc05f03ad023e03b808e843301ec10c415180f205421c0c0610701022e03b808a874f01f41d3437f80c20dfa1c1c0610705053e03c814e83b7017c0ed43a580fa0e92046c0770119087603d821c875701f41d544278e161bf2212c70b0db5108e38586b287cf1c2c36843b78e2e1a9a1dac7030cb90ec63898c5e87531c4c34e43a38d961b221cec6cb0d7d0e2e36586ae87131b2c34d43878dee1b921c2c6f70db90dde37b869886571bdc36942a18e360a82193c71b0dbd0c9638d86d6863b1a2437643078d121b12182c6890d190c0e36186ea85bb1ba436042db8dd21962008c71500210b0e38a868a857f1c5432d42bb8e021642151c6ff0b210a8637c859080231844008429f80be0c1a10fcf77043d0a762f3867e813301fc04c427d8b6e0a8213ac0850761078e03381e28443020c110426f8bce1832136c5e70c1109a62f3860684cf179c30542458b6a1092113c5e9090908962f48486844717a4244421b8bd2120a094c0650251025e03f8096812b01fc04a412380ca048a10bc5b309f1084e2da842a842316d4213420d8b6a108a101c5b5085107ce2db829e83df16dc15141e98b6e0a720f2c5b10bc90566040815882af02040ab41dd80d20e22006c39b001907661a38f36836300045d441a380022e920d0c0011741062e0008b9c830b00045c6416d80022e120b4c00116f9057e0008b76829b00045b9414b80022e520a3c0dd024b0194092412780ca049a0a1c23d018e0ca413540d79f4619aa06ac01d00560e1a052c4a9094e0e14184409f80d20e2a04dc5e308e5012e7ff8666801b000c2d3859d001a3de40d840418d121a92006c2070146080c006800304a2179c195831f033600042f48c55151e0b94523400d80063e041018001171214ac3bc8bac8007012c657804b194a000c006804b014601f40a085a70b3a3de415f81fd065e035c1d080411ff607a404f809b013e324461a818b00ba031c1948c4f1ef9026e03e8f7917ea2ff40a6832902950106001804b001a028c10080408097000c0068209028d01061998f790096) (ReplayFast.packedGroup 6 0x244469481331a7d24460328063071a349c69e817f040a35bc0638f2f00c6019c6ad823b1a9a0ee405a8059003e1eb41eb8d8b044234041ee8911007a0222523c06900c62e8c5cd838d172d2916488808893bb010418184bf11c6245c1e888fb1e5d245e0598916801b018c00681848473019c031823b04723552488c22d046a352247dc021002616d42d9837291c701a40318d9f1b2e0e346c788e311eb008400983cf08420dba471c06300d2365c6cf838d1b1e06c45d3881f81521e4e0b785f507a20fd225fc0410606018c25f84cd099e35fc6a280630f2608146ba479380ca018c697817f018e018c0d88ba701521bb403181b1174e1e4c6c785f50772018c0338d61047601a46cb80b500b2007c3d683d71b3a088468383dd1ad600fc3d7c22d01111e4e20f89a3083e1e4a0d0c01d002616dc0d046498d2a00740098649022106862da8110801b019c031802114c600340d047978bc611c225fc0410f2e12fa3d6c0a90afe0f141fa4797871e01a403284cd1cd204c474844bf80820c0c0008021003a004c25f841f06e60dbc08685b30f2b14dc79244bf80ca133473281311d15010625f80410f2a1ebc28f88e28f2b0df43cd44bf8082203c3d880a900d2244425f879708b623d477e835b13ba1eb225fc303103e10742da8041097e1e543d6853311c51e5605483f7101e10fc3d884bf0a3e1ebc2de84d50bb61c1c367874f0c6a1e5240fc911016602a4034881f1e160fcc24c88fb04192446010801312220dcc05489dd8a460fda488c6c7079e02a41fb84bf0b6a05ba40fc041101e119c3d846c781520fca181c06300d20c0c6898e2500ca37bc36384cd026a388a376c16f07e91b1e02083030152203c3d883f707e6148c28f87ad0f5e1b1c227879a8d8f203c3d885bd0bb61c3438283770d620e541a9835b0f2e126410183f91eca1e6a181c6c7071e1bb4124c30300c6053412446ed8d8e0e443768065099a37c40988e008ddb019440f8df28d8f018c68c86c7101e1e442398d168d8f018c0328d091a1604cc2668d16897b0a843824041816602a4034806700ca018c02c84c50d8e203c48889dd1a26342468c8d1707ee0fcc1dc8d0b02fe11ac25e849908ee101410183c107a63454678807d07ba0cf41d280bf0b0a1ea40208d0d0dda191a4eec4c513b92446262891093bb02a41fb84bf01520fcc3d389dc941b10740b74a01846a02224eec9a30c0316d430049a3803a004c088810d121b16dc79247b7847601643d98f93022e075a363c90d13460e4436388e31346203c28f87b706fa1e7a4d1c46300d23a3c0348065133704c473349918f4e17d2363c6c70bc10c0e01080130b6a16cc1b98be6849302a41f983f70f522644710824913363872124c0671c1213f412483e501520fcc1dc83f70ada02d400f833d060614ac1108e0c93370f0c0b74991879e05ba488c80f1221251672a81311cf5244e03480651c6a04b46ff491188c211243cf490d901e11ca47dc405097923de0d487f891eb203c23548f381660074792815891e312342fa44bf8166018c2f385e9097e06c2476c021002614d42798370909b14d413a457b849208ec6c0857b1ad91e7626a84e88e8b0194031884c8233149c3ce41178232045c3a247938042004c27983728f231e4c3cd84630f211e4e22684510f25238e05483f691bb35f40998d24909b20ac4268d0f00ca018c427c12b1a492136032882b1077018c69d482b905604c409b8dea905737ec0968e30904710742fa47a781521e9a40fc12d0262380a300c5350c012076034806500c6395c6bd81311cf9085e10b81e8901f02a429383f68f5302a43d447f9847612aa3ebc5a90b5a06ea3e5c19102451eee0d486a3849205722aac5d504d911fe23f88f886070e9c2aa83030d451ee602e818d0f650d3e1a785ae8f6b02a4053834100aa00ba3d1c05506e11e860ba86570f13037c47c4783869e09d235ec3870d791dfe18782cb85960cc23bec77d01e603e441d477d8fce03d44b147778042004c1f483708eeb1c1c36784e88ab7156c3b8c5d304d11dbe1ad875f89ae13a23aac5d5061e099a3a7c35909d11d361ad869a8e8f17cc3a1c17502e6013404c46a189ae1a84296473f851e040413e472d81de07ba395c573065d1c767718d81071e3ba230ecd591d520e3c75543e787ce1bca2b5c72b0ad61e143af85c10bba1cec17b872d0e461ddc38783a30c3a1cfc38e87708e7f1c8c26487768ad71cac2b58527014e0fda39ac54b1cb91c7624f84a10f561dd22b5c75f0e3a01fc011801501021c8c39687710ad611a43b7810d0ea915ae3d087710ebe1c7405881e50b9e17343be856b0f121e0c2a5811d1cb91cae3d0871d0e6a1e8c391874705d21d0c39581e50e9a1d3a395c72b00fe008c00a808108d2043439f875581ea04743bf474d816202bc2e785cd0e9a15ac19087550a960c0476e476d81ea1de23a3c7470ed91e8e3a387a30ed90a762e9829c8f570214040849104491e8e3d180af0f6a17343dc84bd0f5609a23dcc07f010212440ba47b58f4202c4057832106611eae05387a98af20fda3d3c57f07ed1e8e17487a28e6b0ba439a474785d21d1a3c6c53b04dd1e1e15d874987161042299c5330be91d1e39a87470e7e1d243d1476989161e323a4c5c10e461d2422b85df0e0e158c3c347478e6a)) (q (ReplayFast.packedGroup 6 0x59438b8d3082db018c0348d7b00ca349421983e3016a1a5c1838383096213ec27e85f702da3602006c00b00020534181804100fa133c006806900c636241b78d03007e02fc0c5818302de07e42fa436f80c601a40c58249847217d20fcc0b5015201a40318059003e0fd41dc83c50442364c6b383df0482022411682311ae207e46a7423987ae2772006c3030082053400084cf0472067c005807d030602d40548063003e05bc0ff820507ea0f5c110806f001a10cc67e8cfb19ee08a43a041a18476068211cc041033e000403e85f4833f127c059806500c6008400e85e902be298c483843308521e6203ec063003a004c2db85b502222dc2006c3030bc602fc03b8303029a00040058041030601bc1f18063001a07fc1028d4d1ade06a401e87f906f21eda006c04106060534000800b03fe02fc03b818300de10cc1f180b500c6007c102819f1a1a2e2c0068d4b00fa06a42fa807109f6088425581a18482358a0cfc339017e01dc1f18183098a02d403180590476191c34b8307070612c427d84fd0bee1d0411a8d5302db15e42b44071815217ac2f785f302de0fd429b852880df02a4032806300b2057c5ba8d2719e600fc05f84cf02de0fd40ff82050772347c1bd8d22801700040a68303008201a4033806500c635746ac8d211ab60f8c0c684cf1a6e018c0338b8302da02d40548059003e17d40b783f503fe08141dc83d71a8e355c1108cf90086031c11c8a00800301a403380650016000472481311ce50006005830300de01c4267800100d2067c5f485f4833f00043244071801600041818071033e01a42178dfe833f002c0348e7c80e301bc005830300d2019403881311bdd01c605483f300020684038407d803a004c20e810d092e11d2037c00b00fa01bc0d681a9016a01a400f81ff04423a5a03ec00b103901be18185e300de00e4005843f008202d4054806900ca007c0ff82050afe1eb41fa83b90a6e0f5c110852900fa13ec0cf8e511cee3ae4769818d018609041ef84aa833f01a403280c5047605743308f931ef6067c720808f1b91067e3dc813107be3a32047c235011d01f639487250bc21c1c37086690e4d01c641189a280df053400580691491002e0a68065071e25141c7814d00ca067c124836f092a01c4037838f0002053402081a1097e17d41c7814d0262019c7388041086606341f187ad1d0e01f419e8205001639d225fc3b900ce019402c8e471c66060c32483d71b8e07fc1028e3f06f6393a20dc23b091109261c78001029a0c0c20d8249085f02a41fb81a10bc6283423a436f860605341c7836f085e178c238841d0342000405486ec885f0e3c0a6841b80ca25121b7c065033f37b40988dfc829b004c010819f06e213cc181806306de107c0a6841b097d067e2178303033e107c3cb41d580ca018c0c1818d1a39067e02084c7060610bc0cf843306a610fc2f181d507320ddc38685e10f3d07562178041098e067c0ea83d30ca304c46d341d58772067c0c6820503fe075405e80330262019c02c8df706f637d20eac1311bf1067e1dc806507a6368c6f18183033e08146f4419f80ca018c68480bd0066019c6f3805906f607fc6f2400b8476031402c8fc900de3f143db8383001607540cf44cb8a8a13fa263c3030996133c03480630316131a265c06300d2062c05483f3079e131a217c8fb085e1e4c03180a30be9131e3c984bf91f617d2217c3030042004c20d83cf06dd10b62168d7b07263b7a216c391071a35e2181c30300420074009842d092a125c249836f097e043421744bf803a004c086806900c612fc68983931c3512fe1c8838d1a2110b618180a907e60f3c2168791085f01a40318d171c460e3c70f442d860617b42f980a907e612644d14303860601042178001015201a41fb8791085a33640b7442d8f2202a41fb8001071e1ebc0b74303808212fc2638303085a0462181c06900ca018c18144c780c62e8c0d18990897f0104217c49f09a1046605483f70f3615b423081190f3d0c0e6948d3f085e131c3cd40418606010425f88e30eee0e3c1c884cb0ca20e3c1c884cb0f5e000440f82051dc1132e48b84cb1e0919464718777097e1942476c1ad095519461c783910ca21ebe47d8cca8ca30e441c78001016a02a4033806500b2007c2fa87931cc63ad4328816f0f5a031411d8e8907ea3c0c0bf83b907ae0f741108ddd0f5e3b1a3dec2410f791dde47184bf00ca01a43bb8e6702623a3a3c9c0a907a223b41fa477791c60e4c0208303097e1e4c47a8777099600040348cc702dd1dde291877691eb238c1c9806911ea2926742806900ca04c472f47af80661eba47ac0a907ea010418184bf11c61e4c265800111f60f442fa4793800202a40348f0b19ba0e4c77f88f50f25291e3898594922f00840098421122312541b748e3897e019403188e31a4a35f40998d3a91c7010418184bf11c6244405483f5148e245c47d80a907ea23b47974a478996245c523816e948b0e346b849dd80261a7a488c041060612fc471891700ca018c4ee81ff148e24446968d431aa236340bf8043040a35cc0638a451e5d0dee11d81a9046a0224047837b0c6e185c0ae4a4580ce018c6af823b00d236541dc80b500b2007c3d683d71b36088468283dd148924461818041097e238c4ee8a4703fe245c034806500c6) (ReplayFast.packedGroup 6 0x1a32489cf411d3d24461698330920f0b5c19a490390a61b1247dc35d06b62a9a47bc68504d123d629e822a91e70fac05c48eb89360912471c08702f120ee23388c280b3138402c482386c6080a410c53f0455207e29d8268895716ec255465f8bfe197c38f481d838e072c017480f875218ca117c1cb04f908ae11586f10d9e1b84397822f0f6d201e17988828fc3176c790872e88271b3c2b1872f0fc2104a3fcc2ef1111155e2ab86cc8127024c0ea438987121b523f0c0ef0f9706f413e437583d60b02119c1bd03d108ae26b8571045608cc1ba87b68f730d4c27647b789ae14ba3d8c2ef11c91af635e852c8f5f0bbc481471d86ba1c723d6c04d02211ea6231844d15611e9e22e844715891e8654482ef11cd1e7e29d849f069d1bbe1328570864b0c94377479b86ae3d12219c53f0add10a629f8620804300844ac897d08aa25a2010c021085211844a8402192ae116c4b0401f803e10cc23280211609007e00f879f0f35007e00f8afc8f3f111422d8ac48f372b842218b2c8f3316ec2e085bd13dd1e5e26e853d0a5d1e4e2e085bf12411e463c8897b094225da3c8c4a5094625b23bcc46508a625ba3bbc44d11d51dd62298467158905de040807f02ed1dce2e085bf13411d6e24d847304191d261a8802e8a6716cc29947458df616523a0c5450add1ce61be83088d77108c35d468f89461a3a398c4a909462cb2394c2f311611c9e2548b2a89c73c842ed41bb83be138c0dd4725818e23da380c7010ebd1c7638b875e8e370d6c3b787178e921b52320c641129117ee2a585c30bf51c4e1ae869a8d471a8c36a46d386fa113c2ef870d070a13fa363c4dd0a9612221dac5d705810d3e2e68268869b0d341a741c5876a0712351c38b082d1a665aa844116611a5e1ae8f4289673fbc259459185d61f8a2c2c5910b091a3e2528b2288231a3c208465f8b76197a1bdc0c106f51a3e17682e713f51926015801b02211906172893c8c7f12a44b7400b89ba16f400545fd87161b522e3c5d30a35168e25288428b230bd417688208b0b1fb4178894c8af71c1c2ee45698e0e1782265c5c30a8a17ea263c53f0a962ba225fc53f0a962c4225ec0f5173112ce7f8894a896314f458a44ab8e26177a244c37d09fd12161ad8f44890714fc477442f8a8a17f21bac37509d5106e217841a88ff1734133443388aa115c2208ace885f0bb417a82e7100d10ae2dd85c11255106e20d82f105ca1f7a214c45508ae256220dc7e105d624b2208c94705ca24ba1eac4970f410e0e2e386d286f3061c31f436f81ba164218fc0c109650c262e184ca831f017c0c7430784860c22181c0cf090d02a62df80a8811f00f4047424987f61dca11cc243090907e607287ca8363031438d419f85a21a62059c0cd0b4501a605e842a80c702cc0318069031617a42f3819f098606c2037c19500dd06861d98275080a0d04101415f84b202e20a6c0ed05ce0bcc39c411981f21de2076c73105d21d6a05ac30f0aa902a622283fb0871026e249824480e301c4575853d15dd01c62a2853f15cd01be076847e80cf122c032c405044d0166271802e80770c7c3208318806b03943474021888e113400fc453161500362de84d50eea1772005c4bd0bb9002627e86a28003007c004800d000201940058391002704dc71b400b80ca018c0af8b751a5a0e3469387930026002c08c401f80ca018c004800d00de007c68e80a907e60e3c01d8065079e38ca00fc06f001201c40068001003e00d41c7814d0d8e026c01083b9029a0194031815f00ce01642f9848f11e60f3c1e18e471b8e38a4730820500ee0f7420d8e4e81371b1c1ea803b871e0534010c06500c6057c4c8401f80de02a41f9800100120194031802119e600ec03b80671a422dd4037815f00e2003405a8059003e0ee43d3809b091e0f0c4798d2b1a360f7424482050442068204dc06300ca2dd404d41d5893a05e2010c00900de018c0328b7502be02a4010406f80120034000806f071e0534267806500c6057c2fa8793026e38ca0a6c06511f6300a037c06500c600240af8071001a2dd428b84cd00ca018c69781d51a3a019c6908793047201ba04dc15f0be901f624c8202801300040968001001a01c403e812b0136178c23885b50926178c0a6806700c613346a282051a6e002469c418d8a6e16cc0b6c4951e7105a61fe8410829b018c0b440bf8b3a17d204bc5b108d500861f9802107ed01f6000812d000204bc03180010256350a038c00101de1d12009c0130be90036000800d00e203bc4894071801a04dc000402187aa05ba009c0210026124c4884041892a18d2006c00100c601a40328d29025634fa005c449089e203c3d840018606002c04d800b01520fdc000814d008201a4033806500c6016400980a3171e343c6bd8d591a4a35e41f1818d08660ce43d485850e3a35b427e83830d2e05b467f809702dd002e0008303008201a4031800b001a02fc69f806300e2081469c40718bc6067c267807d001317d411d806300ca34740ea83e300b208e403887ad0e3613ec6a08009090505b603b823b0182191a05fc00d000220ea006c00b098a00040a68303008201a40318183001a028c5c78d7b1af20f8c19c84cf02da02fc1248cfe817f18ec054806300b2007403b80bf007e191c2bd824707ea35dc1dc808d02c2))))) (q (q (q (ReplayFast.packedGroup 6 0x5da3aec2c71ec5150603f80810a811cee24b8f388e671cec39982e90eb91cee17382f30e7525ee4c882ef12f51af61cf86bd08f5036601980d916e904b60968e10815f02c4057856b06312ece016802b05291ee61fc858b0f722df25d6c4e30ebd2e3628d8528953b2a7407c8b8c97530f1c5d3c0cd07e92e3622f8b8c953b16c42da8a9d1609214e42984e8974b081c19a4ba183522e7611d815c973317c40cd84d0972b2e546638ca7072208245cb4b95871a0e4c654820917352e462d885b5003d1a662db85b10b6a00842d98b0103821a6458645518b6616d42a84b8d8b6216dc22e8958971314f42b746458b6a19125c2c31702451a6e34d86888c1f006430748f191622a5c1078a0480bb016c02e80611a5113e6194823d09f103262da85e911e1011602280c88aaf0ff426b835d09d20e7c2ab46758ede116c271454780aa083215fc6610c2e0afc33a85469703037c071822696fb126c1014b79858e18f25bbc5450b863d2a548c59f15212a6e54d8a050602269a5bac0bd00e5191e5a582668b1f163c21c45758c8e15d25b9c1a505b619da46ec8dd027a04c472c46b596e604f435a4b739aa204cc68f4b518066022a531c205066510d621a8d33026238b24edcd1b1c5a0e4471549c981a20fd221ac13d0266346a1f7c3ef086926a62e085bf1365266e05583f48ff3005c3fc492790e6224e17388a28fff066409340d7835608a406b47f980560dc21a2c02d00560a541a2463b9d560a9c76c4305860a18ea3b3c04702211d96093812501561d8e00b80748ec3122c25a82268233158c08c472185ce224a32fc44b0cbd1b060838f6284d716dc135442f8a8a1b021f3c56f07ce13a214ec42f053a1c82256c4ad02291d161c28720853b151414e4571885e15642b8472b839a1ae22acc2f90ab11b0636286c10d9e0be4378872a8d831b0421746f9858a3d8a35cc2c50c791a4e29f8a630666098c3a2452d8d2614b2032c48d00c91ad60988e428d573abc1538eda8ae718942b946478df217722fbc28105411566131832e897b06dc1104307830e0c1a1b3c53706cd023e060808e82ab12440aa4437891a1aaa1bdc06106f5045e02e8116872f1734134825f08fd046e3fc83970b9a046c4e183eb0ece1d8c5a5847f099a3d621cbc11b1386275c1f489f107d61d9c3b189f31e2e1c34312857504c60e5c21acb4b06650e5e4f989d71e2e1c343128b50863b16d4132c4711961046e13285790235099608d89d707720fd405682650ac90a76312856e84cb27c429d82650a4227ca132c56f0df23c5a08dc11b0ece1d8c1f7829d099a0994137429d93ae149c4f985bf053a12e4268848b0926125c4ed89c9097a1ffa14ec9bb13ae114429389f30b7e049c18e826f053a127c25a89ed03ba276c1be83ff1d1e399c21a81310d6a0ddc1cb431d87de1d9c3b1826596961fe208dc11b069e12e409384cd13ae0ee44dd845104ca13ec4eb89bb07ea07741be80cf1d1e266c6ca42658a4227b208dc9f113ae0ee42fb87650ec227cc2df84530bb61c1c38687050d721894358856f0aea08fc1328269093e12d44ed83ff086a10dc23d83dd0236249c2ac831d0c8e02ec1fa49278d623d944dd42658ba627b42d089f113e6275c2df84530bb61c34312857506ee26ec787835913ca249c4d482651111249e78e899705ce249a5b7c5d30abe09b25aac0d1066915f62be826e96a326a44f88f1111112d3e14781f28ff31fe44d44b4d86622d2e189831101712d2670b8d7d025a39625a3c4a31eb92d0e05b85668a0302042804b3980fe02141ed40c98192026254ec46715610dae1b58a9c9547101420488f88dd305e40ba80df0dd12a8602a81108e631cc45508b4294cf299c55148fd82f205d407e8b3884d70a2c135484f85ca217a3bbc77711f920ae4158d3b109e343a59cc081005d2cae5958ebb1baa08c474d4b2b965608a411a8dd29657373c1168e98941b0bfc17e887882ab05545064a6385f218820b5c19311f1018e031817502f2020453180df02d601540018341005d226e17982e7113521de17482e710ed004e0098e011a2e04c46f840139652004c6964b29825604b46a14a63805a00a430c8a6300052c9e160864b05792c5658a891894cf299c17d89f894cb054c11341b58b7606d47af49ad94ca26b2592c2fd13151dd62328774964703a42d74b1596d2083c5334b1181fa00ba585c28d051e00ba54ec36515390a4e14882928aa701442a94b01919a23f422a88de85270a4c0174aeb88be119455a4a9d820e2a72574cd7f1cb604c474049ad94160c044d64aa1894a2c9a54ec73f04fa0a340174a99820e07ba548c5ad05791ea617e82ff131d116622c87a8951f27f4180899e94cb0bfc17e899894bf125c30640e181c2038c2d74a59893605e2525c4910435292606f8174941b10341134a01892e17d24eeca0108ba2772500cb0708a22b024bdc45f12f527762238ad09347102c13a496f92de11742238ace9323117c22988d692fb25f422d8445159525f655d844f160125ee535844f14f125be5828451157d1aee2e583ff073e12a448b86bb08f525b64d4811d151125a626b874e827f0e3c09f494d89ae14b248bc4a9122d252e168868a9293047472c4947903a07a24a2c53f0df63d7a48bc3ff1e9d238e07788e2891314f4244468d8d9e) (q (ReplayFast.packedGroup 6 0x1dea31cc4690489121628784848bcb1bec2ee451588a62522287c5fd09d1142e43882e9127d074625a834e80af015c5ba81d08a0f141c5b1854b16cd141e29f854516c114165b28b6b0a7a2da2271ce831cba04c46c042bf835208d4060803d057d12de0ad8224895f175415e8b850581116622f8b068897135426587450611059e2a2816687cf119c229845f15610f7e22c87a7156a114457e43cb89320832043c087176e37021d8c2e710c50de67378e45026235620f1c20b04b6078a164c2c90c790dc617587cc86530b4c0f485a103c906d618781b486330b9c4524305860a0ca418c4369850e0672194c441117d0c6645e830588aa112446b403f807e0d7c182808c85bb2bcc571844b15a10b6e0d98294856b041420f8748856304c40998d0480f70f8403d4087810e2edc71c82351c9500a600c802902190a7e12d863884ef015430d42718fd203d4079896484bb174c13342598bca099a12ac2fb060229da128c3df0dd5093e0ba804d02e50936107879682b3037c0ac424b8f522682120c73116b108de25b8a64843b138c27741ed805a3fb20f3c36900f906d614586b9058a1e0419741ad8056006c08541a5834a03d407c87ea834b20fc079896683332d240cc8deb027634920ccc135025e343a0c4c37d0a09059e26a83e682a303441fb412791ba299a08ac353175901461b8805102f103a61808287023a114c0da40e5888a1a5a06ac5a10b3e035205fc593017d035e174893881ab041c13e81bd16fa0d4c277409f832605c203dc33b0dc9019e1e083f4801336c41048cf11b4e142c00480670245012e1fa849507ed002616e80091535007612987a4801300ac02582b1003a00246de825d1b5601ec12c8dad053e0a940b3407b803a00246de825d1b56017c0728da504be36cc12c8dad05c2094c6d784af00f601e408a80d30056198430b8f1f0a1e3f22025c01d001236f412e8dab04b236b40d682531b5e12bc12f8db301ca369407480e7022a2ec45d784fb0a2a36d4328804b02b9002600e809f1b5e09341278dad1b56035c330800909f61ef2004c0d70cc2007404f8daf049e36ac1268dad035a035400440d781ca369400e809f1b5e09446d9824d1b5a0b841278dab035a01ec08a80d3005619e478f821d02a214ac1bc409f813e36ac0728da5003a096c6d982551b5a0b8406b83291b4d035e25780d703cd027e0158237095e01ec0728da500f2045401580671e6e36d427e84a7054a049a03dc0e50332369200ec02b03da01ec6de8023003a019c05c80bb013e36cc0d28dab01ca369408a84fd07ca062203dc07b013e36cc07480e717622ebc2838f6e8313066403c84a7054a181a03dc023003a019c05c80bb013e36cc0d28dab00be03946d2807901d2045401580290c0a36ec0c483cb1b6e0f7c1d887b30ce23e4c1108dad00f60a7c27d82a50aca0c642b6832304ee09c46d7409f85b6194c120824b01ca36940d28dab01d2039c0148bb1175e027c27d85151b6a0ad4328c187022a034c01582e100f6143e0a883dd06f311dc7cc8db6813f00ac120824b01ca369403c8115030e06946d5805f0046007403380b9013e1ecc33780d3005208846d681ad06f20bdc11c43cb9f3209d42478226813f027c6da83cb07ba36da1e5c56507da09d216dc241022a06946d5824b0046007403386770cca00a43d28da71b5e0ca4138856d0aca13ec3de82b5844236b2125c01d0046019c1e54241803a008c03383cb1b7a092c0d28dab0056090427e82b1813e36d2125c4fb1b7a09060728da5030e06946d58115005208846d6807b005608de1f281ed9e6e36d20d2c2b502cd06660be8da682cf019c0934115846e059c6de8029022a066428781e2833304540f68daf047a0ac20b3cb23022b00746d5824100cf0b740338bbd1b65019e3288da31b4e030c0c88da500f206646dd8a5d1b56091c02f817b0156019c1258dbd1b6215e41fb85e3098a2eec6da83e3022a0b6c1028daf0652059c0d24bbd832e2a6e6d3850b8262368a257c0c505bb142c67842b1856236ca033c067049736e409e8da680cf369c54d81311b4636c42f180c302f6016c0cb8db3049606446d28079022a0b740cc8dbb0bf236ec6d2817b08e611c42628067095e11e46db8f9907660d04203807c9777184479b847308e20d245b9c49304052a6e1f283e115352c8e11f8b2283db07b46d84129832e04a2591c1f11b5d2bae0738b2283cf36c40f38da8848308ec1208daf198a36b254dca9b1b6923b61a58f36856b0ad46d842b1856236c203dc07b11d92a6e0ec8db694bb07d46d84009801236d2285c2091b61050e0a1832903022dca283c50b0a0d28362338aea93df07a47b18053021922de45b82e5114924b641e82e905de24b24f5ca9b14ba0bec4f7499593d62a5417d8a5485fb0bf44d2830114050bf617f82fd132522e654d82ff05fa2652446c88d10f6223c18088b8911b283444682fb114d299e73f8d3b026a38c24d6c9ad14cd2ee609a813b027a378a5dbcbb7046208a46e14bb79b7e08b471d4bb585ca2252592cb250f9e03e43e24b2581e603d44334a658922299241ec2ed05e60b9c447455180a215423f4c83d01f21fa23f7c0f901ea1fba546c2ff164928d64e78a3505f62a0a521ca4313b20bec54642f185de0bc43e64b75805a0dca0bbc1070936) (ReplayFast.packedGroup 6 0x11b45a942df8ab602d42e6800b096a099c189876903a20b5c00ec001003a0cd205ac23905be08e45ab8aeb047215ec2ad865d093e007c17482e7118619dc18780b50a7614c42df887112a519de4d48f468cbb007c3aa82e915e619742e0887c8cbb0ba42ed870710fa232426b836907f622fa2bdc00115d6002c2bd848f096a1da42ad83eb0cba191c5a586f10de6167c2dc826f0dc21c2410d853b0bb60e6c4a6897c8cbb00041f5856f16961e322bdc57b15e608e22bdc57b07e1189e2458adc8af7002c575823905d20bac2bd88cc8b23086c5d486568af712d42bd843f088a1adc414457b896a2c8c412857388e21ada2adcb4d04710ff600085d30c8d08e61fe852704710ff611c8a1907fa287a23fc001096a0e5c23f831311e5155e1ae86770b0e162438b84e88473288450c8239169114c62ed850f8e1a15cc1994239850a284411c83fb14250a8e38986888017002c29382a2873b0e74404447d85d620ca213c2e712b1002e00583b196ae287a005c2a3084e002c0dac2e90761002e00582a316a20b4c2e681b50ad60cc418883131e6a11b423dc00111e5109e1fe8a1887ff0a040f443fd943a224447a852114350e7e1738590873b0bd44974387859e3cd2151c2a315f90aee16f8a2085472d4457582a305760b7e17488cc85772d4457582a305d2230417382e910c621c41fe82e910fa170446484d706d21c1c4c885da8547288450a83fd04720a1649782f3112108e6438898b0b82287411c82d10fc21cb4313416980021972005c00b0a4e0b7a005c2df02d22a9c5078aa5054629a428f828507fa2aa45578aab09aa16f455682bb0a7602d400589ae850b0a1c14289af10e2253a15dc4270dc61edc10788ba85470b94507416985be05a41c3851f118a23ec462839d15762afc55c85bd057602d44d8828705450aee55d84d7073e14ec4a686e305760ffc35e439d873a2bb426b83fd06ba1d7c40f86cd0b7217541508287137d0e761fe847b0e3a207c22285d5073a2b2223dc35d15ce143c565439d86ba13542de850f10a60a1c4d9438782d22b8c16f851f070e0d741ce8a7514e2143c536439d85ca05a21c3ca6f02d30b7c50c8a11142a28841ae83fd143a0e7c56a8a1b0ab608e424f81691eaa11ea16fcb1105be0e741c38b0087ff109c24f82870eaa26c21c3c2df07fe11f41c38af3073911f616f839d05d223221ffc2df118a0e7650e8a19142228541c3c35d073e155c3cf86a085bf0b7c5538aaf141e2ab45528aa907fa135c17282e714d2253c43889af0b820da42bd400b850e002a16fc6d514222acc55d8ab7157e0b9453582e712a221c44d882870b820a8e15182bb87fe2ac2151c4d7073e0a8c15d8387073a14c416f847c903f0e7c1ae881e8dab2d64462835d16c22b6c56b875f0daa0e2c0728ac296c314a45ac88c505d20d742e988c9073e207e2ab881f0d412d6650e8a19142a28841fe82390e392c8e389856895ab0d7459148fb95662b6c56a88fb0a1e2b0a5abc2e911952d4e2e68f5896a32d245a6c2e905ca22a25a4c89105de27ea594c00116aa2d32591c50f14252c4650782e911752c0617488c095fb2844579c2e911792bae4628a1895c70b945354a6f85ca29ba416c7e3038220b2570c48d08d22b724a3c4b504d1208e00089468a0f141c4114add896a134211cca13088a2842045c03d046206ac0458f4d04712b4e000810316211cf657581228003000439e448989ba12223b5c0cb02f11cf639e82e90ed50d7e19c835e959f127c35b481f893e207a357c4650d5e12aa55ac3fb06d119fe083867f0b5a2df254dc1070cfe16b4122448586b61354242472d837a1cb2377c53d0ddd1aae3558e5894ef041c5be85ad03e5299e26a837d09d21b0c1844a459ade29146b94a5d9a3a0e3c71a45e58b8217924cac1eb17190dc61748370918b0ba44624979901225be17b889092cb227417b88108f23126c109463f8f2218fc4bc48ed85ce22523c0c8ed16011a0e2df8780860f3c4c1014187830e0c1c17086831e3e053a206c40d081600ba4a4c26d098524fe29f8efa8a5f177438386e10bca08a429747ed85d60b9c3f640ad815602b425a803b04dd04b60968d7692733fec7c082bc82bf020c0af464d8326193248bc0ad07e918fe31f897e8e4f1c9c5ab430596020c14476c45b08ae230a3b8c4b50ee123760ec851a91b30bac17b889482e305c40bc849102d5141e3ba844d15c10c1618288d88a0b141c2824871861e0b1419848418b5a101c204881d0cfd208e3ba8acf08c62cb23f7c4d50e9d1fa618a8b6e8fcb23b428d47cb811e3e947e947bd951a288a3d9c1331a111e9e3f7884101e625aa3c1c19304b1090e12382431d45166e3c1821a85fb0bf44ca41298b42166c2d385ad0979039e07381288bff0c042ff47a585ce28e23cbc797126a0bac3f2479785ea0b9c40647818b8216ec4ec438987120e523a4c73116a518e62498638893312644114687891a1a1a37dc5bf0da51bae2e2891686df005c1b7412f825e2ca21f3c3e712dd0d2619f834904051b965618add094a2b4a34dc10b021e015421b422d845a2d4228ccd5f1aa2341428c8d728d2f041407f80588a1f1354222850e8cf31f2c277467786ba115c34d467185f61942337c5e70c89143e2878f428ccb16fc22b8f46819314d40644651850e))) (q (q (ReplayFast.packedGroup 6 0x156c26844ed839a2de2269cd7d1c2e04dc73f44c187da02e2255c5d5062e1e1a23ec2ed0c81117e45882e9140911661748a02884f29541728a9487f317f427643c985ca0bbc44f43bf891617d21c1c72716810ace2da85e9080a16ba091c28b0566048c06e81f285530424154422389820654111435d8a8e091217dc46715a10b8e229845885bb0b041b789ee8337066c05c42c5858a1b0215dc4a50cc90aa6080802e850b0c34091425592760ba4436402185e600820e2c5390d29035607280d5144206844a5842683431c2c072c0e50a860bac0728978822b1ffc72c40e596a2035400581a101ca045416e89d108ca0aec50b4115838a0bec12a88c5050a06d41808f5f0e0a3c645a38383093e1c1c1db849b020e04542f4840505d21a1c300820311760e6c1a983bc822b16ec56b84d7022a0da2142cf5f0b761c1c56f84d706d204541738956822b0fe424d8107022a080a12ac1c51432285c142849b143a3d7c38386cf020e095450a840504060d4c33186fe84ab128c16886ae838b002c5118ae513822bbc2e084d70bbe1c1c367836905c6041c33187b881cb068400f80d516a2068415483c9038a0e0c005869b01ca124412a40e587063d7c3828f190e0e09542f480e5057617fc1df42bb81d22b12072c5630d2a14d417480e51179071606a8b5103420f2431182f9038906865a880d506ba0aa41e482bb034210fc18341a19ebe1c1433d84970956127c1f481a1129603a41dfc2e712a5068650e8a0f14261dec35d8283142a24bc343810703410d765a880d505520f241ae83e70706127c2b9435d9432284422f84971ebe1c1c1db856307d2283c1ae83bf11c6105a1e4c00b1446252c171c2e712b50aa65a880d50552262a15dc2f90c450aa6173894b1239095637284a309522b1210cc1770d49071650b865f142506ae29a890c81ab0aec06a837112f203560da825509360bec2e0810708fa1a8406a82e9035610fc1e441ab91960c041438177020e0a5c7af88ef0956120c3838549093e1b3c34082a911821014032868716fa05041a0835305c613bc33c81ab04321974336803103890aa625488be81ab095417d847d0d42041c2e0800b0e1210fc7af86eb0e0e2854367840501aa2df41a9879d09de13a450d81bd09a616340f782a905a20162154cf5f0e0a19ec2e088ef09560aa429d849f03a623743434709820e126c1e4ca9b0f2206f41e446eb9ebe1c1435886eb14251a8650c869b81d22b1a23ec00b08fa288a331c1bd0cc5095634d805100161a6c38486a112f20bac41882550602120c417469b8576002c38b82e90e5a10fc3c6869b06020c1c3c088bc8f1b117c560472d85d21cb4174887d11960c04174848311911cb600588ce8e2f002c5118a1f16a21a4c50e470994460bac41a46a18e12262a34dc45f1361154e39186a10d6d11f617488ce860f2b3c52342fb93160ba443e4255860e209a02cc059133a016412a89fa80b31ef417d8a8d1381002e02c8527001506de0db8fec80a311f4510400b8d3606d42a98059001601442a1470985d61fca2a9c55306e225e42a9c00b00b22d442a981b5836a0a122a9c49307de041c2a981730b3e10243c6470385ce262a028c5b50bce126c08385f50a6a11cc028439f85f219421cec39f07391ad62b2826c80b3016434dc2eb12dd016602c854386e220221e4c3530e050c3e2d686b283672e0434d405996a201640d98b5284631ad41188e6d026a38ba118c6b51a6906ce02c8b51001611a40a8890680df371471e82311c990166005849b0e5a01bc07f881b00b2167c202871680b33cc42f3800b0b6a2d44396806f020a041c24d881b02ea150c07f879f0bea1d6c1b183c9005e06cc18781951e6e0164136833304a6171e13c80b880b3181429480590b8d0c3e3848266815f0c3c057868490372d44396807f0122206c40eca630661206e3428b508fcb0f643ad479f8bce126c2da85f507ae05d43db816b11f21e7c25c825c8f6f12d41e286868f3f05ac47c80b709721594137478d82d623e43c3c4b904cd01be2f3849b0b6a17d43c3849b0b3e1014204806f02e51e1e24d8b7d07b205e2396c00b0e3b179c24d85b50a7217d2028c49b048a084c20380508e2f05d4037c16b00de099a384c68702d5154e32b855316f90e5e4ac845312a509661a783970ac9027e12c809f04cd1bce2d485ad0fc91b8e08f86568dbf02e436cc0cd0cad1b560c9899b07ae1d2a35ec19302e511164a882f5104d00a6014827c80db09e4036430790661114414400180020c1a0afc00102bd1036000840c8d4b0004420469780021a5a350c0010d490ad600082b480b3000402c406d800201b2323c0010c8d1a160008b4a8cef000447e465d80022c2a1b5c00106d50a4e00082928cb7000440e463180021b7a2c1c0010cb515ee00086848ab7000431840b9800202e2017c001005d14c60008f1285e31b8436c423985e2206c17b88a8816b12d43b089a30449002e05a8527001614c424780b50a6a179c34a81b5047114c611c8af30a620dc411c4531801602d42ad83ef0472007c46282e9036a233445d88c9117e21c41ae84d707f616fc43e82870f0d0fbe00084910ed214c479c858307dd039646688bb01ca22fa298c0010ed212d42cc8593046e23da23fc76908fd0b7e26a85c9120502d62ad80b505be) (ReplayFast.packedGroup 6 0x4fc20a41cf8ee6176c38384dd06fa0da44fd41c394fa2a041608a6a837f148c08e85db0e0a1ac433d87070d9e06fc05481c314e21dbc54941c386fa17fa0dfc11d14f629f453584d706fa1b4c26f843b0a76152c17c849f04de2a0a0c5c5d908e20b6408dc11b0eca145208dc515028e134a006c2470b7a176c3868625001a046c4ce89b9137617fc43e86ef0a4626f208dc00d048e16f42ed870d070a046c0c581cf037e070c4d081d78582148c4d541c3801a062c0e782470b7a176c3868385023606fc17689210582148c49441bf8b7a176c14284dd0e1a0e1438386cf12421d643ab892310ba0df437d872f01d206fc0e185030a9e246c0eb86610022100c144819c839f003408d86f68317003408d8247124a0bb44d3411b8d92126c12385bd0bb61c1c36785b50bb2086408381cf16fa09141a98f2b08e61b8c156811b0ebe17f44d2411b8e1a0e1438386cf13ae27941be811b0fde062c02089c2855b278c3af89ec801b1b240068411039e17fa006c6c9048e16f400684390d76176c38286b10cf61c1c3678219020e073c5be83530ebe2a4c542811d09ba0df4369843b09be14ec2a5849f05f209bc54a400d8d76003415684dd0d92091c2de85db0e0e1b3c3828219020e073c5be83530ebe1ec41be86fb0a76152c358867b023a137c21d82f9093e09bc21342ad801a1b2412385bd0bb60ab438386cf0432041c0e78b7d06a61d7c38a400d8d92091c2de85db0e0a19ec2598219020e2df41a98419001a073e0e681ce801b00343d7448989122a2a21cc5bd0bb61c14358867b12da2a2454b837d09be10e421d82f90b16127c369853b0bf209bc54f44898bb6115e38686251711106659a867114ad0dae4f389e313ca0b044e9411b93da27c408d89d709aa1ce44fa41e78b5a079a116c4570aad02f605e822c839f0dac0bb81ce86f70ba433140638bda018a073c2b901cd0d562038498856b106415a42bf84760afa16ec28b13dd050e01e837a818f031c0a142c18b92122208cc2ed14fe0464544428585da0bcc43d424781321aea074c35509b213a204cc0990516175c20982d101cb07841608f6301ba0a1415e40998826026421f82d105ee091c2a98774813302642c780e88133104c16880990bb20bdc23882dd0b12039428e866905d228e428a89928cd3239428a88868b131624174898d0a2a28a22c4c8d70a2a220216ec2dd05d228f428a899685bb222428a88e6813303a420985d9020e05dc24d8409048a11cc083819f02ee0b442ac894b013103a620982d101d214742c485d70516078416e8b788b1303a428e82a10906196c072c5d909ca1624072448391b2202c17487ce85ef051c5a78124848f091c17b82e90fe214544064247848e0bac44b851510f1091e3e385150fa103a620982470ad61bfc074424785a2175c14581e11ec60af41608101050903a632d86830bb61c1c36780e9037a073439782a081d3104c16881e9050203a428e82a081d31a0c32d841305a213ec3f080e905ee0ba428f88190906091a32dc67f05ee0ba440940e98d06176c38386e10e0a19fc5d684d70cd2010c0ce80e910f20bac3e340e981d20bac39b865b112d03a63e487d101d21f7233fc8a105d61f622c4c6750b121c6a2fbc6af05de2ed2209c6c90d02163c209843f12f616fe2a081070d4a23aa2c7c5d7051607841638f63057a0b0407e864a8827104c28e845886d705dc1b544138b7e176c382867b0e0e1b943648bad0fc2135c1a981bd0cfe17dc2c782e913fa104c4ff458f8b1e22b455a888e8bef1b242df8bad06a61f840de867f09ae176c382867b0e0e1b9417782e50b1e225c209c3fb0bee104a340c68111660ba4503468185de0b94450423988ce08e22dfc5bf0b821dcc172898e8c37167c37945598d4a12642ef42ff86b60d645124277946a2a3c17f82e5131908be2db8277045e186a241c4830ab225120e5c1cb00aa07ba32dc40303911906154865b03dd079e14682a903ce19722c7c8ab112a19c446b44df823a163c3bd440985a216b42048407104511f6200886705d224ca200c2f311d90ab623e87290c810a864b282e91ed9091e123881505d21f6a123c2eb05ee228a0e4c67b023a1dec15681a9048e0574330801109be10041504029839200a20e7c1070cfe2df40e786808c330b442a94099892e0b4419a83310bbe09e4015801b0a72026434a861902e9013e02780ca8dff0b44594457d8afa0cca375c2f510891a8617a88008d1f0bd43fd43838d1e0e0a22fc8b913d50f261e4845e8b7b16f435041138c9a064c08981f28d9721dc365465f8cbe0ba4173885c8bbf1bac0e581c70bbd1bae0f481ef020619722efcad30cba07ca12ac5df04a91b9637282ef05ca21e2372c98905d221ea35dc83d125a213c43046af91560ba44fe4029851a00a2350c5bf0b8227522cdc48b0b351a6e2a4855a8d030724298467983be14c21b2c365051a0aa2336c66d05ca0bbc451466d916a0ba4504432196860c82332c66505d20bac17387c48ccb198c42f82f50f91198e17b82f30fbd197e48d82f310f117fe2ec80e488b322bc17784588bfb0bbc44345df85ce0bcc44e459b8b5212d42cd457381c20432027c04f00a605e22aec3150aba15522adc86f05d224f22a4c2f305ce227a2a1c5430a8f21cc17489408a870bcc44944ef8662)) (q (ReplayFast.packedGroup 6 0x16dc1e88f2481ab372c1588dcc813300a430c894b050901d624d849d06d900a6168802880df1eec0ae823b1dad0146342857c805300a40288b5500e90146014805109261f4c35c81e903de15ac2d3828d02121a54072806f06c60d94086853880df1d4c3e9820b00a200a424981e90b4e1a542c085ad0d6611a421f86b9033a077404c851d01aa01bc0e340518d1600a402881e9051a07bc08486b90ad603942d3815106ca10841b181c482a30144117802903d216b4080c3cb07e101464a58051020208aa04ac1dd078a0d42028c0990a4201442908151013202520a8c1510a0d08be2398101820200a2072c65d01c905463ba8150812b025432d422b839a14a2038c42d00e108666ae838d1ab5085e1698334821b09ec28f810c840701541b94029929600a20f1c2031abd067e7668ecb071e35b2029cb1906ae2bea023c97d046500a632d85b700520b441008f3d03de169c2d085ab008e15ca014c0530bb211c40f1802901320b440e6819f0e5615ac3168055042e17cc29b810d09de0fc2107c6f507e9080e75a838f1d6d079e28b847b0a71078e2ec80990a51075e12f832083870e34694410d83c60cba04ac05302020b440374075809201d408481ee80df2e9414284930b6e028c0e181dd1e6e18442868511004e101c135834906962ca404a810d05ee0a6c0eb84e30a7e2cfc4fc806f1231075e59e891513ee01be08e806e8387124c0518695033a079c6be8ee50a720e3c1e88ee0833b06742668335066207ec39f81e90c7a16b42d5828d0c9a15ac320806506a20f141d94095892601fc204820302122d5404a419d883e13cc7b185390ad604fe20f8363027d054623184511659044e0d482bf1739043604185b7081206da080c2d3020210fc3e9832882030434169846919660402086c2d302a103c62d5835081cb0aa40f9405380a610fc1f386db06520b4c17b81e51e6a173c4ee8561040203942638e5d026a3602072c0e5048e3602072c53f097e152c2218b3680a70a14029805105a20434142805308e203c428e81130516175c072411385ee39640898b05023a2732089c19d023a044a0cec803038627a20a2c6070ffe099a089c84b03862cc2086c6ff10e215aa038c2191dc1014e2908113021a014c16981d705ee15840388e5d00e214940a2811d06e2284a0a2c87d045626da089c10d00a614842928113041e14941fd871b0541044e169852103ae0bdc0a28249023a044a0a2c561028a12c472e410d833a120c02985210a4a0434107c2a10ede1b3419381c3108e1f44126880c838703d4144410d8b9a0b4c0eb833105f23e0429285210906179c02982f707f6070c38d836b1326278c086888683870fec08e85cb1c9a08bc0e1876d1022083c3ea41c38d5a1aa41c2867b0ca2070a117c4d706b639544298281045d09261248a28816b122c05a424985d620e20c6ca2d041e236a089c9c7131a2204160810d85e20932029c2d303ae0bdc089818d15e220c44de8acd157a1db407a811d04921aa46f5849f095219ec56c848b1702244408682f900a60ffc3bd418d8226075c0c68287109203d42928b2f05130d6c351876e850f075c16982f7050e200408e852110b6158439a8854850f075c0c6876d0d5a0e14290852507f61c6c5af8b5b0b8a1b1a089c113033b1494005418d96062c7c16982f71396047429081458ac212fc72e41138226051442482eb147d051616981d707f605144008815023a172c198828705f20aac33e8563033a1e6c428818d106d05161fd81d70eda1c6c354867b05a6149452889e7073e0cc2089c2d303ae0bdc41f89cb160628c408e83310226389c0a28b09091611fc05a428585a2054213ec20f11bd091e1c983911dc63cac774424587e20f441e7860c82a3054419a42398aca09a2078c50501e108ce5768b1908862cea0e3c1c710b108666be838f1dc9079e27a84f3061e07a20e3c2eb14c1040616981e50b4207cc2cf8329059a124c35981010d2a13dc2b581c70c820d8c29c41d785a61ae437c828b0ba20b7406e8374839f12ac24584b5096e09d405a81c98056055a0e1ca51058229320dfc00b12b5067626b86cf033a1cbc1408232827f079c0f9400d827e25ec006413f801a10fc09f85bf047104fe006846708a6176445f82f3072d046e092882a82332c3c57a87ef157503de52782a3144d03c62b08eec815311c4313400d8dca03c43d080f7082616f407885db0e0a1ac400686fd023216f42ed87050d6219ec08e8671015228741be84188233104c4b68a9701520df453940f781e21784383850b001a0462078c6e501e204fc35d84131e2a1c341c282e505de03dc08d866d0582227a07bc8c701ee232a09fc523027e17042ff867508b1068e33a85fe831703d407c87e2827f00342fb411b85de0b9444b40f788ae3c52078c773001a176c38386cf01e2267c4ce876f134a14744ce89a10ee6176c386838503ae269a078c00d0bb21dcc2ed870708e21b3c078841305b214742ff811b14f21dbc54240f1801a03c453c8a870ee6176c38386cf14da1dbc5428523091103c600687730bb61c14383818b0b6e1764238870f0c9e1ac433d870d070a158c08e811b03ea07fc10481a3037e070c1fd80a900c2073c3338a71027e03bc07880f704fa281447885ad050216841478651039206dc092878a827f) (ReplayFast.packedGroup 6 0x63624b874281fb03f4285415d803619920a8cf8902a2006c32f41518b82006c291851d0a861774386862502ba05420c2c01b0d7504fe179813e82ef0ba449b415d85ce0bcc4508b89113d05462858b890ab5052e1738898827f0b9c450412390ca0ba449840fd92ce1a4c4b540d781ae21aa010c021060903de11a8dde81e301043bb40eb899a11ec18a826681cb179c31a404f81ee28ba020c4651075006e00d85210081006e02082d502a2006c14585d10eba0b2407e81228037006c0a8804105aa03942938f35009e0964266846c8037054407580f100360a2c3ae8b7901fa04fc02040f182a216dc02085250a4e14e4078413f8ba2048e0f58b26810b0df404241078c863d5a081c52707e103c639d83f08083007402040eb803a0b54020c04101e213b40754027804e0dcc59c40f181d603c40838103003a25ea083c6c102a1040e075828b01e2040c2eb81e1076a0af40cb8122820703ac14580f103d206f400e85690d9e116436283c881e30b1c075c01d0019039600e801b05aa003402040b1846e02e2053c517099a0f1410d4041816222da012c041004a057204ac37d08a23b92020ceef1b060e44778402587260e346c2401b803600941f4804080a71eac20682268083006c0a88025008207340bb900d003a149c18d800d135a014c08386e301d5010600e831b02a2006c24b85b7004a00340f48a990b5a169c2d080410a66149c0db89ad00a70db40d0847107ce014a041cd3b030a39ea02cca5d1c6500960a8801b092e01642ef8025002a01fc33b4059803a020c072801b0b6e01640e28151081608dc016831b1fda149429c80270ac202540f481fb03d6098423d40958b56025202cc01b01ca14940418151092e01640f981790b4e297c29c83cd07b20774078409587a2025202cc15101ca040c00e831b01061494077810703d206f402c802b024a0c0c05341038036054407280830b4e297c08183d10b5616b404a410381ca05442d585ad020e1494041836d027d03960418561003a003418d819c80b309dc17e805906b6072a058c2e905de282a053cd771cf204c4729408382a2020c0f4867302ee080429081f3020e11c4093408382a2007429080a70bbe02c400685670105029e290828f003a0c6c0a88125014e0cfc289850d14ee0f9c23886ab063600344d689f313ee24fc4fc40a7851e049401385210a3a16ac2d0801b02a2029c0f78201132a2d0c07281030ab211c40cc41038b6e14e40e240e582a20a3c00d849711f205ca053c1510a42147400e810701de0c6c23883e70342063476d408381060c6c3df87510f0a1f0c3e089ad0dad006e0a8801b0bbe140424e80a707e5006e00d801d063605442db81d1093a03941a081ec81cb006c0e88151093a00b400e814b1fda00340e385230a4e068428f831b0b6e29dc08180e5042e0d6c65d816e842f2c64589854b164103967798ec306b603920e8c02d02a2006c00e814b1fda071c29185270342147c18d85b703a20d0403a81ed800605ba0e8c00d063629dc08181d11de63afc58a83c90a961a020e3c01d0a4e00344d6408589aa13fc36184ea8037052c00d8085003a0c6c1178edc81cb2c6413e8a32810b007400689ad0a4a006c17e845f111a19b447a8680803714740a8801d0296003418d8521034226b400d8085067e29dc00f846b03da040c0e38ef106b62c6200dc01d02a20fc40068521135a0c6c00d83410006039200dc52109c2006c013802d14ee08cc1a8840d042d08ce29083ad042d08be33686810a7a0f220e5c277045e111c12340f18b5a03c20d5c52103b9021604283470bbd052e00e831b02a208cc0a580030356072c29085608397007418d814b00060544119890d001a2d0c4d681cb07b20544119814b093a14042ef817500560d0c12488f88397054453b846f0395052e119857902a2007404285df001a0eb401585611686092c290801d063626b40a5890c849723e41e6874a8297169c0a5820103d1092624882231495091e17e827708be08bc1fd84d507f21052120c25304fd08be1178a42846715e41f8422f84960c043d489fe84572c7429f8b20842f11ac00f84bb02123be20c6c2fd135a09dc0c6835b082e1ab41c5832b0e1e176c2c384e8841707441058b0c831b26b422d827680a73bc4760805303a20634105c35706b62be20e8c35906b62bda0e5c01f1db5071e77b8ec10a563bea0e2c5e9077d06764d685051db904fe0ee813e830b0e3c73e417786de04920aecd87071e3bd20a8c01d0d9104fe1d98350825b3fdc5a2410d96aa0cc419a849714021b440c9817507ae1d1a084c73104821d242508b3e820724141748a5281d704b472940cb8bce0ccc0c281d70dcd02664c8845d11bd00a60b88332803b00a404c810905a6007424e804f08da0cd419880eb0df207cc065817281d700a404c8109003a0b4c027846d02061f4c1698331066a127435c81e90b4e297c06580b302e9032e0c980eb08fe1b42027c177027e29da00ec02902120b4c086801d066a125c0f7804f0cad007608482d3066a00740fd86b8803b00a40818109021a0b4c3e982d306620cd439181e90b4e297c065874b032603ac368801d03a104360148109013211b424d82d3020e29dc0e5876b042d042604c802905a211cc3918497066a11c40838a7702f2072c09f80ca81cb)))) (q (q (ReplayFast.packedGroup 6 0x18740dc40a585c201e405282e100f2053c0c386530959068e2d585a118ce31a439e8378832b39bc0ca8d58834307e4735419983b23ab2055c0cf1ab239bc055818a832b0de409b900f1c0d062e1bc81370c2a381a083c241020d03ce0c5882701e625420afc63102be25220c6ca5b05ce006c4c1406787823c9c03383f10c1e0db43fc87b50d4d023619d83bb04a2203c0464177883e2a820b7c2a5023a178c0ee816f0412051c6ca8e8f026e388a0b7c5e31ccd05a6050801b0e6504fe2d985e70f2904e629281be826304c400d895282630b9c509412f89561fa405c412d855e0b6208cc2e71445032e0658178822f045c1c18b32822f0e0c096410d878619aa009c0131772043409781391a3904365dc87b31a1503fe6b48ec9071e3b1a07ece891d1e0e3c6a140ed869a09d2075c45d08a2235a072cdd919fe0e3c6eb40cb94921d9a042c2f5010902867c482cb061a0c2c2e340939d560f8c758400584760012048c1a50f4e151413840858946168a03ec4a50b8a17ec3a286c680db129426486bf099500862eb802080c7070421740518d8a1514346404f83820212020c7ed12860bd440b4035806a21d41748942806b0bcc18c4027804e2e22017c1d90c220f6a013c325058100861da80dd164d005e25585d501d5005618b84c0800f00540134001803600842da815d002e001c1f4800107a20f4c0318a0080030084003815d0b6a005c020854100a21274027806d005e0d545b9803500023cdc2cf85a916860392036ca011e52028c10280ca805f013c0288021000e057400b80410a8216d42f5810d03ea08140ff83331f02075c36a861b0d6600bc2848bb31e6d00be34b80ff0a3616840dd802f039a0f341d683d4808304140494007800e188c0288117000e04fc36581eb124e14fc28740078bb2057400b802100da014434180410bb61c1c3678007027e14d43af85a506a61d6a036c49d02e61af455184730c25001e02885d90d0601042ed87070d9e01b4010815d0a8204fc3f0875f037a0d4c08c8697020a03fc0eb8f810b6a01f400386790121001e0f8800681230b6c2d7407d8eb61f5c298406d80a2008400b8f6f00da180413d80a080db0be402886830082176c03e8683008202442ed4035893a00d40b940518042005c0ae866f00da0f5c02887b709720f52072c1df0a3501b60ae80210b6a005c07e833304c61274072806d0ba603b4136406d82ba00842da801701fa15ac24e80e50cde176403680b70d6a15942cf826f032a1f940ba406d80da0cca08cc59f0eb503f600b815d00421764189866f01fa2a8c1e8875a81fb0c4c188858281231c34312813f17121c1433d892705e624a40e8897480fb1c1433d8549124a25cc328893c809f17642728528806b2a8c03e40218042207401a831302d100d640e804f02ba005c272809107ae3e0424e8335006a0c8c0b085d903aa05d4374864901be1d9c5508111006217fc23a8a0d16563cdc0fa851903c6195411d831f01a902460ae80170042207424e804f066a00d42f385f501fa024405740fd893a17640ea817501be1d9c23a8a0d01f9045e2ca85e10bba170410b4021822e04fc2a1802105f210a43654021809e008408b8543027e1784287853f0d95045e28f8017009e057424e85d904f61a2c0108475066600d47b780a1041205bc07ecc0b174604c461f40f182ee21a2074c1c719b1013e00b804f02ba014425a80e880a31c8c1f583fd00a103a625c8169066602bc04883d4809f013c07482f305ce22840f688a681d31394027842b0a16068c07e404f87d2005e074815d0232013c21f80170bb20bcc07840ed8a760632074c15d009e046421f8779002f1adc31384b902d2005c199404f81d2066402784e502ba0464074871d0bc21c1c389840081d3048c02781190bc2151c3c984e501da1c3431283770e0e1b3c32f800b01d20d643a7856f072a0e6410e858d09b615d41f280c5006e098c19982f90e2208fc08b419985e61c8201ad005006a05ca08cc04f1392013c199899b041d013e272804f0232002c28f87750cbe17042ed87070d9e0684179819912d21c820d0c50b12d2048a08cc15d0232013a0ccc9090fde234a08cc27b06660fbc1898017802e0f52027c04f09ca1a0c0cc85db0e0e147c0e5404f82ba09ec19982f9009e188429d80a10afe1912027c1e9034213942ff85d9003e165432f8707009e1e3c28f8118809f16ec272804f05fe1c0208cc6cf0e9a1a6c2a5811883d307a428f8799044d07a60ae827b06660be42ec8471060d06860d081e8844f13940e582e30d11085e4f08461138107ee17a87f483df0bd440241ed8b2a1c343128433114507ae2ca87070d9e0bcc28584d70e5e151c2dd853f0a5d010602082f30ef107a64bf896b045a25720f0c4d50e710746328894082d309e4139856b0171035e44d80d680a712440294081810205a20e6c0ff056906ce24681b30d39072e36781cd05e6072a0e6c95d130a1fbc0df41cb921e233c3f788d48393072413a41c7871e332a0b5c17502f2037c0b5418d8cbe17942a14017819a1a7c0c6801702d502c639180b0838b0b9c51541a185e606820dbc7ef08c213241ac8969094612941de83ab0729068647f88d5045a2382010c5d90041067680584d082a305440c2419988a60bea0a8c1510a46272209fc13f0a15) (q (ReplayFast.packedGroup 6 0x7942d080ef03e6149c29280f50fd61f8c3f3835b14cd020e029855303ca168407781f30f2d014e0f285a101de07cc02980f90a4e14944ba813112e20d6c0b3405380a607942d080ef03e60b3406b8441094a0474040c1151dd5014e0418527059a029c046808501f61fdc2908053013e07942d080ef03e602a42928080815316e43f9804f0f8d02160538085011a0b340fd40a7813e02142938083059a154c05389c51396013403689b0814f03e4046409f810a023429082cd01f2271a042c08d01de07942cf8521059a23ac04282f50ff902160f2859f01de0b3434e863911d6023429380830b72226c3508545010a3d2a046c527010607942d080ef03e616e42cf85211e6a0b3449289290a8a023431c869d0c7e3d2a046c2cd03ca168407781f3123e0b3429081e50b4207cc4928921123a1214045c5251245021e1ad8ee081073cd40f285a101de07cc166892b03de3cd40f285a101de07cc166892b0b3e23ac07c89ce8103248c07d87fa80f3119c229813080ef04f40998d2680df3a2469e81351c6501b6224806c80d7195452240558efe0002024c055035a042c3d184f101c100ee2548b76805713bc19a4029835201ba00ec0dd0339006614b81b4802f0bd43f9400d86fa11440b7400b8016006c25a8019002e022c00640178052006c00580190b09002e005801d0ba61da43138019096a00ac01d8017078e027a01dc01d00161dc42af84b504ba1da405a81930dbd00ae00e84b50ee2157c3b4825d091608940c986df0017007428e800b091612d400e825d0ba600640158783044900ae00e800b0ba617a401585990b5a0434076402b803a12d412e85d300321e0c3b0400b801600a4054400b896a00743b8855f09561da423d81cf02c2002c2cd812f019a033c31380d101760a94014801b04ba174c27d80190bd216d42028687083e0acc03c84bd03b204b415b80830156067c0728ae9047601dc0c181db094e19841f18f7b1af602f475e40298a4200760158029016e1594245802907d200740a980810b260232014c15d005612d43b4857b0052122c01d82670b3e164201dc02b0ed200a412f86de805712d41378029005605540b884b5128e167c245821b0b260f1c035402b896a09bc00c89470b3e1d840c9803b02ae00ac24584b50b3e086c2c986270bd2029c05f884d122d00a6313848b0bd200a41f480490b3e164c0534049809215944a340298052021c04080b4810f12d4245859f0436006c0d68274810312d41338049128e064c04085648053189c24585e90052167c2c980a700d6167c11b87690af6245c2b2406b8032122c2f480ad0dd900a602484b504ce00a40c98081047100a602484b5047200761f480b48033057425a80190666099c137825301a201aa00cc3ef0c4e12d43aa87690bd20c4c05783110dbe0fac06880cd0b36007419a900500320d3c3b889470152164c0a481e703fe02c40c680b305ce229401480868167261c059850a8053290408e89988033036425a80af003a0fac2cd87550c06006405480c30565006624580af019a05d406c8481003a12d41f5859b01a205543aa85e90b622b8401485af00320a5206cc0af0c4e12d406883350d0e032e16b847081872ecc13a40b38a7a137425a8687073614b2058c36702a102961a287a2812715140f083250add023625a80b5011a064c13785771e7102360e4815a81171d5420d40798bce099c07385ae80e705d412780b280d7167c0584065823e032a00ac55d002a1552029c8010a8a1ff2026c01b038a2582024c4b5128e097c1334029822200a201fc223097500ce249836c80430084737402d821e042c071820c804302ac0108d59005a39140958032805b07e40164033890e381a016c0211ab202ac01687631c0e02ac73581630092047c74a8dd1040e3a9427c864b1d4d00b60108d590156121a010c06b026e0de470380dd006600b4092802103b900b6019806b027a3abc0ca8eb1026e381c1bc80dd01863aac0298e6b01b200b4039840f083e0194754861d00720ce400d810b035a01346e88165011a00fc75683b9075d01ce00d810e805b006c0cb80dd00d605dc754861d024a12bc1528a91057a29942dc85d108e239ac0498eb1083a05d42078161032e3a9c05b8eab0306030c02d808b0862029411083390072065c75380790306030c02d8129070200b43178072805b06bc74a81a7005a0ce47538079058600441af836101b60ee427383af0e3208547568ea5065a3da2094c6911f8a0b0c7e4835f047a0ee438c8ea481173aac01c80c301150366035818a8117196430f405380d607e41bc403380d604f475781951d6204dc703837901ba030c6338c690b4216ac0298dd10066036415282b905220a2c0bb8ea90252053c7558093030e06847588183018605940454187816e1cf2045c1411d4e3ac402d808b0442029675182430149053e0fc8e6b02ca02340cc412981ba05dc754803300d618740ec8f3703f23ab40d68e6b02c2023206cc06b026e381c0a38378811739ac75380d91d52015420f811105363a5404581291d45036619c80d906fd014e035813d1d5e065409b8e0706f2030c02d81a3028e06447358079032e3a9c05b804d00fe3ac40c180dd054a0a4414582930216044419b816100a6107c1108ea304860b840528a3708f23ab41a38eab0126) (ReplayFast.packedGroup 6 0x24c008802b0b6616c402b852909f6010c2868513005216d4054808708ba1144582402980b600e464f8ceb18ea031411f80290226198430b8bcf199a03345d4855107ea338c66583b900f60f84644804f02f618c2021c093007216cc2da805100be026201ec4cd08e900460158011008613ec02b80390b6616d40498051007a2e8c04ccc9f19b20e3c665836d07a62f3c658811303ea31d201ec093007216cc2da805f17162e4c5cd823d00c20e345cb836d07820f4c1dc8b9f16da0f7401e80c1046a02240c08b7a80bf024c01c85b30b6216d41c98391198e32641b683d3179208d404c405196fe315c1c88c5c8023015c049801116fe00de62e83930c22314a008c0430b66024c289850d09f616d4028801107ea0db4066803700722e2c1c98c948023024c01c85b30b6a00445c58393192a0cfc101813b17c100461dc80430be217bc008802e806f00dc1c98b8302262db201bcc6d02262f12008c05701262ea42a88037002231b41c98b828023164c13684fb0b6a16dc02f81a9173a198466680a9172e2eac5cf833b07c200441d380d30156113c54e87ad16e102ae2d885b508ba08aa054c5b10b6a0e4c669846708ba08ac58c40518072010c2c9850d04da144c27d8ba3193e33046758c7500b6031411e87bb0226198430b8bcf199a03345d4855107ea338c66583b906760f841d28051009e11dc674817b0985029e01c83f7019a013464f8c7502262f3a026c0930b6a013434c40438b6616c42944037806e2e5c0218b7e80af07fc0538ca70b6616d42db8056814f2e3c2d885b501260e4c132409f871e024a04dcca707a62f0204ac5b1063900e62d885b5040a0f9c1324037807200dc6294093803606d2026c45b0099023624a80068117006c39d841a810f01d40c2408586b20e243f740758036199403a813f02a102060ba878902f101d63bf807480fb09b41f6868480eb0004036c01b04a9019e0bb811a802b15e400a4063803625cc1738a3a80ab01e42f0404d88c20132029c5970b662e32013c0270e490146013818e8023009c008404f804e3f2201dc469002d00ce019801b01e100ce179814a805716d42d88470804f006c0a640198036006401386ca803300ac0ae801900020b1406b80330b2a1c3c1d1870d06ee1c1c1db86cf05e60ba409181b7125d00ce00d837b00320004179802b058a035c01982e9126e128c16285bb0c5224ba019c01900020bcc01582c50192151c410850a8057006c01582f301ae0ba423e82bb126900ae013801b0d95009e02a8019803624b200bc2d70a4e006c00b82cd004e022c00c80171e6a0b34013892b00a62484049891c804f005c029803b0a423cd4166802712ee008c4ad4027859a148401d80530032009c08e8023059a00cc01580d680671294040402b8aa60e72013c053002e0a7418089348047047401140198036006400b8053007614841668929023a0ec4011c37d08a2077473381471c45006600b801b12e9005e1798017052e149c493401780a6005c1a980190a8a008c00b856d052e3cd4013849f0a4a00ac0278033022e154c37540338a4a07942cf8032809f005c2928aeb0a423cac04a80528067019c10d402b893e00ac08b8495006500ae03a81b3091e0db2013c0270a4a1e92013c0530032132c38f84250846009c2a280170ada07942dc85210a4a3cac575818906fa074c184858b087a18ec774860b1dcd009e00c801706a6014c0b38521002e3cac02982cd0e06149404a89d280471e7436686cf1e321bc42b840198ada005c00c81e50b3a091200ccba5003200ec1668e17028e049a00cc1e50b3e0a5c2a98f3513ba124c31c835d0216008c0154017804e3cd4166801713b2014c0f2859f0a421c0c1be80190892110c4f086b3139d00660ee8ee4802f149401382cd100e0b3402980270032013c02889b50aa6005a028c07d00a5006600c89d300da277c2a9868e809f014c1be8545004e07942dc82cd14ce013c225835b0952221421b8880804f014c013852500c6021c03687a5004e018c02981e50b3e021c036856d052e3cd40428b7705ea0144251820d086e126c4214087826201f62528b76804f3cd408c852500c615b414b805303ca167c2908f35010e009c03e4087898a014c0f2859f1e6a2ccc042810100a1021622a808680fb0df422484c503ba0fc477e83cb00fa0d6c5ae408383c608641c983911d6501c60388f0d1e0e0e3c6d0407180e23c041c88d9080e30e341c98d9880c714845d280630a4a0a0c44d8131052e014c0f2859f0aa61acc2228aeb052e0fec17a82df105a1f32031c1dd00e1014e00d85210d3500ee0f285a10a4203bc0f9869b0a4e00ec02981e50b4203bc0f9859f1e6a014431c861307e101464af8b070a4a2c0c57f806311ad00ee02981e50b4203bc0f985270a4a0144041813912a20ec434e803b12a9020e0f285a103e6167c2908f3506fa020c31c869d0422035c25d863f1e561124785408392d6259c049896280a31494293805301de07942cf8f3501060214309804d00a201f603e8b1f004e2c6a03ec06d00fa2c5a028cac107622bac14c8050810b040c041c0ef03ca167c04d85530a4a149c2d081f30b72148479a809101e61df40278b2481031134040405381f2014c0f285a101de07cc79a89770a4a04e4242898080a703e404180530aa6))) (q (q (ReplayFast.packedGroup 5 0x1ac041807109a2181401280c701fa01641538451110500be00d802e809f013c028805304523a741c88e9e80a73b141c880fe80a3013c1c9838f01fe08a4750404f80a2013c1148d69071a359a028cd4d04523592026c06b009a01446a682351a01014602782351a0a0e34681404f9a9e0e346a8404d809a0e4c1c780f71d41013648983911d3a08d46ed404984123cd2023c1ff1e69010e00584b902bd00e602c803901f900fe089806308a2035200ccf35059e006201ec17f02fa276a01bc90111ca0034443402f802e106a00cc02f092a0f4400c402f9e6a006c29282090b9a149c2f3836d07ea03340178a59003614942e685e7006d00e609a8d3e805f1fe4092802f0025001e003808a806f001c052402f800e0122015c007021900a6003816c804f001c500401f800e145a00cc0071e71005600385f480231b2c2a187410d35001e00a80930056004400380390b6616d465b8c8f047e007c654838d194e0064100836d0ada31341dc87cb0135007e00380cf0072323c0088cb7012600ac2d985b10b6a00a4653820103ee313401081dd03b23cdc00f84fb195a0cdc03c804717420f84105852b0cc20ee463e8ccd074a11dc01c8c8f005610fc2f8859318661344013817b02bd006600880188057001c10480948033001c2c985b103ee014a008c011002b08240034011800e15e401c8c8f0b6616c41008529189a07dc27d80210226047c5e04007806e001c017801107d20052003cb91000e00645d14007806e001c00ac0930b6616d41b680150099001e0038093009a00662da8015803216c401e4007803216c42da8007007a3362003c01107d216d42d985ef0be2001c04b8019002217c42cc83e9078200fc008857919d600642c985b1010e01f400a826d053e147c63a84fd0319006600885f10b66164c2d885b50b3200bc0498043005600dc026835306da0f041e983b907d2086c00f8cd919c62f3c1f1833d0af209a408b81090032015403487070c661b3c1d4875f074d01365ca80e8806f00dc0084043808600ac6744043812600bc00885b30b6a0e4c667836d07d20f7a01bc51f03b900be2d885b5005e11c45d1402f8b6216d41f340298b6a16cc1b685f10bde154401740118022015c01c85f10b6616c4049802b0a5213ec0148b8b17462dfc01b8b97071a2e6c286851317562e0c5d080a7022619845b68ccd00fe03345d483f5173e0ee403d8b8704ae066c268403796fe2e8c01c8b8b0be216cc2da85ef06da0f4c1dc800716da013404783eb0c6e2e6430b80b91742096c5c140298b6616c402b802b0a5213ec0498043006e16cc2d88057005614a427d80430c22) (ReplayFast.packedGroup 4 0xec000400d80360032009c5270023006c000c001006900360208001830a0004036807500aa1c3431285230a3a006c0084001830a05a4000400b8b4e24e463f4007800e003423485cd0036043c26684cf0bce002c06f8073003d002e00d810f04ce002c3d6816a800f0034266834f02ba179c0038577004d001e00684cd0b9a057400980070cae0f5c5d340138e461b64323400d803201240238f350026024c2938521059e08140d5800d009a03340258024801b242c445800d11d1004e0d580170ada00741f58107012612540248f350b9a01ac1c3814503ea00940248093010612541f580230772011c00580330036179c26884b9002608c4014808102b200b4018802b005e03f4037838d007100be21a803d005e01dc099813d038500be0d8823b00ba03fc06a854d0112050c1d08f0880530f5c01440238b9a008a012c04900d6011c2e6804f0047010c268401d8a4a15b402480471e6a007429d8f570c121484167820503ea06ac1fa8093019a01ac041804d006e004c11880ef007e13f401c802510fe008c468402586b201dc042401d8ada00bc0b08497003a01240238f35098a08140d5809300d601c426883f50c0a0334012804d018e03ac07e401d805e125c0b08049008e3cd42628213020a007434f82cf040a07d40d58093009a)) (q (ReplayFast.packedGroup 3 0x149c01d83f68003006c00085250a4e00ec00382d70036000c24b872300ca0cd419880a3002a028436a86d08007005c01d852105ae006c0018323021e002c70984cd03ba38646fd8e1507c6060c030809f1a1e215c103820103ee00247078e05000a0082005c03b02420db416b801b002e003c1e8808d0142019a001c0030032002c16b8521000e006c3d382710b861a2c19a83310122069413182f90c55002e006800381de195c24b801302e600740a085e70b3a07f47c8800303263e84185821f0016159c04e401d8e4602840778657092e007401383d7008a05cc00c86dd1056032c35b401d8022133400b40198036) (ReplayFast.packedGroup 0 0x6c35d80110006005c000846c8007004400b85e316aa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26046 : (runProg 6 (evenMask 217) (s26046,get4 s26046 0) p26046).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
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
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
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
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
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
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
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
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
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
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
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
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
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
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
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
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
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
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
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
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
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
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h64 h80 h84 h86 h93 h100 h103 h104 h107 h116 h117 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u20 := (R u84 Z970 84)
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
  have good : Claims4 f s26046 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4963,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5513 u93 93),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u57 Z2097 57),Z6200,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7078 u80 80),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5212 u86 86),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1235,Z5614,Z1235,Z1235⟩,⟨Z2339,Z6460,Z2339,Z2339⟩,⟨Z3591,(R (R Z7450 u28 28) u80 80),Z3591,Z3591⟩⟩,⟨⟨Z476,(R Z5298 u86 86),Z476,Z476⟩,⟨Z1566,(R (R Z5757 u107 107) u117 117),Z1566,Z1566⟩,⟨(R Z2635 u52 52),Z6723,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3840,Z7802,Z3840,Z3840⟩⟩,⟨⟨(R u7 Z713 7),Z5407,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1788,Z5976,Z1788,Z1788⟩,⟨(R u116 Z2917 116),(R Z6847 u28 28),(R u116 Z2917 116),(R u116 Z2917 116)⟩,(R (R Z4407 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4989,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1072 u86 86) u117 117),(R (R Z5530 u93 93) u100 100),(R (R Z1072 u86 86) u117 117),(R (R Z1072 u86 86) u117 117)⟩,⟨Z2180,Z6264,Z2180,Z2180⟩,⟨Z3331,Z7151,Z3331,Z3331⟩⟩,⟨⟨(R u7 Z313 7),(R (R (R Z5231 u86 86) u93 93) u117 117),(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R Z1339 u94 94),Z5651,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2402,Z6524,Z2402,Z2402⟩,⟨Z3666,Z7548,Z3666,Z3666⟩⟩,⟨⟨(R Z540 u76 76),(R Z5318 u107 107),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1605 u93 93),Z5788,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z6751,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,Z3884⟩,⟨⟨(R u12 Z775 12),(R Z5434 u107 107),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1885,Z6008,Z1885,Z1885⟩,⟨(R u121 Z2957 121),Z6880,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4630⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5020,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1141 7),(R (R Z5557 u93 93) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2243,(R Z6336 u80 80),Z2243,Z2243⟩,⟨Z3385,Z7208,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z5250 u86 86) u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1391,(R Z5671 u100 100),Z1391,Z1391⟩,⟨(R (R Z2452 u103 103) u107 107),Z6586,(R (R Z2452 u103 103) u107 107),(R (R Z2452 u103 103) u107 107)⟩,⟨Z3754,Z7656,Z3754,Z3754⟩⟩,⟨⟨Z599,(R Z5337 u93 93),Z599,Z599⟩,⟨(R u65 Z1692 65),Z5817,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2828,(R Z6787 u80 80),Z2828,Z2828⟩,(R (R Z4218 u86 86) u107 107)⟩,⟨⟨Z882,(R Z5453 u100 100),Z882,Z882⟩,⟨(R u104 Z1951 104),(R Z6062 u28 28),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u57 Z3022 57),Z6905,(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4724⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5195 u86 86),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1177,(R (R Z5582 u93 93) u117 117),Z1177,Z1177⟩,⟨Z2259,Z6400,Z2259,Z2259⟩,⟨Z3500,Z7266,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z421 65),(R Z5276 u86 86),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1461,(R Z5691 u100 100),Z1461,Z1461⟩,⟨(R u121 Z2547 121),Z6652,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3803,(R Z7744 u28 28),Z3803,Z3803⟩⟩,⟨⟨Z652,Z5375,Z652,Z652⟩,⟨Z1736,(R Z5864 u117 117),Z1736,Z1736⟩,⟨(R (R Z2872 u103 103) u117 117),Z6815,(R (R Z2872 u103 103) u117 117),(R (R Z2872 u103 103) u117 117)⟩,(R Z4353 u117 117)⟩,⟨⟨(R u84 Z952 84),Z5493,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1993 7),Z6126,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7037,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,Z4939⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4967 u93 93) u100 100),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5518 u93 93),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u121 Z2119 121),Z6212,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3259 u128 128),Z7099,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z267,(R (R Z5218 u86 86) u117 117),Z267,Z267⟩,⟨(R u57 Z1254 57),(R (R Z5621 u107 107) u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2346,Z6478,Z2346,Z2346⟩,⟨Z3613,(R Z7464 u80 80),Z3613,Z3613⟩⟩,⟨⟨Z486,(R (R Z5303 u86 86) u117 117),Z486,Z486⟩,⟨Z1579,Z5765,Z1579,Z1579⟩,⟨(R u116 Z2642 116),Z6731,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3860,Z7819,Z3860,Z3860⟩⟩,⟨⟨(R u7 Z720 7),(R Z5418 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),Z5984,(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,⟨(R u57 Z2940 57),Z6856,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4420 u93 93)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4993 u100 100) u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1077,(R (R Z5542 u93 93) u107 107),Z1077,Z1077⟩,⟨Z2187,Z6292,Z2187,Z2187⟩,⟨Z3339,Z7180,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z5235 u86 86) u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1363 u28 28),(R Z5657 u100 100),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2413,(R Z6542 u28 28),Z2413,Z2413⟩,⟨Z3707,(R Z7589 u28 28),Z3707,Z3707⟩⟩,⟨⟨(R Z545 u107 107),Z5324,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1614,(R Z5795 u107 107),Z1614,Z1614⟩,⟨(R u116 (R Z2713 u100 100) 116),Z6757,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,Z3967⟩,⟨⟨(R u1 Z814 1),(R Z5439 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1895,Z6020,Z1895,Z1895⟩,⟨(R u121 Z2961 121),Z6887,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4646⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5026 u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1148 7),(R Z5565 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2247,Z6356,Z2247,Z2247⟩,⟨Z3425,Z7220,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z5254 u86 86) u100 100) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1424,(R (R Z5675 u100 100) u107 107),Z1424,Z1424⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z6604,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3762,Z7669,Z3762,Z3762⟩⟩,⟨⟨Z618,Z5347,Z618,Z618⟩,⟨(R u65 Z1700 65),Z5829,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2834,Z6794,Z2834,Z2834⟩,(R Z4228 u86 86)⟩,⟨⟨Z899,(R Z5469 u117 117),Z899,Z899⟩,⟨Z1956,Z6074,Z1956,Z1956⟩,⟨(R u57 Z3032 57),Z6910,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R Z4923 u86 86) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5200 u86 86),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1202,(R Z5587 u100 100),Z1202,Z1202⟩,⟨Z2280,(R Z6412 u28 28),Z2280,Z2280⟩,⟨Z3517,Z7275,Z3517,Z3517⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5282 u86 86) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5699 u100 100),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6690,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3823,(R Z7753 u28 28),Z3823,Z3823⟩⟩,⟨⟨Z657,Z5380,Z657,Z657⟩,⟨Z1756,(R Z5871 u117 117),Z1756,Z1756⟩,⟨(R Z2876 u103 103),Z6825,(R Z2876 u103 103),(R Z2876 u103 103)⟩,(R Z4371 u93 93)⟩,⟨⟨(R u84 Z999 84),Z5497,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u104 Z2070 104),Z6142,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7042,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,Z4947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4973 u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1034,(R (R Z5522 u93 93) u100 100),Z1034,Z1034⟩,⟨(R (R Z2157 u46 46) u58 58),Z6232,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3319,(R Z7128 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z288,(R (R (R Z5223 u86 86) u93 93) u100 100),Z288,Z288⟩,⟨(R u121 Z1276 121),Z5631,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2384 126),(R Z6496 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3644,(R Z7471 u80 80),Z3644,Z3644⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z5307 u86 86) u117 117),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1588,Z5780,Z1588,Z1588⟩,⟨(R u116 Z2647 116),Z6740,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3864⟩,⟨⟨(R u71 Z742 71),(R Z5423 u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1827,(R Z5992 u28 28),Z1827,Z1827⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6862,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R Z4478 u100 100) u107 107)⟩⟩,⟨⟨⟨Z35,(R Z4999 u100 100),Z35,Z35⟩,⟨Z1082,(R Z5548 u93 93),Z1082,Z1082⟩,⟨Z2200,(R Z6308 u80 80),Z2200,Z2200⟩,⟨Z3353,(R (R Z7192 u28 28) u80 80),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z325 71),(R Z5242 u86 86),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1372,(R (R Z5663 u100 100) u107 107),Z1372,Z1372⟩,⟨Z2426,(R Z6554 u28 28),Z2426,Z2426⟩,⟨Z3716,(R Z7594 u28 28),Z3716,Z3716⟩⟩,⟨⟨(R u12 Z551 12),(R Z5329 u93 93),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R Z5805 u107 107),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6769 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4191 u86 86)⟩,⟨⟨(R u65 Z849 65),(R Z5444 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1920 u103 103) u117 117),Z6032,(R (R Z1920 u103 103) u117 117),(R (R Z1920 u103 103) u117 117)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6891 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4666⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5044,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1163 71),(R Z5574 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u12 Z2251 12),Z6368,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3443,Z7241,Z3443,Z3443⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z5259 u86 86) u107 107),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u84 Z1431 84),(R (R Z5679 u100 100) u107 107),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2503 u80 80) u128 128),Z6620,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3778,Z7708,Z3778,Z3778⟩⟩,⟨⟨Z625,(R Z5353 u100 100),Z625,Z625⟩,⟨Z1706,Z5836,Z1706,Z1706⟩,⟨Z2839,Z6802,Z2839,Z2839⟩,(R Z4248 u86 86)⟩,⟨⟨(R Z915 u86 86),(R Z5474 u107 107),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u104 Z1962 104),Z6092,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u121 Z3048 121),(R Z6961 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R Z4928 u86 86) u107 107)⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R Z5204 u86 86) u117 117),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R Z1207 u20 20),(R Z5593 u100 100),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),Z6424,(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3545,(R Z7415 u80 80),Z3545,Z3545⟩⟩,⟨⟨(R u12 Z444 12),(R Z5287 u86 86),(R u12 Z444 12),(R u12 Z444 12)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5706 u100 100),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u116 Z2589 116),Z6713,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3827,Z7772,Z3827,Z3827⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5384 u107 107),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R Z1761 u100 100),Z5958,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6832,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R (R Z4388 u93 93) u107 107)⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),(R Z5503 u117 117),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u104 (R (R Z2077 u100 100) u103 103) 104),Z6168,(R u104 (R (R Z2077 u100 100) u103 103) 104),(R u104 (R (R Z2077 u100 100) u103 103) 104)⟩,⟨(R u126 Z3205 126),Z7049,(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z4952 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4978 u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1046,(R (R Z5526 u93 93) u100 100),Z1046,Z1046⟩,⟨Z2166,Z6248,Z2166,Z2166⟩,⟨Z3324,(R Z7134 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R Z296 u86 86),(R (R Z5227 u86 86) u93 93),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u30 Z1305 30),Z5644,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u126 Z2391 126),Z6506,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3656,Z7508,Z3656,Z3656⟩⟩,⟨⟨(R u12 Z499 12),(R Z5312 u86 86),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R Z1600 u93 93),(R Z5784 u117 117),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2658,Z6745,Z2658,Z2658⟩,Z3880⟩,⟨⟨(R u71 Z749 71),(R Z5429 u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1844 u40 40) u52 52),Z6000,(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R u121 Z2952 121),Z6868,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4590 u107 107)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5012 u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1132 7),(R (R Z5553 u93 93) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2213,(R Z6320 u80 80),Z2213,Z2213⟩,⟨Z3378,Z7203,Z3378,Z3378⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R Z5246 u86 86),(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨Z1379,(R Z5667 u100 100),Z1379,Z1379⟩,⟨Z2437,(R Z6568 u28 28),Z2437,Z2437⟩,⟨Z3735,Z7636,Z3735,Z3735⟩⟩,⟨⟨(R u12 Z559 12),(R Z5333 u93 93),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u1 Z1663 1),(R Z5810 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2821 u86 86) u117 117),(R Z6782 u80 80),(R (R Z2821 u86 86) u117 117),(R (R Z2821 u86 86) u117 117)⟩,(R (R Z4199 u86 86) u93 93)⟩,⟨⟨(R u65 Z856 65),(R Z5449 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1924,Z6048,Z1924,Z1924⟩,⟨Z3018,Z6897,Z3018,Z3018⟩,Z4706⟩⟩,⟨⟨⟨Z88,(R Z5052 u117 117),Z88,Z88⟩,⟨(R u71 Z1171 71),(R Z5578 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u12 Z2255 12),Z6376,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3472,(R Z7253 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u1 Z398 1),(R Z5270 u86 86),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1443 u76 76),(R Z5684 u100 100),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u57 Z2515 57),Z6638,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3786,(R Z7734 u28 28),Z3786,Z3786⟩⟩,⟨⟨Z647,(R Z5361 u100 100),Z647,Z647⟩,⟨Z1724,Z5852,Z1724,Z1724⟩,⟨Z2851,(R Z6808 u28 28),Z2851,Z2851⟩,Z4255⟩,⟨⟨(R Z940 u20 20),(R Z5480 u107 107),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1969,(R Z6112 u80 80),Z1969,Z1969⟩,⟨Z3071,(R Z6994 u28 28),Z3071,Z3071⟩,(R (R Z4933 u86 86) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5208 u86 86) u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1225 84),(R Z5608 u107 107),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2310,Z6448,Z2310,Z2310⟩,⟨Z3550,(R (R Z7444 u28 28) u80 80),Z3550,Z3550⟩⟩,⟨⟨(R u12 Z456 12),(R Z5292 u86 86),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1553,Z5741,Z1553,Z1553⟩,⟨Z2611,Z6718,Z2611,Z2611⟩,⟨Z3833,Z7791,Z3833,Z3833⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z5390,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1768,Z5968,Z1768,Z1768⟩,⟨(R u116 (R u104 Z2910 104) 116),(R Z6840 u28 28),(R u116 (R u104 Z2910 104) 116),(R u116 (R u104 Z2910 104) 116)⟩,(R Z4402 u93 93)⟩,⟨⟨(R u84 Z1007 84),Z5508,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z2083,Z6184,Z2083,Z2083⟩,⟨Z3231,(R Z7071 u80 80),Z3231,Z3231⟩,Z4958⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4964,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1013 84),(R Z5515 u93 93),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u57 Z2099 57),Z6202,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3255,(R Z7079 u80 80),Z3255,Z3255⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5213 u86 86) u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 Z1239 57),Z5616,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2342,Z6464,Z2342,Z2342⟩,⟨Z3608,(R (R Z7452 u28 28) u80 80),Z3608,Z3608⟩⟩,⟨⟨Z483,(R (R Z5299 u86 86) u117 117),Z483,Z483⟩,⟨Z1574,(R Z5758 u107 107),Z1574,Z1574⟩,⟨(R Z2637 u52 52),Z6724,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3854,Z7804,Z3854,Z3854⟩⟩,⟨⟨(R u7 Z714 7),Z5410,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1791,Z5978,Z1791,Z1791⟩,⟨(R u104 Z2920 104),Z6848,(R u104 Z2920 104),(R u104 Z2920 104)⟩,(R (R Z4408 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4990,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z1073 u86 86) u93 93) u117 117),(R (R Z5531 u93 93) u100 100),(R (R (R Z1073 u86 86) u93 93) u117 117),(R (R (R Z1073 u86 86) u93 93) u117 117)⟩,⟨Z2183,Z6268,Z2183,Z2183⟩,⟨Z3333,Z7154,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z5232 u86 86) u93 93),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1340 u94 94),Z5652,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2404,Z6532,Z2404,Z2404⟩,⟨Z3668,(R Z7568 u28 28),Z3668,Z3668⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z5321,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1606,(R Z5790 u107 107),Z1606,Z1606⟩,⟨(R u116 (R u84 Z2705 84) 116),Z6753,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,Z3885⟩,⟨⟨(R u12 Z777 12),Z5435,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1888,Z6014,Z1888,Z1888⟩,⟨(R u121 Z2958 121),Z6884,(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4632⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5021 u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1143 7),(R (R Z5558 u93 93) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2244,(R Z6340 u80 80),Z2244,Z2244⟩,⟨Z3386,Z7211,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z5251 u86 86) u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1393,(R (R Z5672 u100 100) u107 107),Z1393,Z1393⟩,⟨(R (R Z2453 u103 103) u107 107),Z6592,(R (R Z2453 u103 103) u107 107),(R (R Z2453 u103 103) u107 107)⟩,⟨Z3756,Z7659,Z3756,Z3756⟩⟩,⟨⟨Z602,(R Z5338 u93 93),Z602,Z602⟩,⟨(R u65 Z1694 65),Z5821,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2829,(R Z6789 u80 80),Z2829,Z2829⟩,(R (R Z4220 u86 86) u107 107)⟩,⟨⟨Z883,(R Z5460 u117 117),Z883,Z883⟩,⟨(R u104 Z1952 104),Z6068,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u57 Z3029 57),Z6906,(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4732⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5196 u86 86) u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1182,(R (R Z5583 u93 93) u117 117),Z1182,Z1182⟩,⟨(R u12 Z2260 12),Z6404,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3501,Z7268,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5277 u86 86) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1473 u61 61),(R Z5692 u100 100),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u121 Z2548 121),Z6658,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3805,(R Z7747 u28 28),Z3805,Z3805⟩⟩,⟨⟨Z653,Z5376,Z653,Z653⟩,⟨Z1743,Z5866,Z1743,Z1743⟩,⟨(R Z2873 u117 117),Z6818,(R Z2873 u117 117),(R Z2873 u117 117)⟩,(R Z4354 u117 117)⟩,⟨⟨Z969,Z5494,Z969,Z969⟩,⟨(R u7 Z1995 7),Z6128,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u116 Z3117 116),(R Z7038 u80 80),(R u116 Z3117 116),(R u116 Z3117 116)⟩,(R Z4940 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4969 u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1017 84),(R Z5519 u93 93),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u121 Z2126 121),Z6218,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3260 u128 128),Z7106,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z268,(R Z5219 u86 86),Z268,Z268⟩,⟨(R u121 Z1265 121),(R Z5622 u107 107),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u126 Z2377 126),Z6484,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3633,(R Z7465 u80 80),Z3633,Z3633⟩⟩,⟨⟨(R Z487 u76 76),(R Z5304 u86 86),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1584,Z5772,Z1584,Z1584⟩,⟨(R u116 Z2644 116),(R Z6733 u80 80),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3861,Z7827,Z3861,Z3861⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5419 u93 93) u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1817 u103 103) u107 107),Z5986,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u57 Z2945 57),Z6857,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4453 u117 117)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4994 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u30 Z1078 30),(R Z5544 u93 93),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2188,(R Z6296 u80 80),Z2188,Z2188⟩,⟨Z3341,Z7181,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z320 71),(R Z5237 u86 86),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1364 u28 28),(R Z5658 u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2415,(R Z6544 u28 28),Z2415,Z2415⟩,⟨Z3708,(R Z7590 u28 28),Z3708,Z3708⟩⟩,⟨⟨(R u12 Z547 12),Z5326,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1637,(R Z5796 u107 107),Z1637,Z1637⟩,⟨Z2735,Z6758,Z2735,Z2735⟩,(R Z4056 u86 86)⟩,⟨⟨(R u1 Z817 1),Z5440,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1897,Z6026,Z1897,Z1897⟩,⟨(R u121 Z2962 121),Z6888,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4648⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5027 u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1149 7),(R Z5571 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2248,Z6360,Z2248,Z2248⟩,⟨Z3427,Z7227,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z5255 u86 86) u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1425 84),(R (R (R Z5676 u100 100) u107 107) u117 117),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u104 Z2482 104),Z6614,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3763,(R Z7689 u28 28),Z3763,Z3763⟩⟩,⟨⟨Z620,(R Z5348 u117 117),Z620,Z620⟩,⟨(R u65 Z1701 65),Z5831,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2836,Z6795,Z2836,Z2836⟩,(R Z4235 u86 86)⟩,⟨⟨(R u84 Z904 84),Z5470,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1957,Z6076,Z1957,Z1957⟩,⟨(R u57 Z3034 57),Z6913,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4924 u86 86)⟩⟩,⟨⟨⟨Z141,(R Z5201 u86 86),Z141,Z141⟩,⟨(R Z1203 u20 20),(R Z5588 u100 100),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2289 u100 100) u107 107),Z6416,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3519,(R Z7322 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5283 u86 86) u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5701 u100 100),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6698,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3824,(R Z7763 u28 28),Z3824,Z3824⟩⟩,⟨⟨Z663,Z5381,Z663,Z663⟩,⟨Z1758,Z5872,Z1758,Z1758⟩,⟨(R (R Z2877 u103 103) u117 117),Z6826,(R (R Z2877 u103 103) u117 117),(R (R Z2877 u103 103) u117 117)⟩,(R (R Z4374 u93 93) u100 100)⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),Z5498,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u104 Z2071 104),Z6144,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u126 Z3197 126),(R Z7043 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩,Z4949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4975 u93 93) u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1038,(R (R (R Z5523 u93 93) u100 100) u107 107),Z1038,Z1038⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6236 u80 80),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3320,(R Z7129 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z291,(R (R Z5224 u86 86) u93 93),Z291,Z291⟩,⟨(R u121 Z1277 121),Z5638,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2386 126),Z6500,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3645,Z7489,Z3645,Z3645⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z5309 u86 86) u117 117),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1589,Z5781,Z1589,Z1589⟩,⟨(R u116 Z2649 116),Z6741,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3866⟩,⟨⟨(R u71 Z745 71),(R Z5425 u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1833,Z5994,Z1833,Z1833⟩,⟨(R u121 Z2949 121),Z6863,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4486 u100 100)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5000 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u30 Z1087 30),(R Z5549 u93 93),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2207,(R (R Z6310 u28 28) u80 80),Z2207,Z2207⟩,⟨Z3372,(R Z7194 u80 80),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z5243 u86 86) u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1373,(R Z5664 u100 100),Z1373,Z1373⟩,⟨Z2427,(R Z6556 u28 28),Z2427,Z2427⟩,⟨Z3719,Z7605,Z3719,Z3719⟩⟩,⟨⟨(R u12 Z553 12),(R Z5330 u93 93),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5806 u107 107),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u126 Z2809 126),Z6775,(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4192 u86 86)⟩,⟨⟨(R u65 Z851 65),(R (R Z5445 u100 100) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1921 u103 103) u117 117),Z6036,(R (R Z1921 u103 103) u117 117),(R (R Z1921 u103 103) u117 117)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6892,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4693 u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5047 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1165 71),(R Z5575 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u12 Z2252 12),Z6370,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3446,(R Z7248 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z387,(R (R Z5264 u86 86) u117 117),Z387,Z387⟩,⟨Z1433,(R Z5680 u100 100),Z1433,Z1433⟩,⟨Z2507,Z6626,Z2507,Z2507⟩,⟨Z3780,Z7712,Z3780,Z3780⟩⟩,⟨⟨Z629,(R (R Z5354 u100 100) u107 107),Z629,Z629⟩,⟨Z1712,Z5837,Z1712,Z1712⟩,⟨Z2840,Z6805,Z2840,Z2840⟩,(R Z4249 u86 86)⟩,⟨⟨Z917,(R Z5475 u107 107),Z917,Z917⟩,⟨(R u104 Z1963 104),Z6100,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 Z3055 121),Z6978,(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R Z4929 u86 86)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5205 u86 86),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1213 84),(R (R Z5594 u100 100) u117 117),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),Z6428,(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3546,(R Z7416 u80 80),Z3546,Z3546⟩⟩,⟨⟨(R u12 Z452 12),(R (R Z5288 u86 86) u117 117),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5707 u100 100),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u116 Z2598 116),Z6714,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3828,Z7775,Z3828,Z3828⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z5385 u107 107),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R Z1762 u100 100),Z5960,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R (R Z2902 u40 40) u54 54) u64 64),Z6835,(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R (R Z2902 u40 40) u54 54) u64 64)⟩,(R Z4390 u93 93)⟩,⟨⟨(R u84 Z1004 84),(R Z5504 u117 117),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u104 (R (R Z2078 u100 100) u103 103) 104),Z6172,(R u104 (R (R Z2078 u100 100) u103 103) 104),(R u104 (R (R Z2078 u100 100) u103 103) 104)⟩,⟨(R u126 Z3207 126),Z7050,(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R Z4954 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4979 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1047,(R (R Z5527 u93 93) u100 100),Z1047,Z1047⟩,⟨Z2173,Z6252,Z2173,Z2173⟩,⟨Z3325,Z7145,Z3325,Z3325⟩⟩,⟨⟨(R Z297 u86 86),(R (R Z5228 u86 86) u93 93),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1322,Z5646,Z1322,Z1322⟩,⟨(R u126 Z2393 126),Z6508,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3658,Z7518,Z3658,Z3658⟩⟩,⟨⟨(R u12 Z500 12),(R Z5313 u93 93),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R Z1601 u93 93),(R Z5785 u117 117),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2665,Z6748,Z2665,Z2665⟩,Z3881⟩,⟨⟨(R u71 Z751 71),(R Z5430 u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1871,Z6002,Z1871,Z1871⟩,⟨(R u121 Z2953 121),Z6870,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4594 u107 107)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5015,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1135 7),(R (R Z5554 u93 93) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2214,(R Z6324 u80 80),Z2214,Z2214⟩,⟨Z3380,Z7204,Z3380,Z3380⟩⟩,⟨⟨Z334,(R (R Z5247 u86 86) u100 100),Z334,Z334⟩,⟨Z1384,(R (R Z5668 u100 100) u117 117),Z1384,Z1384⟩,⟨(R (R Z2448 u103 103) u107 107),Z6572,(R (R Z2448 u103 103) u107 107),(R (R Z2448 u103 103) u107 107)⟩,⟨Z3737,Z7639,Z3737,Z3737⟩⟩,⟨⟨(R u12 Z561 12),(R Z5334 u93 93),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u1 Z1666 1),(R (R Z5812 u107 107) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2825,(R (R Z6783 u28 28) u80 80),Z2825,Z2825⟩,(R (R Z4200 u86 86) u93 93)⟩,⟨⟨Z859,(R (R Z5450 u100 100) u117 117),Z859,Z859⟩,⟨Z1931,Z6052,Z1931,Z1931⟩,⟨(R u57 Z3019 57),Z6898,(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4707⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5055,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1172 71),(R Z5579 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2256,Z6380,Z2256,Z2256⟩,⟨Z3489,(R Z7254 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u1 Z404 1),(R Z5271 u86 86),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u30 Z1449 30),(R Z5685 u100 100),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R u57 Z2516 57),Z6640,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3787,(R Z7737 u28 28),Z3787,Z3787⟩⟩,⟨⟨(R Z649 u93 93),(R Z5362 u100 100),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1726,Z5854,Z1726,Z1726⟩,⟨Z2856,Z6810,Z2856,Z2856⟩,(R Z4259 u93 93)⟩,⟨⟨(R Z942 u20 20),(R Z5484 u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1975,Z6116,Z1975,Z1975⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7009,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,(R Z4934 u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5209 u86 86),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1226 84),Z5611,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6452,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3572,(R (R Z7445 u28 28) u80 80),Z3572,Z3572⟩⟩,⟨⟨Z459,(R Z5293 u86 86),Z459,Z459⟩,⟨Z1554,(R Z5748 u117 117),Z1554,Z1554⟩,⟨Z2613,Z6719,Z2613,Z2613⟩,⟨Z3835,Z7793,Z3835,Z3835⟩⟩,⟨⟨Z705,Z5396,Z705,Z705⟩,⟨Z1771,(R Z5970 u80 80),Z1771,Z1771⟩,⟨(R u116 Z2911 116),(R Z6841 u28 28),(R u116 Z2911 116),(R u116 Z2911 116)⟩,(R Z4403 u93 93)⟩,⟨⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5509 u93 93) u100 100),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u57 Z2086 57),Z6188,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7072 u28 28) u80 80),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,Z4960⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4965,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5516 u93 93),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u121 Z2115 121),Z6204,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3257,(R Z7085 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5214 u86 86),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u57 Z1242 57),(R Z5619 u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2344,Z6468,Z2344,Z2344⟩,⟨Z3609,(R Z7461 u80 80),Z3609,Z3609⟩⟩,⟨⟨Z484,(R Z5301 u86 86),Z484,Z484⟩,⟨Z1577,(R Z5759 u107 107),Z1577,Z1577⟩,⟨(R Z2638 u52 52),Z6727,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3858,Z7812,Z3858,Z3858⟩⟩,⟨⟨(R u7 Z716 7),Z5411,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),Z5980,(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨(R u116 (R u104 Z2923 104) 116),Z6849,(R u116 (R u104 Z2923 104) 116),(R u116 (R u104 Z2923 104) 116)⟩,(R Z4416 u93 93)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4991 u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R Z1074 u86 86) u93 93) u117 117),(R Z5532 u93 93),(R (R (R Z1074 u86 86) u93 93) u117 117),(R (R (R Z1074 u86 86) u93 93) u117 117)⟩,⟨Z2185,Z6272,Z2185,Z2185⟩,⟨Z3335,Z7155,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z5233 u86 86) u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1341,(R Z5653 u100 100),Z1341,Z1341⟩,⟨Z2407,(R Z6536 u28 28),Z2407,Z2407⟩,⟨Z3670,(R Z7578 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z5322,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u30 Z1608 30),(R (R Z5792 u107 107) u117 117),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z6754 u28 28),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,Z3951⟩,⟨⟨Z782,Z5437,Z782,Z782⟩,⟨Z1893,Z6016,Z1893,Z1893⟩,⟨(R u121 Z2959 121),Z6885,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4633 u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5023 u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1145 7),(R Z5561 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2245,(R Z6348 u80 80),Z2245,Z2245⟩,⟨Z3388,(R Z7217 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z5252 u86 86) u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1421,(R (R Z5673 u100 100) u107 107),Z1421,Z1421⟩,⟨Z2454,Z6600,Z2454,Z2454⟩,⟨Z3757,Z7660,Z3757,Z3757⟩⟩,⟨⟨Z609,(R Z5339 u93 93),Z609,Z609⟩,⟨(R u65 Z1695 65),Z5827,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2830,(R Z6790 u80 80),Z2830,Z2830⟩,(R Z4221 u86 86)⟩,⟨⟨(R Z885 u20 20),(R Z5464 u107 107),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u104 Z1953 104),Z6070,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u57 Z3030 57),(R Z6907 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4921 u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5197 u86 86),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1197,(R Z5585 u93 93),Z1197,Z1197⟩,⟨(R u12 Z2261 12),Z6408,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3503,Z7269,Z3503,Z3503⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5279 u86 86) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5697 u100 100),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2560,Z6664,Z2560,Z2560⟩,⟨Z3806,(R Z7750 u28 28),Z3806,Z3806⟩⟩,⟨⟨Z654,Z5377,Z654,Z654⟩,⟨Z1746,Z5868,Z1746,Z1746⟩,⟨(R (R Z2874 u103 103) u117 117),Z6821,(R (R Z2874 u103 103) u117 117),(R (R Z2874 u103 103) u117 117)⟩,(R Z4355 u117 117)⟩,⟨⟨(R u84 Z997 84),(R Z5495 u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1996 7),Z6136,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z3120 u128 128),Z7039,(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R Z4943 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4970 u93 93) u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1023,(R Z5520 u93 93),Z1023,Z1023⟩,⟨(R u121 Z2128 121),Z6220,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3261 u128 128),Z7110,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z269,(R Z5221 u86 86),Z269,Z269⟩,⟨(R u121 Z1270 121),(R Z5624 u107 107),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u126 Z2380 126),Z6492,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3641,(R Z7468 u80 80),Z3641,Z3641⟩⟩,⟨⟨(R Z488 u76 76),(R Z5305 u86 86),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1585,Z5777,Z1585,Z1585⟩,⟨(R u116 Z2645 116),Z6737,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3862,Z7829,Z3862,Z3862⟩⟩,⟨⟨(R u7 Z723 7),(R Z5421 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1820,Z5988,Z1820,Z1820⟩,⟨(R u57 Z2946 57),Z6859,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4465⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4996 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1079,(R Z5545 u93 93),Z1079,Z1079⟩,⟨Z2194,(R Z6300 u80 80),Z2194,Z2194⟩,⟨Z3351,Z7184,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z5238 u86 86) u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1365 u28 28),(R (R Z5659 u100 100) u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2418,(R Z6546 u28 28),Z2418,Z2418⟩,⟨Z3712,(R Z7591 u28 28),Z3712,Z3712⟩⟩,⟨⟨(R u12 Z548 12),(R Z5327 u93 93),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z5800 u107 107),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6760,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4068 u93 93)⟩,⟨⟨(R u1 Z823 1),Z5441,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1902,Z6028,Z1902,Z1902⟩,⟨(R u121 Z2963 121),Z6889,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4650⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5031,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1158 71),(R Z5572 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u12 Z2249 12),(R Z6362 u28 28),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3428,(R Z7228 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z5256 u86 86) u100 100),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1427,(R (R Z5677 u100 100) u107 107),Z1427,Z1427⟩,⟨(R u104 Z2485 104),Z6616,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3775,(R Z7690 u28 28),Z3775,Z3775⟩⟩,⟨⟨Z621,Z5350,Z621,Z621⟩,⟨(R u65 Z1703 65),(R Z5832 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2837,Z6798,Z2837,Z2837⟩,(R Z4236 u86 86)⟩,⟨⟨(R u84 Z905 84),Z5471,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1960,Z6080,Z1960,Z1960⟩,⟨(R u121 Z3045 121),(R Z6942 u80 80),(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R (R Z4925 u86 86) u100 100)⟩⟩,⟨⟨⟨(R u12 Z152 12),(R Z5202 u86 86),(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R Z1205 u20 20),(R (R Z5589 u100 100) u107 107),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),Z6418,(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨Z3521,(R Z7407 u80 80),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5284 u86 86) u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R (R Z5703 u100 100) u117 117),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6700,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3825,(R Z7765 u28 28),Z3825,Z3825⟩⟩,⟨⟨Z683,(R Z5382 u107 107),Z683,Z683⟩,⟨(R Z1759 u100 100),Z5954,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2878,(R Z6829 u28 28),Z2878,Z2878⟩,(R (R Z4376 u93 93) u100 100)⟩,⟨⟨(R u84 Z1001 84),(R Z5499 u117 117),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u104 Z2072 104),Z6148,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u126 Z3198 126),Z7045,(R u126 Z3198 126),(R u126 Z3198 126)⟩,Z4950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4976 u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1041,(R (R Z5524 u93 93) u100 100),Z1041,Z1041⟩,⟨(R Z2160 u58 58),Z6240,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3321,(R Z7130 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z5225 u86 86) u93 93),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1282 u93 93),Z5642,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u126 Z2388 126),Z6502,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3649,(R Z7491 u28 28),Z3649,Z3649⟩⟩,⟨⟨Z493,(R Z5310 u86 86),Z493,Z493⟩,⟨Z1597,Z5782,Z1597,Z1597⟩,⟨Z2651,Z6742,Z2651,Z2651⟩,Z3868⟩,⟨⟨(R u71 Z746 71),(R Z5426 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1839 u40 40) u52 52),Z5996,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R u121 Z2950 121),Z6865,(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4526⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5001 u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1088,(R Z5550 u93 93),Z1088,Z1088⟩,⟨Z2210,(R (R Z6312 u28 28) u80 80),Z2210,Z2210⟩,⟨Z3373,(R Z7195 u80 80),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z328 71),(R Z5244 u86 86),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1375,(R Z5665 u100 100),Z1375,Z1375⟩,⟨Z2430,(R Z6560 u28 28),Z2430,Z2430⟩,⟨Z3721,Z7608,Z3721,Z3721⟩⟩,⟨⟨(R u12 Z555 12),(R (R Z5331 u93 93) u107 107),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R Z5807 u107 107) u117 117),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R u126 Z2812 126),(R Z6779 u80 80),(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4196 u86 86)⟩,⟨⟨(R u65 Z853 65),(R Z5447 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1922 u117 117),Z6040,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6894,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4695 u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5048,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1167 71),(R Z5576 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2253,Z6372,Z2253,Z2253⟩,⟨Z3447,(R Z7249 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u1 Z389 1),(R Z5267 u86 86),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1435 84),(R Z5682 u100 100),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u57 Z2509 57),Z6628,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3782,Z7714,Z3782,Z3782⟩⟩,⟨⟨Z632,(R Z5355 u100 100),Z632,Z632⟩,⟨Z1715,Z5841,Z1715,Z1715⟩,⟨Z2848,Z6806,Z2848,Z2848⟩,(R Z4252 u86 86)⟩,⟨⟨Z932,(R Z5476 u107 107),Z932,Z932⟩,⟨(R u104 Z1965 104),Z6104,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u121 Z3057 121),Z6988,(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R Z4931 u86 86)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z5206 u86 86),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u84 Z1215 84),(R Z5596 u100 100),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R Z2294 u76 76) u100 100),Z6434,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3547,(R Z7436 u80 80),Z3547,Z3547⟩⟩,⟨⟨(R u12 Z453 12),(R Z5290 u86 86),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5713 u117 117),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u116 Z2599 116),(R Z6716 u80 80),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3829,Z7778,Z3829,Z3829⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z5387 u107 107),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R Z1764 u100 100),Z5962,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),Z6836,(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64)⟩,(R Z4392 u93 93)⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),(R Z5505 u117 117),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u104 (R (R Z2079 u100 100) u103 103) 104),(R Z6176 u80 80),(R u104 (R (R Z2079 u100 100) u103 103) 104),(R u104 (R (R Z2079 u100 100) u103 103) 104)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z7068 u80 80),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩,Z4956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4983,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1049,(R (R (R Z5528 u93 93) u100 100) u117 117),Z1049,Z1049⟩,⟨Z2175,(R Z6256 u28 28),Z2175,Z2175⟩,⟨Z3326,Z7146,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z5229 u86 86) u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1336 u94 94),(R Z5647 u117 117),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u126 Z2394 126),Z6512,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3661,Z7539,Z3661,Z3661⟩⟩,⟨⟨(R u12 Z503 12),(R Z5315 u100 100),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R Z1602 u93 93),Z5786,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z6749 u80 80),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,Z3882⟩,⟨⟨(R Z754 u80 80),(R Z5431 u100 100),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1876,Z6004,Z1876,Z1876⟩,⟨(R u121 Z2954 121),Z6871,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4610 u107 107)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5016,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1137 7),(R (R (R Z5555 u93 93) u107 107) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2215,(R Z6328 u80 80),Z2215,Z2215⟩,⟨Z3382,(R Z7205 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z5248 u86 86) u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1389,(R Z5669 u100 100),Z1389,Z1389⟩,⟨(R (R Z2449 u103 103) u107 107),Z6576,(R (R Z2449 u103 103) u107 107),(R (R Z2449 u103 103) u107 107)⟩,⟨Z3738,(R Z7645 u28 28),Z3738,Z3738⟩⟩,⟨⟨(R u12 Z564 12),(R Z5335 u93 93),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u1 Z1672 1),(R Z5814 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2826,(R Z6785 u80 80),Z2826,Z2826⟩,(R (R Z4206 u86 86) u100 100)⟩,⟨⟨Z864,(R Z5451 u100 100),Z864,Z864⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6056,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z3020 57),Z6900,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4709 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5193 u86 86),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1174 71),(R Z5580 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u12 Z2257 12),Z6386,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3491,(R Z7256 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5273 u86 86) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u30 Z1450 30),(R Z5686 u100 100),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u57 Z2518 57),Z6642,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3789,(R Z7740 u28 28),Z3789,Z3789⟩⟩,⟨⟨(R Z650 u93 93),Z5372,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1729,(R Z5859 u117 117),Z1729,Z1729⟩,⟨Z2860,Z6811,Z2860,Z2860⟩,(R Z4260 u93 93)⟩,⟨⟨Z943,Z5487,Z943,Z943⟩,⟨(R u7 Z1990 7),Z6120,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7012,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,(R Z4936 u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5210 u86 86) u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1228,Z5612,Z1228,Z1228⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6454 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3574,(R (R Z7446 u28 28) u80 80),Z3574,Z3574⟩⟩,⟨⟨Z472,(R Z5296 u86 86),Z472,Z472⟩,⟨Z1557,(R Z5754 u107 107),Z1557,Z1557⟩,⟨Z2632,Z6720,Z2632,Z2632⟩,⟨Z3837,Z7799,Z3837,Z3837⟩⟩,⟨⟨(R u7 Z707 7),Z5401,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1773,(R Z5972 u80 80),Z1773,Z1773⟩,⟨(R u104 Z2914 104),(R Z6844 u28 28),(R u104 Z2914 104),(R u104 Z2914 104)⟩,(R Z4404 u93 93)⟩,⟨⟨(R u84 Z1010 84),(R Z5511 u93 93),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u57 Z2089 57),Z6192,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7074 u80 80),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,Z4961⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4966 u93 93),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R Z5517 u93 93) u117 117),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u121 Z2117 121),Z6208,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3258 u128 128),(R Z7097 u28 28),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z247,(R Z5216 u86 86),Z247,Z247⟩,⟨(R u57 Z1248 57),(R Z5620 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2345,Z6472,Z2345,Z2345⟩,⟨Z3610,(R Z7462 u80 80),Z3610,Z3610⟩⟩,⟨⟨Z485,(R Z5302 u86 86),Z485,Z485⟩,⟨Z1578,(R Z5760 u107 107),Z1578,Z1578⟩,⟨(R u116 Z2640 116),Z6728,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3859,Z7814,Z3859,Z3859⟩⟩,⟨⟨(R u7 Z719 7),Z5415,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1814 u100 100) u103 103),Z5982,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u57 Z2939 57),Z6852,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4418 u93 93)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4992 u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5538 u93 93) u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2186,Z6284,Z2186,Z2186⟩,⟨Z3337,(R Z7178 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z5234 u86 86) u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1358,(R Z5655 u100 100),Z1358,Z1358⟩,⟨Z2412,(R Z6538 u28 28),Z2412,Z2412⟩,⟨Z3672,(R Z7588 u28 28),Z3672,Z3672⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z5323 u117 117),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u30 Z1609 30),(R Z5794 u107 107),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R u116 (R u84 Z2710 84) 116),Z6756,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,(R Z3959 u117 117)⟩,⟨⟨Z811,Z5438,Z811,Z811⟩,⟨Z1894,Z6018,Z1894,Z1894⟩,⟨(R u121 Z2960 121),(R Z6886 u80 80),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4636 u117 117)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5024 u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1146 7),(R (R Z5562 u93 93) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u12 Z2246 12),Z6352,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3390,Z7219,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z5253 u86 86) u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1422 84),(R (R Z5674 u100 100) u107 107),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2461,Z6602,Z2461,Z2461⟩,⟨Z3760,Z7663,Z3760,Z3760⟩⟩,⟨⟨Z615,(R Z5340 u100 100),Z615,Z615⟩,⟨(R u65 Z1698 65),(R Z5828 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2833,Z6793,Z2833,Z2833⟩,(R Z4224 u86 86)⟩,⟨⟨(R u84 Z892 84),Z5468,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u104 Z1954 104),Z6072,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u57 Z3031 57),Z6909,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4922 u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5198 u86 86),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1198,(R Z5586 u93 93),Z1198,Z1198⟩,⟨(R u12 Z2262 12),(R Z6410 u28 28),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3505,Z7274,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5281 u86 86) u107 107) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R Z5698 u100 100) u117 117),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2570,Z6672,Z2570,Z2570⟩,⟨Z3821,(R Z7751 u28 28),Z3821,Z3821⟩⟩,⟨⟨(R u30 Z655 30),Z5379,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1755,(R Z5869 u117 117),Z1755,Z1755⟩,⟨(R (R Z2875 u103 103) u117 117),Z6822,(R (R Z2875 u103 103) u117 117),(R (R Z2875 u103 103) u117 117)⟩,(R Z4356 u117 117)⟩,⟨⟨(R u84 Z998 84),Z5496,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u7 Z1997 7),Z6138,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z7040,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,Z4946⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4971 u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1032,(R (R Z5521 u93 93) u100 100),Z1032,Z1032⟩,⟨Z2136,Z6224,Z2136,Z2136⟩,⟨Z3318,(R Z7118 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z270,(R (R Z5222 u86 86) u93 93),Z270,Z270⟩,⟨(R u121 Z1271 121),(R Z5628 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u126 Z2382 126),(R Z6494 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3642,(R Z7470 u80 80),Z3642,Z3642⟩⟩,⟨⟨(R Z489 u76 76),(R Z5306 u86 86),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1586,(R Z5779 u117 117),Z1586,Z1586⟩,⟨(R u116 Z2646 116),(R Z6738 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3863⟩,⟨⟨(R u7 Z725 7),(R (R Z5422 u93 93) u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1822,(R Z5990 u28 28),Z1822,Z1822⟩,⟨(R u57 Z2947 57),Z6860,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4467⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4998 u100 100) u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u30 Z1081 30),(R (R Z5547 u93 93) u117 117),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2196,(R Z6304 u80 80),Z2196,Z2196⟩,⟨Z3352,(R Z7188 u80 80),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z324 71),(R Z5241 u86 86),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1368,(R Z5661 u100 100),Z1368,Z1368⟩,⟨Z2425,(R Z6548 u28 28),Z2425,Z2425⟩,⟨Z3713,(R Z7593 u28 28),Z3713,Z3713⟩⟩,⟨⟨(R u12 Z550 12),(R (R Z5328 u93 93) u100 100),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5804 u107 107),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6761,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4092⟩,⟨⟨(R u65 Z843 65),(R Z5443 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1919 u103 103),Z6030,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u121 Z2964 121),Z6890,(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4654⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5035,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1161 71),(R (R Z5573 u93 93) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2250,(R Z6364 u28 28),Z2250,Z2250⟩,⟨Z3437,Z7240,Z3437,Z3437⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z5257 u86 86) u100 100),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u84 Z1429 84),(R (R Z5678 u100 100) u107 107),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u104 Z2491 104),Z6618,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3776,Z7705,Z3776,Z3776⟩⟩,⟨⟨Z623,(R Z5352 u100 100),Z623,Z623⟩,⟨(R u65 Z1704 65),(R Z5834 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2838,Z6799,Z2838,Z2838⟩,(R (R Z4240 u86 86) u117 117)⟩,⟨⟨Z910,Z5472,Z910,Z910⟩,⟨(R u104 Z1961 104),Z6086,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u121 Z3046 121),Z6955,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4927 u86 86)⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z5203 u86 86),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1206,(R Z5592 u100 100),Z1206,Z1206⟩,⟨(R (R Z2291 u76 76) u107 107),Z6420,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3524,(R (R Z7413 u28 28) u80 80),Z3524,Z3524⟩⟩,⟨⟨Z440,(R Z5286 u86 86),Z440,Z440⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z5704 u100 100) u117 117),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6708,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3826,Z7769,Z3826,Z3826⟩⟩,⟨⟨Z696,(R Z5383 u107 107),Z696,Z696⟩,⟨(R Z1760 u100 100),Z5956,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),Z6831,(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64)⟩,(R Z4384 u93 93)⟩,⟨⟨(R u84 Z1002 84),Z5502,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u104 Z2076 104),Z6160,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u126 Z3204 126),Z7046,(R u126 Z3204 126),(R u126 Z3204 126)⟩,Z4951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4977 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1044,(R (R Z5525 u93 93) u100 100),Z1044,Z1044⟩,⟨(R (R Z2162 u46 46) u58 58),Z6244,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3322,(R Z7133 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z295,(R (R (R Z5226 u86 86) u93 93) u107 107),Z295,Z295⟩,⟨Z1288,(R Z5643 u117 117),Z1288,Z1288⟩,⟨(R u126 Z2390 126),Z6504,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3651,Z7505,Z3651,Z3651⟩⟩,⟨⟨(R u12 Z496 12),(R Z5311 u86 86),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1598,(R Z5783 u117 117),Z1598,Z1598⟩,⟨Z2656,Z6744,Z2656,Z2656⟩,Z3875⟩,⟨⟨(R u71 Z748 71),(R (R Z5427 u93 93) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1843 u40 40) u52 52),Z5998,(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨(R u121 Z2951 121),Z6866,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4562⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5009,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1129,(R (R Z5551 u93 93) u107 107),Z1129,Z1129⟩,⟨Z2212,(R Z6316 u80 80),Z2212,Z2212⟩,⟨Z3375,(R Z7198 u80 80),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z330 71),(R Z5245 u86 86),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1378,(R Z5666 u100 100),Z1378,Z1378⟩,⟨Z2431,(R Z6566 u28 28),Z2431,Z2431⟩,⟨Z3733,Z7614,Z3733,Z3733⟩⟩,⟨⟨(R u12 Z557 12),(R Z5332 u93 93),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1659,(R Z5808 u107 107),Z1659,Z1659⟩,⟨(R u126 Z2815 126),(R Z6780 u80 80),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R Z4197 u86 86) u93 93)⟩,⟨⟨(R u65 Z854 65),(R Z5448 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1923 u103 103) u117 117),(R Z6044 u80 80),(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6895,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4702⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5050,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1169 71),(R (R Z5577 u93 93) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2254,Z6374,Z2254,Z2254⟩,⟨Z3469,(R Z7250 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5268 u86 86) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1438 84),(R (R Z5683 u100 100) u117 117),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u57 Z2512 57),Z6632,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3784,Z7729,Z3784,Z3784⟩⟩,⟨⟨(R Z646 u93 93),(R Z5356 u100 100),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1723,Z5842,Z1723,Z1723⟩,⟨Z2850,Z6807,Z2850,Z2850⟩,Z4253⟩,⟨⟨(R Z938 u20 20),(R (R Z5477 u107 107) u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u104 Z1966 104),Z6108,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u121 Z3059 121),(R Z6993 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4932 u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5207 u86 86),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1217,(R Z5597 u100 100),Z1217,Z1217⟩,⟨Z2295,Z6440,Z2295,Z2295⟩,⟨Z3548,(R Z7437 u80 80),Z3548,Z3548⟩⟩,⟨⟨(R u12 Z455 12),(R Z5291 u86 86),(R u12 Z455 12),(R u12 Z455 12)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5715,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u116 Z2602 116),Z6717,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3830,Z7783,Z3830,Z3830⟩⟩,⟨⟨(R Z703 u94 94),(R Z5389 u107 107),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1765,Z5964,Z1765,Z1765⟩,⟨(R u104 Z2907 104),(R Z6839 u28 28),(R u104 Z2907 104),(R u104 Z2907 104)⟩,(R Z4396 u93 93)⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),Z5506,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u104 (R (R Z2081 u100 100) u103 103) 104),Z6180,(R u104 (R (R Z2081 u100 100) u103 103) 104),(R u104 (R (R Z2081 u100 100) u103 103) 104)⟩,⟨Z3211,(R Z7069 u80 80),Z3211,Z3211⟩,(R Z4957 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4987 u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1070 u86 86) u93 93),(R (R Z5529 u93 93) u100 100),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨Z2177,Z6260,Z2177,Z2177⟩,⟨Z3328,Z7148,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z5230 u86 86) u93 93),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1337 u94 94),(R Z5649 u117 117),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2401,Z6518,Z2401,Z2401⟩,⟨Z3663,Z7542,Z3663,Z3663⟩⟩,⟨⟨Z519,Z5317,Z519,Z519⟩,⟨(R Z1603 u93 93),Z5787,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u116 (R u84 Z2699 84) 116),Z6750,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,Z3883⟩,⟨⟨Z762,Z5433,Z762,Z762⟩,⟨Z1879,Z6006,Z1879,Z1879⟩,⟨(R u121 Z2956 121),Z6878,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4614 u107 107)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5018,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1139 7),(R (R Z5556 u93 93) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2242,(R Z6334 u80 80),Z2242,Z2242⟩,⟨Z3384,Z7207,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5249 u86 86) u100 100) u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1390,(R Z5670 u100 100),Z1390,Z1390⟩,⟨(R Z2451 u103 103),Z6580,(R Z2451 u103 103),(R Z2451 u103 103)⟩,⟨Z3739,Z7652,Z3739,Z3739⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R (R Z5336 u93 93) u117 117),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨(R u65 Z1689 65),(R Z5816 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2827,(R Z6786 u80 80),Z2827,Z2827⟩,(R Z4216 u86 86)⟩,⟨⟨Z871,(R Z5452 u100 100),Z871,Z871⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z6060,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z3021 57),Z6903,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4716 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5194 u86 86) u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1175 71),(R (R Z5581 u93 93) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u12 Z2258 12),Z6392,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3498,Z7265,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z418 65),(R Z5275 u86 86),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u30 Z1455 30),(R (R Z5689 u100 100) u117 117),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u57 Z2524 57),Z6644,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3801,(R Z7741 u28 28),Z3801,Z3801⟩⟩,⟨⟨(R Z651 u93 93),(R Z5373 u107 107),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1734,Z5861,Z1734,Z1734⟩,⟨Z2869,Z6814,Z2869,Z2869⟩,(R Z4316 u93 93)⟩,⟨⟨(R u84 Z947 84),Z5488,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u7 Z1992 7),Z6124,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7018,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R Z4938 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5211 u86 86),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1232 u86 86),(R Z5613 u117 117),(R Z1232 u86 86),(R Z1232 u86 86)⟩,⟨Z2334,(R Z6456 u28 28),Z2334,Z2334⟩,⟨Z3579,(R (R Z7449 u28 28) u80 80),Z3579,Z3579⟩⟩,⟨⟨Z473,(R Z5297 u86 86),Z473,Z473⟩,⟨Z1560,(R Z5755 u107 107),Z1560,Z1560⟩,⟨(R Z2634 u52 52),(R Z6721 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3839,Z7800,Z3839,Z3839⟩⟩,⟨⟨(R u7 Z710 7),Z5402,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1787,Z5974,Z1787,Z1787⟩,⟨(R u116 (R u104 Z2916 104) 116),(R Z6845 u28 28),(R u116 (R u104 Z2916 104) 116),(R u116 (R u104 Z2916 104) 116)⟩,(R (R Z4405 u93 93) u117 117)⟩,⟨⟨(R u116 (R u84 Z1011 84) 116),(R (R Z5512 u93 93) u107 107),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u57 Z2095 57),(R Z6196 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7075 u80 80),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,(R Z4962 u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26046 ok26046)
