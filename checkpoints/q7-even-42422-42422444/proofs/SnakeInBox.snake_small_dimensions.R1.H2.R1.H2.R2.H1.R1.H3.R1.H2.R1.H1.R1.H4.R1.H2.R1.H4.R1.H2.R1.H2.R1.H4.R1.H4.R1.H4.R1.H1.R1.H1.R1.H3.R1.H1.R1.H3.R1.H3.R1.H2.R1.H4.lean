import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s31786 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457387) (lf 57349) (lf 57349)) (node (lf 864779649745649808) (lf 105558754000960) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 6644359235) (lf 7674737322161552801800) (lf 6644359235) (lf 6644359235)) (lf 16175177963)) (node (node (lf 221195) (lf 1035927976698888203) (lf 221195) (lf 221195)) (node (lf 25841543503907) (lf 126451891093600) (lf 25841543503907) (lf 25841543503907)) (node (lf 129207314784459) (lf 8781397857995132813332) (lf 129207314784459) (lf 129207314784459)) (lf 1859763)) (node (node (lf 10805715081) (lf 1053968763756265483) (lf 10805715081) (lf 10805715081)) (node (lf 11215908654132681342992) (lf 1103475378200330276) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 101553901283135817486237712) (lf 7231862355198526914592) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3293455)) (node (node (lf 102814874558611) (lf 98962489540660) (lf 102814874558611) (lf 102814874558611)) (node (lf 1515703) (lf 7453151213295266594824) (lf 1515703) (lf 1515703)) (node (lf 193520556818464) (lf 936857586492899398) (lf 193520556818464) (lf 193520556818464)) (lf 3375425))) (node (node (node (lf 1597573) (lf 3449251) (lf 1597573) (lf 1597573)) (node (lf 55528894341157) (lf 112158239719496) (lf 55528894341157) (lf 55528894341157)) (node (lf 55530505183301) (lf 7453151215494289850380) (lf 55530505183301) (lf 55530505183301)) (lf 61030076833839)) (node (node (lf 112711552868493) (lf 105561169854475) (lf 112711552868493) (lf 112711552868493)) (node (lf 8633913991695816810634) (lf 1103473177297993736) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1495239061920055308) (lf 8781587009179482718228) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 25233924212)) (node (node (lf 10403111059) (lf 819740902141902876) (lf 10403111059) (lf 10403111059)) (node (lf 16174817457) (lf 1103503965637296166) (lf 16174817457) (lf 16174817457)) (node (lf 1794259) (lf 7674728328156437577760) (lf 1794259) (lf 1794259)) (lf 3375389)) (node (node (lf 1279038238836817932) (lf 1026919679140855860) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 104466155454634) (lf 6125039683181291503624) (lf 104466155454634) (lf 104466155454634)) (lf 15772442819) (lf 3424585))) (node (node (node (lf 2483134469) (lf 9060286475) (lf 2483134469) (lf 2483134469)) (node (lf 125906229502117) (lf 8053850184) (lf 125906229502117) (lf 125906229502117)) (node (lf 56629748359235) (lf 7674566187574735667212) (lf 56629748359235) (lf 56629748359235)) (lf 16040911023)) (node (node (lf 647215) (lf 1053954470104891403) (lf 647215) (lf 647215)) (node (lf 792728653582860428) (lf 1103473177566429196) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6376005711) (lf 7674638250666331865110) (lf 6376005711) (lf 6376005711)) (lf 2105537)) (node (node (lf 12147925125) (lf 1053928082765594652) (lf 12147925125) (lf 12147925125)) (node (lf 12550856883) (lf 134706147819630) (lf 12550856883) (lf 12550856883)) (node (lf 14966907031) (lf 855785095410728998) (lf 14966907031) (lf 14966907031)) (lf 3326247)) (node (node (lf 4228112411) (lf 100063611781174) (lf 4228112411) (lf 4228112411)) (node (lf 12953575607) (lf 6494001586253917896712) (lf 12953575607) (lf 12953575607)) (lf 16040911075) (lf 3375445))) (node (node (node (lf 73735) (lf 98965106786356) (lf 73735) (lf 73735)) (node (lf 1368229) (lf 1035940072535146572) (lf 1368229) (lf 1368229)) (node (lf 1477224663142137864) (lf 7674737324360576057356) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 16174948529)) (node (node (lf 7600842271574581133446) (lf 119856096542810) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879702699) (lf 1103472078725873686) (lf 11879702699) (lf 11879702699)) (node (lf 16040714439) (lf 7305631313796454940698) (lf 16040714439) (lf 16040714439)) (lf 3383707)) (node (node (lf 10805747849) (lf 1026915281094344748) (lf 10805747849) (lf 10805747849)) (node (lf 1499191) (lf 6124949611188743929864) (lf 1499191) (lf 1499191)) (node (lf 999919527894007962) (lf 7305793452179133595690) (lf 999919527894007962) (lf 999919527894007962)) (lf 3391797)) (node (node (lf 35736342749213) (lf 1080963974181027894) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115691389105) (lf 7453277314084833198088) (lf 106115691389105) (lf 106115691389105)) (lf 61030076604459) (lf 3318163)))) (node (node (node (node (lf 548869) (lf 3309935) (lf 548869) (lf 548869)) (node (lf 2886000675) (lf 105561170018368) (lf 2886000675) (lf 2886000675)) (node (lf 15235326147) (lf 8781587002582412951560) (lf 15235326147) (lf 15235326147)) (lf 16175177957)) (node (node (lf 1269899) (lf 918836583665713163) (lf 1269899) (lf 1269899)) (node (lf 90067113590792198824411146) (lf 1053967665184194660) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129207314768067) (lf 7674638249566820237332) (lf 129207314768067) (lf 129207314768067)) (lf 991349)) (node (node (lf 14027071633) (lf 126453166309478) (lf 14027071633) (lf 14027071633)) (node (lf 106114751783085) (lf 1103489671851704356) (lf 106114751783085) (lf 106114751783085)) (node (lf 132505178579089) (lf 828753601639006240) (lf 132505178579089) (lf 132505178579089)) (lf 3227925)) (node (node (lf 120409073868947) (lf 918833285667848244) (lf 120409073868947) (lf 120409073868947)) (node (lf 1581241) (lf 5903633718300100444168) (lf 1581241) (lf 1581241)) (node (lf 6913040483) (lf 999913478834339920) (lf 6913040483) (lf 6913040483)) (lf 3506497))) (node (node (node (lf 1204363) (lf 3187075) (lf 1204363) (lf 1204363)) (node (lf 11611185315) (lf 126450682986568) (lf 11611185315) (lf 11611185315)) (node (lf 55530505150469) (lf 7305586270103599759372) (lf 55530505150469) (lf 55530505150469)) (lf 132507192090855)) (node (node (lf 112711552966797) (lf 5637734411) (lf 112711552966797) (lf 112711552966797)) (node (lf 26941055131685) (lf 134702523547656) (lf 26941055131685) (lf 26941055131685)) (node (lf 112713566560397) (lf 6125039690877872898070) (lf 112713566560397) (lf 112713566560397)) (lf 2007277)) (node (node (lf 1220629) (lf 918820090991411228) (lf 1220629) (lf 1220629)) (node (lf 1466419) (lf 1103486374122078256) (lf 1466419) (lf 1466419)) (node (lf 14698569875) (lf 7674755349754201849888) (lf 14698569875) (lf 14698569875)) (lf 3522845)) (node (node (lf 86322065875085) (lf 8412553067204515938358) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564735) (lf 7010483398720960593928) (lf 1564735) (lf 1564735)) (lf 1603345245797105732) (lf 3244363))) (node (node (node (lf 4630814725) (lf 1026906486007955484) (lf 4630814725) (lf 4630814725)) (node (lf 30239724199971) (lf 125352379449416) (lf 30239724199971) (lf 30239724199971)) (node (lf 12027736546106405347334) (lf 7305658327697637818380) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 202317723713616)) (node (node (lf 1302673) (lf 112158239719435) (lf 1302673) (lf 1302673)) (node (lf 1062946280693858444) (lf 1103486371706159116) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7449731147) (lf 7305766419586253045782) (lf 7449731147) (lf 7449731147)) (lf 3195139)) (node (node (lf 10256632915856606773254) (lf 7527091331768779194412) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12550824083) (lf 1103490773510832196) (lf 12550824083) (lf 12550824083)) (node (lf 1558297154224275530) (lf 936849888703545382) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3260715)) (node (node (lf 6375858207) (lf 8855355989767643299894) (lf 6375858207) (lf 6375858207)) (node (lf 12819325103) (lf 7305658325498614562824) (lf 12819325103) (lf 12819325103)) (lf 15503777959) (lf 3490133))) (node (node (node (lf 1122439) (lf 1026919677798285323) (lf 1122439) (lf 1122439)) (node (lf 1368201) (lf 125351037239380) (lf 1368201) (lf 1368201)) (node (lf 50032947060803) (lf 8191029990041315360788) (lf 50032947060803) (lf 50032947060803)) (lf 958547)) (node (node (lf 3288473613) (lf 126450683084811) (lf 3288473613) (lf 3288473613)) (node (lf 11745452199) (lf 1103490770423824406) (lf 11745452199) (lf 11745452199)) (node (lf 53331750412361) (lf 7305703371390492999706) (lf 53331750412361) (lf 53331750412361)) (lf 3260681)) (node (node (lf 1319049) (lf 819754093060210740) (lf 1319049) (lf 1319049)) (node (lf 11437512784544503578662) (lf 7305541231908302716936) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12913153249393756454942) (lf 882806693846089776) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3522869)) (node (node (lf 10625612834976808796176) (lf 1026922976333332538) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 141300197744801) (lf 891813890416492552) (lf 141300197744801) (lf 141300197744801)) (lf 1630361895557480490) (lf 3440993)))) (node (node (node (node (lf 286739) (lf 3482023) (lf 286739) (lf 286739)) (node (lf 11476983971) (lf 1035933475465379904) (lf 11476983971) (lf 11476983971)) (node (lf 14161633475) (lf 6051198665889813790732) (lf 14161633475) (lf 14161633475)) (lf 15906676909)) (node (node (lf 42334217805837) (lf 102262634921991) (lf 42334217805837) (lf 42334217805837)) (node (lf 129204361732267) (lf 1080992561483350122) (lf 129204361732267) (lf 129204361732267)) (node (lf 1679437) (lf 7674701299961603538964) (lf 1679437) (lf 1679437)) (lf 2007269)) (node (node (lf 1543675923) (lf 128652189565034) (lf 1543675923) (lf 1543675923)) (node (lf 132504104607919) (lf 1103503965503078436) (lf 132504104607919) (lf 132504104607919)) (node (lf 1080978823360118928) (lf 828759099197227040) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3227927)) (node (node (lf 8043618172539877081226) (lf 981883680853753908) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1414164371814629418) (lf 7674521149379438624776) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6913024035) (lf 8781560015069509140550) (lf 6913024035) (lf 6913024035)) (lf 3195205))) (node (node (node (lf 1597587) (lf 3416479) (lf 1597587) (lf 1597587)) (node (lf 125906229436579) (lf 119853210615880) (lf 125906229436579) (lf 125906229436579)) (node (lf 125907840311429) (lf 7305604284502109274124) (lf 125907840311429) (lf 125907840311429)) (lf 132507192058031)) (node (node (lf 253969) (lf 125351037042695) (lf 253969) (lf 253969)) (node (lf 1351106279510458404) (lf 1103490769484300296) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1062963875027697860) (lf 8781370837496880168982) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 17248805055)) (node (node (lf 46732801122309) (lf 1035913683047874588) (lf 46732801122309) (lf 46732801122309)) (node (lf 3557187603) (lf 1103496269726875696) (lf 3557187603) (lf 3557187603)) (node (lf 12544308434414017740820) (lf 7010555471708161441828) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3326241)) (node (node (lf 86321998758028) (lf 864791192066850870) (lf 86321998758028) (lf 86321998758028)) (node (lf 35738356211759) (lf 7674566185375712411656) (lf 35738356211759) (lf 35738356211759)) (lf 15369789637) (lf 3457357))) (node (node (node (lf 13221568645) (lf 85771236081692) (lf 13221568645) (lf 13221568645)) (node (lf 10847144912193109417990) (lf 131949449314376) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 15503843527) (lf 828759097855049740) (lf 15503843527) (lf 15503843527)) (lf 17248952559)) (node (node (lf 1433739) (lf 126450682986507) (lf 1433739) (lf 1433739)) (node (lf 4228259887) (lf 1103464382010146836) (lf 4228259887) (lf 4228259887)) (node (lf 14027448523) (lf 7453376400973216923670) (lf 14027448523) (lf 14027448523)) (lf 3318163)) (node (node (lf 1302679) (lf 864785694508711980) (lf 1302679) (lf 1302679)) (node (lf 1387172460461703188) (lf 1103492972668338246) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 122610245066955) (lf 7305793449980110340134) (lf 122610245066955) (lf 122610245066955)) (lf 3506477)) (node (node (lf 14966595743) (lf 1080963973643927606) (lf 14966595743) (lf 14966595743)) (node (lf 7084410014100092207262) (lf 7231889363602151653384) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 131407143297191) (lf 3440987))) (node (node (node (lf 1122313) (lf 98964099989511) (lf 1122313) (lf 1122313)) (node (lf 1515685) (lf 128650914381908) (lf 1515685) (lf 1515685)) (node (lf 99739700883462732043010058) (lf 828750302298767380) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 811091)) (node (node (lf 5435957257) (lf 8053850123) (lf 5435957257) (lf 5435957257)) (node (lf 16040452263) (lf 1103492969715548186) (lf 16040452263) (lf 16040452263)) (node (lf 62127843418185) (lf 7674701303260138422298) (lf 62127843418185) (lf 62127843418185)) (lf 3195149)) (node (node (lf 50031738724379) (lf 819754094670823476) (lf 50031738724379) (lf 50031738724379)) (node (lf 855785096552530070) (lf 5534689829625983565832) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 14967070927) (lf 7674737344151785357360) (lf 14967070927) (lf 14967070927)) (lf 3440955)) (node (node (lf 10625756967207516209168) (lf 102262635135034) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 1153027620231119008) (lf 1071957875511640072) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 131407411962027) (lf 3391845)))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 1106053) (lf 1106053)) (node (lf 1351717) (lf 112156629106760) (lf 1351717) (lf 1351717)) (node (lf 46734143692867) (lf 828743704692031500) (lf 46734143692867) (lf 46734143692867)) (lf 62129856929895)) (node (node (lf 81000834017453136398098442) (lf 918839882200645643) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 129205167055019) (lf 675614718748180488) (lf 129205167055019) (lf 129205167055019)) (node (lf 44535388872717) (lf 7674737328758622568468) (lf 44535388872717) (lf 44535388872717)) (lf 7986798647)) (node (node (lf 5570224147) (lf 774704905868115996) (lf 5570224147) (lf 5570224147)) (node (lf 106114751766673) (lf 134702523793446) (lf 106114751766673) (lf 106114751766673)) (node (lf 6107603027) (lf 891813892027105312) (lf 6107603027) (lf 6107603027)) (lf 3162395)) (node (node (lf 15944730714125) (lf 981883681256456244) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911276715) (lf 7305604282303086018568) (lf 105015911276715) (lf 105015911276715)) (lf 15369789603) (lf 3260743))) (node (node (node (lf 1409359877) (lf 3539325) (lf 1409359877) (lf 1409359877)) (node (lf 12148056197) (lf 119854821228616) (lf 12148056197) (lf 12148056197)) (node (lf 125357547602052) (lf 828750301761896460) (lf 125357547602052) (lf 125357547602052)) (lf 131407411994831)) (node (node (lf 385035) (lf 8053653515) (lf 385035) (lf 385035)) (node (lf 97318390292645) (lf 666609718516678668) (lf 97318390292645) (lf 97318390292645)) (node (lf 1062963875027648652) (lf 7305658333195195957270) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 17181687998)) (node (node (lf 12147925139) (lf 981870488727535644) (lf 12147925139) (lf 12147925139)) (node (lf 12282405043) (lf 134703463465030) (lf 12282405043) (lf 12282405043)) (node (lf 1827015) (lf 828755801064947750) (lf 1827015) (lf 1827015)) (lf 3211559)) (node (node (lf 2214846487) (lf 100062001168438) (lf 2214846487) (lf 2214846487)) (node (lf 11732412989545260630046) (lf 828752500516749320) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 9003074083391570215076) (lf 3244369))) (node (node (node (lf 11074183301) (lf 1053936877918584843) (lf 11074183301) (lf 11074183301)) (node (lf 15503646887) (lf 981896877006602316) (lf 15503646887) (lf 15503646887)) (node (lf 44535120453641) (lf 891813890684928012) (lf 44535120453641) (lf 44535120453641)) (lf 16175177905)) (node (node (lf 1695879) (lf 1035947767908483083) (lf 1695879) (lf 1695879)) (node (lf 7449468971) (lf 1103486372243030036) (lf 7449468971) (lf 7449468971)) (node (lf 13893198023) (lf 8191291199919214952470) (lf 13893198023) (lf 13893198023)) (lf 3449251)) (node (node (lf 1237141) (lf 918828890037256236) (lf 1237141) (lf 1237141)) (node (lf 1098979476296319124) (lf 1103512764146368586) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 122060489244874) (lf 7305703380186586021930) (lf 122060489244874) (lf 122060489244874)) (lf 3244337)) (node (node (lf 12819095703) (lf 100063611977782) (lf 12819095703) (lf 12819095703)) (node (lf 175926223028256) (lf 828759097586614280) (lf 175926223028256) (lf 175926223028256)) (lf 1974503) (lf 3162463))) (node (node (node (lf 1188989884648439812) (lf 100060390408199) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1450121) (lf 1035947769116541018) (lf 1450121) (lf 1450121)) (node (lf 120410416455883) (lf 7674584206371291693076) (lf 120410416455883) (lf 120410416455883)) (lf 2007267)) (node (node (lf 9731940489) (lf 1080989262411497483) (lf 9731940489) (lf 9731940489)) (node (lf 62126769446959) (lf 1103489671583268896) (lf 62126769446959) (lf 62126769446959)) (node (lf 53331750363153) (lf 6125057710773940551712) (lf 53331750363153) (lf 53331750363153)) (lf 3162383)) (node (node (lf 85232590831888008332066826) (lf 864790089333997620) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115288719541) (lf 828743704423596040) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827023) (lf 909834889216999492) (lf 1827023) (lf 1827023)) (lf 3162431)) (node (node (lf 10805813393) (lf 1035930176930496570) (lf 10805813393) (lf 10805813393)) (node (lf 4765294659) (lf 7453367386077380771848) (lf 4765294659) (lf 4765294659)) (lf 1071986469458690218) (lf 3539301))))) (node (node (node (node (node (lf 90117) (lf 3506539) (lf 90117) (lf 90117)) (node (lf 1335331) (lf 1026926274868215872) (lf 1335331) (lf 1335331)) (node (lf 13356277955) (lf 7674755336560062316552) (lf 13356277955) (lf 13356277955)) (lf 15906726117)) (node (node (lf 352267) (lf 100063611633671) (lf 352267) (lf 352267)) (node (lf 58827831877675) (lf 128650914381920) (lf 58827831877675) (lf 58827831877675)) (node (lf 120410416439491) (lf 7305676346494193844244) (lf 120410416439491) (lf 120410416439491)) (lf 1728691)) (node (node (lf 11879456905) (lf 1080990361923141643) (lf 11879456905) (lf 11879456905)) (node (lf 11216124826914795126800) (lf 1103478676735262756) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 101553901350691461298487312) (lf 7305649331493499338784) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3326223)) (node (node (lf 120407060603027) (lf 1026919677798449204) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953526453) (lf 7674512142180183867400) (lf 12953526453) (lf 12953526453)) (node (lf 1585320401457250336) (lf 999907981276201030) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3408193))) (node (node (node (lf 1204359) (lf 3473785) (lf 1204359) (lf 1204359)) (node (lf 10773132750418740527108) (lf 119852807913544) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 55531042054213) (lf 7674512144379207122956) (lf 55531042054213) (lf 55531042054213)) (lf 110620845065368920025317422)) (node (node (lf 95118293049477) (lf 105562445381696) (lf 95118293049477) (lf 95118293049477)) (node (lf 8633913990596238000266) (lf 1103475376321282056) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114912724082885) (lf 6125012669280108625942) (lf 114912724082885) (lf 114912724082885)) (lf 3113076)) (node (node (lf 12013756563) (lf 837755300651417628) (lf 12013756563) (lf 12013756563)) (node (lf 16174686353) (lf 1103512761730449446) (lf 16174686353) (lf 16174686353)) (node (lf 1728707) (lf 7453376406470775062560) (lf 1728707) (lf 1728707)) (lf 3391773)) (node (node (lf 1279039888305586188) (lf 1035926878395613236) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 104466155454618) (lf 6272613635771236352008) (lf 104466155454618) (lf 104466155454618)) (lf 15772442787) (lf 3457353))) (node (node (node (lf 4630618117) (lf 112159246352395) (lf 4630618117) (lf 4630618117)) (node (lf 125905692565637) (lf 1035953265466703944) (lf 125905692565637) (lf 125905692565637)) (node (lf 56630151028807) (lf 828752500785184780) (lf 56630151028807) (lf 56630151028807)) (lf 8855513644349823500462)) (node (node (lf 81605370723245044590002182) (lf 1080976068271767563) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1062946280693907620) (lf 1103475376589717516) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 7449747535) (lf 882806692101259286) (lf 7449747535) (lf 7449747535)) (lf 17248952513)) (node (node (lf 99516339626117) (lf 1080949680529866780) (lf 99516339626117) (lf 99516339626117)) (node (lf 12282388643) (lf 1103489673596534846) (lf 12282388643) (lf 12282388643)) (node (lf 122059885166742) (lf 882806693175001126) (lf 122059885166742) (lf 122059885166742)) (lf 3162411)) (node (node (lf 6375596059) (lf 918834385179476022) (lf 6375596059) (lf 6375596059)) (node (lf 12953575599) (lf 828753600028393480) (lf 12953575599) (lf 12953575599)) (lf 15504007367) (lf 3391829))) (node (node (node (lf 188423) (lf 98960878764043) (lf 188423) (lf 188423)) (node (lf 12416589991) (lf 1053954471044661324) (lf 12416589991) (lf 12416589991)) (node (lf 1663051) (lf 7231799298206673846292) (lf 1663051) (lf 1663051)) (lf 141303419117745)) (node (node (lf 1187857) (lf 125353386082400) (lf 1187857) (lf 1187857)) (node (lf 11879702695) (lf 1103478675795738646) (lf 11879702695) (lf 11879702695)) (node (lf 16040845519) (lf 8781370839695903424538) (lf 16040845519) (lf 16040845519)) (lf 3178761)) (node (node (lf 1319061) (lf 1035922480349102124) (lf 1319061) (lf 1319061)) (node (lf 30239992635415) (lf 6493884492663606050824) (lf 30239992635415) (lf 30239992635415)) (node (lf 1826911) (lf 8781532978078582079530) (lf 1826911) (lf 1826911)) (lf 3424565)) (node (node (lf 53330676293663) (lf 864793391090106426) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115691389089) (lf 7674638242969750470664) (lf 106115691389089) (lf 106115691389089)) (lf 1630363545429098570) (lf 3342687)))) (node (node (node (node (lf 155659) (lf 3342703) (lf 155659) (lf 155659)) (node (lf 11476967587) (lf 981890279936835648) (lf 11476967587) (lf 11476967587)) (node (lf 13624729795) (lf 5534689831825006821388) (lf 13624729795) (lf 13624729795)) (lf 16175177933)) (node (node (lf 1400971) (lf 1026922976333217803) (lf 1400971) (lf 1400971)) (node (lf 90068884478223274941366282) (lf 1080989262948466788) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8043708269824413548682) (lf 891813891221798932) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 958565)) (node (node (lf 14027202705) (lf 1080992560946429963) (lf 14027202705) (lf 14027202705)) (node (lf 132503030849709) (lf 1103490771363348516) (lf 132503030849709) (lf 132503030849709)) (node (lf 131955422773452) (lf 7305658338692754096160) (lf 131955422773452) (lf 131955422773452)) (lf 3277077)) (node (node (lf 6862900449933387776138) (lf 8043699249423435006004) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1531963) (lf 828744803935240200) (lf 1531963) (lf 1531963)) (node (lf 7181475939) (lf 7453376422963449479230) (lf 7181475939) (lf 7181475939)) (lf 3522881))) (node (node (node (lf 1335435) (lf 3219847) (lf 1335435) (lf 1335435)) (node (lf 12148056227) (lf 128649974677576) (lf 12148056227) (lf 12148056227)) (node (lf 97926681079912863791333380) (lf 7674521151578461880332) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16175194347)) (node (node (lf 6346382602072256233604) (lf 9328820296) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26941055131661) (lf 1103486371437723656) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724033677) (lf 828750302432985110) (lf 114912724033677) (lf 114912724033677)) (lf 17181868268)) (node (node (lf 29139004465171) (lf 85767544700956) (lf 29139004465171) (lf 29139004465171)) (node (lf 3691421747) (lf 1103489672657010736) (lf 3691421747) (lf 3691421747)) (node (lf 46734814781461) (lf 828753601907441700) (lf 46734814781461) (lf 46734814781461)) (lf 3178785)) (node (node (lf 720662262378037388) (lf 837769594302578742) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 35738356244535) (lf 7231844327605877866504) (lf 35738356244535) (lf 35738356244535)) (lf 1603345245797105700) (lf 3375437))) (node (node (node (lf 9463472261) (lf 1035913683047514123) (lf 9463472261) (lf 9463472261)) (node (lf 56628540203047) (lf 1053968763756265544) (lf 56628540203047) (lf 56628540203047)) (node (lf 12027736546106338197510) (lf 7453232280287582666764) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 202317723713584)) (node (node (lf 1433745) (lf 112159515148364) (lf 1433745) (lf 1433745)) (node (lf 1433647) (lf 1103489670241091596) (lf 1433647) (lf 1433647)) (node (lf 6375989319) (lf 7674701301061115166742) (lf 6375989319) (lf 6375989319)) (lf 3227907)) (node (node (lf 1252017190627065862) (lf 819749695819005996) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 6863008549520194945170) (lf 1103496271069052996) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1558297154224275482) (lf 999900283486847014) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3309867)) (node (node (lf 10805829787) (lf 918834387595395126) (lf 10805829787) (lf 10805829787)) (node (lf 12819325087) (lf 7453232278088559411208) (lf 12819325087) (lf 12819325087)) (lf 131407143526599) (lf 3539285))) (node (node (node (lf 1237127) (lf 1035926877187244043) (lf 1237127) (lf 1237127)) (node (lf 11879620745) (lf 8053850196) (lf 11879620745) (lf 11879620745)) (node (lf 58829979623499) (lf 828747003763834900) (lf 58829979623499) (lf 58829979623499)) (lf 974947)) (node (node (lf 5435957261) (lf 128649974775819) (lf 5435957261) (lf 5435957261)) (node (lf 12819226795) (lf 1103492969447112726) (lf 12819226795) (lf 12819226795)) (node (lf 62127843434569) (lf 7674638252865355120666) (lf 62127843434569) (lf 62127843434569)) (lf 3293449)) (node (node (lf 1515681) (lf 7527091336166825705524) (lf 1515681) (lf 1515681)) (node (lf 105015777091763) (lf 7453115184498247565320) (lf 105015777091763) (lf 105015777091763)) (node (lf 12913153249393756454942) (lf 891813893100847152) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3522871)) (node (node (lf 10625756950164884652048) (lf 1053944574500208698) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 141300197630113) (lf 909828288926007304) (lf 141300197630113) (lf 141300197630113)) (lf 131407546245323) (lf 3490145)))) (node (node (node (node (lf 548883) (lf 3539313) (lf 548883) (lf 548883)) (node (lf 12013887651) (lf 1053947873974894656) (lf 12013887651) (lf 12013887651)) (node (lf 15235375299) (lf 6124985642184786214924) (lf 15235375299) (lf 15235375299)) (lf 15906480301)) (node (node (lf 80999653353768227677749252) (lf 102262634921995) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 102815948431523) (lf 1103458883646619656) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535388921925) (lf 7305793440084505690132) (lf 44535388921925) (lf 44535388921925)) (lf 2007221)) (node (node (lf 1812111379) (lf 131950456012912) (lf 1812111379) (lf 1812111379)) (node (lf 12953460909) (lf 1103512761596231716) (lf 12953460909) (lf 12953460909)) (node (lf 131955422773392) (lf 7305703374689027883040) (lf 131955422773392) (lf 131955422773392)) (lf 3277079)) (node (node (lf 1286173) (lf 98962489638964) (lf 1286173) (lf 1286173)) (node (lf 1414164371814629402) (lf 5903651732698609958920) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 15504023779) (lf 3162439))) (node (node (node (lf 1597603) (lf 3441021) (lf 1597603) (lf 1597603)) (node (lf 12148121765) (lf 1026940568519524424) (lf 12148121765) (lf 12148121765)) (node (lf 125358017388738) (lf 6051252709085342334988) (lf 125358017388738) (lf 125358017388738)) (lf 16175194319)) (node (node (lf 385041) (lf 125351037042699) (lf 385041) (lf 385041)) (node (lf 1351106279510458380) (lf 1103492968507588616) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 936861435992506508) (lf 7305649325995941199894) (lf 936861435992506508) (lf 936861435992506508)) (lf 16040845503)) (node (node (lf 10182836931262867980292) (lf 85769960620060) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3959873587) (lf 1103503966308384816) (lf 3959873587) (lf 3959873587)) (node (lf 1531287650685190164) (lf 891813892295540772) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 3195173)) (node (node (lf 87971467526284) (lf 918834384642572342) (lf 87971467526284) (lf 87971467526284)) (node (lf 35738356211743) (lf 8191075019440519381000) (lf 35738356211743) (lf 35738356211743)) (lf 125909316706469) (lf 3490125))) (node (node (node (lf 10000375941) (lf 918828887084204043) (lf 10000375941) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 112156629172300) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1035941177349128326) (lf 7010555458514021908492) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16175194321)) (node (node (lf 1695883) (lf 128649974677515) (lf 1695883) (lf 1695883)) (node (lf 7449485359) (lf 1103473178103300116) (lf 7449485359) (lf 7449485359)) (node (lf 14027448519) (lf 7674737329858134196246) (lf 14027448519) (lf 14027448519)) (lf 3326211)) (node (node (lf 1499287) (lf 94563637723180) (lf 1499287) (lf 1499287)) (node (lf 11363716796102272647188) (lf 1103496271203270726) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 122610245066907) (lf 7453376409769309945894) (lf 122610245066907) (lf 122610245066907)) (lf 3522861)) (node (node (lf 10671579287) (lf 100063611879478) (lf 10671579287) (lf 10671579287)) (node (lf 1581121) (lf 7305676339897124077576) (lf 1581121) (lf 1581121)) (lf 1071983720075411622) (lf 3473755))) (node (node (node (lf 1188959098322862084) (lf 98964099989515) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1351817) (lf 131949449314388) (lf 1351817) (lf 1351817)) (node (lf 99740291179273090748661770) (lf 7305631310497920057364) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 811059)) (node (node (lf 3288604689) (lf 9329115232) (lf 3288604689) (lf 3288604689)) (node (lf 16040583343) (lf 1103472079396962336) (lf 16040583343) (lf 16040583343)) (node (lf 62128917192781) (lf 7305793443383040573466) (lf 62128917192781) (lf 62128917192781)) (lf 3244301)) (node (node (lf 50031738740763) (lf 8633895980591412068404) (lf 50031738740763) (lf 50031738740763)) (node (lf 828762948696850582) (lf 5903624711100845686792) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1827035) (lf 891817192172601406) (lf 1827035) (lf 1827035)) (lf 3473723)) (node (node (lf 10805829789) (lf 981886981401952314) (lf 10805829789) (lf 10805829789)) (node (lf 1153027620231053472) (lf 7231979435594699227144) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 131407411765419) (lf 3424613)))) (node (node (node (node (lf 1138821) (lf 3375481) (lf 1138821) (lf 1138821)) (node (lf 29140078338083) (lf 1026932871938015304) (lf 29140078338083) (lf 29140078338083)) (node (lf 46734412128323) (lf 7010429357724455305228) (lf 46734412128323) (lf 46734412128323)) (lf 62129856929871)) (node (node (lf 86321394720901) (lf 105562176749632) (lf 86321394720901) (lf 86321394720901)) (node (lf 129205167022243) (lf 1103464381204840456) (lf 129205167022243) (lf 129205167022243)) (node (lf 1495239061920104516) (lf 8781541973183208931348) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 206716307161204)) (node (node (lf 10403094675) (lf 810733699665920028) (lf 10403094675) (lf 10403094675)) (node (lf 132504104607917) (lf 1103489671985922086) (lf 132504104607917) (lf 132504104607917)) (node (lf 5704933443) (lf 936849888300892192) (lf 5704933443) (lf 5704933443)) (lf 3195163)) (node (node (lf 18143888187405) (lf 8486484157588052852788) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015911276699) (lf 7453178234893030866952) (lf 105015911276699) (lf 105015911276699)) (lf 15772475619) (lf 3293511))) (node (node (node (lf 2483101701) (lf 3383707) (lf 2483101701) (lf 2483101701)) (node (lf 15369412773) (lf 125351037239368) (lf 15369412773) (lf 15369412773)) (node (lf 1026932878448541828) (lf 7231844329804901122060) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 16040943823)) (node (node (lf 385031) (lf 9329115208) (lf 385031) (lf 385031)) (node (lf 97318390292621) (lf 1103463281961631756) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695823) (lf 7674593214670058078230) (lf 1695823) (lf 1695823)) (lf 140753462083774)) (node (node (lf 99516339626131) (lf 85769960816668) (lf 99516339626131) (lf 99516339626131)) (node (lf 12550840499) (lf 134703731900490) (lf 12550840499) (lf 12550840499)) (node (lf 1826967) (lf 7231889380094826070054) (lf 1826967) (lf 1826967)) (lf 3227943)) (node (node (lf 4228128799) (lf 1026920777310076982) (lf 4228128799) (lf 4228128799)) (node (lf 106115691405495) (lf 7010501413119470108680) (lf 106115691405495) (lf 106115691405495)) (lf 1892455) (lf 3260753))) (node (node (node (lf 13221666949) (lf 1080958476085461003) (lf 13221666949) (lf 13221666949)) (node (lf 8486322024707295297670) (lf 1026932871938179148) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120437257) (lf 909828289194442764) (lf 44535120437257) (lf 44535120437257)) (lf 132507057660081)) (node (node (lf 1433759) (lf 119854821228551) (lf 1433759) (lf 1433759)) (node (lf 4228243495) (lf 1103489670777962516) (lf 4228243495) (lf 4228243495)) (node (lf 14966972619) (lf 6051252716781923729434) (lf 14966972619) (lf 14966972619)) (lf 3482023)) (node (node (lf 1319063) (lf 94566053740588) (lf 1319063) (lf 1319063)) (node (lf 9002839869819446395028) (lf 5460866824533992112136) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122060489244826) (lf 882806693443436586) (lf 122060489244826) (lf 122060489244826)) (lf 3260721)) (node (node (lf 14966579351) (lf 1026920778652483638) (lf 14966579351) (lf 14966579351)) (node (lf 1441187619047604256) (lf 7010555456314998652936) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 1974501) (lf 3211615))) (node (node (node (lf 1188989885118226438) (lf 100064618414134) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 1515657) (lf 1053962167626055770) (lf 1515657) (lf 1515657)) (node (lf 129206509478091) (lf 828753600833699860) (lf 129206509478091) (lf 129206509478091)) (lf 2007251)) (node (node (lf 10805715085) (lf 125352379449351) (lf 10805715085) (lf 10805715085)) (node (lf 35737416605713) (lf 891800695001890848) (lf 35737416605713) (lf 35737416605713)) (node (lf 62127843385361) (lf 6272631663363885400096) (lf 62127843385361) (lf 62127843385361)) (lf 3211535)) (node (node (lf 85232590957989897410068490) (lf 864790092555223092) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12416639157) (lf 7010429355525432049672) (lf 12416639157) (lf 12416639157)) (node (lf 1826975) (lf 936856486981271620) (lf 1826975) (lf 1826975)) (lf 3244351)) (node (node (lf 12953329821) (lf 1053944575440011322) (lf 12953329821) (lf 12953329821)) (node (lf 5033730115) (lf 7674728314962298044424) (lf 5033730115) (lf 5033730115)) (lf 1071986469458493610) (lf 3457383))))) (node (node (node (node (node (lf 155653) (lf 3162479) (lf 155653) (lf 155653)) (node (lf 2617548835) (lf 105561169920064) (lf 2617548835) (lf 2617548835)) (node (lf 13624713411) (lf 8781559980984648679432) (lf 13624713411) (lf 13624713411)) (lf 15906726093)) (node (node (lf 614411) (lf 100063611633675) (lf 614411) (lf 614411)) (node (lf 58827831894059) (lf 131949449314400) (lf 58827831894059) (lf 58827831894059)) (node (lf 129206509461699) (lf 7674611227969055965204) (lf 129206509461699) (lf 129206509461699)) (lf 134155586912434)) (node (node (lf 14026940553) (lf 126452897874022) (lf 14026940553) (lf 14026940553)) (node (lf 11216124835161333678096) (lf 134702523777060) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 101553901350691461298454544) (lf 7674584212968361459744) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3178773)) (node (node (lf 120409073885339) (lf 1035926877187407924) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953526453) (lf 8191020976244990836744) (lf 12953526453) (lf 12953526453)) (node (lf 193520556703776) (lf 1071965575314260038) (lf 193520556703776) (lf 193520556703776)) (lf 3440961))) (node (node (node (lf 1335431) (lf 3506553) (lf 1335431) (lf 1335431)) (node (lf 10773348923200854310916) (lf 6443139144) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 55531042086981) (lf 8191020978444014092300) (lf 55531042086981) (lf 55531042086981)) (lf 13503521126143666798638)) (node (node (lf 112710479093893) (lf 5637734407) (lf 112710479093893) (lf 112710479093893)) (node (lf 8633913991695749628042) (lf 1103478674856214536) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 114912724082829) (lf 7305604289999667413014) (lf 114912724082829) (lf 114912724082829)) (lf 2105589)) (node (node (lf 14161240211) (lf 864776895194464284) (lf 14161240211) (lf 14161240211)) (node (lf 132504104607889) (lf 1103478677137915946) (lf 132504104607889) (lf 132504104607889)) (node (lf 1728659) (lf 7674737335355692335136) (lf 1728659) (lf 1728659)) (lf 3440925)) (node (node (lf 88521223397525) (lf 1053941276905127988) (lf 88521223397525) (lf 88521223397525)) (node (lf 104466155389082) (lf 6493974564656153624584) (lf 104466155389082) (lf 104466155389082)) (lf 8634112179769926238370) (lf 3162443))) (node (node (node (lf 2483200005) (lf 9060483083) (lf 2483200005) (lf 2483200005)) (node (lf 125906229436549) (lf 1053967664244621384) (lf 125906229436549) (lf 125906229436549)) (node (lf 12027628456416746422278) (lf 7010501415318493364236) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 1974385)) (node (node (lf 1187979) (lf 112158239719431) (lf 1187979) (lf 1187979)) (node (lf 1062946280693907596) (lf 1103478675124649996) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5302214727) (lf 891813891356016662) (lf 5302214727) (lf 5302214727)) (lf 3162371)) (node (node (lf 810733704834072708) (lf 810742498980167724) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12282388627) (lf 1103490773108179006) (lf 12282388627) (lf 12282388627)) (node (lf 1794139) (lf 891813892429758502) (lf 1794139) (lf 1794139)) (lf 3195179)) (node (node (lf 4228112407) (lf 918834385984782390) (lf 4228112407) (lf 4228112407)) (node (lf 12953575583) (lf 7010510420318724866056) (lf 12953575583) (lf 12953575583)) (lf 16040911047) (lf 3424597))) (node (node (node (lf 319495) (lf 918833285130780683) (lf 319495) (lf 319495)) (node (lf 1450151) (lf 1080976068808933452) (lf 1450151) (lf 1450151)) (node (lf 50033081294923) (lf 7305586274501646270484) (lf 50033081294923) (lf 50033081294923)) (lf 9445818464107209818288)) (node (node (lf 1140957193) (lf 125351037239307) (lf 1140957193) (lf 1140957193)) (node (lf 12819243183) (lf 134702523662358) (lf 12819243183) (lf 12819243183)) (node (lf 1712209) (lf 828753601236353050) (lf 1712209) (lf 1712209)) (lf 3211529)) (node (node (lf 1220745) (lf 1053936878858616876) (lf 1220745) (lf 1220745)) (node (lf 34638307581975) (lf 828739306377019400) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332690034767) (lf 7453376411968333201450) (lf 53332690034767) (lf 53332690034767)) (lf 3473717)) (node (node (lf 53330676293661) (lf 102260219117626) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691323553) (lf 855785093397463048) (lf 106115691323553) (lf 106115691323553)) (lf 1630363545429098538) (lf 3375457)))) (node (node (node (node (lf 286731) (lf 3408241) (lf 286731) (lf 286731)) (node (lf 12013838499) (lf 105561170116672) (lf 12013838499) (lf 12013838499)) (node (lf 14161600707) (lf 5682263784414951669772) (lf 14161600707) (lf 14161600707)) (lf 16175177901)) (node (node (lf 1663115) (lf 1035930175722176523) (lf 1663115) (lf 1663115)) (node (lf 90068884532267569981440010) (lf 1053968764695822438) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8634004080183119200394) (lf 936849887495585812) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 958549)) (node (node (lf 7674638256168252833928) (lf 128650914381831) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12953460911) (lf 1103492970386636836) (lf 12953460911) (lf 12953460911)) (node (lf 114912791199888) (lf 7674593220167616217120) (lf 114912791199888) (lf 114912791199888)) (lf 3162391)) (node (node (lf 8043492070650799079562) (lf 918833286473154612) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 34638576050203) (lf 7231799291609604079624) (lf 34638576050203) (lf 34638576050203)) (node (lf 6778806339) (lf 7674737351848366751806) (lf 6778806339) (lf 6778806339)) (lf 3547567))) (node (node (node (lf 1597579) (lf 3375485) (lf 1597579) (lf 1597579)) (node (lf 15369281699) (lf 131948912214088) (lf 15369281699) (lf 15369281699)) (node (lf 97926681115941660810297348) (lf 6272586616372495335436) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 132507192090831)) (node (node (lf 7526974222789667537028) (lf 119855827861576) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 24741897609229) (lf 1103489669972656136) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323533) (lf 7305631311597431685142) (lf 130306155323533) (lf 130306155323533)) (lf 17248936159)) (node (node (lf 46732801122323) (lf 981870486714122268) (lf 46732801122323) (lf 46732801122323)) (node (lf 3959857203) (lf 1103490772168654896) (lf 3959857203) (lf 3959857203)) (node (lf 1531287650685304900) (lf 7305658340891777351716) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 3244321)) (node (node (lf 87971467575444) (lf 7527136373262611120182) (lf 87971467575444) (lf 87971467575444)) (node (lf 35738356244527) (lf 7305631303900850290696) (lf 35738356244527) (lf 35738356244527)) (lf 13134604253569890156580) (lf 3391821))) (node (node (node (lf 10000343173) (lf 85769960259591) (lf 10000343173) (lf 10000343173)) (node (lf 10846928735012479320070) (lf 126451891093576) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13893165251) (lf 7010528436916257636364) (lf 13893165251) (lf 13893165251)) (lf 1657386792661942320)) (node (node (lf 1695889) (lf 9060483156) (lf 1695889) (lf 1695889)) (node (lf 3288719403) (lf 1103490769752735756) (lf 3288719403) (lf 3288719403)) (node (lf 7449731143) (lf 7305793441184017317910) (lf 7449731143) (lf 7449731143)) (lf 3252619)) (node (node (lf 1252030385236402182) (lf 819749698234925100) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 1482805) (lf 1103503967650562116) (lf 1482805) (lf 1482805)) (node (lf 1558297154224209946) (lf 1071957877524906022) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3440941)) (node (node (lf 10805829783) (lf 100062001266742) (lf 10805829783) (lf 10805829783)) (node (lf 12819292335) (lf 7674593206973476683784) (lf 12819292335) (lf 12819292335)) (lf 131407143526567) (lf 3359067))) (node (node (node (lf 1368199) (lf 1053941275965161483) (lf 1368199) (lf 1368199)) (node (lf 1450149) (lf 125352379449428) (lf 1450149) (lf 1450149)) (node (lf 58829979639883) (lf 7305604288900155785236) (lf 58829979639883) (lf 58829979639883)) (lf 974931)) (node (node (lf 2214731785) (lf 131950455947360) (lf 2214731785) (lf 2214731785)) (node (lf 16040452267) (lf 1103496267982045206) (lf 16040452267) (lf 16040452267)) (node (lf 62128917192783) (lf 891813891624452122) (lf 62128917192783) (lf 62128917192783)) (lf 3326217)) (node (node (lf 828750302433935496) (lf 819754093865517108) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 105015777091751) (lf 7674476113383164837896) (lf 105015777091751) (lf 105015777091751)) (node (lf 1576312652513787934) (lf 936849889374634032) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3359035)) (node (node (lf 87046201075363972919820304) (lf 102262635036730) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 869299194036617376) (lf 936849886690279432) (lf 869299194036617376) (lf 869299194036617376)) (lf 130307900137643) (lf 3514795)))) (node (node (node (node (lf 548899) (lf 3359091) (lf 548899) (lf 548899)) (node (lf 15235113123) (lf 1080969471739166784) (lf 15235113123) (lf 15235113123)) (node (lf 8338874188302428700867) (lf 6272559594774731063308) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 8855504637150434525356)) (node (node (lf 81000833945388945089052676) (lf 102263910498362) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 129204227498147) (lf 666607519493423112) (lf 129204227498147) (lf 129204227498147)) (node (lf 44535388921869) (lf 7674728321559367811092) (lf 44535388921869) (lf 44535388921869)) (lf 8121147495)) (node (node (lf 1812127763) (lf 131949449314315) (lf 1812127763) (lf 1812127763)) (node (lf 11879686289) (lf 1103478676869480486) (lf 11879686289) (lf 11879686289)) (node (lf 131955422757008) (lf 7674638256163890004000) (lf 131955422757008) (lf 131955422757008)) (lf 3293463)) (node (node (lf 18143888236565) (lf 1053941275965423668) (lf 18143888236565) (lf 18143888236565)) (node (lf 1414164371814563866) (lf 6125012661583527231496) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 15772459235) (lf 3211591))) (node (node (node (lf 7158066364012550996100) (lf 3473789) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611185285) (lf 1035947767908483144) (lf 11611185285) (lf 11611185285)) (node (lf 112163408068740) (lf 6125039685380314759180) (lf 112163408068740) (lf 112163408068740)) (lf 16175194287)) (node (node (lf 647185) (lf 8053653511) (lf 647185) (lf 647185)) (node (lf 1351104630041640972) (lf 1103496267042521096) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1062963875027697804) (lf 7674584207470803320854) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 17181819102)) (node (node (lf 10182981046450943836164) (lf 918820093944234012) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3691405347) (lf 1103512762401538096) (lf 3691405347) (lf 3691405347)) (node (lf 1827027) (lf 936849888569327652) (lf 1827027) (lf 1827027)) (lf 3227941)) (node (node (lf 1302559) (lf 100061195862070) (lf 1302559) (lf 1302559)) (node (lf 96111964126363120197550110) (lf 8781370829800298774536) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 15906676933) (lf 3178833))) (node (node (node (lf 11074117765) (lf 94564442800139) (lf 11074117765) (lf 11074117765)) (node (lf 12282290339) (lf 1080976068271833164) (lf 12282290339) (lf 12282290339)) (node (lf 44535120453701) (lf 7305703363693911605260) (lf 44535120453701) (lf 44535120453701)) (lf 16175194289)) (node (node (lf 1302663) (lf 8053751819) (lf 1302663) (lf 1302663)) (node (lf 3154468903) (lf 1103478675661520916) (lf 3154468903) (lf 3154468903)) (node (lf 14966989007) (lf 8191246163922941165590) (lf 14966989007) (lf 14966989007)) (lf 3350935)) (node (node (lf 12282159251) (lf 1026915279751938092) (lf 12282159251) (lf 12282159251)) (node (lf 1387172460461588500) (lf 1103503967784779846) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 122610245001371) (lf 7674737338654227218470) (lf 122610245001371) (lf 122610245001371)) (lf 3178801)) (node (node (lf 12819095707) (lf 981884780768084022) (lf 12819095707) (lf 12819095707)) (node (lf 35738356162593) (lf 7453250292487068925960) (lf 35738356162593) (lf 35738356162593)) (lf 16175128805) (lf 3490139))) (node (node (node (lf 9740205138888510980100) (lf 98965375615028) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12416589961) (lf 119854821277786) (lf 12416589961) (lf 12416589961)) (node (lf 99740291233317385855918090) (lf 7674566191972782178324) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 679987)) (node (node (lf 5436088337) (lf 1035953265466703883) (lf 5436088337) (lf 5436088337)) (node (lf 1450033) (lf 1103478676466827296) (lf 1450033) (lf 1450033)) (node (lf 62127843418129) (lf 7453376403172240179226) (lf 62127843418129) (lf 62127843418129)) (lf 3260685)) (node (node (lf 50031738707987) (lf 819754096281436212) (lf 50031738707987) (lf 50031738707987)) (node (lf 855785096552431766) (lf 6124985639985762959368) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14967070879) (lf 936853188446388286) (lf 14967070879) (lf 14967070879)) (lf 3506491)) (node (node (lf 106113677910173) (lf 102262635233338) (lf 106113677910173) (lf 106113677910173)) (node (lf 1153027619828400288) (lf 7453340364479616499720) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 129207851638955) (lf 3457381)))) (node (node (node (node (lf 1204357) (lf 3408249) (lf 1204357) (lf 1204357)) (node (lf 55528894275619) (lf 1035940071326974024) (lf 55528894275619) (lf 55528894275619)) (node (lf 55530505150531) (lf 7231790286609372577804) (lf 55530505150531) (lf 55530505150531)) (lf 62129856897103)) (node (node (lf 95118293082253) (lf 1026926274868150283) (lf 95118293082253) (lf 95118293082253)) (node (lf 6862972516324592599178) (lf 1103469878763061256) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1495239061920104460) (lf 7674755343157132083220) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 206716307161204)) (node (node (lf 12013707411) (lf 810733702887145500) (lf 12013707411) (lf 12013707411)) (node (lf 132503030833297) (lf 1103490771497566246) (lf 132503030833297) (lf 132503030833297)) (node (lf 5704933395) (lf 7305766425083811184672) (lf 5704933395) (lf 5704933395)) (lf 3244315)) (node (node (lf 1279039888305635348) (lf 981883682867068980) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 105015911211163) (lf 7674539163777948139528) (lf 105015911211163) (lf 105015911211163)) (lf 15504007363) (lf 3342663))) (node (node (node (lf 4630585349) (lf 100064618266635) (lf 4630585349) (lf 4630585349)) (node (lf 15369281669) (lf 126450683084872) (lf 15369281669) (lf 15369281669)) (node (lf 125358017388676) (lf 7305631306099873546252) (lf 125358017388676) (lf 125358017388676)) (lf 16040943791)) (node (node (lf 385055) (lf 1026932871938015243) (lf 385055) (lf 385055)) (node (lf 95119232770189) (lf 1103469879031496716) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465227) (lf 828755799991205910) (lf 5436465227) (lf 5436465227)) (lf 15973728446)) (node (node (lf 10537312389) (lf 1026906485001322524) (lf 10537312389) (lf 10537312389)) (node (lf 12148170915) (lf 134704134553680) (lf 12148170915) (lf 12148170915)) (node (lf 1630359) (lf 828759099599880230) (lf 1630359) (lf 1630359)) (lf 3260711)) (node (node (lf 6375612447) (lf 1035927976699035702) (lf 6375612447) (lf 6375612447)) (node (lf 106115691405487) (lf 7453223270889304653832) (lf 106115691405487) (lf 106115691405487)) (lf 61029808136231) (lf 3293521))) (node (node (node (lf 13221798021) (lf 94566053412875) (lf 13221798021) (lf 13221798021)) (node (lf 11879637157) (lf 112158239883340) (lf 11879637157) (lf 11879637157)) (node (lf 1477224663142154308) (lf 936849886958714892) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 17248952529)) (node (node (lf 1695903) (lf 119855828107354) (lf 1695903) (lf 1695903)) (node (lf 7449468967) (lf 891794097932124180) (lf 7449468967) (lf 7449468967)) (node (lf 16040714443) (lf 6125039693076896153626) (lf 16040714443) (lf 16040714443)) (lf 3514795)) (node (node (lf 1237129) (lf 981879284820557868) (lf 1237129) (lf 1237129)) (node (lf 1098977826827436180) (lf 5682227753418909384712) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 122060489179290) (lf 891813892698193962) (lf 122060489179290) (lf 122060489179290)) (lf 3309873)) (node (node (lf 14966841503) (lf 1035927977907241014) (lf 14966841503) (lf 14966841503)) (node (lf 1441187619047604256) (lf 7231916385199915925512) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 16108011748) (lf 3244383))) (node (node (node (lf 1122437) (lf 100060390408203) (lf 1122437) (lf 1122437)) (node (lf 828759099600830600) (lf 1080983765390327898) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 120410282221763) (lf 7305658332095684329492) (lf 120410282221763) (lf 120410282221763)) (lf 2007219)) (node (node (lf 11879456909) (lf 125352379449355) (lf 11879456909) (lf 11879456909)) (node (lf 62126769446957) (lf 1103490771094913056) (lf 62126769446957) (lf 62126769446957)) (node (lf 62128917192721) (lf 6493992592248802672672) (lf 62128917192721) (lf 62128917192721)) (lf 3244303)) (node (node (lf 102815008792731) (lf 98961684234292) (lf 102815008792731) (lf 102815008792731)) (node (lf 12416639157) (lf 7231790284410349322248) (lf 12416639157) (lf 12416639157)) (node (lf 53332689952801) (lf 1071964475802632260) (lf 53332689952801) (lf 53332689952801)) (lf 3309887)) (node (node (lf 106113677893777) (lf 1080966173204283450) (lf 106113677893777) (lf 106113677893777)) (node (lf 5033746499) (lf 8191237149027105013768) (lf 5033746499) (lf 5033746499)) (lf 1062978719843958954) (lf 3359083))))) (node (node (node (node (node (lf 286725) (lf 3285391) (lf 286725) (lf 286725)) (node (lf 2885984291) (lf 918839885153534016) (lf 2885984291) (lf 2885984291)) (node (lf 14161584323) (lf 8191291192222633558024) (lf 14161584323) (lf 14161584323)) (lf 15906726061)) (node (node (lf 1155211) (lf 100064887242806) (lf 1155211) (lf 1155211)) (node (lf 58827831861283) (lf 1035953266674679908) (lf 58827831861283) (lf 58827831861283)) (node (lf 129207314800843) (lf 7305703368091958116372) (lf 129207314800843) (lf 129207314800843)) (lf 2007157)) (node (node (lf 11879587985) (lf 126451891093515) (lf 11879587985) (lf 11879587985)) (node (lf 11879702701) (lf 1103486373316771876) (lf 11879702701) (lf 11879702701)) (node (lf 132505178595533) (lf 6494001599448057430048) (lf 132505178595533) (lf 132505178595533)) (lf 3195157)) (node (node (lf 120409073901723) (lf 98964100153396) (lf 120409073901723) (lf 120409073901723)) (node (lf 1515701) (lf 8781316786604770230280) (lf 1515701) (lf 1515701)) (node (lf 1859683) (lf 936859785516154954) (lf 1859683) (lf 1859683)) (lf 3473729))) (node (node (node (lf 1597575) (lf 3539321) (lf 1597575) (lf 1597575)) (node (lf 10773348927598900822020) (lf 125351037141064) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 46734412128261) (lf 8781316788803793485836) (lf 46734412128261) (lf 46734412128261)) (lf 13503521126143398363182)) (node (node (lf 112711552835717) (lf 9060384840) (lf 112711552835717) (lf 112711552835717)) (node (lf 1417261) (lf 101164197519368) (lf 1417261) (lf 1417261)) (node (lf 130305886871749) (lf 8781343815899115896854) (lf 130305886871749) (lf 130305886871749)) (lf 2105581)) (node (node (lf 7748434236364146507923) (lf 864776898415689756) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8855301943827497320592) (lf 134702523875376) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14698569923) (lf 8191246169420499304480) (lf 14698569923) (lf 14698569923)) (lf 3490077)) (node (node (lf 88521223397517) (lf 1080962874669400116) (lf 88521223397517) (lf 88521223397517)) (node (lf 102816283967642) (lf 828750301493461000) (lf 102816283967642) (lf 102816283967642)) (lf 1876069) (lf 3195211))) (node (node (node (lf 4630683653) (lf 85770967253020) (lf 4630683653) (lf 4630683653)) (node (lf 8412526040113556504708) (lf 1080989262411497544) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217785703672605851654) (lf 828753600296828940) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 62129856716849)) (node (node (lf 1187975) (lf 112159246712908) (lf 1187975) (lf 1187975)) (node (lf 1062944631225090188) (lf 134702523580428) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6375989323) (lf 936849887629803542) (lf 6375989323) (lf 6375989323)) (lf 3187075)) (node (node (lf 1237015) (lf 819749695013699628) (lf 1237015) (lf 1237015)) (node (lf 12550824099) (lf 1103496270666399806) (lf 12550824099) (lf 12550824099)) (node (lf 52232909840411) (lf 909828290939273254) (lf 52232909840411) (lf 52232909840411)) (lf 3244331)) (node (node (lf 6375596055) (lf 8486421108292781178934) (lf 6375596055) (lf 6375596055)) (node (lf 12819325111) (lf 7231871349203642138632) (lf 12819325111) (lf 12819325111)) (lf 16040911015) (lf 3473749))) (node (node (node (lf 581639) (lf 981883680853491723) (lf 581639) (lf 581639)) (node (lf 1515687) (lf 119854821228628) (lf 1515687) (lf 1515687)) (node (lf 58829174317131) (lf 7674521155976508391444) (lf 58829174317131) (lf 58829174317131)) (lf 958563)) (node (node (lf 2214731789) (lf 126452897726560) (lf 2214731789) (lf 2214731789)) (node (lf 16040468655) (lf 1103489670912180246) (lf 16040468655) (lf 16040468655)) (node (lf 62127843434573) (lf 7305658335394219212826) (lf 62127843434573) (lf 62127843434573)) (lf 3227913)) (node (node (lf 1515669) (lf 1080958476622889004) (lf 1515669) (lf 1515669)) (node (lf 65424633159703) (lf 7231754255613330292744) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332690034719) (lf 7674737340853250474026) (lf 53332690034719) (lf 53332690034719)) (lf 3506485)) (node (node (lf 53330676293649) (lf 981886979388538938) (lf 53330676293649) (lf 53330676293649)) (node (lf 141300197744817) (lf 882806691161735176) (lf 141300197744817) (lf 141300197744817)) (lf 1630363545428901930) (lf 3408225)))) (node (node (node (node (lf 548875) (lf 3457393) (lf 548875) (lf 548875)) (node (lf 15235063971) (lf 1026926276210622528) (lf 15235063971) (lf 15235063971)) (node (lf 15235342531) (lf 5903624713299868942348) (lf 15235342531) (lf 15235342531)) (lf 15906676941)) (node (node (lf 1155085) (lf 1053944576715079738) (lf 1155085) (lf 1155085)) (node (lf 102816082665643) (lf 1080990362460094566) (lf 102816082665643) (lf 102816082665643)) (node (lf 8634058124478159274122) (lf 7305766418486741418004) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 958517)) (node (node (lf 1204243) (lf 128650914381835) (lf 1204243) (lf 1204243)) (node (lf 16174686383) (lf 1103496268921569316) (lf 16174686383) (lf 16174686383)) (node (lf 1080978823360118928) (lf 7305676353091263610912) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3211543)) (node (node (lf 8043618172539944263818) (lf 918833288083767348) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 32439015923739) (lf 7305586267904576503816) (lf 32439015923739) (lf 32439015923739)) (node (lf 7181492323) (lf 8191246189211708604484) (lf 7181492323) (lf 7181492323)) (lf 3178821))) (node (node (node (lf 1335443) (lf 3391869) (lf 1335443) (lf 1335443)) (node (lf 125905692565667) (lf 8053751880) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907840311491) (lf 828747003226963980) (lf 125907840311491) (lf 125907840311491)) (lf 16175194343)) (node (node (lf 7527046280383705464964) (lf 9060483144) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941055082509) (lf 891787500862357512) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886822541) (lf 7674566193072293806102) (lf 130305886822541) (lf 130305886822541)) (lf 17248936127)) (node (node (lf 46732801187861) (lf 1026906483658915868) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557187619) (lf 1103492971191943216) (lf 3557187619) (lf 3557187619)) (node (lf 1531287650685304852) (lf 7010528450110397169700) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 3277089)) (node (node (lf 87971467575436) (lf 864791189650931766) (lf 87971467575436) (lf 87971467575436)) (node (lf 35738356244511) (lf 7453205256490795139080) (lf 35738356244511) (lf 35738356244511)) (lf 1603345245796859940) (lf 3440973))) (node (node (node (lf 11074084997) (lf 85769960259595) (lf 11074084997) (lf 11074084997)) (node (lf 10847144907794593103878) (lf 128650914381896) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15503777987) (lf 7453250294686092181516) (lf 15503777987) (lf 15503777987)) (lf 202317723467824)) (node (node (lf 1302667) (lf 6443139083) (lf 1302667) (lf 1302667)) (node (lf 3288719399) (lf 1103503963892465676) (lf 3288719399) (lf 3288719399)) (node (lf 7449862223) (lf 7674728322658879438870) (lf 7449862223) (lf 7449862223)) (lf 3260675)) (node (node (lf 12282159251) (lf 837764096744439852) (lf 12282159251) (lf 12282159251)) (node (lf 1387172460461703204) (lf 1103512763743715396) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1558295504352788506) (lf 7305766428382346068006) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3457325)) (node (node (lf 12819112095) (lf 1035927976699134006) (lf 12819112095) (lf 12819112095)) (node (lf 12819292319) (lf 8781397851398063046664) (lf 12819292319) (lf 12819292319)) (lf 127008828350631) (lf 3391835))) (node (node (node (lf 1630343) (lf 1080962874132037643) (lf 1630343) (lf 1630343)) (node (lf 12416491657) (lf 126451891093588) (lf 12416491657) (lf 12416491657)) (node (lf 58829979607107) (lf 7674539170375017906196) (lf 58829979607107) (lf 58829979607107)) (lf 974899)) (node (node (lf 3288473609) (lf 9060679776) (lf 3288473609) (lf 3288473609)) (node (lf 12819226791) (lf 1103489671180615706) (lf 12819226791) (lf 12819226791)) (node (lf 53331750395977) (lf 936849887898239002) (lf 53331750395977) (lf 53331750395977)) (lf 3178765)) (node (node (lf 1269787) (lf 8043600170231632674868) (lf 1269787) (lf 1269787)) (node (lf 855785096552530086) (lf 8781280757807751200776) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 1576312102422429726) (lf 7305766433879904206896) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3391803)) (node (node (lf 10625756967207516225552) (lf 918836586618650682) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1153027620231119024) (lf 999900281473581064) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 131407411962059) (lf 3375461)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473779) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8338730055520019054755) (lf 981896874993221704) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1613893) (lf 6493920523659648335884) (lf 1613893) (lf 1613893)) (lf 1957999)) (node (node (lf 81000834017446539126980612) (lf 105562176553024) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 129205167038635) (lf 1103463281693196296) (lf 129205167038635) (lf 129205167038635)) (node (lf 42336231399437) (lf 7453376399873705295892) (lf 42336231399437) (lf 42336231399437)) (lf 8121147447)) (node (node (lf 3422740499) (lf 131950724448368) (lf 3422740499) (lf 3422740499)) (node (lf 16174686381) (lf 101166210785318) (lf 16174686381) (lf 16174686381)) (node (lf 1728595) (lf 882806692772347936) (lf 1728595) (lf 1728595)) (lf 3326231)) (node (node (lf 18143888236557) (lf 98964100251700) (lf 18143888236557) (lf 18143888236557)) (node (lf 1414162721943142426) (lf 7231817306008113594376) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 15369789635) (lf 3227975))) (node (node (node (lf 872488965) (lf 3506557) (lf 872488965) (lf 872488965)) (node (lf 15369347237) (lf 1053962166686400584) (lf 15369347237) (lf 15369347237)) (node (lf 1026932878448541828) (lf 6493974566855176880140) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 16040943847)) (node (node (lf 253963) (lf 9060679752) (lf 253963) (lf 253963)) (node (lf 1351106279510409228) (lf 1103512759717183496) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1062962225558880396) (lf 828753600967917590) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 17181819070)) (node (node (lf 10537312403) (lf 85769960718364) (lf 10537312403) (lf 10537312403)) (node (lf 3691405331) (lf 134703329247300) (lf 3691405331) (lf 3691405331)) (node (lf 1728711) (lf 7674737337554715590692) (lf 1728711) (lf 1728711)) (lf 3162407)) (node (node (lf 2214846491) (lf 981884780365283382) (lf 2214846491) (lf 2214846491)) (node (lf 11732417495893667069982) (lf 6493992579054663139336) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 15369543845) (lf 3211601))) (node (node (node (lf 13221601413) (lf 1026915279751708683) (lf 13221601413) (lf 13221601413)) (node (lf 12282355879) (lf 112158239785036) (lf 12282355879) (lf 12282355879)) (node (lf 40136939708425) (lf 882806691430170636) (lf 40136939708425) (lf 40136939708425)) (lf 16175177937)) (node (node (lf 1433735) (lf 9329115220) (lf 1433735) (lf 1433735)) (node (lf 4228243499) (lf 134702523645972) (lf 4228243499) (lf 4228243499)) (node (lf 16040730831) (lf 7674755344256643710998) (lf 16040730831) (lf 16040730831)) (lf 3416479)) (node (node (lf 10805764245) (lf 94566053642284) (lf 10805764245) (lf 10805764245)) (node (lf 1098979476296319140) (lf 1103512763877933126) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 120410684874907) (lf 7010555475006696325162) (lf 120410684874907) (lf 120410684874907)) (lf 3211569)) (node (node (lf 14966579355) (lf 981884782378696758) (lf 14966579355) (lf 14966579355)) (node (lf 175926223028272) (lf 7674611221371986198536) (lf 175926223028272) (lf 175926223028272)) (lf 1892581) (lf 3539291))) (node (node (node (lf 9740205138888510980100) (lf 837769595577647158) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1515697) (lf 1026940569861783642) (lf 1515697) (lf 1515697)) (node (lf 99740291233317385788735498) (lf 7305649324896429572116) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 13651122103079349665842)) (node (node (lf 5436219409) (lf 1053967664244621323) (lf 5436219409) (lf 5436219409)) (node (lf 35737416622125) (lf 134702523744288) (lf 35737416622125) (lf 35737416622125)) (node (lf 62128917192777) (lf 7674737332057157451802) (lf 62128917192777) (lf 62128917192777)) (lf 3326221)) (node (node (lf 85231410240267290920763402) (lf 837768494790950964) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 855784546461073558) (lf 6493920521460625080328) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14967070927) (lf 891820490707484740) (lf 14967070927) (lf 14967070927)) (lf 3522875)) (node (node (lf 12953329823) (lf 1026922977675739194) (lf 12953329823) (lf 12953329823)) (node (lf 1597507) (lf 7674701293364533772296) (lf 1597507) (lf 1597507)) (lf 1071986469458690250) (lf 3506533)))) (node (node (node (node (lf 1335429) (lf 3424633) (lf 1335429) (lf 1335429)) (node (lf 29140078338053) (lf 1080976068271767624) (lf 29140078338053) (lf 29140078338053)) (node (lf 46734412161093) (lf 7305577262904345001996) (lf 46734412161093) (lf 46734412161093)) (lf 62129856897071)) (node (node (lf 112710479126669) (lf 1035933474257109003) (lf 112710479126669) (lf 112710479126669)) (node (lf 8633859947400709554314) (lf 1103472077786349576) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1495237412451287052) (lf 8191291198819703324692) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 206716307161204)) (node (node (lf 14161191059) (lf 819740898920677404) (lf 14161191059) (lf 14161191059)) (node (lf 12953460881) (lf 1103496269055787046) (lf 12953460881) (lf 12953460881)) (node (lf 6107586579) (lf 7305793446681575456800) (lf 6107586579) (lf 6107586579)) (lf 3277083)) (node (node (lf 1279039888305635340) (lf 98964100350004) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 102816351084699) (lf 6051252706886319079432) (lf 102816351084699) (lf 102816351084699)) (lf 15504007331) (lf 3408201))) (node (node (node (lf 1409392645) (lf 105562176487435) (lf 1409392645) (lf 1409392645)) (node (lf 99517413499013) (lf 128649974775880) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630279) (lf 7453205258689818394636) (lf 1630279) (lf 1630279)) (lf 16040911055)) (node (node (lf 647199) (lf 1035940071326973963) (lf 647199) (lf 647199)) (node (lf 97318390243469) (lf 1103472078054785036) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465223) (lf 7305703369191469744150) (lf 5436465223) (lf 5436465223)) (lf 2105585)) (node (node (lf 12147990677) (lf 1035913684256079900) (lf 12147990677) (lf 12147990677)) (node (lf 12148170899) (lf 134705074077790) (lf 12148170899) (lf 12148170899)) (node (lf 14967005383) (lf 7305703377987562766374) (lf 14967005383) (lf 14967005383)) (lf 3309863)) (node (node (lf 2080595991) (lf 1053942375476953142) (lf 2080595991) (lf 2080595991)) (node (lf 12953575611) (lf 6272640657369000624136) (lf 12953575611) (lf 12953575611)) (lf 13208400242012121219110) (lf 3342673))) (node (node (node (lf 1105927) (lf 94567329103916) (lf 1105927) (lf 1105927)) (node (lf 12416508069) (lf 1026932873280389196) (lf 12416508069) (lf 12416508069)) (node (lf 1477224663142154248) (lf 1071957875780075532) (lf 1477224663142154248) (lf 1477224663142154248)) (lf 17248952497)) (node (node (lf 1695919) (lf 119854821228555) (lf 1695919) (lf 1695919)) (node (lf 7449600047) (lf 1103490770289606676) (lf 7449600047) (lf 7449600047)) (node (lf 14966972615) (lf 828750302701420570) (lf 14966972615) (lf 14966972615)) (lf 3547567)) (node (node (lf 1515671) (lf 94566053838892) (lf 1515671) (lf 1515671)) (node (lf 1098979476296204436) (lf 5903588682303826657288) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 120410617757850) (lf 936849888971980842) (lf 120410617757850) (lf 120410617757850)) (lf 3375413)) (node (node (lf 1318945) (lf 1053942376416755766) (lf 1318945) (lf 1318945)) (node (lf 175926222913568) (lf 7305703361494888349704) (lf 175926222913568) (lf 175926222913568)) (lf 1925227) (lf 3277151))) (node (node (node (lf 106507) (lf 100064618610742) (lf 106507) (lf 106507)) (node (lf 1400875) (lf 125352379449440) (lf 1400875) (lf 1400875)) (node (lf 129206375243971) (lf 7674593213570546450452) (lf 129206375243971) (lf 129206375243971)) (lf 1859795)) (node (node (lf 14026940557) (lf 125353654681700) (lf 14026940557) (lf 14026940557)) (node (lf 62126769446929) (lf 1103473179177041956) (lf 62126769446929) (lf 62126769446929)) (node (lf 101553310987325458780586000) (lf 7010501426313609642016) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3260687)) (node (node (lf 120407194837147) (lf 981883680853655604) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953526455) (lf 7305577260705321746440) (lf 12953526455) (lf 12953526455)) (node (lf 193520556818512) (lf 909835988728627270) (lf 193520556818512) (lf 193520556818512)) (lf 3350935)) (node (node (lf 12953329809) (lf 918839882200711232) (lf 12953329809) (lf 12953329809)) (node (lf 5570617411) (lf 8781532959386884407304) (lf 5570617411) (lf 5570617411)) (lf 1071985919098699946) (lf 3441003))))))
set_option maxRecDepth 524288 in
private def p31786 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ca770c081022606540bb4edf8b4200d276ec7650e9f20443a74e7181de39c276dc61305853b6616880f307aa0c0237cc6130961030e06184c10afa1be4414872b0f6a07bc17e85029daf1c443bd47498c0e0b1238fc7490e3d1df63f0877c8e3320a438c4ed580fe03a4157804101253b4e04481d71d9d36d60458db4849f019412740c381ee130406146ff8dfe030a768c10b09a60382767c10b1d9b13540704ecb9ca6025a764c30f01c11c2e403870a9d8f1164280c6470a013b161ea81e89d87020c73b4ec18f261b8a75fc8130f1a1e2c1ef4ebd8e361e5275dc38106dd3a961fe8ea484a309440614eb58f2a1e9e41587a68f2f022c17080e080ef018406186f910521b8c03b80071c690c7618e80e08dfb030c37c86fd1052206437187971d6a1112247c08d091d3ae603682e301c13ade22d84fe9d6307040408eb09d6b002403b4eb386ca1cfa758c1151d5f0d9473b4ead806e025a755c6e70e8d1c0e38180c29d53030c37c88290dc601da753c06102953a962f084769b9715f46e54ea38dce1ee21c7c38f1b6d3a8637c80c29c6b38d41274e9b80c23a6a74fc6e70eb13a76076807b80c201ea74dc03b00e53a6607682cf0e7d39860308e4e9caf0f541824e3f8afa141239fc0611cae1f8439f824d0022001c71f4e5780c21bac38a8e6084a3395c1284e9780c20532721c0c31c8607ba74ac7110e39391e00b80c31c8e1b223a5c7e10e9539260458e488f3b1dfc3ce4e539ca6030a37dc6fb0185372e06185051b961be2749ce8707bd3a4673c81e89d1f0184072809300ea3a3637386f28513020c144476f90621dba745c7110e591d2640387489d131efc3bf86f69cdb021c07e82bf1cd93a1e40f87848da31b443df469d8d3a20be351881d106220ba34fc6890a321a7a36ec6dd0f911f3e41887ce903f208440f47018e02030a3e1c8310f853a1619683508f030f5c3b6c7810ed9097612e836e9d070cb41a7c68f069d3a0613b83f29b3b36743514e7f8a3236da73ec4d701c11b5607c86d48e8720a43a14e7b83ba038239dc8190e7539e639686e790321b9a738c0651ce139de0318e549ceb20ec3b64e7384e20b0a738c03900e51bc641586f09c6338c41814db78cee1a8c6db88149cdf37742d54e6d80aa02aa732c08300ca0824732828b0e721d1641587449caf395c39d4e6b80ca3992729c6f910521bba39bc0e9055e0c0a36ac087009602aa026c04b009a06c2368c0c30daa1c0a363c7370e7e1b1c36886e30f36394a734c6fd0185394e72980769ccf20643cb4e658412093a731c3fd0895398603980050291397e04983010eaf1bc441587569cbb023472dc4d101c1396672c80c29cab3954061471190321c4272cc7111caf206437e4e558dfe379c0a4475d8da21d72729c009088d1c36414870c9c83018c7204e5180c600ec0768e4f80e638be0618e2f0dc538ee71d87369c9b06fc0a44e4b90521cda38dc82b0e35392610582a48f2720a43c94e4790561bea722c72b03d5390e717872a831f02240c74e41822a1b3606186fd0d9a1c440a547138e26201c39e4e3f829201cc71ec70d1c7720a4371470790561c1a719c08b1c6538e6368873e9c6f162c2f186e18dc21ff271ac73f01861b443804e3385d60a820c8c08902420642718c0c30eaa38be41486f8901f192c36dc6db101d38b627284b09b8302240c8482d905a37023b5c6bf0c5e1ada36fc6df0ed53846708876c9c5738742bf469f8a5e1f2434f86dd8dba2092714c15306e5389e04f84b89c4b1a5434d4e2382e2067236bc6d7105e37023b0c8310ec138863498e208db3207c36c878507ad388619c83589c271a8c2c18e13105d1b863708e1f905a1a8a70ece090fcd1e0637087809c3716043f586dd0f120f6270cc5190a951f163e286d9106720cc3514e178afe38563e18e1390621f9a708c83b0ebd376e1a887638d46376c3b14e0f83ca38361ec8e0b8f06382636b882f0d45381e28486649c0b20843e247cd90761f32701c3a3074a0d1c14f4dff9bfe1a12392c7251c0320843b14311864a0c440704dff805e00c42d24dfd842a0bb414f4dfb83fa027c0d74df98cf21aaa6fbc2eb053937d6174829e8a2b15fc40f88210fd1142e28580cd0a2937ce00e8031086937c61d183a70116082c175829e9b93102c6e44def811a1364205848e9bdb1cdc41487548ef320a43bc4deb8d821aaa6f4c7991bcf201c3894de588a6170c3424de386760d5a6f0c0d301b200d26efc68b0b5e377635187f31bb72084419420f841a083c3424dd989c603826ebc4bd0a051f6641487d89bab031c06a82009ba713542894dd1820e0c9a6e7c4ff1b9b1e4c6e5c8290f69372604684d90915370e04684051b85371e2698dc580de100c2294dc38946134424542318a461494341867b04620d5a122c6a307ae20bc41887828463091411880349b3b20cc36c8763105e1b5c40e8d9c9b831a243514dbf8cf61aaa6dec46b1b7715246dcc6a30f9a36de41d882c9b6b0bb41504db384220a726d8c46b0bcd1fc641887f09b5f0ac46d6c6a30e9e204441a4dab8cf636a630986aa9b4f11ac2a74da5823e04940d64da3824a06326d0c6890d2e1a7a6cfc6891b3b1a7c337834e9b370bf43274d9986660eac1c84d9784220ba412d4d9585fa0ac234dc6890d35364e27884f714b9) (ReplayFast.packedGroup 6 0x3a1c1ec4fb585fa0aca0d0c12f03413ece11d83568bd717ac355486b90d623a27d4c3a907b11c8673a872091eb0a5c2fc48d1872e2232435c8f511a223647d4889f10d62234355867b0d0e3ebc7ca884b030a15cc2ad4fb182ce06b27d7c7290d453ea647a8fa9111a21ae43586aa9f5b1a3c7d5486b8102020c349868710d63eae70f832d1cea0e5a7d4c8d111b20efc7d3c5730d71234647a8081010a3e9c7c688d09f4f1f3470f86870d553e6614b83a09f230cb41cb48f59f32240c7c886090ffa23d43458e1e9f47082c14f4f999f323e8c7d288bf0c0a183c4808f8f11e93e96042807f1f2d3e8e04280830f623e8447a8603120217a433388149f431ecc7cfc68b102d3e3e04280831f1d3e66042807f100620043d98f990c1e23d47cec68b10293e6e18983ee9f3322fc7cbc4f309393e56040807f033f07940cf47d18fa23e4e40f869a9f23021404186090c0223d44808f8f8b1617a27c6c5190a9d3e2e032879b1cce38e4734800d049d1fee04284c90fd919de04380fb01c116fe2df87fb0ced3e2602b80ac9f0f042410044479ef2111a7c2c1d102123b327c1c063105237a40a44f818e1a1bba7bfc19b01250ed616883d507693df62cd85f69ef703a424b8043012d3de676080749eef012c0564f758ae23dce29085589ee3074c090818a9edf184c25b45538aa6368a748c3d503763a427b6c1c506ca05227b5c0eb0086126404b4f2b8c063caa7b4c18b031e04942ac4f67815206ba76fc5a31dbd3d961728326881b103c20686849c7738ec1274f63880e10d21f5c3eb0d553d8626984529ebf18cc35a4f5d8a3215227adc2051d3638ec1264f5986720d5a7abc4c10fd93d5603581d901c13d4e01b845b093201d47a8ce8d01293d3e30285fc9e9b18ec35a4f4b87c20f42722c70d1c893d263008f478c5617ea331c4910129196e331865b0d553d16072803700e53d0e06f850c9e831b0435b4f3f83ba0f4279ec60b1e771afc3554f398c1a0b1a79bc2e503ba3b3a79ac60b0d553cce0ee8dd88e6b081c145873504493cc62cd85fc9e5f0fe42224ee783b201ac7734f2d880e10e26ecc2f31bb13cae2ca85fc9e531c243794e799cf207aa793c32d07213c967418e1107213c8e24c80949e430d3c3b0878307ad3c7e0a58de70d9d3c6e78c8f1a9e3b134c2864f1b81f6144a78cc65d0cae1aaa78bc7750faa152278ac33307263c4e73a8e1e9e23100c21a4e8b9d16052a787c7ed1c893c360c981449d2b052c74a81789e171f843124f098ec60d3a783c2a7015d3c161c583d09e071bfc3ef856c9e030e2c0bb4eff8dce01d277ec4e11b893bee1e882f30d693be61fc84469def06fc08a814a9deb1ed427f4ef39bce052a778c6050d553bbe0df814a9ddb37742d64eeb8e263932768c5b708713b2e3e685489d8f0e2c1e983d09d6f1b9c0394eb1880610e2756c0731d4f1b8c38688109d4b1c440a544099c7a01ca203c409080e1a12750c1c30fd91cd639a87469caf03a402082af1cad3a66084850c9d1f13c424d8e658f66205a731c519083e14b272fc73d1bce0522061c0f70185395e03f8e5e9ca301fc7654e3580ca38d2128c06504a137960378de49c7f03dc76346c780ce1b1a41dc1b91ca120e60788eb6906f130471f483585a2395a418c0851d4920ae16d8eb09053131c731482180fe3a3a40cc06f1da120460dc8ea6901706e474c480980fe3ab2403c2d51cc901ce030807280f3018403c407580c201d22d6c68b0b5905de0408176849b0194126409780fe025a145c083051505e6040817882f702040bd444780ce111a049c07f012511ce0428472888b019c222444b80ce112a224c0670891094e03282528297018c0a5414d80c605320a4c063029111c6042847088eb021423a409580fe025204cc07f01312016279849a86a71a3c1a943518d1e0d421aac68f06a914ce34685328a631a34298452f8d1a14ba146c083051911de04284768d431a24350452d8d1a14b22d7c68b0b5d16a634585a88b571a2c2d547a190421e823f9c8210fe51eb641887ac8e4720c439146cb90321b2a39ac8190e691c2640c87088fdb20a475046c590521b123d2c82910091e3641487a48f171e343c547778f1a1dda3b4c78d0ed11d4e3c687528e531e3439447eb8fda1faa3eac7ed0fa91f263f687c88f671fb43d947278fda1c9a400c81110011fee40887fa8f6320443d847a390221e8a3fac8110fe91b4e41d86d28ffb20ec3fe477f8efe202a3f1c77f0fc51efe3bf87be8fc31f8440447df900e1f7a397c8070e5d1b2641586c88f2320ac3c8473390561cca351c8390d45205e41b86a2902b20d43514677902e19da369c8150ced005e36980168d9f1b3c00b46cb8d96005a364c6c9002d1b1636280169d2303b40308e909c9b04540318e4c9dc306dc7704e858d1e3a126fec08b1bf937d60458df49bef022c6fb4ee98212374a245c08d091502be04380ae86b71a4c1ad435d8d260d72246c08d0919096e036825a854b022c152429d81160a7214fc08b053d0a8604582a09b67022c6d942a381160a8a229c06f08a502b604380ac8157021c05545b98d2216e21acc69306b10d7e349835e86af1a4c1ab4da38112368a0c6c0890319062e044818a9bc71a4c6f14d9780da365a773c2f31cf93b9634c8db69dc7183c3554e919d22)) (q (ReplayFast.packedGroup 6 0x1a1287ec0c7018a101402d8034a1f70b5412950f9838a052287bc4791ee93a560df8115032a3a527dbcfb70d4143d60548613096943ce0d9811b1b8143c626e85ef0826123278bc59b0cde19b47be85f908c609fc78b83908fa720043e950ef8ffa1d7a876c09d035d18be31786b4a1d7108c874c58b0b51439e0a990e0a12719b43379092a1cb0df471050e387824242870c5210ab23fcc2a150df884216a22d6c1cf204114ae338852b0b59437624084b6a1b716242d4849b21b31ecc3fb50d78b2a0a442fc50d5902a1ec42504fd99fb20d423ffc58b0ffe178a732ce651009434e30c858f0bc5434630980a905893cc6046808b1e61433e17a864aa19b35f45f884571b0934c63478d30a1972f0c6a184571a89432669c8d470bc2353285dc2190b5542de2c585ab1fbf3f7c3fc4e3b9c7621da859c0870116184412082c69c77021c045831304660b0269dc23306bd21de69d8895207621da6b0ce3b00e9357e2b185829a7742ac42f90bb06660e2446b868d216e358469d90b31222245c47980d3018a144c0458d5f09ee22ea6dbc6990b1e36da859c08d011618142fe85870b3636dc34c89089a7742ac85b808d010e182c25a860b1a75358e1d486b69ac3023404485170a32157c4704d3b90be0344046808b0056194c2fd8911050642cc45d88d701a600b400d808b0bb2176c484845311fe10e42118d631ac216f469d50b7a1560e2485b4d5f8506357a85bc8cb11ae23cc06980c5005a006c85b88baa18f0ea482c50c589e21922861c5890d1636da860c4f7211d42fe3298512a17b13cc71546578cae144a85dd0ab110d42e670e8580a16f143421a84ef083e35ea7a3c6011e8d42d621285a8a167176412d50b18f9214b2857c6090d5542b6043808920dd42ae34490a99c12429e40e86a0a14b19b4851c69b2143416c40e4c718ac61582635cc7118d6065c60c509f8b561fd43b2509d810e022c18d908ca1370cac1a844698c4e1f84380446588ca11a47234c53855a0aa46294d318ec63a0a622cc45055634c284cc46b0bc5425e28c852ea12b11ac2f450938a5e0d443e5c7690f95424636086b88b831704342508f902a1b6c324508d8c1a0b12845c8010ee5422640a87f50b51203e4078814a10f20042f250858b261a12840c08b010e4202841c6e10bc93d1e046808b1e8d420618982c4a0ff162c2d5507d84660b1a83dc51920f336e42a55077904a368283ac513096941ce1968ddaa0e30234044905ea0df07ec0d7506d8d261aaa835c087011206c2834c68d2071419e28c88d191a220ca832c4e50c9d1f163e2852ca0c71934704880ca0c318ac332505f8a4215cc2b0505d80ae02ba82dc68f1c1141661418e1f1cea0e4282bc213042a1a1275ac083059a1c0223bc4c507fa112c75a84768d8b019410286c4a0ab13241fe85bd0895414e7dd848ea0a3021426387eca09f03a40798b5e870b0e14826c14106bd412e07e82bb015d41260ea9047873a062a822c5df053d410e083904183a2038281fc58b0b5940f681080e101120e9a81dc689207320bc6d0503785fa091281ac6db104540ce7db8da09ef33de422250318bfe1814245502f821203ec6114c81859e0b4c640502d806e125404a502b837e04540bb4bb784e22eda814c2e507a1409e28c8dbca04b3adc37950239d1a024a331c0e5006e3e1c28681930cc5408604582eb01c1407e30285f8a03b03bc039470b8e1604d280dc123073615cc6e050198222045460650178246370280ac6c90dc9404e01c80728d9b018c3664eab9d560a22808c2ab201f0824144500d8b3a1a12805c2cd040e0aa414550098eae0c0a7f9c4d91fe531a6634853918c939660dc8e590299401e0ea839d05d60f42802c39d1bed1e167008784a0070eec1a083a0a00302a40d94fff8b1216aa7fec13f06b13fee11983569ff3046c0c547238e461f9a7fbc68f1c3d3e764008f9c9feb18043554ff38816114a7f8c6110d553fbe34688148fff16a43f987fe9fdb1a343e28532887b1a3c40a44338866008421e4feb85fa13dc7f4c8150db6193a7f3c0ff015d3f9602b84a91fc7101421a4fe186563f7e3b4834e9fbb1a042dc4fdb9cca127a7ecc6730b513f5e19d83a69fab1f0c3f885a90ce214b27e9c33b06b93f460c281b09f9f387c3fe85e69f9b054c2a14fcb84760d7a7e4c815100217a27e3c33906b53f163b88e011d093f0e0a983709f830a5c1d34f938d121a72483c5950bed240e240855892031f9c2bf48e9830a156a3f4cf930fd123663e488250d352346702852e917f1b0c19083f4911b207434d48818d223b8a435c6c30d5520b63f387e90f86207c297866d0d350c7618e8e75105a241a425c5990b2e00d218ec31d109615cc46c484b863a158c4838689010202146dc854c863b212c40e831c90971b5c483431d9096236445f886b120e1a243528da11102234434288e9111a0f1c35e83a10c2e17c448086e1063923a60408083072e19bc34d48d18102020c194834111a122fe48386890102021428b8db90a9d212e42589010a4221ac48386890d7e240c474808500fe156424088bf1f7f13cc44fce650939212e43589070d1223a4360889f0102021404188171c3e1c9c3fe8f950bd2212c3398397111a3ef60c28fbb8a42156a18ec0850106179a185c30b06393ee631a80e09f6f) (ReplayFast.packedGroup 6 0x112c009840107fe39dc1b383630d361b4c40d4905882e161c2d885a911c5195e034836b0cae24145bc816b16e601a45c18c8180d601a45b881b901b2031c289806d16ea01bc5bf805f0cc242fc5bb8b87190203cc26685bd1afe112c00780130d9935fe3cc8e671bce39a4005814a920b195c1b580d9018e01bc034890518022ac489a490586d6195c06c80c700da01a40b38bed1786144c85f890517e135f6036806902ce2f0a482c5bd0bb2241256ec27717c5195e32b816715b9357616d8eb299431d8c84d4c6f8bb2144a482c51512092b761b58c6f00de2b747154c91894a307a637c65706d631ba63cc27118f131d60368c7f059e03bc102806b18ce05ac63a81b91d363acc3718c911c961acc12785bd1941321613b8c8898df115c6939137192a01b463f806b18ce009c00c802502d610e46708c750b4e31e407681b900763a6c10286e30dca1c343998277029a20441128c8906ca045415382a9192231bc8028c849a4f009c00c869108722b6a66ec1b919b9345e01b8e4e8caf0dac06c80c70cae323456b91348caf058c32b45158a2a1a823fdc49100de01b4035805f08ae00f46a28cc51a3235ac16e80ed037201cc37186e50dd61fec378875d1afe0c1425281e5012a316266acd811887115c6bd465786d601b40358027004600640128c8f08ae195c59e8d891a92331c68d8d7b0a6a03b40dc843919c2169c2d88d350d0a00ec74d82050dc61b94386873310220534113811506c20d941a68cef06960e6c6ba465788ae036406385130a1a195c6218cd499c3009c00c8ed099ab0364063851308ae009c00c914f01b2031c289806d00d6017c6a18cc31a2e42fc33080ed037235f46b48073099a0b742de86e71cd23326890800f0895310e01b803b18862cdc32e86aa9887009c00c8439095616dc6214c8f80de3604634c0d9018e144c0378b391e310dae037806d00d601a401380230032009427c86d706d62ce45f48d45198a360c89f8c691916058c21c85351a32169c2d885b703721a14699803b1d36081437186e50e1a1ccc408814d044e04541b08365069a33b41a5839b1ae531a61b5806f0dae01a45f4913f00d633140368d4509d213bc27c84f701aa04a40888c690dc61b94375870d0de21d747b68d73191e3164664816d221a069c7778cec999301ac0378cc500d204a40368d45018e017c00c8d6b059e0c0c15380af015612a46bf80850fda06fc0b681a719d9323e034806f17d200e406a8025012a20240c9819b03320a9c68c8ced200a44346ae82ab1ad531a6034806f20262fa2618c19b1e51231e4638ce1033230f2463c19b032a30c21b5c8c708b61b5c27484f909ee01bc03580270032059c1b5843918d10dae1b5845b00de01ac634cb7d199a05ac01c81111d5a347a1b5c06f00da01ac0b5836b1972342c63e803902223ab21b5c16b0b6e16c434885a700de01ac0118025190631a46568cd5196600e429a82051d361a1437186e50dd61c64399875d044e0d346478cc906d60d2c1c5839b1dc23292647c06f00d620d413b8cbe99071a442d3806f1a4e320c1538c8f00de1b8c372870d0e66052c00280110222089463b4c8380de320c3718c8f9d36404c63b4c8380de017c012870d029605340058111022a0d943f68c6d191e0b548028c829a4f05ac06a806f038a06fc0dc8d1d19c2349c29a901b0d092abe24085f692270d9416d8e58918f1b5c277891300de01a45578e952152231a74ac06900de2ac479e491380de1b5c0348aaf09ee42a4489483d8c2602a425c46d789ee20f448986a10dae2072720c205223d1b5e36b891297fb1a34854483d88aa116427484ef09f213dc034915117ce2ff4034845500d611645c6816b02ce2eac5be81b90222052c38787150f4e1f8441e85451d2a2e5c2aa8bf917ff0ff4238483d80d201ac5c681b900da2f1c06a80231c822e5c6e0912d107a2fcc3598bff05ba16f43134e41810220ac7208bf305ba1acc5ff5155837e39023e0c5190a5a1f043e68e750a96065477081e9075a0e428a9c6830a8545460138019229f176c21c483d80be0d9416d883d1cb145361b28e54a14342843504b5d96ba2d7c0cc8b9296bb066c0ca8b5c9e5302547948134a29701a403f808510862d942548bea8cab0b741678bf10caa2f628a4d13f17d1385670a8532888f00540038446a28f0cac6db5145807a01d421587910dc9450e2c485a8a2830c6c1fa4b7d80de2df422c845b19252df6037806916fe11545be513f88b2116c6bb513d8dc61e4c22245b5804e00642da8438a2773a6c371824b0fd93c861958f209fbf3f7c7ff51399d3e0c0a72fce5f04a5195e06c80c70cad44de06380d9226b3c642895133830a06b2898c1110d9944be1df83f2a25b01b403583c706820dda895c61104823f767ee8356a25301b4035833906e542fe06c80c7217d449e036806b07820dd2892c6e90f321164222800900e90ed60dd83b4a24738f40a65121859e3e2a88fc2cf1c691b1e363824e842f19fc3418216a23b0d041d1511b840a446616e824e9dff13fc77f87b8a22f3784229511589c2114a889c59b0bfd3d7e35f8f5ea22312a4887c4050915443608383e50401442e16980e91cd144262a3817aa20f020c0408bd7073a2e72882c1c905be0ee2881c063038e1c02880c0fb034e02aa87fc5230826))) (q (q (ReplayFast.packedGroup 6 0x13ac5ef8845059e1bfa5c3c0f500d201bc0358b8f037204440a587110e5a1c3c3a2806d17920354011808305aa0824366828909d20e2c0f5818b032a2e625bfc0d9018e2dfc2894b83818e006405582a700da01bc0348bc905762f7c16780f306050ffe0cd83fe9703031c00c82bd01552dfe034806f15623c625b9c08304121b22200c03f07ff039c04a40c387fe030c200806902d6059c6408b728803036406380c30a260ffc0348aa91e31030e1ff80c300de01a42008be917ce11545f6440181860ffc0b3840096fb01bc0348bab176211545d64b7988aa2f325bbcb6d08aa2d9a3fdcbdd08aa2f8a22ec06b00d22e3422a8b90880301a45be8b8287ff01bc03683ff080235140b38c7c88032ddc1ff840108ba01bc0b5816718e511761ff8c68880303645bb80c70a2619142868401007a0ffc22e806f00be077c07681bd16f242fc33080731b0a1fec37184cf05ba21143f64b79837a03b406c80c70a1a01bc02f8167191642fc64d84cf00e61b8c82887ed192e01fc6484b778802116c1ff806f1b02059c64c4b7586ca202a5b8ce7900e52a9e157809688030ffc061806f1aee059c64943ff88b2115c22e84cb01860364063806f00da01a402f8401038e0ffc66a8d430a2642fc33090cd1ad216f40778cc91af90ffe061845708b2059c1ff481b8ad21f8c38b440180d6330c0b38c6287ff349c89b8c948187006401380c30869089e03585428187089c0b380c286c701b40348bcd01ea2e82061c36308ba030c2658227152a01b403583ff226e319c63f81c70802308c2548c9d04ee3224042805f1af9100654a913709223214072803700da31fc02f8bbf18f10ffe03484cb00d62e0c5b88aa7094612ac0e38b8116b60364063851300d201b45ba805f217e19845c38b7720aa399c885436388ba030c265822700d211641b1857d10350d8e0348aa7080201ac5b881c70922017c1b186d101ee0ffa368c6d10a050d8e27d8362954f01fc0428b5b09522e021b1c069080201ac5b881c700be3c0a061c22708ba01bc1b18aa71932030c2be816b18e5030e037806916fe322c0358c65038e1304078806d18fa017c013801901862de473487030dce1cec3df8c6d086e124428186450bba16ec138824f040a31da636c5b7190d030e037806916fe322c260806b18ca009c00c8c6d18e6030c21b85b7108a20ec63b40c380de01ac632806916fe322c0e380f100be12440618c1f0952325c82886e319c2321e74d8c76818701bc0358c6500d22dfc64581c7098203c402f807f006e39440618c8698db1514037806916fe322c0358c65038e1304078805f18da323638187e30ad131b6063806f003201fc0428081183e325c63681a7095202b2645c06d00de31f41678c8784ee321a5bcc0d900de01fc0428c1f2222325a553c167044d238e1418d9886c701bc113845d01b2031c035850d0946059c6328c97038e131c03780d9018e14340b384ab183e01a40378b7f00fe01ac632806d18fa0364063851300be35f43308c86844f036406380270032089c4718438844f01a422e806d00d6017c11384cb06c632345f68cc71a92071c67081631a6a346c01d80ed00e61b8c3c9870d029a204400580132276112a1b1c45d044e01a422c8b7902c62e9c07a857d00d2058c5d3806b1716071c0138019086a12448a584cb0b6a2a54355806900d62e2c553806d1786017c477836312262fc43578be4844f11740378c8b1b02058c68c857d00d201bc5f482271a311b7636e852c9cb307942c24d7d81de0b3c690c7ed0d9a1b8c0028072993f082471a4c8f85aa39aa641c2af204a202263ac1c51d6531be30686aa977f0b3c10282af1ca2025c22186f30e76093a5c2c06d00d20b3c1668bbe952b009c00c8691087123360c2911c844f009c00c84390b4e03b4037806d00d6008c22c8cc51a8a06e46708d330076081474d86e50dd21ccc397822703d60d3478647a39a36116468c46579a3e1164690445d8cae23bc3d18a9511ce1a5434d881d0f86117422b88cc88bb11740b3865711de2a5447386950d3620743e187a300da01a45e185bd17e242fc5f68455119b14cc4664a958f46195c422845d01b2031c037806d00d601a402f802700322a545c281671afa2fbc5c5816308722e9c2ea85b10a2623b42e98bed09f612fc48986b317c92e1622e87a3152a03640638069170a2f9c22a8c6f17d92e160b3845c952b009c00c8b7b08b20364063806f0bb2144c0b38cd48f4711743d1806f00d2059c5f4913f191d1e8e32b845d0f46009c00c8439108a01bc036806b00d2017c0b3816317d235146628d1901e206e46708d331d361b8c2ed85d70e1a23b4473814d09d644ea3d1c45d004e006421c80d9018e1e8c471c5db0a251e8e03781671b01117632b8a9500de117464c8c8b00de01a45bf80f116fa01ac632806d18fa009c00c8ce1087216c464184eb0bb623b222ec657152a139406c80c70a26176c2ec88e311ce23bc34a869b10461e8c22e842311992a5654a845708b231d45c28c9e98eb349c89b4b8588b2323463c827718ea32225bdc5d708712a5632b8069170a23bc422806d16ea01ac5b88a9516f2017c72c8b83097e05ac5b981b901ea244c1b18b7b0d662e1a72cc0691902206e0b58b72880301a40368b75059e0ffe13b8b7686c716f416e8e691cce) (ReplayFast.packedGroup 6 0x12a41f58b6501d6025c36682a70caa0c9a473c06906d6197c5f681e108aa2bec5f3489b86d601a40f0865f17da11545f3914b09222bea43fc06900d62e2c0368bc3004e006416780f70d9a452c36bc49108690d9e1b5806903c2197c5f6845517ce01b45e1806f00d62fbc36b836710fe0dd43598bf106e616f434085d311cd0d9e477806917de01ac5c5806d178601bc1b2836717ca1a6c40e86b30fe22fc42de88e7120a174a411c36b00d2078432f8bed08aa2f9c061806b171604440368bc300de3db45f283e517de1b5c47786b317e216f447385d30d0224141b987f510fe208c1b3869a8f4701141368bb88cbf01a41b58aa9226d092601f807f022206e41ff80e70de61bbc38886cb0fda09240a4465983720ffc253cea50de50fa606c80c7095614321b5c36b01da03bc07281e108b2115c1f48d6d1ad231444768d1087d3036406383e90cc2144a1f4c1e108b22cf41f486590cbe1aaa1f4c06f03c2116466a836b01ca317407687a3167a035c0638afb095e0fac19380a91ba90dae061803900e61b8c38686e503c21164061806d00d60dac331889b198e35240888f6d1aea2da406181e108b22a543788039004e006421a8491094e12a462e8095032637541f486aa96d3030c0f0845900d6331c088806d1a921b8c01c8d87010a0ff43628ce11a69226e1b58a95226d210e0dc87a58222052a331c069018604a4035816c87cb071c0a5436b83c2115c0368d4308b235ec375875d0dc61e9472580d901ae031c0378069004a144c85f86450cc243346b484cd0b7a0b4c1818e6b0c460a9c8228d5a83c30364063806f16d2210c59c81e1227e44d46c041e19086030c035806f198a04441b58d83038e052c5b4884300de030c01c81e10cc636040788de70dd23a6c6708d3286d7210c0378b69018600e40f0806b198a198c6c0806d1a8a158c1b588ef16e20f941d4836506ea21fa1f2c06f1ad6077c6b983e511360f7474386a096e3210c036806905ea338413e466380de036406a80c711da144c85f8c590c8a19846c280e500e635ac16986e50dd61bc43ae830507a6198a57dc027003210d2476ca9501b23c6a463c2af0125212616780ef18e9210e0b581e083e30bf41ef41e180de078468c81f104ee344a328c1c51ab907c6061806f00d60784656811100da342c68c8b6901aa008c73882cf0dc61d0c3868f6d1a3a07c40c98651187a231c824818b1a1e0e2c808465181862da40f0806f1a3207c40c9806b195a04440368d0b1ce21b8c3868f6d0dd61d7416780ef018e006405582a706020f643c5806f15f61a8a0f8c06f00d632b4088812900da342c73886e30e1a3db468e86e50e661c1c37880ef007204d40f88d250ca2347c20f8419012a30f41388d030d8a021442184a51a4519460378027003210d424884ab012a30f20f8c06d00de342c07780c7004e006401284e508b6195c67084350872340c24885a7040a02541128c3d054e0aa40558d0f200a06b20f0c0c316d200e4037806d00d603b442481e111da194405f81b91972334c65f845b170e39c466686e50dd21bb4399872f0f7e07c4035806f00da32e4013801919c210d421c8cb30922169c102850305fa0892328cb69018601bc036806b16e235546698d71022219425b8cb69018603b401c8b8716e123b60f08b6901da030c01c806f00d623b45c3827716fe3312476c84916d2030c035806f19a613a608880ed00723ab20f0c84916d2030c07680d5018e01bc036806b004600640c9819b032a07846aa8cd318c233dc0dc80ab03160a9c1c584e91cda0aec69b8d671d36081416a8eaa89d3008c06a818b071601ac0378cd300da35546b88b991ce23acc3718d8d0e8641248078d6683c3030c0cd819316d203b403780c700da01ac02f801908b62e0c2748cc5197230a466680ad015612a4153827719a232fc5cc8085097a39c437186eb0fda1d740f0830089d3008c0c980d501862da422d8b830316066c03780c700da00642748d451892354405680ab04ee12a42578d3f1aa6021425e88ed17020e746968d4f05a220ea476c2771ce513a6061811103262da422d8b83033601bc2748c5904ee3154328cea71ce113a64248b6900d2030c094806b09d209dc0b644e989d22e640638019015a0354011818d08b601bc25485551b1e15f42608845171d13a65cc80c7003202b4055861301aa008c0dc818b01da01bc2588a950d562eb45c784e9098612f42758d910ca223b25d6c083010a35941ce8eb31b152e660378023059e0b6c16a8d6f209235625c7c1b901da00e402f8e4e970706540c980ed00de031c036806b00be00644638ce719da329467980ad037212a467a8277010a12f46748e71059e38ba5bfc1b916e1212642481b900d601bc574913690932da406180ed00720364063850d0a2612445bf8b8310923c625c6ce8d1ce12126094806f00d61a4454a8ae916922b340d98111033630c421188489707036406385130a1a01bc035805f094a3c645748b51010a19843298b2d16ae13246be4b7f81b2031c289806f00da2c7478c4b6980d201bc0358b8f01862fa40b58bad037204440a587110e5a2dfc60080f5170e07ac0c9819b17062da25c3c57d06d52e0e07a806900de01ac5c781b90222052c38a875d1bce01b45e480c700be006405582a7170e2f4c5c182bb09ee)) (q (ReplayFast.packedGroup 6 0x1a400b836317422f2c5c3808507d209dc5e043e980d201b40b58ba103720444011814b0d9a1c441688b850e5a2f140f58193032a41245ca401783c2030c1b383eb026a092419784bf02d6044402f8017037203d45c3814b108a23bc38889130d9a1cb416781ef0db21a8200bc4bf022201a402f8baf010a0ff46708277173e2e94022820501ee0b3c00b86cd0f3a071c0e2905517662ea43598bb4865f05ac034802700320fa41978bb10dae1002197c3e9082e05ac32f849104ee0cba1dace1d0b090cbe01f807f022201b4034805f076a2e845e08bcb0372066c07383ff098a0ff461886f30dde1bd438487110d961c643c687ed0e5e04cc1f2832f08e20b343e043b5807e023c088806908022e945d7904f059e13141fe83b5037e07145c98ba9095a1e5482a90bf176912b6034805f00461bc45b980951746064c82443b580be100401f808f00fe044403480231caa0ed41b286f116e62ea404a8ba3032641245ae4401807e044432c43e982d60444036806908020fa45b58b5f16c202142628277095a2d8a200c16b00d22ec456e806918061314042806d179a04442564249826a009c00c843509d204d4254824907d60d9c0b58069080201fc5b68b5f170e2112200c1350952124412483eb06ce05ac0f080c302520354034802308022ec45d28b5f097e03dc32a81c7037e2ecc5c985550366063232ac03f00d201b45d082cf00be3944157874a880304d4254849104920fac061811103c201b4034840116da2d845b184bf095b0b3c1b544a78aaa0632200c1b90186044420042498946197a09ac3eb06ce05ac061811103c20364063806909d204d425686550cae06e42868491094a09245b384018336129c200424981b2031c28684a5092206e4088806907f2011c12484cd076a1bc41ff90bf16dd092606c80c70a1a12940dc806d00d209245b08b63059e03cc898424981b2031c2868491037201b4034805f01ce09248988bc105a642fc5e746638cf6150a32bc069153a44da32ac1e107d604d425684e906ce05ac061811100da01a402f86550cae13141fe8663178e2eac5ee8bf3059e06e4079914c8cc70444036806900be011c3318ba117523db438786c9040a1d2e1388b9e8cc7011c088806d00d2017c3318bdb17823db438786c9040a2eda331c047022201b40348663178a0b441b5466381e606e4088806900be0b3c7348e550d960d9410282711775195e036806900be2ebc5e58be117ea06e407982cf06ca395426690bf180919560f083eb026a12b4274836702d6030c08880d700da01a402f80250caa2ebc5e58bf917c206e41fc804701e60ed438d86f10d922dcc1028bd5177a195c802829d17360e2c0ca902a8caf0a9c15e8f7f16d50dae0dc836a8cab07841b383eb026a12b4274816b0186044406c80c700d2144c32b81b90cc619540798aa51e31198e03680691e322a841678aa48caf01a454e8f188cab131436644ad8caa021406c80c700d2197c25284ad15661aac32e85128cab01fc06c80c700d22a4c89a44418c561afc35a43b58e1e052a09ac1e107d601a427487fb06ce05ac5be80f30372030c0888135076a2e1c74581ee876b1104167816b16fa03cc0dc811101aa01a401186551eda0d9438a87110efa1cb41da81e90716064c0ca818b173919560348bfb008e0fe40b58b7d08822fdc1c481b9022201a402f883f1d1607a4331865517ae2dcc37d413580d20fac27481e10ff60d9c0b58b7d07aa04d425f865517ed04d603483eb09d207843fd836702d62df41ea813516ee110416780f30372030c06a80c700be008c00c865708aa2e1c5f987a303d6064c0ca80ab172e0a9c0c5904907162f4410482890e963ad23d1c1b902223a2a362c361200d195e0b58b7d07aa110416780f3037201a45fb86572261198e0348023032606548248b9c8caf0f4c06b80d500d2441c1c083d0826b07841f5844100d213a43fd82cf06ce05ac5be80f30372030c088805f00fe00fc0cd8e8b03d607a45c383d517f62fdc1fc86550fda0924382841f0269195603484cd099630243598c0689d309dc1b3444180da01a45bc8bc687d70d9c0b581e108ae110427483eb07d22be489b43eb89d21104061803906ce05ac03683eb186a09c432f80e519f2124413b8c831a0d0fae1b3827709d211041b3816b03c2030c32a83eb01ca03bc61b43eb8cbe128c248816b01b2031c1f586570c8a144a32fc0d9018e14321f5c039022230dc1f5827119f9195e01c81111ce20b3c37186eb0eba0c0c32b8c3f04e202141fe86c51865195e0888e710dc61c347b686e50de200e401183eb012a0aac0c9819904e233fc67d904919b5195627481e108ae030c01c836702d6044461d83eb04e23402274c4e9018516d603f8085189511060f080c306ce05ac274845708b200e4088806f00da195c6868441188209c41f58d04888311041388d04888301b4686803900be081457d84a904ee34a468a808507fa405473843eb840a01fc0728e9b0dc61c3472586c50296110405e824e86d703cc366436783c2030c035806906d62e2c088865f17da115425f8be706ce071c43f8bd90f46239c248889b00d20dac061806b1716044432f8bed03c212fc22a8be706ce071c43f8bd910461c3c378866300da2f0c55480d7018e017c2da8ce11772081436483fd17d6) (q (ReplayFast.packedGroup 6 0xbd41614be58c2e1ad25f1c7290f1607941d383a102de0ea40cf83db011e0bd41624be1902e1d8c1a887c90cea14c25efc4130b492f7687785e897b708641a74bd989a213743324bd78a5206242ad4bd589de23da5e9c3c70d712f460978bcfa126428a5e6c40b09b212325e5c23705852dae2028b6a9793162c7374bc789a2144a4d4ce8506a20cac4d44bc5891e134425c47e98fd216025e0c6890d1626825dfc017116d225e00b88969753036c06e8ba892031f3c4804bbd82de3e425d8c39f0d09009e0138bb09777148c01a4bb98bb22a1a5dbce930d352ed60f980e0976705bc0d84bb181b2123a5d7c3c70d792eb636086b497571a446f5489f87521af23e9c12f0cd31a3c8394667913e199c33485e90fa6153a44fce1f1f921f3444f4ba9854a00cc2474ba583a604840c64ba38432105c2dc4ba18212144a5cfc3bf21212e6e0978b9983ca068a5cbc58921112e5601a8349172714943424b918d7e19923c2c78507bd2e3e0f290b88fcb1f343f24b8d8d7e1ae25c5c02501ae0a925c4c31905912e1e70583da970b082c2dc4b8386260b225c0c05d09712dfe347812f11a12df60978ca096f310c412185b896ef250c0978a7296e71a24346899696e3072c07044ad863612b25b7c43109712db610c835496d708dc2dc4b699f5e2d8a430c01710c11a7634a869c96cf1d8c1aa4b65884640fa423c017108d229e00b88a696c707940ce472383ca1614391819c96c3084417482a496bf046c0a24b5d83ca285257dc31505912b763458aa78b163f2254cc1e50769244e0788efe87d303cc1f4490b81e24492483cc53188923e603f910a91ef108486d48ef838e3e0a476c4c31c7d19660438658865f181c19748eb80822a9a472c1c32211234e0758f22919f00fc7bf48c781d63d4a41bc0f5106d20d6079883490631314418482980ce20a2410c037104111c625e8470894f075c25340c381fa030a1ffc03f07fd230e36191409183181c86b48bd83a23e1a444c3831f952026072880890db1b04463486986760e8242dc603120d216609f90e48c5f1afc317455383ae154a429c5f11bf91eae1748db2856b36b415a45e78bce1804429860311f21eac303885b044201fc041886910b51d462ec84528bcf1eac42987510bce1244347885910da1eac4298888888f16f4223488991121d4244fc6710a9d22760c2855c90cf156c34183a690b31d4434788668ea3179c042807f0106242c42c860911ee088415a87510f66127c21288d2913302040418f909117138c17680e091131a3c04280830bb20c74437c58f1f9121b630a8815010a020c40085e90b1e175c18e48678c22183456e88f890b3242c306885890ab1a9c35a48538f56214c2f388551f4a1ec421e486384420ad242ac5e7010a01fc04188eb0c0e180c42a88e504420ad43a887b3093e109446748538bce214c34788571f1e218c40a87b11f4a2392431c611102a1ec47d2885490af1a3c37048538d1e02140418fcf010a01fc0418dad0566191c44f45e78d1e1a9c042807f0106215c30186110c12183c46088c310a61b842f385e90c2e19cc35b886310cb36b4159486387520bf444c905910c5215e432868f0d4e01fc04188bd0c26182c302885711f223dc6d682b305fa22743708081010a020c2f385e90c2e19cc70f8e750d6e0e5c1df888a90cb1a3c43688670c0e184c432486d810601fc1108869856a1d4c34786a290cf1a3c429860510cd0dbe1a0836e90cf2b7442c486595ba2302431c3bf11111eae3d588650c1e181447688688f57218c477886f0f562a6443447ab810a01fc43188ef10de13c424e87ab0ffa1f3404080830c0621b42f486711b4e244c4334a99810a01fc2788a9895bb1b847c74a999f42127254ac7f30b55244e35380850106179c30b89058ae61ad2477c60110da18244348f8f10061ecc042807f0c16219424f842110c523b64368f9d1f1d239e1df86b6918f0f0435b489b8dfa000c0078f7890ff003c2224845a06217e241fc64f206a1a82411c68306e51fee71e80748f8300e474847a386760e8a3cac2a91db11b1e26e82ed0be6190a223c4470d8d1df610490fa8e9715cc7dd471980b20512384c425207d1b661d382b91be1197e537842514c10fae01b83ea8cb301a407c8dd88caf081416d824c8cab03e47bb44e98b3e00d2256c6c30cc911c61fd849308e111762e29114880308446fa43eb81ca408c03943678c0a168423f85f686c700e480e432f852e0b0a0f0c1fb0d820fc2061c2bb00ae02aa02fce67088900662de9118802f01ac034801706ce078400c805f02d62e2202fc45706c60364063913508b201ac0b58cae803301ac00b836703c2030c03683eb0072115c22c83630032124402f9137197630ac13b83ff171a330202fc01908ae0d8c06c80c7226a115c1b180ed08b201ac036805f065e32ec25784a904ee1aac66b8cc1010a13141678e710dc61fb40dd81bd19961ac466c401981da116401c806b01b2031c0368027003214341978cbb086e169c2db8277196a33041028e9b0dca1bc439983e9044a3c1c61543eb80d2005c0358a9907d62e445c390a911dd0fae034806b153644da1f4c19b118d0d8e0358a9515cd0cbe035845d08ae11646674249834e02b209ac5190a59005e0f080c306ce0fac09a8249065e12fc272816b00da) (ReplayFast.packedGroup 6 0x106c09a846b0f9241dc4b947e5a07225aa3e3ccf30a911b760bb859916e620bc6d0896c8ccf26344c08971133e264c3f2899882ef166401381768acf0e240f044278a3211ac20dc41f09de14b424d87b10f8d05de0c986670dba1a3c2138e09102e1a8c3f387b30f921da40bb8a3913ae29ec46d88df12ba296420f84ef0f8a14cc1da857f0936146c28e8131037a119c2b788790fb905de34786a30ed2205c3ea87c9032620fc28c868f071614bc631812d0262107c20d89c1117222d44ab8a4f1b7a369c2b381770e3a21e6365821b180120fe28c868f1c1220343f3895914c628844e5832b1b6e29842ea8a651b2615fc2b18b9f1b36281a213c68f107e109c704881d1b421a3c4db8817083e1f24852852c884f20fc28c868f0716382463188170d4632bc40e8427083e106c3e487d50ed221f443c89bf128e14bc6d38dbd025a159c0bb871d1b3e086c365483f8d1e205c40a8e09195e1fac36d881d129226cc71289c70baa272427b8d9b0afe33cc4d647e5883e1a5c46c46dd8d1e1f9452e8a41199e29d454186dd083e36f466685630c5d199e4c4883f145e256c52b84ef14ce1a3c40b8a5714e211ac3d9849d011e274c19586a30ed20ed40ef8c01190e0ab4094866702de06aa41fc98b0d1e382440e88170fd632bc4da894b09de38942bf89cf0ac617545cf89d1135e0bf441f498b995e270a4c4c68f14d640e44e648d991b204d23f2c68f102e1f2465789c51372398c4ea4599804e31f45b98341197232cc0b78b850ac61f9483d899d105e16623f2c98912fa26444ca87e5132516664c5897f083e38943e28599133531f601390a119d21a3c65c8cb302de205c3ea87eb1a0a2e142b18e1914b231f451c4b8597a62ebc35382ed1709341652e8ccf14ea369c5414cfd835a06c407d80ae99d3299c5388a5708d6330e65c8cc31965331e28c8da6970b2e1414f88dd803e00cc21a46a188d6199a2ccc5170b31182633687c48b331a4484242278ae63ef2013c8810d821824113868d004e42ac4bd89a7130e267c7f58944804f089c013874b1a0e341430786091a02166434688331c0234143078cc70b71166621786a0844f009c65c8cfd0c1222043608d0d0bae009c65c859881af10bc2dc40278c1e18246808881030a341c013842f01ae089c350c4170d221a843e285170a321a1446e8ce68d43105c34886a10a2e14643428ce7002e22b2113c22719d233f64b6903b132d33a6304822711021b042eb8d0d0b33342c85142279102183c3048d01030a341c013842f01ae105c360869106821a1428b90ab0f8a343206bc67f0d0216642c9822701ae1ac41d04027830a341c0b7860f0c12340444086c10d22009c67e8ce90b2e148c2dc868506520d0468784630432175c8558d0d0d1a34444d1899d134a25d428c8db69a231a344198e1f1c021f347c68c0113ad343e29184b70962105404f844d0a2534365048a2f132e29cc535895b05fa13dc3478fe89a171a5c34a89ce96df183c0528b6e9a0f183c01080a508622f1236ec68f13b22a04667914715051a8636e86a09a0b1a042cc8c7e999f29d428c8a6a844f06040448ccf222e089c6744d0385fa3fa2680c087011a0314069907499ff339c1d040d781ae33a206cc1091c4d009e06380d9004e144c2584cfd8b3208b42dc4cfb811e43523f2c46b09de1f9267cc58f0c3217923f2c57f0fca153206bc0d7053d33de138816c99eb0e8c1d2808b19cd33ce2b18b9e99db022404583a499d3339c01a818118fd33366668a7499cf0d1c1a4803499af0e940458cd699c30efc1f84cdb89ee366a5e2cbc5096d3366170829e99af1b041df8e03074a320617686b686ef0d041e38c8106ed335635386b690a70e84429868499a7387c3e68da68c131a443048f3a99a304a46434ccf8d220d1c2cc8684999b1a3c5428a5d148211ac7474ccb84da16e2664c1fd07e5331e10c8df1198b0ca41a74cc382de09fc3334c5398a60d3a5b6c12916d933060b7854e997f023c0d84cbb82de32e61a083c7074532d613f8cb386820f1c1d04caf8d2e428a656c1e51912068a652c4f30122127264ec6bd0752091264dc4f31fd1326617e864a992f1a3c64ace0b07bd324e157835499230bf41108f2099171a547c9458183ca1602644c68f1f5d321e3478dda990b1a2c5fd4c8392ba300c4eb459f8b3e1a12640c401074131fe1d383a305d60a7a435c60b10d531f6277857e98f319ac7c94c778d020e8263ac091033d0dbe1c0836e97d72fac1224c7381e639025c2cb85053d12b630684ac98670bd46194c6d884643ac85887f698d31a347044b858b322e12633c4250f89319602e843898c714643e24c61884a3f521b7c25906dd30a62128c290f8e14b262ac2211b39314e19483a098a305bc1d24c4b805e0a7a624c32b188b1a3c7844be18d1a2f82369c32b0d321b4a620c78b0ea61da41ef82b703360d5261fc4e5076930f619083ee987705bc5b445578aae1a123e2c68d0f8930de04782b6986b2764601895e9867077c1ef432386463b22618c5891857427c6004c298fea43a2604d0d921d1301e3478c0584422f22601c22118030cac1a74aa7884a1a3440b8833154e1ecc3f9849f055a1c225fdc58b21112fe67f086a297ef0d041dd83a2856b024415a4bf581223f6a5f9c69521452fbe1958bda97d7))))) (q (q (q (ReplayFast.packedGroup 6 0xcb41c94ee1825e321a299c12f0a653b66037806b0a4215cc2a148af802e22ba5f4cbc30b7a2fa2768c6bf0d6d0da619983ab06d13b2e5c282191d9309fc16148f58c0e23d21f4c03f07d1242e25f890a99c31b046704d2f8c0234ba68ac6bf1a293afe0548f6e96f3184c5bc465983ba1962475c0e911d53ace30290dc919f039c4674bc18d1e2f02756c0652275119604284649aff018c6bf4eab88b600f403a4ea58e7a1ba40398007049d3a5648584591bce204400980051ef13a4e04091548f0b1e147424c939c1220cc3c18e0119260f7a184c31906120382747c23305913a2e32086b69d1304bc7424e878c2e192273cc05b086939ce0848e7c9ce3388c392c7251d0939b635b82ed19020e94091818c9cd70bf41ed4e638c663ee272ac2e7208538fe1e283c301c12e2604e8b889c5f021c04684b69c5b3fcc7b084b09c3b35d45c9414f829e0dca70cc68306e1385e07c80ae9c171c6c3724e038ab2157c7ba81d701c137f60e58dc09beb060c09b81b09be300d40c08cf49bb70a0c7d5439584fe05bc1ca4d5785520f5a697c6290bf13136044808b074d241e4838d57189a0abc6974d9f811a367a09dc181027606c25b5c18316d5376617082e70bf13756170829c93170a0c1c848d38192262a021c04311a536ce10582a29b5b0cec1ac4da783aa37026cfc4050069367618d82c89b230bac1524d8f8822122a5b9c68f16e5363619c86849b1714940934d8582fe156a6c1cc63147135f619690589af704ec01a4d77867a0cfc01a4d7586860d1401a4d7389aa14326b8c0651af935be27785849adb13bc86a4d6b8a4a0d143424d6982a60dd26b3c13f06bd226e033889a823b047408f8684976b07e45da4d6583ae07440d64d5b835e058c0d84b6b8a52156a433c5950c0e0a5c2fc8b6b030a219c35983a496d72dac3038297015208dc1634d59813a0b126aac6071bd52dae14b85950c0e17f42fc84dd16d6122a6a9c09d06320b126a7c27f1a9d35460c2855e8da3191c3684d4f88c617a269fc9630442268a69bc21904f934d624989129a67162c2f148bf870622fa696c3c70ed534a63d183569a37109468d4d279d12140a692c9670442269a691c26106e5347e0ef8c949a3b0f2c0be83a29a37108c5104a17884a285a68ac3c90c6a1ada685cfff1421285e2118a16999f18645e44c81879232041d04c838b1e179262ac08f036530f6361831107e930d634590b8980b07ec36e459d8d0a13a62ce84e897fb1efc3984be58d1631525dcc37f0d8630f2553c56317c9273e2b190b88f4708ac11c80348dbb0e2445f43778a464032013d0ab0f46009c536868d06ee20fc0b7818514ee36e436e4377804e26244d08a7f06ee2584544868d044e29dc28c8aa71c121e0c4198e01102e1f5450788fd11f6276c1958c011b6e321c10f821b150e04a4096876b15160bf481b83df07620ecc0ef81e7035a05bc4e78f8c954f283c1d483c713b640dc1958a8b1b6e2ee23d1c7a317fa342a4eace8909fd26564ea8d948f47089c5538a75199e2654541858b0d161e8c4cf858b0d1620cc7008c351972301465947a38f4621a4602c16f04fe205c70f87d50ffa152c68785e4954f3444685868b154e259441987f321d6255a553c9951a1626243458c831a3e347441988171c021f546918aa71a3630144d3898f0d7e3cf435c867d0ac634541d14d23934a300c1bb89de9a370bf43458e090f060f7c34588170faa20cc7028e09101a14640ef852f0252346c6cd4d1f9a16320c28c883f173e05bc2b1854b0faa3e7a68ec98912f6088434588331c020ddc60089b09907089c4c48377190526561138d0b1a3a25744ca89569a3b0f1c1138d0b13121a2c64188331c0234744d28c0313bd34763458519180a31b44c34c838d1626743b18c829a3706b42be8d1582de3862689c5790d692f263458e091c3e2f2440687fd0c960aa45c24d0b9a16344634590a89a1f158c686c6170d79342e345895b14e2262460289969a0b09fc30b85e49a0740dc539496b92d61d7a664ccc901c1287e2128423143d2866212842314311fbe76587ee99e702940d94ce982de06b2553c46b154d335e27983b493a327443254cd184320d5a666ccd1035931f63458e08970b162c2f249d5a0fe1d4c3fc49d1a0b620324e7c46d08de391a4e6c221216d27263478221138f20cc70087f3069e271633985aa9337382485c87831335270e75f864e8f0f1e1c1eb49bf8d1a38aa4d7c8150b16421a4d6c4e30d71266e2b18fa90d712666235849a932b108c6314993884a318a4c8c68b17911c263468ddd0e112636278849a8f0f1b6c3c3498b81ba1432013c02713130cec4b8498189e61a34681497388c638b234fc69702521a7a4b8c3871ff92406480854892df148c34246098c123e4a407c2fd101d25b617e906292d71f342a5494b883e13bc70b81349293381409a494780ae06c246dc4f30c99236610c8c4891730ca45ed48b58c32326243ec16b1f610bee17d82f70dfd009e113802690f31a9c1fa483f877e335a417c5210d091f9626d848c8dbb33cc70c466789e6366a2ccc32b190d0dde0a9837688370e0471441778ac61ae2013c02702ee1664333841b131e261c4cb899d084e269220dc177004e16643338b730dba106c81c896e88372dcc3f2841b207225a220dc519083e) (ReplayFast.packedGroup 6 0x304c0da81db03ba302c6ae8c1aa3cb3fcc61051e381de477a726c1cd039639328f0c1d903aa39367268c0aa36346c460d51dfa33e2d6a8eec4cd099e307c8edc5391849476629e8c1e9c9b393460651d79d363042131c263183147560788ea8a3a700ec8e251d185a20b7c60b8c270216135c75c51cf84ca305a8e6cc17239709dc60c4627984e191c26180f70b760b2c29e8c0b00c607141298c1305d2305475a87e10c4d094e0e2806306ca397c7348e770e7600441294e5f8016003472f4ded8c8e03dc16582ef05d6304c60a826f1822323c6f691b29dd70b2c17182e51826306c10483651dd6094a8e4cc2701be032c26184cd099e13246118c1f184a30848e4858d0a2547262b98dee9d8f0b341548cdf1d8e0a228e3cabb02461a1401782ef0b9a46c412d4dcb8982372a7a5cf4b1831471660c825f18211e6e3cc879b1bce38e40a591c38022093a8e0c069020603828dfc1bb05a21fb28dec08305ae39a28ddd1b5182e03dc01d80750dc61e4c8d38c2709ba3dfc61051b985523052766c4cb1d9a30928dbc0f100e946d622c816916b546ce15483028893133422451b186da306264fc083193d46be60a9007181946b629d8c0a84df09bc8d5c0f705ba11642234ecd898a12fc6108c23011a3b32137cb5b04de30622a0cc0b0a8230926b0c003001a35828d4c25f1831469e60b82d301ee116422391a59826468e1338c18a343057c60c519f84f630628cec5bd07f21334225519b8ea2144a7e2cfc51ddd466604e81b2a2af1afc0708e631ebe13543324c6b8c1a0c5c8ab4225844a31aa8cbc5370d09465607681e8a3272824493812f12f546460978598a31f1afc815465f8cbe2a1a8c6c1111ced462e26787ec8877015c348843a828b016c0a2443b880a10ea779c1bf1de5436602b90d8a3131b346bf9187802611128c2c3a703aa0e828c1cd8f0916458c34251818d0a0e642fe517f8246062a8bec033087142662c790989c470794711517b827e41aa8bcc3330756416283ec4f30b09313e12c8d688f030bf43c0488f8506223a616c087011641f2447c08d010e022c0448091189e30b42358171111d3ce6043808b1e7119b63368f92a2ef1a348335175810e022c3a44e378d1638da71dcfd71c75444e046808b222545ce10c82c0a11b021c045908ca2e3079464a516f8c1e34028b6c68f048945ae3479036920f021c0458906a2cb0e248b24877877e0c4c43b516981a2033c43b83d0a2cf065c0f55165810e022c676887706263e6c35382c49faf022c0448fd69d7b20a475e88e49ec33fcc7b084b4a2c700cc018834aa2c308cc6b34b8b858e0b245c58796a2bf00c4293901d8abe40742ac4cf599ea0a4c67f4cf5806a062467a515d81160234795515b852e0cbc8acc2c701fa02b28abc233058545467468808a28f451c4cb514f88b22c2a8a6c69104b217728a5c5d30bb9427684e8876a28f10944c7514181e203bc5984cc986123322760cec11efd44ee6ee8ffea2730b741678b34a26f0814896c2cf049d44961388aa8a24312ac219443b895210ea88fc6f1012944663488693134204bc49e510d84b609f2885c1c50f49442608382c89d5703c47555107892a244a87dc12f126543be33e80d1189a0f42875c5791ebd437635286b4a1b724ec0978a6aa1b31a4475850d7865a0a0c1cb50cd8b3617e285fc1d1173d42de1cf855310a542c62cd86370bf1429604e82c88b570bd42d54f25865a3c924cac2831329428e36083c11f3542863458ddc9fab415c14f4d638c2e358a446cfd51119427e14983a6a127185c847509181de3a6a842c63710d9387670e80349cab138c72a489d89022272815c57b0d71395e2908d8e83db15f40f64e1780c203bc16686fe9a5f0f541688e56804b00cc0158025003e33fa66fd02b1d3530be0258e168fdf14642c584250b5211ac3f745578aae0e9a2c6c59b1a5d08968428cdf185d0026157801500121ce4378873311d608942c6841d21113f9e25280531fcd421e08d811f0ab53d661bd8f588c5318a47be4e7381160bb47395085833630ba223c4cd088d41de0728074935b26b4321507585da0a923c0cd9907561e0261cc6c11c7e1ae2617cc39032a30ba66fc19919bd41ce47f885f044221d23adc72f0eb5110e03384430fd9418e01b8092a09f04540bc5045a0ae0a7281cc4db0aaa443a81ac1d5073a3da2818d0571bed40ae74f83009c870b44721502386660e4a80ec1d7031540562dd8205049d404e00780151c69404620287e49edf180c7b7500f8d4e0b0a806c60d05853fae240855e9fc303bc89c80749fb735dc01a813906b13f3e35a85731f7b136c2454bd984fe3c9a316cbd90c5a17da73dc5091cf53ee611d8eca9f6312242ac4fab86f23882765c3791eb116ae2c587f510023b2c2d54fa986363e8636183f29f3f01746cf4f738ae63dca4d7c68b135d3e7614c828f004d396e0e580890212396a7c3c0f70a013aa60308ea89f07071c3d24ecd820a01a40ee8ecc9eff13141fe84449ef3044c0db817885430a8414e82150bed3dde0e381489eeb04146b94f6f8b2a17e27a9c4f31c253c1e78387829e7718ac2fc4d3785ea34da794c60d1bd505de1d481769e470eb41eb4f218b3623d278dc0f707bd3c3623185f69e1317cc2464f078ede3bba781c2211ffd3bfe63780269ddf)) (q (ReplayFast.packedGroup 6 0xa403b82511836137c25d84bf1d9a03848178b5b1016303a26fcc1723c6137a128c17b23c6468c60991a1181620ac1318c1f2342302c011802900ee12ec25f80e1184604148178b5b16ea303a0bdd1e3002a309c8d18c132342302c0df8263183e02e4087803101be0bcc1768c1b182a0d941c686d909be05ec2628545184218f42474015a346304c8d08c0b037e098c60f80b90b7a133400a877b182e478c12883651b96306a3bdc01504c6307c8d18c130b7a468460582e11dd6305200ac263183e468c60985bd2342302c0878023005201dc3bd801501c61f7c8f185d101c2308c60b836509aa134460d8c19184a30841f08f051d7900561318c1f099a468c60985bd2342302c0df808100c602e438087031c721e7400a425184c6307c26691a1181606fc05c80812346304c2de82508ef7098c60f84cd2346304c2de91a1181606fc04080b906c209442e8c263183e4684605810f004600a403b80e30fbe038461184d509a230944778c2089bf46846058081037e043c05c8e7684c7174447291a1181600c455d8263038e06fc6128c0d09be1dea131c0310052008c00e91a11816098c1b28c1b017217442dd8d6b1b960d8403b8c191aaa305c1f083d119ce206461187df193e30548038d8a9aab02e48f18d6b0ba216ec64f8c152342302c13183651836372c2e885c304c60d84018801d004600a40178077157614945ca83d1206235541524dcb85ca0bac60b8c1523c6327a6b5d1df016a02fc2e885bb2342302c05c810f1ad6052a3bed1a11816008c01480770ef901e66f386e900f11df679b810b18363ae41b28c128ba300c422991a1181602e408784bb09be13642698c251842308c0e380850fbe1b32131d1a1181602e408782630976137c26c84d3184a308461181c7010a1f7c73b4263a3be1df460b80310a4a114c8d08c0b021e14e461281c70292379c8f185bb2342302c05c8abb1d4a304c13185d10246309c60684cf1d2535ae6f38ea511cb1724609477d91ca308c0188453004600a403b877d0216206455c8797239123968ed87df0062114c2dd85252342302c05c810f1576071c2608e770102397c6068c130246098a3bed1a11816043c01888e505c60b941708c131836305422985bb21f21c4e389877c91cb468460580b9021e00c4011802900ee2aec07080e3020e303c0dc8e77010230343bdc123024a379236cc71d0e76082400cc3650499005600c80150895111e8da844716b5173e7338f7e8b9b156c24745c18bde1a121dbc023005201dc07187df01c2135c61142dd84ca469a131c5cf0d0902e616582dd184e00bc05c82630b8e096a131c0b904c6305c16891b085bb02e416991ce85ab11648ef42b98b9a1a1205cc0b30596043c018801d004600a4017807718260b7416d82cf05aa309c60d8c17182a02e48e08b5b05720e2c673839d181a0edc14f86d9061630443598643184a1704294848f18423a6c70588e48b832aec2e043b798260b5460a82b9006200a4011801d05ba309c0178abb0be22e5215ccc13059e305c03b8029059602e416d8c1b0046038416a8c1505ba309c0178abb054a37dc2f883191ad60f4205ccc1305ba309c26e8c2109c2307c1fe84e3184a0b5460a82cf182e0b6c60d80bb01720b2c087802f0c760a7c15282b907160e746088c0d040a239438e86cb0076477a1b6c1bd1b95097e60781b906c2038c0628c1700ee01c40868c1906da306c8e883d5076e1dec373825f23ad38f627f84911b9235fe2a2856895730b9c73e47fb9afe11120e6ce390ef901de8ef80771c9a308c3ef81cd183e468c60980dd08b630746e285390b76171429e8c25184e302c80c82dd04a63a4c60d81d5181901de7268c2300ee130461281cd03b714e460f4077a3be393461187df2346304c03b80810006002c60681d303aa302c60d87fb1ed901de71e8c0f1c9a308c3ef81db2346304c0da8ab923ce01dc61282db059e15f403d86e90e5e09140f74e3d9c9a308c3ef81db2346304c0da919f0396073c5ad8c0d1836020416d80768fbf03c48ef41dba3be16ec0e68c1f036a03743ef84531fe6100c6108c1d010a076a3efd1a318260b6c1258c1b1c7a47820edc03d1d5107367268c232316302c0e68c0f01ea12fc0e98c0d010206d48d18c1300ca076460d82db0fda1ed40ed8c250afa47bc5ad845909fe124437f87df01ba15ac2a2854718423aa4887803d183947be8c5815d181547b622a8f2ea3173934611918b181e12fc07a8e9523bd462e7268c23097e468c609919f0396073c5ad8c0d183603c44155019899647b460f4e4da3be393460d81cf03b207546078c0b2032462c8f5cde71021462e7268c1b03ba30940ea81cf181e03b48c58c1f23da303404091a3182601940da86e91d3630448f586fea3db133c2638c271eb630828f5d1a318260b3c8f5518b9c9a306c0ea8c0d0102073c60780ed03ba30940ec8c0b2032468c60981b509960f946b88de7182e1ba474d91f09c9b39348e64f5b88161172726ce4d1816073460780ed03a6303404081db184a037406485132346304c16d8065036a19143298835184e462c3aa4e4da346304c1b282db23de393460780ed16ea3d6c8f651f184da30428f7c7151c72468c6098365036a357432b80ef23db30448f5c26d182d38f671e807aa3d3415c15251e7a346) (ReplayFast.packedGroup 6 0x1d043a287a70efe0a34311838b0c8a143c24884750a8a05cc060400785d230840428007239a468c60982cf23c60ba46108085233e2d6c03081db04a2307c2dd8dc7183a00f4727400783b647348d18c13059e467c5ad91e300c238d40038e4e85e7306c0e281c90a810ba61288c1f0816134c8cd426f8a72302c0e38c2483b712ec1288c1f00de01dc8ee8c2703b6309426084c71846308472e8ff30c62144a0edc1db04a309441378c0b0a76056c1748c2484df09440dc8c0f02d63062128d1cd2346304c16791e304a2309c266877a84a3094413a8c2284a310fc8e691a318260b3c8cf8b5b23c601dc8d5826f08b212fc6138251182a022c17680e100d6302c179884109bd0bce0e285d1183509468d18c13233e2d6c8e691ab184e10fc137847718360bcc2e085d118163d540448c0d038609422e8c1c704a117068d18c13010612fc8cf8b5b08b2473416791e309bf018437e4477a346304c04184bf233e2d6c22c91cd059e478c03086fd038a46846054447859a46ca1dbc459236d0b5625f84551df109be60f8c1304de30441db8c272356477a137c7df04de309c26e8c2105aa467c5ad8f7f0f3a1bb403d43b7859e0bd426e8c2109c6309416a80850fbe12ec8cf8b5b007646ec75482e9837a303a16ec5950b7109d68e58c171832094c1338c1304e204145ad8c1104be303c13a82dc85c717146e2845d0c86177420786030b710b7616791e302be302c41d8e9b00163a9a15cce4b0dc63a6a13ad019184a008c8d64263a092303212fc10904a7194c0e6c4d70a250626201845c82f7181c164414987fa112a060cdc1181902e60de9050816b042c55c402396b6008c0e680b5017e01b46ae8c12804702e403b802305ce3b3a05cc0150056006c016808d1842131460f85c5222d008e6078b5b182e008c25d807701c202e460986b304be306c1ea8b5b016a03048d48c110b8e337c6cb91b881732dd40e6402385e20bcc6098b751835005655d803104c6307c00a8c0d0246049401184bb099a132c2628c27184a30842aa85c1091d008e00a8c0d2342302c05c810f004600a403b8275184a05240bd8c270312138c0708253184640bc7698c0f06d6305a129c14904ea30940bd8c2703120edc8d08c0b0172043c1298c0f03721b32129c263183e46d40bd8c2704ea30948cf8b5b2342302c05c806302920edc0c486fd038a07363598c1a82f7052413a8c250046005460681cd182e3b4c6118263183e0ae460985bd076e468460580b902f606e4607919f088d07361318c1f0572304c2de8275184a05241db91a1181602e4011802902f606e4607919f1f0a2d6c8d58c2282930ae46098263183e468460580b905ba05241718c270b7a094c60d82e505d6305c60a8ded191e308c3a0879d20aa46746108dc31839052606f82b9182609d46128263183e4684605810f01621f7c8f18c23182e1df417382e10292309c60a87150b7a0732171c2b91826468460580b9021e0bcc1768c1b182a07141b28ec285bb0ae46098275184a005460691a1181602e408785551842021416e82e3184e0bcc60d81c51d5d0b8e16e8015181a09d461285551842151415c8c1304c6307c8d08c0b017216f41298477183617841758c1485bb037c13a8c252342302c08780b10fbe478c6118c170efa0b9c1708149184e305438787a7002a30341318c1f0a8a15544188c2085730ae41718c1723c6468460582ef183607141748c15010602e426f42b984ea309400a8c0d024a048c8d08c0b0172043c0178abb076e0b7461382b90312096c1b08e77038a471c60d42dd8ba209a45ad826305ba307a2e8c275184a0edc8d08c0b004600a403b8c231f0a135460780e1037204145ad8275184a00546068263183e468460580b9021e1b3444d808508ae308460e85551b850ede011802900ee038c3ef80e109aa308a13ad1a50ba2303c36c8c1704c6307c1db8c270b7a468460580b9183217ac07682748bd7071c0bd45d18db2305c1318c1f076e309c2de87132342302c03b879b0bd617441b083651e96306a389d1a11816043c17082e5182a306c1b287131eed1e6e1db8c270db2305c8d08c0b021e0e2c3cd82e518360d948828ed71eed1e6e1318c1f076e309c2de91a11816071c00a8c0d0172008c2f587df1846396c610879b10510ede36c8c172342302c0e380b9021e0b9c1db86cd031300546068031005e020c0428c150312308213ac27516b520ae2f990748ef716f40bd46d9a3c617ae8d08c0b038e098c60f8015181a02e4018802f02f616f461385eb0106021460a8c2105da062626e85f3054a062424745eba342302c05c81c709bf043c366417b9f16404c225401582f6005461391a1181602041318c1f0172008c014807705ce0edc26f80e10216308c25f915489bf005461391a1181606fc0408263183e018c05c84bb09ba135c3818c2118461e742f5417b802a309c8d08c0b037e02041318c1f00c602e460b91e309be1c0c3ce817b09ba135c6108c230bd70ff416a844482f7305c8f191a1181606fc05c808100c6137c38187e32346304c0bd83651836005461386b3184a46846058015184e06fc0188abb0d5e15bc2a28547184217ac24744dfa342302c8d18c1302f60d9460d8015184e098c60f84cb04a31acc612417b982e05ec8d18c1304c6307c8d08c0b0046))) (q (q (ReplayFast.packedGroup 6 0x6960d286308c531804314419183a6064268bc3c91cd933a62908e0299bf1a4c6c64c9f89a63a6240dc81b0f49323e07d8f888e7f1a24347899c849303ec124424b81ce459a032c065184e1cfc1258e4e984f1e743768072984b0aac831470180c6071438043e787ce1aaa611c2ed0be63e8a610c0e92012024a234c1c908d1307e8a48d80911b109444647138d12146440b8c630faa1c4c2a449738afe25cc2a44c1d85f2187c3254c1b85ea419260cc4230b531a2c40a87c50fea19c42d44c179b52009a60ac16f0e95304e70484f70fce423c553857e98230dfc44d49a5a1562692607c31f03fa0fd244dc6c11135303630b854098171a4485745778aee3d7a5ddc17120f12dd60948ce896b71a447f8480787523eda36fc68b0b12377486f436987561a2435190370dbe1ddc1b488071b311ce6308831317951cce02e917d048d1b26097819c866308847ef42238c1e11f421784b6825701fc03080e51a2d00261028065055e010403f873900121bc439986c91daa088c198812b190d2aee2ba8d84957318dc7be85ff0c0e1eaa557c68b0d1a289a52ac05b0871287e1968352938f0bbc12d48ef8b1242d2472c68d11a109761e0825c91370fbc35c4831877e0fbc5cf43dd913e0f723c3c1ff0f0d0b7630182dc89bf3d042fc83a909bd20a62b990e68fbf185c32387de901715cc29089028fbf357c35e479b8d1e271a188c3111f411e5650f8a2d084229523c3c31f07e91dfe25f8e948efb38fc8c78e6287e318fc35a43ef8d820fc41f78e550d6d1dee1778f3e8e7f132c225473b9df61ae238ac4d109151c4e2498e2a8e070edc25f913c80a706bc02981ac8dfb016402a81b08dd7095471446d9850633e208fc11f17751b162f2908b0721195e08d818c8c63046c0e5818c8c4f18ac76846258bfa0b1c26e911087b70eac6cc876d07b517ae3028aae854700cc14e82a305da0d9a2e8c5a3016d17061c38d668adb181c14b82c68a8313cc324423f828608fa287cd7706b90df619c837d02820d6a26fc27f072111de19c837d1c5111d63c3864a87c708cc7ac43e18c260b2212ec3391d960de412e83ee847f08fc7e9436592ce257c279895885e7023426d904085d3075c6e0428d8d1e376a13ac59b0b2a1772137c07f059a0aac71842639dba0d3a128c6190c91093e30885b8849b1b0c83641db8c0e0a5c2fe40b789023d3a03bc6050c26009a011c0ff01550066346907a802b13040e487ec8023066c697400d81ea3d5a005c47b0c0a3df2003c4a920b900168d28c19000a0b3c13b8c16800b001c0058019183e0014011902e800b002c8cf80b7000e04340068c21181e006460f91a118162d6c0088c13000a1b8c3868e4b1fe616ec8e18810801b4684605919f0992131c00a4005981e004460991a11816467c5ad80b7000e04340058019183e038c039800d000a30746e385bb23d63a92008d1c5233e2d6c05b8c1703b6001c07180cb00ee3a6c37186eb0e861d741268c150f2a004460d424d83b6002c00c8c1f0b92365a05bc00b000e042c05b8c2283b7002c1b081db182602dc8d08c0b000e467c5ad8c23205e042c607880b182d076e1b080bf2342302c00380e3233e2d6c8d48c1122463a6a05bc019183e008e26091da803346846058007233e12fc26684cb184640bc00acc2700463092005c00b234900461038ec68017002c8d08c0b000e038c065919f16b6005403b80b7182208140ed86e30dd21d0c725872f049a0d8460c8011182e3b1c60a801907a60f8c60781b9232a20ec0c9808104c500668cf8b5b00ee02dc6088205000e038c065800b03b61b8c725824d06c21d0c0088c171d8e305412791a1181600648038ead037e30320edc0b71822467c5ad803b000e038c03940b784e2306200cd1a11816001c071919f16b6020c04080b7182a3034362873e8023002c8d08c0b000e038c8cf8b5b020e303c0dc873f18320d841f08011010602048d74011a342302c0038107181e06e4071919f16b60184690400b800e038c8cf8b5b00c246846058c1b038a002c734873b0e22076c60983650032004487c41dba33e2d6c8e991a11816306c0e2919f16b6018400380e30016393a006d19f16b600f40ed400b983646846058003001a002c60881db0dc6392c00c91a91825076e00380e3233e01cc5ad400b801646846058c1b2346304c1b286570e7a379c87c40c18afa15b2003c00704a2307c137825123b1001e0038c2303b6094460f91cd2346304c167919f16b6478c0608c1d007a116c7548d61010a16ec8f240c184a2307c20180c0841313646e240c18182305404580071846094460f806f239a01dc10484532042038460d82ed0c4d08268e691a318260b3c8f1919f16b601840ed8251183e136461080850e061dfc0038c2309c2309c3238e31054e037c0608c15157618942ef85371fa903060038c2303b6094460f91cd2346304c167919f16b6478c0308083193e3ad473485bb0fc21b9c7558c1d08063fcc88a8c21184e17843238624800f09d41288c1f233e2d6c8e691e3018216ec6e38c1d007a001c75b87a8800f094460f84d3018216ec22983f705d23084613807700de001c1799021182a17840ed847309223c72060c2e91842309c1288c1f09a601dc037800705e6408460a85e12346304c10481db239a0b3c00a8c8f0e72) (ReplayFast.packedGroup 6 0xde20bac275155e127c51189e5115228ac51688a5144e11ac0ba8a011c3e2b7471b87cd0506185c4a98bad0ac615340b8892b002e1b044558bad1e8215ec2bc850b061238fc0fe809d07ea09ec086417588d6387c5fd8add1c6e1f3473a841d08520a1c14286170c3617b40b98cd30a9a19d42b1889f072505ce0b981751c8d17b627a82ff1fd1127e55782750bda1ebc2128bfb093e293a3d7ca45148e28cc235851919a62054419881702de05c43d88e050fd624bc51d909720fa3e5c09481df011e06aa2f6c9eb13d2279c28c8c28893f20543fa849e8a7f18dc2cd8e1f00321f342b18f8d10f6118c7bc449f98f242d213ac2750cfe177431b849f1d4a2ae435385d30a7e21ea24fc67f1b1e37242a880df01ba174c35e825907a10da663090a68583363c2a88f4c83b3076439d427584ea37241608a211f261a5434b8a1d1366166c31b82590ba50b0613a8dc90bba166c31b85d31e6e096424f82c11466288c51c8dfd136d0b0631b859b0ba609642f685bb0bbe2abc16089e5145a28bc4da83330d2e387c1b48e7509be280224fc59b1b9218dc2e9826504b2099c42a85f909b61a9c35486b723061dec1af816307e90b062cd86370ba6099412c8f3708c61eac70584250f5e127c04782c08f5f25243d74e0b949241a44dd4dfd8d2e223213ac2750bba372e2cd86370bfd09d613a85dd0b3f18dc66a8ea484eb0bac13a829d042617742cf86a91d4909d63038dcb0c0e1aac35782750bed372e33c8e970bed35ee4f48d579a2227b263bc29718ee076a69bc6831aa134a66ec80fd064d346e68d839d1fd5346e30284810d6617ea44ec903113a19fc24080b7206a157268cca2f1a362922655c6bf1b95326600b85291f6200d21b7c3c706dd2f3e00b8ede977f43ec5174bb7827222da5d3c6371e4122de00b8d28915f005c11587a30b42382a456cc9918fa2032453c3c90c7a1ada44bc5a11f7921ee31b86b490c3181c35545e58d721ad41d48617072219cc2f248558b3618dc42a85f8908f37f40d94841873a063a416c017028635ea032c02f052637f200bc0650712005a3f4c2410591031e8508ffe802f2efc00b87e9018d208e0b188078d820fd23f4d12700c90936305824c8f8712fc22240d58a8a122a035c3ab1aae3662032c0650702005c03588b6818f40ec43d406ba07601aa058c0a907c101be058807480db1fa40bb903280d7005c43d4069837a07aa032c8970f86031c4038d3702522efc00b884100de01b40358069114e22bc416813f108e07942c08cab1a3234245d380d50b0a132c0e383f9007a21ec0788064900f031c69b8129177e21845e788a681ab01b4035880706e9031e44b806d00d6031c1ba88230752386a063c01710f62efc34b81df112e0354063806f00d622bc10087e90ac62edc43091531ff91f0e3e188ad00d601b41ba83a91046225c70dc1df00de22bc7e685631c3522b65df8d37114e04a48948bcf10c11f0e5df801710f61a5c34d881d0f8622b44534d3780d601a40b64bb78d2e1a6c40e876100da01a4195834f1a6e2eda456c1351db222b27c3c129212d3e16306906c9efb166c31b85d29ef31a9c2fb4f7783fa43b27b6c29b074d251e02d89469ebf181c14b8fc1074a19f434086ab1eaf1abc47a4f558d162e5a7a5c685073e4112418c3bf19da20c279dce3f11351e1e1c487869e6f09848a54f098bee17f417690449b8f0bac6e34f07879e463a3bec77d1c7e3b42782c0271df70f1c31346f9892a2022160c2c102f62d8236ac6550df21b5277cc1711f592dc60448b7087a32eb41e847fba312003c3fd45518aa2136c6c74ed78afa3b5a77ac68b0d1a29b2775c42521a938764b78e1c9c171a14294c5290a4e00d2682c9e1142a0eac4fe45058986191c28247198e3205142dc4ce38d4e0f1c6598d050d6d33760ed84dd11e932c62ca8eb4995335547058ebc9947328c0db81bf1951328e66e8ca28b47181c2d182950bf1329e6718cb1036e329a671c1bf0372338a3a4c2970e913b7626e8f089117022c4454ea181023a8276bc4bd01ea02e477a4ed383aa0e6c8bf4ecd819203742894ec7877e0e82761c2211a613af601c80ed00e53ae604182cd1cd13ade085851287df1b048974379a1c60f041bc83ee978b02a43098bc49d6b08dc1274eaf8b12437a73bc16f1ced1e863d088329d5b086469847cb8f96425a753c1711c2d193e279864e8eaf023c8b9437182a60e041b8473791d61d5c39b4ea58c6e3df274bc6370bb93a562c38e6c9cfb164c1274e779e0e0f62736c417049d398e20b8219049d397e23185fa824f05540934e5582e21c96097872492d705c44b58e848eb701742db8eb0845308a411a8034860303cc180875b03dd393e04284c906d539362e18dc49c7332243644e178756408a701cc690fce1a3420f84ef1fda16140cd90d49bff45fc6ff818a8e4b1c9436442db85b60b5c69c4b5d950a2d744a14ded8caa09f26edd0e10a763dc47dd4dcb8c5624126e3c67d0d0647a2422c6371089092e0db824a9573166c55c4c179de2305a6e1c1b91d2d21de43b91649b3b11f48af4d8d8106385a6c5c4c31f0d18b6300862c97ff13145ff4d81897e47b26b5c61320d935861c39160819f033c877437f86fe428a6afc31b2019357601b90769aab06547bc4d218c023cea318c60d1b39)) (q (ReplayFast.packedGroup 6 0x8fe4198e011802426c10c81290162400417a8d1e827705cc1138a390a322abc15889870276009c349833b047e3cb475f90ff1789192e0b9853f044e29245198519147605cc03b8aaf102e20cc63188d10faa1fac40f8417025225cc7128da109fa158c52189bb004e18dc5d7453f82e6089c557864b0a9a29445108d19148228e42798519102e3d547328eeb0f922934235808f0a62293c0948bb30a7d1a6e5e788f48c9705cc1138aaf149228ec50d8a330a32192c52280270d2e260c6578cd3197626ea34bc23307c63f4c34f89ba8c9728cc0b98aaf1066322c389881f1486158c6d08637175e26ea304ca47140628ec4978a1b0727079466b42b190661a8c3e288d11c021d4c20b81290d36255c11082fd18060ac465a89c082770cec836813b12ae31f417e86a311a21e0c3a9812903e20d740ef8219186e06ca09dc0a9047e0a5c09d8869179e3d5a0b9c1730726192c00b869702e60e4c325817307261afc29085731ee636143178ff30c111a7617586268d2f0e4c0b985210ae641c4875862f1b0a30e487081fd02be30f22bbc0170d7e18ac3008f471fea19e42bb8627175a17dc71f8555064a07f40d68f77035e3f9c332464b8ae6192a337c42514321604494464b8c5e376a304cfcd0e75107617e9170872735ec0b98aaf083a18242a683930ae6192c143866e8c9719ec4818559175a192c5274393940a15cc52083930cdf255c290880b0ab2293c231828315b90e4e517866f1382387c3fe8e7510663814290880b0e961564527816f08c6162c2f186170d7a0ea41c986750a5a14bc20b86968d37400441e81df187d1a5e09483a9079a1a5c70789328d2f005c0549001107a3afc72d81b08cdf387c73a8c151c2d19b61eb827f05ea4342325c6170c9519ae30b889e8c97118c71b462d90663e4c3f9866b0d2e42d44d94609955e127c20e862d14a21e54304462d82e62abc2a68a211a32290473284631ee5186e4ff8369140917b681d89ba87830f8c4aa438f8ae6438a0bac3a91ddd05ce0b990ab145d05ce0ba81731af60e3c20e860b0d7e41b468889871d86255a1c7cd7b02e605d413a83c1071e28e44bf8bd112590e3e557838e87831afc18b80b121a2082c1e085ab854a41d417586b68783005c35f8da9062e423486886790c1618ac313862d0522199473d86b4871f14646318e1f11a2105c3e6812909fa0e3c1968ee1078113f60548ebf0362118c660446d8ac636ea1e0d0ab12650e3e28c8987123631a45dd881d0ac63894317898484eb182c35f906c82e70e3c0b98a27145e09d44be83c106fe2f944a94275945e22ac13a83c1a07626d2199c017078230420b9c38f02ea2abc0b98d5708da28e41998987065a13f44ab85ed0d8216ac35b45ed8bda270411083a90c361a8c3b4877703f6287c314cb751ddd186e4998bbf02e2287c70890228bdb0cb443685ab844227347ef8a4f0c6e293227ec9870d8228e4351877709fa00640bb8eee89fb05bc0b88933015241ba199c6c114a222ec557869304ea27041998da912ae13f4527860520d913f65e48d6320b111b66888172850f1b046d44173871e2abc51989e91492291c28c88b31162205440b86db0f9216ac5228f930cd61a5c4dd90e310da158c30b8a3b003236ec847864b2106425c27e846f08da0b341438c63008e05ca2d5d03b137621b431b8f930d2a290a1c7c38f155e127e8548a2e871f2abc1c790a914710e3e5578175071e35ec20e854d149e264410c8a050d461ddc2d589c117f6105c28c849f11a116ae19983ab1b32385c82c827f02e2255c499858d8c2602a416344298db616ac325441da15629221c7c38f079f42ac51c438f8a322abc0ba838f079e181440a88170d461fd43e48777083a1534526859b1d4a18dc2fc846304fe36ec2b186bd07520e4433990bb0851153655790a8883b0f3c20e88150fea14648a18fff082e1a74472849f843204a424f898704422efc4ab883d1d7e02c40858bc6893f0ce41ae442986520cb44c38f8706b9107628c8605083a3824351881d0eee10a424f8da11409127e6cc827f207642c452644298d461ddc4de89c10b363a9431b85f908c609fc6dd85630d7a0ea47c9866f0721107628c8589083a0ccc772441d991627021e7d0a913d90e3e51989e914060e3c4dd841d1486005c3028ea508f6118c31b859b0bf2146429f8dbb11a2318c0b781710ac604a420b892f0d7a0f3c81080d9035910766458a48871f291c52483330d2e0eac81b89550d362074413876f0f160e4c1c883d702e209fc17a90d1125d0b0617582a1058240c2142cf49112e34820bac175050a17645108c8b14390de634e8a28850b0a145198a231472285c304428582ea2abc1bc8285071e28ac517846b102e1f5434e8a290c5e158c3368548871f0e3c31785630fde18bc2b18a4f0e2628fa1c7caaf0d7e109420e87ef154e0e3a20ecb9714950e3e23587fe850b0a140ba8aaf071e28bc35187770d3a28a431786290ed616342b18463075209fc6dd867507210e3e0ba85d906f22abc21288330fe642d48a1866b111a29321bcc28502ea2abc5138a490a320de4522846b19a636f42b1862f14861a542c7838f10dd0de652485190c5618046458a430c5e18a43b5856308c60ea42a48f170fa10a164f489e7132627920bac1751442344450d4275802e) (q (ReplayFast.packedGroup 6 0x280435b4a1b818a03441934a19874e461432b4a17885e18b2501c83d0c9643d244dc89b016126de35f8c6e915715ec455492b867626da305c60b1255141607b85049083039461240c1898203020f6c0f503d91dfe076877e83ab0754420425d8d820972344c6891de928061cc8dc68c4b1a3c64944e18c4a17e2137c0e904dd0b8e27082e2822b045477949ff81b6345a381c4590e0527ae07991be801b06f400640c1837a03024f4c60722b51b4e34786d283db06f40f647d199da1f42389cced0e25279e2c68d4f1d7d27962b1866a939b184c0508afa86e71a041b9862c86f70b2416382a5860e0a921bbc57910f50dce22785d282ab0ce41bd825906e61a4c0aa83770bd926f636083f110f513a67eb84e88a5b0f2c1e4852c916f0e1c31688b693773d042bc86c889fb105c27e49b98ac642f245bc697005e22da43dc6c110f526de1c38bb71b590e1611c8384936b15ec35a49b38a8e32a24d6c8cd0ae61cea4cdced303aa3fe41ac482d933608e4115882c93370d5c1af81430c5920b6416862d06b111a62678468930b016401a498384761702413c3a9104d252636089250f0e0fc436444e9870e1a4c19d8de31b5a08ac11c813909d225224bfcde70f4925f6227862c891718ec245497980aa01640d949738cee06ca4b4c0a9036118d601a87af12dd0f361e686351da125562948558847b08ec7ac422d847a08b401a47e98c221fa2288c0cb01be14424a9c1e51add141e284850701c1080606680dd04010eee1dd8bb8919b148455d42a1854217ea0a7c345029d1fbe1e388cc8c83138c3f7463f8c8218fc070437d84720df24a4c11f0d0924c613f82191e4924be13b80b0925b1a2c844440d881a3792142c6bf0c561804142862692530efc871892910d924ae1928e06925342dc80142c185062e12142c2c1050924961c48f9a923f26b435b487b8f0e21ea48dd0ab14a10f6e17e83da91eb15cc6ed48d1860e0c5407048b393da28141d589c0916318dc35e48ab8af20382454c31307dd229645284950926315a452cd790932316a1f8c57907e1211e42381b0913f369c8158dc09137306c41e48979802426c10c877d8252123e8008c3301610de619382e505ce1af21b4c5c50d7905ce875877c80db05cc036813b871220c2036c06d02762abc51785d906f101b60368a05112e25e41b48bd112490da609d806d02e6280c5028369091e27fa44bc06d140a280c09d86bf0d260da479a89fe91170ea48b64017802e222a446c01716e121ee00b8f3a8a53005c2944831802e20c2425c0171c3908a600b8228904f005c44d4323802e0c8a287c0170a1d0bce00b82f2823f005c08f44e9802e13a22cec0170b390c4600b83108efb005c3be481f802e397240ec0171f3d02d600b80b48fff005c8ab47ef802e33223e8c01719e91ebe00b884a8f47005c5ca4797802e30e23b7c0171ce51c4e00b8cfe8613005c18446c9802e38fa34fc0171cb51a5e00b8fda8d2b005c6f84677802e2ed2337c01719d1192e00b8d9e8c5b005c6bb4609802e35d22f6c0170f45173600b8ce68b5b005c2d64581802e1e5a2a6c017208514b600b903c8617005c185449f802e19da1eec0171e6508c600b8ece8347005c11840e1802e038201ac017006901b6036813b0d7e05cc55783dd1482261c24f848f12662efc0f2883315322da470084e502de426c0d1449f82e634647f68c63177e089c51c43dd80da05cc09d8aaf07ba127c247c0170c16345487586bf182e089c33e8679189a34740708509013e389c25a8405091e10e43138d21073a251a1eec173155e153424f822707ba20cc40f8da11c4a17342b1852d078e32e43b5816f003228d2296c969136614b44db43dd94320f722a6ca3b1436260c5e8892f044e28cc296ccaf17e61c4c2b185cc80db01b409d86bf0d2605cc60b8aaf0a5a290449981e5133514b60b9813b0d261afc0368c17155e127e4198e09103e1f9c6d08e250b9a158c24f8581123e34b4498449f937234b451e406d827605cc557849f00da153441986a31c12387c40f8e050e521f9c3fe852d12ae29045108d1912662fd463a8c6718c61604231816f0a2e31c451c452d8d261afc7128da10b9a158c2b9866f18c614b43558ff5146e26dc3388ce28b9b1afc3178bd31379153635f8f8480db05cc5578a49147624bc0f289cf0d7e18bc5e98a4313761a54036449f82e6089c24f8d191b05127e24f817302762abc2a68f050c59153600b813b02e60cec68e90eb1fae0c2c3068d1501c20274747449f827605cc524849f1e0a17b224fc173044e28cc34b8a4882772abc09d849e8347205c39381a3011e1f2485c8fed11a2425c2b184170a2e2f4c25989b7090211e423e85cc87bb318c51843c18b4225ba09dcaaf027642a4502413b8782182409d8173155e153452883dd1481186e1a083c71f850f7649988170e4e31a43c188331c0a1a8c0f28a992172158c1ee861b130e2efc364909702de1d2c51c461b83ca0cec0f889570c262f8c14b827f135e293a1eec6170c8e0f721e0ca03149204ec4978a3b17a2260c0f28a47155e20cc634881f0f0636840f883c11375182609d8aaf0c12186c557813b2152294451089330726290229fc33b070e3fea09dc64b02763444502413b8c9605cc29f80771a021534528813b14810ac61a083c706e1) (ReplayFast.packedGroup 6 0x7e00f80aa815f047c4c4811f1ac2047c42c8155215602bc12d8219047601b4344873b17a1096e2e0811e815f047c6b0811f027e0e1c08f835906be0cf419f8239015e41ac2b98c98815f0d641af8239015d047e1c3811f1bc608e47eb822b04b614a411d8dad06761a4c34285730522103c2d242918ae608e419d8fd70d262f5c457425b870e047c6f1822b1fae36b411c833b1ff62ecc34983c1116d08ce45f8d1883b31a2c776411f91ea0e1c08f8ffb067a076411986bf143a31aa119c1d9070e047c15285dc83b30e1c08f8ffb0d0208cc1f181550916365c14888230bba181c61683871ff61a043418d3b15f61fa45c1831511562ae208fc38702aa1a4c08f86bf21d60a1412d85730a421ae44cd855d179a414c209854319be076212dc11f21561a4c142888f089a0e1c19c89c50bb604a40aa86a100da096c714837d04aa212c2c38536938b42ac349811f050a176c3508387089a3f1c10c868900da1cee6ee89c484b7284412d8a068a6f1a2c40b88150e4e1fd486f8a5d126a27bc7118a58889b0554855811f0d260a142ed86a1089a01b212dca0b142628342358bd4823f177411e811f0a6e1cec838825a8e7714dc855811f111e096e0a081390f5e04a411d8387215605543498165146a16e4353825b006622da29bc23b070e0d7a12dc25b0a6e09f439d8579145240a435b438386b20d7c19f8382823f0e1c2ee869304762bec08f835e946b105c7b18a351fda0ca45388a6f141227c45188a730b1e18641d586c490471afc31588230c4d2f8e4fc893f14f23a9c4ee4bdf95122a2c5438b7519f11a8652f8a8913ee24f453b8b7502e21a825e8ca0f151227dc4ed917912c12dd65ba8a8891c7276c54489f711c62582447c91110a2225442f88cb111e23824e3ca7722ee29b2178c9d314e2256c47189f084b7096c4e382f097970eac4a74b699eaa2da2226c68b0d4620543bb87f5089a437c757858b15192e1650a8a0f170a28425e4cdb51c661ada5e3ca0b20ce2822057d06b015d2efe6d38dc103ae1aea242c485137b18ec2fb448b8c0e26f42fe85f90042122a411cf3f0d691fa61198ded0fd10ede01d83b6823f016c2ca915d11ba37cc08f8822957743fc25b440f881e2ae252dcbcf14b600d24dac9b506450e0e1c185ec90ab20bc5ef8f72849b055431b859b22261dec41685d30066102c1268df70b3d1eae8bd8aba8e070fe4381477b8b3618dc3d588550bf21dec66a42858d7e18ac655828497731afc3158285850a1ad25dbc6930d7e3fd25dac2fd1b5d28667898d98842b286410a8bb398fe195c5cbc0db053e46125caca4f144211ac51c4b859426333c4a847a182161e825c1cff31dfa17da3d0cdd9064d117e3d0845e96eb27dc1418960840308045d04b71978e12da226cb7113dd02be19f8847089a33f405780c91b81149e0c285270912157a5b8ca07139625644718a6296d332145464a3194e228c44f84afb84760b72295c8151fda1f143fa852a957720b4534c5a114b70a8c12e4a359fda274a14cc29904b90a965228233048218444de8ffb067a1a0c1528a34937b456416148bf917e26f45364a539c2e292e5338171126d291611c904c938b22fc7ff903f151926f620f842314bd22fe210842314ad22266c98a4a90470b74301864b1e1119be3498a450c0a3c2229bc0db019219ba206c5370819113619d862d05461132403c68b1cdd1a5e06d80c9064d19be193910c896741fc7ff8a8c890718ec689444d8d02097431642619eb2098423b43858fe627121c1c4892039097623f8f4e849b16842ff4161919a120c337415587060554139815506be058413c8806834729a420f8a5a82af10842118a5282ab093419c8fab1d960e0c0aa88bf02ae348a0aac155049a08f42ee41558bb209340d18fb91d9608640aa8087011a031406985130966105c8558ddf11fd093612e824d03450c862e4827c84bb38ec12e81a3070a22dc55d8383146e177212ec3831379068e12e8823034609b471d838306be0d5c19e81410d2e113443d41a39112208c71d8321070609b42ee835f03460ddc55cc1590a85222641183210706222471d830d04da0994171835f06ae05041b948898642142c1c185d70866291a411c32110462ae444485dc95732ae455dc23b0bb92ae61c1835704fa0cf44e3816307d9208e71d83210a160e0c411835f06b2222411c843300da18b42278a2a90470e0c411432186420e0c55c8ecb0672054c6914ab98d860e0c1fa81ff157242740b94ab98d860fd40b18dac8e0700f438145c38b86465a557c03108712a9e26985129497294451084f3148129262e3827c8907120c0704a3b94762f0a523ca2b00d92916046847f116d290e3038b82947f475475480e518b928f634085f89477351422c8d48860b03bc1828e9f00e528d63088a34946f183c2178fdc946b0d7c0a08de30d2609043f482c3015a032c8f44005807200dc0024a3381da07ba515cc1f1456310c5f64009840a00248964a318506256a516c4ef14c928ae89f845517cd28a61738642942f086489d49ad844e26b21aec617101d0bc617886b684830d74859824122560d5c0a08a1689fb425c09a812909f9143e0458087058d0d76120861306ba143c34080d68a1f0904859835d0a1e1a045bc4a2785ea2f2a511cf39061642940704a1da0ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9c6d94971841602bc12349558d1632144c88815082e086440089e692573f0434081da925304a427449078bc21932481c4250a6510a630c842889671a442598595052e2de412e85cd1f8246146d18684916f088445b48f59c12205c40687b307c5238e3478b6691c308844ca48b7815e25d2457c4991b9e0b52074c0e91d7120e625e849310710e6e1cd901689971c343c984cb230e0f92451c01d155d22765cb818d18fd223e0658f429113071475445d39032174a017c02f003a091a443cd450996352a43dc68f1af921de13f8cf8868b2a2412690d2824f0d14093485f8b1e420a42ac42f08621822425c2f5170d2116537812f127d05d60b78174905b256c097891890532dc4285422b8d1608aa411c5a103022f3c11480a30ad9206e0b88eee88ff11fc75f48079b2235a2375c889150a28b452845a586820f1c7cc452588f60a821c8c2a907210d0e1a186ea824f1494093402d84f209cc058401b803600b421c8e2e8a0f1afc31585a50c4e1ad40ee85068fd300740c1813719f9047e33f811e8f5710e452a8cf28ef71afc2d2862b21d63d1c4da473b814a2e0214ac2950b191c8623f803489033a346ae41438c0a050c6df8480828706140a14641830204dc0d642318c26420436082870cfa19046fc8dab015240040d7811b0e4208c41f947219b4e17ac35989028c831b041df8d1d19022e7c32086b68da30c4c1ed42e78d8226ec35a42318d721adc0eb82e7046237042aa84b48d870d9c80f829b00691aee09e8cf2890312046a843db87120f6a314c6291d0918b631686948d430f141e187fe823f047c690469d862645d429f466f8d1608846d7464b8c0a0a5c2b680a70142097404385cd0e264614296824108f617ea318c5890da518b614d871284ab357c12a86308c1718ac2958172896712040ed8c770cfe12ca2f6c031031914fe360853e8b831afc2d245ab87522f622d2c60120c116762a28dc88a7f120c29445378b120884403431f863e0c3443b80e0889b169c2264161805a0582242c5a109090a662d082988a571b0c305425d8b420972294c38910f50dde1c4837689d341ac4b9446985be11a21b6c0f506d913864948bf68967346c44e44ad8af22eb212ac6c1077e0a3c7d490bf093e18cc12a84ac8917118c7cb4477998e2692226c42100d9068e16986d082af055c0d14413a2c643fa207c64b12a90fd67f281b287c743144c686171e190dc61a0837087b707ec1fa438782a605b21c1c1df18a90df61df862686bf180c5d5435b8ae62e7a0fbc1f703fe096a1acc3bf0d823a046704357852e138219fc481016e0a5401a85290abe048c342433da2a23d12180c2d107aa0c0219dc9e900ae15b219cc1d701c10a9623182a485e3057c2a142a58c2e216a13aca570122256a130c1c71035096e8ae824084ab135c26a86ba849b297c53b846b1511090631e863b01c108f614190591ac6420a11dc60d144508e682b85aa842b09fc2318f2a828712047f5855d0cfe1ab42f5414194fe24f40f28a0e827329ac2128a5c815f02bc27480af0272096423b4139815e1a4c10a852120e215cc0a1814102722ae44be859c8287055405782150ae641c42908387215634ec0a18689047215646b3882d049a11f410c8bd10466377a11cd0ab042a0e1c69d81430d120554838852106be0e0c5e8806d043208ec115c4230a5508568558155042a04fc6b0898304821a2412a8bd0842b42ac0578155045604a42eb82390d121a8c3bb823d042908ae0aa90ab070e02bc69d81430bb209041158255847a08ea120c3871a7602bc0aa859b0c6e1dec88985d308a2113c4228241067a0cfc1b98dd50bda01f419042418d260d6c5c985ec847b3064036422b927a2a2c4b08b7514fe283c4fb89db03ca0f6a10ac48b13e1050e2eb80af815e0cec4b880af0a7e02bc19d8fd70d260e1c4958359078225bc87f8f730429034630c9082815f03446b090ab04aa034434980af0672439411e8f590252050c3448219045621548bd884b1066161c54a89c6815f42ac05780d104ea09540aa825b0d1209041c38d67043220cc3f984b284b7260c0684255815e03446b083870f55090650788e321162f7a068c0af01a21afc6b5826101a205545db90ab0bb61a245e8823b00da108c5b4423b8d1227c44e98a0914622862068c387015e42ac0aa80d107c63fec69d8613065204a46168241148a22dc3448d9d0472205435187f50eee08ec5e38be32286096c52989d2847727e44d589f113e6162434c8e7e8473283c4fb893d14ee29fc15287211c4503461c380af21561a4c0688339105211dc1be82551c4204a409c823d0d12205440082391096296c2c38bdf06ae0864403423991ae419c47040d1815e08e40a084130472050405790ab02aa0e1c0688689102a1a8c3fa877704761a0c340866f170a2f441788be32286096e211806c8477055485580af070e08e4068868919a2103a068d0ab0252055411d860f1f661a042dc8a37082e096c22680c501a245a4443885f11460c9c1d589068917274c5298a08889b3fb44f84239815e42ac0aa83871f961a241af82190472103c209cd9d20e222da207c8150d461fd43bb840f1a16283a207cbe3081e3ffc49e440f97c63ffc152c9f713b63a9c53b42918a3236ea12dc60f0d0218b421885b8823f1afc5e4869d1045) (ReplayFast.packedGroup 6 0x2f12256c42f0b2e3ad21e4cc590b7a311a1b8d0ab1426277c1d589fa848702a43088033006200842178a0301b220a20a1c51321e9036e2568a1101b627e40a1893f14de1a3454081e5015e268c4228e0f0b3238e41d489dd02de44720a1c0db13f2090c2568a1107922a3c4b182fd02862a1c34580af134634fc337916d0d4609fc1d4876918a5090e05789a307922a3c0a18a870d162a0406d89f906e2298412184f30ace2a3486a8e65011e11ac53c8a6f1fa204a45f0456786e2090c53083c9151e050c543868b1502036c4fc89090ace076c411892a8acf118c7324371815e268c0a18a870d160dc219dc58b12a9090e32f814395020f24547877d14c213cc19d80db13f2050c013824304fe159c54687a3044e29e23d1c8170f6611ac4cc8e951f911df619d80db13f2050c0138567095a284448480af1346382435186350f061da444b89dc8677036c4fc81430675090e06d89f90286009c2b380af1346090c2c6821919662fe44ee4243895a02bc4d1877d1422222c121477d81b627e40a180270c22289a121ca610792036c4fc8143004e159c5478a8d150221a41d083a513461a041a08185102e1a8c4ee8a790f661da4600846b1cc620120a1c3c9151e12b454080db13f2284443386030b2a258c17e81431e563dbc231861704862984279864d101a204c3b087ad0f1620141eb8417075216e443483a1043233144d1424382863dbc30b80db13f2219c4b183c9151e12b450880af110209744d1868f0d5e25b438984e516dd050e537827f015e268c34780db13f20a6c2568a1107922a3c433896305fa165434889090efa29840a1880f1b5e185c10c836704861e8a3bec3c9151e036c4fc886712c612b4508898115010dc625686a30ed238243c180db13f22844288889707520dc44ee43c98d7e0f246058a8687931afc3be86010d5602bc4d180db13f21df431383c713ba0cac1e486010c561afc48486790d6a34842fb84db073a19dc666477d81b627e43be8d1d0d7e29bc05789a30d1e242454680270c1a20543fa831719021ffc0668a23149a08645b2477d81b627e435f867d1dfe1786340862707323482288c68f1c1a45b435181df05ea1da48008b6d0161036e2568a11015e268c4e280db13ba0eac1e6c68f04af387c70686a31cea077c49640db938a263405789a3065a1a3c2568a1101b634c43518c8704321e2c3be40db895a284405789a30d1e1a8c3b4877701b6260c70640db937626341e68a8d14c202bc4d1832d095a28445478c8702520ea406d83af087a1ec43478e09101a1a8c3c58d3104320e2c18e8a8109e6236c06580df0a22247c35385e11716077c0478e1307be3e5c26382ff1c820e0412b8d48923f0ea435c86b70ac6185c70983d50c99178605789a3065a321c094843d0f621a9c2f048db879a2a3c5308a8109e626ec4c68a8d015e268c1968c8702520ea406d843d0f6234c410c8909123e1a9c31980e1138e17860d981ad011e05bc7cb8fad0bc209fc46d49c789762a042568a11075e0ea405789a30d1e1a8c3c58d31043226ec4c6838b063a077c70983df0ac60bd417f8e410d7a0e0416184d716c23522319c6a7013a44248cc40db81b603743218d650d790f364c680af134612b450883cd1a6208644e383a91da218cc783823a938f1a3c35187771a6208648b68f2705ea09fc80649bb938e0ea405789a30d1e34c435182190eee2f644dd466d93ce04a4742875f0ec239d43c1866d1e4d279e05490010362077c73b49c7938a271c54086bd0ac612b45088627151e263405789a3065a1a3c69886a3190e08643c58129091e42f453049c78c4e2a3c4e2898d0c2e12b450880af13460cb43478d310d46382464382190f162034094848f14c2150454049c5815e268c196893f1dc229ba4ddc98d0c0e02bc4d1868f095a2fac5084995846e163246dc98d015e268c3478d311c120864406858d0586298417a88da931b02bc4d1898d150e34fc698498d92c626342ed8a8e931b12b454080af13461a3c5088e09101a336c526498383be18a2496c7690c51159e3478982895b159c3608b5b132a12b42318f73150e2a34057858b095a118c2b38a7908d629844c68ebf082e24b24c6ca79134629bc4229176895b2a1c546898d1c6e185c256498d921214a22b3c9830ace21144c6859913b926d634686a293371a3c419456792c626344ee80af13461a3c1958995151a009c4fc90590752159a4cac9090a7d26460ef8cd6931b242419949898d1e420c3398c86930702bc4d1497d81da3c3a37ac5b708650bee490812f13a50a062aa8fbc84371bd4263808501ce233c37f81e904360a0417d8dae92f342b41bb49738c4211ca3a8d15d06651cee1a08c4d06650c4618881fd01c1035e12180d68e2b1a443608ee28c6b0f1c65c8cb30fde060412180d705360a4c01343578d2218d219dc237004d090e21882dd1a0d035e30787af01ae1a5205bc6110b2a219c14b82dd06ae02dc19d422f848608bc01a469f800a01d232ec00500e501660338085098a39a2027c9730c56176c32e869f041625c4010805d009e016402a8fd1053a037c44782710ea2291a32ec26d12e618045c885db12e2008434f89730c02197438a85f70cf23fd234fc9730c02176c4b8805d00aa1cec75984b700aa016400e89790dfa211c7ce869e92e7)) (q (ReplayFast.packedGroup 6 0x17cc2488def11d60ffc6958c7b210e082c4c244718dce3572229c1d51a8e02f405c8d49098208c4071833f0dc61bb43ec87bf1c7910c60cb8ce4867f08c46ae41d581723524260823108621ee43db86e70f4e1bc40ea8d3d01fa040c2c08c4683ab08c405c8d4916320b4416982cd1a82353469c85c3188e12544758d2b041607546a1805d1aba2f0c0808453067e34220eac471008615142a3819303aa3392229c0cd018a100c01a84530b9604722e1c0f91786353405c8d49031211fe7558d42886308c405c8d4901c613fc24a8493188e350c07e8d3d05a610c2001c0b91a92352c260823104de311c07c80fd01f62f0c69e80030a0a11a46a68d47031220e46a140039786342405c8d490462038c0014469846202e46a480e309fe1244234400380c21ee43da86e7001a000c03a44699b9208c405c8d49163214146a690f1105d09be05c8d491a96130411880e300fe14f465b8063038e09ba218c1891a990fa65e18037017235242608231220d09be3f68c8d0f6a151427f8491092a37246a3423187d202e46a480cd04de06242e2853904623fcc6a5810301f204044528d3d188e34241bd86ef06e71f64060426f87d202e46a480e3019a031458c8d4d098610c46a586431a8637142018e4d0b76170c29e8cb700c6071c23f8bc304de34f407e8107188e342403f857d0c4631ec02d811d06e611a40a28d4103260b7c4be46238336391442144698192032c06285cd0c120f42137c0c9019603141378c4700ae173430483d10d7909be05c8d491a9a191c1698d4b038e018c26180e300fe440c23487e11a82188c2ef8a0104de34e223fc0b91a92130c071810301f234f462382d300fe394c23f46438862352c05c8d490986038c22d8bc3020603e40808d3d188e3424323849906f615f469344318a720fa605c8d4901c628ec6a2810301f2040403384bf08aa34f46238d091a8601fc23f86ef0de20b846a682d30df6003421842e1820634f403380b91a9212fc0808d0901f2311c03f847f0dde27ac6a082e107d117ae3228dd685c3040c69e80f9188e014405c8d490202342423f86ef0e8617ac37b87bf097e038c2be81bd0a06191417045eb817235240668491092a351c21bc4051dba123421b8d390bbe16dc8058d2a88ff01441bd83eb892212547f18d4686f723ac1398d2a85c3014407c8c4700fe040468481031a7a02e46a484bf00ce0b846a3840502ca057463d8cb702220dec37986ef0e2227ac1f283ea87d31acc6a5437b86f60fa42db8d2a85c3014407c8c4700fe040468481031a7a02e46a484bf00ce038c06680cb163212541fe82731a56010447582af0dde39443c689eb059a11cc6a08d390bbe190c50085d71e5902e607f8105188e2f0c7a282e11a9a04145e181091a1203fc623810b1a7a139407180cd01961b8c37286e70f1a1bc405c847f0bd631ec32f8d4b0cda06246a186530b8a11747f9864307ee351c2ef8497098e11ca336cbc300c200dc03f90cb110e016c4f580e91a8234e43368d2b11d63b542488193032e37cc8248ce48cdb1bd42db849112e20a9c04b465f978600dc29c90cb00b6194c285849111d6025c69582a7055616dc4b88d38894f06246a243eb9a9607a63598d4081730424684847f094e07a46a380b90b7907a60848d0905c2353423f8f5b094d02e60848d0905c2353423f80e309ca042c69e80ff188e04145e185eb18f61ba439786e50de21b8c03080c901720b441668d411a720fac0f48193032e339408d904687d7042c69e82d1020a2f0c07f8c47162e0bdc1f58f7b1c1e3fb451245eb8dd21cbc37286f10dc6018458b819b07d2233c0f581e9108234ac15382f71a72308c71580b91a8d129e6a286e90e5e1b8c38682e11a9a04145e180610212342407f8c47021634f407185eb098a221c6a3853b196e3bdc0a58ce5021e129c35981931d8a35022f5c6e30f261b9c0748d39088a3cbc7bf83f71a86351c2518edc8b7b14e46a545819aba2f0a2b3c39d1a7112b604b80950556064c8248d3885c3042468482e108ff06f4218c1b91a960f2629d8cb685c30b846a284cd021634f41698105178603fc623803700fe038c730437b886e2954248833f87fe31ea170c10b1a7a0b4c0828bc301fe311c01b807f0212342407185391a96133c0de8e6084632f0c6a48a3b08b637146a141f58c2608c4143908103fa07d433c82410bd50a560d8827f1779090e0c28f5e84473a143af8e75065a1634058827f05ea0e5c3c2816f03be3d9a0e5c3ab0cd9050e0528431096d049613f80d18b1e0342032cb77134d00b64ca802d20023d9c08d8125011202a43488065045e10bc1118ebf21fe0e7c5d4901680cb176c01690011ece046c09280890286341c3d7824f085e00d41498064828702c4170802d1ece400408d81250d22061429091e880cb370406480dd1752050a016c691005a1654032811d024b04942ca8b7922ba08bc14a8034824b10bc23f40658bb6090c05481b1039600b48ae859516f21a44433833f108e405c0928684805b18440f981f9005a2dbc0b18237015206c425a858d0162160423c806506f60604501402d895a00b41e444ad846e24ba1e4d0ab0bb645bc25681f30152124415385670b1a02c4170881904ca175c06d876f07922fc419e8c5e87932fa419e83c88acf02a42db822f1bea) (ReplayFast.packedGroup 6 0x351400a8d46876f02e46a48231018a352c260828b188e0dcc6848101178615a423887dc86f712644ea804286e703146a581bd017235242be80e303d60b860628d4b037a02e46a4857d09820b82145c0b91a9203146a584c101c603ec684857d05150b8639587d90ad10a2e0de85690fc61cc40f5420f9a8e02144f541d580061a0434180cb16320a9c15581d4818b083c06281e98a723512062c0c51a8603e40f48c46841f03146a180b91a922f0c29c87031a89031605c8d49018a130c25f84a71a9907567a58d38818b000c05c8d490192031429c853b1a8a32dc1078bc31216379c0ea420f9a8a08c40718103020234f468481b90ff60b4c17041d59dee406c67240c59a82031406680cb041e34242a68d3d05a207546238101178600dc03f823101c614ec4448cb6841f350411880e30376083c5e181031a7a0b4429c853b1a8a1fec65b420f817203a46a441d58172352407c80fb17863424074c53901d2351202ec65719c9000e001805d1a8a0754623820f051607a46a1433f9cce36020f4c0b91a9212640818d3d046207a46a68d8b0f6e1bc41bd41e980ce02e46a484bf09320cfc0f4436d89fe37346c0433f820234240818d3d00fe27ac377837a8517083c0ea8c470172352402883eb041e040c69e81d5188e02e46a4805d1a8a08c41458d2b11d61bdc3df8d8b05c30b846a6428b800608c458c85350d0a16cc036420f83aa311c05c8d4900ba35140018231019a032c0628bc3041e34242a6828b067e0dcc1b68d4286e702e46a484bf0ac608c407183f91aba00dc37286ed0f221efc2158c3509fd0cfe69e8d2b067e3a34475436d8b6e01b2145c1d51786311c11884710922000c0ea8c470172352424a8d470932350c202828119ca40442a880c5019a032c02e8d45041e34242a68d3d097e019c58c853b0d0a32dc2f781bf11f23532107cbc3017203a46a4420b99ca40e46a341d581723524001805d1a8a03e45e180fb1a1203a629d877f196d017629c8003819a2c64001800f081a3512007c0c90196033405c8d491a9615f4684849f188e04045e18037020e34f4118800f1a8e075427980e91a9a0b4c7f08d490932350c69e82a7055e0aac6958d3900ba0eda0eac00f1a8e032406580cd017235242be8d09093e311c0808bc3020e34f426081d5054e0abc1558d2b1a72308c7d18d4d0bbe0b4c32388ed1e161ef20eac0c90196033405c8d490afa342424f8c4702022f0c11884811011003e05c8d490afa34240838d3d0192032c066849f188e04045e184c104620ff400786f90b9e1bca007c0b91a92125411880cb054e0abc1558d2b1a723e8c2ef847308e21ea2001cd4b000635140078c4703aa3424080801507d2351a00ac101178600dc00a80b91a921304118891301d3041c69e8101178602e46a484c1046203342488499057a350c69c8405091a177c07484710e8d03a615582cd00ce0a2c80582031a56207423880e90386071c6728121196d075600a807f00ce02e46a484c10462038c06681bd03aa003473486fb0f6a017c3a284ff1786124424a84990206351c6a18d3d00a210da0eac01501723524260823103aa2f0c0818d3d05a20b346a08d39041e1ee43db8e670de2082c7bf8d46841702e46a480e3019617cc15e88eb1a56082c7d1882b054e0e742188098857b124424c8edd080a350a107c231017235240718b1909fe124424a84531a8d07560de80b91a92130411880e3019a017c3dc87dd09fe124424a84991a8e350c6bf910e80bf08c4238401580ce02e46a484c10462038c6a680151a7a041c684805f1a8e0ff424a84ff1dae1ee43db81d50f4e25ca02fcd4d002a34f408181071a12019c11880b91a92017c107883706e61ed2107c0151a7a041c68481bd01723524260823101c6033430f88af1a8607543dc87dd09fe15ac2488545221d07561188e670891017e5e18d0900fe02e46a48231001a1b8c6ae401580fe019c05c8d49098208c407180cd16320b4c323850506da1ee43db87b51a121b9c37887ed002a3a84080833f038e35046728bc307d232dc01b8d47024212b424884991a86395c107881c801f000c6a28d4b001e351c07c8bc3017235246a5823103aa017c6a141d5898200f469a405f9a8e0ff407d8d09037a03f469e806701723524260823101c6075469c805f1d71075602b8d4701f202e46a481d5067e0af41dbc5b712e10cfe5e183b71a5507561fe80b91a921304118913c801f03ec68481bd01fa34f403380b91a92130411880e3001e1b8c37686e70f261efc75c833f09fe141469c83f709223b746a6400f81f634240de80fd1a7a019c05c8d49098208c40718b1903aa13fc28284911a9a114c69c82cd1d72003c733833e88a743fc76e400f81fa34f403380e3019a003c1fc86fb1a861d1402b8436867f08c405c8d49098211120eac0fb1a12019c05c8d49098208c43dc87b51cce075443f800c83ab03f469e80cd16320b4c1668d4d1a7217cc0ea90ff0919075607c8bc30172114c6a44003817235246a584c1000607546a3840b067e311c07c80fd178634f416982cd08d2353469c87b91dba1b9c229c4a908fd0cfe6a5800303aa351c05c8d490982114c37986f70dce1efc2348d3d02060cfc5e144539a96000c0ea8d47081603142298bc30206040469e8d0905a60b346a68d391dba))) (q (q (ReplayFast.packedGroup 6 0x31ec01f80750dda1efc25f86e30f261114009811502b632da08ac90b1bce12fc046800f18f600043bf8ef722160f946848ce51a82352c179828107ba0b942488d4d0a0234f201bcfe5188e041c2028d45097e014421a8491001e31ec0b4815d1a1232dc1ff81b9006e1bba083c40509ca003c63d8a3b00a23f940b48435188e34240ae849107fe32dc37981038e22210a014c5391fe610146a58103005201445bd410389b200040818dc90a8a041c2868d48820f003c63d8001098214f465b826109f215f4277805f1a12311c0d38f888207136424884a30952352462380eb098202f402fc07f001e31ec0008111038e1b343d282cb0e1e223437883ff1a1100a65e1800f18f600e467281030922128c2548d4900be311c0758cb7033200a404a41039fe6000478e84331a9242ac2ea86ea820332dc07ec1b9001e31ec0888063033600fc0428001162e210c38787111bce1bc4383872d07fe04cc24884971a86014421a8d7307ee352c10d86ce81d3003c63d84a50132311c37986f100fe039c38880fd19ca03a429e80f881fb3bdc0ae8cb681d3003c63d80e90a7603e64218cb681d33514033800f18f600046a58887037a1bec3d282cb196e074c40f40c5801e3af463d40b989a200042864099801e31ec24884a507fe311a008cf83196d001e0078c7b000200441ea8301188e07bc1538007041e1caa04bc491092a10d402b8c4680d33aac7518838805703946ae802b0dd2352c397806880bf14f451d405d9a9a0b4c69e405b9aba03947a8404f89c6038201bc7930e1a1114009814a805703d401b8d5d0dca1ba4378872f012a40b41258491041500a67c08ef6802b0004248849711a6223c40f8d46801f00546a18b1902c605940ac8d09178632dc076803d0052191402780750dc61bb438687bf10223bdc015811919ca352402d805d032606a432d8c471a7a003c410405da15628bc4c38b7f1265016e094813f02aa42ac5028a410e4624ca027c029002a350c58c804f1e323522015c0e9106e352a014c0151a8605945e1803d02c634240768159196e04a401480750dc61b9438687911b862044009811900da169c8a2842d092214bc28587c91a9220946d086ea805300546a18001009e432c5538d48802b00a46a2816517860054219816302b2342465b877f001a352200ac0291a8a2f0c0158d4902b232dc00a81631a1100565e184ab188e128c6a38015098a0ff407285b509222c5c02d844b1e8a06e437184430e1a1e34408814d08e6045c08c86990b1e18842df405b9786039401b8c26805700a46a281631a121dfc0ac8cb68053016c20184351d620174015802922de175488b405d80ba016c75885b11632047202ec05b1d62100c01a87af00ba339458c816502b2058c5e18cb71a12045402f820d232d017e37480ed1d3634aa02ec05b1d62022408d87af080610d4307805d0352175c7b0405d80b63ac420184350c1e02bc38c404f88b605945e1401587fa131489e8d5c801f0a9c15582af1a72013c695400d8bb6142a001cf190a1500060008c4701f22f0c03080fd1a7a03146a580151a1206f405c8d490afa003c26080030462038c064805d1a7200341538e9d06021b8c37486ed1a821cbc3df839b03de20dc67282f91d41017603081bd09823ae43738e9c801b000462380f91786018407e8d3d018a352c00a8d09037a02e46a4857d0982000c340868301c6032c58c8213053a3d2c1cc8ce51a8202041ea8e42800303146a580151a1202e46a4857d098208c4071807f00be13fc3db87b50f761bc4397805d03da02540008041006e00346958bc304d634f417b809880bb025c63d80151a12003c0648193032e017202fc0b91a92126402f8d42812f02e46a480c51a960054684857d098208c4071803f03360dec6a1805f13aa025202fc00f017235240668491092a443c6a34015818a352c00180cd0192032c24f8107188e34f400a8c7b00be1c7404b82a70556075469c8ce50386084c14e819902263c0204bc05f0de6032406580cd093e311c0808bc3006e003c05c8d4901c63dac37c80971a86351c248910e80bf032406580cd093e311c080805f1785005600780c51a96069467281c30006005410680c90196033424f8c4700fe04045e18037020e34f405c8d49018a352c26082311aba28fc37282d105a60b343788d411a9a34e45008399053a17cc15386f91a8d005606480cb019a127c623807f02022f0c01b81071a7a02e46a480c51a96130411880e31a56357451f82af0dca0b4c16686f11a9a34e437c8097057a351a007c0c500061a0c2a2855b001e064c05c8d49018a352c26080030192048c769818b1a820e7c0e48d39002a311c07c80fd01f62f0c69e8d091b1a15f41ea872f14650056001800f03263b4c6a081230192062c1cf8d39018a352c0e480b91a92130407180151a7a040c5e1806100be46f200ac003001e064c09180c903160e7c69c80831da6350416d80c51a96072405c8d4901c600545e181011a1215f417083d503dd005605c8d49018a352c2608231006e4752007c0c504620a2c62383731a1204045e18015001e3514137853d196e0fa482783b719c90fa6238871c876f041c69e8101178608c40ea882084df03140078d451a96071c05ec53d196d00561b98d0902020a2c62380c51a960edc05e826f07d2) (ReplayFast.packedGroup 6 0x80c1448d38808700340158c47002a350c0038d490afa03d40098d47098e06f40218cb7009601a40c48d4d05a60b6469e8d39008e030c32281930a062ff40f54069801a3514034815d147501a60098d4707fa399c00687c31a91012e006802b188e00546a18057010e001c6a4857d01ea06f42b180131a8e003c63d80010e5a1ee40f581ef1bae064c0ca82f90156339469e82bb057e04845d2840f042e1562021c00d0056311c00a8d43000e35242be80f5037a2c5c0218d3d00961c4439681eb03de064c06182db0489012e007884318f5011e165800d0056311c00a8d4300ae000458c82df05b2350469c904b057612bc1f383268087003c63d8007001a35242be80f50026351c26380430a06040c3dc4043801e31ec0888007001a35242be80f5037a0be40f7872d0e220f9200ac00d0056311c0038d490afa03d40098d47098e06f4042800f18f6124c0348bc3002a11546a2815d04f209cc65b8d3d00c604440d18d4d00521b3438b82cb0f7e17ac1714015882e03d427f87bb0e5e07ac0c986d4801b00346a180070026351c0078c7b002a311c24b83ff0de61bc438880750052351200ac043001a001c0de80131a8e003c63d80471a8a03cc02c80990e22005486540478086004c6a3800d1a860fec0078c7b008e001c26381bd010a0004269853d005232dc3878de700c604443d386ff0d9e0dac0768d3d1786012c18785128133010c00381bd0026351c07985cf00b101d602180131a8e001c26381bd010a019c07986fa808702cc0078c7b001a350c02380131a8e026465b8075178614f46a290cb008501d604c8cb700ea000416882cd05a6350469c8d4d01163b9a04cc0bb0596004c6a3800d1a860fec0078c7b008e001c26381bd010a04444218f1f0e1e1e9c04c8bc301fa311c0258d3d00ba02e2025c04b0406004c6a3826b1a56081c69c82bb20960a7c24885df08e502e600082d3039a353204ccde70dd2031202ec6610ca60172006c00f18f6026465b88431bce1ba40068ebd1785003600680998026351c00384c7037a02140078c7b02ba2f0c01c80ed013233940e980b90a8a0644730808900020b2c07084d71a9a0b7c16c85671a8102e629e8d4502ba2f0c04c8ce503a60224076800f18f600e40098d47000e131c0de808500023af473086e305961e340708bff09ae12446a6850b05a6198469e40999786003c63d80131a8e26cc003401f82ba2f0a006c0131a8e040462384ab001a10ca00ac15d01f1001e6a580131a8e02140078c7b0a72351403384c5002a016c6a4802b14761154623801f1a8609e4139815d1a7a34ac65b8111000e350432c8d4d05a60daa003c0f50026351c042800709ee20d44f5875480b7352c01bc0011632135489a4015802a352a015c00f18f6066c01b401f83720f2200ac5391a8a004c6a3800f18f614ec7bf8115196d004e009802b0b79004e00f8c47002a34240078c7b033600dc0098d43008e02e424880e91786432c02d402b802a342400f8c47001e31ec0cd803709a20004014870f0de20264286401f805612946a480151a12041c6a5801f1a8a00a438b87e30181041e0f4801f802a342401584a51a9212440078c7b0026350c58b811919ca020408981b7032a046c0918117020e023400082cb01c207746a082df05b60b446a68d3d0be60aec00f829e8247003c00a81190359046e22a84bf07f2019c07a80470fda39a472387050f1e399c099842b05aa087489d4119822e041c01584a51a92004c6a18455097e005468480f5011a00040eb80e1059614ec65b81b90ff5045e01584a51a92004c6a18455097e005468480f50922352c2be836c820f00ac2528d490026350c22a84bf002a342407a8491001e31ec26d84791a96041c0de857d03d613fc0c981950f6a33942658ba5196d00ae05c8d49002a34240098d43001e31ec01585390a76351465b84bf08aa3cbc08acde9108500ae00a8d090172352407a80131a86352c0de857d020e07ac0c9865517863aac01586e2820f00ac3954015802a311c08384d1094a3a62083cd490026350c01586e31d5602fe0b48bc28057004c6a187930e1a36046a285390052352a00ac169011e01fc0078c7b00022f0c07280150332339401584d9081614e429e888d1a9632dc1658111038e1b34267845d1a9900ae5e180131a86003c63d8d4521961a7c37187930e1a3cbc05f88870f4a0f2200acbc301ca003c63d80131a86011c01b802b2196005402d402b806e003c63d80131a86011c64f85390922352c015809480273f940098c4681e703b40798bc300eb09e469e40439d8201d201bcd4901d6003c63d803f006e2f0c0218d47204a40b2021c013008500de0218d49001e31ec0b48d0902ba32dc01b80eb007e0452021cd491a86231c5e18043020e3512021c043067e1bca08ac49510863e0404a410781d6003c63d803f0a72352c014870f0de2010c04a8d430922014478840378026351a015c6f30e2200a60078c7b0a7a0042009c405001e31ec00980290a7214f46a58cb7038e1e943878de70de21ba46ae8bc300a205a468486d707fd004e0098d49094602e2009c013006e2f0a009c0eb020e351425f800f18f600fc20280750dc61bb43c987bf088a004c08a8cb70a76352c01581171a1100ae0078c7b033615f40154117880a351408380eb001e)) (q (ReplayFast.packedGroup 6 0x27fc2bd818d189605da135ca710d8202bc4cb89f1065a01e436c808314d904ce0578a73132e09bc4f88133044229b40578997065a2dcc70f8e750b2a180c26f8a2f0c2e09aa137c0af14e6001c5b98b9f077e158c7a0861703ae13dc51741ef8b123ffc0f787f913a61da41c08e830c3627c2135d0c1000d069e0d388bc84c719e4348914a80ff01fc78f426180fe463212fc07f1e1d092e03f8c72849301fc380424780fe27aa11fc07f1cc108f603f8e46846301fc720421d80fe0daa10dc07f1ae1085e03f86ce842701fc37d420f80fe1b2a106c07f1c69082e03f8e30840701fc41d41f589e6075a061c4f312da20540db86170e9e086406141139066044c0db41ef844230aa0f6ca7522e2282a0f5c32d047907a60488b9a83ab1f9c40681d50b05075e7048e13101a07560ef864d05ea0fba0e9c0110eda123a0e8c73f1c1107361318d948393072415682af1649072658082ab1605070e2e285dc831f135419c4177831e063400e8176837f0cb434788331c022f6c0dbc4f305ba105c73282a5211d06962ec80da83471a3c351872911c61cdc5cc4199a1a6020a0cbcee10cea2dfa0cac3a920fa42f41ea85631a1a1932042c1290021020e2eb80da8103263c48e8091128901fe855807f0d1e065a03fcfaf032a228403f884f1f2a23c203fc0af10e601fc46f868f1b7202040428f8d11a901fe03f888501061fbc4494083815e0664439407f832e23c403f885d0d1e021404181a5121e2b7447e802d119220543d88fa5034506960cc88930656219c12188fd11be2e9c18e86992186146446a407f832a2284347807f010620cc40a8e010e9e300c7da88fd0347176c48a41a19f820a5c1a483a5079601720cac19511be23540d08081003106860428081032a237c46a8f8d0fae1ddc2b18b9f015e224c44c8872833302040418fac832f02bc4394195810201fc05788f110e60d6c44988990eea1c9c0ca884f034223520cac0af10e60d6c44988990ee620043d8874f00fe020c0ca88fd10c63e3c42e890f03ea15dc4648fa51229065636080af0d22179c355414b8c92343c2bf40a58c0a12c425c80a50295062e27283230b81017e02f80b282c324d450381e514b9007e7bb801f02c105e63608b9f077e15cc2bd857919da27fc18488ab03fe0fba0bbc7130bda0e920acc0350b9a427a0a6c83d1d7e02c426886611d6d052e0468720827f08dc2874133932e34c44f8411982321e5c173863d1155049656b86aa809f074402740ad886610e402b83e0815702ac76d80ac824702bc0744121935a227a08dc4f30d1a3fbc12286db123d00de0c2803682330334069863b05cd045e0c0825d1de22f3c30287130d5e17e205ec607017a205208ace8710b5044e7008bee820f176c03641038d1e45b469886a305ea08643bb8bd9058504063e5909a81fb254c20f8e1481f33d1c30540f3821235ca076c381068503a685589a6801718e400540c5825e14640b8896b02ee3f12061cf6f04fe3652060c85f01b502fe50282fd12ad02f636d87b10fea437c210858707c502ee09283a0817300b425940b3a156267a053c68f047d02663478816812f154c5d840798582358c4c5407596ba02bc50a8c97134d01be44d848f082e04a47ec4069a15627d2031c94d1796254202fc59913b10176120869a8087010c4a6405b8eae067a02cc12f17c1012e0578986808f165c2dc4043916e276a01cc2c9201e029c1498034806f34dc1d3402b9016275a014c1e71e361612010c237016d007e14783bd074900563458dba8027146427e401181520a542c6400f80660084123400d8c0e26f2003d0ab14d5000e36088e6800300345e180030026351c042800f18f600040038d430022352c263801508b6352429e84d3196e144c08881c700ba198436680ef1a7900560088d4b001e31ec0068bc30072000c03c8028802314e40014007801e31ec0068bc30072000c0038d4901e214e46a584090051001e00180011e3a000c24880bd0002000c0038c4709a6004c6a381891a9a132402d800d178603940078c7b0072071c02f87a519ca1c3c0cc911e800f12ac78e4003800e34240ad800d196e35140098d47001e31ec5e18039000600447bf4003801e31ec5e18039000632dc08880131a8e35141fe84c500ce001c68480851476097c6a680371a96071c1f28f1f0e1e1c5c10187a70f3a11cc22585df2192188436680ef01ca34f462382bb19b100463cc879d1bce1bb403787a4801b001c0b48d08800732dc0068d4909222c64001400d8922004c6a380071a12000424a8493188e350c02b8c8f20ba09240c98ce5001a03c405f400d837e003c63d81111a8a001c68480131a8e003438787110e3601640bc82cb0a8e352c0e8849f09c6353416982d91a7a0aec69c400d837e003c3d28c7a800f003c63d8001000e06f40068d49005603d42be8c47002a350c00f84911f12064c0f5872d0e22010c0348010808700346a480151a86007c0098d470806025a00fc04300c6018400f8cb68087001c0068d490afa03d40098d47098e06f4042800f18f6010c73486fb1e1e1d140c9819519ca011c034804a808f003400a8d431a9203d40098d47000e131c0de8085001e31ec2018047009744c465b4047800200340158c47002a350c02b80ab054e021c0908ba51ee200d43e8838b073a) (q (ReplayFast.packedGroup 6 0x2ca48858ae282ab44dc4758ac082a3042477485130217134c331406182c604a403680610b9202d4190406180da00440b38a4900c2115c59c406180da0184596810b16910186036806116522bd459a8ae3099a0b7c101406180c24244371810b16862be45a784cd048d042e34886930866228c25581450326424437286f100763b545648e91157903c60368b2d168a2bf46978acc81af033c007806d02be292406b40e5819e003c036869116062c1c168801101ca2c2c22b8b090866128c2558b0d157e13140788ae102b604ac0dd8af281e301b458182d1038a04aa072c06d160603bc2e48aff0a7a194457040d78d4a1ada069c06d01de039456240cf8d22177201ec03d155a012454f40b580da059c0af8a9715aa2b4c56c884915a1003e13880cf166e2aa434886930dea319424880b5001e0a9c19e40cf819e034c35285390d69034e34886791e6d033e05f8aa91672115c00840bf8d22070a05acb3709562b1a01ec03d00762c22036c15504ca09e4036830d01ae004406780d301ba114405a8277017d033e036831f01ae004413c819500da0e2476680cf167901b606b85d901ae1a940368a1b0d2e0994078810b016a3d9474540f184ee2cf406b801104f2099413b80cf84da16ec5548001160a03c422c8e9b16721b8c2e28e4b22362d02036c06d0d4a035c0aa80cf033207740e7827704f200443488ecd02a205b43318b3d089e2aa422d8a55166d06661f888d080db0c1c18a86a50d7222ac136806c832b176406b415581ae19f412c841a816b19e405a85d281af1a442ee827904ee1a443548aa90cc22cf4008845b08b22cdc59c84330412436425a407f80fe004205fcaa9012f2cf403fc459167101b6354850f1435012e09481d2804b06e403f4011a156012c03680251442041c48d8011140a1a3c05f8611102a205c36d87eb012e27b40818a410dd6065204bc68f020e246c04b8933102a200405f802510ce293c06b8097044e24ca06bcb95033102fe4ab8025002228141a6810704de246a012c1071236025c4998011140a1a3c45d815513da1a8c3c5875300da00b44ab80bf206e07c41d481df004a04a42cc88e31382086431a4025836606b4899808f03023ed415b827f0432009406b415580da175c06d81d5149e34c410c815483ab025c499806d005a255c347810712360a0c068415580220e2c0aa88b300da183c34888bb0b2a0b7442a8a2f0d0a145c14041558022041c48d8097126601b4016895722d6281204bc097065a055204bc1071236064c4f6806d03aa2704163895719720f1c65985a5149e025c13f8a2f025e262204bc6910c2e186435e80db0b26025a163c011140a041c48d868f083a29020eac32b02ab3b84517401182aa261c0088933145e04bc0ea866913d907560aa89870e7616644e0401180da041c48d8a4102aa261c3478011058e293a008c01113da2904083891b0bbe009c01686eb05b60b543e786c1077e1ae435b85630c2e075216dc01106b627b216ac5df002227b451c8b950f8e14645174011820e246c0aa89870022255c03682d5149e020e347881510021b6404142d582aa261c03681071236290434782c78ea227040898715144100460aa8987065a041c48d8a410d1e1a8c6438d31058e1ddc0948219149e00445218a210dd6023c0db823321a90b1e0aa8987020e246c3478815100201b4160c5d70e7221dc06d42bfa15629b211ac08b011a3d3a06cc09f01b206ba0d0c3471ed9045e30281810112045c14d839f051600d202ec2970c0e021c1638749062a08d402e892b011a068202ec2970c0e021c16382350e920c54044805c810f021c04e80a3034201760c0817d00b90af60598f2700d10aee302863b0a490aae185860d1ab21ffa152cee112810a862c4858f15110a066988ba30f8900ae01589de809f0efc14081ff03f60efc67686c1173e1adc4ff804e83ef07fc0fb90ab015e046434e887511fe41cc3cd429d93ee08844bb41f7a2ba07dc0ff82e6852b044410e42938c06332a0fec1fd1bf6027c87940ad98ca02b2145c40715750a1636086b70a561b22140c6c11f4d0836102820c84df0bf43228b730dd63fa2135c16f1c7107be8558a08834b0ea4314418d82de32fa099c18d02662824057899716e60a9c0d2802713e228c470488151a6219a43c1874f044204a453685db14e63ed41c181f0834b06940578b731c1220341d4862714e6001c0998a0919b628ba0d2c133141202bc5b98d03015e265c2ec85db01b614dc536418d8266001c504893703ca063453881a507b21e243f581ef14e61afc31586b50ac6160c272877a83df02bc0998a0916e640da0d2c1331412001c49b80af16e60ea4313841d14e506360998a09000e0794057899716e6382420e8e0d0f0629cc1d483df1da21dac30b80db10be0aa42ed81ef14d904ce15388d7026605cc0658325031a0df431585070c02170452b82850bb228bc15084e50d22036c23188f714d9063609982a714e205dc4f88a31031a1dc43b987f310020694538826b075202bc4cb832d11ae05cc360858f0d8a17a430b89050a56176c5178a571d5e0932135cf410ed6185c64180da831b02bc4cb832d11ae05cc06480cb21d61b044c590d707523e9c1888a4a826702bc5b982a714e6387c73a87fd026609ac0bbc6c1173e20fc1df835b004e) (ReplayFast.packedGroup 6 0x11840d9879f0fe21d848a18ed10a5a268407189a8806300241b38031006601b433e86870d52129423e82c903662274151807312be24645c78950805f0024017800480a314e4000c001000a004427280710d0e198c21f845e807b1aa403682c9008200f4563404180da2c9a01ec00900da00f41699139164500f6157804100221a443498737184212448558275010222fc02c40018012001403686910d4a1aa433285dd04f609a413985bb001201b45828b4115ca2cfc59e8b2700020b4c26781c701ee0832017c26904c50026004802584f60012011c6912241002600286910d5200440048b3d00462ce40c485c5166e3fcc29c84b102d22cfc0ab857d15ed008e59e8011000a019c0ae8ae50046115459b4023800a1a4435286a900a210e41fb816504e609a40b48125160a000457b8045040a04440124009820a094a002c0051552001404b8023156200440178aad08aa2ad429d8a9b0012194c55b84cd00da2a94169816b02ce2a7414a8a96805f001404b802f0a762a6a017c691086600140118ab100ce01b455280090d4a1aa401784ab00ae10ec3328ab5087201ec8928061153e2acc25e806d154a025c0048645007a015455184470d661d741248aaa80ab00cc00482ed0c560a7a01ec0970012191403686a9054e2734161820b036a005a017c0050d2210cc248806d154a00243228a93005e2adc1698737224a2a7a017ca930d2210cc248806d154a002432286a90ca612d42028c65015a2a7c39b82cf059a2a8405a8aa2804714e404b4005812e14e400880970ac61a44002802308b622fc28a8156804700443488433012e0024036810916562d24079865315f22d3c29d82d3099a2b9c10e8b370222059c56d40058022025c004864500da1244002802308b6115c5a98b2d0ca62d5c29d82d315d200bc5858737159a12945a88b39099205ac1018afc805f115c1388b388047004404b800900da04245958b4901de194c5a7853b05a613345738e9315de2b9c0368b2b0012194c5a782d30922025c3228023007a2c2418282030e6e0f4c57c81a71595008e573806d165600243298b4f05a603bc284809709aa1914349802f1596015401182a701520c0c5af875915b61b9c1b1402380aa008c88081a919ed00be0368b2b169e0b4c24886910cfa1a943548693011e0cf409584b7054e07142aa802f168614b45df4005892201b43488693000a2cb403f84ab159a0cf415382af0e662c2a03fc06d165a03bc34886a90036025c00486a50cca2d4c29d8ae900fe12d45a884bd017e2c74328821b168a06e41ee80fb15f902fe1338b3880ff2d4c004806d0d4a1aa43328011012e1a44202843b00fe29546328acd02d62b7c05f8afd021a0f740cd80f0800b004422c80970a760014576801108b201b400486a50d52199404b806d2282035c58f86510d662d1a002c4ab01a6128c0048509012e135434886a90036228c29d867d0d4a1a4c32982851da2241429688ab05de0ba41658d5b019e22f40a284c5000a197411f86e3194e328c3c99054819f01b45978b5915d62bc416984cd1d25025e00480970ca6437204bc0971552025c067815f1535025e03680090d4a1aa433280cf021614f40af809682172bb433180110312116c573410996922d2c22c8aac819f1aa403680090bb2051c3318ff30d4a19940c484b10d22033c072d0ab0465018616780611541033e03680090d4a1aa433281470cc606245a58aad16562d3426081c704362c6c1338b3680f701b48a080f7154900260048010801f42ac8a3400980f6033c00786910d0e039455a8aa102122ab40858a9f0bba08142dd912d00121d04549879d21b210ec5588ab3097e0522085c0e5224904260729125001e039455a845515621a442ee85c5156e130c2dd807b01ee033c550806d04fa2a7c29e8231153606e40b58a9c81cb01ec067800f00da1a448a08109163e17742dd8b3d04e20394587410980f6033c348845b08b2042458d8b1d086643643ad818909222b0457f8b2305a6191c39b410988b2116c0848271166e1d6c59c410980f60b3c22d800f0d22177408480bf161243640c485390a7a2afc5898b1115c2130c0e3812a821316ec036914101cb0ae489b407b819e003c036869116622a9458a914100f61b8c725801108b611645958b2d0eb606242ee8b0322724052071c691223229b203dc07b00da3aac595869108b22cb420190d914aa197206bc2671679033e0678061001e17241338096817f453c5874097812e004205ac5f3080101ce03681c9158a2afc1548ac2807704242d6400f8076158c35286b5001e01b4348867b0bba02fc1788a48807700ec05a8073001e139406b90ab01c61acc29c853b01ca099c13140e58d0e1a4c0b68e2b0252017a071c01100da1a44352868716221ad459985dd017e171c2dd8b551642115c0048b4d22422b3a06bc00f00da45341c0827c816b01cc0078a9d0d2217742dd8a9f00da2a9405a8a9b0372018413e8aa102ce44dc54b897f0e7902d603686a502be14ec52486b4807700ec039c15b02a100ee01d800f153e2aac0368aa5019e16ec3438a9d03760184550800904962a4c25d80ff0a2501861338aa88077039406785bb001e035c03081510a1612440b68267016a00ec2898dd3021500ee01d806d01c603fc03986e30dca1c3472586f102aa))))) (q (q (q (ReplayFast.packedGroup 6 0xf4c08e806702431b041c481e112f21e1c1e283c304820f4208ec8ff066500664b08193141e047442c8bc113421a8c1968d310eee0e0400c83910489006600c8a6c823b283c4ed80af17822684035ce090d4634c43c1877700d5033e53686890521019e0338a0e81830ea443d40678d8201c460286148033283c1d589db075224f44b080af134226d4334878b0eee04a403386bf151629fc0f881df0031019e4b080af14be26d43c58a0f075e0eb41d4838b178223ec35b861701822a2c0f8896d00ce13d4273825e818302bc5e086270ed62a245ba80c080cf0bf408d405992c202bc4d08a8b14da1a2447f80cf127a035c4fb832d20b6387c41987831cea3804742834f02520474507903703e201ac1d481df13b60e0400cca8b12c2283c17e80af1342035c4fb843d0e9e019c0d981ad0012023c0b781910566006470c8b750ac6016208ec1fb0712209c31440cf815e26845368689032604bc08e8141019e1b044fb9177087a387c00488011cea202c2b98a8916ea179208eca6d015e268409786890d461ca40ce816f022f45dc077c74b0011035e0028026819f02bc4d0873b13b61b0405f893d232229b2043c61713a1019e3a582a7015e0e2c4d08bc111fe05bc0c190d71f222a2413f808114be1aec2e88a5a800b01744b080af178200143608b9f077e29fc1be86b7019e158c545861703ea297a002c227001202bc4d08bc1000a2a2c2f084411df60154300862b01de3ef44ed85d914da387c2fb80db0a32161c3694005815e283c4d08bc100ce32e44ed8e090d4640dc2cc87830ea60ea409481f1074a077c13f80050355019e50780af14fe26845e088ff02de019c52f84f31c1220cc3518783101a38043a9808113ee021c13f8297073a0e7c4b080ef03e23ed431681df011e04f40d94087815e26845e08cb313b6300410c808712c240dc4b683a9123e185c1d086a71479021e043856c810338244068e1f1cea205c3d984f30bbe34c47d686691dde011416b891f0d4e1cd413f82ad12da127430b8e5e80cf019c50780af14fe26845e088331c121a8c700880d0eee02044fb808500622582040c0af178238243c188ff030202044b081f1206e077c1d486bb0c5a2f3c14c852301ae0972040c0af1342029c040411180960864741875f0ece1f343e4801280b31af430b8a0f015e29fc03389a1178220cc7048e010f0620342a08a5f0222016444b80818b4a276a02cc6bd11fe05f4120809f03021ae43538617015e2f045078961010207c44b68681068e0e7c0ef84e50bfa01640524111815e29fc033861717822684704880d0a82297c3518777106638044fb8191010a150c534845c80cf283c0578a7f13422f0449e8141083a25845368067020315cc290826b0ab5019e49e80af134229b4097800900ce169408089da821f42ac53940859d063a1410c808480030004145410d8002045a085c001082504260008860820f000411c40fb80022ee207bc00121fd03ce00089b681e3000427040ef80020f02071c001050d035e0008f4a81a700046ff40cf80023bc205fc001182d02f60009180816b00042ab40ad800240c2055c0011e51025e000811c81030004429407f800225ba03ec00110d501ee000840680e700046f5407180021aaa036c0010d09019e49e8141134239c44fb40619456004202bc1af072a0b1200dc6f104250026855801b0022019c0048a7714fa015c52c842100c21a2c64280bd14f5019e10c80610c1a0c5c164808f00ae29640048a7708421a2c6b68a748037006c4eb80af1892267200dc0af133a34c44f980610036002453b805714b21c245334061815e267402b8a59001229dc4ae8221188a19cc22681d88037169453d4009815e1cfc004861100ae296400d8a7b0b2a32c42ed8011082e23d453e401b803600242eb80db046e267439f86110c32217c13f82c305ea2742004c0af133a257400489f30bb629f402b8a5914ea020c0df8a7a801304ec004802712ba176c53e8a0b015e015c52c873f018629d202cd0fd0365012e025822280af0f3c53a805514fa13dc53380af0e7e002460c8a77005a1c544ae8a0b206e25b44f28e2a80ab000479e405189e20042020c22b002100be2118010801300240288041005e176c85580af133a24e4004873f005e191453b883303da383c70282d114ce04bc48181a280a342ac5054041a15629d201ec3a1074a0ca40b7805b069d00c666d8010805f42ac53e90ab14ea42ac01780af03a200c2019c6170c9900c63f383cf09ee396449c402f8012282a012c0011b510026855802506fe0022012c009004a29f41dd802514fa27cc01785db14ed00be4ae80af1d862672012c3cf001221b430b80af0e7e430453a4009801242ac49c89d72322299a011c6df020d006e2ed8a7c801302bc855899c800b023c7da400180020574002400180a200042b18009000a01b433e86a50d5200bc322866504e613540b28f75004a05a4134807d0dba17647148023003612940d9803d1609006e3488439008200bc00286a90036002403686a50cca041413986790bee00c40d6814d031e009c1658121021e2d045728b3b1c9e2bda018c0090d5212dc03686a50cca001408280ab1da20bac4554023800a002403686a50d52199408284e5002201c434886790cfa1a4c33d90ab01b600c420a84170046) (ReplayFast.packedGroup 6 0x42ac09c41d5a1561baa0e9d0ab146107468558d04839f42ac5ae41c9a1560d920e3d0ab2325071685588ca838742ac43a41b9a15621c20dad0ab110506a6855884c834f42ac42841a3a15623ca0d0d0ab11ad06768558916833742ac4f14199a15628320cad0ab142906468558a56831f42ac4e5418da15625620c5d0ab131d06268558a0682fb42ac532417ba15629720bbd0ab118905ce855893482db42ac49d416ba156250a0b4d0ab1231059e855897a82cb42ac4bb4163a15625d20afd0ab132d057685589b082b742ac4e94157a156256a0aad0ab12cd0546855895e829b42ac4a84149a1562a120a3d0ab13b1051685589ee828342ac4a7412ba15627f2092d0ab1355047e85589f0823b42ac44a411ba1562242088d0ab1299040685589e081ff42ac49340fda156248a07dd0ab128903e6855891c81af42ac49040d3a15624da067c8331c3e380473a8084803342ac0678a13003227ec0bb90ab019e284c3608b5b01a500668558019015e2694538832d0549033e85580af134a033c06b83c706820e8c0b7801912822a0c0f28e3914e1035e85580af134a00644a0868f13be2df453840cfa1562a0c85589fb015e269400c894103ca29c472a8725006330540044019a15603e450980af134a035c067837114e200c400c800481f342ac54180f914c61b0405789a5180a2a44279905b101a00ce1ed897905ea00cc5d640f9a1561b0406b89fb015e269438a802512ca00141108e831c0202bc4cd89a481af42ac06b80f9017e298c5418a9109e602bc4d2868f01f6284c1df8b9f0d6e158c30b81d681f742ac07c80af134a1a3c1138009150620543d88e09101a20cc7008e1f01ae009c0698a710a32184405f8a63152213cc48682b1123e277c84d8c011c1a046c09681310432078c0f382f505f20b242eb808f01b63e5c369859108c903e685580d7017e298c11380090bb600144c98a7081af42ac5418027015e269434789110d7e1b0454880d3142600c401689df14c60cac2798c87188a04a410c89910366190404780a321aa1ebc73640d3a1560014855801914e100c601880090562035a018d0ab015e269434787ef150627ec06983a901f225942ed8a911c12203401840f9a1562a0c05789a50d1e00b42ed8a63152213cc704880d0ae63a1c35e40d78bb642ac2a280d7005a298c15389fb01a60eb454185a7015e2694196868f152231143348045025203e439a8fac81f3205c3d9816f036206b404781df1f2e151c7a940d7a15627ec06983a9015e269434789650bb62a443348e0902521e0c0f881df070206b40c8837504d205b2069c38b015e2694067d0ab079a27ea023c60f085e011a065c573001103265b58008814b251c05240b580da33740ed8d8f03b60a5c05a40ad8aba0022055cb61070203b4403409188c602062ac800880cf0be47914057841e1d1a00fc70b042d006660c80108027107c00840058026297c53f801f015e26845078a6d000a24f409780fd00210016536801314be29fc00c800900ae27dc002809080af007c0098a5f00ae29b405789a1141e00640048a8b178229fc40b87b30a3213cc3348129023a02040b789910359015e5368057127a00640048a7f0026297c0338091951201f6213801080cf015c49e8019001229b453f801314be11042b1894b0021015e53680f3015e26840098a5f14fe007c5078961191207a2009c01314da007c00c8141127a02bc08089a0802702bc5e0800900ae019c06b88331c3e38143e68013057d019e49e80af1342065c53640598c4a32b202bc009003e02bc4d089f700ae24f40a08e5514d9015e4fb8009003e02bc4d08a0f00ae0444536405794fe016402b8009003e29fc47f8a6d0a32189c22081dd0ac6019c7a4846309b6062c48040678c4e02b46fb80ed023d015e4fb801f14fe02bc4d08a0f17822a24025896100b21afc0f585d90542036a00fca7f00ce007c02b805880cf04ec4fb801f12c2015c54583d3015e26845e08a5f00fa2a24033893d012229fc7df828d08c609340b7905e80fb23fc29f401f803e013e02788a8803f29fc05789a113ee0cb403e8019003e24f203ec9f700fa24f405789a1178220cc7008e8914d901f60048057151602bc4d086c1178223fc0128a5f09e6205c21e87b30faa200434e8a89068a093406d849d011e0fc453680cf198e158c0b7879703fe06ba02bc07d00ae32ac07c837d01f501f618d860d11fe015c2e081f711863ea435080ff04e205ea02bca8907a6177c47f90eb02e6032c0648057015627dc03e81fd00ce0aac724823a815720c40bb827104a901f605789a1127a177c02b800902e20a34055896080af23fc0b980c921d602bc00c85210ae60d6c1c7862f01a6417c0859052803f3b84536401980ae233400f8a0f015e26845e088ff044e15cc3a58f7313ee05bc00c82571a623eb41d4821904fe3e9c35e900f09ba234202bc01f141e02bc4d08bc1044e15cc53f89f704ae0ea45c6805900973ab4025401f80ae01f453f801f00b1015e00f88ff003227dc0c280270a4e06840fd87e900a600d200fc0e3015e26845e08a5f0a42015c4fb818511d23544121801f0fc9015e0fd8a7f01562a2c21e8e1f0f6239d4189838907da21e41d48eef00ae05bc047848b0abd047652f854515120934669818d0939006600c838b11fe)) (q (ReplayFast.packedGroup 6 0x2c01185dc803b02bc5b98009003e36ec2b188170faa153c0b7800f1f3a022c01380c90d0217342fb863b003903260578b730012007c6dd8563102e1f542a7816f001e2e7c7048783102a1b6c70f800b01b60ac4013802307460ea403886af10b617dc002858700a6025c0ae86d302cd025e00280db014a031c04b80430da603ea052c10101d2076c62440979cd615f46cd405382a214dc059404d82aa0724847403b9c3e036c01180af000a085c3188111008604045da815c803b19dc029400f973e0ac40058d970012009c14d8f9d0116008c36385f50d7a0f2c1cc80f70076035400786fd003900ee23d80e1013e19dc0d7401d81aa033410d800f009a21f413e400f9bc2025c67e400b815e2dcc004802721623a94231808d003e36ec2b1800b11620e6407b400b8012023400f80af004e008c2eb8b73102a1fd440b87b31d4a118c79890b10192002c14d86370b3600742e6800f0c5a01b429681f91b49007e28c801e803b007400588170faa36ec2a7856302de22c4029803b01490326002846303aa03940ff85ae81870574061818e809307547f4401581b61a6401180af01d20bf40dc80051782430c7aa80c7002a32544078337066a0fec02484c903ce078c30f823c803f04cc0ab40098192007c004833b00090326004801f00460174046c18501dd0176002805d03220394631407b884a399202ec68b10661fcc02e813921d1017634588170f9211ac02e8795026a043a02ec68b089a399200fc05d003100263088073015e000c0168867001202340648237003e0d045e98cb3175e347413f813f01b639f431f807b1cf218ca09fc6170d1e217c00c401f90ce02bc2ed80190006002411b808d005a1a3c0c985d701b6163c09f846f08d605f40bb818f0c320cac6248db70b32420c10385190a3e011400f413f8bae036c016813f02fa215c869413f8bae036c308868f1fee21bc3fe827f21320b0c17a822e81a3142c0ea82011b0d0326308813e811b07d42ed8563015e000c347886700320234235809d043a434a04ed027021d023643380190bb600b40be861901a10026057800310ce0064016818516b6002411482270d6233b41d283a304fe0a3c34183290d02038411a809d08c640440d885d7049e04a406d821906a6163c5ee4009830a08fc0648009011a19fc2088158845f1a3c30b8619193a0652068c02d015e000c34785db0c2205f42eb823701b6034440a827f0db6433c16141598c22056411789470b7108fe0c280ac844b11ac00c42058b320402028c0e900a2062a100cd890a8e33ba0ffc49b040901d617a8317062601d20b8c223010103e601f80fb01f202cc0f28e090f06008c0f880e8807f03e401180e902e2059c01f818b072602ca0b8c03f02e2205436d818b004603a405980cb033f30345d641718006059407c81710d8200fc0c58e1f0f9a057c0848476807f038c35187770e5200fc07781670166008c074800302ca03e471181710252067c70b808f02c60e041128201039a33ba01fc49101c602cc0018165004603a4351872901f238243f3878302de0a9c0dc816716c607940cf803f03fe45c403383af05fe39442768584802313ac008423b89f6004211cc419002100262ad8008846b157c00442338ac20022118c487001105fe0bf80088457122400442298ae20022113c575001106160c2800884471484004421b80460de206fc0df057502e68ae80b88287165414940398c1e050a012c7ab0865003e11a86c28007070c001800f004a15cc7b990f70e962f5c23e8038806f094406d400f8166008c074800f006e073627b8010806f03e45b980b3153205e40b3400f82be000c10d80090a320064016800518da0042001c21b004600dc00280b30006062c00c800901d213cc0078c091331000e11186170006059c01180b3006e2f040c581cd01d1088e01180e9031602cc10d8019006e00141118d3310061ecc00788048447008c074818b016600dc5e0821b003211ac004804f02ce07361c9822701f101f60f28f52806f07d40c5802301d2086c00c815f016601f4004821d21a633e4231827f006e073407c421d96e61b8210dc21b174e008410bc0db042e001210dc1c3174e036c05c864b000a2f0450b4217801e3d52109c80b0011083607480b3002213dc106816705fa083e5b98fe8841b004407480b30d822dcc609420b8bae001202fc05f03da02ca01ec68f0d461da43948e090fce1e0c1a681c703ca383c1ef83a905ea00f413f82970032034406d85d7000a1f7c4d741cd9c060042079c0f3031105ee2cc818e81e705ec0b98c3b01e5058620b8fec81e744741d4816080ab08844568617219a09fc6ca81cd070a1d32011c05501e6176c00280af0bb2036c011818b0a6e0632011c5db000a176401180da80f3088474187650ebe200473a832d00f10826196832b024908160c582210319080e00381ef1c1e034a0b0c1611c1a06220ffce0d02cd061e00280e51909060e0c180088073061c309822911a200e20fec5db03f7272400241f58bae036a0f6d0ab21b500168558004805742ac01541eba1560a72099d0ab0265020e855808283d342ac1604161a156058202fd0ab00bd010e855804280c742ac0314075a15601d20eed0ab05f50196855806481b742ac06d41dba15634920ecd0ab1059075e8558b768273) (ReplayFast.packedGroup 6 0x2bc059868f0c0e008c08183a900a61af430b805f83aa423a029c04900a202bc059868f1c3e39d402980db0f9a1ab402f885b003a001202fc56308c63d7400340538006066430386371d4a43342ce827f1efa366412c814680a31a74024c003071602bc02486c100a20cb40a88053000a0cc411080db1d0618dc2cd90850ebe1adc73a83a9057a09fc2ff810b1f9d014e1af804880a302bc0594049809202bc011816701f60bf4028820e809306640a882fd0d1e008c024403798060012001c003001e00da027cf03000900de0018023015e04ac0a2816502821a3c01b806901321ecc02780fd00a607ea027c04f023a1b0405781650d1e051440a8801006e0e240f08979181e0f1402686b480a701cc1128ca4809f02bc0b2868f0006008c40a86db025605040cd80690cce051201bc1450006050405781650d1e008c40a86db1002266c700812b00d213cc01b8209024a0d3c0f58113003207d430c8cf90552193201bc0af02ca1a3c011812b00d213cc08e8333033640dc4b683a900d9000e0298003028a02bc0b2868f0046006403488150db604ac27980370032175c0028c85084a047a001c04f0005017601182048007002405780030d1e0064011805d102a200402f8cb304fe01ec0328cf906de036a03dccb304fe0f1c0578003131201b630b80cb0d79017e00480af00061a3c02e86a30ed2008c036805f00f6118c03e808d0b3204041c9815c811b426c06b407d801202bc001868f0046019401e8e650026034a03dc223013501d684d815a80bb02bc001868f0012006402e846b017a03cc036405d801202bc001868f102a200402e800516b6330c03680750c2e1abc2f18db10ce209fc6288cd280eb002405780030d1e01d42b186bd075200e4101405f815e017a03ac8170faa008c057809d1eba017c0f7807d01a5017601185a700b901b605e817a80a701b4303800b015e000c34786a30ed2014c03a406d823e01b401c814480db02bc03d85950bae32c4010800d1b8a088c0658df311ba01b47e6834a80f70014051814500f6036c08f8069004604ac27988ef084a1fdc11180cb0f66023203dc607000a028c0a280af00d2008c0958bc11d4a118c03d811e8147181c0058075974e036c057869d0b4a000c5e080050f36086419782f500ea028c3b1909b031e326c0a340a383da071c05e864f09e620344e187f103ca23bc069400d8462003202cc1f903e619dc12d88c0804f06b48cc81b3030605fc12d80a310b6168c1158034801f0164007802680b3008c02c40b78d1e20cc70083530432058416e4059817e016408080b703ae166202cc0bf016e0d3402c81d903fa019202cc0bf016e008c078815502d606540a481cf00b102fe15880b702761a3c05f811101ae051c20e815c817f02dc34780bf016e0cac09d80c301fe05b417e868f013220548b687eb0db6031e1d481cd0295030e7708132817f076465040bd832204bc0b940b7815e02d405b81df06b102de05a8b73173e273c05940b596e603e40b3409f82aa07340a8409b8196020204bc183024d0236048849a8117083407d407f82be004c3e2400f801e180c0054073902a06dc3d88219194a085415a407181fa04bc08f40538b2a02d445c80b6809b185c31f824101b6426400c40398026318a00ec1391ea9003e01c80af0012009c0058601004a003c00e80048077086400280c701b500e60048027215a14fa012c0770015007663e880d139203a40b380511b35005631880da801f00240058077031a009c30180050046072405780fb0d1e1a9c0ab8425114e2f84094848319f613a2005c08d0192002401180af16e6009c0078463002a1a042fe80730bee185c03f82b100160e7c00e808b0c761a0c05e80250072173421780d4804b02bc5b98e090fce007c01181930a16075401281af185e0ed42bf854719d62e7467887c107aa23940f7402583be161200ec0af16e6008c40b87c9102a1b6c2fe827f0bee18f430b801f05ea1e846948dd1096a06ac01d81290286105c0ea85310c9a043a00ac0730012009c0078463003e002c0578b73056220547048e1f0db61e0c00e83a3075201c406d8023015e216c2fb80050b0e014c0128097018e010c318801501f500960a6853702cd00760578b730046205c3ea8009004e007414d8d1d189a003c231801f02de40142a585630d7a18ec120804d013e043425a84b7000200e45d08024809b007400480270536401400f80af16e6008c40b87d502de152c2b186bd0c2e013403fc14902a2203c0cc404d80120ac40578b730016007c011801d04fe009c14d9005102e1f540b7854b0ac61af430b803b0be2313468e82410c7606047ce804d032a06240db807f045901360048023004e0ac40578b73017e1a8c3b48c4d00fe1a5404d804d101e03a4494909a817f044408080c3028d007600784630012007c00580db015e2dcc158802700463cac2fe85fb1d8e0e841d380050b0e1abc1d4816f00a602fc40a8e09102e387c36d87830faa085c00e854a801f003c004801f015e2dcc01388170faa153c0b783a5074e1a042fc80718d5e01c200ec631012e0572007c009003e02bc5b98027004636ec40b85630faa153c0b7800f003a168424285f70c2e032406685b704e2034406ac4b101b2144a066c8150f62011c2dc81d5082e423c24d817c8193))) (q (q (ReplayFast.packedGroup 6 0x8c05780e91a62008c05780e9065a0e2c0aa810f001a1a34001821903b600141c08149102e19a43e48129001213941da8e2b03be158c1c381050a26037c26b8019218e1af2004c047033a2dbc3048009082e04d404b80ed06ad002630785d7008e0e042dc8e2d00c21ebc134814e8007000c004800e8007002c0018023001a00540ca8101005600140e5834d014900ae0808195001a00b40aa801b8d1e01aa00ac00d0016000c00a81ef02b60eac0e5815705fa1e04648827f03a600147b7861708e90056001800d00161a3c70f86a31cea1da400a801b010a053200dc003002a057434786a30ed200dc00a800b0006006c00c800d0056086416e841718c6084a015c0031a62002a00dc68f0d461da470f87fd1cea01540a686d901b6301c105401580061a3c00588150e9e387c3fe82090056146400a80310036010e6db80db0bae0014017c02f1909006e088828300363652018c00d005a017c002401b854e1b640fa8042802b1464001868f0d461da440a874f1c3e39d4704880d001a12440c98019002a06d4018827f1f5a3c9c0b781c1075a0114031811105fa087c4328d9b101e03ac04a84c30035018e34786a30ed2387c73a8055810a0032022ca1f1b2a04a44b4811080630034698868f04321634088804306ba3dba00ac00d0032181434786a30ed2387c73a8e090f060eac6248d992136019c81b804504fe1cd485880148057000c347800b0d461da470f8e75001a00c401583ab1e2a31246cc909b048a38346aa871f201500c6005800300aa036c105800300161a3c02f88e10061017e2c58955001901563478e1f0ffa205400686d90062184c0168429000900c6088806300623c52005c0030046066c095812500161a3c1a6819300be050402a80191c12312440681eb0bae22d406d405582820034302806500aa082a032c141024a046c34780db1c1245b44078fe90f060ec41d9861d039a08ec12f83de80bf029c006400b801a0bd417e814111b202c2001c05f000602bc0b2400380be002c03b800280bf02bc0b3816307562dcc70f8f151cea05bc6cc827f00be00347b390d103be212a02fc16702c6008c0748b73075640dc07d405983de2dcc07f86a30ed23a24007819a80a73a0c038835480a312a416e40498d1e008c065822301de02040b78f710a863fcc0288f1300910146038812b01fa01a40cd81cd0e45012606580ef02de3bbc1d48368806702240d381a1025e045a009c0cb01de05d435c400d80261b040018023015e00cc006819d01d201240fb860702320c641f983a900a22e244988d5280a3008c006810f015e03a4001804d8fa605aa024c03300261b0436880190046003408780af01d2000c1c5803300261b040b581d71d1203143b28223019620040838bad0d721ce430b83a9000a3f14699816f08c608ca006c03300261b04084804900a200340d0804c801b006400684f3000602bc5b9805e809b0124028843d1002004c360800307161e1c29483770da20b9c06e84dd009a3da40564051815e2dcc0018e1f1cea004c36081c50f0e14a41bb86d1124a0b9c26e81730752206c0b84049815e2dcc0c5800d137200340578b73102a1b6c0c5819f002500ce0578b73001a004c011803301d2062c40a86db033e02bc01180e9031600345b989b88067000c0578b7300261b04019843d1c3e200473a8051003201241418ef901961792024c051003200340248003015e2dcc011818d02ae072402f4051800600cc19680511dc2055a028c003015e2dcc4198e01065a04cc0978a1f044202dc0024049804600cc0c981d70cd2000a019c0130d82000c1c58051006607140b9804903190146001838b00261b04011819d02d60554024c9790666048435c80c1003100ce009803302d2069c024853f0031012600180af16e610f440080130d82177c43d83a90092032c35c403380260034279905b101a1b0401940398d1e20cc70f83b51c0239d40ef83d50c51004e057800d16e60144029818b02be01fc01c80130a2e032c0488e6480a7014c00c8187000602bc5b9800d00a2008c0ea80530032016402f832d190e04a40f78b73102a1b6c3d88cd70726077c069808302ae18440d681b3020605bc04783d51f5a241c7cb405f9c3e39d44198e05102a1ec401c801319ae42f47f685331cca12843e281bd01ce158c098846308ce15bc28b87db04661bc40b790d7012501665b9819100be205436d825103e9014e001832d004607540578b731066380440a86db00a2014c0c88c871d0604a405e821900be016408a405f800a03942d44059801a008c0ea80af16e60ed40ef83f505b9014e0068051000606fc0068023015e000c5b98e1f1cea01440728e650bba118c2cf85ab1b95014605780030716008c074868f1c3e39d402880ef0196088c0b780811dde3eb41d481d104fe1ae47e686a7179a42c47f94051804605f401c810e801b008c0a480af0166003400c802300a204e464240518d1e00142eb80db0c32017a024c01908d6000c14190951b6219c430b846d1759009e011801d815e022a006c051015e02cc3478003071601243038e1f1cea0034002801d0c6e433413f82bd0752032c458401d803a036a006c0af0166000c334812900a2068c0248595001a014c02c802680a7000c05780b303da19a2028c0490212012402880030332) (ReplayFast.packedGroup 5 0xc0b5819503ae19a4644812b02922d8c0b78cb900b9000e0038003002a0d340008058800700541a68001000e071c0018669033616942cc815c800f000400d81a9002a003424880070d1e1a8c704878b101a00740b482fd206e07c40dd800b04420044002400b8d1e1a8c3b48e831892002a00ec00d000600743258ba7017200ea00ec01b000200340b680150d1e382440687e70006181407e80c70205006e00a8197000f000c003801b04320034325800e8037006c00380150002034c001868f1892056c2d2815718821a8a00dc007002a000c17a82fd02ae16941978ba70042056c10c80db18620012003c0150002034c001811f1a6208640068605000e0bd417e8157000201247648ef8800f1a3c8b88006802b02bc00080b48007000401180af16e6000c01f801c80070064001858b000a163c0fa4003800202bc5b9801900061a8c3b487291c121f9c3c1801b01a60054003820303ca10741d483df02ae0bd43ef803d2106047c029827f071a016a00ac0af16e61a8c3b480750cd2005408f401b8032006c28b86750a32146c28e8c87000202bc5b98815100204bc09881a9188a0124065838b001e020415384631f92178c16c8028803700040578b730032239400d802b05620772015c32b008500a610380570511006e0578001025e04b40988b7300061a8c3b4800d00a6012407e802901ae0eac00d81690c26040a014ce090f0603f4033816d03521f9c0a98361070202ac0e687c500520ed42bf823903c61594130823d040e32f200ac3c7068200641b780bb01b5002621480da800702bc000816701fe07bc00186751dc1000e057800102ce03fc5bf81ee80030034012800900060d840c980af16e600040b2819b002a382440a86a30a221e0c40687f50ed20ea41c08c4f005a001406d8fff043201ba00ac0af023e2dcc0a082fd023605942488e09206e1e0c40681f10376002c0f580118bae036c60e8d9b01ea0734008825e801706ec40a874f11c636bc15b813105ae039c04a83b90ef21bba000c02300021a9c30286130c1e006400e800500f200bc0ab4001815e000c011800b02ce00740548b731c3e39d470487830386005410c80b10b1a123c17a827f026e04f41eb83df0752077c7b3816f072e0ca40008ebb042200d200ac02d000a01040af400b9a6202bc5b98e090f06008c0678009001600540a880af16e6027c704880d1c5600e432685630cd6091200ac6690252086411081f1000a077c0d681b302de3eb4146827f00320144795400b815e2dcc35187691c3e39d4704880d0fce00240cc81cd076a077c0d2814a8013008c0ca80af001a03a4012812b0096)) (q (ReplayFast.packedGroup 3 0x26fc2b190931759002e347832d00161a8c3b48351000e07b2005c0070d1e1a8c3b4838b0002003400580110c2600cc2bd85790612014c10c82c90586028400b82e680230004360868f1c3e39d4009800b0ac6000434780071c3e39d43e688150fea007c2a48bbb08c6069c0b48389104e0cb43478f2720b209fc00c8dcb1e56013c06d400b80021a3c0018bad0c2e0734847400780060004360897907b62eb417a80868007008c000800d000600940bc800e8007048c095810f009a04ac006810f0d1a1a8c3b487770006021409140038006001409580af01d2076c698400380021c5400640018046000c09180010046) (q (ReplayFast.packedGroup 1 0x4001800700161a3c40a88010022050400c81e9000a047400689490c260022003c00f000e05e40004011854e003c00580690006047c3478001039a) (ReplayFast.packedGroup 0 0x8003004d000600080e30019000e00180010016001c08e853e8007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31786 : (runProg 6 (evenMask 217) (s31786,get4 s31786 0) p31786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1.H4 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [57] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6141 := (m.poolC false [9, 34] [57] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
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
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h61 h64 h76 h84 h94 h107 h108 h110 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u106 := (R u108 (R u107 (R u76 Z2272 76) 107) 108)
  have u112 := (R u108 (R u107 (R u76 Z2275 76) 107) 108)
  have u100 := (R u108 (R u107 (R u76 Z2277 76) 107) 108)
  have u124 := (R u108 (R u107 (R u76 Z2278 76) 107) 108)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s31786 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3806,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z808 u112 112),(R (R Z5588 u100 100) u106 106),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R u1 Z1675 1),Z6864,(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R u126 Z2800 126)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4351,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1024,(R (R Z5845 u112 112) u124 124),Z1024,Z1024⟩,⟨Z1905,Z7106,Z1905,Z1905⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z365 71),Z4695,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1203 u20 20),Z6354,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2053,Z7403,Z2053,Z2053⟩,Z3388⟩,⟨⟨Z631,(R (R Z5356 u100 100) u112 112),Z631,Z631⟩,⟨(R u84 (R u76 Z1428 76) 84),Z6742,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z7749 u28 28),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3861,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z882,(R (R Z5661 u100 100) u124 124),Z882,Z882⟩,⟨Z1724,Z6895,Z1724,Z1724⟩,Z2838⟩,⟨⟨Z289,(R Z4463 u124 124),Z289,Z289⟩,⟨Z1073,Z5978,Z1073,Z1073⟩,⟨(R (R Z1950 u46 46) u54 54),Z7166,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩,⟨⟨(R u65 Z424 65),(R Z4964 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1226 84),Z6438,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7463,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3451⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5406 u124 124),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6780,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R u121 Z2550 121),Z3654⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3927 u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z908,(R (R (R Z5691 u100 100) u112 112) u124 124),Z908,Z908⟩,⟨Z1768,Z6941,Z1768,Z1768⟩,(R u127 Z2869 127)⟩,⟨⟨(R u7 Z316 7),Z4539,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1123 u94 94),Z6050,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1986 7),Z7243,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨(R u76 Z480 76),(R Z5052 u124 124),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u121 Z1274 121),(R Z6566 u28 28),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u107 Z2233 107),(R Z7588 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3506⟩,⟨⟨(R u7 Z719 7),(R (R Z5452 u100 100) u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u127 Z1586 127),Z6807,(R u127 Z1586 127),(R u127 Z1586 127)⟩,(R u116 Z2640 116),Z3707⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4266 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5745 u124 124),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R (R Z1844 u44 44) u52 52),Z7017,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,(R u116 Z2923 116)⟩,⟨⟨(R u71 Z333 71),(R Z4644 u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1158 71),Z6178,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2022 71),Z7300,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3341⟩,⟨⟨(R u76 Z583 76),(R Z5301 u124 124),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1341,Z6718,Z1341,Z1341⟩,⟨(R Z2347 u125 125),Z7660,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3564⟩,⟨⟨Z761,(R Z5506 u124 124),Z761,Z761⟩,⟨Z1637,Z6833,Z1637,Z1637⟩,Z2735,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3824,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z823 1),(R (R Z5615 u106 106) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1695 65),Z6877,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u126 Z2809 126)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4379,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1044,(R Z5858 u124 124),Z1044,Z1044⟩,⟨Z1914,Z7123,Z1914,Z1914⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u71 Z369 71),(R Z4704 u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1210,Z6370,Z1210,Z1210⟩,⟨Z2072,(R Z7413 u28 28),Z2072,Z2072⟩,Z3415⟩,⟨⟨Z644,(R Z5363 u106 106),Z644,Z644⟩,⟨(R u84 (R u76 Z1437 76) 84),Z6749,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u57 Z2509 57),(R Z7760 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3866,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z891 84),(R (R Z5667 u100 100) u106 106),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1731,Z6910,Z1731,Z1731⟩,Z2852⟩,⟨⟨Z293,(R (R Z4475 u100 100) u106 106),Z293,Z293⟩,⟨Z1077,(R Z5990 u28 28),Z1077,Z1077⟩,⟨Z1957,Z7189,Z1957,Z1957⟩,(R u126 Z3204 126)⟩,⟨⟨Z440,(R Z4991 u100 100),Z440,Z440⟩,⟨Z1235,Z6498,Z1235,Z1235⟩,⟨(R u121 Z2128 121),Z7474,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3458⟩,⟨⟨Z683,Z5425,Z683,Z683⟩,⟨Z1553,Z6784,Z1553,Z1553⟩,(R (R Z2581 u52 52) u54 54),Z3665⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4098,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z928,(R (R Z5696 u100 100) u124 124),Z928,Z928⟩,⟨(R Z1790 u43 43),Z6964,(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨⟨(R u71 Z320 71),(R Z4547 u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1128 u94 94),Z6066,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1993 7),Z7258,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3319⟩,⟨⟨(R Z514 u12 12),Z5211,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u121 Z1280 121),Z6602,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7592 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3522⟩,⟨⟨(R u7 Z725 7),Z5461,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u127 Z1594 127),Z6811,(R u127 Z1594 127),(R u127 Z1594 127)⟩,(R u116 Z2649 116),Z3713⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4291,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5768 u106 106) u112 112),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1876,Z7050,Z1876,Z1876⟩,(R u57 Z2936 57)⟩,⟨⟨(R u7 Z337 7),(R Z4655 u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1167 71),Z6206,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2035,Z7346,Z2035,Z2035⟩,Z3355⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R Z5315 u100 100),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨(R Z1363 u28 28),Z6724,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2423 u43 43),(R Z7689 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3570⟩,⟨⟨(R Z779 u12 12),(R Z5526 u100 100),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1642,(R Z6841 u28 28),Z1642,Z1642⟩,(R (R Z2744 u54 54) u61 61),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3830,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z849 65),(R Z5645 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1703 65),Z6887,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u126 Z2816 126)⟩,⟨⟨Z267,(R Z4413 u124 124),Z267,Z267⟩,⟨Z1053,(R Z5869 u124 124),Z1053,Z1053⟩,⟨Z1924,Z7140,Z1924,Z1924⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u1 Z389 1),(R Z4716 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1217,Z6390,Z1217,Z1217⟩,⟨(R Z2080 u112 112),(R Z7434 u28 28),(R Z2080 u112 112),(R Z2080 u112 112)⟩,Z3425⟩,⟨⟨Z651,(R Z5374 u106 106),Z651,Z651⟩,⟨(R (R Z1469 u30 30) u61 61),Z6759,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u57 Z2522 57),Z7822,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3875,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z899,(R (R Z5680 u100 100) u112 112),Z899,Z899⟩,⟨Z1757,Z6925,Z1757,Z1757⟩,Z2858⟩,⟨⟨(R u7 Z304 7),(R Z4489 u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z6002,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z1971 u110 110),Z7201,(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u127 Z3247 127)⟩,⟨⟨Z460,(R Z4997 u100 100),Z460,Z460⟩,⟨(R u57 Z1245 57),Z6514,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2161 u46 46),Z7513,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3475⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5441 u124 124),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1558,Z6788,Z1558,Z1558⟩,(R u116 Z2589 116),Z3675⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4116 u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z942 u20 20),(R (R Z5705 u100 100) u124 124),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u107 Z1808 107),(R Z6982 u28 28),(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u116 Z2909 116)⟩,⟨⟨(R u71 Z325 71),(R Z4571 u106 106),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1137 7),Z6102,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2007 71),Z7272,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3326⟩,⟨⟨(R u107 (R u76 Z526 76) 107),(R Z5245 u124 124),(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨(R (R Z1311 u28 28) u30 30),Z6630,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2332,Z7605,Z2332,Z2332⟩,Z3533⟩,⟨⟨(R u71 Z740 71),(R Z5470 u106 106),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1600,Z6821,Z1600,Z1600⟩,Z2658,Z3737⟩⟩,⟨⟨⟨Z141,(R Z4305 u124 124),Z141,Z141⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R Z5784 u106 106) u124 124),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1893,(R Z7072 u28 28),Z1893,Z1893⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z341 7),(R (R Z4667 u112 112) u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1174 71),Z6270,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2042,Z7365,Z2042,Z2042⟩,Z3373⟩,⟨⟨Z609,(R Z5320 u112 112),Z609,Z609⟩,⟨(R Z1390 u123 123),Z6731,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R u107 Z2438 107),Z7713,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3593⟩,⟨⟨(R Z784 u12 12),(R (R Z5549 u106 106) u124 124),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R Z1655 u94 94),(R Z6847 u28 28),(R Z1655 u94 94),(R Z1655 u94 94)⟩,Z2758,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3854,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z864,(R (R Z5656 u100 100) u112 112),Z864,Z864⟩,⟨Z1714,(R Z6891 u28 28),Z1714,Z1714⟩,Z2826⟩,⟨⟨Z271,Z4427,Z271,Z271⟩,⟨Z1064,Z5961,Z1064,Z1064⟩,⟨Z1937,Z7153,Z1937,Z1937⟩,(R u57 Z3033 57)⟩,⟨⟨(R u1 Z402 1),(R Z4935 u124 124),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1222,(R Z6410 u28 28),Z1222,Z1222⟩,⟨(R u57 Z2089 57),(R Z7446 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3441⟩,⟨⟨Z657,(R Z5390 u112 112),Z657,Z657⟩,⟨Z1484,Z6772,Z1484,Z1484⟩,(R u121 Z2542 121),Z3647⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3879,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z904 84),(R (R Z5685 u100 100) u124 124),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z6936 u28 28),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,Z2863⟩,⟨⟨(R u7 Z309 7),(R (R Z4507 u100 100) u124 124),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1103,Z6029,Z1103,Z1103⟩,⟨(R Z1976 u110 110),Z7220,(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩,⟨⟨(R u76 Z469 76),(R Z5034 u124 124),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u121 Z1265 121),(R Z6542 u28 28),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z7568 u28 28),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,Z3500⟩,⟨⟨(R u7 Z710 7),(R (R Z5447 u100 100) u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1579 u63 63),(R Z6796 u28 28),(R Z1579 u63 63),(R Z1579 u63 63)⟩,Z2611,Z3691⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4239,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z952 84),(R Z5730 u124 124),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1825,(R Z6994 u28 28),Z1825,Z1825⟩,(R u116 Z2917 116)⟩,⟨⟨(R u71 Z329 71),Z4631,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1145 7),Z6134,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2016 71),Z7284,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3333⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R Z5266 u124 124),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨(R Z1337 u94 94),Z6670,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7636,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3547⟩,⟨⟨(R u71 Z748 71),(R (R Z5492 u112 112) u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6829 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u116 (R u84 Z2699 84) 116),Z3750⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4321 u100 100),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5830 u124 124),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1899,Z7090,Z1899,Z1899⟩,(R u121 Z2951 121)⟩,⟨⟨(R u71 Z361 71),Z4683,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1191,Z6318,Z1191,Z1191⟩,⟨Z2048,Z7398,Z2048,Z2048⟩,Z3382⟩,⟨⟨Z621,(R Z5340 u100 100),Z621,Z621⟩,⟨Z1421,(R Z6738 u28 28),Z1421,Z1421⟩,⟨(R u127 (R u107 Z2444 107) 127),(R Z7742 u28 28),(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,Z3606⟩,⟨⟨(R u76 Z795 76),(R Z5579 u124 124),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u1 Z1663 1),Z6857,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2767 u125 125),Z3783⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3808,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z811,(R Z5592 u100 100),Z811,Z811⟩,⟨(R u65 Z1689 65),Z6869,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u126 Z2803 126)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4361 u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1032,(R (R Z5848 u112 112) u124 124),Z1032,Z1032⟩,⟨Z1908,Z7111,Z1908,Z1908⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z366 71),Z4699,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1205 u20 20),Z6358,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2054,Z7404,Z2054,Z2054⟩,Z3390⟩,⟨⟨Z632,(R Z5357 u100 100),Z632,Z632⟩,⟨(R u84 Z1431 84),Z6743,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7751 u28 28),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3862,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z885 u20 20),(R (R Z5664 u100 100) u106 106),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1726,Z6896,Z1726,Z1726⟩,Z2848⟩,⟨⟨Z290,(R Z4464 u124 124),Z290,Z290⟩,⟨Z1074,Z5982,Z1074,Z1074⟩,⟨Z1951,Z7175,Z1951,Z1951⟩,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩,⟨⟨(R u65 Z430 65),(R Z4977 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1227 84),Z6446,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7468,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3452⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5410 u124 124),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6781,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R u121 Z2551 121),Z3656⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3931,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z909,(R Z5693 u100 100),Z909,Z909⟩,⟨Z1771,(R Z6949 u28 28),Z1771,Z1771⟩,Z2874⟩,⟨⟨(R u7 Z317 7),Z4543,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1124 u94 94),Z6054,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1987 7),(R Z7249 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 Z3305 126)⟩,⟨⟨Z483,(R Z5054 u124 124),Z483,Z483⟩,⟨(R u121 Z1276 121),Z6570,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R u107 Z2241 107) u123 123),(R Z7589 u28 28),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,Z3517⟩,⟨⟨(R u7 Z720 7),(R Z5454 u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u127 Z1588 127),(R Z6808 u28 28),(R u127 Z1588 127),(R u127 Z1588 127)⟩,(R u116 Z2642 116),Z3708⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4267 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1001 84),(R Z5748 u124 124),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1871,Z7045,Z1871,Z1871⟩,Z2924⟩,⟨⟨Z334,(R Z4650 u112 112),Z334,Z334⟩,⟨(R u71 Z1161 71),Z6190,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2023 71),Z7306,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3351⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R Z5305 u124 124),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨Z1355,Z6720,Z1355,Z1355⟩,⟨Z2401,Z7666,Z2401,Z2401⟩,Z3566⟩,⟨⟨Z768,(R Z5519 u124 124),Z768,Z768⟩,⟨Z1638,Z6834,Z1638,Z1638⟩,(R (R Z2740 u54 54) u61 61),Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3825,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z843 65),(R Z5630 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1698 65),Z6884,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u126 Z2812 126)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4399,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1046,(R Z5860 u124 124),Z1046,Z1046⟩,⟨Z1919,(R Z7130 u28 28),Z1919,Z1919⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u71 Z370 71),Z4711,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1212,Z6374,Z1212,Z1212⟩,⟨(R (R Z2077 u100 100) u112 112),Z7416,(R (R Z2077 u100 100) u112 112),(R (R Z2077 u100 100) u112 112)⟩,Z3417⟩,⟨⟨Z646,Z5365,Z646,Z646⟩,⟨Z1447,(R Z6754 u28 28),Z1447,Z1447⟩,⟨(R u57 Z2512 57),Z7776,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3868,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z892 84),(R (R Z5668 u100 100) u106 106),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1735,Z6912,Z1735,Z1735⟩,(R u127 Z2853 127)⟩,⟨⟨Z294,(R (R Z4476 u100 100) u106 106),Z294,Z294⟩,⟨Z1079,Z5994,Z1079,Z1079⟩,⟨Z1963,(R Z7192 u28 28),Z1963,Z1963⟩,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩,⟨⟨Z446,(R (R Z4992 u100 100) u106 106),Z446,Z446⟩,⟨(R u57 Z1239 57),Z6502,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2145,(R Z7491 u28 28),Z2145,Z2145⟩,Z3469⟩,⟨⟨(R Z699 u94 94),(R Z5429 u124 124),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1554,Z6785,Z1554,Z1554⟩,(R (R Z2582 u52 52) u54 54),Z3671⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4103,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z935,(R Z5698 u100 100),Z935,Z935⟩,⟨(R Z1791 u43 43),Z6965,(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨⟨(R u71 Z321 71),(R Z4548 u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1129,Z6070,Z1129,Z1129⟩,⟨(R u7 Z1995 7),Z7260,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3321⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z5212 u106 106),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨Z1282,Z6610,Z1282,Z1282⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7594 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3524⟩,⟨⟨(R u71 Z733 71),(R Z5462 u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u127 Z1595 127),Z6812,(R u127 Z1595 127),(R u127 Z1595 127)⟩,Z2651,Z3715⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4295,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1008 84),(R (R (R Z5772 u106 106) u112 112) u124 124),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1879,(R Z7058 u28 28),Z1879,Z1879⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z338 7),(R Z4659 u112 112),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1169 71),Z6210,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2036,Z7348,Z2036,Z2036⟩,Z3357⟩,⟨⟨(R u108 (R u76 Z591 76) 108),Z5316,(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨Z1368,Z6725,Z1368,Z1368⟩,⟨(R Z2425 u63 63),(R Z7690 u28 28),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3579⟩,⟨⟨(R Z780 u12 12),(R Z5528 u100 100),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1652,(R Z6842 u28 28),Z1652,Z1652⟩,Z2748,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3832,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z854 65),(R Z5648 u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1704 65),Z6888,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u126 Z2818 126)⟩,⟨⟨Z268,(R Z4415 u124 124),Z268,Z268⟩,⟨Z1054,Z5954,Z1054,Z1054⟩,⟨Z1925,Z7145,Z1925,Z1925⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u1 Z392 1),(R Z4722 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1219 84),Z6398,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z2081 u100 100) u112 112),Z7437,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,Z3427⟩,⟨⟨Z652,(R (R Z5375 u106 106) u112 112),Z652,Z652⟩,⟨(R (R Z1470 u30 30) u61 61),Z6764,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u121 Z2535 121),Z3642⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3876,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z901 84),(R Z5681 u100 100),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1759 u100 100) u106 106),Z6932,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,(R u127 Z2859 127)⟩,⟨⟨(R u7 Z305 7),(R Z4491 u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z6006,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z1972 u110 110),Z7208,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u127 Z3257 127)⟩,⟨⟨(R Z461 u12 12),(R (R Z5000 u100 100) u124 124),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u57 Z1248 57),Z6522,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z7524 u28 28),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,Z3489⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5443 u100 100),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1559,Z6790,Z1559,Z1559⟩,Z2596,Z3677⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4211,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z943,(R (R Z5710 u106 106) u112 112),Z943,Z943⟩,⟨(R Z1814 u100 100),Z6983,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u116 Z2910 116)⟩,⟨⟨(R u71 Z326 71),(R Z4575 u106 106),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1139 7),Z6118,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2010 71),Z7273,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3327⟩,⟨⟨(R u107 (R u76 Z529 76) 107),(R (R Z5248 u100 100) u106 106),(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨(R Z1312 u28 28),Z6634,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2334,Z7612,Z2334,Z2334⟩,Z3534⟩,⟨⟨(R u71 Z742 71),(R (R Z5471 u106 106) u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1606,Z6822,Z1606,Z1606⟩,(R Z2665 u123 123),Z3738⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4307 u124 124),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5786 u106 106) u124 124),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1894,Z7075,Z1894,Z1894⟩,(R u57 Z2946 57)⟩,⟨⟨(R u7 Z342 7),(R (R Z4668 u112 112) u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1175 71),Z6294,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2044,Z7370,Z2044,Z2044⟩,Z3375⟩,⟨⟨Z615,Z5323,Z615,Z615⟩,⟨(R Z1391 u123 123),Z6733,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u127 (R u107 Z2439 107) 127),(R Z7734 u28 28),(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,Z3594⟩,⟨⟨(R u76 Z785 76),(R Z5564 u124 124),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1656 u94 94),Z6848,(R Z1656 u94 94),(R Z1656 u94 94)⟩,Z2761,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3858,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z869,(R Z5657 u100 100),Z869,Z869⟩,⟨Z1717,Z6892,Z1717,Z1717⟩,Z2828⟩,⟨⟨Z284,(R Z4442 u112 112),Z284,Z284⟩,⟨Z1067,Z5962,Z1067,Z1067⟩,⟨(R (R Z1945 u46 46) u54 54),Z7157,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R (R (R Z3092 u44 44) u52 52) u64 64)⟩,⟨⟨(R u65 Z418 65),(R Z4940 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1223,Z6418,Z1223,Z1223⟩,⟨(R u57 Z2091 57),(R Z7448 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3443⟩,⟨⟨Z663,Z5392,Z663,Z663⟩,⟨Z1485,Z6773,Z1485,Z1485⟩,(R u121 Z2544 121),Z3649⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3881,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z905 84),(R (R Z5687 u100 100) u112 112),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1763 u106 106),Z6938,(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u127 Z2865 127)⟩,⟨⟨(R u7 Z312 7),(R (R Z4508 u100 100) u124 124),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1105,Z6030,Z1105,Z1105⟩,⟨Z1977,Z7222,Z1977,Z1977⟩,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨Z472,(R (R Z5040 u112 112) u124 124),Z472,Z472⟩,⟨(R u121 Z1268 121),(R Z6546 u28 28),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u108 (R u107 Z2222 107) 108),Z7570,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,Z3501⟩,⟨⟨(R u7 Z713 7),(R Z5448 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1580,Z6797,Z1580,Z1580⟩,Z2613,Z3692⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4243,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z969,(R Z5732 u112 112),Z969,Z969⟩,⟨Z1831,(R Z6995 u28 28),Z1831,Z1831⟩,Z2920⟩,⟨⟨(R u71 Z330 71),(R Z4641 u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1146 7),Z6138,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2018 71),Z7293,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3335⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R (R Z5275 u106 106) u124 124),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨Z1338,Z6713,Z1338,Z1338⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7644 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3548⟩,⟨⟨(R u71 Z749 71),(R Z5497 u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1630 u30 30) u64 64),Z6830,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,(R u116 (R u84 Z2705 84) 116),Z3752⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z4322 u100 100),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5833 u124 124),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1900,(R Z7097 u28 28),Z1900,Z1900⟩,(R u121 Z2952 121)⟩,⟨⟨(R u71 Z362 71),(R Z4685 u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1196,Z6321,Z1196,Z1196⟩,⟨Z2049,Z7399,Z2049,Z2049⟩,Z3384⟩,⟨⟨Z625,(R Z5350 u124 124),Z625,Z625⟩,⟨(R u84 Z1422 84),Z6739,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u127 (R u107 Z2446 107) 127),(R Z7743 u28 28),(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,Z3609⟩,⟨⟨(R u76 Z796 76),(R Z5582 u124 124),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u1 Z1666 1),Z6858,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z2769 u125 125),Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3818,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z814 1),(R (R Z5596 u100 100) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1692 65),Z6873,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u126 Z2806 126)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4363 u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1038,(R (R Z5850 u112 112) u124 124),Z1038,Z1038⟩,⟨Z1909,Z7113,Z1909,Z1909⟩,(R (R (R u121 Z2964 121) u123 123) u125 125)⟩,⟨⟨(R u71 Z367 71),(R Z4702 u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1207 u20 20),(R Z6362 u28 28),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2055,Z7406,Z2055,Z2055⟩,Z3412⟩,⟨⟨Z635,(R Z5358 u100 100),Z635,Z635⟩,⟨(R u76 Z1432 76),Z6745,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z7753 u28 28),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3863,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z887 u20 20),(R (R (R Z5665 u100 100) u106 106) u112 112),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1729,Z6898,Z1729,Z1729⟩,(R Z2849 u63 63)⟩,⟨⟨Z291,(R (R Z4473 u100 100) u106 106),Z291,Z291⟩,⟨Z1075,Z5986,Z1075,Z1075⟩,⟨Z1954,Z7181,Z1954,Z1954⟩,(R u126 Z3200 126)⟩,⟨⟨(R u65 Z431 65),(R Z4979 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1228,Z6450,Z1228,Z1228⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7469,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3454⟩,⟨⟨Z679,(R Z5413 u124 124),Z679,Z679⟩,⟨(R (R Z1497 u94 94) u125 125),Z6782,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2556,Z3661⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3947 u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z910,(R Z5694 u100 100),Z910,Z910⟩,⟨(R Z1787 u43 43),Z6950,(R Z1787 u43 43),(R Z1787 u43 43)⟩,Z2878⟩,⟨⟨(R u71 Z318 71),(R Z4545 u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1126 u94 94),Z6058,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1990 7),(R Z7250 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3317⟩,⟨⟨(R Z491 u106 106),(R Z5206 u124 124),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R u121 Z1277 121),Z6574,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2295,(R Z7590 u28 28),Z2295,Z2295⟩,Z3519⟩,⟨⟨(R u7 Z722 7),(R Z5457 u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u127 Z1589 127),Z6809,(R u127 Z1589 127),(R u127 Z1589 127)⟩,(R u116 Z2645 116),Z3710⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4271,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5750 u124 124),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1873,Z7046,Z1873,Z1873⟩,Z2928⟩,⟨⟨(R u7 Z335 7),(R Z4651 u112 112),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1163 71),(R Z6194 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2030,(R Z7322 u28 28),Z2030,Z2030⟩,Z3352⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R Z5308 u124 124),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨Z1358,(R Z6721 u28 28),Z1358,Z1358⟩,⟨Z2403,Z7667,Z2403,Z2403⟩,Z3568⟩,⟨⟨Z774,(R (R Z5522 u100 100) u106 106),Z774,Z774⟩,⟨Z1640,(R Z6839 u28 28),Z1640,Z1640⟩,(R (R Z2741 u54 54) u61 61),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3827,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z845 65),(R (R Z5636 u112 112) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1700 65),Z6885,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u126 Z2813 126)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4403,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1049,(R Z5864 u124 124),Z1049,Z1049⟩,⟨Z1920,(R Z7132 u28 28),Z1920,Z1920⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z386,(R Z4713 u124 124),Z386,Z386⟩,⟨(R u84 Z1213 84),Z6378,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R Z2078 u100 100) u112 112),Z7418,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,Z3422⟩,⟨⟨Z647,(R Z5366 u112 112),Z647,Z647⟩,⟨Z1461,Z6756,Z1461,Z1461⟩,⟨(R u57 Z2515 57),Z7777,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3873,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z894 84),(R (R Z5669 u100 100) u106 106),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1736,Z6920,Z1736,Z1736⟩,Z2854⟩,⟨⟨Z295,(R Z4482 u100 100),Z295,Z295⟩,⟨Z1082,Z5998,Z1082,Z1082⟩,⟨Z1966,Z7195,Z1966,Z1966⟩,(R u127 Z3245 127)⟩,⟨⟨Z450,(R Z4994 u100 100),Z450,Z450⟩,⟨(R u57 Z1242 57),Z6506,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2157 u44 44) u46 46),Z7494,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,Z3471⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5432,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1555,Z6786,Z1555,Z1555⟩,(R Z2585 u54 54),Z3672⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4113 u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z938 u20 20),(R (R Z5700 u100 100) u124 124),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u107 Z1802 107),Z6973,(R u107 Z1802 107),(R u107 Z1802 107)⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨(R u71 Z322 71),(R (R Z4562 u106 106) u112 112),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1132 7),Z6074,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1996 7),Z7265,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3322⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R Z5220 u124 124),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨Z1288,Z6618,Z1288,Z1288⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7596 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3530⟩,⟨⟨(R u71 Z736 71),(R (R Z5466 u106 106) u112 112),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u127 Z1597 127),Z6813,(R u127 Z1597 127),(R u127 Z1597 127)⟩,Z2652,Z3733⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4299,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5777 u106 106) u124 124),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1885,Z7061,Z1885,Z1885⟩,(R u57 Z2940 57)⟩,⟨⟨(R u7 Z339 7),(R Z4662 u112 112),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1171 71),Z6214,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2038,(R Z7355 u28 28),Z2038,Z2038⟩,Z3359⟩,⟨⟨(R u76 Z593 76),(R Z5317 u106 106),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1372,Z6726,Z1372,Z1372⟩,⟨(R (R Z2426 u43 43) u63 63),(R Z7692 u28 28),(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,Z3589⟩,⟨⟨Z782,(R (R Z5530 u100 100) u124 124),Z782,Z782⟩,⟨(R Z1653 u94 94),(R Z6843 u28 28),(R Z1653 u94 94),(R Z1653 u94 94)⟩,Z2755,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3833,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z856 65),(R Z5650 u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1706,Z6889,Z1706,Z1706⟩,Z2821⟩,⟨⟨Z269,(R Z4416 u124 124),Z269,Z269⟩,⟨Z1056,Z5957,Z1056,Z1056⟩,⟨Z1928,Z7147,Z1928,Z1928⟩,(R u57 Z3020 57)⟩,⟨⟨(R u1 Z398 1),(R Z4723 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1220 84),Z6406,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R Z2082 u100 100) u112 112),Z7439,(R (R Z2082 u100 100) u112 112),(R (R Z2082 u100 100) u112 112)⟩,Z3428⟩,⟨⟨Z653,(R Z5378 u106 106),Z653,Z653⟩,⟨(R (R Z1471 u30 30) u61 61),Z6766,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R u121 Z2538 121),Z3644⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3877,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z902 84),(R Z5682 u100 100),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1760 u100 100) u106 106),Z6933,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,(R u127 Z2860 127)⟩,⟨⟨(R u7 Z306 7),(R (R Z4505 u100 100) u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z6010,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z1974 u110 110),Z7210,(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩,⟨⟨(R Z462 u12 12),(R Z5010 u124 124),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u57 Z1250 57),Z6530,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z7526 u28 28),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,Z3491⟩,⟨⟨Z705,(R (R Z5444 u100 100) u106 106),Z705,Z705⟩,⟨Z1574,Z6792,Z1574,Z1574⟩,(R u116 Z2598 116),Z3689⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4227 u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z945 84),(R Z5714 u106 106),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1819,Z6985,Z1819,Z1819⟩,(R u116 Z2911 116)⟩,⟨⟨(R u71 Z327 71),(R (R Z4583 u106 106) u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1141 7),Z6126,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2012 71),Z7275,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3328⟩,⟨⟨(R u107 Z535 107),(R Z5252 u100 100),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R Z1314 u28 28) u30 30),Z6642,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2336,Z7613,Z2336,Z2336⟩,Z3545⟩,⟨⟨(R u71 Z745 71),(R Z5481 u112 112),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1614,Z6823,Z1614,Z1614⟩,(R u116 Z2693 116),Z3739⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4308 u124 124),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u84 Z1013 84),(R (R Z5821 u112 112) u124 124),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1895,Z7077,Z1895,Z1895⟩,(R u57 Z2947 57)⟩,⟨⟨(R u7 Z343 7),Z4675,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1182,Z6306,Z1182,Z1182⟩,⟨Z2046,Z7377,Z2046,Z2046⟩,Z3376⟩,⟨⟨Z618,(R Z5325 u124 124),Z618,Z618⟩,⟨(R Z1392 u123 123),Z6735,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R u107 Z2440 107),(R Z7736 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3595⟩,⟨⟨Z787,(R (R Z5570 u112 112) u124 124),Z787,Z787⟩,⟨(R Z1658 u94 94),Z6850,(R Z1658 u94 94),(R Z1658 u94 94)⟩,Z2764,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3859,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z873,(R Z5658 u100 100),Z873,Z873⟩,⟨Z1718,Z6893,Z1718,Z1718⟩,Z2831⟩,⟨⟨Z287,Z4447,Z287,Z287⟩,⟨Z1070,Z5970,Z1070,Z1070⟩,⟨(R (R Z1948 u46 46) u54 54),Z7158,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨⟨(R u65 Z421 65),(R Z4950 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1224,Z6422,Z1224,Z1224⟩,⟨(R u57 Z2093 57),Z7454,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3445⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5395 u124 124),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1487,Z6774,Z1487,Z1487⟩,(R u121 Z2547 121),Z3651⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3915,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z906 84),(R (R Z5688 u100 100) u112 112),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R Z1764 u100 100) u106 106),Z6939,(R (R Z1764 u100 100) u106 106),(R (R Z1764 u100 100) u106 106)⟩,(R u127 Z2866 127)⟩,⟨⟨(R u7 Z314 7),Z4531,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1108,Z6042,Z1108,Z1108⟩,⟨(R u7 Z1981 7),(R Z7228 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩,⟨⟨(R u76 Z477 76),(R Z5045 u124 124),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u121 Z1270 121),(R Z6550 u28 28),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 (R u107 Z2224 107) 108),(R Z7578 u28 28),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,Z3503⟩,⟨⟨(R u7 Z714 7),(R Z5449 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1581,Z6800,Z1581,Z1581⟩,Z2632,Z3694⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4247 u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z997 84),(R (R Z5736 u112 112) u124 124),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z6996 u28 28),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,(R u116 Z2921 116)⟩,⟨⟨(R u71 Z331 71),(R Z4642 u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1148 7),Z6141,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2019 71),Z7294,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3337⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R Z5290 u124 124),(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨(R Z1339 u94 94),Z6715,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7645 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3550⟩,⟨⟨(R u71 Z751 71),(R Z5501 u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1631 u28 28) u64 64),Z6831,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,(R (R u116 (R Z2713 u100 100) 116) u124 124),Z3753⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),(R Z4323 u100 100),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u84 Z1017 84),(R Z5835 u124 124),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1902,Z7100,Z1902,Z1902⟩,(R u121 Z2953 121)⟩,⟨⟨(R u71 Z363 71),(R Z4687 u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1197,Z6322,Z1197,Z1197⟩,⟨Z2050,Z7400,Z2050,Z2050⟩,Z3385⟩,⟨⟨Z628,(R (R Z5353 u100 100) u106 106),Z628,Z628⟩,⟨(R u76 Z1423 76),Z6740,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2463,(R Z7747 u28 28),Z2463,Z2463⟩,Z3611⟩,⟨⟨Z798,(R Z5584 u124 124),Z798,Z798⟩,⟨(R u1 Z1672 1),Z6860,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2770 u125 125),Z3801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3823,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z817 1),(R Z5606 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1694 65),Z6875,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u126 Z2807 126)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4364 u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1041,(R Z5855 u124 124),Z1041,Z1041⟩,⟨Z1911,Z7121,Z1911,Z1911⟩,Z2965⟩,⟨⟨(R u71 Z368 71),(R Z4703 u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1209 84),Z6366,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2059,Z7412,Z2059,Z2059⟩,Z3413⟩,⟨⟨Z641,(R (R Z5361 u100 100) u124 124),Z641,Z641⟩,⟨(R u84 (R u76 Z1434 76) 84),Z6747,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨Z2507,(R Z7754 u28 28),Z2507,Z2507⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3864,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z888 u20 20),(R (R Z5666 u100 100) u106 106),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1730,Z6900,Z1730,Z1730⟩,(R Z2850 u63 63)⟩,⟨⟨Z292,(R (R Z4474 u100 100) u106 106),Z292,Z292⟩,⟨Z1076,(R Z5989 u28 28),Z1076,Z1076⟩,⟨Z1956,Z7187,Z1956,Z1956⟩,(R u126 Z3201 126)⟩,⟨⟨Z436,(R Z4989 u124 124),Z436,Z436⟩,⟨Z1232,(R Z6494 u28 28),Z1232,Z1232⟩,⟨(R u121 Z2126 121),Z7471,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3456⟩,⟨⟨Z680,(R Z5415 u124 124),Z680,Z680⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z6783 u28 28),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2560,Z3663⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4074 u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z915,(R Z5695 u100 100),Z915,Z915⟩,⟨Z1788,(R Z6961 u28 28),Z1788,Z1788⟩,Z2888⟩,⟨⟨(R u71 Z319 71),(R Z4546 u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1127 u94 94),(R Z6062 u28 28),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1992 7),(R Z7252 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3318⟩,⟨⟨Z493,(R Z5210 u100 100),Z493,Z493⟩,⟨(R u121 Z1279 121),Z6582,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2310,(R Z7591 u28 28),Z2310,Z2310⟩,Z3521⟩,⟨⟨(R u7 Z723 7),Z5459,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u127 Z1592 127),Z6810,(R u127 Z1592 127),(R u127 Z1592 127)⟩,(R u116 Z2646 116),Z3712⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4283,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R Z5766 u106 106) u124 124),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1874,Z7048,Z1874,Z1874⟩,(R u57 Z2935 57)⟩,⟨⟨(R u7 Z336 7),(R Z4654 u112 112),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1165 71),Z6202,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2033,Z7325,Z2033,Z2033⟩,Z3353⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R Z5310 u124 124),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨Z1361,Z6723,Z1361,Z1361⟩,⟨Z2405,Z7668,Z2405,Z2405⟩,Z3569⟩,⟨⟨Z778,(R Z5524 u100 100),Z778,Z778⟩,⟨Z1641,(R Z6840 u28 28),Z1641,Z1641⟩,(R (R Z2743 u54 54) u61 61),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3829,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z847 65),(R Z5641 u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1701 65),Z6886,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u126 Z2815 126)⟩,⟨⟨Z247,Z4408,Z247,Z247⟩,⟨Z1051,(R Z5866 u124 124),Z1051,Z1051⟩,⟨Z1923,Z7138,Z1923,Z1923⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z387,(R Z4715 u124 124),Z387,Z387⟩,⟨(R u84 Z1215 84),Z6382,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z2079 u100 100),Z7427,(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3424⟩,⟨⟨Z649,(R Z5371 u124 124),Z649,Z649⟩,⟨Z1464,Z6757,Z1464,Z1464⟩,⟨(R u57 Z2518 57),Z7800,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3874,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z897,(R (R (R Z5670 u100 100) u106 106) u124 124),Z897,Z897⟩,⟨Z1744,(R Z6922 u28 28),Z1744,Z1744⟩,(R u127 Z2856 127)⟩,⟨⟨Z296,(R (R Z4486 u100 100) u112 112),Z296,Z296⟩,⟨Z1088,Z6001,Z1088,Z1088⟩,⟨Z1969,Z7197,Z1969,Z1969⟩,(R u127 Z3246 127)⟩,⟨⟨Z459,(R Z4996 u100 100),Z459,Z459⟩,⟨(R u57 Z1244 57),Z6510,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2159 u44 44) u46 46),Z7503,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,Z3472⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5433 u106 106),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1556,Z6787,Z1556,Z1556⟩,(R (R Z2586 u52 52) u54 54),Z3674⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4115 u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z940 u20 20),(R (R Z5703 u100 100) u124 124),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u107 Z1805 107),Z6976,(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨⟨(R u71 Z324 71),(R (R Z4563 u106 106) u112 112),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1135 7),Z6090,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1997 7),Z7267,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3323⟩,⟨⟨(R u76 Z522 76),(R Z5233 u124 124),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R Z1310 u28 28) u30 30),Z6626,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7598,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3531⟩,⟨⟨(R u71 Z739 71),(R Z5468 u106 106),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u127 Z1598 127),Z6817,(R u127 Z1598 127),(R u127 Z1598 127)⟩,Z2655,Z3735⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4303,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1010 84),(R (R Z5781 u106 106) u124 124),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1888,Z7063,Z1888,Z1888⟩,(R u57 Z2941 57)⟩,⟨⟨(R u7 Z340 7),(R (R Z4666 u112 112) u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1172 71),Z6262,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2041,(R Z7357 u28 28),Z2041,Z2041⟩,Z3372⟩,⟨⟨Z599,Z5319,Z599,Z599⟩,⟨(R Z1389 u123 123),Z6730,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R (R Z2427 u43 43) u63 63),Z7698,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,Z3591⟩,⟨⟨(R Z783 u12 12),(R Z5540 u124 124),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1654 u94 94),(R Z6845 u28 28),(R Z1654 u94 94),(R Z1654 u94 94)⟩,Z2757,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3839,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z859,(R Z5655 u100 100),Z859,Z859⟩,⟨Z1712,Z6890,Z1712,Z1712⟩,Z2825⟩,⟨⟨Z270,(R Z4422 u100 100),Z270,Z270⟩,⟨Z1058,Z5958,Z1058,Z1058⟩,⟨Z1931,Z7152,Z1931,Z1931⟩,(R u57 Z3022 57)⟩,⟨⟨(R u1 Z401 1),(R Z4724 u124 124),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u84 Z1221 84),(R Z6409 u28 28),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2083,(R Z7445 u28 28),Z2083,Z2083⟩,Z3430⟩,⟨⟨Z654,(R (R Z5380 u106 106) u124 124),Z654,Z654⟩,⟨(R (R Z1472 u30 30) u61 61),Z6771,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u121 Z2541 121),Z3645⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3878,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z903 84),(R Z5683 u100 100),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1761 u100 100),Z6935,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u127 Z2862 127)⟩,⟨⟨(R u7 Z308 7),(R (R Z4506 u100 100) u124 124),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z6026,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z1975 u110 110),(R Z7217 u28 28),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩,⟨⟨(R u76 Z467 76),(R (R Z5019 u106 106) u124 124),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u57 Z1251 57),(R Z6538 u28 28),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z7547,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,Z3498⟩,⟨⟨(R u7 Z707 7),(R Z5446 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1578 u63 63),Z6795,(R Z1578 u63 63),(R Z1578 u63 63)⟩,(R u116 Z2602 116),Z3690⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4231,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z948 84),(R (R Z5715 u106 106) u124 124),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1822,(R Z6993 u28 28),Z1822,Z1822⟩,(R u116 Z2916 116)⟩,⟨⟨(R u71 Z328 71),(R (R Z4584 u106 106) u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1143 7),(R Z6130 u28 28),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2013 71),Z7278,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3331⟩,⟨⟨(R u76 Z573 76),(R (R Z5256 u100 100) u124 124),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R Z1336 u94 94),Z6650,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2339,Z7634,Z2339,Z2339⟩,Z3546⟩,⟨⟨(R u71 Z746 71),(R Z5486 u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6824,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u116 (R u84 Z2696 84) 116),Z3741⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4316,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5826 u124 124),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1897,Z7088,Z1897,Z1897⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨(R u7 Z344 7),Z4679,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1184,(R Z6310 u28 28),Z1184,Z1184⟩,⟨Z2047,Z7378,Z2047,Z2047⟩,Z3380⟩,⟨⟨Z620,(R Z5338 u124 124),Z620,Z620⟩,⟨(R Z1393 u123 123),Z6737,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R u127 Z2441 127),(R Z7741 u28 28),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3596⟩,⟨⟨(R u76 Z790 76),(R Z5575 u124 124),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1659,Z6851,Z1659,Z1659⟩,(R Z2766 u125 125),Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3860,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z881,(R Z5660 u100 100),Z881,Z881⟩,⟨Z1723,Z6894,Z1723,Z1723⟩,Z2832⟩,⟨⟨Z288,Z4451,Z288,Z288⟩,⟨Z1072,Z5974,Z1072,Z1072⟩,⟨(R (R Z1949 u46 46) u54 54),Z7164,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,⟨⟨(R u65 Z422 65),(R Z4954 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1225 84),Z6430,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u57 Z2102 57),Z7461,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3446⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5401 u112 112) u124 124),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1490,Z6779,Z1490,Z1490⟩,(R u121 Z2548 121),Z3653⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3923,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z907,(R (R Z5689 u100 100) u112 112),Z907,Z907⟩,⟨Z1765,Z6940,Z1765,Z1765⟩,(R u127 Z2868 127)⟩,⟨⟨(R u7 Z315 7),Z4535,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1114,Z6046,Z1114,Z1114⟩,⟨(R u7 Z1984 7),Z7241,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u127 (R u126 Z3292 126) 127)⟩,⟨⟨(R u76 Z478 76),(R Z5049 u124 124),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u121 Z1271 121),(R Z6558 u28 28),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u107 Z2226 107),Z7581,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3505⟩,⟨⟨(R u7 Z716 7),(R Z5450 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u127 Z1583 127),Z6806,(R u127 Z1583 127),(R u127 Z1583 127)⟩,(R Z2635 u52 52),Z3696⟩⟩,⟨⟨⟨Z88,(R Z4248 u124 124),Z88,Z88⟩,⟨(R u84 Z998 84),(R Z5741 u124 124),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z7000 u28 28),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,(R u116 Z2922 116)⟩,⟨⟨(R u71 Z332 71),(R Z4643 u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1149 7),Z6142,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2021 71),(R Z7297 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3339⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R (R Z5296 u112 112) u124 124),(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨(R Z1340 u94 94),Z6716,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7647 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3563⟩,⟨⟨Z758,(R Z5504 u124 124),Z758,Z758⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6832,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2719,Z3754⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4342 u112 112),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1023,(R (R Z5841 u112 112) u124 124),Z1023,Z1023⟩,⟨Z1903,Z7102,Z1903,Z1903⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z364 71),(R Z4688 u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1202,Z6350,Z1202,Z1202⟩,⟨Z2052,Z7402,Z2052,Z2052⟩,Z3386⟩,⟨⟨Z629,(R Z5355 u100 100),Z629,Z629⟩,⟨(R u84 Z1425 84),Z6741,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z7748 u28 28),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3613⟩,⟨⟨(R u76 Z801 76),(R Z5587 u100 100),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u1 Z1674 1),Z6862,(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R Z2771 u125 125),Z3805⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31786 ok31786)
