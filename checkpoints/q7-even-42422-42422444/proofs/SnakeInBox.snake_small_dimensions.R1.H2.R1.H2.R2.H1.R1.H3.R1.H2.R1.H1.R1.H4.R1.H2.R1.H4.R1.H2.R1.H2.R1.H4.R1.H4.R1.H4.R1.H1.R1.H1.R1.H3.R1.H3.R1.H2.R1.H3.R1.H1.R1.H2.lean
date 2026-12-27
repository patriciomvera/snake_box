import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s41135 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2023615) (lf 855771897110446112) (lf 57349)) (node (lf 53330676293661) (lf 963869285364187188) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115288719513) (lf 117653516156956) (lf 106115288719513) (lf 106115288719513)) (node (lf 1761367) (lf 1080989262411497548) (lf 1761367) (lf 1761367))) (node (node (lf 10268844169) (lf 3244321) (lf 114361558171728) (lf 10268844169)) (node (lf 8412526040113556504708) (lf 981902375571374166) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819292319) (lf 8634103141776224976940) (lf 12819292319) (lf 12819292319)) (node (lf 53332287299617) (lf 6493929528659879837704) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1204243) (lf 3342663) (lf 1204243) (lf 1204243)) (node (lf 130304007577771) (lf 8486313005409049673752) (lf 130304007577771) (lf 130304007577771)) (node (lf 98531217821735768159698950) (lf 8855337975369133785142) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500755017) (lf 6124985642184786214924) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 88520954929301) (lf 810731504870522904) (lf 88520954929301) (lf 88520954929301)) (node (lf 3691421747) (lf 9150666008041444212760) (lf 3691421747) (lf 3691421747)) (node (lf 5167996997) (lf 8043744292016778559552) (lf 5167996997) (lf 5167996997)) (node (lf 62129856913457) (lf 747678907909849108) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 1597573) (lf 3227907) (lf 90166933520420) (lf 1597573)) (node (lf 123708011454609) (lf 981884780365135883) (lf 123708011454609) (lf 123708011454609)) (node (lf 1414164371814629402) (lf 1035947767908483100) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332287348761) (lf 9150593984532266614870) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 9664831620) (lf 3244331) (lf 936857581124190278) (lf 9664831620)) (node (lf 11879637157) (lf 1117012562409111563) (lf 11879637157) (lf 11879637157)) (node (lf 106115288670369) (lf 8412580087702768582708) (lf 106115288670369) (lf 106115288670369)) (node (lf 15504007331) (lf 720650713075810312) (lf 15504007331) (lf 15504007331))) (node (node (lf 7748434236364146507923) (lf 3391835) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8707709976289488437388) (lf 864774696439644184) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 57729259987013) (lf 8634058111277509328950) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407411962059) (lf 6051225687487578062860) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 50029725442067) (lf 1116976279532273688) (lf 50029725442067) (lf 50029725442067)) (node (lf 1482805) (lf 864790088797028380) (lf 1482805) (lf 1482805)) (node (lf 13893198023) (lf 8855464081656258527296) (lf 13893198023) (lf 13893198023)) (node (lf 974947) (lf 720658409657204758) (lf 974947) (lf 974947)))) (node (node (node (lf 2483200005) (lf 3178765) (lf 891803992664358950) (lf 2483200005)) (node (lf 15235063971) (lf 1116994971229945914) (lf 15235063971) (lf 15235063971)) (node (lf 855786745484361882) (lf 810742496027377708) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14698569883) (lf 9150639022727563657306) (lf 14698569883) (lf 14698569883))) (node (node (lf 1302673) (lf 3424565) (lf 1302673) (lf 1302673)) (node (lf 1400875) (lf 1080990363466727526) (lf 1400875) (lf 1400875)) (node (lf 14161584323) (lf 8043744285419708792884) (lf 14161584323) (lf 14161584323)) (node (lf 129757741859012) (lf 7305703361494888349704) (lf 129757741859012) (lf 129757741859012))) (node (node (lf 30238650343447) (lf 3359083) (lf 30238650343447) (lf 30238650343447)) (node (lf 11745452199) (lf 9150485864056349065240) (lf 11745452199) (lf 11745452199)) (node (lf 57729796874249) (lf 981886979388571706) (lf 57729796874249) (lf 57729796874249)) (node (lf 1957999) (lf 828755799320117260) (lf 1957999) (lf 1957999))) (node (node (lf 2214830107) (lf 126450682527755) (lf 2214830107) (lf 2214830107)) (node (lf 1499191) (lf 1026920777309929500) (lf 1499191) (lf 1499191)) (node (lf 123709085573321) (lf 8265123239698251857992) (lf 123709085573321) (lf 123709085573321)) (node (lf 8121147479) (lf 855766399552307222) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 188423) (lf 3326229) (lf 882802289893998640) (lf 188423)) (node (lf 11611185315) (lf 1026930672914726923) (lf 11611185315) (lf 11611185315)) (node (lf 11732412989545260630046) (lf 1035922479140929580) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1843415) (lf 7305541231908302716936) (lf 1843415) (lf 1843415))) (node (node (lf 3288473609) (lf 3375425) (lf 3288473609) (lf 3288473609)) (node (lf 1053937981860438178) (lf 1026904284635299864) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 13490495683) (lf 8855464075059188760628) (lf 13490495683) (lf 13490495683)) (node (lf 127008828350631) (lf 882780300735184904) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 7896026205551422750854) (lf 3252619) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11216124835161333661712) (lf 8265123213309972791320) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 50032947060803) (lf 8486529196882861523002) (lf 50032947060803) (lf 50032947060803)) (node (lf 132507192090799) (lf 1071933684510949388) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12819112095) (lf 963864884028997643) (lf 12819112095) (lf 12819112095)) (node (lf 105015642841239) (lf 963875879145439260) (lf 105015642841239) (lf 105015642841239)) (node (lf 5839151123) (lf 1035945568885194828) (lf 5839151123) (lf 5839151123)) (node (lf 1693419988264484952) (lf 7231889373497756303386) (lf 1693419988264484952) (lf 1693419988264484952))))) (node (node (node (node (lf 548869) (lf 2105585) (lf 87967910264864) (lf 548869)) (node (lf 87045020344130017658339344) (lf 1026919680147488820) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 12953526453) (lf 126450682920988) (lf 12953526453) (lf 12953526453)) (node (lf 12618104419557713788950) (lf 1117019159478976588) (lf 12618104419557713788950) (lf 12618104419557713788950))) (node (node (lf 7379382255801213173892) (lf 3178789) (lf 891817185730150462) (lf 7379382255801213173892)) (node (lf 10847144907794593103878) (lf 1053959969609433174) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 175926223028272) (lf 8043600170231632674868) (lf 175926223028272) (lf 175926223028272)) (node (lf 1859683) (lf 675614716802023432) (lf 1859683) (lf 1859683))) (node (node (lf 1812127763) (lf 3244363) (lf 1812127763) (lf 1812127763)) (node (lf 130303739125901) (lf 8264961083723387158552) (lf 130303739125901) (lf 130303739125901)) (node (lf 127007486189767) (lf 1026920777310109750) (lf 127007486189767) (lf 127007486189767)) (node (lf 66528037642313) (lf 7010429357724455305228) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 101715631349911) (lf 83571944030232) (lf 101715631349911) (lf 101715631349911)) (node (lf 3691405347) (lf 900814488306286620) (lf 3691405347) (lf 3691405347)) (node (lf 5436448781) (lf 8634040102376557953088) (lf 5436448781) (lf 5436448781)) (node (lf 1657386792662138928) (lf 855765298966937620) (lf 1657386792662138928) (lf 1657386792662138928)))) (node (node (node (lf 1335443) (lf 3326211) (lf 8781442903887011250214) (lf 1335443)) (node (lf 1008911880453079184) (lf 1026920777309929483) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 105016045559979) (lf 1026943867054456860) (lf 105016045559979) (lf 105016045559979)) (node (lf 66526963769417) (lf 8634112172065223917654) (lf 66526963769417) (lf 66526963769417))) (node (node (lf 139275) (lf 3391789) (lf 111057654448202) (lf 139275)) (node (lf 11879637129) (lf 1053965467167572064) (lf 11879637129) (lf 11879637129)) (node (lf 9445602264933595545776) (lf 7896107282434980642868) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1876069) (lf 738665111585325064) (lf 1876069) (lf 1876069))) (node (node (lf 29139004465171) (lf 3195229) (lf 29139004465171) (lf 29139004465171)) (node (lf 4228259887) (lf 8412580072309605793816) (lf 4228259887) (lf 4228259887)) (node (lf 44535120453641) (lf 8486511180285328752694) (lf 44535120453641) (lf 44535120453641)) (node (lf 1071986469458690250) (lf 693631314334793740) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 85232590957989897410068490) (lf 98965106622492) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 169328347742228) (lf 981883680853491740) (lf 169328347742228) (lf 169328347742228)) (node (lf 16040714439) (lf 1008916274136842312) (lf 16040714439) (lf 16040714439)) (node (lf 811059) (lf 828753600967917590) (lf 811059) (lf 811059)))) (node (node (node (lf 10000343173) (lf 3326221) (lf 828759099868315690) (lf 10000343173)) (node (lf 12013887651) (lf 105558217064459) (lf 12013887651) (lf 12013887651)) (node (lf 12953559221) (lf 837764093791649836) (lf 12953559221) (lf 12953559221)) (node (lf 794715) (lf 8855464099248444571744) (lf 794715) (lf 794715))) (node (node (lf 1433735) (lf 3408183) (lf 1433735) (lf 1433735)) (node (lf 58827831861283) (lf 1117021359509012586) (lf 58827831861283) (lf 58827831861283)) (node (lf 15235342531) (lf 8855401024664405458996) (lf 15235342531) (lf 15235342531)) (node (lf 129757741613220) (lf 855785093397463048) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 84023517546404981246148614) (lf 3162479) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 16040452263) (lf 1026904284635693080) (lf 16040452263) (lf 16040452263)) (node (lf 110514274869385) (lf 1080966172667117626) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129856897103) (lf 792710506137124876) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 2214830101) (lf 131948911755275) (lf 2214830101) (lf 2214830101)) (node (lf 11437512784544503578662) (lf 864793387331960860) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123709085524113) (lf 8634085142770878251080) (lf 123709085524113) (lf 123709085524113)) (node (lf 7986667575) (lf 909809594007109654) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1237127) (lf 3277079) (lf 891817192172601406) (lf 1237127)) (node (lf 125905692565667) (lf 1117002667811340360) (lf 125905692565667) (lf 125905692565667)) (node (lf 12953575611) (lf 8043744281021662281772) (lf 12953575611) (lf 12953575611)) (node (lf 14698602703) (lf 5534689829625983565832) (lf 14698602703) (lf 14698602703))) (node (node (lf 5436219409) (lf 3522881) (lf 5436219409) (lf 5436219409)) (node (lf 1417261) (lf 1116976278524887064) (lf 1417261) (lf 1417261)) (node (lf 13490495621) (lf 9150666023434607001652) (lf 13490495621) (lf 13490495621)) (node (lf 135805189808295) (lf 8781541966586139164680) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 48929945346069) (lf 3449251) (lf 48929945346069) (lf 48929945346069)) (node (lf 132504104607919) (lf 8855419023669752184856) (lf 132504104607919) (lf 132504104607919)) (node (lf 99740291179273090748661770) (lf 900825483691229248) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175194319) (lf 7305586274501646270484) (lf 16175194319) (lf 16175194319))) (node (node (lf 1302683) (lf 1026915282100977708) (lf 1302683) (lf 1302683)) (node (lf 135801968320663) (lf 1035933474257109020) (lf 135801968320663) (lf 135801968320663)) (node (lf 1728707) (lf 1026940568519524428) (lf 1728707) (lf 1728707)) (node (lf 17181909238) (lf 765696606027989018) (lf 17181909238) (lf 17181909238))))) (node (node (node (node (lf 548875) (lf 17249018081) (lf 765702102512386084) (lf 548875)) (node (lf 87046201075363972919787536) (lf 1080962874132037643) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 16711622837) (lf 981902372551442460) (lf 16711622837) (lf 16711622837)) (node (lf 14430134423) (lf 8412697199984778100822) (lf 14430134423) (lf 14430134423))) (node (node (lf 614411) (lf 3162407) (lf 891820484265033796) (lf 614411)) (node (lf 12282290339) (lf 1008926172358901850) (lf 12282290339) (lf 12282290339)) (node (lf 106115691421873) (lf 8043618184630142189620) (lf 106115691421873) (lf 106115691421873)) (node (lf 7181492323) (lf 6272586614173472079880) (lf 7181492323) (lf 7181492323))) (node (node (lf 10403094675) (lf 3244369) (lf 10403094675) (lf 10403094675)) (node (lf 103915728511117) (lf 8855256894083166552088) (lf 103915728511117) (lf 103915728511117)) (node (lf 7896134315035445444742) (lf 8043744286519220420662) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 58830516477995) (lf 7674512144379207122956) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 101715631349897) (lf 1026904286984699928) (lf 101715631349897) (lf 101715631349897)) (node (lf 12148170915) (lf 1008900880973791260) (lf 12148170915) (lf 12148170915)) (node (lf 7449747535) (lf 8486484164185122619456) (lf 7449747535) (lf 7449747535)) (node (lf 132507057660081) (lf 7674755343157132083220) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 1089541) (lf 3547567) (lf 909828290939273254) (lf 1089541)) (node (lf 2617548835) (lf 1080963973643681803) (lf 2617548835) (lf 2617548835)) (node (lf 105015911276715) (lf 1117015860944044060) (lf 105015911276715) (lf 105015911276715)) (node (lf 12691792317210438467608) (lf 8486511200076538052698) (lf 12691792317210438467608) (lf 12691792317210438467608))) (node (node (lf 253963) (lf 3178801) (lf 253963) (lf 253963)) (node (lf 12416491657) (lf 1117015861950873696) (lf 12416491657) (lf 12416491657)) (node (lf 9445602263833815416992) (lf 9150485879449511854132) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1603338648727339076) (lf 7305658325498614562824) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 99516071190675) (lf 3424613) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449468971) (lf 900803493458673688) (lf 7449468971) (lf 7449468971)) (node (lf 48933703852101) (lf 8855473083357955145782) (lf 48933703852101) (lf 48933703852101)) (node (lf 1071985919098699946) (lf 738667310608580620) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 120409073868947) (lf 105557411463179) (lf 120409073868947) (lf 120409073868947)) (node (lf 103916265447573) (lf 1080962874132037660) (lf 103916265447573) (lf 103916265447573)) (node (lf 53331750395977) (lf 1080973869248512072) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023635) (lf 7305703369191469744150) (lf 2023635) (lf 2023635)))) (node (node (node (lf 11074117765) (lf 3260687) (lf 101166479114282) (lf 11074117765)) (node (lf 29140078338083) (lf 1008911878707740736) (lf 29140078338083) (lf 29140078338083)) (node (lf 1564735) (lf 8412580083304722071596) (lf 1564735) (lf 1564735)) (node (lf 794653) (lf 9150621013826612281444) (lf 794653) (lf 794653))) (node (node (lf 1695919) (lf 3440955) (lf 1695919) (lf 1695919)) (node (lf 102816082665643) (lf 819738698689249304) (lf 102816082665643) (lf 102816082665643)) (node (lf 1613893) (lf 8634058110177997701172) (lf 1613893) (lf 1613893)) (node (lf 57731273252903) (lf 101164197281800) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 118207768879251) (lf 3342703) (lf 118207768879251) (lf 118207768879251)) (node (lf 62126769446959) (lf 1116976278525280280) (lf 62126769446959) (lf 62126769446959)) (node (lf 936859236700815496) (lf 8265123232001670463546) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 13503521126143666995246) (lf 7305766414088694906892) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 2214846491) (lf 819749693805658123) (lf 2214846491) (lf 2214846491)) (node (lf 101717107957927) (lf 981886979388424220) (lf 101717107957927) (lf 101717107957927)) (node (lf 1008921229322158224) (lf 9150611991234194735176) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16712130743) (lf 7305631313796454940698) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 40133852209157) (lf 3162395) (lf 936856486981271620) (lf 40133852209157)) (node (lf 15369347237) (lf 125351037075467) (lf 15369347237) (lf 15369347237)) (node (lf 12953575599) (lf 8265123224305089069100) (lf 12953575599) (lf 12953575599)) (node (lf 1794207) (lf 7305577260705321746440) (lf 1794207) (lf 1794207))) (node (node (lf 14026940557) (lf 3227973) (lf 14026940557) (lf 14026940557)) (node (lf 26941055082509) (lf 8412490000317058220056) (lf 26941055082509) (lf 26941055082509)) (node (lf 1630279) (lf 8412553067204515938358) (lf 1630279) (lf 1630279)) (node (lf 1108012517094375590) (lf 936823496263729160) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 18143619751945) (lf 3187075) (lf 18143619751945) (lf 18143619751945)) (node (lf 132504104607917) (lf 8855446045267516456984) (lf 132504104607917) (lf 132504104607917)) (node (lf 119860593516738) (lf 8855337980866691924032) (lf 119860593516738) (lf 119860593516738)) (node (lf 131407411994799) (lf 828747003763834900) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1318945) (lf 1080958476085461003) (lf 1318945) (lf 1318945)) (node (lf 9076626847213796245654) (lf 963880277192015900) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14430134419) (lf 1117012562409111628) (lf 14430134419) (lf 14430134419)) (node (lf 17181909176) (lf 84669375381530) (lf 17181909176) (lf 17181909176))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17248821441) (lf 792723701350400036) (lf 77978150488493595035746308)) (node (lf 123708011454623) (lf 100064618446902) (lf 123708011454623) (lf 123708011454623)) (node (lf 9150449853405433594008) (lf 1053959967663112220) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 16577650839) (lf 8412724221582542372950) (lf 16577650839) (lf 16577650839))) (node (node (lf 81000833945388945089052676) (lf 3309863) (lf 1071964470836396100) (lf 81000833945388945089052676)) (node (lf 15503646887) (lf 1035947770123173978) (lf 15503646887) (lf 15503646887)) (node (lf 141300197744801) (lf 864790089602433076) (lf 141300197744801) (lf 141300197744801)) (node (lf 15369789635) (lf 693629115311538184) (lf 15369789635) (lf 15369789635))) (node (node (lf 12013723795) (lf 3359063) (lf 12013723795) (lf 12013723795)) (node (lf 6936768500368374268044) (lf 8264979098121896673304) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8486466157489704943750) (lf 8855401025763917086774) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1630361895557480490) (lf 828744804203675660) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 828746454143238280) (lf 1053925884748972056) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12282388627) (lf 1080958476085461020) (lf 12282388627) (lf 12282388627)) (node (lf 14027448523) (lf 8412724209487914467392) (lf 14027448523) (lf 14027448523)) (node (lf 1085498367919390896) (lf 7453178242589612261398) (lf 1085498367919390896) (lf 1085498367919390896)))) (node (node (node (lf 4630585349) (lf 3227913) (lf 1071957877524906022) (lf 4630585349)) (node (lf 6644097059) (lf 1026922978682372154) (lf 6644097059) (lf 6644097059)) (node (lf 855787295844221098) (lf 1053968763756265500) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1794139) (lf 8486529214475047567450) (lf 1794139) (lf 1794139))) (node (node (lf 647199) (lf 3309873) (lf 647199) (lf 647199)) (node (lf 96768164659336) (lf 1053967664244621323) (lf 96768164659336) (lf 96768164659336)) (node (lf 5570601027) (lf 1026919677798481972) (lf 5570601027) (lf 5570601027)) (node (lf 1603338648727093284) (lf 828755799051681800) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 10268876933) (lf 3457383) (lf 10268876933) (lf 10268876933)) (node (lf 11879702699) (lf 8412616101106624823320) (lf 11879702699) (lf 11879702699)) (node (lf 48933166948361) (lf 8412580091001303466042) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175177957) (lf 7305658327697637818380) (lf 16175177957) (lf 16175177957))) (node (node (lf 119859250946194) (lf 119855827861532) (lf 119859250946194) (lf 119859250946194)) (node (lf 846777897163571348) (lf 100060658843676) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 101553310987325458780586000) (lf 8486466154184659615816) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1728691) (lf 101165136805910) (lf 1728691) (lf 1728691)))) (node (node (node (lf 13221798021) (lf 3178773) (lf 891806191687614506) (lf 13221798021)) (node (lf 55528357404677) (lf 963880280480464968) (lf 55528357404677) (lf 55528357404677)) (node (lf 35738356211743) (lf 963864884029259820) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101288655) (lf 9150666050922397696102) (lf 15101288655) (lf 15101288655))) (node (node (lf 2214731789) (lf 3244351) (lf 2214731789) (lf 2214731789)) (node (lf 129205167038635) (lf 83567984214040) (lf 129205167038635) (lf 129205167038635)) (node (lf 11953832472922519257092) (lf 8486511179185817124916) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 108203214782563847118798886) (lf 855758701897170952) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 6715326495144419672198) (lf 3539313) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 62126769446929) (lf 8486466127796380549144) (lf 62126769446929) (lf 62126769446929)) (node (lf 114362699776136) (lf 9150566947541339553850) (lf 114362699776136) (lf 114362699776136)) (node (lf 13503516619794991923246) (lf 891789699013197836) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 4228112411) (lf 94563100622855) (lf 4228112411) (lf 4228112411)) (node (lf 101717107859607) (lf 1053944574500093980) (lf 101717107859607) (lf 101717107859607)) (node (lf 1080987069898621072) (lf 9150666034429723279432) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 16577781975) (lf 6272640667264605274138) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 9740205143286557491204) (lf 3293467) (lf 108863999901766) (lf 9740205143286557491204)) (node (lf 99517413499013) (lf 131950455947340) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819325111) (lf 8855419034664868462636) (lf 12819325111) (lf 12819325111)) (node (lf 1843297) (lf 5682272789415183171592) (lf 1843297) (lf 1843297))) (node (node (lf 11879587985) (lf 3211591) (lf 11879587985) (lf 11879587985)) (node (lf 1351106279510409228) (lf 810731500911099928) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 98530627489893313900199942) (lf 8633941017687197483062) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500755045) (lf 5534689831825006821388) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10330573015638421454868) (lf 123154362793995) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 16174686353) (lf 8855464059666025971736) (lf 16174686353) (lf 16174686353)) (node (lf 1053962173398212802) (lf 1026926274868248640) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040911023) (lf 828750302298767380) (lf 16040911023) (lf 16040911023))) (node (node (lf 53328528793625) (lf 900818890580885556) (lf 53328528793625) (lf 53328528793625)) (node (lf 12416639157) (lf 1035937872303685660) (lf 12416639157) (lf 12416639157)) (node (lf 1720516) (lf 1080987063388209228) (lf 1720516) (lf 1720516)) (node (lf 17181802684) (lf 747685506053357600) (lf 17181802684) (lf 17181802684)))))) (node (node (node (node (node (lf 90117) (lf 1958079) (lf 882793493800976416) (lf 90117)) (node (lf 35736342700049) (lf 981883680853491719) (lf 35736342700049) (lf 35736342700049)) (node (lf 136902151184567) (lf 119852807847964) (lf 136902151184567) (lf 136902151184567)) (node (lf 48934106587207) (lf 1117018059967332428) (lf 48934106587207) (lf 48934106587207))) (node (node (lf 110511187435657) (lf 3277089) (lf 12348883032) (lf 110511187435657)) (node (lf 1368103) (lf 1008923973335646294) (lf 1368103) (lf 1368103)) (node (lf 7084410014100092207262) (lf 8634112148975479734316) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 17248821457) (lf 828744803935240200) (lf 17248821457) (lf 17248821457))) (node (node (lf 1543675923) (lf 3457353) (lf 1543675923) (lf 1543675923)) (node (lf 103915460059301) (lf 8855247886883911794712) (lf 103915460059301) (lf 103915460059301)) (node (lf 113812943986883) (lf 963870381587398710) (lf 113812943986883) (lf 113812943986883)) (node (lf 66528037642341) (lf 6272559594774731063308) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 84122774184073) (lf 819738704125280280) (lf 84122774184073) (lf 84122774184073)) (node (lf 3959857203) (lf 810742494416699420) (lf 3959857203) (lf 3959857203)) (node (lf 42336231399437) (lf 8265105220901695832128) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856716849) (lf 7305676346494193844244) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 1204359) (lf 3252619) (lf 828755801064947750) (lf 1204359)) (node (lf 864779649745617040) (lf 1008906381149601846) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1414164371814563866) (lf 1053962166686400540) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 66526426882121) (lf 8486529212276024311894) (lf 66526426882121) (lf 66526426882121))) (node (node (lf 94567664820356) (lf 3260715) (lf 108858631192646) (lf 94567664820356)) (node (lf 12416508069) (lf 1026943869403299936) (lf 12416508069) (lf 12416508069)) (node (lf 141300197695665) (lf 8486367063997741006900) (lf 141300197695665) (lf 141300197695665)) (node (lf 15772442819) (lf 720650714149552136) (lf 15772442819) (lf 15772442819))) (node (node (lf 1220629) (lf 3440987) (lf 1220629) (lf 1220629)) (node (lf 1433647) (lf 7896071238244798824472) (lf 1433647) (lf 1433647)) (node (lf 40136939708425) (lf 8855419040162426601526) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407411962027) (lf 828747003226963980) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 50031738724379) (lf 94567060045852) (lf 50031738724379) (lf 50031738724379)) (node (lf 169328347856932) (lf 900818886352863260) (lf 169328347856932) (lf 169328347856932)) (node (lf 1695947) (lf 8634112159970596012096) (lf 1695947) (lf 1695947)) (node (lf 974931) (lf 720658410730946582) (lf 974931) (lf 974931)))) (node (node (node (lf 4630683653) (lf 3195149) (lf 909818391173873702) (lf 4630683653)) (node (lf 11476983971) (lf 900825483422728199) (lf 11476983971) (lf 11476983971)) (node (lf 12953559227) (lf 8043591158634331406380) (lf 12953559227) (lf 12953559227)) (node (lf 14698504347) (lf 9150666044325327929434) (lf 14698504347) (lf 14698504347))) (node (node (lf 1433745) (lf 3473717) (lf 1433745) (lf 1433745)) (node (lf 25841543503907) (lf 1117019160485757030) (lf 25841543503907) (lf 25841543503907)) (node (lf 15235326147) (lf 8265105214304626065460) (lf 15235326147) (lf 15235326147)) (node (lf 129757741858980) (lf 7453277314084833198088) (lf 129757741858980) (lf 129757741858980))) (node (node (lf 47832447000599) (lf 3391851) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819226795) (lf 963853888912982040) (lf 12819226795) (lf 12819226795)) (node (lf 57730333745161) (lf 1008908577555447866) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129856929895) (lf 7305676342096147333132) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 15944730714125) (lf 128649974218759) (lf 15944730714125) (lf 15944730714125)) (node (lf 34638307680295) (lf 1035927976698888220) (lf 34638307680295) (lf 34638307680295)) (node (lf 132505178595529) (lf 9150566955237920948296) (lf 132505178595529) (lf 132505178595529)) (node (lf 8121147447) (lf 882787996242837526) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 319495) (lf 3162391) (lf 891809489148756016) (lf 319495)) (node (lf 12148056227) (lf 1035937874518523976) (lf 12148056227) (lf 12148056227)) (node (lf 106115691405495) (lf 1053936877918847020) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101255839) (lf 7674476113383164837896) (lf 15101255839) (lf 15101255839))) (node (node (lf 5435957257) (lf 3408193) (lf 5435957257) (lf 5435957257)) (node (lf 1053944579064430763) (lf 1035911484024258584) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 125907571876035) (lf 9150611980239078457396) (lf 125907571876035) (lf 125907571876035)) (node (lf 135805726941383) (lf 7674737322161552801800) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1253401) (lf 3375481) (lf 1253401) (lf 1253401)) (node (lf 132503030849709) (lf 8412697165899917639704) (lf 132503030849709) (lf 132503030849709)) (node (lf 58829979623499) (lf 8634103149472806371386) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175194343) (lf 5682272796012252938260) (lf 16175194343) (lf 16175194343))) (node (node (lf 1319071) (lf 981879282806915083) (lf 1319071) (lf 1319071)) (node (lf 105015642742935) (lf 981890277923356700) (lf 105015642742935) (lf 105015642742935)) (node (lf 12470404365078690807826) (lf 1053959967663112268) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 206716307161192) (lf 7305676349792728727578) (lf 206716307161192) (lf 206716307161192))))) (node (node (node (node (lf 155655) (lf 2105569) (lf 828753601907441700) (lf 155655)) (node (lf 87046200935750735069642768) (lf 1026919677798285323) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 106115288703129) (lf 128649974611996) (lf 106115288703129) (lf 106115288703129)) (node (lf 103367511405016791359471638) (lf 1080992560946430028) (lf 103367511405016791359471638) (lf 103367511405016791359471638))) (node (node (lf 106507) (lf 3195173) (lf 891817186803892286) (lf 106507)) (node (lf 10847144912192639614982) (lf 1080981567373705302) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 175926223028256) (lf 8264961099116549947444) (lf 175926223028256) (lf 175926223028256)) (node (lf 6913040483) (lf 675614717875765256) (lf 6913040483) (lf 6913040483))) (node (node (lf 5570256915) (lf 3342667) (lf 5570256915) (lf 5570256915)) (node (lf 103915728511141) (lf 8412535036313332006936) (lf 103915728511141) (lf 103915728511141)) (node (lf 127008023060679) (lf 1035927976699068470) (lf 127008023060679) (lf 127008023060679)) (node (lf 13282160193960349040712) (lf 7231790286609372577804) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 101715094462601) (lf 963853892201398296) (lf 101715094462601) (lf 101715094462601)) (node (lf 3691405331) (lf 94563100622876) (lf 3691405331) (lf 3691405331)) (node (lf 1695823) (lf 8855401031261475225664) (lf 1695823) (lf 1695823)) (node (lf 1657386792661942320) (lf 7453376399873705295892) (lf 1657386792661942320) (lf 1657386792661942320)))) (node (node (node (lf 1597587) (lf 3449251) (lf 855785095410728998) (lf 1597587)) (node (lf 8265006124671624741008) (lf 1035927978913873974) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 105016045559963) (lf 1035951066443415580) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332287234073) (lf 8855473100950141190230) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 253969) (lf 3440941) (lf 1071967769371410506) (lf 253969)) (node (lf 12416508041) (lf 1053965465221333003) (lf 12416508041) (lf 12416508041)) (node (lf 9445602264933595545760) (lf 8043681235024925491252) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 57731139264549) (lf 738665112659066888) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 29139004497941) (lf 3318163) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449485359) (lf 8486367048604578218008) (lf 7449485359) (lf 7449485359)) (node (lf 57730333745223) (lf 8486529194683838267446) (lf 57730333745223) (lf 57730333745223)) (node (lf 1071986469458690218) (lf 6051252709085342334988) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 102815008776339) (lf 98959536390155) (lf 102815008776339) (lf 102815008776339)) (node (lf 101716973740181) (lf 1008905279020367900) (lf 101716973740181) (lf 101716973740181)) (node (lf 1958095) (lf 1026930672914759752) (lf 1958095) (lf 1958095)) (node (lf 679987) (lf 747680007421476886) (lf 679987) (lf 679987)))) (node (node (node (lf 11074084997) (lf 3162383) (lf 792726998811541546) (lf 11074084997)) (node (lf 15235113123) (lf 981890277923356679) (lf 15235113123) (lf 15235113123)) (node (lf 12953559213) (lf 8043618180232095678508) (lf 12953559213) (lf 12953559213)) (node (lf 745549) (lf 8634112177562782056544) (lf 745549) (lf 745549))) (node (node (lf 1695879) (lf 3522871) (lf 1695879) (lf 1695879)) (node (lf 90067113590792198824411146) (lf 1117024658043895920) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14161633475) (lf 8265123228703135580212) (lf 14161633475) (lf 14161633475)) (node (lf 1892455) (lf 882806691161735176) (lf 1892455) (lf 1892455))) (node (node (lf 84023517546408279848181766) (lf 3244399) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 16040583343) (lf 1035911484024651800) (lf 16040583343) (lf 16040583343)) (node (lf 114912455614601) (lf 8043744288718243676218) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129856897071) (lf 792710507210866700) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 2214830093) (lf 136348502523932) (lf 2214830093) (lf 2214830093)) (node (lf 11437512784544503578646) (lf 900822184887795740) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 132505178546321) (lf 9150593976835685220424) (lf 132505178546321) (lf 132505178546321)) (node (lf 2040055) (lf 82470352125974) (lf 2040055) (lf 2040055)))) (node (node (node (lf 1368199) (lf 3293463) (lf 104465953390654) (lf 1368199)) (node (lf 125906229436579) (lf 119852807847947) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115691372719) (lf 8265105209906579554348) (lf 106115691372719) (lf 106115691372719)) (node (lf 1794263) (lf 5682263782215928414216) (lf 1794263) (lf 1794263))) (node (node (lf 9731940489) (lf 3547567) (lf 9731940489) (lf 9731940489)) (node (lf 26941055131685) (lf 774702703892070424) (lf 26941055131685) (lf 26941055131685)) (node (lf 125907571875973) (lf 837769591349788726) (lf 125907571875973) (lf 125907571875973)) (node (lf 1108016365720846534) (lf 909801897425715208) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 18143619768329) (lf 3473785) (lf 18143619768329) (lf 18143619768329)) (node (lf 12953460909) (lf 8412724187497681911832) (lf 12953460909) (lf 12953460909)) (node (lf 99740291233317385788735498) (lf 7896107289032050409536) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194287) (lf 675621313871790100) (lf 16175194287) (lf 16175194287))) (node (node (lf 12819095703) (lf 1026915279751708683) (lf 12819095703) (lf 12819095703)) (node (lf 7010591510958326464662) (lf 1053947873035026460) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728659) (lf 1035947767908483148) (lf 1728659) (lf 1728659)) (node (lf 140754200477880) (lf 101165405372442) (lf 140754200477880) (lf 140754200477880))))) (node (node (node (node (lf 286739) (lf 17249018049) (lf 765702103586127908) (lf 286739)) (node (lf 87046201075363972785569808) (lf 1116991672695062580) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 12953526425) (lf 1008923970718318620) (lf 12953526425) (lf 12953526425)) (node (lf 118211661586583) (lf 8486484176279750525014) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 1155085) (lf 3211559) (lf 891820485338775620) (lf 1155085)) (node (lf 15503515811) (lf 1026940568519524359) (lf 15503515811) (lf 15503515811)) (node (lf 106115691389105) (lf 8412553066105004310580) (lf 106115691389105) (lf 106115691389105)) (node (lf 7181459523) (lf 6493947543058389352456) (lf 7181459523) (lf 7181459523))) (node (node (lf 12013707411) (lf 3293521) (lf 12013707411) (lf 12013707411)) (node (lf 130304007577741) (lf 837753098675372056) (lf 130304007577741) (lf 130304007577741)) (node (lf 8486430125394151096454) (lf 8265105215404137693238) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1630363545429098570) (lf 666609716570521612) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 6789122479188201341064) (lf 1026904284635267083) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12148170899) (lf 1026915279751708700) (lf 12148170899) (lf 12148170899)) (node (lf 5302214727) (lf 8634058116775067467840) (lf 5302214727) (lf 5302214727)) (node (lf 141303419117745) (lf 936830092259754004) (lf 141303419117745) (lf 141303419117745)))) (node (node (node (lf 872488965) (lf 3383707) (lf 936849888703545382) (lf 872488965)) (node (lf 2885984291) (lf 1116992772206690358) (lf 2885984291) (lf 2885984291)) (node (lf 105015911276699) (lf 1035953265466703900) (lf 105015911276699) (lf 105015911276699)) (node (lf 12691900407449987498008) (lf 8634085152666482901082) (lf 12691900407449987498008) (lf 12691900407449987498008))) (node (node (lf 385035) (lf 3211569) (lf 385035) (lf 385035)) (node (lf 12416589961) (lf 1117015860944044043) (lf 12416589961) (lf 12416589961)) (node (lf 1597507) (lf 963869282075770932) (lf 1597507) (lf 1597507)) (node (lf 1603338648727339044) (lf 747672310840082440) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 10268876947) (lf 3457381) (lf 10268876947) (lf 10268876947)) (node (lf 4228243495) (lf 7896107267041817853976) (lf 4228243495) (lf 4228243495)) (node (lf 57729796874309) (lf 864793388137316410) (lf 57729796874309) (lf 57729796874309)) (node (lf 16175177963) (lf 738667311682322444) (lf 16175177963) (lf 16175177963))) (node (node (lf 102265185853586) (lf 109960223064092) (lf 102265185853586) (lf 102265185853586)) (node (lf 101716973625493) (lf 837769590141796380) (lf 101716973625493) (lf 101716973625493)) (node (lf 62127843418185) (lf 8043744296414825070664) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023603) (lf 792716003695263766) (lf 2023603) (lf 2023603)))) (node (node (node (lf 13221601413) (lf 3293455) (lf 7453340383171314171946) (lf 13221601413)) (node (lf 55528357404707) (lf 1035933474257108999) (lf 55528357404707) (lf 55528357404707)) (node (lf 35738356244535) (lf 900814488574951468) (lf 35738356244535) (lf 35738356244535)) (node (lf 630813) (lf 8855491123045232099428) (lf 630813) (lf 630813))) (node (node (lf 927837191354318982) (lf 3473723) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129204361732267) (lf 837753097467166744) (lf 129204361732267) (lf 129204361732267)) (node (lf 55530236715075) (lf 8855419039062914973748) (lf 55530236715075) (lf 55530236715075)) (node (lf 56631493189671) (lf 101164197412872) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 100615985504407) (lf 3441009) (lf 100615985504407) (lf 100615985504407)) (node (lf 35737416605713) (lf 8043744270026546003992) (lf 35737416605713) (lf 35737416605713)) (node (lf 936859236700815496) (lf 8412697184591615311930) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 110620845065368920025317422) (lf 7305793435686459179020) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 2214846487) (lf 837764092583575563) (lf 2214846487) (lf 2214846487)) (node (lf 101717107957911) (lf 1008908577555300380) (lf 101717107957911) (lf 101717107957911)) (node (lf 1080978823360086160) (lf 8634112164368642523208) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 2023655) (lf 720660609754202138) (lf 2023655) (lf 2023655)))) (node (node (node (lf 9739988966106397196292) (lf 3195163) (lf 107764488273988) (lf 9739988966106397196292)) (node (lf 12148056197) (lf 126452897726540) (lf 12148056197) (lf 12148056197)) (node (lf 12953575583) (lf 8412697176895033917484) (lf 12953575583) (lf 12953575583)) (node (lf 1761487) (lf 7674512142180183867400) (lf 1761487) (lf 1761487))) (node (node (lf 10805715081) (lf 3260741) (lf 10805715081) (lf 10805715081)) (node (lf 1351106279510458404) (lf 8633850929201975492632) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 47834058006599) (lf 8633913996089433210934) (lf 47834058006599) (lf 47834058006599)) (node (lf 1108016365720617126) (lf 74773770731528) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 48930482233365) (lf 3219847) (lf 48930482233365) (lf 48930482233365)) (node (lf 132503030833297) (lf 9150593950447406153752) (lf 132503030833297) (lf 132503030833297)) (node (lf 128656686538946) (lf 963875879145537600) (lf 128656686538946) (lf 128656686538946)) (node (lf 16040943823) (lf 7305604288900155785236) (lf 16040943823) (lf 16040943823))) (node (node (lf 18144022470681) (lf 1116987274648551468) (lf 18144022470681) (lf 18144022470681)) (node (lf 9076653869361651826838) (lf 981894675969933340) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14698569923) (lf 1026943867054456908) (lf 14698569923) (lf 14698569923)) (node (lf 2105581) (lf 828753601639006240) (lf 2105581) (lf 2105581))))) (node (node (node (node (lf 1106053) (lf 3162371) (lf 101166076461092) (lf 1106053)) (node (lf 106113677861009) (lf 100060658843659) (lf 106113677861009) (lf 106113677861009)) (node (lf 1531963) (lf 1080981565829988380) (lf 1531963) (lf 1531963)) (node (lf 1108003719927611542) (lf 8486511197877514797142) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 81000834017446539126980612) (lf 3326247) (lf 909835983359918150) (lf 81000834017446539126980612)) (node (lf 127005875298467) (lf 1053962166686400523) (lf 127005875298467) (lf 127005875298467)) (node (lf 106115557171377) (lf 7896071253637961613364) (lf 106115557171377) (lf 106115557171377)) (node (lf 15369789603) (lf 693629116385280008) (lf 15369789603) (lf 15369789603))) (node (node (lf 14161207443) (lf 3178841) (lf 14161207443) (lf 14161207443)) (node (lf 8707709976289488486564) (lf 8412553050711841521688) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1646665) (lf 8265123229802647207990) (lf 1646665) (lf 1646665)) (node (lf 13355938164155175485482) (lf 7305586270103599759372) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 828750302635278472) (lf 1053925882802143243) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12550824099) (lf 1116987273641295900) (lf 12550824099) (lf 12550824099)) (node (lf 14027448519) (lf 8634085138372831739968) (lf 14027448519) (lf 14027448519)) (node (lf 9445818464107209818288) (lf 693636811892932630) (lf 9445818464107209818288) (lf 9445818464107209818288)))) (node (node (node (lf 1409392645) (lf 3260681) (lf 882796792335859750) (lf 1409392645)) (node (lf 11208532131) (lf 1026922976333217803) (lf 11208532131) (lf 11208532131)) (node (lf 855787295844221082) (lf 1080990361923141660) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6107521051) (lf 8855464095949909688410) (lf 6107521051) (lf 6107521051))) (node (node (lf 647215) (lf 3326257) (lf 647215) (lf 647215)) (node (lf 101166211170440) (lf 1080989263955099748) (lf 101166211170440) (lf 101166211170440)) (node (lf 5033746499) (lf 1035926877187440692) (lf 5033746499) (lf 5033746499)) (node (lf 130307497681093) (lf 7305676339897124077576) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 12147957909) (lf 3228009) (lf 12147957909) (lf 12147957909)) (node (lf 11879702695) (lf 8486403077401597247512) (lf 11879702695) (lf 11879702695)) (node (lf 57729259970569) (lf 8855301948771138011194) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175177901) (lf 7453232280287582666764) (lf 16175177901) (lf 16175177901))) (node (node (lf 981886983952621714) (lf 123154362794012) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 828761849185206420) (lf 963870381587218460) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 101553901283135817486237712) (lf 8634040106774604464200) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 135255098540210) (lf 101165136936982) (lf 135255098540210) (lf 135255098540210)))) (node (node (node (lf 7231862348606289805445) (lf 3195157) (lf 909820590197129258) (lf 7231862348606289805445)) (node (lf 55528894275589) (lf 981894678989979720) (lf 55528894275589) (lf 55528894275589)) (node (lf 96111964126363120197550110) (lf 981879282807177260) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1843419) (lf 5460866824533992112136) (lf 1843419) (lf 1843419))) (node (node (lf 3288473613) (lf 3277119) (lf 3288473613) (lf 3288473613)) (node (lf 129204361715875) (lf 963853888912588824) (lf 129204361715875) (lf 129204361715875)) (node (lf 97926681079912863791333380) (lf 8634085131775761973300) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214755541699262988326) (lf 7305793433487435923464) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 7895918115861830975622) (lf 3359091) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11215908654132681342992) (lf 8634040080386325397528) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1663051) (lf 8412724206189379584058) (lf 1663051) (lf 1663051)) (node (lf 132507192090855) (lf 8781541968785162420236) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 4228112407) (lf 94567060308012) (lf 4228112407) (lf 4228112407)) (node (lf 135802102669479) (lf 1080966172666970140) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728595) (lf 981902372551442508) (lf 1728595) (lf 1728595)) (node (lf 16577781943) (lf 828753601236353050) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 9740205143287027277830) (lf 3326235) (lf 108864000032838) (lf 9740205143287027277830)) (node (lf 125906229502117) (lf 131948912148491) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819325103) (lf 9150566939844758159404) (lf 12819325103) (lf 12819325103)) (node (lf 6510288977) (lf 5903633718300100444168) (lf 6510288977) (lf 6510288977))) (node (node (lf 14027071633) (lf 3227975) (lf 14027071633) (lf 14027071633)) (node (lf 97318390292645) (lf 7896017195049270280216) (lf 97318390292645) (lf 97318390292645)) (node (lf 98531217785703672605851654) (lf 900819986133090358) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273498697) (lf 5682263784414951669772) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10330573011789929414664) (lf 136348502523915) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 132504104607889) (lf 8634112137980363456536) (lf 132504104607889) (lf 132504104607889)) (node (lf 44535388921925) (lf 1035933474257207360) (lf 44535388921925) (lf 44535388921925)) (node (lf 8855513644349823500462) (lf 720657310145576980) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 18143888220177) (lf 900818886352863243) (lf 18143888220177) (lf 18143888220177)) (node (lf 101717107974297) (lf 1053952271081603100) (lf 101717107974297) (lf 101717107974297)) (node (lf 1720468) (lf 1117015860944044108) (lf 1720468) (lf 1720468)) (node (lf 17249001711) (lf 101165807894560) (lf 17249001711) (lf 17249001711)))))) (node (node (node (node (node (lf 155653) (lf 140753999085758) (lf 891800693055733792) (lf 155653)) (node (lf 53328528744465) (lf 981883680853491723) (lf 53328528744465) (lf 53328528744465)) (node (lf 12416639129) (lf 123151745384476) (lf 12416639129) (lf 12416639129)) (node (lf 48934106488855) (lf 1053968763756265548) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 13490069641) (lf 3293473) (lf 130854232637544) (lf 13490069641)) (node (lf 56628540203047) (lf 1026938371845161046) (lf 56628540203047) (lf 56628540203047)) (node (lf 1581121) (lf 8855473077860397006892) (lf 1581121) (lf 1581121)) (node (lf 15101206689) (lf 7010438362724686807048) (lf 15101206689) (lf 15101206689))) (node (node (lf 1812111379) (lf 3162443) (lf 1812111379) (lf 1812111379)) (node (lf 95119232770189) (lf 6863008534118911098904) (lf 95119232770189) (lf 95119232770189)) (node (lf 118210990497987) (lf 981884780365316150) (lf 118210990497987) (lf 118210990497987)) (node (lf 62129454227529) (lf 6493920523659648335884) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 101715094462613) (lf 864774695634010119) (lf 101715094462613) (lf 101715094462613)) (node (lf 3557187603) (lf 819749693805658140) (lf 3557187603) (lf 3557187603)) (node (lf 5436448837) (lf 8412679173491640680512) (lf 5436448837) (lf 5436448837)) (node (lf 62129454063665) (lf 101165002588180) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 1335431) (lf 3260675) (lf 7453250308979743342630) (lf 1335431)) (node (lf 1008894837821472912) (lf 1008906378532012043) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1414162721943142426) (lf 1080983764853276700) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 48934106505241) (lf 8634103164865969160278) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 11543904397) (lf 3309867) (lf 1071965570348023878) (lf 11543904397)) (node (lf 11208532105) (lf 1026943867054456843) (lf 11208532105) (lf 11208532105)) (node (lf 141300197630113) (lf 8855301945472603127860) (lf 141300197630113) (lf 141300197630113)) (node (lf 15772442787) (lf 6272631650169745866760) (lf 15772442787) (lf 15772442787))) (node (node (lf 15944596496403) (lf 3473755) (lf 15944596496403) (lf 15944596496403)) (node (lf 3288719403) (lf 8043645190834743672856) (lf 3288719403) (lf 3288719403)) (node (lf 48933703852103) (lf 9150566945342316298294) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407411765419) (lf 7305604284502109274124) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 85231410240267290920763402) (lf 94560953008139) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 169328347856916) (lf 98961147199516) (lf 169328347856916) (lf 169328347856916)) (node (lf 16040714443) (lf 963880277192048712) (lf 16040714443) (lf 16040714443)) (node (lf 974899) (lf 7305649325995941199894) (lf 974899) (lf 974899)))) (node (node (node (lf 4630814725) (lf 3244301) (lf 8781559997477323096102) (lf 4630814725)) (node (lf 12013854883) (lf 900825487650652224) (lf 12013854883) (lf 12013854883)) (node (lf 12685107381) (lf 819749695282135084) (lf 12685107381) (lf 12685107381)) (node (lf 120410684874907) (lf 8486529217773582450784) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 1695889) (lf 3522869) (lf 1695889) (lf 1695889)) (node (lf 58827831877675) (lf 1080992562489983082) (lf 58827831877675) (lf 58827831877675)) (node (lf 13624729795) (lf 8412679166894570913844) (lf 13624729795) (lf 13624729795)) (node (lf 125909249589412) (lf 792708307113869320) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 84022336846697872777953286) (lf 3441003) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16040452267) (lf 981868287690899480) (lf 16040452267) (lf 16040452267)) (node (lf 99135754527527676485877828) (lf 1035930175722324026) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 62129856929871) (lf 765688908372852748) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1946378253) (lf 128649974218763) (lf 1946378253) (lf 1946378253)) (node (lf 30239992635415) (lf 1053942375476805660) (lf 30239992635415) (lf 30239992635415)) (node (lf 132506252353743) (lf 8412724213885960978504) (lf 132506252353743) (lf 132506252353743)) (node (lf 7986798679) (lf 891795195497594902) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 581639) (lf 3211543) (lf 891809490222497840) (lf 581639)) (node (lf 15369281699) (lf 1053952273028038728) (lf 15369281699) (lf 15369281699)) (node (lf 106115691405487) (lf 1080958476085723180) (lf 106115691405487) (lf 106115691405487)) (node (lf 1843407) (lf 630578720528236552) (lf 1843407) (lf 1843407))) (node (node (lf 3288604689) (lf 3440961) (lf 3288604689) (lf 3288604689)) (node (lf 1053944578930204834) (lf 1053925882802176024) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 15369543875) (lf 8855473082258443518004) (lf 15369543875) (lf 15369543875)) (node (lf 135805726941351) (lf 891787498916200456) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 18143619768341) (lf 3408249) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953460911) (lf 8486484142194890063896) (lf 12953460911) (lf 12953460911)) (node (lf 58829979639883) (lf 8634112156672061128762) (lf 58829979639883) (lf 58829979639883)) (node (lf 132507192058063) (lf 5903633724897170210836) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10671579287) (lf 1008900883591462956) (lf 10671579287) (lf 10671579287)) (node (lf 135802505322663) (lf 1008911876090232860) (lf 135802505322663) (lf 135802505322663)) (node (lf 1761491) (lf 1080981565829988428) (lf 1761491) (lf 1761491)) (node (lf 206716307161176) (lf 7453250302382673575962) (lf 206716307161176) (lf 206716307161176))))) (node (node (node (node (lf 155659) (lf 2105537) (lf 828755800930730020) (lf 155659)) (node (lf 87046201075363972919820312) (lf 1035926879402246196) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 136902151184565) (lf 131948912148508) (lf 136902151184565) (lf 136902151184565)) (node (lf 12618104419557713690646) (lf 1117024657037197388) (lf 12618104419557713690646) (lf 12618104419557713690646))) (node (node (lf 221195) (lf 3227941) (lf 104460584681534) (lf 221195)) (node (lf 10847144912193109417990) (lf 1080981565829988363) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 175926222913568) (lf 8412535051706494795828) (lf 175926222913568) (lf 175926222913568)) (node (lf 7181475939) (lf 5903651732698609958920) (lf 7181475939) (lf 7181475939))) (node (node (lf 82814444134824463330082835) (lf 3178833) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 97318390243469) (lf 8486322012608304431128) (lf 97318390243469) (lf 97318390243469)) (node (lf 118211393151171) (lf 1053942375476985910) (lf 118211393151171) (lf 118211393151171)) (node (lf 1925227) (lf 7305577262904345001996) (lf 1925227) (lf 1925227))) (node (node (lf 88520954912905) (lf 981868290710913048) (lf 88520954912905) (lf 88520954912905)) (node (lf 12282405043) (lf 963864884028997660) (lf 12282405043) (lf 12282405043)) (node (lf 5436465227) (lf 8265123235300205346880) (lf 5436465227) (lf 5436465227)) (node (lf 1657386792259289136) (lf 891794095985967124) (lf 1657386792259289136) (lf 1657386792259289136)))) (node (node (node (lf 1597603) (lf 3482023) (lf 882806693175001126) (lf 1597603)) (node (lf 1008911880453030032) (lf 1053942375476805643) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 103916399648939) (lf 1053965465221333020) (lf 103916399648939) (lf 103916399648939)) (node (lf 66526963769369) (lf 8855491115348650704982) (lf 66526963769369) (lf 66526963769369))) (node (node (lf 385041) (lf 3457325) (lf 114356189331536) (lf 385041)) (node (lf 12416589989) (lf 1080987064931844192) (lf 12416589989) (lf 12416589989)) (node (lf 9445602264933595480224) (lf 8265042163909842763828) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 55531981545509) (lf 6494001586253917896712) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 29139004465157) (lf 3375461) (lf 29139004465157) (lf 29139004465157)) (node (lf 3154468903) (lf 8633941001194523066392) (lf 3154468903) (lf 3154468903)) (node (lf 48933166964745) (lf 8634103147273783115830) (lf 48933166964745) (lf 48933166964745)) (node (lf 1071986469458493610) (lf 828750301761896460) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 120407194820755) (lf 100064618266652) (lf 120407194820755) (lf 120407194820755)) (node (lf 99517816152213) (lf 1026919677798285340) (lf 99517816152213) (lf 99517816152213)) (node (lf 1712209) (lf 1035937872303718472) (lf 1712209) (lf 1712209)) (node (lf 1666396739890462770) (lf 7453250300183650320406) (lf 1666396739890462770) (lf 1666396739890462770)))) (node (node (node (lf 13221568645) (lf 3211535) (lf 792726999885283370) (lf 13221568645)) (node (lf 8338730055520019054755) (lf 981890280943468608) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12685058221) (lf 8633913990591875072044) (lf 12685058221) (lf 12685058221)) (node (lf 745501) (lf 8634112179761805312100) (lf 745501) (lf 745501))) (node (node (lf 1433759) (lf 3359035) (lf 1433759) (lf 1433759)) (node (lf 90068884478223274941366282) (lf 774702701744455704) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15235375299) (lf 8412697181293080428596) (lf 15235375299) (lf 15235375299)) (node (lf 61029942616135) (lf 891813890416492552) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 84023517546408279781031942) (lf 3285391) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8781505959783715651750) (lf 1053925882802569240) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912455598217) (lf 8265105217603160948794) (lf 114912455598217) (lf 114912455598217)) (node (lf 61030076833871) (lf 101164465717260) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1946329101) (lf 810742494416699403) (lf 1946329101) (lf 1946329101)) (node (lf 11437512780695877238806) (lf 102259682131996) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 132506252353681) (lf 8486529204579442917448) (lf 132506252353681) (lf 132506252353681)) (node (lf 16712130791) (lf 6051252716781923729434) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1630343) (lf 3326231) (lf 104465953521726) (lf 1630343)) (node (lf 12148121765) (lf 123151745384459) (lf 12148121765) (lf 12148121765)) (node (lf 106115691372703) (lf 8486466138791496826924) (lf 106115691372703) (lf 106115691372703)) (node (lf 14698602655) (lf 5903624711100845686792) (lf 14698602655) (lf 14698602655))) (node (node (lf 10805715085) (lf 3178821) (lf 10805715085) (lf 10805715085)) (node (lf 26941055131661) (lf 7895981166252251250712) (lf 26941055131661) (lf 26941055131661)) (node (lf 15369543813) (lf 8043618185729653817398) (lf 15369543813) (lf 15369543813)) (node (lf 1108016365720846502) (lf 909801898499457032) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 48930482233367) (lf 3506553) (lf 48930482233367) (lf 48930482233367)) (node (lf 11879686289) (lf 8486511163792654336024) (lf 11879686289) (lf 11879686289)) (node (lf 129207314800843) (lf 8265042170506912530496) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943847) (lf 675621314945531924) (lf 16040943847) (lf 16040943847))) (node (node (lf 1302679) (lf 1035922481355735084) (lf 1302679) (lf 1302679)) (node (lf 9076653869361651925158) (lf 1080969471201902620) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14698602707) (lf 1053962166686400588) (lf 14698602707) (lf 14698602707)) (node (lf 140754200477880) (lf 882790195266093082) (lf 140754200477880) (lf 140754200477880))))) (node (node (node (node (lf 548883) (lf 17248952545) (lf 7305703376888051138596) (lf 548883)) (node (lf 106113677910169) (lf 837769590141796363) (lf 106113677910169) (lf 106113677910169)) (node (lf 16711688377) (lf 1026938369496236060) (lf 16711688377) (lf 16711688377)) (node (lf 16577650887) (lf 8634058128869695373398) (lf 16577650887) (lf 16577650887))) (node (node (lf 42334217805837) (lf 3227943) (lf 936856480538820676) (lf 42334217805837)) (node (lf 12282355879) (lf 1026940570868416602) (lf 12282355879) (lf 12282355879)) (node (lf 106115691389089) (lf 8486340042399976734772) (lf 106115691389089) (lf 106115691389089)) (node (lf 15504023779) (lf 7305604282303086018568) (lf 15504023779) (lf 15504023779))) (node (node (lf 14161191059) (lf 3342673) (lf 14161191059) (lf 14161191059)) (node (lf 103915460010125) (lf 7896044216647034552344) (lf 103915460010125) (lf 103915460010125)) (node (lf 8486466154191170060422) (lf 8412679167994082541622) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1630363545429098538) (lf 666609717644263436) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 720660063086346376) (lf 1035911486239457304) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12550856883) (lf 1035922479140667420) (lf 12550856883) (lf 12550856883)) (node (lf 7449731147) (lf 8855419045659984740416) (lf 7449731147) (lf 7449731147)) (node (lf 1153054011731837136) (lf 81370840498196) (lf 1153054011731837136) (lf 1153054011731837136)))) (node (node (node (lf 1409359877) (lf 3178761) (lf 101166210547750) (lf 1409359877)) (node (lf 2886000675) (lf 981886979388424203) (lf 2886000675) (lf 2886000675)) (node (lf 105015911211163) (lf 1053967664244621340) (lf 105015911211163) (lf 105015911211163)) (node (lf 12691900403601495359512) (lf 8855446081551400173658) (lf 12691900403601495359512) (lf 12691900403601495359512))) (node (node (lf 647179) (lf 3244337) (lf 647179) (lf 647179)) (node (lf 828759099600830600) (lf 1035953267681312868) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 4765294659) (lf 981883680853688372) (lf 4765294659) (lf 4765294659)) (node (lf 13134550210374361710628) (lf 747672311913824264) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 12147925139) (lf 3539301) (lf 12147925139) (lf 12147925139)) (node (lf 7449468967) (lf 8043681219631762702360) (lf 7449468967) (lf 7449468967)) (node (lf 44535120437257) (lf 7896071256936496496698) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726117) (lf 6272640659568023879692) (lf 15906726117) (lf 15906726117))) (node (node (lf 119857371898002) (lf 9060319260) (lf 119857371898002) (lf 119857371898002)) (node (lf 103915996881045) (lf 864791188308672540) (lf 103915996881045) (lf 103915996881045)) (node (lf 62128917192781) (lf 8265105225299742343240) (lf 62128917192781) (lf 62128917192781)) (node (lf 1859795) (lf 855785094336987158) (lf 1859795) (lf 1859795)))) (node (node (node (lf 11074183301) (lf 3326223) (lf 882798991359115306) (lf 11074183301)) (node (lf 55528894275619) (lf 1116998269764829248) (lf 55528894275619) (lf 55528894275619)) (node (lf 35738356244511) (lf 8043681230626878980140) (lf 35738356244511) (lf 35738356244511)) (node (lf 1567305452923486236) (lf 9150666049822886068324) (lf 1567305452923486236) (lf 1567305452923486236))) (node (node (lf 1187857) (lf 3162431) (lf 1187857) (lf 1187857)) (node (lf 102815948431523) (lf 864774695634042904) (lf 102815948431523) (lf 102815948431523)) (node (lf 55530505183301) (lf 9150566944242804670516) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029808136231) (lf 1071957875511640072) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 118209782161559) (lf 3457393) (lf 118209782161559) (lf 118209782161559)) (node (lf 62126769446957) (lf 8265105198911463276568) (lf 62126769446957) (lf 62126769446957)) (node (lf 110514207752328) (lf 8634058113476532584506) (lf 110514207752328) (lf 110514207752328)) (node (lf 13503521126143666798638) (lf 7453376395475658784780) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 4228128799) (lf 900814492534374444) (lf 4228128799) (lf 4228128799)) (node (lf 105015777091751) (lf 1026922976333217820) (lf 105015777091751) (lf 105015777091751)) (node (lf 1080987069898670224) (lf 8855473093253559795784) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2023639) (lf 828752501724708890) (lf 2023639) (lf 2023639)))) (node (node (node (lf 79791760533807327459983364) (lf 3244315) (lf 107764488405060) (lf 79791760533807327459983364)) (node (lf 15369412773) (lf 126450682920971) (lf 15369412773) (lf 15369412773)) (node (lf 105015911309487) (lf 8486484153190006341676) (lf 105015911309487) (lf 105015911309487)) (node (lf 1761439) (lf 666607517547266056) (lf 1761439) (lf 1761439))) (node (node (lf 11879456905) (lf 3342661) (lf 11879456905) (lf 11879456905)) (node (lf 1351106279510458380) (lf 6862999526919656341528) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 56630687899719) (lf 864791189114060854) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076870067985174806694) (lf 1071931485487562760) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 48929945329673) (lf 3416479) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953460881) (lf 8486529178191163850776) (lf 12953460881) (lf 12953460881)) (node (lf 128657491869899) (lf 981890277923455040) (lf 128657491869899) (lf 128657491869899)) (node (lf 16040943791) (lf 693635712381304852) (lf 16040943791) (lf 16040943791))) (node (node (lf 35736342749213) (lf 819754091852234763) (lf 35736342749213) (lf 35736342749213)) (node (lf 9076653868811560468630) (lf 1008916274136809500) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14698569875) (lf 1035951066443415628) (lf 14698569875) (lf 14698569875)) (node (lf 2105533) (lf 7674593220167616217120) (lf 2105533) (lf 2105533))))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 891802892078989348) (lf 1204357)) (node (lf 123705863905425) (lf 963870384875814966) (lf 123705863905425) (lf 123705863905425)) (node (lf 34638576050203) (lf 1008926169741606940) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332287348809) (lf 8634085150467459645526) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 81000834017453136398098442) (lf 3162411) (lf 8781560015069509140550) (lf 81000834017453136398098442)) (node (lf 127005875364007) (lf 1080983764853276683) (lf 127005875364007) (lf 127005875364007)) (node (lf 106115557171361) (lf 8043645206227906461748) (lf 106115557171361) (lf 106115557171361)) (node (lf 15772475619) (lf 828750301493461000) (lf 15772475619) (lf 15772475619))) (node (node (lf 12013756563) (lf 3227993) (lf 12013756563) (lf 12013756563)) (node (lf 8707655931444491223180) (lf 8486340027006813945880) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535120453701) (lf 8412697182392592056374) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407546245323) (lf 675616915825278988) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 828750302635262088) (lf 1080947482513244184) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12550824083) (lf 819754091852234780) (lf 12550824083) (lf 12550824083)) (node (lf 1712335) (lf 8486529200181396406336) (lf 1712335) (lf 1712335)) (node (lf 1153054011731607728) (lf 828750302432985110) (lf 1153054011731607728) (lf 1153054011731607728)))) (node (node (node (lf 2483134469) (lf 3293449) (lf 7453376409769309945894) (lf 2483134469)) (node (lf 11476967587) (lf 1053944574500093963) (lf 11476967587) (lf 11476967587)) (node (lf 855787295844155546) (lf 1117019159478976540) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1558295504352788506) (lf 9150612001129799385178) (lf 1558295504352788506) (lf 1558295504352788506))) (node (node (lf 81605370723245044590002182) (lf 3375413) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 101166882275464) (lf 1080989262411497483) (lf 101166882275464) (lf 101166882275464)) (node (lf 13356277955) (lf 1053941275965358132) (lf 13356277955) (lf 13356277955)) (node (lf 125909316706469) (lf 765686709349597192) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 12147925125) (lf 3309929) (lf 12147925125) (lf 12147925125)) (node (lf 12819243183) (lf 8633977029991542095896) (lf 12819243183) (lf 12819243183)) (node (lf 57730333810761) (lf 900822185156345914) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906676909) (lf 747674510937079820) (lf 15906676909) (lf 15906676909))) (node (node (lf 18143888236565) (lf 125351036682251) (lf 18143888236565) (lf 18143888236565)) (node (lf 846776247694688404) (lf 981884780365135900) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 101553901350691461298454544) (lf 8855401035659521736776) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2023543) (lf 7305766419586253045782) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1105927) (lf 3227925) (lf 93465468403754) (lf 1105927)) (node (lf 10773132750418740527108) (lf 1008916276754251848) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 11732417495893935505438) (lf 1008900880974053420) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15101288607) (lf 5682227753418909384712) (lf 15101288607) (lf 15101288607))) (node (node (lf 5435957261) (lf 3309887) (lf 5435957261) (lf 5435957261)) (node (lf 129205167022243) (lf 981868287690506264) (lf 129205167022243) (lf 129205167022243)) (node (lf 11953940559313576148996) (lf 8855446060660679245876) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 131407143526599) (lf 7674728314962298044424) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 7896026202252887867526) (lf 3391859) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11216124826914795126800) (lf 8855401009271242670104) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 50033081294923) (lf 8486511182484352008250) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175194347) (lf 909804097522712588) (lf 16175194347) (lf 16175194347))) (node (node (lf 10805829787) (lf 94563100622859) (lf 10805829787) (lf 10805829787)) (node (lf 135802102669463) (lf 900825483422728220) (lf 135802102669463) (lf 135802102669463)) (node (lf 6107619411) (lf 1008923970718318668) (lf 6107619411) (lf 6107619411)) (node (lf 16577650871) (lf 7453232287984164061210) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 110511187370117) (lf 3178785) (lf 1071965575314260038) (lf 110511187370117)) (node (lf 125905692565637) (lf 136348502523980) (lf 125905692565637) (lf 125905692565637)) (node (lf 12819325087) (lf 8412724198492798189612) (lf 12819325087) (lf 12819325087)) (node (lf 6510288929) (lf 6051207670890045292552) (lf 6510288929) (lf 6510288929))) (node (node (lf 14027202705) (lf 3260743) (lf 14027202705) (lf 14027202705)) (node (lf 103915728511147) (lf 8264952076524132401176) (lf 103915728511147) (lf 103915728511147)) (node (lf 98531217821732469624815622) (lf 7896107283534492270646) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642343) (lf 5903624713299868942348) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10330573015638421454856) (lf 83571943637016) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 8855301943827497320592) (lf 8855473066865280729112) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 5436448843) (lf 1053947873035124800) (lf 5436448843) (lf 5436448843)) (node (lf 1974385) (lf 720657311219318804) (lf 1974385) (lf 1974385))) (node (node (lf 35736342732825) (lf 98965106819124) (lf 35736342732825) (lf 35736342732825)) (node (lf 136901614297269) (lf 1080973869248479260) (lf 136901614297269) (lf 136901614297269)) (node (lf 14094467220) (lf 1035953265466703948) (lf 14094467220) (lf 14094467220)) (node (lf 2105535) (lf 101165808025632) (lf 2105535) (lf 2105535)))))) (node (node (node (node (node (lf 286725) (lf 2105593) (lf 891800694129475616) (lf 286725)) (node (lf 53330676293657) (lf 1008905281637974068) (lf 53330676293657) (lf 53330676293657)) (node (lf 16711622839) (lf 125351037075484) (lf 16711622839) (lf 16711622839)) (node (lf 12618104419557713788998) (lf 1080990361923141708) (lf 12618104419557713788998) (lf 12618104419557713788998))) (node (node (lf 13490135177) (lf 3326241) (lf 882809986475393086) (lf 13490135177)) (node (lf 10846928735012479320070) (lf 1026938369496236043) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 35738356162593) (lf 819754093328646196) (lf 35738356162593) (lf 35738356162593)) (node (lf 140752589553824) (lf 7305586267904576503816) (lf 140752589553824) (lf 140752589553824))) (node (node (lf 5570207763) (lf 3195211) (lf 5570207763) (lf 5570207763)) (node (lf 130303739125925) (lf 819738700165857304) (lf 130303739125925) (lf 130303739125925)) (node (lf 127007083520195) (lf 1008906378532192310) (lf 127007083520195) (lf 127007083520195)) (node (lf 66527500738633) (lf 828743704692031500) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 88520954929289) (lf 900803497418096664) (lf 88520954929289) (lf 88520954929289)) (node (lf 3959873587) (lf 837764092583575580) (lf 3959873587) (lf 3959873587)) (node (lf 44535388872717) (lf 8486466149786613104704) (lf 44535388872717) (lf 44535388872717)) (node (lf 1657386792662138960) (lf 101165002719252) (lf 1657386792662138960) (lf 1657386792662138960)))) (node (node (node (lf 1597575) (lf 3318163) (lf 828759099599880230) (lf 1597575)) (node (lf 1008911880453079192) (lf 1026920779659116598) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 11584834533905444192282) (lf 1117012562409111580) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 66526426882073) (lf 8855464093750886432854) (lf 66526426882073) (lf 66526426882073))) (node (node (lf 11543879812) (lf 3375405) (lf 1071965570348154950) (lf 11543879812)) (node (lf 12416589991) (lf 1035951068658057312) (lf 12416589991) (lf 12416589991)) (node (lf 7121298999747529801888) (lf 900818886621462580) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 8634112179769926238370) (lf 6493992579054663139336) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 29138736029715) (lf 3178845) (lf 29138736029715) (lf 29138736029715)) (node (lf 3288719399) (lf 8265006119719660945432) (lf 3288719399) (lf 3288719399)) (node (lf 57729796874311) (lf 8412724203990356328502) (lf 57729796874311) (lf 57729796874311)) (node (lf 129207851638955) (lf 7453178237092054122508) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 85232590831888008332066826) (lf 98959536390151) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1387137825643986964) (lf 963869282075574300) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1695943) (lf 981894675969966152) (lf 1695943) (lf 1695943)) (node (lf 811091) (lf 738672808166719510) (lf 811091) (lf 811091)))) (node (node (node (lf 9463472261) (lf 3260685) (lf 91266445148198) (lf 9463472261)) (node (lf 15235080355) (lf 105562176585792) (lf 15235080355) (lf 15235080355)) (node (lf 12685107373) (lf 8043600165833586163756) (lf 12685107373) (lf 12685107373)) (node (lf 120410617757850) (lf 8634103170363527299168) (lf 120410617757850) (lf 120410617757850))) (node (node (lf 1302663) (lf 3359031) (lf 1302663) (lf 1302663)) (node (lf 58827831894059) (lf 1080992560946429963) (lf 58827831894059) (lf 58827831894059)) (node (lf 14161600707) (lf 8486466143189543338036) (lf 14161600707) (lf 14161600707)) (node (lf 1062975421309026468) (lf 792708308187611144) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 84023517438318590189256710) (lf 3457387) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819226791) (lf 1008889885857775640) (lf 12819226791) (lf 12819226791)) (node (lf 114912455614661) (lf 1053944574500241466) (lf 114912455614661) (lf 114912455614661)) (node (lf 62129856929839) (lf 765688909446594572) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 18143888187405) (lf 131950455947292) (lf 18143888187405) (lf 18143888187405)) (node (lf 34638307581975) (lf 1080963973643681820) (lf 34638307581975) (lf 34638307581975)) (node (lf 132506252353737) (lf 8486511190180933402696) (lf 132506252353737) (lf 132506252353737)) (node (lf 7986798647) (lf 891795196571336726) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1122439) (lf 3227927) (lf 96764003287088) (lf 1122439)) (node (lf 99517413499043) (lf 1080973870792310856) (lf 99517413499043) (lf 99517413499043)) (node (lf 106115691405471) (lf 1116987273641558060) (lf 106115691405471) (lf 106115691405471)) (node (lf 1843359) (lf 630578721601978376) (lf 1843359) (lf 1843359))) (node (node (lf 5436088337) (lf 3473729) (lf 5436088337) (lf 5436088337)) (node (lf 1053944579064422562) (lf 1080947480969052184) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 15369576645) (lf 9150620987438333214772) (lf 15369576645) (lf 15369576645)) (node (lf 131407143297191) (lf 891787499989942280) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 13745439023113) (lf 3424633) (lf 13745439023113) (lf 13745439023113)) (node (lf 16174686383) (lf 8634058094784834912280) (lf 16174686383) (lf 16174686383)) (node (lf 99739700883462732043010058) (lf 8855491099955487916090) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132507192058031) (lf 828744804740546580) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12819095707) (lf 1008900880973791243) (lf 12819095707) (lf 12819095707)) (node (lf 135802505322647) (lf 1026926274868150300) (lf 135802505322647) (lf 135802505322647)) (node (lf 1794259) (lf 1008926169741606988) (lf 1794259) (lf 1794259)) (node (lf 206716307046488) (lf 7674611231267590848538) (lf 206716307046488) (lf 206716307046488))))) (node (node (node (node (lf 286731) (lf 17249018097) (lf 7305676355290286866468) (lf 286731)) (node (lf 87046201075363972919820304) (lf 1080962875676033076) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 12416622745) (lf 136347495530524) (lf 12416622745) (lf 12416622745)) (node (lf 14430134471) (lf 8265123247394833252438) (lf 14430134471) (lf 14430134471))) (node (node (lf 352267) (lf 3260709) (lf 7674737355146901635140) (lf 352267)) (node (lf 88859811120685952352403462) (lf 1117010364392734806) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 106115691421881) (lf 8855256909476329340980) (lf 106115691421881) (lf 106115691421881)) (node (lf 6778806339) (lf 6051225685288554807304) (lf 6778806339) (lf 6778806339))) (node (node (lf 10134659219) (lf 3211601) (lf 10134659219) (lf 10134659219)) (node (lf 130304007577765) (lf 8633895965198249279512) (lf 130304007577765) (lf 130304007577765)) (node (lf 127008023044291) (lf 1080963973643862070) (lf 127008023044291) (lf 127008023044291)) (node (lf 61030076604459) (lf 7453151215494289850380) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 101715631349909) (lf 1008889888475185176) (lf 101715631349909) (lf 101715631349909)) (node (lf 12550840499) (lf 981879282806915100) (lf 12550840499) (lf 12550840499)) (node (lf 5436465223) (lf 8412697187890150195264) (lf 5436465223) (lf 5436465223)) (node (lf 132507191877809) (lf 891794097059708948) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 873787397950718084) (lf 3514795) (lf 891813892429758502) (lf 873787397950718084)) (node (lf 1335331) (lf 1080963975187660854) (lf 1335331) (lf 1335331)) (node (lf 103916399583387) (lf 1080987063388209180) (lf 103916399583387) (lf 103916399583387)) (node (lf 66526426767385) (lf 8412724223781565628506) (lf 66526426767385) (lf 66526426767385))) (node (node (lf 647185) (lf 3522861) (lf 130849266532440) (lf 647185)) (node (lf 11879620745) (lf 1080987063388209163) (lf 11879620745) (lf 11879620745)) (node (lf 9445602264933327044768) (lf 8855337974269622157364) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 57731139018789) (lf 828753600028393480) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 10182728842672787832836) (lf 3391845) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 4228243499) (lf 8855301930079440338968) (lf 4228243499) (lf 4228243499)) (node (lf 57729259986953) (lf 8855464076158700388406) (lf 57729259986953) (lf 57729259986953)) (node (lf 1062978719843958954) (lf 7305631306099873546252) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 120409073901723) (lf 100059182235659) (lf 120409073901723) (lf 120409073901723)) (node (lf 103916265447589) (lf 1035926877187244060) (lf 103916265447589) (lf 103916265447589)) (node (lf 62127843434569) (lf 1053952271081635912) (lf 62127843434569) (lf 62127843434569)) (node (lf 2023651) (lf 765694405930991638) (lf 2023651) (lf 2023651)))) (node (node (node (lf 10000375941) (lf 3244303) (lf 101166478983210) (lf 10000375941)) (node (lf 1351717) (lf 1008911876090232839) (lf 1351717) (lf 1351717)) (node (lf 864795044787683500) (lf 864785691555921964) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 794701) (lf 8855473108646722584676) (lf 794701) (lf 794701))) (node (node (lf 1695903) (lf 3391803) (lf 1695903) (lf 1695903)) (node (lf 90068884532267569981440010) (lf 810731499300290584) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8338874188302428700867) (lf 8486484157588052852788) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029942616103) (lf 936849886690279432) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 100615582834835) (lf 3309935) (lf 100615582834835) (lf 100615582834835)) (node (lf 1450033) (lf 1080947480969445400) (lf 1450033) (lf 1450033)) (node (lf 114362699792580) (lf 8634040099078023069754) (lf 114362699792580) (lf 114362699792580)) (node (lf 61030076833839) (lf 101164465848332) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1302559) (lf 819749699241558060) (lf 1302559) (lf 1302559)) (node (lf 105015777091763) (lf 963872580610506780) (lf 105015777091763) (lf 105015777091763)) (node (lf 1080987069898670280) (lf 8855464086054305038408) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16712130775) (lf 828750302701420570) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1122313) (lf 3490073) (lf 891820490707484740) (lf 1122313)) (node (lf 11611185285) (lf 125353386082380) (lf 11611185285) (lf 11611185285)) (node (lf 12953575607) (lf 8634040091381441675308) (lf 12953575607) (lf 12953575607)) (node (lf 1794255) (lf 828743704423596040) (lf 1794255) (lf 1794255))) (node (node (lf 11879456909) (lf 3195205) (lf 11879456909) (lf 11879456909)) (node (lf 24741897609229) (lf 8264916047727113371672) (lf 24741897609229) (lf 24741897609229)) (node (lf 1026930679425286276) (lf 8264979114614571089974) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1071983720075411622) (lf 936823495189987336) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 48929945346057) (lf 3539321) (lf 48929945346057) (lf 48929945346057)) (node (lf 16174686381) (lf 8634085116382599184408) (lf 16174686381) (lf 16174686381)) (node (lf 129207314768067) (lf 8633977051981774651456) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407411994831) (lf 6051225691885624573972) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1564831) (lf 1053936877918584843) (lf 1564831) (lf 1564831)) (node (lf 9076653869361651925142) (lf 109956263641116) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14430134467) (lf 1080983764853276748) (lf 14430134467) (lf 14430134467)) (node (lf 16712122552) (lf 7453376403172240179226) (lf 16712122552) (lf 16712122552))))) (node (node (node (node (lf 548899) (lf 17248952513) (lf 792723700276658212) (lf 548899)) (node (lf 123705863954585) (lf 900819990092513334) (lf 123705863954585) (lf 123705863954585)) (node (lf 16711622809) (lf 1035945568885194780) (lf 16711622809) (lf 16711622809)) (node (lf 14430036119) (lf 8855419057754612645974) (lf 14430036119) (lf 14430036119))) (node (node (lf 80999653353768227677749252) (lf 3260711) (lf 107759119564868) (lf 80999653353768227677749252)) (node (lf 15503581351) (lf 1026940568519524363) (lf 15503581351) (lf 15503581351)) (node (lf 106115691323553) (lf 8855274923874838855732) (lf 106115691323553) (lf 106115691323553)) (node (lf 15772459235) (lf 7674539163777948139528) (lf 15772459235) (lf 15772459235))) (node (node (lf 10403111059) (lf 3277139) (lf 10403111059) (lf 10403111059)) (node (lf 130303739076749) (lf 8043618169236979400728) (lf 130303739076749) (lf 130303739076749)) (node (lf 8486466157489772093574) (lf 8486466144289054965814) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1630363545428901930) (lf 8781316788803793485836) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 828750302635278484) (lf 1053925882802143239) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12282388643) (lf 1053936877918584860) (lf 12282388643) (lf 12282388643)) (node (lf 7449731143) (lf 9150566950839874437184) (lf 7449731143) (lf 7449731143)) (node (lf 1153054011731837104) (lf 7305604289999667413014) (lf 1153054011731837104) (lf 1153054011731837104)))) (node (node (node (lf 2483101701) (lf 3211529) (lf 101166210678822) (lf 2483101701)) (node (lf 3422871587) (lf 1008908580172857402) (lf 3422871587) (lf 3422871587)) (node (lf 102816351084699) (lf 1080989262411497500) (lf 102816351084699) (lf 102816351084699)) (node (lf 12691900407449987383320) (lf 9150593986731289870426) (lf 12691900407449987383320) (lf 12691900407449987383320))) (node (node (lf 385055) (lf 3260721) (lf 385055) (lf 385055)) (node (lf 101166882275492) (lf 1053967666190827620) (lf 101166882275492) (lf 101166882275492)) (node (lf 5033730115) (lf 1008905279020564532) (lf 5033730115) (lf 5033730115)) (node (lf 1603336999258325028) (lf 6494019600652427411464) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 99516071190661) (lf 3359079) (lf 99516071190661) (lf 99516071190661)) (node (lf 7449600047) (lf 8265042148516679974936) (lf 7449600047) (lf 7449600047)) (node (lf 57730333745221) (lf 8043645209526441345082) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906726061) (lf 828753600296828940) (lf 15906726061) (lf 15906726061))) (node (node (lf 119859250970779) (lf 117656804573212) (lf 119859250970779) (lf 119859250970779)) (node (lf 846777897163571364) (lf 900819985864507420) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 62128917192777) (lf 8412679177889687191624) (lf 62128917192777) (lf 62128917192777)) (node (lf 1859763) (lf 891813891356016662) (lf 1859763) (lf 1859763)))) (node (node (node (lf 13221666949) (lf 3358995) (lf 891806190613872682) (lf 13221666949)) (node (lf 55528894341157) (lf 109960223096904) (lf 55528894341157) (lf 55528894341157)) (node (lf 35738356211759) (lf 8486403088396713525292) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101288663) (lf 8855491124144743727206) (lf 15101288663) (lf 15101288663))) (node (node (lf 1140957193) (lf 3211583) (lf 1140957193) (lf 1140957193)) (node (lf 129204227498147) (lf 900803493189877784) (lf 129204227498147) (lf 129204227498147)) (node (lf 55530236715013) (lf 8412724202890844700724) (lf 55530236715013) (lf 55530236715013)) (node (lf 108203214782563847118798918) (lf 7305766411889671651336) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 118209782145171) (lf 3482023) (lf 118209782145171) (lf 118209782145171)) (node (lf 62125695672337) (lf 8412679151501408124952) (lf 62125695672337) (lf 62125695672337)) (node (lf 114362699792520) (lf 8855419042361449857082) (lf 114362699792520) (lf 114362699792520)) (node (lf 13503521126143398363182) (lf 891789697939456012) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 2080595991) (lf 900814488306286603) (lf 2080595991) (lf 2080595991)) (node (lf 105015777091735) (lf 1035930175722176540) (lf 105015777091735) (lf 105015777091735)) (node (lf 8855446076609906933904) (lf 9150620998433449492552) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2023607) (lf 7453223280784909303834) (lf 2023607) (lf 2023607)))) (node (node (node (lf 9740205138888510980100) (lf 3277083) (lf 936857586492899398) (lf 9740205138888510980100)) (node (lf 15369281669) (lf 128649974611979) (lf 15369281669) (lf 15369281669)) (node (lf 105015911309471) (lf 8634058105779951190060) (lf 105015911309471) (lf 105015911309471)) (node (lf 1008926177661403294) (lf 666607518621007880) (lf 1008926177661403294) (lf 1008926177661403294))) (node (node (lf 14026940553) (lf 3162439) (lf 14026940553) (lf 14026940553)) (node (lf 1351104630041640972) (lf 7379508360984463310872) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 56630687948871) (lf 8043645207327418089526) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129454243941) (lf 1071931485487693832) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 48930482233353) (lf 3383707) (lf 48930482233353) (lf 48930482233353)) (node (lf 16174817457) (lf 8634103130781108699160) (lf 16174817457) (lf 16174817457)) (node (lf 128657491845314) (lf 1008911876090331200) (lf 128657491845314) (lf 128657491845314)) (node (lf 16040911055) (lf 6051252713483388846100) (lf 16040911055) (lf 16040911055))) (node (node (lf 35736342749209) (lf 837768490630152203) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115288719541) (lf 1026930672914726940) (lf 106115288719541) (lf 106115288719541)) (node (lf 14161584277) (lf 1053965465221333068) (lf 14161584277) (lf 14161584277)) (node (lf 1941693) (lf 747685504979615776) (lf 1941693) (lf 1941693))))) (node (node (node (node (lf 1335429) (lf 3195139) (lf 891802893152731172) (lf 1335429)) (node (lf 123708011454617) (lf 963870381587218443) (lf 123708011454617) (lf 123708011454617)) (node (lf 1414164371814629418) (lf 1026940568519524380) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 66526963769431) (lf 8855446079352376918102) (lf 66526963769431) (lf 66526963769431))) (node (node (lf 94567664820356) (lf 3195179) (lf 936857580050448454) (lf 94567664820356)) (node (lf 8486322024707295297670) (lf 1117012563415990362) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 106115557105825) (lf 8265006135112823734324) (lf 106115557105825) (lf 106115557105825)) (node (lf 15504007363) (lf 7305631303900850290696) (lf 15504007363) (lf 15504007363))) (node (node (lf 14161240211) (lf 3277145) (lf 14161240211) (lf 14161240211)) (node (lf 8707709974640019669132) (lf 8633913979596758794264) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48933166964805) (lf 8486484158687564480566) (lf 48933166964805) (lf 48933166964805)) (node (lf 130307900137643) (lf 675616916899020812) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1269787) (lf 1080947480969019403) (lf 1269787) (lf 1269787)) (node (lf 6863008549520194945170) (lf 837768490630152220) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16040730831) (lf 8634103152771341254720) (lf 16040730831) (lf 16040730831)) (node (lf 1153054011597390000) (lf 7305631311597431685142) (lf 1153054011597390000) (lf 1153054011597390000)))) (node (node (node (lf 4630618117) (lf 3326217) (lf 891803991590617126) (lf 4630618117)) (node (lf 12013838499) (lf 1080966172666970123) (lf 12013838499) (lf 12013838499)) (node (lf 846779546229620890) (lf 1080992560946429980) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14698569931) (lf 8855491117547673960538) (lf 14698569931) (lf 14698569931))) (node (node (lf 1187975) (lf 3391797) (lf 1187975) (lf 1187975)) (node (lf 101166882259080) (lf 1117018060974129252) (lf 101166882259080) (lf 101166882259080)) (node (lf 13624713411) (lf 1080962874132234292) (lf 13624713411) (lf 13624713411)) (node (lf 130307497435301) (lf 765686710423339016) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 810731505810817156) (lf 3342697) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16040468655) (lf 8855337958876459368472) (lf 16040468655) (lf 16040468655)) (node (lf 48933703852041) (lf 963872580610654266) (lf 48933703852041) (lf 48933703852041)) (node (lf 1080994218402152620) (lf 8781397853597086302220) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 18143888236557) (lf 126452897726492) (lf 18143888236557) (lf 18143888236557)) (node (lf 846777897163456660) (lf 1008906378532012060) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 101553901350691461164236816) (lf 9150548940839411433544) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8121147495) (lf 855766398478565398) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 73735) (lf 3277077) (lf 101166881767472) (lf 73735)) (node (lf 10773348923200854310916) (lf 1026930675263766600) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 11732417495893667069982) (lf 1026915279751970860) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15101255887) (lf 5903588682303826657288) (lf 15101255887) (lf 15101255887))) (node (node (lf 2214731785) (lf 3350935) (lf 2214731785) (lf 2214731785)) (node (lf 837765199746654370) (lf 1008889885857382424) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 11953940561512800755716) (lf 8486529193584326639668) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 131407143526567) (lf 882780299661443080) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 7896026205551489900678) (lf 3424627) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 11216124835161333678096) (lf 9150548914451132366872) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 58829174317131) (lf 8634085135074296856634) (lf 58829174317131) (lf 58829174317131)) (node (lf 132507192090831) (lf 76972793987084) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10805829783) (lf 963864887317676076) (lf 10805829783) (lf 10805829783)) (node (lf 105015642841255) (lf 105558217064476) (lf 105015642841255) (lf 105015642841255)) (node (lf 5839151171) (lf 1026938369496236108) (lf 5839151171) (lf 5839151171)) (node (lf 2039929) (lf 828755800259641370) (lf 2039929) (lf 2039929)))) (node (node (node (lf 13490004101) (lf 3211553) (lf 114361558040656) (lf 13490004101)) (node (lf 125906229436549) (lf 136347495530507) (lf 125906229436549) (lf 125906229436549)) (node (lf 12819292335) (lf 8486511174787770613804) (lf 12819292335) (lf 12819292335)) (node (lf 6510223393) (lf 6272568599774962565128) (lf 6510223393) (lf 6510223393))) (node (node (lf 7674638256168252833928) (lf 3293511) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 97318390292621) (lf 8412526029114077249560) (lf 97318390292621) (lf 97318390292621)) (node (lf 98531217821735768226848774) (lf 8265042165009354391606) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129454243913) (lf 6051198665889813790732) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 10330573015638421438472) (lf 774702707851493400) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1466419) (lf 8855491081263790243864) (lf 1466419) (lf 1466419)) (node (lf 44535388921869) (lf 1080969471202000960) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856913489) (lf 828753600833699860) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 53328528777241) (lf 98961147199499) (lf 53328528777241) (lf 53328528777241)) (node (lf 12953526455) (lf 1117002666804314140) (lf 12953526455) (lf 12953526455)) (node (lf 1605780) (lf 1053967664244621388) (lf 1605780) (lf 1605780)) (node (lf 2023663) (lf 855771896036704288) (lf 2023663) (lf 2023663)))))))
set_option maxRecDepth 524288 in
private def p41135 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcb48be524181fa46ba91fc8f9120f25cc48351af8672034a425c05f017a212c4b8883500ee001c8c0437386e6034a47dc0bd235e051a427c0bd1096213c4b88961106a23ec03a800909f148de05e884b109e25c44b0883511f648dc27c523d80d60cec069523b8a6a16e203dc07b247347741085237801201da91ac3c7231948ce1e391d8a46300cc04d522f81c2164c910522d80be14a427d522b921a16ea42ac855017948a605e884b12e220d403b522780be05ac0a352258e1e15aa911c83912214886297882380be208a90fc84b017946068c0828892bb25d44ae87aca42b017c90a521d883a116a90dc8391169486606f921780be01ea90ac03700e5484e0b580df064e4632908c05f007214ec03a520f890e0d7a8c6c05f236e24ac44c82870026001c8c651b780be20f443591b6a35b46b414648db929a236a8c8c0bd23220842906c86710e9465600c80bd232a207a452c92b1149482e0ec808d241523c64b088f09203237c480520b88b6069446e8879925621e28d4d1a90179482642680bca32f107405e91970349439605e90e50b71481e05e85bd21cb43944255205a3ea1232901d1dd0411480602f80d7012e01d48ffc839108947f608481448597023c16548cf92ea233a8fdc867110147e64a688a2a397245446f8848861b03bc18691caa3ef087c34351f592ce2392490c975124147ce43388a092cf25a44b3485390a602f2889c3830749227644e911306b5233609185fa9067122441988cca3e30a841f651efa2c60e8a8f6c383074547ae37c90c8a3d3167c069489181d622428f3c0c112a9479603481eb07ae05628f1c0bd232a227a8f0c9711139477e4b08894a3bb220441cc9611071476e0b58208a3b3018405e91af0299475e4bb88cca3ab0e8c8e9d1630fc5474644f91b306b944160249104a39f45943f1484392e6210a8bbd17706b9473626885f8a397014404f51b9811e018c11a91b9059a224c8e4c973113d46b68d68894a38f014407880a2a38b018c8dc51a9909625c44204891808e027a413c5990ae920764488899103a209c41a88ff2351470e42780bc904702f4425884f103a208c41a88fb235346a403b51c1817a13ec42791bf92c223ea8dec899125623fa8ddc8b906b946e611a8288a36f01cc0028144a36b025c1ad8843236725cc45951b18b32034a8d5d1ab0179219e4b08866a35f219c8d6c961109d46ae4289103028922e641388b8a353002427d486392e2218a8d3c061006e037c0b591a580e645d605e91751069468e4a68876a343151c277519fa22a0d6a8c4d189112146760eb8144a33725c4448487392e621ca8ccc23d05cd23de4b888f6a32f21cc8cac9731099464e43e820aa32345d443e518f821e0562434c869129a225a8c6c14500e6462e431918992e220d28c3c87f230b25cc42d5183904e22624a1c9751285460644c80bd104e214a8bfc34305c545f611a8286a2f7045c0dd517986b645de05e88b122eb25c44254955809e027a416c82d12a945ce27385f8a2e309d488f48cb90121d8c40248319062232a8a8d151119945be12282470f7545b60aa83f0a2d71efc38087e0a287450c46651698706459e3f29165874a458e4b288bf92ea22fa8b0c5cb01a520ae4b3882b11ca12228afc34f091145761c683b8a2b7048c1d25159901e1fa2470d0fd005d20ce41988e0a2af081c245515589160f2c8a9c8e1118f25dc463514f888a453a8a8c9771179453e2079148a29b0e041d2514b810e155a8a4c38f02760ee28a3c143079545163288b9292bf257c3d6486f823e04743dd482f905e21ba8a1c97712c524664bb8918a28310ec21e839b05c144fe89d87ba918325a4460513d86f60da4069513b805200ac353513984960d1417051378f9218840a18608a26b0d0c16f513386b2080c246513186820b822ecc8110fd1173e2e780c50bb144be21d843f047a44b61a182e0a25708f418182dea25311a421d51278c2e183c0905125875a044c09f51238896110c62450e3898a438a890c5a1098a15e288fc409223b11241db511b83023836087813e9c033804701ce030dee1c0c7044e039c1a1be47034e019c06380437e8dfca233446477785271dc944668848ef10a563b8a88bc35d222b2244889c97111614446223843e91ab25c446a510f901a443622587f8a21703140678224a21314f42928ee6a20f01b428987d90a21441603380f3031a0222881c94d10d14406222838f076d43fe065802ea1fb08fc12087baa1f701b42d08510a1f3168c2bc50f78b56034a87ac59d21e7078c33b50f190261fc23f7c7cd0fdd43be07981df030e0892116c0bf018e08a2113c22d0182089a876c7cb0fd943ae342859d0bad43a607c837ca1cf16e447b90e592e22432871c5a10ae1438634187f8a1bf09d436450dd90321fe286dc4bf21a543662cd806d0a8e12f428950d780ce166c2a58512a1ab019c07b854d0111434e2cc8570a1a3166c2a58510a19f1f0c31687e4a19b0d1417150cb84860b7a864c7e30d66431e4b2892f92ea24ba862c6e7216917062e085c901a5430e3e086270fc9430608f81b4a17f1f0c3f250bd8bd217ac01750bb8fca1e941d150b986aa1e3285bc38708a6107a85ac24306820a7a2d8c61d0b621512859d0b319fa18a468950b38c3e188c67f50b186aa0bca2a2c4f50a89) (ReplayFast.packedGroup 6 0x56c986c40502c14c2e0ed83c702894c26088930783ba06ca982c4bd0c2e4aa2981c0dd007e161c04d52ad8e6a4ab2980c2eb0466474297fc05301454bf601b8076a4df1a9493752fb8056044c08a851925f31b7437187baa5ef1a9c3dd52f58992131c3dd5197811e0cbc8cb50d5811e0cbc20e90d4a5e714bc368807925e3462414452ef878e47f44348286894b0f1c081924310d2051224fc4a5093e1fe2976c5e50bf14bae40487f8a3e747cc16752e98f5e1faa973c38d076d4b962d38518a5c701a40f580d2a5c31a1411552df89361fe296ec0330a6a161c03a92dba3fe026296cc1ed02b14b5e0c48222a2a7454c24452d5803602828c9c86323254b4e34b86c0a51f1ccc3ae872ca4bf0cb411a808f00c6470c42991df114a4a3a3c9c06924bd1e463c987910ff14b4606885d0a59f18e40d452cd8d0a08a2965c80d10094b262c8893ca58f07bc241446788ce034a962c33d03de495a961c1ef25614b0634085b8a57f12d427c52bd8ebe034a95dc10f02c14ae63658512a56f210c43f5203806606fc90152b58512005c27d52b3864e1b3c3c08752a5630d2c87b52af8b4e185c28b52ad8d2e1cba955d1dd04154aa62d38510a54f0e0c20f52a58b0e02627aacf550da23d72951c1c3025d4a862cd8510a53f0e8c45f88e309114a76340820a862f166c2e84315862e0c543fc529b805a13ba88bc3270d9e1e0488b828890b3051c4318858a53324f48c9522b927a48aa94bc02905014a5642f8824a5271cbc34b86a505014a4625e8518a51f0a1c16783c10836120a946c60125171b2c28c5289a1fa0a02943c83900ed4a162d484bd0a25487e070853f243d4a0e3d688bca5031f2c3f4527f896a13ea93ec59b0a3149ee0878158a4f31a2c86452778b8e1e7a930c34b063b16a40694319863a1fdc18c51d1864a4744166525b921a16e2922c02902320ee4140523b90c64672918c41b090a120a917c83900e548b642e812e913b023c17582331139489e26184c10f754896039918b2339487e3c185910b7543b640390eca427231c45e520f901e1fc28d3c0db007a0bc48d3520181f617428fcc3f302b546f635e85f8a37305ac8ce51b5809e47e21f9c7dd07d90fae1f587b307e546b68de84faa33f018c8cf407b80be01ea44ec3251139469e04591b4a303018c8c0510980c646b24bbc091245d2076032881c92eb074c8d3489580c622524b9c0e3247525c6194920e92d302449124961812249124afc08b2401256e036925a92af074c913495183a6484a4a7c58f24592536045923092930cb48dc49478a7e442203bc05f00ed01ce02f807280f3017c03c407580be01d20d2c08d03490a1e03182868137022c04d42cd811e0b320d3c08d034d06a604681a889fb019427e44fb80ca13ea04bc08b012d15a6048856889f3019427c450180ca140227fc06509fd0a2e031828a851f018c147428d80c60a320a6c0610299051e0308146829301840a4414b80c2052a0a2c0610289159e04885668133022c04c409d81160272167c08f059d15ae048856a92830624930493f92d2257a498c969126122a64ba88a890432584410493b92c224ea48ec961123922364b0888c90bb258442e493d92e2487a40dc971103524164b8894891d725c448248e991d623a2462c8eb118922be47588ae9273255c4a3493792ae24e2481c957120524ce4ab89328f5b25dc3d6410d92ee0432495c977128124a64bb893691bf237c4a8492791be24fa48ac8df122923d646f88f4923f24ac4a74917925624f22f1c94d0bc523be4a6891e91072534441482992e620a240fc973103d222e4b988ee90af25cc44547ad92b61eb232ac9270ca920a649486548bc7245c2f1410d90ae043200cc8290031209641280189043208400c481f903e006240dc81b0031480e06f805f2405490e0319242a33b0424030919c8f9f1f3c3f65149888a4522892c0552249434603690d0a1d703ec87550c580d6431214fc06b053d144e036851282b301a40ac415f80d2057a0b0c06902c10226033808882bb01a40ae415b80d2056a28ac06d0a29145e03685168a2301b428850fb898a43ea85ac06b216949d640587f8913b2274166527382ee082a938c06903be06240ac5203a40601ca8c7c1df00d206048c7407b8d0214fc03d526f8d4600ba42dc83712e6216c097526d85ee230c456c957115949ae02780a0a4d3043c08d85fa90232044933c7cf0fd146ce19480e5090e0d6a44fd1b3113d235e04681d9083a0ccc11a83c7059e227c4b988d708c147f60ec8063078e47f287ac68521e9487602380eb014147e607680a0a2fb21ac44c84608a3301b428c4877a3f221da46ed1b7113324ac46e44af8666018c0ec921d095e45f243cc8791131225619981d9083a45f423084af912a258446c44a7895e1fd4253490b91be242a438c97110e1467e8be82c5233d499604580db05e200f404b526383d2495a930c06b03be0f640ac525f83be034a92ec14f0241478e285861aa1ab478c1674851809a4352144c063051102f642880bca4b703f492cc59b01a5495e07e92558b3a034a929c36501a549461b380d290bf253442f524f8f0616ea926c4870411492e04791d8a49323dc41a495992b223ac474848ca48f10141f6484d817a241c42651fba3f60842922c4bb244946b68d680bca487)) (q (ReplayFast.packedGroup 6 0x52e6a5c94bb150618ac52c54bb8c42189452e54b9931e261c30e898aa96f01b403493d8a96b222c26c54b39da205b47414f799ef252cc737806900ce059474154b380d23de40338e9c9ef33de40b581711ecd3de67bc81671f3952c61478869029952be06380bf044952b606580bf0ba152ae3c782bc948b29744c38207148940061e39000a95301b403587630de5529e035806908f20e541fa54a5878e260aa51c995130e13d44c554a180d601a41c683f0a93f01b4035949d8d2a1bc2a4dc06b00d211bc1f55499907623f4294949789f2002403a47278e4a1c9c375445b83aa116aa4ac3272301207640e8288a2ab075c0ec9154a9271ed43dc824ca9230b9c1708395291f111c21d548d896a147c27c548b982a187c61454898462521e19a8288a90b16e4943d2871221520e02380eb011152060108027005a51fe85e85fca8fb43fc289547b8b52144aa3cc76f0d3a1baaa3bc4bf0ae151d63eb8804a8e719040dd53b788d24edaa38c1d702120532a37c495093a10e2a36c4cd0f7551ae089801f072204fa0c0c18102b551a632190e28f3b0cb414747998f321fcc3ce46138236184c0b041a38c72106c0d181b71d2d519e0ed814ca8cb1b541abc0910e1e08d48c082891292226c1ab88df0ea5518e27680550d8d5186103945fa6a21f9aa2dc66128b551762d28721099a15caa2dc7c128b6196c70b545b8f82192c6f2545983465042a2bc55b0e25515603480d2a8a7259449786b0a8a3110c3fc544f8f7e1f82a26c5e528971f743dd54499032443293ec55524fa1562a23c7a9074d511634686b0a887135438386b0a88307849dc4415882a1fb29c7c697255a4e3c394543f8d2a1b02a1ec393026a0ef2275c7430d221c4a271c4e309d600baa1dc053014d50e681190310e1e40e2a1bc93112a51f363e687eca7074e0c49a543584da0c62a19c26d077d50c62738554a5e34bc403b505fa0a23d3c176905e91971f4c465542f88a22012a16c2f11e8150ae2d98786a40707449015429843e12c2a13c7390ff150963ad87969ee33de47b881bf1e0d508e2ed91cca84324cc461541f870204ac1d251e38fb2478aa0ec59528371d5c48f8852a83323048f654179eee06fc77f51478d1a1aca3e4c7c9228d414e162856320a63eb41e39024900f1a3416285630e311f3e40387cea82b20b43c354138e6e443aa08c2c5084a1c54469c93911a54cbe2c9932e90630f2c41887e2a81f1f0c1e587e5106320c44b7540d806601d48ff894ca4271f0c1c383a524260f2a409c4e725d91fb640987eca817462c0a254098492092c3dd54078f76092c21f523f811e0c94429456b8b2612ec280923f0ad5501607e85d49037018c118881aa807165425d86d50a01500636a84fea7ff042447d53fd82de052a9fdc0ef05fe028a9fcc1e7086a06ca9fbc0f903c2034a9fac0f927e7078c06953f186720bec9f7c23d05bd42ee24588e311ca22fc4b390baa7db012c0444dd58e0e1c0c6ea4dcf8dfa1c0437c8dcea7d742bc82386d521454fa638186b927cf431c3f153e58d1a1ada9f1d0b505714f869a18714a7bf1e249eec82d12d54f6e9a890bea7b3179430d53d7a63613e29eacf1302de3be29e9c5710e614f4607d80ed1e214cae2c78529265613fa9e7c57f01314f36373829ea79712f42fc53bf8cc20f049df87b3092a078411580c309060e3c1e093c708314f260eb810903494f1e40387e8a78b48b442253c3a44616ea9e0c6850ba14efe3dc818f0bf54ef6021812ea7771c3c3aa53b98686034a42dc53910b601d2219c11d08664ede33581baa76b040c0848efaa767207c41b48fb80c223ea906c1030386075c0d2920d028d4ec602c802ea75f08cc17782caa75b1a7c9d5c7db0f75227e192835b113e0b2a9d4c32504660bac16653a78b2e1b3427d53a583ca045c0b053a38b4e145a9c5c5a127154e860f384350686120a9cfc43522694e2610f9388a73b1a2c359539b882a43c29ccc26d076d4e5e09d840b07714e5640787eaa72704440d953918bce17e29c7c34522554e3639987f8a717131428953898d0e12c496284aaa70f1ec42fc53858e721e7a9c1c8c507454e062f385fca6ff022c0478a74a6fb179c2fd537b84f60ef29bcc81706ee1e5a9bbc5e50bf94dd627385fea6e7112413a83bea6e320543fc536f902a171c343536d8bca17ea9b5c4490ff14da61c683baa6cf11241dc536591a22304889536385b244429b0c6970e514d7e34d802ea6bb021c2ac535b902e0ddc25853599116243a9abc9650fc91c5e34d8699005d0dce048808f0e2d0d8e1b18372a6ab111c3fc53538ed6034a9a8d1f5091529d61aa82f4938329d432989c0a69f09d41db534d85b21caa9a5c2d908714d261c18424a68f08f417053458122023c99e534392ce25129a0c36b09514cfe2ce85cd01a54cf63468718a677018c47f91bf2306470c0078288a67302442ca893ca66f03b4069533581e24cce02980a0a59b03ec9665331908623e2997c4bb0a5e4cb627d932ba49201da994c1dd262d4c9e0f180fb24a94c960e3809688b70ca4243845aa64700e4070853b00ed4c8634e8728a63f0ca424388531132116a98ec0390a4613ec98dd24900e94186291852d20c14c660f2811703654c5e32090c0a62b1dfc3668752a627025c95b820aa62304741c781b2a61f) (q (ReplayFast.packedGroup 6 0x146c036806b00d21a1473390791f8a40fc80280df02d6074c851853b21223a6c3fc82fd20c60c9c91a908910061e5c37790a50d9e1e0456042fd80da126c156901d006e01b4035903f019202fc0398835106e466c42b82fd06fa1e3c85286cf29110bf611882e905fa097c82b86fb1d630cb48e24e6780ba01b4a6a805d0a8614e47c086851016146c0368069200e3f1c84980df03a6399c74d87f91d8e422c758865b21b6426a763c06900da3f1c0e9816b01be01aca7690409d6301ac03690410192031c2478483100610a485390590b2a1c3c92f4e9b819602fca6985d29ccf01a40368fc703a605ac06f806b2082032c05f83c112a241942e9806d00d23f1c03590410f1e429c19a918c94ab2b2c1aa8a54941b037c019922493db01b47c4405d80da019c02e91191dce01b403389dfa2323bcc03680672232149477849cf831e008c00d83b1027d13ce03680671d9a3b442928ece80bb3e04036806900ce1a1402e8ecd1d063b4474e819b0cc253d202ecf811ce61a1496a851b0196031c05f806d00d601a403380270046006c2e984f300ba14ac29b8e871d623a7c76d8fd102da13bca698e6121c2273c3c786ef1dd21b3c53989bf012a06fc4f68e95088e06ca4e7c06700da43841d886851d3e01ac75880691d0e1a0c063802300361e5c9ff89df04e2283474a81b3085e04fc2158ebb080a3b5c17683c7139d283606c806700da01a474381d300d63ac40df820b1102219c8fe94d893bf01aca77405d80ba019c7e88e6680bb01ac0338eb509e601b40338ef500ba3b9a459c8571165017628d80bf0196174ca6990e101161a14034806700ba3a2c751860502da074c06c89df0f1e3bdc19a85970daa28324efc0670d0a3a8c06c80691d1605b4302851b29a61a0c06380230f2e3b1c74d94dd1d7e0bb44ef8657036a436c77654dd8192009416f82e1085e1c947764e9b80ce1a1475180d900d23a2c0b68605018e111c9c98e9b1dda06fc86d8657136d3bd603680671dc33b9c28f8ee0941b23eca7280150a0113ce03680671dca13cc76f85211de513ce03380bf0a36032c2e98fd11cca009c00d84ef1de61a0ca7583b10d0a019c75080d900d23a240e980c70046006c27982e9088e4e4c09f8e9902c606fc989803d04e23aa2279c06b00ce3acc0368ee50da21a0ca7586851d42036404580691d12074c27993ff0f1e1bbc77a82ad13da283419a85971d5209448c044f380d6019c759806d1dca1b443fb80d9011601a474481d3019200941a783270f2e13cc1768ebd05be0b84217875b1d3206fc4df44f38efa01744f6917729ba13caa75c06700da3b9428d87f91de6534c2908edea9731cec3fc53ff80da019ca5c4eed80d601a4033852b1d163ad47518eed1d36181419381d30122164c9ff54e3882604faa5ccec71d8214ac76254ad82da074c10854a78f8652968e9914c9d4b0bb41788ea49d6f0bbc75b44f389e6277aa51c7370ae53e3e3eb94a69f033e3c7c090a18a5214bca714f81a5aa4f1c558806721422a9c3808f811de542869e38ab10a36032c05f806d00ce52dc54186231de652a42eb91189f034b549e38f8115613e4e4b288bf22993e3e28d80cb017e01b403385d11f263e3c7c48ee29f27146c06580bf0ba201b40338f891dc93e3e0368067128d3e267c4853f0a82428a7c4d09f0a8642827c0c6231d1b3a345414e739ce6019c0368e711f1e150c7c64e739ce6146c7c094ad0a5a14a47c94f818a3639cc296852926da3e4c036806b00d2019c3428f811ed63dec0ca816b294617ec3d887b50f721bd44018f8907ea5292739d36d00ce146ca758e73297239d2739c06700d239a47398e6d29ea39d2a7cc64328ed53de3d68962a9eb05b4302898a9ce71a1473a85251ce553ae03380691cd24b54a758e6d1cea14943028e730d0a2a0aa75c06700d207c40ca54e591fa46fc88191c3001a051a96ac67929ca4f1c96a94eb0a36019ca568eeea9e71a5436154f18f6a1ebc30d54ef80ce0ae2a76c333246953ae31494e98ca2272aa5bc7d9296d538e28d80cb017e14b4a7154e5a5aa146c03694e529d2150ca56909ea9d3146c06580bf00da174485054e7902e5142a72c52d0a3614bc06580bf25aa538e2e890ac8de722fc1d446ef8de61ebc37754d5a9aa150ca6dc52d20f5535683c852f210541c62919070a5ab01b403394d529b63b3429f90789fa302fc96a4f2f838e4f12792cf251fa2070c7974f25838e06f479254dba9b6150429f94d500da428a303c7ab0f4a181aa70c8630289537e0b58f6aa9bb1f64a4f54dba9aa4f1c036806729b618a431586810c3a2a3c4d08e9f031e4db2a6dd4d500ce01b477254d990063b5aa6bc2312929535629485270a4a019c77954d3804e006c39c84eea9531f4ca54484d909a159aa68c4bb0acd533e063802303693a363ea94b69cbf22fc1d14e5d9cba397c0e18e8c9cbb071c0de8e5ca99b095c35c53c5a78a0262a65c7330ae553268378ecc880f101c876532d802e001c99654c78e721b02a62c03900ea136c44588369ef301a40338f78a0df14a429a906ea98720d447b84f8a6634cc404c47ed8e7a443a201c7d108061fb2a60d215106a0a1449e529f87024a7a98ec4b526394a0e94183a2a97f4e0c9ce54bda4360d729e3c7cb278d52ee035806900ce3acc7d5816b1fed) (ReplayFast.packedGroup 6 0x4aae2d492faa0071edc9554fed8e6e400a74fc1051d3d3a5601e8fec939f018c74a43118622273a9c7c7f7271d50062cb94009bab1be46ea52a581ba4a929fbc33d27ed4c9601d9324a4ef205493b52dd81ba4b724b8c0e512e125a62ca896892c3164c4b0495f8066257a831c58d20c552d60f48e5c9cc300ec730418183be06029cbc449272d521e37b939ca79b0d249e6547381e20282966c1e325994dce2049372929b035c4a65129888644a296ac80d25a94b2e1c792caa6c31cd49b050a183d24282214c343085151960f49316a2731c8c89c50cb8682432a2bac5750ae6179c25f85fca8a74f5c51d53ff8daa20729ebc08d011e4d229e0c5ab068a034a9dbc25705ed4d669ac89eb0e6a27ba9acc73d0e6e2ae2996c123075127fe1ca83ec935727fc32989aaa5bf11a440252d588de51d2965c4450871213e427800300224f5a958c7d525954aae21d8441088e44e2951d3430fc9497e3db86f0a45f1a5c39a86c2a41b05aca7652078f1a4f743f351fd81c220728fac38f088a10ea8e2c4b509f944c60af92bb0339446607880a4a1c30bac8d950af8b4a0d14392877a903b4cb440e479d846a1e72853d39d0d661a347024e518e0a1bfc3848e50a14b1a543754f899d8e4462778c43f05f644ba4a3cec71de2251c7794ec79d8e3e226ebc7dd0c2e0fc26e7c6f70e0a1c0c6eb4dcd9ba2373c6e650a1823e51ca84cc06701d64ac2849c53f0d0216f2846c8690295422e1188333050d42260f49392a10f1eec913907f8d4200ba839c4bd2541418e25b857b0acd41861219130a0af079c21a834307ae045c0b093b70905415640a94b8a07712fc2fc500784760a7a801c2d906353f463c292069f2f215c4494f578a62161c01f858f096a3d5ca4694b511f13d5e2988587007e037431084d926b216e27a9c2252892088a794c7bf0d16514c3f14f1b8d161be474bd4f70fc50bf636a948680bb01a402e82fd1d2e14b42978fca9d2f01a40338e890a563a2a732c845111a097a731c8930511397632181b4885310a48954a8383a6039447d4a818596229491f49ed87824e824efc0c9017e104c1be41a38c02255a02ec2fd13be0bf402e81a313da14b42978fd12012048c0b3903b00ce048c034819512fa071c0de8f2893db1a1417e90a1034513ce9be867683470bf44f6852509e601740b4860502464df49b680c7017e019c011801b150226dc0da81a31d2e48340508e6289e701744f6816905fa181427981231cba3994342936d150618a420b8a8e9ccb1a147324e5d82d21814091806900ce06544c58e650cae3f44a678e5c9ccb263c9e38629134139760338e5d12f927b64f6806700ba048c0348f1b032a3a847e88e65038e25f27a8c80b0d0d3c6e17e89df0a363c6a792c1230bfd27b617e805d02c6019c0b28ea113be1a14a5744f389e60174091851b019602fc2e8936d0d0a019c03489ed1d060bf402e812303263a74a7a8ed08d0747d43f342fd85fa1a0c28d806d1f123c6e06580bf27813b5e326898c88570d5424642fd8d0601b417e900700da150c80242fd88560bf242cc0df200510ae28d80cb017e01b4034842b03a607447cb94cf0cb61742215c51b019602fc2e8868300ba05c406f8035085612969178880885719e4341805d02e2037c063806d00d601a4011820b038e3f4479c8f251e3606cc42c842b085e3d442528f4290b301b402e86831fa2071c28d90e11d363d4c29c8f568d0701b4033805d0d0621647724e61838e398274ac08f046a207a730c0d901312166033806d00d23a1c0b4812326fa21647e88e6090b3019c03680691d0e040ca678e9503ae216474f468380ce01b43418ed6a0774df4a674e9f80764a8a3f4c4d127011a0e81d806700da01a4743805d02461a1474f81650d0a019c03680691dca065431189a10d061fa4820c7b10bf53cbe01d80d91e5d40fe3da85fca077019c0368ee50c3a188c9e38ab0a03b0f1c4a8500382d64aac0394ff1906a01ca7f6c2f101353f1e4b587e69f870f0488444a389464b7a7c0c2c5216d3bd63e087e49daf44647734e7381c20c9c49e88fb106a001403949ed80da5352279c06d09e627b42968e678a5241fa4f6d0790a7e41da4efc06d00ce3b1c4ef49cf939e42442a19092939f14e429d90a28623148c297852d212d0bf6036806705fa251c18889ed1dc50c46295852d1de10bf617e8e6713d90bf6036806722323bca02ed2d51ce63e0402e82fd0a5214bc29689cf215a146c291852d0a5e202c03690971d361fe434294d50192031c05f806b00d2126c15690212012411c7e5803701be05ac0e98073106a20ec8cd888304160c441be878f215e1b54a444311888e0c449c98f5f037e3fc24e7c05d05fa14b42948e731f02202c76b8ef520fe273c3434ef59f02017417e8ed70a5a148c06480c700d601a43428ef5200641cc7e1903b20c2037c0b581d312a20c9c91a83c1210e123c2418803085610a484c8fed20aa165c36a808d1def08d48c04ef59f02017417e852d1dae1a1429780c9018e01b4035806929aa40248238fcb20ce037c0b581d312a20c9c91a83c1211a123c241865b100610a486d90af20ba42a42cb94649ddb095c1d48ee9a8421ae276bc80b1d8e14b429785230a361fe474d90969d8f14b4733c52f0a5242b217ec05d00da3e247c0805d1016)))) (q (q (ReplayFast.packedGroup 6 0x591e3f090c7a18e451ab22c6890d6d56a61ca95a913fd4a0e1c09282ab13176cac4529780aa4a5ab21c64f18b5582e1aa960aac831a3438a5407a80e44b2457c8af126958fe3d5895c92b325643c6563d8b4619da18ec06d063958ee91384eeac730e04a5c5637882243b2b1ad2f50a3158ce39f87f8ac071f04b014925819e1742491c923124a259c49c87e30f421c52b18c5ab0ced58be9588676ac5b1f4c402562b8fa61baab14c5ef2a694d3e208934eac4f09d436256258bde1eea89bc5dd226d588e1aa8788a28311a48a056218b4615cab0fc7690b861e52b0ec2930de1586e202916cac330a942aa5617847a578ab0ac6950d89584e2859542ac1b1f6cb0656118e7253cab07c7390d91583628586f0ac17081c2465609809a0ae29d5c6952755581e13b86c8aa1b0d5441553e1a7c21f8aa7bc7bf0d2253dca86560587021f0c1e456038d221d0cab3560180ba261aaffd5eb087157f628886eeabf7168caea55f98d221d0c38a55f78c9e32f257ec64f197d2bee57d8afd0c4e330aafac4ab055a12b257dc62d0c3e2beaaf9d5eb087557c62d590f2966718b430f862916652d562f29534966f2cdc313862f1b692cde59b862316a957be0628676abdb1fcc36155eb87360e74017514188761ecc8a055e988d212aa52aca5513e5579e5ad85631685579632786491689578e19c82e0a28320342349141087a57861a28804abbf1f043e18d12abbb1fcc40255db81a219daaecc43922721eeaaebc12f230e082a975c73925d5575625f8572aba70e6c34d87baaba3193c6f7515b8fb60a6434a86ec8f57176c3d5915aaabb1f6caae541592d616cc3849414ab9f176c2fc429b8536573637886ed0b5214428add15b0bf931c6638864b18b9572e1ca8479087557261ca84790871571e3e99086ab8b00bc1cd90868aef12fc2bb5163a2c60ea2ae1c2652179397e86489650f52397aae0c7a5270555ae45489649c6738cc328956a9c6738cc3268c2cab6b56d461655bf8e821e5aaded32d26f956ee39d9354ab7356ccadbc6512b6b193c60555b39bee194c6164dbb8c3e18a46dd55b186ce0ad2ad7c64f0c9237a2ad6c2a90ddd56ae3ed8e378d421eea618d5ab1c6e193461855ab8c92194461355a9a0c210e2896c43f225a10ea665d5a91756193466555a98c9219445d44d8d8702459a6bbd5a91aee192c6c655a98c92193c6ba55a79be6192c71755a5a17a17e2ad1c395289956863118e18ab13230449883a72b121adaacfc4d10bf956762fc959b89a24f9aaccd0c70fc1565e091914cab2b179c2fc84bf09de015c2fd55938d36099436155918c9e30aa379c7e5049e1bcaac7c739287d50862688123284156363ec87baab171014aa95421a8424f92ac4c4d12b0f048c2fe4c9f9742194464f4dfb9bf6303c3278c309bf7194c3288dfaab0b56048a65583aaf2193c3288c06ab03048c9be557faafa35dc3298be4aafb193c3288bdeaaf71cec4049354aaf337cc3298c28aaef1f6c8434cb7aaee32dc3298baaaaef193c3288ba4997332e43298bacaaeb179c02c957380aa17f2ab8c7392a2553f6a7e82e0905720ac3f1556f872a11029f3d3e7288955b648f88feaad7192461154fd8d3653f285dc1f121754d5e1c0895d26ad554e14c9552aad3245c47f556789ea1c043119566a6874d0c3895567aace1f92494c92912c5559e4b589370dad47ae34587bf23d51f1e1c087c70f5955961bc879ea2bf11448af556386ee12a2a10d421075154e6a9c90bea3df0e048f787e4aac30de4069525186f24942aafc20103fa2bf2aaec299248d55163df9544aab70144053555984ae555e1c083a2a8db132ca3655558b8e1e52aa9c7db13fd554602880a0aa9f50841d3554d899a1a9aaa5c2bf2a93487419055478b3216943cd55458df21f8aaa1c7d90dd5550626285a10ae554fe2a7804d0aad54f6888843903ce06d2a9dc05d14b954e61c091eea1ff132c08f90ff0af154de31187e0aa6b1f543dd5533840207f45b555318fb21bd2a7dc44b29f554be37987e4aa5b1ea438c5163a2c61f9a657c7030e0e32baa95c7030e0e2ff292ec13324b95366a6c8be69b8b54ac6e2862f16d554ae314862d167154a61008ae4aa4f0ffc1f555258c52188c70e53db88a64f6aa91c05d14d1299602e8a64aa4300a40dd551f88a20f22a8ec5ef005d481690287e4aa370a643775519899a15e2a8bc3630f353a5e34887bf1d2d543e2d283452a1d54563e986f4aa27133425f86c0aa23092c11e86c2aa1f0b9c0168578a5471efc95184eaaa1b1bf4a27550b8e121f82a84c1e5022e06d2a83d1ef0fcd541638187888d071a0c24646f38de62592a81c02f073a3e262f887ba928f3e244a3522b81d248aa898d1310335540638190c8a2a34d248a891eca9ff13d436b493f927e251438c54fd847a1b1aa7dc36b064153d646283a49f273e4c85f54ef84fa1b1aa75c1dd01a527e602e89f8a9cb09c43644bff97fe1c0c5fe54dd84e21b0aa6cc1ff165126ce02e89b2a9ab081c56754d3868a1e5aa67c24306820b9aa5fc549057152e637b94bea90b038ca4254618c5a5182989c0d92625465e0ec9196a1ab076486a407b81c601ea922c10f2489424e07190929e531be4794549981c65262939c0df24e54cae071932aa62b07bc21952fb8b2e4c52977c33325dd) (q (ReplayFast.packedGroup 6 0x23147cf88c712de037c1e5921708ae121c41a8fb10aaa466c15684e71f4a2a8c1189545051108b67d593c715621f0406580bf00da019c116805d14ba26ec202840f1446281c1c092f30c063c6c09183a5118a25bc3f186d10aae2a9ca5485d49e374f1c02e8a5d156201b403585fb26ea1ec43da8aa31e361bc455352f3845a26ec2078a07080a288c1c0841314a24f1c0b18fab15621f0403480671d1247bca078231006e115c9798fca937708b49e38ab100d2263c31394af1f425d442048a5103fa26ea51bcf8f146d5d469e38ab1131e189c0338069295e3a8400d8023027d08b69e38ab100d208b44c786271f7108b603480670332048c0cd8fab278e2ac43e0806d00d604ec503822d2936288c1c0914d1f7222f430187ad0d121b4c55387d30de13eae03580691f523eac9e38ab10f82180406580c7080a103c5118a0707020f3446488bf074a048c2794fab80d201ac9e38ab1131e189c7d553b3a76601daba7c80928e90f261c3845307915d3627394c6a697111c9a5574b8e7a40fe81f86c6a69b1cdc9a6574989ce4e42a1fc73909ce50faa4cc58f29315d0e0b29742abd32034af450178e66405ab34c8092cd14d6e224935aae8f1ce4b03550f8e4a543a84cc1ef21313fb62238fec9d2b036c74a532581b24c92b75c73d2dd55b5622296d48303043c0c054c180c65302916c16924595076048941ca35701848d5515583a245529c4c81927114c7e0ea931ea33f0b1c8cf5745860644acb6b8281068a4d828d6c6d5235a0bf2ba1c1d32d9d5d0629a803900e95cfe44b883b00e6001c144573d80962382b9dc69f0a215ce60248088a73311349cc57378fa61de44025735ac9e232ab99c6c12b26138ab98c0f7010e174ab97c44d0ff15cb61c983b8ae5703ec8f45729900a0d14af09727887a04740da572584425c62b91c7390d854d469a887e2ae430e0c8b3c12b22cd4d4e3b49352ae3f2f14b8ec6531a195c6e19f93f4ae3311cc23880d2ae2f088425655e9888657a2b8ac4e109d257aa7c2cf851da2059c7dc56c186223b7cb608ef2ae27055ca78571182ae5b1430d570f8fea1e7ab86c15707e15c2e1f782a307e95c26b5396b0ae0f053c1f8570586ce1d9c3cc57038f621ecc09057018fb60a64ae656ff8d32139436056fda9be191ab7dc7392df313b4b0356f787d60a8436187b70f5e0fbab7ac7b50bf15bce4398836ade31b943dd56ef8fba055430d56ed8fb61bc2b75c69b04d21b0aa88d51105cd5ba63ad876705cd5b9e1cc81baadcb17bc26756258fba5892a90c3dd0f750bce16282f2a85b461c097504b85d61222824c4e5290135468248d510c96350a824c6490c9e350280bc75b0e553e263ec8f88a01b4124a16900ca023548416f4f4983de10ea7a2c7f50f2d3cc6798904b1e920bbc80b4f319e620bac1788f449e633cc41769010a8975a9ca25568b8dde5a2c87d56e386720b8aa25c5ed289557f6b4595fcadc30ce419f872aadbf4fc439556dd86720b7ab6dc2c5083d24960608924adb307940ad52a5807e4a92b6bc23d05c95b561c783b8ada7079408b8158aa8f079c0dd54df897e00ba7bdc4bf2a8e15c2750cea11ef6537c73a56d1828e003449e56cf8206051a750cea11d1205c47d04ea182ca059c75056cd86860b9ab65c70f05995b262658570ad8f0fc41f681eb02b5482e197841d24155b162d38512ad870e34a2551f9a3f20faab60c5211dc95afe2f88120ad7b588432356a98f3e5aa43cb56bb8fb65a9c3dd4b37897a5ab2599cb33166d5ae61f896b782361eeab5ad6a707d95ace29385411d995ac63ee8f88ad5f1cbc3b082dead5b0e441c9802ead4f0e5cb5356ab83da066ab54c59f0ba15a9e1cc802ead4b16742e84357866a0d5a739c0631ce55a8ea1e83bd072200bab50c7dd0be20e643dd516d8fba45b2b4fc15507d55a763dc83ecad3716cc2a2484f80ca213ab4cc113022a1eeab4bc39907d933be1c1838119dd5a5608c861aa1ab08d486a446788ca119ab49c73728915a462d38556ad1f566c2ff52838f864a0ab46c7b90bf15a2e3ec86ec9dd33ba41d15689a5b2186a67cccf9165a050c6c4568789a25112b42ccab0c96329ab41c68d2885339637c870319c95a0624681f11ea1275602e89d499a3192c66852ff81e24bfa940c80b250159fe25e8514acfb33a43828cb0acf71a343895679857a4fb415b4e598df63962b3bc64b14b559d62e38556ace7202cb19535b88124d6ab38c8190e7e4daab37c1431f715586465956108f64cfaab0c763119619943cc847b2ac159b6b2c83b6acd7134479454ff8e8653fa457c8af05f159a623d876b1009578623d95e10871599e5b586271c31553e30f954eaccb13442aa554f8c5a2d5a9f2c2572a9e4f92b21c6492c85482e082920aab83570435956638fb21eec83fc69f20fd5876350961c9f8f3f1c359566187fe558e40b9562a507095c94185db04ae0e041d188c31266473435b5383a7064f92b2fc355217219fc246565d89a217fab2dc4790fae56a2b2cc26304e600bab2bc7db05321a7c28386f0acab104c9ad561b8fba586ab29c8a911c54eb62f793acaa1b1c0ca865651810e1552b27c8090ec61e5c96287949f8f24cc7e350c7a18e1f9a540c325150159360748783065645da9abc7c326ad592e16087410e2959261bc85cb0f31) (ReplayFast.packedGroup 6 0x85e9e38c67042e318437c8410842f1f4c1fe84e90cd2276c92287b90f6e3ad462d864918ba085c2fd95c3ad3204fa75ac3fd1882276c922971518924f1c63393950cd23ad462c5245ab86311427489db248a316c2f395ed210d49163348c590bba4e549e38c6707fa31044ed92450d124d5aae1c9db05321d8c46596490dde07bc23f95c2abdb1eec34e84cd02224df2ae1c50901a54e563348c59278e319c30f8c5d0c4e2bac3118c5313b6085c63287030dfa317c630869509ce4dd436285f90272570a10bc0870b8e4dbcbb68557042e08742d380d32e0a4a42334d3c718ce19a43d787d918c21be438086fd18be314cba68c648cd319a49e38c6718a61c24632870718be276c3808c6125d31ce4b9a4669a78e319c3348c650dfa3184285870318be1a5437892e92c321b12974d3c718ce19a463286fd18c2142c3818c5f0d2a58744ed84e30be2203eb4a87ba8ecf16342dd4669a78e319c3348c610df2204c62f466993b6142c40787b50cd21d943b3861b03da034c2e580850aad19a628586ef052e59244ed866901a6198c33692e88cd3197c33492e9aece316a407c50b0fe31d8c37547ef80b20a023f5c12326d910462738c5e87fb0ff463384110fd6317c3f8880f18ca1bdc3f78c608fe30ff463384110fe11fae20882750fd60edc3fb87f525d21b0a3f5c7b30f6e57b43f543fd87fa5dd23e8c40f2ed10ff61fe87d118be1c0c3838c65272a314abb5d70509054e563e99395188a5dc4575977d18b21794bb5577d8f86189c861814312c624642fc85db0c115de622283bcaed75dac2859689026a4dda9cad3950f6a1edc3d789db09d2421cbbbc1350bf54e5627489db09c25ab43e99244a69f42f43dd52458ec61eec376829321791f4613a86950d8a584463287058e12139c62943fdaeee319c1fe87d10fd61fd4973915d00aa4e54632838d13b64d3c62f87050dee314c63096570532596492283f0aeef5ddcbbad77518c15dde1fc838d13b61f6c14c83ed07e25df462f87030e0e319462996572ef209ccb2c977724895df613a8695076e1fdc361539587fa4e52bbdc69f0a1e1bc2bbcc3b72eef1fdcb2757758df21c0437e8c5f18a6319413a97738e72139c36457719716021cbb6976f8ca23172bb6c5c70ab15dae09d85fcaed31ce413a959321be1b0c1dd84c300ae04c401757678c923172266c7b50c8e1334b1057658b4615c2a1bd4370d615d8e34a84e70d895d861a782bcaebf1a74376575d842a11b623684a6aeb31124bac575b87ee4572bacc3f725cd5d5e2258371102e12b2baac05929bd5d4e36a86cf20f547f619391fc893f127c111524f81d2493aba8c6150c1e5022914c05f24515bce01a8105037a037c0d396f300e95d262c78605291954ee07b806703de4952a74c34101a553762c984bb09f152be2a39304a94304140e881a684970b8c16f824b0e51216e01a885aa937075c0a353dd8e6e1a5ca6e52f38d2e1caa8eec75d0f2d47563ae872aa2c705ac7d34fb7a06a0f1c8354fab8e76443a7d2c0e100ed3e7e3e091689d6b1f04ac0916895631d045584e8d907601d2558c06d00d61bba26dc8f109b52ab634e934c955319441164aa782863e82511c45314452a8e3278a46850b0a1436c4a918b2e08c48d64a5d8e4a15ca4dac22d0ca2193c4da4a518196032439b873b0ef528de794899094470e0c2104a078c5a459a4f2c0df0412477403a498fa9d208b24bcc64f14e51bce209819a845b08b474646d3a7ba1f8a116c06b045a2a9c03693c71562017452e86ef0da62a8c3e0806729521db45568aa90e0659949f346d380da019c02e943114b908b69e38ab10de6288c51b86d3140e0e0402e8a5d045a2a8c5488e971552180e34b873509ce1b02116d3c715621f0451b86f314461b4c50387e312de23a44b5882d070208b44bc806b00ce4754127825705760ae44f28603069e0dbc528848d155a20ac22b83c70f123ad43a489748da728dc11686f31446050c4c793c7156201b40358067081e0aec1278275206e41ec55186050da63f1a51bd3c715621c0452e86f9154618043658a3695231774ba48a90946f019c01384e724f91bce11693c715621f04035806900ce3e7c20283ff07f201744c78a51140e297431390c312de23a451b8fa50df22a8cba687b70f5e0fd4228848909160d3c0b286f305713e9651b8f9f278e2ac4202898f218625bc4748965117e0ffc52883f9140e189c02e8a5d017e031c115822d0f8201ac03480671f4a3a8c2289163074a093c1bf82b907ea0dbc3d789e52e9a095c5514a379f3e4f1c5588405131e430c4b288bf07fe0fe450380bf018e08ac1168067155a1bf47519113146d3a8e0b381651d453e9603580671056122c1a781650572093c8b14f9fa78e2ac43e0806b00d2019c15e83eb069e1144a4d8a511f3e2ab437e882a9f3f3e7c035806705760af400d802506de3e9414087d729413e96ba6953a9f3f01ac03487b70f5e0fc278dc3830f593a1e035806907f20e343eb83f0937722fc1c187ab0f59154626885ad0aa1180e116841307fe263c0a18a22845b4f1c558806d00d208b47e28627131e188c7d587c11f6e10142078a23140e0e04301812326fa3c6c2ee8a908c07263c034806d1f6e103c503840514460e042098a51278e29740338e8715623da41d2818f117a))) (q (ReplayFast.packedGroup 6 0x19e41098033094918ce40c81f105861a1c57490730cae198c30090d9097a1674883806d1dce121433c81cb01b2084c43f88431102247443381850bee4e547b58e990c663a3c080813302263a440e981469d231eec34a8e8b0e0e2b82747c1f120e612f42ce910700da015c06c802f1d22074c7474e91897a01b402b802f20e643642ce9107210e5d4487e946b1cfa066cbc48e789d1f18040a380050212025cba890fd1d220bbc7474e999d123a640e98f738212051a7b5c057022257140dd4ee783962ba40c281f1272a1bcc56b4ae9890a19e40e580d90426220441c818503e2206434393950a36139c2a397810de619e424282131102247428d8ee703e24dbc5744eeb9d123b9477581d30b2624f2574cae115ce1c0c9cd8ae89dcf3a2c77997851dcd3da640c81f10d0e196c86d4e758d2e1cd473a4f638212069a738c03d00e506160f882c3272a06147384e75adc2495a0c2c10f00ae061496c83f7027d39c640c86871ce239d275bc33f24ad39d625381ed00d20d9492b4e7183da043c03480571ce2112473a813e9cf300f49328eb7012d39d60f6866108de44c2738c8190d0e12c419e92569043502416f42c3a72a07c4bba82c3104205cc7b98ea09cd7168ca7c482181b24e540e582c30cf21214a16882103e25dd4109888110ba3a7cbc58f731cf1208633c848501b20b0c01d81cb02e2129410942c383e2206416186868ac3168ca3b42c383e24e54bba81cb05861584019848510423dccbc58f6b1ec605dc0e889e49043074c0b589e48ac34db47b98e751eea39a40b68e710a8e2b5a161d78b26da146c83981f101b24e54bba81cb0116121433c8e6b03a2083c440887f10fa21cc42197931ce200cc04c809705d2017c0e8859d1ee617ec9be8f8d1ed25b240bb93c902123e2c56e841b0ac21574410893d045e0b0c19182df1f055e4e0e5939526da07c4bba97931ee63dd2bc9d39526da39ac0e881cb0cf200cc296939503e25dd47b988591ed53dd673a8e6902da181456d4f73a6da07b42fd85eb02b539ae28d90731cd63dcc2968f74af2318e40da578f85da0c941ad578d898613babbfd4092269486e90d835a9f375dfc74c816b1f3512462489786af1751942fd54e389de00aca71578989365e1e3c880fd0ba55e163028630af07151c8395781806601d2bbfc17702da39e2bbec0c1019e174abbad36d033a06542fd840103da046c0b057718b325752b4ac01d2d2910861c38420aed307a40d9576783da057aba6c8b912e15d1e7bc897cae6b016401784e50fdd4e560f88819272a03dc34357158d7a1fba44fc23305d6227ab6cc32d139d22767828eff113a3c0aa16c10328595a5601584ee91af3c2477c8efb1e02235c7815619805a00acb0c542d83a605940e3803b285a0842b0cc39f244d57b65de864b177147ee0e991fb028957060b28f06a2f3023c19282eb22f155b6192835ea72b20640f893950d0e104c2ce854d00ce55b4a5e84a6aadb1674b8c54bd86ee174a834d02f078e41a29cac8510d0d4bce47a8848a58330ac571820717d14a76073929ca48b045cb6c4e0d809238328f7c5a1098a1462493c6cf2912226c493870aa2c34cec27d91578022448e00b918096472c8c103820115b52c8e59181ff17c1398e29292c09cbf133432395fb0d89319eab6875298cb1ce49bc4c5f8e6a4bca4edc06100c60f324e7c9cf1cc5276637c86da8e0b520c15a4669821e0572233c13b077d104620887a12b81104672f87e287fb1efc93c4217a78e319c10b8c650e061bf462f8c610d2a0ff4362824f13b50ff69e38c67042e3194381870518bd085e9ca93c718ce19a462c87c107fa310410b8c530e0e1c0462f8c610e721a54b08824f23de3114b7f9700842f4f1c633866918b210445758467189e430c4b788e9042e31744ec834f091a07c49b749d9842e31742e393c718ce49dc3cc873918be1be43b18c60842f085c208846713b64f1c633866918b22bac62790c312de23a44b6882f0a361df49ca820722ae123419489d90bfa048c0bf80371d6b0384a5e807693b3179c4ec49dba78e319c3348c5907fa31049ca87c11e4a54ba4ecc64918b5119e1fe8c41278e319c10b93950cd231644ed8377102e276462f8739298e4de4364879f0f6a1edc3d7824f0b86172c77a8965117e47b4624912308ce57624ecc37707fa31049e38c6708222bac3348c5913b61be463090c312ca22fc4ec8c4507fe0a643ed9657057a0adc025824f2d4e47b41f68463189127669e38c670df20ff46208eb504b60954355866918b2050c1fe8c4107024f1c63393950f8227744ec90c3281e258c46383cd06660a2444993570bbe178440f4eb587fa31049ca93c72a72319a208c217272a4f1c63383fd1882276c0438eb5189e0ddc20982bd057e093c2088c5f0df2318414c9539188910461bb808708260afc15e958f0e724de420890bb8692401a75ad39507fa31043348c59278e319c10b8ef512ca22fc75a8c4507023c941d24eb5a72a0ff4620866918b24f1c6338217010e3bd44b788e912ca22fc3e089db080a3ad462f86f918c21f6c14c82bb057a093c1a791ed0912312422889fe9d6b10140438739298e5d1cac986c90f6e1ebc34c802f049e053ca9783ef0246114485d81928823021c202873906ee205c9bc879f057a5d741a485c322c1) (q (ReplayFast.packedGroup 6 0x3b0c3ca509b8b961e7a078c0f101d6155a843c21d0d0d414e3ed83f4a08b0e0c821c2c5084940f639b869d0e5540a681b8fbb078e41b280fc6910e861bf49f050178812558a80ac43728ca5762807c68d1f9f3f3c3f14fb192ca3ec44b144cb899618fc2bc4fe985323e6e3b6869d1f353f4e26887aa9f9f25944b18fb3a7ce3ec626889ba9f5f0fb41f881eb2d7251340ad4f9b8fa61bb24e7c80d089611bc9a0410b8216273a7c6c46909513e2e2f385fb1f0742243234f758ca62d1a7b5c4891ed31d04a174f4984ae1042798c69d0a161db4aa14f2d8eda1baa791c01f25353bae3b692d49dcf2d1c3298ade9db309c439e86c29d9303cc1124ec5ae1200ba761c5ab2e353b0639c87949d7f0adc15c808708313af62d585a326413aee0f48f489d735a9cabb4eb38bda5b22756c6ff29fd3aae198832d064a40a2754c0e1064a08cc01b82eb06b622cc12e4ea7a4364852752c5e7072a06c492e4e9b8bca5bba74cc64b18013a4e08181d32bad3a469b68e8580ae17e273cc055224a04fc0d8843a894b1a7480b449b9cf2126c2524e8187f24b9a73fc75b264139f61a2972a9cf3071c2524e71a6ee056a732c33305192e6e3d8969c93471b448b04885811e02347f448598b2e4ffa423c0d700ed21060ea80e710a920ce2d5877a90370d1417348118b36145a38fd0b708a620ca379c299056d1b4e26a86b08c6718cc821909b0daa42aa319c633207a1b3482246338da21b3c84e44a59e5a06f479144a3846a165c8d6449b83863f3a247c1c703863f4a187c6d30f190b0e06c81c71cc24adc10941a5807a0bc47328e94830b00dc03a409d81b24e541618185013a12440f8816310321a1c02b81cb090a19e40d282e90896512424786f3061e0ecc3198ae9095a04fc0f78023022217047cd832303a20d6c1078883116d123e06c803d012e210442391e11106083c0e780b703aa07440e98f9b02224e4c20d93af091e05dc7d784351f7d123e74293f91cfd06969ca8185013a12440d2848f0de51246a59817702d63ee20d2c491013a061440c81f105861a1c0e593950cf20694242803d10220bbc0b1859d00ae5e1cbc48449088604fc84480291f365b740e884a51d71069633c848501b24e540e582c303e220643438185013a124401e881105de069402b808b09c2139c9b78547093601840e9816b02da083c75e8ed110fa124c2518ed90e7e0a9c38f8eb306663baa24dc163103639fc74184930936102409f802900460444af996dc903712140bb8fb9092601dc7df883b03aa2162408c0d91346025c96288471106083c0ea81d31d0a05dc7df4491813a06140e59395090a19e45748e7d03e20b0c04e81631032015c24784b1094e112409f80292e2a2004b4c448f834a0b0c0c2809d02c617dc02b81cb10320ecc09f802902221fbc1ff82a309ce1afc5db8bef1ce22e24a2887f92e8a191c5e5938f091e2fcc8298bfa834b07c406c93950586061404e816310321a1c2ce85f70396121433c851b1ce2069440d84bd220e41cc574881103a6083c248887f1cf2210c93286f2902319e428d84bd220e22140b18e890c5e3a0c73c86f305e220445cd488582c605dc0b58fb9110a39e43794ae995d205dc0b58fb295d32ba47404e798766449487e97150f75124624280d9041e21fc42181f102c6015c25884a7094a1124221813f2efe00a4b4c8e792e2a1bca0d2c51b02c6167402b80d9090a5e1cbc484910892110c09f9089005204047cd81d1041e21fc43981a5094a5b7475c841d1d9139c60f880d9272a0b0c0c2809d02c6206434380570396121433c90db2ee218e432195951f361cd40e8936b041e04fc43f810110e6069a40dce710a3620640f884850cf2206c3fb84b10c6639f644286f38de605dc8b1488581b249948d38847016e2166441820e9037146c0b1805701b21214a28936b211204fc7cd802900560744107888511722164bc7881a9ce33a440b58ae982da3b1242cc2df05ca0d149b084ee90373a64019817710b23eba379cea902da39f2252c03302ee21647dc409d83e203649ca81cb0586061424286790426220443f88431ed22ba477384a5013a2064343859d10fa20e4a289089103639c402b812326d6512474986f315a62b3456783831d360e9c94988bd15ca475c162934924063a6274dc0931e623a6c753852d20293a6e1768ea50a5a403a74ccebd1d7614ac75f4e93813a512440c936b03e203649ca81cb0586061424286790426220443f88431ed22ba477384a50d0e167443e883928a2422440d8e7100ae13447498413027e2b4c567802923da0b7c17288c3068a4d8439489332c8a2b82749c19b094e04fc01491349ce3206434380fd0b3a52f240dd451103603f4a5e481b807a025c174926501163a447388e791d263b0c76090cb021212ec40d8eac813b12947738ae91ed2121433c81cb01b2084c43f8843110220e40f8881905861a1c2ce93950fee5e1c256846901393a467d98e810a5a3ec2319c05707661afca71409d90321fdc343859d2f0e12b425885f72112191c74d805708de200404e802b2d321aec277409d80ae027491387bb26be13ba04ec05701260eacb0c839f09de43f4a04873d013a3cc43198e911ce239e2748ceab0a5a407a04ec09d1d1f192c5c746338a56150c7528ec0894b18cc06c81cb090a) (ReplayFast.packedGroup 6 0x5f7cbf0cf1725f65f72befc0f32fa6163cbeb84fb09f21b443028f011df20d240ef85ab28a95f5e079806711fe460c2d597d6afbb3c14bedc2b31e0d5f6607487850b795f5e0f180d306460d141a48f031e0208d43688288afab4bec78a57d38a4a3c4abe8c3450b4a1c948578573101200b417395bb05c15f3e175835caad30f6478345218d9a3c2ca7f8521274e55a438557cdac6a3c32778c3d51e0d10a621880c508520d0c17d8ef106fa1c343b9877d0ea23c5a77bc08f1ded5f2e78193a11df55f2614691092336000c7f857b5af865ed2be3c6d50b2e46fc8ef84fb2f8b005c17e57c381d20cd42948858af835dc478557bf80ce03dc961553b8b1e54ec78857bd8c864482b26c781064e018c117800f002e001c11a8f0306860b8417382e9086a0d7477d88b5237e20e49d380771e1a396c03683430b4e07bca9d93b91e2203cc2c8964d03a23bf2bddc7810d9e0c9c3a857b98f021b3c193939f011e02340078f031df6445c144843506860ba444d82e311be1c343a9539f864e018c8c0885329ae45dc1178235123e3bfc1748f030ea610a49cf91350e1a10c4896575f8d9e4bc4baf57b78b4201b43c086cf064e4ee47818eb11136237c3a9870d2a815ed672d97b385623c1abd5c7810d9e02e40e783271e224bec786806d0b42131487197b11e125eac9dc8f031d62226c46f87530e1a15cabd8c1d90c863beabd7c91f12255eae78892fb1e1a1314036834f039e0a0c3218efb03a2075c77e8ef90c2e18fc8f797ab02b6057c00e96bb2f5b1a7426657ab81e6062415e57a791be1d5a9dfcefd01fe07549618f08a5e3000c00792f08c271b2c0f185a700da1b9c7808f15064e1de499380d31e2203cc72d85412f4e3c3c30993beaf4f02442c6884a8c273c5478880f31cb615043738f010d96078c4018f090c263be4bd383c71e1639948c493228c27141c28586dd0d9601b430983c11cca466c41a921700ee058c018815b02365aea9dfc5a703c601b43bc80d301e6396c3738f01064e43ec30b860f1df248d49ea92f9231a3c249df8f06af5302ac0ed8ef90c2e49140b18187242e396abd3c4bd0dce5884a34870d0e4a200c46b461382c2184c08c92f8a46b3be49ea9234af4b2284783579f890e3c2297dc6cd0a4e1e0c074858f25f613ec8df979ea5f71e0c07485270b1e4becbcfc9112f3d4bee00b80090f060cac07497a506ba0ba436685270b1e20e48ef80770512396c78082a51dfe0bac78190610e1a4bec482890d2f3d5e96366832b0f06163c45889050ead5e86782832b01d214a442c8f012f425e8e1518f06af433c1429487830b1e03a477f803700ee20fc48a979fa49e193c2de579d9e2614ac78a579b9e0e525e0c58e5b20af14b478948a1839e228477e92710312045c0af8efb03b23c2424a8661044d22860e781d103aa3bec78496d3274a058c0c586010c2e396c7898f0d0a5a128c8df8839292d128e82b8f032da622842518f01068e0a8c15384131dfe3c14241823305d6106c16544a3a74a185c82b8f031e1a5b4c0c58e5b1e2614b4300816309464c6e4018f168947128ca00800926355e6617e8f0caf2f062c78357958efe1e047888f05067a256aad4c6d5096a165c280509586f21e7c07b82be9ddf1f5c4048479088a20143ae95a89dbf3bbc76f852921293bbe28e85231ddd5e4e3268de89ee31cec1b7935e9253551449489d88937126c7b8516f8c1e18548b751d181d24742abec54925d92c9eabe8b269f3b401c15f4e9d9ff63a740b78f9c93b31a2c4ec4f6582de05d40bb8f64a3b7037c8ed5001888e40027c8d7931f22160c78857938b0e15ec787578f898e17e2943c0e3250e1d9abc5c16b02955e262c786810a4a16f2447c85f111d503606b940caf0f15ec3b3870f121e241c2b447678af61d9abafc33510955d46071853f0b7a488c03a5745a39616ea9ddc331277506be0d791f4ae831d6cbaf5001a222079c21c4ff99f4640047fc5739823a06cab8dc0f72e715c26681865317755bbeb2c83baadd333ec3298bb6941b05ac5064ec18e8216b476056e18bca5632b67d6112d3b0a7c15c54598d225162986c19d261a0652b22c29905791fc63da87b10fe1450e85f9143216d575e3dc85faa82f20649b54fcd89a24bb27bbc7b30f6e1baa7b7d4171edd3cae7958fcd03863ddaaccc8090f2d55de39c94e6a4bf1ecc92f554385d63c12a7fceff0d5e3c2aa7cc4792add53d60df820a90832404420534188964d02a77c2990de21edc1f64f2d8fa61a7479654e3805a00ac1cf54bd85320dbc39d82b705721014a41832106321fd43cf879701ee5ba400f8088833304cc0a88198a9671124a1e4e378fa638daa35d44527ce24d43d294f4a85f1c1c3e093fea85b5da432353ffab3251129f0c64f0ca62f4a9e4c69700560b641ce934d255a44442d281b10ae14ebe39e84ed29dd4e5616c84471fda028618f80ef01414d7e226826d06350e161c2812907494d4607993eca6931be45be4ce5a3160522670cce519be1bf467053318206052211bc231046e0e8a145c23105154b9e3e191d32aad4ade3d483a2a537319c27f5249a4925372873c58f21ce5372078c55501e24cca949c61723dd499606e94dd0afe4cc292ec1db2d9d480e0719740a35b087cb2a51a78f864d428b1c5cd210d42ae3b58796a13b))))) (q (q (q (ReplayFast.packedGroup 6 0x609605d88dd1e021b4414681ed03de3be41e38f08a59f0b9c2bc841b259d48369068efcb02f4f5472d48ddb02e606446e582381ca0384c10cefd0322396a46ecf070556237478a526186564982c0fc5431e256076039807901c614ec2978f111e164364786519d83be077477c919d1df5606e7788f0891bb07b40f781e31df2237477e58199e264f540bb81df1df9605e2578e5ab0274acc78248dda566604c78b8e5b1e12073c0668f05065260541e088dcb02b396c78484870652037cbd18eff006e3a9c17482eb1e06090c86290b505c23c343658725265e3c3ac09ce5b01be3c249598f050f0225c445a97a310725ede90a8efea5670a9c78348dd81be121c46e845ea4c31e041af48df80da034c9dc8323068e0cf47818f011e0a08d493082891136237c959870f2f6e3c3ac08c5a90a3106161988f17064a3c148498184afaf14bc05d80ad064601ac25d97d70d9642d414f90071e0600a477f8325006e3c1403b883511ee13e4300980b1df20614961580b83d60582bebc0ad265e00dcbfd554386520cdc7828f1701fa167c91e479381f21e4a459c58d096e15a2290cf0b096a148242bc2a92faa3c120c8c191095f0aac78341919e26604403388b31e2206447818345264d06467808f1510ae3c34368981111663c44c098f0b0a6e03cc0339543019a0d2c78481912fae3ac477c889b12024714300815f248a0f0477d92e1090a12babebc3c72486226c48086052389215e4598f110a96215aaa1cf010b3e550cb9548b3b02660447808f1501e6019cbeb8f0d0b52602c78188b301a6550e3c981e103ba3be47848efb078e2252459d8111e023c5419f8f0501d21e14bd98235065a3c2c77f94ff008a0bacbe788b304bd215e780981130163c0c11a8f15302603cc0c893ed01123bfca7f8021006251ec3658eb11126215c783825f0566550ac08d81130270644789804d1e2a03cc04488510a923c44beb8f0cb0233c547808f171e16604478985372f66249ac08cf150f025f72493ceff29fe249ac06c51b0a76144c25e8f0ab01716a40798067068a4fca930c6d10d9e3c349308f16a8370d04781808f06763c141a48f1700c20c8c07485910f06506abdac41d03515e2e0ed8061078e52c48e191d923be004c14754b1801a003ca5851158f0603a4191834706863c0478197b51dfe3ac488a97cea92b023c11a9494abab0c8c19d833d1e023c2411a83c7051e21a4a38522b8f0648aa1abc59506ad4cae0e981d51df20f8c78450938dce3c3478a80d5018a030406190931cb603dc07996b51e223bf47828785064a0bac1ae88bb122a5e2478950938466093c3738f0d1e2a1b2c06a80c5006e14bc03b932f106a20dc78791e12126215c78282eb2752097c38695d529fd424e07e8f112126163c2c88f0d0dce3c5a849c0f91dfa03f478880d5006e1b2c04790931e1a4cac300978b065e602ab5bc1192d6d5e2e02f8975127a3be40e881d51df63c241f193a4a12703e477e80fd1e2200dc78a85412fc21b2c41a883f23362454bc58f010dce3c5c78a877f21263c4abc5c233065a0a228b7d18900ed061607a8e5b006e03e477e80fd1e22035406181d302d6603478081850b1a163cc078f0f1e1a0a7c8f783c10c0201cc8c5978a830b035407a8e5b01fa3c4407c8efd301a3c040b581d3006e023c06280c3030a3c348b7829f078201cc4ba8835065e218c784814b07be0f943009634830b03e477e80f51cb605ac0e9808f00be03f478880d50a52061441a8839127a0f9cc05c331301545be06a80f51cb603f478880f91dfa6034780802d018a45bc28c580f8b1a163c7878f0d22de47bac06c08f02d6074c196897529da1644c05d31b1e1160260b1816b300f056477c58058c2e0652918c32505d63a9c91882cab00723dc77890c5216a3c34365905709fd600628d80d51e224f4407b8efd1cb63c4cbffc177242d5ff62c88f10aff73c1c1518efeaff35ecc77f57f5802a005c0a3886905115e5e47e88ff2206460c0a396d180260a22486c911121a219cb6856b580ce03d4069530d883606ca920c1d5065224f21f3c08f065e470a0c4c07d261a05560c48f0682a70c9c1968f0524823c0a03ec155030e01f478881531e120f841f396b51e1a165ca9d834b1e2d5ad697a90d080fb062c0aa80690b1e16342c88f0d1e1e3c5c26291ef21f65fd43ed86e700fa5ad2986c19d07b23c0472d815502c60f04057858b1e2606741ee83d307ae3c240a98f110b1e14fc78692172c6a20d436597fa82a705540a781532f2e03dc986579782aa054c0348163078202bc2c58f132f2e396c0ce83d907ba0f4c78097f91e1a58d497a86cb2542151c7858f15242220d4bfdd19b1cc95fe605780bb0b1614b42cb8f1701a60d147818235050e462490b57f7898a4342bfac58b0b1e16447868f17098a144404192c2afe73c1c1ec8f00a763489c9d857f180d648540398eff006208ec01c802f244e3c2abf7cf0707b23be2bf6c1ed02b55fae3688f14afd303cc9e88e5b2fa600dcbf057e7806e4cbabf2c5911e2d5f8e3028f12afc3038c03b57df86523c220c8c1911e0d5f5e07980672fbe004400b84bb1e1e5f84beb85a52fc61b44780834927e55f8e07997d300ce163c27f86010c0a3be40ef8187248a515476192c31df60d247828f0903b23c040749494afbf) (q (ReplayFast.packedGroup 6 0x3c3436a91230a014b968718f0e9f871b3c78a4a61b03200ac9728f0d1e0e550c78086d500c6045c77d808d269e07648e18839237e3f0cbb381630316525c5308e5a9f87550c78086d5022e3bec046934f03b23f0ac0cc119022e165c2ca8f0d1e1e449c8f748a38fa61b2c78b81171df6076422895431e02018c08d8119269e00a43dd869d2b5a3c0c11a841d11460b3c3878f0f1dee5f7e015858b0ae5228e046934f0202228c8e491a3241206a42cb85950c723c348908f0eab5b0b9ca4782e0aa8755a4aa148238b2e215c72d852910461b3478a554382360464014829f2a863c34374c6e10dd21eeaaa1c11b023200a414f86df1e2e13c4aa184af1cb65f6c2d1859d1e1e3c44ad697a0afb7435cb78c59d1e21550e08d811900520a7c36f8f170046033c06995431cb6215c07b8f10aa87008c06780d301aa046c08c8029053e1b7c78b85970d96045c77d808d269e550c82b8822aa87008c06780d303a23bf49e893f52f414d3e01483232a865f6c78b97df053e4d3c77c811902361b7a9a7c3230046033cb7897db1e2e00a4aa197df053e1dbc0698f150eb61b2c9a78f0d017602dc08098193036607472d852f3042050c0b584ff1e0e3bf448082a3107e5fa477f5821afc6051ac0ec19105560aa407b808501023bf47828f112b821e142938b3eb0375f8c0a658198646008c06796f12fb63c5c01495432fbe0a7c3b780d31e2a1b2c9a78f0d017602b44369103120220ecbf385272fc613fabf3cf1127a203dc77e8e5b02d614bc90b57dfaa864acc7828329303556b6786829f05421b2cad68eff1cb65f9c78a534fade2550c9a78f0f2d625f6c78b56b1805600a49e686e70e420e64b5857dbafb6550a9a7d543269e606c1cc96f12a8600ac19b832f1e2e3c0c37387232d635ac4c085259804603dc92c534f8ab65bc4aa18323005600740118029053e4f3434e93210dd21cc439b82df2bd64d3ab78d5432de23c5cbedc32b30255bc62d595430646008c01480cf01a65bc41738f03064a3c14bdb90932ff55ede1bc877aade30c8c01180cf01a6550c015801d005257acbdb86df053e1dec1bc84792fbe3c1236fc6df2de15ede0158023003a57acaa1811f10065e7ea4790610881550e780952186663c2419a931aa9ff16ac78b4153866a3c5c067859f02a552b62c885971e22256c786548d9dfa074c1e080d51e0a033c037816b01fe3c1c1ea8f092a86121c22f88d910720a8cbdb53b5820206cc9da544b83b6018486b8835001a24f4199832930263c024a7c6cb0dce253c78653bf806e49061508efea3a3164419b91c2a15f2404785851b0d02435c067871d1e1a01942c79789096a5d24a46877d0f0613ec77c86011e2e1b2ca2e90af10063c0c784808f03aa121c920887d0422058c0ad97671e0e24ee1cc811b2a411c7626285a100da146c34085ad019e3c542ac97d90b223c5caa0945d21c624ec38687250e3a4b4c31f8eff1e064744c088771010a034a8e8c04b0f0a01b430a944b2e7a43f43dd93cd07260a0478082e9046a4742949d0d70b5a3c3c7c8858d0b7124ee0f885ad00da0d3c49d93bf2f3d24ee78a824f0a3601b42a48f0b29fe24ec7848085258524ee3c2868121ae16b42438971116a22dc45d893b1106245438594ad0b7e1b2c77c92931f215e7e0f885ad069e396c07f817725865e7c03d57bf8b52033cb65c33f2d69175e0b185d71e223c4c86b8f011e1a08c417e889b122a064477e97890efe3c5262bc0df02ee01d259dc89b2336240441a84fb001201e2198c3312d95175e78980f70b3a4afc78681911dfa019c0678f150a56034cbed8f0501ca2cecbdf8349068a3c247808f0303aa121c3688eb1112e477c44188b5042255b433c877d0bad2cee78a8f0d1e2e1b34782806701ee033c0698323167653a415282971e060c6477f82eb18ad2cee78a8f0d1e2e1b342cb81911dfa3c140728f010dde5ecc8b08b3b056e074c0c58ef8a937205434352bfa57e12f4a4052ef8b22074c03090d70d021dfc29e890d0b7942361e3908d1cc94afe2d3920da6da14428fdd1830f3946760c8919d1df9237629f8f12819f033c78890d711ba483472d48dd9e26237478080cf1e2207bc78481ed1df20f1c0f18efd03d24ed486b868102da47ec24397dca33b05b478950d781c6039cc104a6180ea002427d48b18a3a4afa067c0cf1e0a4674bed8e5a819f3c548ce8e5b03223bf446e8f01039e0c9c07280cf0a36152c2a68f131e1a3c2c36884b522c2609444d890103da13f43028ef8819f5df48ce8e5b03223bf407288dd1e020c9c78a8063039e03043be97b31dfe4bbc11880cf10a20224a7f960f0042298459c949b116a22c48ef893d0512609436590d71e19526e77e80e511ba3c04193835f03fa2fda067c8dd1e02467472d8f152f663bfc118834f056e064477e816303163be406788b512e260b2067c8dd1e020c9c067886723be0a1c14483c70d961b447848f0d03ce145c77d93b50c02526a977cf1525de3c4c2958f0d26da41ca977cf151e1614dc789519d9e2a2374780920d01be3bf40ef81dd03c23be477d8f09078e60648ce92ef10d6440c0039183107660743658e64b05f1e3c2eb582d83de3c22c15d18b242d5d7e19a975eb053502417358278d3a1c94376520d91ba3c040e781ed03de078c77c920d1e11) (ReplayFast.packedGroup 6 0x184e2d0856582a23be40ed934f020200ac1e3846186ae2364230435790ce477c0a6928d0f39068e0a88ef903b611441608101033e068c0d486390b4e1c8c1ab8f0f22421c3446b43578202054477c81db034606a49a7808f0c72169c3918f01078e08d401583570a3218048ec94710aca47ca1abc6cb06ae1e7478b88970c26236c22d8efc8e47023c9a781511df2076c030819f10ea02f4881923f123e00ac01487231e2e21e436590e31e2a3c3c3c0870f0ea521e60a88ef903b601849a791c3107200ac289851b1e0e0aac1518e5b25fa3bfa391c3490dce1c8a43ac151005600a42c58875279a1b9c1cc96bf0a3121d678b859525c9068e0a88ef903b6023c030934f10ea468c41c8867017a1c2c78081a306923c5c2c88f110b160544015936d21a2144472d851b10e74f5490b41a38b16054477c81010056008c01480cf01a61c8c3738f170b223c449e8980124b23bf428881a31cb51c8e14f851907821804a38470b90ea477c11a863b878e0a1a0a8c02b02a23c5c391863b2de23c3231dc63b02a23c5c1a48f01068a3c0c11a934f0e165fac144470b8c76054478b83491e02018c08b8efb06963c241a28f03083a08d419f8f0530464584068808d269e0404015889323be472443991c3059e06a42c9870d0e151c8e31d81511e2e0d2478083451e0608d419f8f0530460d2c78480d1022e3bec08d8119269e1b2c97c8f0d0e4621e414441518c760544782833906763c0c78092d71126449c3658eb0a24f4b5c449863b02a23c1419d8f0106723c0c11a97990c76045c08c80d10056449c28c52d7822e3bec31d81511e0a0cf478483391e06107419d8f01046a4584068934f020200ac8e48873059e06a4386870f0e1718e42bc8f0e82a34b5c786870b1e02550c72d805f022e3bec31d982322c20344061808d269e00ac06782973032146428988532386054428d88b910723c4c90b964d02ee12141118efca5af1c2c78095431cb6017c08b8efb0c760d1c784982322c2030c046934f019e165c42988b92c9a12142438efd25ae3c1ab26d82324c23c52aa1c1171df618ec3858f01068e3c241a08f03083a3c240c88efd090e608c44f82a51dfd4b3ec1186d529ae5fe2493d81f1e29245ebaf8f148e17608c9a7802b003a00a406792cf0b22165c2ca98191e223c3478786cb0c2e4a84a5797f70a363c2c72d8f150f024c8c4938835107a466c45c8917051a0d7438583c105d21aa40af8f07081e0a02967c0633046458431d81171df602349a788531172460c9678f092a86396c0c88efd12e21e0478a5543a2c2018c08b8efb011a4d3c8e1863b01a200acaa18f0d20ae5f1aaa1c6170a321444365939f8a36212a967c0d101860d0c781823505fa1e4c78651618c76034406181171df64d3c01180ab017207440ec8efd1e124b0c0c883471e2e396c78087931e1a228e82b88588f27033c3acc8df1e2918ee01180cf2a863c0445180d32f6a3c5c8b08f0f0eb23bf407d87931e0a18ecbd58f148c77008c06788a301a61d6477e93d12f6a3c5c3c98f050f06164406a863b1e12550c78081171df60234b26939e8eb3458478797b51e2e550c3ac98191f365f7a3acc1171df60744b2691611e1e5ed478b8023019e228c06980d52a863c04031808d269e04040158029017a214c8d1891f1dee1d64781870d259d5936bda8f172a863f0c7805161af6a3c5c01180cf1146034c06a95431e02045c77d934f0b2a593478686d52f8a3bf40e89160af8b03540c893d12f2b5f4c42c8e5aac9b5ed478b85950046033c45180d301aa18ec78495431e02018c08b8efb023604649a7802b2f8a146428886cb0fa6146c3dd869d1e2a5e54a0e875703a2252c77e91df0f260a24b268f04af8b045c08c9126a2c35e748b057b58c7643e64018f08a1ab0f5c78348a3afb6228a45bc5a31e1d228e2c5863b1e124d3c4518f0707ae2282451c58b2a863c0403181171df602349a788532386460c8df85ab1e2e228c2d085991e1a3c4436a97c50b165f4c27d48a3822e3bec046934f0b16550c78080630b563c5c8e191bf1e1e169c78686d509765e7427d47218b4e3c3231dc8a30b5622dc8d188a32246045c77d84512a863c0408d8119005218ec36592f91e1a1c8c3908f028e4707649a78101005608d420e8ef71d6206a42c988930c723c3c8e485790e1a0b3a390d5ad0e46606a31dc8b72346228c89181171df6076422895431e02046c08c8101005600a4390863b1e1e6074ad690f91e0618e4bda463b8056228c89181171df60764aa18f010232046c39088b723461144080802921aa56b4781841d0c7606a286ac0630e1a1ffc3dd872321a96076031870d0e4a435686a8f028e435bc478687210b263c3a390c7210eba5882b78c617302122de4519123022e3bec0ec95431e02018c046811b02324d3c05e88b70b1e16347868f0f0c2e4be48f748b78056046408d88a31076045c77d81d9011a4d3caa18f0100c6448c05e8023019e162c06988b7112e11440148f1127a2495c77e8f05090e0d7c3be96f11e1a164c78787210d963ac478187252b591c863bd872130371ffc3dd56f1a5f26004a3d51238046033c06a90d701a6167c78848a38046033c4518a6181aa435cb7880d291473c5c08b8efb03b2550c7808063011a4d3c4519819238646fc53086010c2e))) (q (ReplayFast.packedGroup 6 0x48486b98231e223c1419d9256824304840d181511df2075c04681491e1a4d3c2148f171e0e0aac78a8e5b0d9a4882214c08d02a23be40eb934f0242068c0a48f0d020200a41a4829f078210a20d1c1491e1a054477c80230052033c2c585970b1e3c5c78883492e56495c14f80d301ee523472d4121833e05440a481210b523c440cf81a3068e132c0a88ef903ae052478681010046033c2cf972b1e2a034c77e97e701ee20d472d886302d660822d4c19f03460d1c26581511df2075c04681491e1a4d3c411931a899705240a891230241068e0d18f1488c3052478681511df202340eb8101269e10a6bf191d88347067c0a48f0d02a23be401180cf02420d2489181a30b16163c0698f1127a25f9c07e80f71dfa20d47828e5b10c646e40b583c13029068e0a88149033e04841a491230d96054477c81d7011a0524786934f1e0e0aac9108e5a82435c0c7bb86eb0f6a04820a4c1511df201849a784610d96068c0a48f010dce3c5c78a84291df602340eb84cb10a6247c9598f050f021d5a265c46102923c0414b8023019e035486b80d30b363c42214c11d023e1ba20a4c86f1cb6118436581490782054477c83c708523c2478380ab03a6075c0a08efd1df612549d08f031d62466c41a84ca885300ac011801d02a23be40a483c71e124d3c23086cb034621bc72d88790782033c78385a91e0a124c24195eb12b63c4486b80611dee3c0c9d08efb024202342f891811096214c118851b123e3bfc21485108b53054477c81491e0e0f1c784886f1cb6068c23086cb269e04040159823124e16a436e84951dfa05acb9f9103028e1804288851b25e2212a36ec461124e1b7437185a9269e608c0d186cb10de396c77b8f0302a23be40a483c71e1221e41e0802b003a008c01480cf09064e84a818efb0a2202349cf4927b046068c0a88ef902920f1c7848f172f723c5243cc33d06863c1478198231ded21be0a481511df2249c46d80cf08c2068c0a88ef903223bf40e9887924b23c4486b86cb1e0e0acc1588f051dfe3c54a6b97b9011a3c5c77d86e30dba21ba43cc6cb067a0a5c1a18f051e023c0cc1194948347068c72d814902a23be443c89279e120f1c46dc4af1e0121e60d18e5b0b1600ac01180cf10f2034c1a5936d1e2e4344bfe4879810a4afa0d1c15127aa068c05784cb924e485a0d1c58b0292054477c81a31e2216342c88f0f1e2e132c78084f3878e43e20d1c02b0b16040405c81511df220d443181470c0214440a480cf1e2a1e7478281a30b9213ca0d1c83d117220d48cd80af0b1611840a48023019e034c43c8f010dce0d1ca748f171e123c0c9308453034521e623086cb0292054477c8023019e0f1c7588f0927723c0a3cec1511df2008c067887888c3054477c81010056169c28c85130c021e74788854b1cb64f5423080b9015e051c8c5856488c31e7478885a70292054477c8023019e11847828879a58a03f4784923d078e3c02230c02b0b4e144c3ce8f110a96396c78a81511df2008c067982308c2074c0ed8efd1e124f4496188df1e2d1e7601585a70a26054477c80230f3a396c9ea88790172074c0ed8efd1e124fdc46d8f049d1b1e0c98d4ce580724a1ca348f0e91b7396c78990d70a363c5490b8785107e245433d85bc90f300ac2d3851902a21e7472d93d521ae144c28d86011df20404436d82b028d1e7601585a70a323c4c289851b0c02054477c934f020206442a4919d1dfa3c5478581d30d024bbc0a38f1710da5efc48a8f050e3a4a4a230c02b0b4e144c28d85190c02054477c934f020211840a388fb2206000c746446182a24f521abc79d1df105262d3802b241a054428d8149220620ec43c8e5b08c23c041ab8f0527aa235ec1192168acb151c9ea8f1524223c2a265c1510052164478b93cd2d620e64bde84cb02410d5e0678357067648f44ad94ad0aca3c42230c8791cb60524881883b10d6460c28d934f10ea118478280af06ad21e60a4886d122a146c0c8854b0a923bf47888f0b1e261a0494990af1e0a0d5cbdf97e488c3146c9a7846100ed21d67d28461800e0a1a0a4c1511df200ac06788791e1221d405c81d303ae3bf477d8191023a047c72d84611e02052428c88d725f24f443acc7591e2d05260a88ef9020218049ea814891af0d5c782934f0056146436592f9051a3c5c44d87832f4d1186055846090eb054477c810110e921e60a88ef90202076c43ac1450f3b4674c0b4723a5e244221abc1511df201849a7810100561c8c19f833b067a0ce478b8f011e123c0c0ed808f06ae470c86b8f1110ea3c54367879d2306152c4358e5b27aa4c2a43ac5110a261804365946710d21e72391c1511df24d3c0808023019e034c4ad96b501aa03e47888e5b1dfa05ac0e981452356440c001883b11ba01d2230c1511df2040401581d303ae3bf477d81912652047472d86e90a32144c300851b27aa339490b41a383463c142308613a5663c022b2c58d1e2e3c3c37396b12f6d11862d385648347054477c81db269e040401581a31e020f1c2d384608347169c0d18efb023a047c37486131e1e023c01580290a3221e430085950e463c5c1e093cc8c27068c77d811f023a00ac01485a10c263c0437485190c021c8c1e093cd1e0e3c5c1518f151dfe1e04bde870d26011c8e0a88ef903b64d3c080917d28cd) (q (ReplayFast.packedGroup 6 0x3be49ea98231e0a0cec780833d1e120f1c19f8f170d9e0ce47818eb1233620d444b910321ae3c44055908d028a180400280790a3614ec8398f0a8347017c85a90071e063bfc047832f006e46920a9c7370641054629793a6829b033c03594e91e0620d448280d3247a0d247828f170f0216549dd405b9e2a151c7858e5b00da047c0678f0102a6016c78b8eb71e0a0af499188352336200c784814d1dfa39f4781924307820f1c9388ef8829b608c08f80cf03aa48d430b930e80b7016c787806d1e02054c72d85471e1600e428d859b0b5a033c2ca814d01a6256c06a93d1057a01dc48b8efd107207540e981d11e123be477d83d70945053678a8f010d9e165425b8e5b0072033c06188df1e12053478183391e0a0af4c119323122e20d40ed919b1df20a341e088a0829b033c11a8eb10e1e224c8cd91c9120e20d4167896900f2106c20e863927aa45ec77d405b80da3c040a98e5b0a8e3c2c01c8f131e2a146c067855b00b63c5c367814d01860544782833906ca3c0c758919b106a315c03c8efd02c64b820a8cf151e021b3c72d834f30464c8c3c082b9106a20f4127919b120a22e4758828906ba08e417b88a712561c643a8414d8a8e3c2c01c8f150a36166c03680cf01a6256c06a8f052a8201dc3868835120a5eea02dc4c500da054c78a85471e16396c2cd811f019e3adc02d8f052cb24c8c41a91e1233615c4aa0945d0e1a1c9478182351d62490c16786cb0782106cc0885ed0faa54d487e839e80b713140368eb70a8e166c15c805b0dce00bcc088247048a3acca9a41219dfa396c0b5812121f202bc05c806b029353b47804121819e3adc77e8e5b1e0a04842c580cf01a605247808803291a396c090816b302a3c520a4d01d21f104861a4834b1e024074784411f8056052478681211df6047c2c5859308bd047e0908efb02a23be49a781010046033c411814d08523c5c23085ab01a6047c78893d124c603dc77e8f051cb605ac541411f829a068c411811f1e02052478681511df24d3c2808efd03a615aebf581a88a0305342148f1708c2068c411811f1e02052478681511df201849a7802303223b0cbe98e5b1e0a48dc28088ff1202460c41f88750282485a280c1491e1a5f4c2148f17104616ac0908efb0056537422fc5a91e1d10a60a6802302423bec2148f0524c63c440a48f0d023e3c0436a81a31046054477c934f0352074c77e81912f2910a60a48f0d023e3c0436a814d0346208c0a88ef9269e008c0d481d31dfa06449938e5b2f863c420a6c823023e3c040a48f0d02a23be49a78429029a117c78b86d52f163c2419e83431e0a3c0c88a8eb11e22226c48094032b523c3c86d8f0a829b0344411811f1e02052478681511df2040405590d730463c44782879d067e0ce40a68f171e0621ac36a91fa88bf208c08f8f0102a23be49a7810106960d147848f0303b60f1c92544299046047c78081211df6054477c934f0202190c78780910852117c78b834b1e12076c919445f8852048477d86431e1e18e4411811f1e02052478681511df24d3c36a978b0ad63c2438783431e0510a6068882302a23be408080ab21ae608c7888f050f3a0cfc19c814d1e2e3c0c43289070a01047e08f83411e060d2478b808f269e0cec782982302a23be403083471e12076c42a890b0a0224f443e88531132470c43380d10202033c2148efd090e117c47d89572b820aac72d445f83b6180433b86790422050c22f450182423bec0a48f0d0c72190c4b08f0e8853054477c81491e1a5f8c0c88e5b023e0cec782982302a23be41a38f0903b60d04781808f269e10a208fc1211df6047c08e81511df24d3c08080290346208c2808f170dbe118414f83c123b2076c87c45018a021c2c72d81491e1a4accbd0482382923c340a897e31df11c2e0a488571e191b762d185a98c8615c2280c1a302923c340a88ef90046033c78893270b3a3bf406981d301ee396c0b597e302423bec0a48f0d02a23be49a7810111f6213c04885231e1e3c2c32190da88c3048477d802b0052023c0488f0308c23c3a279c7251035132e36a81a888c3169439282e7036215e2214c10127aa23ea0d4d33b22ae1402090c1a908523c5c0908f0102a23be40eb808d02923c349a781010046033c19f912308c2034cb5a80f901fa396c77e8f1102d6163c27991aa88c310a4a7f41a982a23be40908f0103520f1c7848429263506a678281a902423c040a48f0d02a23be401180cf09963c24230858b0b1e54ec06993d11cb6254477e44619e0a608c23044cb8352608c0908f0108c2052478681511df2008c067858b0b1e034c78880f727a2396c80e8efc8353608c2148f1702423c040a88ef903ae0524786934f020200ac068834b068a3c2478183c7083a1c2c23081a90b2618e478787750af110a60908f0102a23be40eb81491e1a4d3c36a8597099616a4782982308520f1c43c8f088b53132c0a48f0d02423c0436a81511df20ce478197e32ba9132e0d181491e1a165c0908f010daa054477c81d7011a01849a7885310aa460c480842909963c1496782fd1cb6005c003850102864692265c1511df204847808f0702923c342cb81d7269e0234030885323061b5415694891dfd10a60a48f0d0b2e054477c81d7269e02340908f010daa44220d1c023019e2982090c023019e) (ReplayFast.packedGroup 6 0xb2e17e8069063a164c1658f0e863b01e40a68f01064e608c2b542cb85963c440318e5b019e46c482b8079029a3c0419380631cb6608c42c8f171e2a0d143688f031d62226c8cd8901106a13f40048fa485fb01e40a68f0100c6396c77c82fd0d960c7478b8f150a5e5f8c87c83c71cca225c8cd9103106a519c0028fa4863b018c72d8079029a3c04193982311450bf677c8079029a3c0419380631cb6608c02f82fd1e2e1b542cb84cb13824604884893d000e050c7f842fd9df20b2c7888079029a3c0419380631cb6608c0678f150da214bc8fe89771e1e048417e8f031d62466c41a887285fb39f439280272c410b2e03c814d1e020c9c0318e5b304614a42c797eb10390a2e0ed8ef900f20534780832730460f04bd2414d80f20d3c0318e5b05160d2478b82fd1e220534bd08f0c829b0c7414583491e2e01e417e8f11068e3c241a08f030646608c0318e5b1e2a150416582971dfe4e2c0a6431d85160d2478b807905fa3c441a38f0900c6396c08f80cf2faa3c340d186cb0a160a740b08ef903b6506a165c08f00be00dc175823300ee20d441e91e111724ea4165824706b611543a2893c85fb0a2c1a08f0306923c5c03c982300c6396c78a87812f463bfc98082470e1a1c3c45a8f0f10725dc49918f0a829b08ec03c80631cb60a2c1a08f0306923c5c068806b023e3c3c387814d26463c2c02c802f097a130c78687310a5e1b3414b8dd285170a2c788806b019e4952145c06b00f2033c78a80d30b4e3c3497d94fe848f0c94be7407980f23c1211cc5292fc101e603c8f14815f16b429a8f91250e12dcbf08743106a23ac2b440adb0123bf203cc61300f2033c36786d11e2e3c3419f831c80f3018c72d807900d201ac0368ef9015a3c04786852f015e08e451583c71e123c1c1568eff006e01dc41a82fd263508e603c80631cb601b4786852f00d63c0403480ad0782062c77f82ad1e0d062e145803722dd02be03c80af00da01ac40186ee815f018c72d806b1e0201a40568f090666107203cc18b1e2e018c72d80cf095e01e478086ef015e46bc0698f0304723ac48cd8835048e018cc0f8e5a80f312bc0c58f1700c6396c08f80cf247a169c786852f0a423c442cc8f0f09760544480883f05320a8477f803709f601e4056816302b1148686b84fb248112be257861289f7018c72d8037265e22da257c18b1e2e018c72d80cf066a02bc8d780d31e0608e4758919b106a12bc7868597032112be0318e5b301a018c72d8247a42e058c12393d4815f0cd40318e5b0b1602bc39081918a5e2072057c0631cb602bc056418b819e0cfc87b407d8c2e3be2031d7dd2f66062c78b806700c63c4407b80cf00fa166c0698eff11b63c543c083233046064477e86cf04620a2488b91df05d622d4781897106863c220c5c06700c63c4407b80cf00fa166c0699823069e064477e811f06920d141a58f011e063c2424397b31dfe0adc44e889f233e0f041e38ef90316056222dc45b036501f60318f1101ee064477e8067019e3c3403e84af1e2e167c0698349068a0d2c7808f031e123ac48ef88b521c25fe2257cf0d00c63c4478a87812f663bfc29088510a9a12bc2eb407d81ee3c5403380cf0da21b347808f17069247a2031c8db1e2a1e1408f80cf00c63be427d85271e1a14ec45d89151e2614f4bec861702c201f40ad453b83223bf408f89711e123c1c0c591e48a4f0c9c2c785270da25f6448891bf23be4ad2031c32730463c540c88efd03a6018c786858f0a4e268a031c4fb1e2614ec0c88efd03a63c543c2982300ce14f495f80850a92018c2c8858d1e2e3c3c961871d1e125d344894063864e018c7e8453b83223bf40e9832700c6608c78a8091016a003c78784c50b423c4c29e816d2fb2244448691df0c024a2c14445018b4a5b2a27dc1911dfa1a0478944618b1e147493f41a3a5663c4c29f85a700d6017c0678f0508c2146430b8ef927aa235c41c84fb0346034a27dd0d7068e0d041a48f091e063c5c0ed808f23a1118625e8f0b007213147878f130a7e4a1c3c28f1488b7106c22d43e988c24cac1e08f053046047c0678ef11e120fa478383d907b60f4477c97f1276a502a251c405094d0fa6230932b0782608c08f841b072a116c46c8899107246dcbf883e91df111860b597ee8347118408f80cf1e0a3c1c0a5816327aa0f640ac414b85463bfc41e88b9106a478408f84a31e12052c77c83d91282068c0ea8efc829720d48f084a31e120a8c77f883d1172218c06281db03460f041ed83d10296180430297cc8347035406181a3053e42d4c078f0327a2438477e44a381860a8c77f80d5019e0f5414f90b5045e48c47814461aff6117e01b80d500ed0f8e08f80cf0c02181477c83e302c10bf68cd88f705fa005c9d34429864e608c08f80cf1072477c90b887502c64f541e08158883b3be40ed9234873f1a5c363433ba7f23bea057d8231e0a435c78880cf00de08e40349256815b608c78290d71e22033c037823912b63c3477c97e327aa3be4c118f0521ae3c44067806f0472256c786852f015e02ac056925700d63c0436897f52f2e13ea11cce5b30463c14057811f019e0cfc19d83391e2e3c0478186cf1d62226c48082391e1a14bca008b3b0c02058c0ad93d48473396c06f8efd04720554123c11f019e091630b815a8473)))) (q (q (ReplayFast.packedGroup 6 0x3c0c008800301aa42d43658f150f0a150403b883511ee24144a787571e2d05160318e5b011a3bec03e8ef903b601e406a811f019e05ac2439215106a06cc46a841b08b90036784814d1e0206241458f0b023e023c781824301223c3c03c80bf2eaa3bfc00683c100fa3be40ed80d500c6396c9ea8144851b018c72d807901aa237403b4145828a462c90a428b8312003400183c100fa3be40ed807901aa018c72d828b1e0a03f407c8f111dfa14d40b5940b00e90a2e0c4808d1df600341e0807d1df2076c03c80631cb6047c067828b27a23bf40b5814510d6226422d428b869e0f0403e8ef900f203540318e5b0b5a14d407f828b10c605140b1828d107a20fc45c89151e2a1e14bec835f0cf21214113428d80c60bf472d428b80c6396c41a82fc83130f0403e8ef903b601e406a80631cb6017c49e91c3106a219c122818905fa3c2a122c07d1df201e406a80631cb6017c08f80cf1e224f4407e8efd1e0a46e498f930d1df5062603e8ef903b6018c72d807901aa02fc08f8f0707a20f6c0aa8eff006e2374914415584764ec20a6c07d1df23c240ed807901aa018c72d94ed015f0d5c03ec0af0c2601f41a6814d11ee01e405780fd1e2201f430080631cb614a42c797eb09fd053641a8079015e03e477e80fd1e2203540318e5b02973c4c29f97fe815f01f41a68f05015e3c04193807d0c02052c41a88f723365e74bf58289002e13f20a5c0631cb601e406a811f019e052c0ac81632f36485a0a5c0631cb601f403c80d5017e047c3ee86111e2614b422f8077242e3bfc01c831d21fa4ec478540af823e033c057956902b102be03e834d02c601e406a80631cb602bc41a9057242d02be03e81631e0a180403c80d500c6396c08f88f71e0e2504a4b82a301fe53747898eff1e1e48540a586cb09fe47142cb8f0b1e2e5dc484987251e0501f608f80cf02c25fcc03e8f0d2fd602bc782832700c6396c03e8f0d023e033c0b0815b031201e406a979b103902be08f80cf02c202bc86a8f08815f01f4786811f019e05840ad8189078202bc78097eb00f203540318e5b066603e477e81d501fa3c442948722815f047c067956902c101f608f80cf02c2056c0c48163078201e406a80c500c6396c03e8f1127a203f477e819d1e0a0f641eb83dd07a63c047849635064e075436597c880fb3c4c08f80cf02c2056c0c483c100f2035406280631cb614fc03e8f0501f23bf40ce82a707ae0f741e98f011e1258d419981d50d961c8a03ec0630b5a047c067815b00f20d3c0aa80fe80f30b2c78685a705963c341a580791df2076c784824506b501e603e828b1e2209141658f0d00da01e40a68f01064e018c72d811f019e05840ad83c102c610a441a919b24860a1c1468f03000e1b2c8f7929101a63c3c7858345015e3c5a214c07d05163c441658f0d00c6396c03c982305fa485c785851b097a144203ec07d1e1209141658f0d06b701b406792c30eb10d3630b8f0c80fb0d2c1658f0d03b601f21a5c28b1e2209141658f0d00da01e40a68f01064e018c72d9823023e033c1a68f0306963c2c01c853505fa48a497888350122003c365919b1e1e47bc14385a107824ee478483c71e0e3be40ac927130090d2e1a68f03048a0b2c786806d00f20534780832700c6396cc11805f019e12f41a591c301223c3c2d080d3068a3c5c1ad86cb26da4bc428d90fa86b705347808fc313810d2e1658f0d069648341658720869b0a2c788824505963c3403c814d1e020c9c0318e5b3046017c0478ef7247e470c365891f10720bf478584bd06964e2ca3d8f0f1e2e1c3c3c187548697018c72d8079029a3c0428d842885fb00e429a97e0851709141658f0d00da01e40a68f01064e018c72d982300be033c2cd82fd1e2a034c1a28f03011e0a2c8e18ef710721b2c99190d91e150a2e17e82cb1e1a01b42cd80cf01a60d2c78483451e0609140a68f01069a07640ea828b0a363bec77e924323125ea21a0c1d31df90bf678a834105fa3c3c78b82cb1e1a166c1228079029a3c0419380631cb6608c02f80cf0f021b3c46f941d069b3c240ed81d51df23bf495788cb21d50d0678b824500f20534780832700c6396c28d84291e2a252c3c086cf0ead0bf678b82cb1e1a01e40a68f01064e018c72d982305fa3c241a091ef0c2e10721a0c14d019e0b2c786806d236201e41a78f1705fa0d3478482451e020c9c0318e5b3046047c36583410a36142c20e8161122e1f6cbd8982722410d060a682cb1e1a01e478b82fd1e1209147808327304643ec300978b00f90c7608f80cf02c605641e98f0685fb0b2c786859b0f2609161658f0d00da01e40a68f01064e018c72d9823019e162c122841d27aa3c249dc8f0306823c4417e831d1e2e4364785803900e620d478a919b0d9e3ac21a0c079029a3c04193982300c6396c122841d1e120b2c786806d0b224b0c78b431d819e0b2c786806d05fa3c5c2ca8f0f0b1601e40a68f01064e608c0318e5b048a107478493b91e061b2c9b68eb121f6466c41a856485fb01e40a68f01064e608c0318e5b048a107478482cb1e1a01b4961424585963c3408f80cf048a0b2c786811f019e062430b81608597047c067831d01720bf4165860102b606240b0431d829a3c04bf58079064e018c72d982320ae20720a0c3c1023e033c0b18141300d) (q (ReplayFast.packedGroup 6 0x13449ff414b8702459a0a4c7430dfe1e1a0a2c73d0d8d05063a08c5e824313942fc411fa45e397a067c73505ba138c96940af8e6e0b6439740ad827a55d4008407d84f204f41de407983ba4044b6a8077822206d2039c7b70f5e0fb2038c73d04e253ca031c063209a0bbc80c406385e20bb4809405b867e1e3c1be403188925d6a006cdcd1baa373c6ec4005800a016c780800d1e120ca4c09400d80b63c0495980710782016c780807d1df2018c72d80311dfa05ac00280bb00f2035478280ff06560c940068f171e063c3478a90b52fae1b2c3728f0f263a1c9cbe0407180fa3be40318e5b00623bf40b5800500f2035408f80711e0a0c94194800d1e063c247868f150a5e485c9fc883524763bea038c05b1e02001403e8ef900f201c47818185248101c60388f0900b63c0403e8ef900c6396c0188efd02d601e406a811f27f23bec9df922480e301e407e8f1100b63c0403e8ef900c6396c0188efd02d6001405d80b701aa4efc03988352896538202dd521000900c6002807901f23c141948f09064a3c0c1958f17064e3c0405d80631cb600347868031106a600c1f18f12806301e407c8f05001a3c3400283271e025fa4bfd400d800a0ca478483251e060cac78b83271e023bc4862400580fa01e406a80631cb6003400293d10b2202b478b8f01083a43e2002c00d00c6048403c80ff00623c3c77e80711e1a01f477c8e5b019e3c04002883510c6466c02d90fb2716180436596d112ad00c603e8ef900c6165401840059dfa033c780807d1df2018c72d816b024201e407f80af001a01c478680d500e601dc2b280051e16436483986cb0c025cfc8818956819f5fec03e8ef900c6396c0b581211e0a02bc03c80d50186033c90a8835107a478445c81451e0643840a08f08828b20f445c8835120a048478280af001a01c4786807901aa42d486286cb1e2e3c543c0835d05d2418438687508243003405c807d1df201e406a80c300c6396c06780fd01f252b47888efd1e2e02b40b58f01100653b478440af801a0f040578f01017201f477c807901aa018c72d93d5231902be03c80631cb602b478893d101fa0fa477e40ad80e23c340318e5b0b223c5c37381a280e301f477c807900c6163c2cb8f1127a200c60908f1680230e3cbbc400d815e01f477c8031068200c40a5883d117220d447b807d1df2075c77d800d00e23c0405680111e0a01e408f93d1028a0f7c1f281491e1a053477f815527f23c0a0aac07901aa3a34123414d80f24f4403e8ef9017e047c0aa8f0b2e923c4a0a4c07927a201f477c81d71df6018c72d81a326521ba20a2c0790062052c41a91e100fa3be40eb8efb001a01c478080ad00223c1406a80c300c6396c08f80cf27f23c0cbfd8141846648c2018c00d00e23c0405680111e0a01f477c807901aa018c72d805f234a00c40028039006e46ac7858eff07820512056c11f011e023419d8f0280e3003403e8ef900f2035406180631cb6047c06781491dfe08c40c4883523c2466c14383c11e0e05040388f0524623c0c05684951dfa25d4046833a815b018c72d80cf02923bfc118807901aa030c0068189106a466c14383c1028247840388f0524623c0c144807d1df202b49d094c103ae3bea0a0c07d1df2052477f8231031220d48cd82871e0e003403c80d500c6396c02f816b02823bf449e8495029906260a48eff00c6396c01b807d00f203549ea8072829301f40318e5b27aa05220a6c08f011a003c7818efb13da0a1a0a4c00d00fa3be403c80d500c6396c0a68485029220ec0c488831dfa074c8ed86510421052603c80d500c6396c039814b000605220c4c4951e0d05360388f05001a01f477c807900c6396c056814903a63bf49e8814b106a466c0a68f0d2f864c6a0a6c07900fa3be40e98efd27a2075c77d800d018a02fc0318e5b023e4ca40a681891e163a34672418980b212f4017822f21fa0a2430a86cb2521053603c807d1df2074c77e93d100c6237472d414b80f201f477c81d31dfa4f4406a80631cb6237490b414980e23c1403e8ef900f2035406280631cb6017c49e91c3234a39cc41a91df000e180490b82890a3613d436585171e1902b603e8ef900f203540318e5b011e02340588f031df627b48c64071801a01f477c807901aa018c72d80f91dfa074c8c68f070782124c008808f011a5f2a008c07d1df201e407c8efd03a603f478880d500c6396c02f893d106a052a006c07d1df201e406a80631cb63c240ed800d1e0a03e477e816b0292604c006c07901aa018c72d805f00fa3be478481db0022470c8ef8867127a20d400680c500ee3c2c0568f01078e53b488488750c7609143658071002608e4a338f0d0c024a42056c00d00fa3be478481db00c6396c02f807901aa004449e883500ee3c2c0568031006e3bfc0a2c23b00f2030c05f80631cb6047c14f86cb005e537c25e8f0f1e1a25dc78a40ad801a01f477c8f0903b6018c72d805f00f20354008893d106a047c06791a530123bf414693d080ef018c72d803900ed00460068f0900fa3be403c80bf023e023c0488003001e3c0c78780111dfe08f4baa8f0b00ee20d48cd863b2f463c0203bc07901aa018c72d811f019e0bf403993d10159004603e8f0900f203540318e5b00221074780401180f23c2400681451dfa4f440318e5b011e) (ReplayFast.packedGroup 6 0x23144b78dc100ba0ba43008327070619847ce8f67177e473c3f387bf0c5e30ac1f18ade9f3b3e143f588b5222623144b78dc10cd61fdc31487e722d61c243248c211ca230926e0c66b1b823d2e3288f4a864f444c462896f064e42fa6e0cf9d0cc23704326881317e937067ce86610cd6204c6e04f9d8cc219acad38f85116a0e0c3f586610cd63e748e7835b1e2b193478a4f9d8df23e74615864d1c613e767ce8bf50c9a37027cec5e50fb208b4976936d09c213a4285961d0c36043c0174f91897a5b127c6c5e526da3a6c9e58ef69f0b1984335844d19953dce3b693209ecf1c1c3808c2900e230aa7a5c6490c9e300a78bc64f18113c563258c04916b19ac22386611aa121ae9568c5f0b4a15c2210c27106de583c3cb96eb245e4e1420fd33511690c9e3e18453070e484c1d291cf117a22fc46391d711c65814210848b09120c9c8aa810902da03940a3841f10d61bf48dd4e6982da39a2789d21d06313c46739813e9e1f3c3c5f1864b17bd3c3e32686531ae93c363268bb49e17584434a84e52d322382784c00d21053c1e130826f005d24a63df89289e0b4f846a1865117993c0e3278653185d3c062298420995f32bcb3e4eff9efa3a8c7d141b3ae7244fc0d94efdad2a17f26cdd69528590cbe199832f204507fe0ff8d9b185a07f45b74b2f96e22cbc1008ae69d631ecc3dc982890d354ac61b441f8842107c59d88691d613bee08c980a9df31edc3d987b92812533c40d86ec9def04cc09c802e99a3074466848d38d3a234a3c9c1d10f253bc6073978893b31efc4ec4ee981c2485a772c1e325c13b8e10f97749dbf16449274e519ca2232a76ec59329a13b6e2bd88b291b703f446d48b18b1e22c222ac80908a90f5e3ec83d680fb113403e405b81fa016a706c1831c193ae61ff89ce84830904b8a4eb381ae5e02423c033108d3a763ec977a9d2306f4a504e8d8e664752741c4012eb939fe39a92d29cfb1ccc73f4e738bca3a42737c1e522f511ee23d97289ccb019cb9e4e5f820648b272dc3992d71396639996ae9cab1f04ab34e51a952593a03dc17700f5393e22191409bb32024b0f4dd5872e56aa322c64521fd374e22195f29b9f3e7415e4dcd9e523082672c0ed2665336e2a38316851b190c14648e180aa2382668c0d929e932f609f805727212cee0eb8f728a730d143929346845f08bc76f852d0a4a147c76e422f845e2cec29c85311dc52cee847853f1db508be1179090966f532483b45278f5e1edc2934b2d897a4682541c715119507fe54181ff040e2faa541d52916591e2609d936c8e970d443a5878894c31d048ad49ed88a625424d1c3ff0ea125de0a183d892eb205c1bd89698e72426a4b0c76325a924062ac92910aad1186480846092b704e427485fc91f723ecafb8cda92a30e1c3e4494fa4d2056a4a5c4e10bf1250614a82990ef5249e9ef87e291ff147447f49178532549a486c6272cdd242e1e48905929242da47fc68b0df61b5a47dccbd0cb63342117c22f213d237e3dc8395072e06ccb7e48dd8f7e3ca4268954512ca26ec4b148db8b3e60ba46cc7d90c35235e8fc815891ab19bc06948d38eda4c843988737219522ee3eb96c6916f1a7435082e6916b0c8418c8447103522be84e879e914f1a54ac648a38c36043cb4448a185ba09321d3c383074d22760a18fbe91333fcc7d4816b1d5d225e15a8879868e0a7a43ac2352db10d5e237835690e711a43a8486f8436208a1cfc735073d219640684431f19216e1c3895c90b300fc26c92f30131116e12b845a90af095c42ac92f117e4adc359484f80c2017c0be484b8c3e3bd2411c375096120760e9820a8f3b05cc9de479382e25bca3acc3410d4e44ec00f813e893f0e0c77440f981f2127a3aac67526a51d4640684ab09521c9e76188048e4701b459b472181260bb4806471da5ea144238ac347258d1c3e07680a48e171d7496a46eb82e64a748c393bc8dd3041442d46e58472163ca61463b83c208a406184828c270a448b645ed858a57e22ebc1152a3916a6202829508d65a7a2bcc40f027617ec3dc85e90bd65bba2b5c44705b24f24a9e45658e2a234c20f41458e2e09ec0a2453b889a09ecb5141dd822207740da4527a5ea1452290c815271913f63ae84fb8faa202440244cb8e5e12562d29476801b003472884950e0e1c0472744959ca2125472a44af810e0afa24ac6a91ca23962249c4352141124645786b288bf07bc465445d8e6e0b64223831e88b724bc45f94470d6511563ae88048853114c0fe91a6883b17942f4970086cf20241b390aa87f75cccac9871709c6581a1f4c76125790f96224975900aa5d6a09bc38d07f604dc1dd43e38bca4db474d85f9027204cc2878eb887bf07f4a2f43dd86da0ae21edc50b2a350f663f38179105e25b21ebc69f0a1e1baa1e9c50b29390d7e226937a86bb11341368e8086b70d2c1a6435788920e34bac83f723e212a21a6cc1d0ca6379a1a5c7c10cc230443298dda868300ac010813e8677168c9f9406380c63d2c79982eb1e8d0c763f987f709510b2e0ee8ec8851b07a4b1e41bb83d206ea145c3952dcd091e7c282471ece05d4741424782de05a47374245a7a615e2121c7b10f720fba117cedf0a6a3b920d1c08b064a0bb48bb41898e664d84bc68728830b202c332916301a505562488e9c829b))) (q (ReplayFast.packedGroup 6 0x9b420c8a13137e1b2c4f4849f1f1e29023c6c34f06de2b2c4f494370f191ade55f868b00ce017453480c9017e01ac35b82b9131e0df235bcabf13e6019c036805d14d215542688a47049e1adc49a88e9085626fe565898f9472263a4dcc06900ce3d9473d81691cd926660368067286208ac9e395228457063c4c4805d0f7e26e41158a0f0dfa1f8c4b788e91332580452f89bf055a09c452b89d4937f1bf40358067245e0ae44df8a6494af291c034806706aa2ba42154a458e6e49d24ccc7bf148e26e41158a0f0dfa1f8c4b5882d019602fc03680670aae16b485c8999138e17543c3874121f219843138a8493331bf40c7806b00ce26444bf93dd04e2266415c89bf869e105a115c9b900ba08ac4df8a5f2dea531a115c9b9031e08acb0084e7132108ae0c78a47018e02fc0368a45147208b4115862d040e2b0ca5d4a4580ba295c522805d0c96196c52d4a45831e017406380bf00da01ac1168a45045618b47fb8ac3a00a1b448044a3980da019cb3a4a0f80ba01b40338a6728622aea504c453209642da4efc62703fa25da4dcd54512ca24bc34586f900ba277c35884d1137e26e24efd66b00ba295c4dfc06d00ce15524dcd3912ced26ce06580bf0ba9063e4c48405031d105e3df8416831f063c4d949a9919a453220bc743124d063e4ef806d031e26240338555017e032c2ab85d5135a093c2078417138e134450491230bf6048c035925f21ee1f4c3dd865b0d1228e44d489b9137e283a4dcd557118626e449986b714dd28e65098abf15920e049c14a0995861f0c55a8a3927d21bf49738a08956b2b049f48ab49587284c5658abf2c722b0a4dcc6530c9626e24efc01b1312103c0c78025138e0a0415690a11369271e03680672861063e4c4806b00ce41a40c782b913be065639e84e729c9063e0c79069135a2624207841700d2019c0ca8123138e26a453cc9cb0ca629f24fec4d1272126a63e187e312ca22fc8a689a90ca627f24e3c12300da01ac03382b90aae0d3c2d69127138e194c53c512780da01ac4df914d118620b43c587410dde27a455f91158dfa2ad24f4c7030dee2b0a4dfca130e0628220c7d069135a26240f8818f26fa17ec9ba85ff09a21ee40638023036a262420b9123222a291c0358067137e0ae41a7848d11ca259c4f48ac10e062ad24f4c6fd2a8a2aea4dfc7c3148e469c3f1845108a625bc47489bf13d228e67948aba93d3291c2158f2913d2523c51c49bf937e194c53951238f6a1ec4036806b0de141a603680670aae171c4da4a998c962a622a8c6fd00da019c7948551061d28de381949f1509286603580691fee0f1c7d0498d901658b24c4d069143228dc9c8898d0c96262251bd0ed20d228644d089b3146e262c3e084d109ce26447948995295243dc4ce89990e064f9a88bc9890ca625f251bd2ed296e204c2688a371329286603380691366066c0368067259a155a4d6c9ad0ca6286254fc9cb0cb6193454f511594fa192c54f506b80d2019c123506982c6031c05f822300d2019c0aa49b380ba26cc3298a569f6b3ed4036806b20d20f1c7dec60520693ed60348fbd1f6a18148354fbd80da01ac03490691f7944263e18926a1ff1cecb9750f980da01ac9f54aa388a201ac0349028949b1d0c3c34a47954608b432d8a4d0c96291a2ecc7cb0bb226d287bc06d00d61a743b6951490431eec21b882090e7110c43950eb8f821f0c50e50e1ab3e1ae286bd7190ea121be209886ea1ab04ecaeb9396a18b1ca439783451041322e1c38383191516be3a285af0f0d1c4e3a187130f0d3dbeb4c85f711c1144e3ea85130c3513ee3ea9669101213ec3ca879708fa495a3aac7552e3213ea795c47908a9054e18c832702a6533a790cf6f1e56071c0de8f209e4f022c0488f268c7f18fc2d196c88eaf4244bd78756a15f165c27f47578b220cac3c18756a157111c21c4ec58fba186ca7887b91d89026e2c6857f0b72472c04d50a18e7649da762d6251d89427e03285972381427677b85fca137426c33b44dd808613722fac80b2e6d17ce3dd85f50be600ba84dc80b1009424e01d81c3279d42462c887830b79227e0f1868687fb1efc3a19545203e0ff4493896b113e20b40748786a03f1efc80f508f815e16949a6508d843a03fa839c62f0c462d7282bc5cd0f350b3611a832d059921b60b7886ca09b1134a19501d836a110280cd0cb22fe0fb2781cf03181a19446fc4a5d8b4a2972389c57b0e25404e2348dab888610e25fbcdab0ca62fda808d0852ea640da806c5912455372e30294dc968318045998dcb0c422d027a1c08f01163d0a7f8c46f07ee1d427e8c80923b936fe5998b5f1b7e18ac7104fc3868215d275ecebd0ced1bee37d868b0da53e963258c269f4717e42ff935d1f3b17ac09f4dc18fea1fdc1b78271245e37043cb4f858c9a334a7b3c64d199937063fa87f704e253949c296eb083d0c9e19386610cd637046184e4983d206da6e0c7f524cd0c9e330866b08960c9c6bb48b58bca22d2289c4bd0ce6144a45ac5f91f223a6a193cf85116a0e0c3f5866b1ece19441938f9d239d0c9e3fb87eb1f0a22d46e08f670ca201741748601064e198438487010e0e3e8c3178e491c8a34a45b696eb1f19392672880711c913e8e33587eb1f0a22d47b3865122d23e76326835a9ecf3e143f588b52226) (q (ReplayFast.packedGroup 6 0x537a519c0052ac128be00296ac94570014b514a27800a5a9a50ec0052cb1286600295ea942f0014ae34a13800a5712271c00509c5283e0029440940300148d749f9800a4fd24f9c005277127a600293f693ab00149c44363800a0d8a4e5c005266d271e002933e937f001499349b9800a4b0a4dbc005258926d600292629367001489e40d3800a034a2e0c0050b8100be002802e935b001485e49a385b205e2146c75d269a0b643db928f051a44424d0c73b1ca126763998e5093331a8cb144995a48a0fba4c8c4912699263e87d86f4931720249c6497f8fae25fa32ac3871e02114ca079155091604240e081a710e219524c4c7b30f6e0e4422a91351d19261e173881b068620124c1c80921fd2606229929e92ff001423789a291a71024224836b04da234a1abc7d706ad25f600288090cca4cfca8b424b8686092c31f977e82f34a3c0bc8e8c92ef11244bb497b800a1ccc3ae88090f2a032439492c50f5e11524bcc005258a51d24bbc0050fae3fc2469d04d057e4414258489d9e5a3e6c378d0e311a51ade34e876d0e6118ce329864d1b4d176627694630bf915460918010894311e4ac5449f8f761246002926e891f1db4556419b800a59b20bcc6a32ec905565a08dbe82830b040a040c98e663f42063c413094d02fe09d937c80d71cdc3fc4069902a5552033d4152a15017607e923c804f043c0ad4025ad6e056a002c5d90009008e3488eac8037189c7cf400580ba006c4be8aa900ba001400d897d0cae3b5a00dc0c900361024034806702aa001402e80c7017e1984112401b8036008c02e813f26da0016035801b00460174013813f20d6001402e8027004a03241b58377133a25fc4c09601138e2644036c7031e9101ae02e9117000a03241ff90eb004a128400d802300ba009c09f806d00d62872036c06900ce01ac4db8a01029604ac24f406b8c4e066a002c01b00460174013813f017e0094064836b013e26844f989cb142604ac2a88004804f0094064837700ba01b40358069081205e4018937326ce497c01389a115962a3c5198abf1ef2050c4f4849715463f02013c025019210242248179077e01ac036936724be031c988824f26e600c48758027091e125c8368aa3144e49e4515448f804a03241b5805d069e3de4ba3897f132226543458491091e072c7be41799d0e017400d80c9081202fc012836b013e01a40bc89a113e6272c5478a3302863c642a8c09514f9062e25a84d882f301740648409004a0ddc1a790eb02f2062c319899d138e26442a88703132a2ac435b463380ba062c01280c906ee01ac03480670c4e055450e8a8b092e271c5428703205105e687587e512da20bc4d6805d0036032420480bf004a0dac04f817912fa262c06480691f723d347da849703963fea0bcc12301921024012806900ce0554064806b03e2125c7db8178848f189c4bb419b819201a4033824709423a8202ec0c90826066c4da402784ea03241bb805d004e445402ec6f90e062b02013c0c906ee09d455d4025804a0324035806708260af2012c06b00ce0af453c805d0de226d406483ff147201b4033855509a201ac15c824f0046006c01284e70fde22740138737027e4df49b685fb21d6448c55a8a5123d618cc5378a950ac62ada02ec6f1019201ac033802300360ae415e824f07fe0174a9189f9142e54e40c5813f26d924d640b9384913b443c064478d82461e2e2ed85fa8de30324035806708120af20c5c18b0c5e188c4c5418b930e189c52c40cb83160ef2013c0cb004e528a35bc9a1130644244ce4621abae0ef2109c12b239d083610980ab0419066e064806900ce087c0cd449f9eca39a44dc4417871e404a116c6bf0ff108ae3a196228323163c27c418f8dfa105a0c5c7b90bf9032611580c9031e0174036806b00d2019c24f86ef0e8243dc3e9949f0de253c411681910aae58045338a5914ca297c31387c10e06591c7e590471de6249c0a180e1031506462d6822d00da01a4035849f04561f4c37894f121ee527c377874124be063c02e80bf00ce3b9440190530d6e1e343108a670aaa1344bb881908c4301b4034806b0de253c492f905321d6527c377874100ba019c310878b2cca29623c6d0eb158a188454446b780d601a4036925f20a61bc4a78949f031e1e3444e86b7143a28dc7fc489da0123ffc3818a19144d1e36034899d145e2a2c3138aa6832301b4034806b093e032411587d30de253c4116925f20a643ac0c78a4700ce1e2c507899d145e2a2c9f382030c4e050ca5d8fbf1f923a247e284570b2606423c5c06d00d201ac37894f124be414c875949f0dde1d043108a85146e4f9a310ca47031e01a435b87e512d620b43c3878b0e06121c4c8889d144d08b6036806900d6127c06487d30de253c487b93c70dde497c0c7898900ba291c05f806714d226844bd8a8f0aaa155cbb8822d1dca200c75094bb20a6106451983b302863e9c7df8fc91f8a3e84118845908ae164c1019180845b188454f822c8d6f063c3139116893f08ac064849f14e6196c54c449f80ce01b402e8a631366155a115c0c900ba52a45318a3912f208b2064d3c7133208ac0c7805d148e032405f806900ce29a44d08abf093e1adc103822d14720df452a8ae8893f019c036898900ba29a42ab85ad0aaa134434586cb031e01ac3c682b9049e) (ReplayFast.packedGroup 6 0x253a235cfd11f0910760bf8cdd09361f7c20e846b0af232ba20ec40505321f6c7e48e7b195e0e3409b8a851f1905fe2e087db09361c0c66e8707074205fc2458dbd08d61072245c6ab02fe3e841d085c10fb6126c3818cdd28b6122c3138fd102561c0c8b4864d1aad122e355849b0e0617041d087db09151aae0bf8cdd09361c1c2358da682ff17041d087db19ba126c381870702fe36f473d841d9fa2193470b417f89361c0c66e85c1083a0e843ed817f0c4e122e7e8848a82ff126c3818cdd0b8210741d087db1fa205fc3268d9482ff170424d870319ba516c3838ef512da25bc41788e9091604ac0fe817e891719345b4417faa5e4814245817f04b6095c1948eb4883b0a643ed84051f9239ec20e85fb0bf204e45429701097a5bb22e0c49b0e06306c2e0849b0e061aac3138ae68d571aac7d083ff09361c0c5ed8fe925aa3ae461f90cd17320b1482745c18d56337424d87070fbe2ffc235c46b0cca1702355c49b0e06306c66e849b0e063c6c4348bed15ce430c4b2896312de22fc47486ab17620fe47db845109120d3c7cf96448d571c0c57386270f820a643ed86ab17b617d47f490688d5745a43c686aaa1af06042fd4f1b99ba126c3818e7b10d11aae8f686ab1e3542f62d592d4a13b11bc96a84a71ece387e2d5833f01a533766df849a96bb2d7470f862716e12d76316861f16b92bf657e8cdca10f3e7c15d507f85323a74835ce7309de4bb2554c1571551126e24d86612b0540a602c82b8a02f04d4017449b89363f1661b95830cb6193471d449b8dfa126c7e2446b88d60d940634fff8ca6380224dd5830cca17d424d846f0cce034c7f8c2211ecf0ffc1ba84a68937560c32d849b1ffe305224dd0291fd2560c3848da70cb61f6c2fa829920d2199482590171fe23d9c1c683f907da0fc445d8f9f248a043cb2282bb061a27a424d4ff18f823fc2834c39508f20fd4333924502b6110401494909fe33fc4b90864d1aa5412e60f864b180d40a63848da72b0639ee2fa880b2051170640586670b8239ea814c7db0532595c20280871f92591415d8a9906fa43a42e48686a02f189c7f84fff8c9a38427fcc4e115293fde5f3864d1b1d3fc63268b629fa34df465e81112f5a5a627e4c3992e0d3f16ac1865b1c721f7c3258e009f8749141fa4fc1aaea4a227dfc8e10bf93ee63278b489f6f0a641f587db07da5a5ca7796570a16289c0ad807f019a0304b2282bb15320df21eec08507b93ed63248e109f43118c1ff95529f3f3e3cb2b82990fb601fc0428a2707da0fc423f92e29f1f14243bb951a9f1b5bb497a97009cb7396cb634f7d8532583209bc273026d3de62858e9a9edf17bc53e4f658442208a6d7cdaf0ca62fea7a6d4230f593c6620989489e170e3c204939893ab104c4ea4e939712194c629416582ca3a4a783d59726d93bf61bb92010f313bde3ad93789dcb112480b40c7843e031a4a4c81928511dc61aa89488edf1dbc3b880d29daf1dbca3c85a12641263e4c793209d8b3f0cb104ec3a8120b9275ec39503da07a46e3d79f07e924fea8483f484971d74399824a900f371c4654179868605e22b1c2c50d1a201c2b189452b1224fa75bc1b500ee3bf2734c6531b49117e22f8ebc8c6718cc73448dd8d16237269ec75d0f29006e69e8ca71b4a04ac00d4ead858a5902750c68d2505092e22a824b02f136ce6d98bfc880311bc96a840114d2129a744c41326813a1e4e58318956f20cc4024079956e01e273dd08701a5369e6dc8da71ba139d64d685fa9cdb07f42154e6997e6192c5f74dd197de192c6e84dd3804a0faa6d3c64d0ca6196c6d34dd18cb62fca6dccdb90ca619446d44dc783de576c2414dbf8e063c0a6dccbf50c9e2fba13cc44d0bfa032c2f585e904f2099c0174db781860d2404482b89b67194c6d84bdd97ba35a63298d68996319cc0694ca9901a125c393473189221cc25a0d5f110092bde6588af70c4e32a259ccdd11672189c6db4b3589a22ba63d593569597370c59a86271b6517d623f85f49593193c6534ac58526524a561c2bb056e013407a80889583371c30f8db891ab17a42fc441d8f6a107220bc80d0cce105cb8b8a408eab19cc3aa44178cca26ca205c469101a58c440241af88d2105c8fa840b10ca57a4b6a8339042a086c46a81dc80f311a4204807910ca57a40d783750449298e1ba8a62957f51940da839d2bb12aee11080d2956f196c03cc46923ea105c1c7840910ca57a49cc836500f128ce3338a32800b00147b74ab5800a51fa558c00527812ab600294ea955300147624aa7800a435a2f9c0050be513ee00284fa90e700144394aa3800a427254fc0051f19238600288e08e4f00143934a99800a3c1a54ac0051ded2a3e0028f0a951700146e948d5800a235246fc00511bd1d460028750915f00144574a89800a49422bcc0050af10f8e00283e2819f0014067453b800a14ea0a2c00502891f4600287d08677001419d45d7800a175a542c00520fd29f60029662830b00140c243e9800a0fa23aac0050ea929e600291b094e700149d84a6f800a5d52534c0051d6d299e00296ba8e2f001438b4a65800a540a531c00524a5297e00292e894b7001473a4a59800a5cd252bc0052b49295600295fe94a30014b8c4a47800a5c92520c00526a528e60028ec287f700141fd4a37800a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x48b66bf865317d948ae325865b184948966878653178d484e65f8653176147e622188190fa611a4727865b100a2afe0f48abea37b13941c88f9ea36f0a5c8db5077a9060ae2297d6b31d9e14bc83b51b9a0f214bc76851ad8832467ea4182bea2e706c44ea506b974a192c5d44d058ca619346824efd8ca23bf280bd539196d0a5e52f82968cdb179432390e90cda5ce277ec6531a0d3b16835850f114534e6684864b1a3931466288d9f058a34e266ec6531af10a5e14b817f19ba1f4c3b188cb0cc2199c78d83471466120a66ec7072b052a8e3288d9893ab179c32386591d890a5e4ea90d515460ddc9ad84090432088414b80d30eca17143cc4aa3a1aa4d6c88587631df927564ea862f0c463374383817f202e2a8c74ece9d15c1405e8b98653202e30528b9cddf202f1f64976961920d5337631487072af1301e693864f1a1127563838cdd202e32e44ea87f71ca127563e18d8d0246275484e8c070c964df460f509d8f86052c74ec65316913376383817f148f2f043298d0890471d445538a4710452a8e22191ac8d770b148a1429b943a004214bc0c3052e59e20bfc17f0fae0a6c34b87351cfe5bfc2768a270f76564c4d6429b82fe0a6c35d826504ee26b48b946bb82fe0a6c20fc4e714cd0f5608797ec85371aec74e817f05361cf40388271083e2a8c405866719ba4d5423f951107aa0db49094aa382fe0a6c8dc841f84e21cf4404897906de107c9c2429b82fe1f5c14d827704ca26b42fd85f909ca1af4002429b954642740bf8e9d0536196c31987090e0246c461d509da3722a8e0bf919f0d761ce452f96fb23f25bfcac9802f135a427439c8fbf2b260b842fd811125d653e422746bb82fe1aec13b8265135a048413b8265135a1f5c51391bc8d7710143eb817f154613b42728a27244a1cf435d87bb135a0a44126924708f24062912c17f15461394ac98a9509da39d28ded1bd0f7506167df8667030946263329189044547f6922828b85160fd26dbd2452e15337640587d7100a2adc19f82951b6e007466e97ed23f948863e087bf198d42763eb83ff101a11bc84e8ab706ee4e1490bc9bf094d42761ff80c3019a089484e43d59e260f5290ad5490571484e33280d2a3f3202c3338fbf0cca47e406952118ee615c2906c695293a12f4ae6497990121e544bc87969d3b05fc4098e9c87ab0afc1ea82b8a3fb1b1436487b70fe647724b4c37912d147ee27684e5144e51342f2919d0e2d47763eb83f5052a2ada74ec5e502fe477427684e5144e513438b8e9d233947768ee817ea3f32a242e69384a3eb17c48ce4fbf88fe1dacba74e9d8fae05fc34a96a10bca37548d296151f7e0a6474e51a589ca46928cfc275233d47ce6f08653182d47c63298b4aa3d3194c5fc51e58ca6381a8efc4e723bb17e453391db8bd217ac8e251d989ce021c46ac8d524f92a8e36287b50d322a8a8eac7f707f5472e13a8e80a3931cf4a24519fa33e1fdc74051c584ee099401751c1935a3e3a8ddc4ab136e1a1a533d6f50d890a6e34a87db2c2a13b4272829b14cd46e66dc91b78e123c0a8d2c69509da299a29dcf9f0a7545068d29140a36319343298deaa35f113c9b84dc7821e04446e351ab994e194c5d151a5adfe1b043da87af1f7d107eb7586c9245e107a8d0c6972d4145ee273917aa33f564c1fc838d04ea1b0c1dd86991f3d46763ee971096db4b040fe820116d946363808f179e2e45528c5c9b3095945eeb7f86c10f6a2a8e34d8aa2a2831b2436184ed0e2d37f634d8a94929f0ddc49a417f82fe253c8a0866522f637f42e3866715121e645209189810a24028c3cbaf0ca632ea8c1cbe922fb194c6bd4dfd929e369c38387011866369c383894f0e0237f28bdc661228145be6198dfd8ca637f2578cbf90ca636b2448cae1169202545784559a87622442ac516d8b8e452c9ae85a7252145ae3a09456a2834504ac151698e825d3a8a0c6f9129e45048aa51638c5a187c5ac5161a2765a827fcd37d1ff24e428abc36f1fd945568aa8c2a997b32f49be51558ca637d28a0c94f227f1be478bc6511e2d44f622184632cc1449e40b859f0f1e172c55684aca2470894256511784ae158a88ac5a3221144463ac95c2a21f32bc09f4dc9902e0c743cb4dbb9b763722884c5e71f0543fe1bd879ea1f326b43dd50f78e661d6c3ca50eb890211fc82750e98bce1eea83fc6ed0dde1ed4350869f1f3e41fa850c7f72e1d41fe2a385fc94cf26b4533504f8b86172c069502988fe034a7a2c7f71e8911d623a847701a526561ca8994a02f560c3838db89fa31ed434f8fc99f3e17ea7dbc9b70f293e7e09e90169f1f2a542fd4f8d872a27fc4cac9952f3d3c6e37786ed0b4e5cea742c135150932be74285fa929f253c657907e9cf71e6442882b899bb0164b044caf82fe253c3b183da929f253c0bf4bff86de42825b4c7650a121bba4a7c2990fb61d8c465848108fe1bb4377869f0b4e1444b2480d290d3304c3298ddc8d57193470745c18c9a2d8224dc5e71f8111ae28480d282ff126c0bf86f90e061f7c701865318751076270802e82ff126c3838da702fe3df43da82990a16497c1ed97131f1e1de433a8a7d01a601fca9f855501fa40a20bfc49b0df21c0c0bf87df1ffe30ea0bfc41d02fe170414c87db09361c0c235838d07f2122e1f683f103d6) (ReplayFast.packedGroup 6 0x208a5cccbc7187e2e645f68f8117b5357670089698ca6170e2e189689a63412c678c6532f25085e10b89ac99b31de43764c8b903247da63fc6531bbd30de1c38424958b48749f1401b814a006c781870323be560a4b4cc3b0df230da4a5c17f1a5e1be46984765a3be006a3acc6491809172e225836b1e31170e37e870322dd15d60528f028ac71f043e18d14883b1f043e18d18842f0b5456241b3935a11920d5c5f91f3a17fa052c17f014a10740d980a50e760dbc0d588090f3d06ae00d80a50b96170c2b18a51042e06aa2b1c01b014a0dbc20e817f0fbe10842b1857504de09844d6847d0bf644ec3ff96988aeb3afc85a834906320a7c00f94728ac702941b7873b2b31156627480550bfd11f64d68465027e00bc2708ab488cb17ec4a58a94883b2684052440b881623144b787e50f861efc695440ba3da555c678421783c65d5a0d9c36f0e7611347b890b504da48520d5c8090e760d8c5208796814b202420e801b014a06e40d9873909ce0fec4b48dd906ce437ca7e80d3035641fa0dcc5c70cc24dbc8b68667231106ce20e81b3227e560a0d9d5830df24552052c01b23be006c1bb8c7f02fe107420b8dc91dfa202405287f70ab206e40d984691c9e12b40f1870f1d42119498b80852c92085c20581b50f6600a43b242178ffe3f04aec82b907360a7a0d9c17f083a006c77e84171b9202940dc8bcb06ee31fc10b8d5d0ac6322c06096490e8211f42f387590aea191c3ff81b28eb30d04a659108842f1d6410b456380360ddc2b18c7f8b861da43cc456382fe006c20e84171dfa02943fb83771012294475081e3095911f672286f919b231fc6fa8e31222e392a0dcc7d50bca4db46579110814b006c20e817f1dfa0ddc4048dd908fa1e7c1b393790eaa29442b181b9014a1d6630f862d22c61be45ab45639c9e110c89341b982fe107400d84171b923bf410b40a582fe006c20e84171b923574645880908fa1d545e593790e822904052836706ee3bf43fc90d1093a1d6433885fb0bd606e472286f91e42336463f8df51c62392c12785629c8b30a463e8e471c5e51647224f218df230ac66c8c7f04ae3c823acc7590ffe5a6409f801f00fe0154b4e421782fe560c6fb8cb70df2490c10b50d1a6f2202423e8a411bb229441bb81e3094d11f62e590fe83570e7423e81ab088141fe22794268ab30d1cab180850ab211cc52044178b8e0ddc3cc90a1082d35766ad86f91ab9105e401841697971efc5e55017a02e37da803cdf50ca2302277ec08708260d1a6e4d35b08123b940f08347010e0214112434786ee0afc15e900706920d1c6e44ea1902e08948c54e9389d213845174b198fb2142c2f28b189a2f17bcb444b698f720e4cb44441d803605fc20e8d170fa639443b188cb0fee07bc7498b691506120c83f97049bef3bf46fb4b69919607bc3b196490fa659a482780d30f320a9c5b44e93919607bc3b196490fa638141c7966922025b54069912f0cde01da702c8cb03de1d8c3e98a8309061bb4377833d2e0a1a7c28590d10579353604282b88eaf03a43ab48d98fb2142cb0e912d2da6519446c4d0983fa2c2258cc8a326d9256e6a6862716311196061846522451d96170904f01a651bc07f441d803650fc00d817f1a121d9465b4199810e1f642f2850b0332256cb28961d0839342600d817f1a12345c5789583042e37de5dc864f177d085eada8ea1042e193c5c84d179a2e006a684c01b02fe194432982171a1237dc3b2c76515e137deac18ea11bed3426329817f1a0a342468685e704ae17eca1085f88fe3232c0f787f10bca179c28486769a2f1d8c465855988e615623b2c377102e171c9b7889f2e0a1e64110876497ef104c2574af1919607bc2e38a332ed515661bb8471209e1e621e9c7d907a50a5e6bc865317cd067e88c85588037006c0cf870900361c048f2401b80360a5c39c959304ea5c8c3da86991f910a5e68b829715e21be45fb4d17852e006c68b817f1a8b113439d8f7104da0dbc85a832105720adc20794829a2f1c04383801b052e05fc8b787392dfe5be49208a2f22e209d4ac98f9f002227543298bc318722e545f486bb17ad2ff6329959097971f043e18d1693ab38146a28d0a8037006c8c3819f852e2ff46d986530dfa36b200dc01b230e46aa00dc01b0842492a00dd187231a492c39c96ff236e0e0492988152df23a4c6d786330d22179c3fc801b0ca6564c0178f8f22e627545e5844f033e31943a094108037179cb7c96ff230e2fbcac9802f1f1e2cc48b986570035494e8c38db8a36f461c8db524ba31a1be48c38bf6a31b461c14b8af0a30f0a5c8c68701230d46363848701231a479614b91e5187548de325864f1c6135166308d7b0d763512210c8090841463614b92370e724634920d6f92dfe1c043179593135a3e3c8f8d1f115c5463614b9237231a4904380924aa4a3194c702524b852e492c604864b249f196c610524b8e725be4ac989ad2dfe3e3c14b92438f86052c8f852418e0205fc91fcbc30ca6342a8c6c297231948ee3288d28a46f0a5c383870122dd108639d842097fb2fe437e8bfc8ecb1d940694d8d8cae18ca14bc2971b4d23362f387c3119a3632887c5e722e6443c9be51b782fe5ba2511d3db037a288a14bc709052e46dc91ac65b246748c4606864b184948c6329864d1bdd)) (q (ReplayFast.packedGroup 6 0x7ae3ec81ea849b02b412693990f723e72126c0ad04da19a4038835d089a50f43e98279075604f454290e919b20a4c12686ed05821d042b292750602199c6a68ab08acb560c6a88d771bee38cc3468453070e1592334c0ad089a09b418bc4e909c250f47498a2b0bee285a0f5c50b0bca5a22056c1eb0fa602b413a94f30fee1a54b138317241a0a4ca1e84e509da00ba18bc69509ca13b451796e083d702b434a84e72c4d02b618b80ad071a0fe43ed829907da0fc40f587631f7e1bbc6eb85a71e365924a2a4317815a19a418b86d386ee4d6c20784490da50c5e334914f0cd2103c18b80ac900f1ee42f585e9143a0eea18bc7630fa62a0c7028f1b0cc20c5a334c0ad0cd21124204837726b61b4eab186a18ec611c44df87988cd302b43508a33100d0f6634691470da6093c5908d7317be00440a181230cd204f41ec80a703963c7a403c6a1015a1fc440348d997762f145dc84d5285d201e3b187d315062bc478d47f18fb217949b68b191d891a8640386a100361f4cac18df7161242fa350c6a10fe202b2403c0ad100e1a8635080ac900f1f4c3b18a83100e3c6a3f8c7d316661fc4403838f1c6e3f443dd4807919607bc3b188071506381433793911512243473d46a18bca1f643358675062e11141c7940711b23ada18bc7630cea232c54184830dde030cb82850b062d02b62bc8d5b015910760e0842487af17848ca40ad9ee20f5c05689511f72107400d87e312ca233c32d86a114fa19345cc4a7d9c7e36546918d570d7631e2350d0730d42369a525ca8521f125460568f02921b098c13983b31ce91dc64d684d68bbb059c7e544d7849e0ecc870448b826a066a1acc72314f902b62bc87d3015a0d641c683f90532122a1acc0ad071a4eb41fc82990fa60fc40ab8a1d20fd02b67b880ac859309cc02b83be815b2dbc48683591f7202b43e087c30592577a056c01b09ae1f841c785dd0bce02b49be9391026a285a2eec965128624bc00d87d31c6625443b245af8ca2307a26bd14f16650d662bc84d6859319445dd42c780361f0c3f0896f11d2258c463896b105a25944678d511c66450c9ed84531e020f242d7808f058e0b2424481d106b2460226bc01b121a2dbc6d387d318a23a1432d84d70bba3c3467b45dd901617743268ad1170a2eec75090c28bbb202c1a58c471d421f8226bc7d316de2434628865b0036369c742880b0d961dc43e187e112ca250c4b18b871fee1a34b2393ff268a135c525864d17c22f242ee885a94971f0c6c08d37164a292c1c3885b0bc208c23b8c77117d619346c9477180361f0c3f0896f11d2258c4638965119e1dc47508c4c970f1f0c3f08963118e259446782351d422e1c3268c4a9d4325bc474896b105a0d547b596229d0b188c317865b15b619345a94c519b4e3f0462885e726fa4e447c58caf026a285c25f8a2e98a3006c6bb8d511c661f9c4b28963119e231c11a8df6921b1e241eb87d3081211247428391072624345c9cf9f143a0efa486c50f16d10f5e2f283d7071e410a34fcf9f26d90f5e5b78da70cc23f04750866120961f4c2f28ec30cc23f0400d869f0f6e0e445c9890d0d1a17943f093ff12ca13444a185fd1f3e143c1eb916b2dc92e4e113801b0d26177c8288ffd18a20b141038c7c8d3f198411385e52dc238dc83f86890d3e093c7cf866b1aa241447c38ffd1f8e0b140e48b92a0ff1794b708e3707761a7c7cf504b8cd638ca750c5e50cc2412c1d58ea10bf9412e2f29043adc238dc7e84fc18c5218bc7734fb9888a59ca3b8c7c3046a450c22983c90ee212227cece93072233642fe4e858fa63c84204911f26ce1eec1398e849ee3112478c4f21881211243dc85eb0bd2066a78cc73f1abf20343fc4b6f8d4211146af967316dd392e6f68c230c96302a6f6c64d0ca637b26afc4452cae0fe48ae8e81026a28725b7c6a1003637dcac187c30fc61f4c584c965125e250cadc8951871e11148a3868d049e0044a1e813d150a1eec4d68293049a592c37647c9803613446fb95830f864f9cadc46a18d4217e42ff87b10f6a1ee42f585e9027a00bc50e8e4a8d4313a42708a2f0ab61a8413182930f9209322adc4e909c23e7c73a432d95a2194458442358d763c0422993db03822e344a88acc8217006c3f3896512861b2c6af8df72b0655fc08585e7270204f409a8f83150a156caa08b6f2cf61d04b15410b8f86006c3f38963118e25944678e331aa2591c34683c91e02450c022885b046a0cb425c810a9d4313446afc01b0fce25944978df72b0655fca228b6fab6e56d45b784291abd392e149824d219a1bb26adc7db071a0a641fc8faf0d423f4266cc135027a4e447cf89ad150a141c26788270a9d31fe2fc85ff0bd23e7a486c7c31bed207e1b582be8f934334b7194bf0ddd1eb6bb3890c8ecb56bcad34127824e08c2052d54f2ccd006e052801a8d273ee45b545df97aa19446ad43cd9d3a189c199cc7f182902963b280a50e060a2632d8d308463231c0a187c9079a08c419982891126207c34985df0f592dc63e98cd889c70e1c821413184ea138c20783bb076e04c48ea457596e2193c5a744e38f6e0e441c984e32c4d029605292350ae938ae71386f91c55391e9c886591f1613842b94e458ca62d3a718d34916f13726204844904da0dac78593991df20c6a411c7d30cca) (q (ReplayFast.packedGroup 6 0x2dfc5bd8af316ee521c5049275088a2c7a0d0c01b085207f41eb8445189a10ac6b3410d9796369c0be801b0fc225bc474896b105a24dc4b2892f12c61fdc4c183d70db62dfc5bd8af31336265c5ad8b77069e1d2ca438f292172094c12c9623085613d42698489049e1344073859103ea276432d80cb232a0f1c1e18b67024617840d0810c9307258c48c8d891b461d2667c84f50c191b6e3fb801b07ae2dfc5bd8af316b60d5427a93a320c90f5e0fe848d07ae32042158e5287af0f5c00d8f2923d6134412780cb1c6e048c1aa824718dd0f5e72b8355190505f600d87e112de23a44b1891912d620b44b2892f17d630fc57289c3138a30e460c8c35172e10ac3a591330d1647ac27a81431caa134c129825903ee182c3a483d682932a0c3ef81490e760dbc0be8dc104e20c846a291ac82fb2a0c5e5801b0fc2259449787df130610640be82271ff607fc6148b870d1a5114268939108162eac6bb440bab9e4d5a0bec98302921cec5418bcb00361f844b2892f102a4d546d3817d08161b6c59a865314462c1458588dd1619288e5e5972119d51b6e5ce8bc3178223745d9440b91f62f14587972119e505f63ef81490e7620549aa8da7130610645418bcb00361f844b188c714962bf40be824f2c8e102c6498cc5194227b457f417d8e7620549aa87e112ca233c0be8f9302962c2458d8a23165105f63f0865306de25b4417896b126e2c0c34886db05060ad4037948306320b0464c914315ea07f41ef83c702f91b6e36d84f519652c0e6518b010852325257ecafd16122b8460a8be713da2f5257ecba717422b3c4f68b9e9497006c3f08963118e259445f892f11f62f247c98d151496372246ccbc111b22eda4c1c98302911c166158c1715c644dc61046078e7611349b8414995062f2c00d87e112d624dc3ef814904e234bc20c8607044e3fec0ff8b030e0a2cbc57e8b1103fa194c0a58cf496232fb41038c2e96074b045b6917c8c0f1f7c6978419029209c45418bcb00361f844b1891912d624dc6ca8b03247e1c146808c8f178e346458884f50c0e459a581c73d00361f844b188c712ca22fc5d78b0317b6507c7224bdb98362fb457389ed1a562f6a581cca517622c0c2148c971a57111c93a4baf8e7a09c400d87e112c625ac49b870513822ebca9c8f9323e6049c8f847058d22407c3a1818f05821b641a7831905061c125d7c01b19462c046958bae9b2b2f2c00d87e111f65c7c00d8f9302460f1468a974b09a236546cc8b7f029630fa6ccc96b12065a6c6d74d95969a052c6054d2f829214ee138853a9a5b1cf493a4145889a50f40a2813d019514ee39e96ff2dd61b24276853a979330d45bb941f11f505263ef801b02922f22695c80b08524d5464a4d15987204ac5bd4ae9aa7213443568ae8878b30640958b5a8293369c5418bcb00361f844b58937078a05246978d2b1a5a008c68a41499b4e2f2c00d87e112d620b449b8965125e5c7ca2296831a1e05246854c29985254cca6c8d98878b09b4226943d02ba369c5418bcb00361f844b2892f1c4a420c7e58d950d1a511426885f90bb617a44ae8515078a5b0415590469b2b006c226943d02ba3f2c6d38bcb0fc236540a18b7b09ea3ca48518e5f89a25e3c28a4e25803623fc5e587e112d624dc1998fc5004645ba47fc01b186a2ddc6cf8e25085207f46b185518aa2091a0a4c74311fe05226bec6fb1af938de00d8e5716fe30fc7168f2903fa1344702c2471baf048c0654dc98df62d326cac965125e38a437d8de288ef03444df41af88ee3af203cc1af00f1364e40a90569ab7037484940e981d2424264fc0b3193d1f1607387c49a9b02347934d2187c23bea684c4352029132e265872a99b31634bc348df80be4eca0d1c39911bd036e06d81a286570cac806447b819a11ea65ac0351cbd1b9629486e482971f0c0a54721869e1c82374c1750dd1327e05894b0991b1cdc9ca4c518c4650ba070c0e11d4d1f162c78e6280471f1401141278082231c1c089db024d1a3e7cb825e89a7134c34786b098532f9c570820718512f663ef8bc98832420a5d5cb990ca234225cccbbf040e2b425c3cc9f2abe53545d54b858b6642e25b7c80b1d412cd66469683190d2c263f38965117e24bc3468b3528892bc65c18ba11d422ec2542d65d28892a0e0568a7d8fbe106400d9082949704ac60c8beb13da2f62519c8152b75285e5d289518c9a32d2334c7c3070245943f04573a0ea41ec28e908082171024826813d1e160dac2b994cf0cd102b6056810b08cf103c226826d08cd085e00d864d16ce3854690824703fa364a085c10b071e02b41368011027a1134a1e8a85042e1f4c3dd48d3969a194c57247658c9a2f622b9d39904da0ad4a418089286a030c75845659c6651143b243019bda302a126d109222a15ca085c0ad049a042c6e487f311a5042e056830104f202b4180807106ba09346d385651f82042a2b2c0ad0602159403e826d0fa60934226943d0cc2199438e961d0eef1f4c52545658f720eac2fe4301815a01c43e9824d1b4e0c0477c856500e21f4c1808f2313421134136943d15862e4c25e8f770eee19a41b682a90ba6251a334c26d233e50d22b2c0ad00e209343e98301089a09b41d58620860301f4b1d424d815a09b41268409223e0dac15f8ef9243a50d213cd68d2731) (ReplayFast.packedGroup 6 0x176c3dc885b27320f5c3b28d54824b04345418bcb00361f844b188c712ca22fc49781ff024e04948c187e112ca24bc4a1896d105e25bc474823122de1f844b2892f228e1a34a22804509a2270428d87e112ca17e42ff93910bb6048c4ae838b0712094c571864d16c9094e3f0896d105e258c48c8143048e182c0bd8203096a237a118cc6d1b0e305c5ac8e2303fa451c2158352824f2f2c3f089630fbe1064118812716121eb45804231982e331c0a58b58824b2a0c5e5801b0fc2259449788bf12c6231c0ff89c1021a25b4417844d04da47cc1298be91656294c6ce9147288a13440228279024604941de837f046109e60a1817b00de2352129c01b15062f2c3f08965125e22fc4b188c703fe47cc136810d04a6511426883d904f1094e6198b7504a607f42a843d984da11344978bcb0d1a511426880cb024604f42fc85db07ae216c58e89df17ad0f5e13683d6846b08d44d643d78bf223544d682ab046b0b54a4941ff803630e46d18e4d1c522dec11a941f03fa23ec12381ff0246098c13987712da9049e4e08b75024e337a1e3ccc52d0632ca129cb751c4627b46b042359c522dec4f68d6483eb5bfc28a41a19936328c0118ca482fb0724215410d803604345ec414992ca22fc4b187ab0f8d049ea9c81271f250436541810d029205f40d0865319e906865e5801b0fc225bc474896b126e5c743298cfb160e340c685865103fa008c3488d07091a489472a8815069e1ce4adf417d82922ee43258df70cb62ef20a4c10d02922a0c5e5801b02fa06841138db903ea094c11a87392df6029cb7f959320123d7c0e38f9f1f29094e113801b0ca6402410081fd168d07d65418bcb034236e400d87e112c624644b5890303ea2f945f48be115aa2f7c89b83d90b6107d60d0822702fa043413a814915062f2c00d87e112d610741298f032e46402429390a309ea2c8c60941a182fa04340a48a831796006c3f081a103ea35a413a8a831796006c11a88150e725c8cac98527284e111432989d51a660b946278d73058a13d482c423580361f844b589370ca648b46bd80231ae507d613a896f11d225ac416801b0ca60f1c0fa823518a608ac6d843c784ea006c40a87392df6029cac99427088a0b941e38b130d762baa1e3c42903fa3124246834f00c508d64b2865312c6231c4b589371286233c00d823503ea0f5c1e38b4300462d3a1e3c1fd07be11441e343d79a92008c69f43c780224b2c09182c1048e57e46f241f5969607f41e341a183ea37420bec01b02fa089c0d0417d8bc204340a4867902fa0f5c6b745e1821a05245fd8c0b02fa193c61643c792de23a4703842b18c107d65418bcb00361f844b18919078e0524086817d04ea2a0c5e5801b0fc210740fa88150e725becb9186c90a4e029c2689427088a258c463896b120625944678235179a2f3c27a85450b123d620fac01b0fc207d44b5441d84ea25ac4168965119e2e547c08bd7088a0044a1e813d0e2e5c8c61d8b85181105f613a8a831796006c3f089631232231c0be81ff083a1d246c4441d95062f2c00d87e112c605f433c83d784ea2a0c5e5801b0fc225bc4748965119e194c326865507ae04f409a871711a6318c0fe97230856382a1ebc0111a8d09666378b5b1cda38b20ffc01b1c522dec6d189ed03fa15446b2417d92322b9461c817d18310436541810d03fe096491d8651180e193479489fd1a3509666d3822717762f0c5e08bb517323ca427a8e5f200907fe6d3810d03fe2a0c5e5801b0fc2258c48c896507ae0964551892f288a13449c88d7684b32f9412c8be717c22b5489b8f2907b327f45f143d7821a07fc1138a831796006c3f08965125e0f5c1ec8c2920110f66a228a850ca21344091864d2722383c4ef8b6087af2f2c00d95830fc2259449794452d0613449c883c38eb2300a12ccc1718661c144fe8c5083ff089c00d81a183fe4022086c10d11b2196c682410d82922a0c0868da703420f0c66e8bcb00361f844b2892f2d062c843f08965125e511426896830d1a233c1ec8d3310b6176c2fe8123070e313c6b982c5083a091a0d0cda70786068432d8cf08343006c5e587e112ca258c463896d105e25bc47483c30ca6250c467892f228e134c32682350342196c5a241a1849e4d140fe83df091a213c22c845704b2068432d8c4a834300440d08c5886a707f41ef848d109e116422b835305d64cf4a0e9640878f2fa45f0817d15a90f0e5e5801b0fc225941e18da700361f844b2892f078e2b84b418ad8878f006c3f089631232259449783c70df60a221e3c17d18010f0e4978bf918665a0c604425986a60bac99e96410b2a21320fac25303ea2b9a129c82d126e1d0c0119623171907d600d87e112c6246460d817d89ea050c306410d82922a0c5e5801b0fc22594497810d02fa35bc6d18d7d1b3d05f65e5801b0fc205f44b288a9125e07d41298bcb00361f844b18919085207f49b884451b4e35946b18d4f1e5213d40a1824709a2182c09185db0bf907d63fb81f504a72dec59e8dc916ed07d600d842903fa0f7c228925104a607d46d3425391fe32046b18dff049e4b2c04a82c105ed07d600d8f2923d61bec268824f1c0a378a0d0c123048d05f64b2892f17f630e461a86fb181504360a48a831796006c3f0896f11d22594467892f1b4e05f408689830342)))) (q (q (ReplayFast.packedGroup 6 0x11400d82790bca567434944b595be18a456b4279814a4f9c268939104aa19442e0425595be187c56d419584aa041c2268d2d008a18bc6d382550cc209e432980450c4e377c0ca801b008a12d43138107089a1f0c34683fd27ce43241bf84d1049e193403e9391076e0f5c6a542798f86006c0ca87e312ca24bc02284b504aa189c0838279089a006c60a8bcf0d1a4f9c864838f09a2093c03e842987ae0eda0cac0450c5e041c214819517b910a6022862f1b4e006c3e180450c4e10a43f18965125e194c25c92ed09a251146bc44b9808a189c08387c3003636141fe8387003634d46c2838f0d1a4f9c864807d09a2093c88083d7815a0f5a214cbe107be2f9a12ac0450c5a18bc3138107003609540ca83859b52194c5fa42558f8621a41ef9582832b09ec2738144820f01140ca842880331f0c3f18965117e4534973804112c6231c1c089db12861a349a293e704aa041c4ae83850ca6193425c88250032178c47a862309b110a60c787c300361f8c4b2892f0702473c091936d0bfe1344a228e9d26ea10760fb86531686188c59841f795b6188c56b4195883a011431786270f86006c3ef87e312ca22fc0fb8195102636320cac19515ee507c5f841f78f86006c3f18965117e24bc0fb92ed26da1344091944503ff453465c41f78f861f8c4b288bf03ee4f9c26885ff2722048c8a681fe883b01143e1801b0fc6259445f84290839041e02087e312ca250c346934527ce09544ae810709724a549de4235935a1ee411a82d50506547c85544b58f861f8c4b188c7070e114c1e5816d234d10a6316862f0c4e10a46568f071b6910a640993752b2e2bea20ec62d0f861f8c4b288bf125e10742f2936d0bf2048c268914d288a335a20ec62d0c4e1f0c3f18965117e24bc57d8e19229a048c542440b9b06204c6b643fd8fc6259434693e7284625721efd59b25d90f6634a96e0878b2abc32889c88717122407387470e8a0e2622c9298840b22fc1c0963e808b08141c480450cae05ea1c4c2051bed0d4e2708c7e852f12d43724205808a1984adc838900361f0c1a987e112d620b41028a7d015a011414b88130cc208ae7818db91e2e4a8c1158a4d0afa16dc62e4297852e01121c4c2050a7629f21a9c20514fa011413a97230e72564c34c869e852f19843358d76850b16dc5264205808a006c85f8965125e081413cd2ed09a2511413c4205808a0814ac142798cae34c2102c01b0f8608143f042598cea32c2118d71b0a463b4a102c965125e3f34a2241f3a16a0ad2092d04f0f3d043627a85451d821b5a022c10d008a006c0924045808a5c7c0228a47008a2a0c5e5801b0fc22594497944509a24e440bdcd052bd9049e3a184eb0afa1e1a022c01b021a0114092ca8309ce235453382b1210501160868a831796006c0928127040a094c14b87e112ca24bca2284d1228e01144a1934512d624dc14282310a3625b441785ff2ece4e44091817b03e61934592417b82f62b52129cbe10ca635ca102c01b15060434092812717960814129976704b2194c5a4976702f509660bd8ae084a72f2c3f08965125e51142689147008a250c9a2896b126e0a14118851b12da20bc2ff939102460d4c10bc2170ca619345a2421795ba192c56c420586661f840fd8964840709e4609864f180107fe5d3864d198107ee497944509a24e440fcc15d0373194c3268dda82bb3a646084127824e04345418bcb02ba07e40dc8b7683f32a0c5e5810d024e057409281b915ca3ca426885ff2722048c10b41b9aece006c0bdc1431f95057600d87e112de23a460c8d8904b219440dc8e1c824f05ec3ef801b15060434092812702ba10645e587e112ca22fc0fb87ad15c2427457f41f7998a3054a0f8b5682f71f7c00d8a83021a0494093815d08322f2c3f08965117e24bca228ae902f61eb40c7cacf0ca62be20bdc01b15062f2c3f08965117e24bca228ae902f62e9c3288cc282f7006c5418bcb0fc22594497944509a21a44086896b105a250c5ff840b19921c4c659415d97961f844b6882f089a09b4a1e815d03ee07fc0fc8be71652050c551826d089a0e8430386211f4e3684091901f031e3aa40bd41f984da113428d8bcb0fc225944a1892f228e51149a284d1008a080c59387e112d624dc142823112da20bc4b1891903f2375c0f9c143048e05ec0f981fb245107e60a18be5226e2f8c9c08123048e05ec10281f92451080e497944509a21a445e586070bf217fc2ed87b9027a216c9cc83fd07ae34ea0ffcbcb0fc225945f08d8503fe19446c141ff925e511426886910c0e17e46c585db10b60ff20fbc26d089a2f2c3f0896b126e08c40ff828504a63a74a1e815d0fc225b441781430a3618847d38123048e05ec0fe81f7040600dc4de922884a72f2c12943538286091c0bd81f7040648a2142c6910e9a13dc36b42538fc225944979147288a01142688943268a1a4428d85f90bfe4e442ed87b9024604f442d8e9727320e2c1c483d704a62c5c3268ad283ff2f2c3f081ff12c909e632986511bb908c6348874f050907fe136844d0d2224bc5e58621066604f4a2284d10bf24e442ed87b910b64e641eb8d4b0c9a2f3a093c12711f63e4c1e281230fbe10643d6937d1bda2b92093c26d11fe0494345826d089a04345418bcb00361f844b28621027a3ca426885f92722) (q (ReplayFast.packedGroup 6 0x4f8432786bb172107265e686bb1715043607080450f86006c3f18019008204ec0a280cb26ea36e4824844512d620b408684ed145e09ec1158f030d961a543e990e9058d04363fb903e8197011400c80410276032c135827f1ce9032e82480cb09da28aa020c01b01c20064022813b0082119c086914f0bbd043635d914518f901063e187e312ca1a349ff804109a211149c085fd1aa2176c42d40418f864ffcb2384d1049e032a00cc10d008200640e481ff0ca62e9c3118ba283ff32cc3118ca68393139c0a4d3910329043600d804501c2006402081ff0cf21f0c3f18965117e453409192e7049e0e044b788e902c64df42fd814926ea176c74b92330c6608143118385085607240864205a6ea4df4319862300e247ca0ffc7c30fc6259445f914d02464df4101937503fd080e329864b0c9e30720ffc1ff0c52188c6ee41ff9b4a187c6d441f78c52188c70d410d8f861f8c4b188c70702276c4b788e912d620b44b288a926fe10acb1183552172039c3a38745071220aa020c041021a068632d819585d641aa086ccb70083006435487c301c2006c3f1896f11d2258c4638965119e22fc022816307024b9c8a6824f0246043433c937d0bf64dd42ff84ed029248cc31980410ca619340e486551a8210ac11a8c5a80831ec4973824f07021f0c3f18963118e25ac4168041032a2f3411a880b1d422e2a0cac64b0b662f4485c8235171d05262fd87b52e4504363e180e100361f8c4b288bf229a048c00c804502c6043478193751b72080c3e1801b0fc6259445f914d024641244b788e912d624dc46780231e2e1f4c0ca86510ca6193432a8d430292379a0cac7c300361f8c4b288bf229a048c82486a9008206546028bd30c96052460e4195a092193c3248bcd180605262f39381020e13b40d88a12821b1f0c00d87e300324b9c12797732c2236e478b88090d22052426882030f861f8c4b589370d22240c0864041a5ce1f0c3f18965117e4534020838112c6231c46786bb08a63c048a183cb021208cc12f888f025d0066129801b008a03840d08205032a19e43e187e312ca250c497896302c64f9c9a28019073613441c385f90bfe4e442f481ff03ee0ccc15582eb8ca62542155c7c30fc625bc474896b105a2e0c4d3842b2c460d541c590b8832b006c0b18194840b0814129ccb900361f0c3f18965117e453409182aa840b0bac02281a10f86038400d87e312ca22fc34693ff040a13442fc85ff27221ec42f4825303ee0c92199cf8517610c963e187e32466202c5788ea10c9a310a0fbc44703ee2a52175c01b2b061f0c3f18965117e4ffc5748cb684a71f0c3f18965125e258c9ff839b161213441c3939103ff2e7c3268c9083431f0c00d87e312ca22fc02281a104a607fc3e1801b0fc62594497816327ce006426885ff27220d7cb428623078d094e3e1801b0fc6259445f825303ff0aac09181fe85574df469842538f86006c3f18965125e4ffc58484d10bfe4e441af96852d06285a102d14d0f1a4d5a0d0c7c300361f8c4b287c92b0632dc3468204832b065400c8cb6832b522c3298df30c3e377a070c3df04a6006c022819507ae0ff40d0840b0d2a0ff43e1816300361f8c4b28bdd0666188c3d885e92106573483082a705560a8c82e90671de6408419282eb01c1102e022819507fa0f5c00d807103431f0c3f1896512d62f7449b81a104a60e04311840b0ca60ccc6bf8d7b0bb653da205cbed00462fa21fec4e726ea17e40998a670bd247121ebc3d707bf15e402243d7803606543e187e312ca0ccc3da85e90bd64714b914333917e17ec19981230ca645345d043338bf6048c8a68c98832b0654022813b0bfe02fc3e184d100360cca1cdc68d1e9a1ac21afd36f031a5db20cac01b0f860654091937d0bfe1344199d3e71fed06563e187e312ca22fc0ca914d27ce2e84268864d2722327213dc7d104ea1edcb91414584f605141af904909da28ba0fbc39b05aa10fc8008076820f179cb5e4045820e234c0fb80450c5a041c33095b283ef01143168627020e387460c865b0c9a3852083c10703ee085e583865315a107de022862f020e07dc10b88132dd1085e3178627177633f427393910c9a34420fbc0450c5a18bc3138107042e19840fb42178c4e5c220fbcd271a2633fc58c92ed2cd634a2083c045020e0ccc0fb866b042d07de20e84e703ed0cce083801b0f863a749f384d103ef4e4410b4107808a189c317862d03ee0ccc33080450c4e18bc08381fb9cd22fc2083c045020e189c0fb81fb00361f0c3f1896f11d2139c2fc93910f6a531c1c2815d03fa194c2158de4870b31a43268b8c86670ccc409838486672ccc273939104f31aac60941fb83ee0114316862f0c4e102c3308d6b09ce4e446c0864d17c107de0fb8661008a189c19980450f86006c3f189650c4e07ea0fbc0450c5a189c0fb801b2b061f0c1ef41f7982619343e493911c1d06568a68ca0820f041c22682791a5a09e433081950f86011400d87df07ae07dc1fe8b570c462ce21fec7df27ce134432693911596188c5a943d7832a10a43298b49032a041c22687c300361a341fe93e721920dfc1c384d1049e193403e9391076e0f5c58b4429832a041c22687c300362b8434683fd27ce43241bf838709a2093c03e842915a512e63918b6884f3041c29d81950f86) (ReplayFast.packedGroup 6 0x42c13183be82171024224810b07fa447c3d98665154d042e0858429095601e4043880d089204c41b2826d2c650d96406844906ca0dacb19410b88120eb422487d3021609b4255827500f214341a38f18875b1024085826304e611241e3840900f2112408584ab0a1a143c3a884731e4213841d683b927021edc1ef84b90ced0f7e1ba8aa70a060f7c2a943ad80561024224827304ea09b4131880d075a1ddc1a396328a1f1024224810b04c609cc1e380790056141468b450d901a021415784b914a212a2255c10b0892102413984ab04c601e41e384e1270d13de2b7910889571024224810b04c609cc03c83c71e42138435187bb075a17f2214c079010e10243698346881715bca1643f1981e19346f843bf80f2156c27b436588120afa1acce090ca630f2164c5090d3a4f4a031c06304f5042e204911d00f23a4cb46407988120b2486a8079055e1124205810a859301e422483bf220a042c03c8449077e012407a90d5011101e6164975900f21f74204838d06b20fc411d803107ca0a641b2441d805647d21b2d2ed026a4f64913947c86b301e4bac87dd071a055c2f292ed21fa29ca164c35905922064204807908920d944a484b1043215e420e83b90f721ecc1c983910c3620642048079089228742878428883b0b241b2835900aa11242048949103212c410c857900f2098c2eb84290fb210721b2c2c90a260d9422482c908120ff440c80790956086432f80d286b30b2420480790a1a44743d987b908920efc40c84b106b2463c20ec41d0c35143620482c90a1a125c22485508a27112424b88190a6914361b2840908920efc88e839105920ff41c987b30f72206403c84ab231e086430d80d30a1a2e4a20ec2bf00aa0eb4131851d0dc20af21acc44908390b261ac840900f211242f282c904c609cc9e583c6859301e42f283590812112488e82c90bf10d661ac852e8973442c085435986ee0d62164c2c90e450d6686a89770892205c20484a90962078403c87d50af215f4164835909720ee21acc7d50bca04d445183590a2515f697680788af3463cb9681588a77042443645358d0e03f43c8859d0ba505c67ca85dd1de505ae77f817102d63db2291c7330f3d14767c48f6f005d133e34e96e088174d4429143d7832e520a03cc40900f10ef67518e8a813b027480443898f7217a47cf83bc80f34354224807908160dd4079810b901a12c203cc449021614ec0858449071213dc16480792966447488082bf07221c8c6d396dd06ca0dd4267894680f3112427b826300f20b2408590d5078e12f44bb8f2d07ad1036206908280f301e408584f706ca0dd4224826305920f1c25e802b1b4e4fc41e584cfaefa14d21ebc2bd0852373c43c88190af10e2e92283ea871309b440f410b8892042c1c483d7223a0efca0b838b237a147439f438b87160f5e1c483d712ee0ddc26782bc8a5314a475744cf9dca098c40c8449104621e21ebc4f707120f5c35f941687af042cb388389a1aa11241c4911d077e0e4409e83c70afa205c26784bd1b4e251c3c883d7096115f62248389223a0e441df813d078e133c25e852f9b4e173c4a344cf87160e261c4935b21aa13dc2678155221648046d3844904c609cc1e384bd0a5d13de79085f8899f0e243e684f687af442c9004389a1aa0f5c1c4815504ea173c00684cf1de6369cb3f8ec687af02b43e68dfa82ab0f5c0aa410ba1aa042a2bcc467094d133e6d383d7099d0f1e51783c687af2ccc1eb416fa06a05bc7d44551903246ea2a2c5450d9e1b4483e4545a05e1b3481c453b902e4e3229ac5d30b3e29e4398452fa0f2399c7684529a05e14a4819452789221caa291d105077d14761bb82be89ef100c1a342218442290220ed11d07221072275c0d923210bbe8058f3705de408a267d0971de65b0429a88112159119e06180cd04490bee17d961688530af443c84a8883b225c254431186223b82206d4db1da5102e9f68089027a0efa1fec8191ec90f2e29783ca87bf209c26743af966e0ebc8388ece87af0f5c315861d16bd0f5e5b986251c4108be2e7822e87973b4c840852920f50f1e7cf83b8875f41bc28e8eca81f703ec2ea438bad1a44721c4c40d21e10e1638b8a2728990d7e6ed864d18010cce91b8deb0c9237d2192d1b118110bae10182c787860aae328864d1bcd0a1614280231bb909fe317862316ad09ee13d86531d1d09ee5c5864d18b5043613d8653021909ee6a0864d1799094e3e0834b0c9a3a6211ac5e7020e12fc32342058e760812115c299210d08161b7829920ee0c820ffc7d705321d8c78d4045849e0bda00cc019008a072632d817a828b2efc3268d1a81c3093c20840459bee00660708019008a02fc72540e18f86006c3f18965117e006447d914d02464df4725404182461fa200cc0190cc20102053c0770021010600c80450f121f0c00d87e312ca22fc00c85e5135232da00cc041008a0064053813b26fa4dd4065c6330c4607e2053c0190f86011400d813b2d1e029a020c01901c20114020801b0f8604ec2ff84d127ce17ec2ed80bf0aee029c0a280cb088a07243e187e312ca450c42d8711215107260e486530c9a35020e4c1c9021b192c5e840cb8bfe188435f9274814f02fc69840418032032c222804501c2006c020813b028a043413f83af014e3e1c7a781cd0392))) (q (ReplayFast.packedGroup 6 0x9ea125c1c1014e00441c69369026e091c14887d7071104de00880a703820e3409d93690fae098c09b8316848f1f5c45d913b1cb5079e1c5843a838302fc3998011071a029c77787d71f7e1d7440484550902070413182730f2a0a6c8279695271a0ed455a41c183ce02fa008c0bf0216006439981c1088a4dc400841c18216006405f824704e6098c12589ad038240ec204424b8ce219bc54480c8848f02fc085801903cf1ccc3ae80a7220226241dd813d026a149c24890cb0e52079c399875d027a04d424887290a4e440440484f70ada3e7c33882db1512034c3cd80f70569070639988090eba0704125879b0f5e5b7474641c18496434c1e340bf814e02fc1c682790381081e25f824c83830cb405f80a7071a1f5c0e0820704c609cc1a1916114e631fa103c0bf071a07042f28661014e0cb40bf9369220204f409a866b0bf213441038565125a24ac6a883331c6648cc2f6827a8383029c05f838d0fae0cb40e0817f048e0e3c131827321f21f5c89d86a70986132416696c6871f0cb405f80a7071a1f5c9b481352d8e0a441c4c135027a00bc9138448848f0cb405f80a7048e098c1398343871a081c4d69776865b029c09d840a86231f5c23f829507d90b3615283110aaa369a14dc491005e51b4394872f0eea0b7a0e0c0bf071a029c0e082798fb60a64056869d0f763ebc09d8806838302fc1c680a704f2111488096d5229207042454279817e1f5c0bf838d04f20b34127826304e60bd414d4317900e2ad43dd913b09710bd62f390e905ea55347c142f5a1d24e0489d8a72859b09e405380bf071a4da409a813b059a3a0408587f50fae05fc9198f0f04f63a843f342cd8fae19ac874910911760a44aa64279817e05fc13c8247049e09cc13187d7071a0a6e4d687bb0d123f1c698427f8f821efc7114279848e093c05f87d702fe0e34874865b0d123f1cac14247817e029c1c69369027a04d409d82078fae12443dd8faf052226b20e0c7d72cb6572c23c89991b6d066e34586d8817f029c0cd910104e6098cb6a838f017e07048a48661026a0d4c2248777040d07060cd838f014e440413182732daa1f7c09a83530eee3c220cdc279017d05ae3e9876d0d3a1bb434e876d0fa6432c39587152bb902fe175866b017e042c00c8011038205ac052939109a2066a0e0c5e702621f4c34e90e907223f220b5c10b003200440b540a782160fe400c80a703821ccc404875d0cb6148403484450762092c3d887af0bfa3a343948f232dba3dea0e0c10b07f2006405380110382089e399875d04961ebc746872903cf1ccc404875d01921e54b6e802d21a5070639988090ff20ec49be40a782160fe400c840f014e0704330865b048e11141c782cd121a18840f382dd06a61124103cda709a209fc311862f1e522d620e0c3f90216103c05380190022070444e8019040e4db40fec5e5075604d409e82268383103c2a8939126fa19ac48684d10762029418b819b9e52458c8aa40a787f2042c00c80a70022103c0fe816b0fa61a7487483ab26f905ae00c866b2afe560c5e587e50c721c344b788e912c6231c4b288cf1e0637dc0b593db1e0207040cd416ba7c205aa0fec019113a560c14d81fd1aed0a6e3df8332814f196c1fc810b00320a6c16680a71a610b361c784450fa61a742ad83bd07121eea053c10b1e1e0fe43308bcb0536202c3f28965125e0e3c222827b246654343818ea108a21ec421d84d71d76029a14dc3f904f3042c123c6610cb634c400c82470fa61db434e898d0cce120c38a83430dea438c35b424797963c3c0fec27b246604340fe817a840f02945e58b5d0e06081c3f14227892254d2103c96f11d2258c463896b105a35dc6a882070ca2193413c8b6113da346a103c5c3040e19245c7965f1849081e13c8bbf13da2b7a0fec4532a19066e3e193db070e450c2298f010792503ca8681d10212069c43b82cc82d731246a1960b16250046222898b071e0044222857508a210ecb6a8111033626648808273049e10e416e82c10af2560c8a48f030e060444091838f02161ddc8f582f51bee2db45fe8247040e3772008cf03071e11142ba8451087610e416e8579081e5b4c0858227058207f400882b12b061c0c0b582f483fb15e4207838f0222560c38182f5040e04f43bb829b13322f2c3f1896b12de20b447481fd172230ac60290b90b0a3ca20fec1fd0ca610ac62e42078ca2193c31682070fce25bc474842b17150bd6196857d0f860d543f1896512d625bc454882d11d20bd4b2f842b03962b7a2bac5b10af245242ba45b1881e15e42bac5751e06560c6fb870328c21f0c8d3950d03fa2e422bac693065a1f0c2be950d0ae915f65778651159915e6085957e8ab70a8c7cd45538eb61a74b094551ab2a3e2a21fc49121d1079e21f81e700ed14d61598f1283cf10e40f3843e8a5f55fc6fb871f1aa11476abf8df7228635421dec69d0779144e9c592850e51143e39b935e8a1b1c1c13f43bd852622820b5c16b077a39da14dcf9f0535140eafd8d9a897329cc1dd44ab809a2144ab28088889304f452b4429ad5644c2205c8070bf51026351835687fb0cfc1be40a181420c6a0f9d21d03e50f7e3ad8068878f1ebc1ab43b982622e4a1d6c7031c610d4e1a98f9e86cb1c0c5ae43578e66396439441318056102a085c80d06ae) (q (ReplayFast.packedGroup 6 0xe7a153c3b900ce032c20f82aa8197019c1dc865b083e032a033c2dd06ba0a9c3f380670666081c1f8433387d6019c1ae82a70fce0b741dc806306660fc61fc82c6866711e41ca87d70bce43a4ae984cd248a06c48ee83330fe613b436443eb854e019c1ae87e712d620b44b2894305ba0fac1f88421840e0b1a1f5c067073f018c3eb82eb072a0e7a033c2dd0cb60a9c1dc841f04a6019a1a4c7d7072a11e4a3a91dd156e053c1a2901c854f0b7400882a706920bac2f3937d040e4e446578235027d0d261a482dd0022018c15383b907d6108422792ea854f0044031834905ba1ce41dc9275030a0a9a207cde10c3e37d2205c7bb1bfa17ea1f5c7d7072a11e4ba781af0b5619dc1cfc5e71d4a574c19984ed27210a9e1f586671f7e20243eb847920d226544e382a727090b7603187d7069200441cf869709da139451387bb21d226b40f982d705ba0baa204c39f23420e121dcc06310260ee21fcc965128625ac41683f1ab72049e0938f0287db54946dd43b980220ee41e343eb8842113a11ac1b104690f7e1c8839e87a7200c31f8728851739bc1454349883e0d220f3c7dd03cd0eee14c83d2870b13b42728384840f3e2c9be820727210ee62f28e9b02425b121a4d22f00c60d2423792d5067e0ddc41987db05320ffcb0a8ac32d3e48321dbc0ad27010d26031834907761bca1a4d22f00c600441dd83b7101a11bc3eb84a70692119c1dc8ab6869311bc25381e325aa1f5c40683c70d0a4e1455b834900e6374a033c06724650ede1dd922f00c63a0c1ef880d08de1f5c96a90bd156e0edc18e84a7069222d4879807307da2e6c36385d903450f7e1dd806308de0edc1dc43c7a6da39cc2f28341233a04fa1ded6972fda0faa1ddc3ff00c50ee639c8817212a5aa2188c3ff0f5e1edc2378311156d0ede10f84a28557080c15543b584322aea1d8c46f0fae1d421c7d64318e10d7eac094a4853f04ac33442858f7e1f0c694424b9722194c62e422184320882056c3410499018e05687ed00c5047e209821f010e1984333913080c702b4031960f0e72584440b837706ce5dccac9829f0496104c15b406380c6107c142811f04060d7c3148db886bf3c546f3411f883e00441ae811f0cd60e3c9be428580c6107c32d8661050a0aae1af86230c650a1633086530c962fcc3118c1080c7018c781806306ba0ec43f380ad245e0d744b58937105a0aac60583c3023e0ed4604866b050a2fba155c96b105a24dc056922f06ba0aac08f83b50cd656e43288db9050a37d21d8c063245e0d741d8811f0cd62f2c3f0896512d620b41db43b5901a179c1da43b7928656e4093c12717f9047e2f386950fa6585408f90e909ca13b408e8a192ed10ed627386c90d8a047c9c087f70f6e1ebc34d90892bc20b8480943b18406018e91a841f00c50c0647d8c0b1a1a507c5a640638cc202b440c922f06ba0c04a7987d30cb658548fc87f702164834a1d8823054e018a180c661245e196c5e580678c66019c18083252c060d7a033c6530c96019c610874318450eae8398dbd0c4e2cfa10ac215043608e21c9c2d909950e2e2f8838a87233234029845c871f048c5e590b30fc6259445f914d071e18a4564438f9986188c656438b8faa203a1c4ca9526f90e1e3ec8a6486f305ec8a6819485bb1cd434b92750cb6113c43582dd135a029c3dd436d927e523a1aed22f00350d4e39983de8687317c9b082df01a251da199c7170be50cb63eb861107e90b9634e832d0f7502fe05f82e4865b18fc35b43218eda317a18fc0c12bdd0c5e38791190d0d0bd634e898e85b740040da42d3a1fa4bda11cc7750ee6034a0bcc7d509fa05e411c42cda812261a164c80d08e25cda15cc7c3070e20c215ac13500310a6e14d895a84f3141c164425584aa18b413c429b8c5a187c58a42798c4e304a13ac2750c5a187c576427595de189c63542739cfe006a136c3dd08d61bba008d637002209b46fd41358eda40f44c682d3026909b6008865b0279098e1bc8d92846341ec83a82310ae5092e25582b8848f5a444804239a58e11520fec72f0e521dd49f741f390d612fc956413d87e2194c7d24137a4221cba09ac6670905042e866917f100902fe16f9135019a03443ba909a81431cac39686a30ae10046008844d04da0284085835d00321cdc05f87d3091e3e6c76b889d2a960db4338923c817f02fc085813500220284826835d00321cdc136844d06da49ac18f82c1069e0edc1c983910f7244041dc852e817f0284008810b06ba006439b844d04da0c840f9850e81430044085835d003209b405f80a1009f3234027845c826b0044085835d00321cdc2269274814302fc207801102160d7400c8737089a09b409e81fd01420b5c93a813506a62cca09ac01106ba042c00c80bf0e6e113493a826d027a028416b8f9f09ee0b0428e40bf802209b422686208023004405f813523961fdc86f4135817e0e3400887d704ea0fe49b48057026a17dc38b87ba806f00dc11c40bf802209d408580ada45e0062053c7ff2eca1ca2008c0bf002226740564011814e004405f8eef026d07063338a40826f004405381c1071a02fc3eb81370ce619d4a2685e5048e098c353922718fd091e1c685f9244e1a9c1488a89056d04de00880a7071a070409b824705221f5c80c817f0496556c15082f520be) (ReplayFast.packedGroup 6 0x25a400886530c96120c3f18965117e05342688f29249d05362ff939106f1049e072816480d3017400c8733024e1be438380691ca2052e399814b1b5901a6383805d003201a41a98da680d3017400c8733102a05342e3806924ee1d7c44f8a88829b1c1c37c91e8824f017400c812722ae0044096414b8eba01a2096c65b032a3d2413d412780ba006400881270cb622740ca810d11ba0c92093c05d00322054093836f17fe369c26a81290cb6194c3258dcc82531ccca12412780ba00643998011235d01ce1ca90e880bb017403180732b0503c6113801a80e701740318127029603c41ff8fa1053211bc85e952703da01cc16d969f0aa219da039c46f07fe0a6403987d31f8208847be8da681e3052c1648127101a0174094844b06d603c42098e8910de2fdc258847308d6369c33986290c460a7c6ee40f1829604a44d0812700ba3f046d3814d01e20d94096414d86d6112c16487d3101a11a440284ad03c626fc11280f307ba1b9c2ab412d80ba049c0a58fc11b4e04a425c80f104aa0a6c1c186511dce577c10940f186d60b243e9866b0a16054c44e961d05ce0c6429a80f08253052c094814d1b4e1c1c093814b025205346d386290259053620987d3010e12bc65484290ce619d4531412980ba049c0a5814d1f82369c094801b0e0607aa094c12700ba12e47e08da7033e04a4316861f2bca19ac13a825507362d0a0a6c2c906ee1d8c465843b08e61e647e0904f1b4d052e0a58eb9029a006c39b831a829b0174008812702960dac26b8eb9057e092c0a684808497112c40684691fda12b40f1846722162adc3bd87b32c5e0fac894414d829a18b4125866b2bc9092e8b188dd053505361428cef239e048c2668f2909a223749bb829a82970174265805d09020c74096c48100ba04a67a4824a824f0f3409394130035049e1e6836b0896203402e8127025a0b24094841310de3a24258847308d619bc32782c6825312041e681271d72004402e81290fce259449788bf0ca237dc1e186692826048c1809687270104b609383cd1d72017424087e712ca258c45f81290ca237dc604868b1e523f4c3e341298c9e049e1e6836b1d72203402e81270d9612040a68c051a0e1f0c334814b0fc204b40948ee712ca258c2098bf71d1224bc46788c710ca369c22884d32c0a350c43a92a6829b0f342408eb900ba053214fc66f040505363298df704061f0c3349413024630b40a69380824f0f342258eb9101a017424084ed057e049c5a38c05053e341a15fc413057d049e3f3896512d6250c416812700d656e2276c3cd09af3ae439d831a899b30ac0958ee6879b01741e684cb80361c0c1138f0288770ddc3b1843a8973004465b443b9e8a10ecb2a43cd80ba120418e848100ba1f9c4b2885704950c7632784b883d72d742f291e303d6046426742bf86d6112c1e6954b057e0adc18e921d063242d423194ce8993004465f8cbb08b71ccc77b404188be24bc22d8651078601045c5445b925e31746f3804188b60104a6644b989723d2462e44b98ca212ae7a48b8a8903004402e8cb6879b112c1b587372a950b6e04382ba80bb018c144805d07fe05fcbac8eb905b50c4623787d704424b541ff8775052a0c446e942db8cb6406c0d0825704f508861ff8299122e5a5cbf64153856e0afc90e815280bb004411082db08261204645859d0ba65cc425182bb057e198c02e42db8442018c16d84ab012a32e41e68d31119a291a1d6c62702950256255801b2d261c1c6d3819f2ece0da437c87030fbe38042e18e2b075a252c64286270286025478e44ab8fbe1fc46ae44a3843e104c043842886d30b647968f9b0cb611a437842db8442018c16d8413043e322c2ce97311dc610a409192ed0cae134469885cb06be3bb413d435f8022065216dc06305b60da43f88563002232e4698835f148d0b6e1b4806309161244225836b2d261fc433282c90cb60b6c725825308d21a349f387e31f620432248cf490cb609ea245c011034111ae5078e868737095c04a8f3286d311ac2e5801100c65a4c1b4848307360652241c66117950e6e3f1896512c624bc698817b1c960e041cd431b86d6112ca7d8ac5063512060408375057d11ae03180110cb609ec6988f4903290ed640c83770036148c39993790b9a0ed44dc80c6876b20641bb801b0a46171439993790ec2173406992771b4e198c28642db90320ed4256422188d61dac11082db293511ae1bb88191e8a1e642e685c514a21a1425642e58fa60b92098c5e702610f0e10183c288bf192478a445d8e7625f2226c66120d11126547958e885f10bc684444580223afa21dc6a1119510e60089288876f12dc66c439d873a371a1c8c73308bd0de6091837886e3086c2534369a21e0eda113c80d12f603243ae873306e20da41bd879514f211cc40287b3136a19c4894822685b7199c4e342d98eda2632027c2d9191a0e44027801d00424e041fc87b705b64d8a1fcc0af211e15c21dbc5e71c8e140c1db43f19556193c53b43eb836232f21dcc5c721ed0e7e42084f8870b03dcb5443338b92020c8464067a9c651b2031c06300ce0b76bb187db0d2a0a64b0a920d2d420e12155cf0f04f63a8491942a7863e2ac2065c3951f8610ea04dc0dd0135019e1dc806701960aac59984e727220a9a155c2dd0556081c15342ab8196))))) (q (q (q (ReplayFast.packedGroup 6 0xda63e0953686cb17e42728a9486931ed49d789ac864b3a6c2828a9485431f74150431d9016199c32d8348824347044d681208637031c0e043119f7e0ec42378377242e4282180cfbf06ee11bc90b893485cb0f8c45a42db87621fdc14487d710e60b92144d0bd08de0b6c14442e5857e081a16dd0f303da5bdc23642c78bce4e4465784e5144e102a15fc5e70e6a1a5c87481310bb2289a15cc2810fde55ca15ac4472b950aae2e38815115e4dba150c3992e190a7e96a846f0ce23d9c11c4289a17a19da142c7b50f72396a136c7d708aa1ccc875815284b733a437b8ce684ab1f6c14c974084a720542e285ab0f35092e1ca84792695070640c866125aa11bc85e86671fe2070418880d2818f11bc85e866714c6031a109c0550501080e2d4846f217a19d4531837101a507de32886490c3e30420f5c7d708f23e320d0c3970c25067e0fb8ac08333118c4ff416580520e5c14896c682a7202469e414d935a127a0a5cf3d0daa3d62096d2e7025905263458e54828b23ac92d412d828a19443248bbc80d31aa40088068812b00ac0da40698082093c3ef814d029201a404a801901c21c0c3838df72a7204b47018df91b4e187c0f58de50ab60662096c14d012a052403480e10df237dc00c87331ca201041279539003204b4207409580d205240a68041049e1f7c0a987030e0e03c47018df91a1e30346d387c30702281ca9c8b4f0c3e104c0cc8de480d3053402087df02a6006c38380950296380c6d3855902ca01a41404165847e08f4172414b8e0e1be400d8129029502560a987070e0605240a6804102ca369c91986570129059637c801b049e05941da953882cb116c685415381c2052665b8153003205340a487030df21c1c65f8cbb06a6329a0a4c14d190e1f0c020824f0fc6259449781490d71054e65b814d02a61b2c0b2801b0e0613220b2c14d190e1f0c020824f02ca32fc9f4814989a205220b2c153029a0104127816512ca24bc8a3845b11f5054e0a6815282cb321c3e187e102ca105c65341658c461984659414d8082093c0a684850032059420887030e0e067c0d0865304063c0c6dc8df7094a154ca9c823d1ff209520d0c041049e47ac5fe419f8082093c0a6816508221c1c38191eb0426121400c80410252121400c87330082194c3258bf9184249dc32c85c7055e2a24331890082532054094409589460252094c129077239f43ad869d05425a2a0a6c653029905e6399837724ed05360a6801b0e061be40bc8bed133a2fa20bcc0f11e06006c07883690b8505360b280e181c20102096c7330259010602080632b06018c0208288825b19ac3ae84fb02f101764058667047251d43329028809f179c6ea8ff8808300440cf804102fe01740a6839503423d24027812d08be56e4328847918ba379c855948f2af6179c0d882c105aa3c0c80f9007195e1dda096c39502fe302c15587d708f2111c85582c1078655ec781901f200e128414c829e809f01040bf819f00ba06847a4814d009e04b20d0c05d196d05360cf805d0082108465b8f0511ba3fa4803412daede0aaa02ec04102fe0174096839503423d243eb86671016196c23c947504f6111c519836d291e11ec41990c10dbd04b602e819f008205fc0d086610cb6092c12982850fc619344b282b912c501760cf804102fe0174096804f056a12440bf8c410fae11e422a814d197d04b60cf8041025a1cdc0d0825b0fae199c330865b021a23748d885f50eda0a6413682f484b72f3432d88dd04b63022096c17f02590ae66058ba5179a1a347d942b599323d2462742ab89562e9214dc7d71e55049e333875d024d09d69a5915f1fd9067e008819f008211e43eb839502fe193c329864b053609d465b82032b723d245c88447215655ec1608f03203e30ac14c955d053f19ac06542758c96193c0bf880b0cb60d2ca3a8e4b04ea1f8c3a0868d0b024d0a14dc04108f21f5c0bf805d009e115414d8cb71e922e4214dc80b0cb60d2c15587e284eb392c1ad93e6833f01040cf82750c96092c142820704050a160bf865b0696403c7254275833e081c0ca419f8082067c39b81650ca6192c12588dd04ea3fa45fe42758cb6308412dc76d1ee6438ca8d424b821a072632d8f04833f01040bf81651e92193c329827b0cb62e420b2c1a1196d0536330880b05b23a8491087e2826b1a747be41279f7e1172034c48f02690106034814d1b7e049c02e8069002200643868cb71e9237dcabf84110f861f8c4b28963119e01040b288c7009e3ca40cf412780d205346df805d00d2004400c8cb70c9e194c6fb957f08223d245c887c304b6013ca528f0508a6469c415812705710536034805d00321ccc0a681c90df2394480341c980d237dc3e1805d2afe004465b814d00321c342088f490fc625944b188cf02ca01044638f2922ae067e4858f04829b017400c873300d2004465b864f0ca637dcabf814d0df239445fe414d8f861c347a487e3172225944b19157119e231c5e983c911ba2412034c069029a1c0c91a414d80ba05340e487c30fc6202c3e9865b055601740cf80188427194c915419f809e0ad20a6c01100ba006403187df029a380424187e312ca258c45f81531e9210440b28f291a1656141924165917e134435689bb0f5625741c08c45009e33aa0a9ccbb032a27f4794414d80c6) (q (ReplayFast.packedGroup 6 0x11ac07e90331d5e01ec7f98681043a3ea430b902f293223bc318421d80f63fcc23580ed220620ec90c40ed8c02002459d93151fb501ee300800908d6031406080c313963cdc759883511ee218c03d8fa9167610cc7ed407b8c0200243db846b01fa40cc06283e10232185c96c902f043a086c0c894dd0c76200c2599031086219ac12240278c02002423580fd20660314061902b00f63cdc0138ff301e627e47579027065240d407681d903b63f6c7d48617205e0744759883511ee0644a6e84b306671b7481841d182c605d4b698f7f072a4c22076ceaf0066022c23580d52451009e81581f1004e3abc07a804d094e40d40138eaf01ea409c243832903aa01ec79b808b0c02002423580fd2066030434080ed02c605cc0b68f7f1f52185c93d902f144e0194259839e81db022c2758a4f14860ccc4c2402783aa01ec79b808b0c02002423580fd2066035402f8033206a1a040bb802718ae20d441d8863127a220c197845719a24ff47ed8fa9086e4c6203dc0fd206603ac07780ed1d5e409c7f9848703aa01ec81a40278d0205dc91c8c56801340d40048eaf004e3cdc0768ff302ee03f4819868101de409c23590370f0a3ba441e883f117224544b880e90921062e2438420804f0024757903501fa40cc0608351205a062c0b1816f02ea3d5c7bf902f0c2e009a0c5c351205a074406280c303163fcc4fc902700123abc81a846b01fa40cc759940d106a20fc17482f105da23ac48a900b2046487c9a390390e1a1c9476d903086a3074406280c303163fcc4fc902700123abc81a846b01fa40cc1a88eb3281a20fc17482f105da24548059023243e4d1c81c872508fa1634818435183a20314061818b1fe627e40048eaf206a03f481980c102c605bc0ba8f7f004e043c30c86170c22489c47084b1205d074607e85892065062e0048eaf006640d423580fd20661a0462b8177106e20ec41f8843110624546688fdb031640b40e8820f8afe12ba0e8c46b01fa40cc06a80c11cc202642dc8f7f0b1a11720c5c0091d5e40d4019846b18ae20fc48a8837108603f481986810182161c952836b1cc2117a0a2c40f1efd002681a846b01fa40cc06a80c101d603cc79b8ff30d02002481685870316071c0df8f7f1fb6103c03b90310c7216340a29062831703ac79b80fd2066002481680bd8b0e40d40798ff30d0203d4813846b01aa4a94424891508f616fa004c009205e03d4813846b01fa40cc06284bd0a925b14288860f206e4be43c287991b6500260758f37011603cc7f980f5204e40d407e903301aa062c816804d001215fc81884bf0c7e57ec2b086dd0c723f6c0df81d1017a3a440d38f7f0202042424f8fa90c32060cbf640bd8b1e0194340887b234621c448a80bd10fa3bc41a8820e801303f4819858f01e63fcc0758f37206a11ac06087c51222243c8df8907108639847bf84ad001213e430086051f52060c01344ad81d63cdc0798ff31cc23dfc06a80c1013212b40df8639099301dc7ed418b81e63fcc0758f3708d603f48198587007e1f1448888f1031512c6813900b006e47fc74a44af9cd640c2256c0d50182398404c8edd08bd12ae30094dc892340ac241c8032071120607782bc842b164410a447d88d603f481980d5206e211c3c293c288f71e1481b40379d5e00dc80544739072211a236c46b01fa40cc06a85b90afe3cdc07790272fb240da235c0fd206640d4231c53d206d117e7bf845d881e40c2229c1c723265d0a21dc543206d1086401902a881f06fc7ed81111cb9102ea5a8fda8813503474a82e905da402c29c902281fb03dc07e82bc880705dc81a42f385e6506445543f387e619fc33d868287e7481c33e895887df093c1ae4375944e0fca154c1d512790a7e023947284b7096c671428989e20a2415482af0a8a406c81b8a9121090a2676a86cd1da508563bf85ba8407004410181a323420dd2101c2030e6a0c6c1ff92d50512085414f420387fe080a1bac011034610248e2801103461f740f385ef0e6a1a5ca898ed9218909661ba825883cf110c4bf419988c6110c1ca81e703310fae9b090e321490f8e39a945087bb4db40fd430187fe0c021e7c3cb25cd0f3613880628797093c03143c3879e10621dec27d04d200ba1dcd3f10f2d0ed639c8809076a1d742d18e7f0f2a1e5ca3b867114b50ed6ab896208427084c2ff43b1847a004414043af8e6625ec064815301fa16641d783b11d1a1ebc4db8454876319c450043af92f61ccc0a9801121a600b40109571050201021cdc01b0fc50de630a860f21f90146028947286ef17cca3b436b8b1a15ec4b942f5807201d490180df1fe90b6e3b682f485230c7cb52424381864b420d1c07f06360ffc16d407f838201fa0b2d1d3075101fe0d1824300fe0ffc3eb846f02ca11f41488399021e0fba148c07f1cea0a4414ac2850bf5090e0d183ff0fae11bc0b290bd1d72100c1e0829506ea32a453181e903da090c1f7839908fa13a42fe89551bf605fc7dd8ffd1da63fac5068f4e852b0ffc3eb846f1d7242f420184a721e6126c14a42858f620a1214ac0411bf5068e1ff87d703824b5423790bd1b4e0ef4110851703460aa446d83ca83470ffc3eb846f077a0a5411090bd0a2e369c0e084a721e6078c4df8ec9075e0dac1f781a300ae4df21b8c029003a0a021b5d69502b5) (ReplayFast.packedGroup 6 0x408c19c94912dba1cdc07c40c1802e40b402b80bb004e3fcc0b180010182130426196c32235030602b81df06ea02f624b82228177409c00b902d1e6e037404580271fe6058c0008011057a013481a90372cf20adc3c28549205e01942c780bb1f5205a47bf85f7027e00a408884e71fb60ae40eb82e901b645dc8118329060e40ac0f08f528177005c816800102c659e427380271fe6077c00b902d057a00040b196790a9240bc2c79027206e1e1415b804d01763cdc06e8225044619e424297d9122622e4ab6836120460ba41d8409981ba5d1404c40bb82c6000428d9678813714fc81a4017802e020e2999036802f3cdc00b80831d5e161c01f80271fe602e417e9485106e210c32892a48107005c75790271e6e11cc2c38845121224444a68e951dbe0ba4176900b2072408c11e8539068a0b84818870d1165005e79b8587007e020c025804920163dfc81b86af0136409c74a81a5108a005c26d409b8b0e00fc0138ff30172026c2c380dd004e3fcc0b1884512224a942dc81c30cf20b2c7ed408382c6000404180888173164451c9038813723c426f4083802213442d68fa2804f009c05d407b8b0e216201ed0390a0240c2013c0271efe05cc81a402788063abc0b18049021e0096008813e8013022c16f84f305d240e404b83372351001e0ba90348003002423580fd2066035401380b91fe60584000902d000e3abc06282f5007220d441b883b10e2210c441803d1fb6009495289e504163cdc33c80ef063e409c31c8487034e40ac0848118804b0004816846b01fa02e400380c51d5e0bd441f89151076220c00480271fe6058481980d5004a3cdc077902700f60c7c33c80e90422062c81c407b80024e4201ec001205a11ac07e80b9000e031475782f5106a23ac0049033018204740da94b501d90096000902d08d603f405c8007018a3abc17a883511d63fcc0049033018206fc0a28fdb206204740da863920c5001e00080b91fe6002406080eb1e6e001c0df8fdb023a4e440da4007800240b407e903301d602f479b4001a06a020c75780eb1e6e03d48138009004e02e47f9816108d603f481980d501821a0401281bf028a3f6c818807b2e72163404d841b086e00040038a812045009601280831d5e03ac79b8009004e02e47f9816101fa40cc94e8887122a05b401e84bd097e40bc818857f0f8905b607e9033004a02e47f98009004e058494e887f10861a040418eaf01d63cdc07a902701aa4c4c04c81dd0afe12fc818416183aa074c81581199a423ea201ec0eb1e6e00243d987b9007a00ec8058f7f02263992012c0b91fe6009c00487b70f6603040b1816d004a3ea2041c0b91fe603f481980c100de031408c8fa903a640d43408083107620fc441891524e60584818814509023cda0a2c1c70289058607e90330b1a11b208cc06f0172009c00481192fda06740048027018204640b0846b00ae289c2708da6818b02e401380090f6e1ecc0608163004a226205cc02700121edc3d980c101e63abc0bb80b9205a031406189f9204e03044e58f3701e63abc00487b30f7211ac07e90331d6620d48f081d10afe40c425f86dd2c423f6c38681dd12be070c7bf811300ae00bc470824920164ea481141dd8012030c17482f105da402c811823f00b2286416f41d188d63acc41b884300121ecc3dc80c3281a3a5417482ed2016408c11f805908720b7c2728a188173031406189f9204e03044e58f3701e63abc00487b30f7211ac07e903301aa161c05c8fdb03a24b74a0681c305d20bc47bf900b02260154470843909661aa4a6241d1818203cc757802700121edc3d9817782c600940b740b98182030c06289cb1e6e03f4819858713f2409c0798eaf001211ac03d80b9281903b631c8244817340d40e8816e80f700243db87b30f72030c17482ed0439009e00480fd20661804013902d00f602e47579203106a20fc47b886311d62454458902f0c2e40d47d480ed167640ac7ed925d023a3dfc0bb8ff303ba18e43218245a0c640c20bbc68106d652d481840b980f6009c816860108d603f481980d501ea03ac07980b9204e3cdc7f9902f0116161c30b90351f521a0403081d308a60cac7bf903902ee211448e863082ef00243d980fd20664a9498181bf05d20bb47ed9023085e422203dc07b01e63fcc05c902f0c2e02ee81a816d1f5102e6013902d01d63cdc01f80fd2066161c30088b111f2241c42184ac80f71804013902d01fa40cc757807b205e00e414b407b8c2e05ba013c60101fa40cc01380bb0172163c2c6902f2062185c81b90351f5201ec1228eaf02de05da122d02b097a11ac07e903301ea03cc2a49027094e3fccb6284870f0a232c6b84177a06e00243db87b30f7211ac07e903301aa031406080c31d5e05dc7f989cb13f23cdc81380330f0a21b475a810905d20bb47ed821d9042408a0bbceaf010620d443189571676040420540839d5e11ac90c407b81fa40cc01385910905009e81a80270012020c757807b02ee05bc0ba8ff307c2463c7bf408380121ecc3dc846b01fa40cc07a80f3204e3fcc34080830c3612f42a496c50d96200c3ab9038810703cc7f980eb1e6e03d4813804d0c0200243d987b908d603f481983e10232185cb44902f0106060c7bf81c70076499481884bf146e3994124872106322e2203dc0270c02))) (q (ReplayFast.packedGroup 6 0x3fcc2148cd11fb64e4c069847506460aa481540b781b600cc81780772062164c02b9033266a3cdc81a803f0cf2001c2a680b7220a3ea47f9860501b203d40fd81bf0cae198c26440db806640bc060d03500f314ac81b407780ae40cc019902f206a01e4757852d00ae40cc03c8eaf266a3cdc019902f000e3acc41d888311de40d401f8679000e5e143188fa90c02043c0c094b500ed01e625f977121b6153442895950266471491740578066015a03bcfdb19a23fca02bd02f206a14942c7803f0cf2000402b802b097e40c49998f3701ba15fc07e85b91d5e244403b91bf0955015e817805700ee3abc81a852501b6030479b4077a05e40d4292858f007e19e400380eb0c62246c48e903711ee2444bec94dd09fe409c81885450a02197424a4057a05e40d4292803f0cf2001c3008631123623dca6e90310cae5d92019c057206a00fc33c8007000212f40198eaf0a9202240c18fa9017603ec81984630c6207ec48d86630cae218c03b8078806700cc81980fb8a8e17dc86c97830fb2166c02b8001165a11242e9403381b63cdc01980fb097a40d401f8679000e14fc759883f122a03f42bf90310b42438caa081092ea2046481c877f206d046633c8001206e5f64813833f0cba034a084c0010b2240e432b865d0ede146207ec007206a14fc759883f122a20ec44188371086035c01f86790b7216442c69039206252d42048fdb204e334405c8ff281f70004076810f1f5204447ed81d7011a018425e803f0cf2001c00080fd0a3615242a38eaf206e40cc06b8eb301f620d40df88631fe62cec30081e30b4e4aac069903906464b2207ec10f1f5204447ed81d7020240d401f8679000e02ec0a388672206220441d8cd11fe64414757843b1d6503ee0eb803301ae001c2a080f91d6615fc41a883f206221c448a8f630c7251dc24a858b20721dfc2de40f583a6207430280f510f903e675980d725b503d647b886309f200540a340ef8002161c076d26b1e6d02ee30092a8807f00fc81990350176118c6d340eb8c0a03140c18fa88183001c759883b107e220c48a80c10c0a3ea40c08ff30d0233443e28fdb0afe0cca060c0071d6620ec477883510c6002431890310d023fcc0c086dd00f23ea205dc51b206a00fc0038001017603049358f372296141454a80eb11de20ec759957d1d5d03ae30080070c6a0de402040c1817600fc8a580bb007e4d7405d90370a3600fc8198007000217dc27093330a923cdc75780dd1d6620fc48a80c123de604481890390afe0852060c465000214246ea842903c6034c1648228817740dc81a803f2066001c00080bb09ce43b4075868101823fca075cb6b16e603560bf8068818b18141ea8fa8817b1a047f940bba06a40cc003902d2722153c87190310af62d1c3408ff303c6169c9768676807f0004b5280bb205a02f481884b7000e000428d9035018a04ec9358f37007e160c26c88ed11ea23dc41f8eb31d5e152c706902f1b963ea2062c0bb017a40c49769391206a40b400380c521da035406d8f370b062d1c30f8b5081b7000493540d5abce2d4a062c001018902f62cc80bb27225b242fc40bb8002336c81a902f017a146c2a684e1206e02ecbb885990baa532c06a80db039e3abc81a86dd1fb6078c0f68ff31f52037c29d40db8efa1c34817800101a60fa419190390a8a165c94d40d5800218043028fa903da4aec1f489788177000405d80c58b3a25ec2ea40bb8002336c05e854d017616742ea40bba95602ea05ec00119b6015c49282430b9e174453c859f031202ee81b920f0dde151400d8358816f060c42840098a5a002203ccb3b1fb5009e2968605001349247594007804e3fcc0048eaf02de40d40ba8f7f0302001c000816303be043c11180791e21001e0048eaf004e3fcc0b781df000e40cc0b18001016e171c11240b7804e3fcc00390330d0a009c7f98007206611dc07d4009800e40cc0b1885100123dfc0248011015704fc01bc1150bf10026003903302c6214479240078012009c7f9870f02c600040138ff3018a02ec11180bd015602dc40c848500124874003902f05d23d4c18a8313204e486c01b40bb8012487401380bb1fe502f600480271fe61c3c0008163004e3fcc00480c50432487475780e310321214003902f0b1e019418a8f5320160c2418980bc818b009c7f98163000203060f182248177077c7d480091d5e059c05d40bda04e45e481140078012009c7f98163000e520c2a491b50bfd001e00480271fe6001c05dd1b51efd005e4f482bc8013009c7f981e300123ea405d8017205a3cdc0138ff302c6000481a816f02d23abc7bf9105206e146c2a480c1017a40aa060d02f0c0a018406e808b03b628e481c854523a246fc85740098012058c0138ff303be057c14290d68013009c7f981df002e40b40b180010182056493d801d1efe002481a81751d5e152404440099e6e009c7f981df02c6030493d8f7f00765b4c7ed81c30176056405c801d0c0203742d68001205e0194004903124ca146c04485288013009c7f981df02c649ec7bf803b2da63f6c0e18159020200ac00e80290002031481581d9232e408c19c80091516088a062c33d0675030605d8f3701820312003c0071d5d03167bf82a10782009c7f981df02c600041118485092e066481588d7260e0e5c7ed81c32416) (q (ReplayFast.packedGroup 6 0x7c4005843b1d5e0054819801301363cda00ad035001610ec757851b03e2009404b804d2059002e01d9039002a40ac0ea9035010640c404880251efe00040058eaf006a037c62b805f106e20ec194832f1086220c8138ab100b600dc0f48f370d023f6c17f9033037a1ba497f902c801700ec81c8015205640d40f88083206200947bf80010092002c0238329065e409c55882af03d207b48058fdb032e04140de804310a240dc81686af096e1e7426e88f510c1010e0128f7f007640e40008015205601240058047065e2ac40f48fdb037a04140f68fa903aa40d40f880072066004c34086eb1e6e03d481680b7205d002e0f8808320620094030800b00ca3ea481780932066004c79b80b7205a15ec021409380ca40bc0308fa90c2e0094a57854b00f35204950404981ce0364819829f1e6d011e01d90390b56005481581d5206a020c8188091004a3dfc000920910a624f442188b910fa016c79b8047009206f404f8fdb05d207a4069833f2366409a024c1d5010640c40489209108624f443e805b1e6e470c47880072532012494e8679204e40cc46d854d206e024c816405b83aa00947bf8007038e004c992804904120ba4813848500b500ee00a902b03aa40d40f88083206202440128f7f000e1d0419b8097205a02e479b803b01b2071c009807900be3abc4288197295e40bc03284bb213e4ce4144887d0092409a02fc05f018901e60128f7f01723cdc0e380d9012e40b400a902b066e075481a80832062024428d80791d5e017c29691c3205e32d4044d3051f5101e628d80b91e6e004c0128097205a40d40f8804d800201340448197295e01e481740c5a2ea315a05cc097017240b205ed335206502e60009332816f152498283d68087020c81884b7004a3dfc021800709b223b447988eb10be159c0978639037a54247ed40a38b063cba04bc0252cb9024e0419031096e00947bf84dd0d5e0c348054015802a014e01285fe802b07bc00080530b3a27cc811903503e2020c8188025002a3abc4288197295e40bc25d90370a5626e44db903928723aac2a29027274e1e046334015a06a10ec06f80251efe00d40f7800100a616744f9903518ae20dc42193351e6e071c04b82ef002a40da029d035010640c40128f7f000e000481980130d023cdc4dc903901263abc01a80330a7e315cba8902d106a1e0c02991e1204e028c9fd830d05d2408c80582330661024e81a90330002004c79b89b9207207c404d80e70d02024c8178083206212ec81b877f274e46fc4888ef0812700044dc903903de020c81885a70126034c4f98323067a408c81380e90f06244c1db891f205a1d4c25e85492571026e81a80250a3614c42929483205a40bc04cd305032d024e0418001213207bc4f99438802700947bf81c70025021e00087850efe409c70f9038802f03348198eaf01c6017c00080172056076c15e80b914020f9c81140838c7e01ee01285fa80ef009400081df030e022400e804d1ce101be924807480b3150c81a401580260054757854d1b4d00f61328120802b004c0128f7f0076001c0378eb312be20d441b883b11ee46144419761002a3a7c7ed4015a04e0ba402c80251efe001c01e8077207201ec596902f02a20054097407ba0721af462f9771206201ec8178547097a166cafe90d880f712ec0a84077800e00042cf878f067e0ff4a028aad090a19e41068ff2807b409c19c89b48027004c75790330136004c757807b004a3dfc04181051fb640cc01d8007041e03e2009c013004a3dfc04181031f5204147ed810100ee40cc81b8007055e409c3c2803d1b6614f481a403d83ca021c92281590f9e05fc5c04013804a3dfc04181031f5204147ed81e500f601dc81980930002402c15d801305d20bbc178902706720df4242803d010e0964922403da06e00947bf80071586061c81a8ff30a7a1a046d982c30efe15fc01e4013a06e0aec80580251efe020c0828fdb02063ea4009801500f601dc81980dd0076001c04b8845237e223448e825f01322b0c81a853d1b661c0c0c380bd0c6d026628d8549010e40bc92286010321020e8198589206603740128f7f0076001c9e2407ba06640b40419033205a001c0128f7f254a211442e80dd277a005403d4077a06a1df481980251efe00ec03b90310afe1634231809880ef01dc012937d21c501de81a877d206600947bf803b205e14942c780990afe40c431f85fa80af12541a1404981ca493201fd385055e5c8a01bc0251efe001c0f681e303d23ea47f98fdb037a2072019d20324460daa012c025006600da012c033205a40d401280398a6e40da012c077205e00cc05b8fdb004a00e47578049002204fc97685f90f621ee42d380870e3900e67f98033205a40d401f8679000e000402b8038804b00cc816803f00021a1481980ef004a3abc07e80ec804b01240c68024816f00cca3285f8807300e462b4077806640b481a803f0cf2001c28f85f9022a01dc7d486052f0a246c47b886329ba2cec205903080ef00fc01985f9022a4e44976902d206a147c33c800700020604a848ff31fb65fb40c18eaf0072037c03a80579076220c66880ec806740d401f8679000e0004019902f00ca015c81993351e6e022c03b90310b26036c05b8eaf1d66035c00488351076180430280c511063ea42ce868503da) (ReplayFast.packedGroup 6 0x1f741cc81570be2043c8f18115002200a401587ef2e160c9c16987fd00d5045602084071bf5043e087811502ae0e643ee970a822b200c00e802b083a456c277410f821e00441e382dd2d29043e014802b152904263eb88090ce619d439c8a890f2e0424a63960f22821edc0ab88032e15042652f80c0813b27a4393404980322064019801b02120124031810f013a09dc24e822d0355043e13583be813b206413b8317013a06aa024c01102125d9c034803300360104aad82b100923d7c0b8889080934a5c02441098826006204ec09d1ebd014602887e681fb369c31480fc820b2de43138e2682071f5c22395cb08f257240f482a710090406008921280670404019801b02061f043f18965125e037e06f8e4a820700cc0dc803302b9040601981f90066188c31991df1a6100ce32d81010c52187c0fb803303f50406175801b0fbe4df49c8812309a200cc0aa83ed027632dca5390b328d603f403182c7049e1ef40b24033a72213442f3937d09c2139c10395b9008208d4ac188e10f7a00ca07ed5a11b4d03ee8898f0481f3110c25482fb2e4e36aa07ac603003103be47d801b228d03b6008841881d71e94074c17f0fc503963e180e39182259caab83ef0fc5037e00b914680930ecc02440dd827204cc0988a27087d001e00e800681b71c241b440d98e66054a06bc4050341031655f8e488183139c8fd40bd8a3608c205dc7b507a502e63dc832c814f1ebc05340b78dfe5a6a057c7d70899028e39b8392813f0f2c8f6409b86aa0fca021c043245d026634b80af279229ba04bc6fd0fc625944b588a9105a009685881412c4500263b687d300120092049c20311f502263ae83b526c1021e043825706aa0be404481cd0751022645f88e3039610aa043c257115622b446088e702fa0ea2041cead1ed25b6a01ac03507bd01ee0a58f6080f3471403140778dfa1c046d940758e121c045be406f9d5a3902032c0172a710186273827280bf079c034405b89ce4dd402cc05501550136333873906ce013440a89c70d0d014e1ca836c80a3259445f83a90329013639c88150d0a22ba024c055027d011e20280190279010e39983b918bd00ee2a2901080730b84af194d2804b0b24012403784e20f7a01ac697015e09a413e93c90ade00ba019c01b27cd009e35f9390804b1a5439a832127de1b0a00bc24f008100563da86bd0bf9004e01680210501002e670825a8013203496f400780522aa2000c0832062002c7f980090002025c8168547206600e400380131d5e000428d80251efe00d40048097205a151c81980e300ea20fc48a80832062163481b800b1fe616ec0f1808680030054000802526ed005600480150a22131c03d40158b4e0022000c009097a02ec0098eaf000240dc00a9033002e3ea49998f3700b200947bf80131d5e001c759883510c6497481589b70579005e9828008802b0024044800700263abc81b8541004a3dfc01a80e300ea20d443188390b5a00240058ff300022cec7ed85a7002e2ab2009c013206640d481b853d0012014c2a484bd017600941ee401380120094029936d2f05002600a8013205e002c7f98083206200947bf8007001240cc01390ef1d5e14a401a80e300dd009e0049033002a002c7f98013205e020c8188679004e487479b80dd0afe439c28d8076804f00248198083206240bc2c98eaf0a5200ca004c00b1fe61a1400a800b1fe6004c0419031205e001c00090ef1d5e40d4004852d1e6e537447e88ef0c6a5544020401580163fcc0128601002a40cc9be90f4802b40bc81a801300163fcc01390ef1d5e14b40128f7f006a18040419031000e0054071902d00ea20dc421803b274a3f6c6ad8036807740bc81a801300163fcc01390ef1d5e14b400380251efe00d40718075106a20dc42188eb0c020054816800103be08940a7803700163fcc00981df205e020c81880251efe356c2bf8fdb2f223b72013d02f206a18040058ff30026077c04190310b2619e434290330a4a00cc0138eae8067002c7f98083206200947bf8007006a038c0198075205a20fc48a85b9007315fc01bcce51e6d009e0128187052a057a009d02f1f523ef40098fa9010640c4817802701825372013c0251efe020c81884bb0b26002c7f98007000223e447e8907220615a49988b3b24ba1c341e08fdb205626e4a1c8493274210d424c8801059900560058ff303c6020c8188593000e480c0718835107e4c7447589151db6418c3b387430c7258c481c4013810640c40058ff30002004c8198015205a160c79b921d0b3a1a144df85d500a256c200acfa9002640cc817800b1fe6000400a8f37004e3abc2a686852d49009e0419031000e009c81a4015817a004e041903100163fcc2bf857b1e6e3394816400b83e2020c81880251efe40d400585930b1a40bc819801500263abc01a8c57106a218c01b902d0a8e4c1425e8fa901765d0a01bc1f1010640c40058593205e163481985952072005481a80251efe004c757803518ae20dc445883523c2000425b84d90b06157c2ae8f370f263f6c0f48ab114d2408c81393a92aa2402a009c1f1010640c40058593205e163481980250a96004c81680370c2e01e201bc0251efe07c40419031000e3ea40cb81032906028c79b4015a06a009428d843b1d5e004c01c902c80270264428400ba06a)))) (q (q (ReplayFast.packedGroup 6 0x5b3418280cd01a20a2c6a6807ba2425464a98405f82720024242801900361f9c0198091011e017c003912120b5001e00381ba80bf04e400d8884807304e400d87e70cc200ca018c9930c5a2a92004c07b0272051401c806914521f0c004803101e21f8a01cc139006205fc004814512c2017a004c009049e00e2004c0090272051403d8abd00d20044508808d011e45440f38a3e8073002409c814500f62af4034801114221f5c01c808d07fe3ae443989f11c92095c7ea407b82720f2c008800900f6284409c8145027602340479151147e110c4bf92e7146104ee0088a11027205fc1ae8a31049e09c40a789f080f700e40a28139129e31941e6815900f6006c0bf827308b6436c86c92ff138242ec09d407b828a253c09c83cd02b23194048808b011e471c7a385391eb9002609c803100f603a40348039001204020a7c08b011e0542004c139006201ec3f186fd138201c4004414180c21f8a03dc139007205140468091011e1e8c3e187bf138201ec06d817f0022281496a8eeb0e82050447d40db802227d203dc1390f7e27043e087c30f4600e40a2808d0122023c03d80db1442287c50a8469256218f43a0876d0036248c51640db80f604e43df89c1028a3e840a280db027205fc3d18039011a02440478a35147a4b543a08141924618f206dc1390f7e3bac4e0407b82721efc4e08031028a01ec0bf81410fce1fac775803280f704e43e18039008b28843258a1a807304e40a2804500d200e4018807b0886036c55e8a310f86057486e814f155e270442580630d2a2a3413282770d8213941c3415d82721cd41cd414f8272011401c80db14621f0c0a28069157a01ec221803121ba2abc86787e3133e45ec03b40db8cd604e40a2804500d200c40a78a872186036c42589931b4e128c552414f829e051403d80450cb604e4031824f02ba1cd400d92e71bed05762218d5e829f00444d5407b802201ec071c65b196d024e30189fa80f704e40228069012601ec51d40938072011409c83cd01261f0c0048a3f27ae038c46840098062051409c87e300361bf400489c0812704e4046808f029e285203dd5810281011609c817f006205140228eeb00bf1f8c3df89c0808b05fc33580330fcd00e6049814500be1ce440b80450272022c04783cd129e564c03d815d007244647a3415d844e051203dcc65129e04e41e6873900360d74139869708b642ec28992ff138201ec09d405f8272051403480450062369c51487c300be006c38087331dee2702049c13902fe00c40a2870b12c219ac019944f138101160a2804507fe0c42022c031028a04e4034804514521f0c02f801b02f2116c5528efd219e264a02fc7e30271011609c89750e7201340319551079a253c632826507f600ac022801b04e61a5c22d957719b60d5c85d807a808b0244045808f1eba29747a34031828a25944678093008a017c7d5803114e2194c4de4031919e04e4034815d006105ce09c80691452555c5054167a8a6282a080ca970c9629c202fc139157a017c51f93d702010116008804512ca250c45f81672aee04e450881731461059e101913d14222b1c0ac824f0122023ca9683a2808b25940b38a3f102e1ce4886813900c6274c454808b011e01120b3c01112ca233c9eb9213009a059a0b8c6910e35059e4b288cf27ae32da049c1450126059a0b7c8cf011a023c0ba89f5186e27da0b3c96502ce05bc09c806902e22ae4b498177954a193c5384175919e4f5c45f8139142a05ce1e5955682e304e41e6816682df250c048808f0e3257e41b987a70f5227043a08921119e0234048808f101a1f4c402845108d218f421381c91469059e09c806912ca250c467808d011e059cafc837313821d040b78a2913d6138c40687d325be28ea0b7c13900c6093c008894306e61d0404795f91382233c0b689cd101a1f4c9eb880508d2274a0b6c8a902d3022c04782f682cf04e4034816713d64d644e8806312ca22fc127816913c605b440c864913cd05b69b59557139905a64ee864f0cb6279a0b3c9651152023c04582f702cb093c0b0c041027105660318138812704e40a2809302b2057618d813282b305141ff814512ca233c04989cf0061055e47d93d7147900c63548139011a022c047805f13a64f5c4e683e507ee5d6401883b11e823f7c8f39392812700444b2815702b2024c4b2815703ce05720aac1390116023c0aa415d919e4f5c1018a3c82b3250c09c808f203e0dcc53089c082af233c0088a0b27ae079c51d415587960bda0a7c14f00c5054e0348138828b05144d84151a4da555a0a7c24f22a105163298a4882734f1c0a293c70271051e045808f028d052e32589e2828f29d4b29842a828b196c550864b14fd05069b293d680f72704045808f00f6050479a8f392fa21b3479f407b938204ec045808f1e8e5f4403d414181161b3c3688f5b0e4a3d0a09dc09101163d5479d41399566193c53f4137875e0062099c06902fe3d2425c40fb81f632da097c65b014d046600c8c30812b295404a843c805b00b439b86a505ae045206bc66b0231030609792ed01824db406b8324818304bc0608f23153d04be9b685e50bf232bc008810e81834bb409785e5114e0302087c10f027d04be97683991ce60e5c51b83950f6e1f7433681198cc20baa08ac1370e55043e330810f09ce) (q (ReplayFast.packedGroup 6 0x444fa808f011a05948a840038022059400181390062001c00788bf00be00d44fa803902e500d645f805f000e003c39b81392aae01a45058697006a5bfc1fc405f801e092c00340318062233c45f8009011a017a018c03101d1003e008807b001e000c46788a9000e04e40398091139a27c44f593d70e0655144e987e313821f0c3e0869d13a2568c4f040918012022c0478a751422095c55e4073915201ca03dc8a90272018c127801100e705a400188bf02722734aab83a301d6274202fc05f1e024f5c06d405f93ee555c50a4031919e22fc046808f0f4a10941d189f6801f000c46780070272023404780110062003c099817700c6093c02f816f01d21ef43d28073057e109451a405f800600440188139001e04cc0bb8063049e22fc4548cb700be27043df955701d2028a02fc003002200c465b8139001e04cc0bb961100f6563a018c0070e6604e4004848526e20134227803100be27042528353085a369c2678a870c463bd202fc0070e6604e43df87e30e020aac6d34031800e04e414d8068801f279c32889a480070044001805f115204e4045808f139a005c17b40038006017c0088cb7088e291400340038022024402f88cf000e002409c808d011e27dc780842513ea0dfc3eb800300621a5c03193af0f7609a44d64003811a023c467800908463c0421287a50f52017c4fa813902fe114400387d721920ba44b58937001e000c7f4825d138222248cd908b03361d04402880b196d024602f88cf1152001c004808d0116023c00889cd13ee29d47808423142227d422887d708a9017e02f88cf27ae04e41d088bf0122274c0b29557142a05fc20883cd02cd02461d088cf115204e4045808f276e05a41e5816680bf22fc454808b011e017c0488161049e0ea4091938105ee052c4ee409180be04e4020807b89a204e41d088bf1152093c1209557012201ec27380a32b4605b44eb89e10c46556c09c817f01163d7a051c16913a1024609c88bf07461ea4aab88a9125e022c04793b70d6a05fc4e8407b82d227aa039c8a90116023c32682f71349017e00388bf0272111c39b805f0ff20104127957507460dfc9b181b1087e1fec4c8405f801225bc47488bf000e017c12782750f720dfc3db83a50146561a02fc007117e04e401c84470e6e0e8caab87a90f4a0404a80805f14d629ec324937114d9017e09c841102fe192c510403987be093c1d1837f006a15aa018c01102cd001e018800712c900c601c805e800f001c0188a7702720024242801900360234047892f119e01ec2688f290d62270434487a90c961f6c2128a9b00e628f203dc5f9006229dc2f3864b1535017e1f880318272006c0039345128a24c4a2284d112ce1f9c9768032800f04e40048485003202440478011000e259446789430062270402f847900f5017e01889c1000e25944a188cf00220244047805f00f702a40ab405f80be00c44e0800712ca250c45481390012022c047807b14ea407c4f79359088e49d41f8407b80f602440478ac701531a4438c407b827200242428019009a5d3c3a083f10122023c0b8405f8062270400389651286233c00881390012121400c8091011e2ae40b3901f0d2211e455e91690e3500c600389651286248446781390012121400c8011011a0244047803100be2ae40b383950e3202a43d3863d152d017e09c8009090a006402f807b072a4eac05880b501660e543eb979f2b5a0fd405c80292fd902d609c8009090a00641ca93ab0166176c52f892111520234048808b011e190431e8a9d14ea278c16a834881670e54a32844080f704e400d8009090a0064048808f00f64eac8ad806304ee099440d905b0c8a2212058c695053a2dc203dcef90272002424280190732006c048808f00f60f4403191c524be131482d407b8272006c047905080bf04e4004848500321f5c008801b0fbe023c23c847f00be4eacc1483c320a1017e09c91db00c500c600389651286233c4548011027200242428019006200cc03d847902ce297c02f93ab00c617ac2f4824f077a02c40aa89f0816304e400d80090122022c0478a75139a27bca9695068153001c4b289430272002424280190fae024404785e721d24eac3448719157101ee09c8009090a0064aae805f827200c4019800712ca233c008801b0012121400c808d011e0dfc1ca816700c6093ca83842513ed00c609c8009090a00647bc8139001212141728018800f04e400484850032006c07487e70f7e00cc4e080390cd6001c1ca84a10272017c409803080bf0f646e2400782720024242801901d21efc4e0805f053204e400484850032006c3f3803301d21efc3e083c10122023c03d8e6f000e44847d68c9f204901ee09c8009090a00641e0800f01660234048808f1fca3f642bb9121104e0a3c7f08fe31fce118444d405f8272002424280190fae533c02f807b019a11fc145407b9cde533c1738eb10052551c1fa405fa99e017c09c8009090a006407487bf1382006c3f38033078201ec17188b701524484a87953081530ba40078003016602340488fd71fba1a3c147407b82720024242801901d21efc4e0801b0fce00cc3e083c1015202d405880b3011a0244068877900f63f7464f8f990352185c7f7405f82720024242801901d21efc4e0801b0fce00cc3eb805f047a533cb6b91991036) (ReplayFast.packedGroup 6 0xe5423c970b00aa54242204055a2720d143dd93470236033a024c0490fae0e5423c94750fe61fd4ae5805500c60fec08b970a80ab202c0bf806d1b1e026c717404980da006438680491b1e34741aa80030dfa38e47988f2d1f36384413c82830582015c228898d00aa38bc53a956b1095015e8a9960480ab38443e1898d1c5e187c7c980552409000e00187c306aa01b4549841b25ce20aca5387e3124e0c3c128833708b225944b78591115223a421580e710a622941678a7500ab071c60f40498032018c9b08c5f049e438c1608f2d008f012467b8d1f008e025a024c0e525ce22ac37e90b11b2100761aa801d124d011e3e087bf1026384a022c001008600e462a804918e6011400d86fd18ea1f4c3b683ea808b018c13b8265049e01143f18965117e011c1d440498002010c034870318aa01143f1896b126e1f5c1ca8479071e202c330866728ea1d0402489ff07ea491c8fe815b2ade44e449d404985060a640cd8c74808b1f0c3e087bf188e31a463a839508f23df409a829907b6400ca84905280874f1c01c8da7008a010c63d8e3d1ab2365c12b838306aa260417994b91a4a39047f48358808b4f1c01c8da7008601140368d8f1aa60e0c024817f00361bf40b58e38809301b401b834b10161f8c8e78ea102464102022cc731896011446e889d18e901163818c7718b61a34327835b1f9d010e20f824f008a31ec6ac8d9706aa0bcc0218e40808b093c02480451895012602480431a6e0d5400d80190fae0fcc1ad8f0516de1f8a024c24f008b47b4462896f04ca010c02287e7102600ca00ec3f306b5000601c93c70c660074000841f088611a440680112bea078c02480f90826016a024c80d07c5000600e800118f63564613841f049e012446188bd115a475c0218e41058a41140e282f68087099439a8697008639fa024c24f04ca09dc1d380478246139c55a4001803a018c12782650002011600d82730e6a1a5c021c05703f90006406877d25ce010c3eb90bd08de4b541ff82031c92042c836905112823fac44a80008087010c462896f025a0d2c3f14043a3da4b9c676401d803a38f40218c1f008e07040224047983e031c022c6511c5d010e022804316c6047c01b404580361bf40228e38808734743e194a70fc6048c4b1891926da384431381430f16182200ec04300d234941c08c7b04ae2034aac94b9118622f41ac893923ae1f4c0228e410106356423484431c9e20140f487412c820b0400e40458fa620343b68f9b1e5a201413c84692195010e96a874107fe1f5c439804318f6356412b838323da52e4461835912723bac03740438e0610447a4824f189608ac46e8c7480734f1c0088cd51956010c01c8c4323be33340348133018e19840d1403980223ae41e68038808700449e38cd51956011464e804306aa310c022804100220f34666824f23d6333c03496571fd22a6447d90c700663df42859712808b004400d87030dfa01146668ccf0fa60faa021d3c7002232ac66a80430f861f043df835b1912330466783bb1efa0a641ed8ccd0f6e1d04a82961b12a6063c4b3862d0fcd010e0018011278e33543f1896f11d232ac18789270b2232745018043091a122407381d5066e19fc87240438b5a16d402140458022006c37e876d199d010e1ad8011196e1984660804311ca259c3f190c30e06063c9ae84e71999010e0089681193900e60348ccc806f16bc717403580fa26b200ec1b7036a007404a40318062104c023403180120baa007c3b300aa02ac006c3b309ce0ac435e800900aa04fc89283412d32003400785cf00624aa44a3403189ce36e2007c6bf055a20243ff8796801b1af45aa400980120ecc02c400980aa0ecc09f86bd0682016cb4c86bf001a093c3eb812f01da4724004400d8766015409f86950fa65a62004c1110682048c083813d00121984024400980360f1c003c03300a1000e09c800312ca002407487bf13823fa40034009800625940038139001a003c01887c30fc61bf438489c1001200d4247860313ad00d6004800f027200c400189650f861f8c37e89c10e060034003848f13d500260078139001200c400189650f861f8c37e89c10e121c0c471800706aa122422880351b4e0b647988aa510962a1a01ac1390012000c018800f12ca0044045808f14ea22ac3e187e30e12001c0728092806300340038153145200dc4e88031144a003c0048147040226ba018c65b0089003e09c800f006201a45144031801e28c40018965000e04e40268a251096287c018845109f900c600780031462001c00488e309120d3c064400f8272001c00780c906de0eba007c1390006259400789c12a8a001c0088abd24264f7403189f1049e053a007c13900062324003800f00223e6c90982832c0a114416c83c4801f2674003400d827200240068a15000625943e187e311c6001c007848908a200c451f88090eba232c02189c12a8a28ea018c1390012003450a800312ca1f0c3f18007090a1c0c37e8a3b138201c40b5400f800e002409c834f019228fc1aa870313a64f7451d400d80062594464800702720024047800f0f860f2438f87e305060d3c006801101923e6c50886fd1381003604781390012003c0469151049e42dc46880e5000625943e187e30e3e0d3c46483c90506001c24287df01923e6c222800c801f))) (q (ReplayFast.packedGroup 6 0x9c01b83712ed2004c0834037882620342258e8910de200455340278cd6003c002865b002201fc0348563014a1f944b288bf01f5003e002844312fe01a432d9582800b018c013880d00220014221846928a21afc73c9380800b009c2f3865b0fbe2034008937d2722139435e86bf000a1fe47c180ad001e19c42b687ff1002298c62f84a708ce44aa013c063006e20340139450806f196c031824f0cd600fc00d8033006d00fe098806304ca0e2201bc0110fce2594018cf05117e47b465b402990121e5c7db8804801b00c4006808910121ce401b87f90bce00449c88caf0bf600a409f96ff152a1a6c36080050d8500c6044800d00621f2c3eb804d023100c63d787392dfe202436186c10112003400887f9238a00a611a844e801b202401884e700521ebc00687390d8601341578385007d003601480310e721ebc36187d70f961f4c3d88347082600342fd402980621ce42738809009a004401481090cd6014c52f87551f220dec3cf80f72b265b3c52c86bd071500a604480310e7213942738809009a015c083866f29ce5da40d689b300aa00a43cb96a90f3e1af43b580f706025b3a02bc03109ce0134148894e80ab139408390e9023a5da2018c739011200c42f3938129ce3e0cab8824c8063563c39c80891012015402b81090eaa0dec02c86c90f3e03dc0184059a6ee015e0448c650ed21ce402a958f00ae11bc528894f01ee1b2436087b50bfa00c620a8031068d015e02a8809009a2d04044873918ca253c3c784a70d921b048ac8031002901563d794c680a7033406884710ed658ba027c03b12ca22fc027805300c6093c996869520925c02029c03b12ca22fc031824f009e0ea40919374809f477c008804f196e258401d896b105a4b543a0921302fe1e1c2d6846f0fb6322c110404f80221a543ed803b12d620b40bf81ff00e2456cb8092130e825bfc3f98cb70cb65a14a158c991d42310201dc17f0fce03040198fe9018203a401d865b06961efc3e08052807703a40bf87e7018201543df87c1007609fc70d819f23b2458a01dc05502fe1f9c06080e90f8200ec70c80a501fa013c7da403b82fe1f9c06080330eda4d841908735007603a43e087bd00c6180c11e81fb05b643ec8d282a5045d015602a80e90f8203040bf87e7006600443df8fe9198d01560bf87e7018200cc7f4817f018203a43df87c10f4a1e8402b83a5118624cc35884d12722015202bc12326fa015670980538c96378201dc03b02fe1f9c330802a807705fc3f380c100660a6c07487bf0f7a00ec599819f072203749be403b82fe1f9c1368032805700cc3ae873304c60172012c24f0076254c455817f05d20094029823d0fae1a5c13b802b238a289c8d085f30f7602fc08d84792e1500ae3eb802b029a080c3eb86970e6a1ee41ca90c505be15bc061805d1aed014e62f92ad0fae169434b873504ca09dc3608a6f07320dda01dc8c112ce03ac1d14039840a111ca5e400386920d942fd40018002000c01c93c71c8500e600080030072369c9e387331ca20d643ae80d904da25ec0648dd921b6438c05090b500760acc2aa40398002000c01b8da700724f1c39d88091c8238f463d80531862171c330936f00aa199404e87990ec62904079890080ab004466a87b10fae17e42fd8d2509a2048c1c093e480a7199c61840398002000c6d393c7055630c201bc04d05d5000e001803705d6105c6d34003806e36cc001806900a638ea001c1e700060c6c0348e3b00c600e43308e168073355c0088cd3049e47b4462896f06961f943008603006500de0088039006e334c6ab8db300060d2c02a8e3b002e004466980d508210156031824f23da23144b78140806f369c0088055006e33340268cca806f015401b8d53009a354201bc055006e0134698403780aa015c1278063006d015e02a91ed118a25bc02b835b1c5e1f8c044801a80af47b4462896f00aa0e0c02b80892b5d015e00d80190fc6541c3df80330c5a204c5b18f791c71015606a80e106bd01164b288bf002e47b201cc0391b4e0114031805708f201646f7805f10160154a3a405f8c9e38d202cc7d70e72013414d81091bb206bc33b405780320ebc022805380c6093c0088cd31a4601849734045808a04dc0348e3a808b00440bf80451f7e1f5c14d8479035e413cba7876901a60e543b488cb1512021485095d90bca091a022ccd318f23d2471d40399b4e00e402280530006111cae482d1072a11e4404873b2e9e1da475d83630249014e0348019134638ea022c039088e0114405844702fe11e412595c90cc251d416080330e821f9c4b2894317fe38ecb208e3e8073111c39e805324ea00e2029c06304d2093c00880190132268c1398cd325ce348a01cc81302062024001d5d11c6900060008003079a00e2024c01b0fc6259445f91ed17a2194c6a04047901600643eb866708f20e5415a8661009251d402990c10dbe0c7201cc003008e00e2024c44710161f5c23c824b019651d43328940808f010c6984045948a0062021c70301c1007660f86531bd1000e9e3813c80034f1c00080031b86477c9e38d97007238f463d8087184d000e0008043007201140368da700921d040238d8f000605fc00e400380da363c00c8d1d0e1a1db400186fd1c71011e031824f00aa006473f876d03e60b0402340558fae) (q (ReplayFast.packedGroup 6 0xc32d93c7000204f2001cdfb0003000c0008005072a0104132827708f21f5c4d687bb0d2e1c5c1ce8014800b0014003400180020044020824f001200ec4b288bf1a6256f465c4003800a000400580030032180c007400b801a004c32d800a802700ec4b288bf0022004c0ca809f0219004e32d800d8082093c01d8965002200c2005cd310003002c00685e700010036020824f00d205fc009400b80161c0c0068069008200ec1278965082224bc3598689002e429c07780df0fb60e3403e82670be5005e00587030082093c208800d002e1ee42f3802d006a065200bc00b0e0601041278069002700ec4b2892f239a1ae2005c0170022001464c8d7f0016004c6994017801a121400d865b1016005c223800b00d6011a00bc01b002e035400680d71a9234fc3e08069008200ac093824f2c8e351a00dc0171e0a004424280d500160384909400b8d52002a00bc0170027004c0344017891612e2006c01100d200ec4b2892f02fe01041278017001a1ae200bc06902fe0104127803b12ca22fc49786a90d664e743d483a319761f6c24d8194801b134400e40018c960002003c0f50007006c0108003049e004401240038036002413280090036000c02581210036000c9f6935101ee3d42001c00500120044010802f0036003412780032aea007a001c0090036001c34b87350006005c9be8114802f08f473a400380421f7c07680090022001c00b86972b86198439a8da70006008c0fa400d8042006c0088da70c5e063c006824f004d00366d3862f0012001c39a8021001a1c2403a96ff075601e41ec811326d9009e9738216802f008400b801b049e004480b4025802e405a011d1070dc616849b040218012006c01e801b04ee002200ec64b2722000200dc0630011003600483cd001a002200bcda70c5e18a47ba84b4801301a400480170cb634e200bcc0700130014004400f8012291a001c40d237214ac2a18ecc8003000401f813c800300440008069007605fc4b28041049e21540ca400180220654013867906b6000460f8063009a093c612800f003a1f8c4b2896b117e240c1d4812326da4dd42ff8c11009e369c2688623184202dc601400199e2005c02082690ca600040018b44802f009c02680290082093c00b803b12ca25bc45f88e9075200dc329827b02fa35d200bc027009a48c400783cf1a09000600093c7027a006c1af812b004e19e41ad862f002e54ba00dc0270cf24f1c613835b002218bc3f28965117e2ea40b1801b26da4bb47398123021e010a00dc021278e309c01380230e0e1c2400d8c1f184a04a49174023804e008433c93c7184e0d6c008862f0fca25945d4851b003a013c60f8857171e00cc013867906b6058c40a80392b760954127804880434f1c613862f008a30446138c210e0200741e084f5004e19e41ad87e512d624dc4b288bf125e00445d48021183e1a2ca21814912520cd411b82871052224a010c701003a00445d48027009a30940118c2300c609c40128b8e803b00445d48021003901160138679278e309c1ad80110c5e1f944b288bf1752146c0b1936d078e048c021d14d177900fe9408026806f194c6f7403380863092014d39b000a04f2013cf4b0699003e384800e80430f3c5de401d80d20072007c0611b4d002e008880900160a6c23c974f0fae06bc3b48041001e008406b8676804356ec24d400f9f7e0a6c0c28661015e0a8c0f5400b801201a4523400987820064020800f0e6e035c004875d00160a3401480c90f5e5b7a005c75d0e6e196c82a830b0606094c0504009801e035c020824f0782004401086cb00d2002400592e70c9a038c666400b849e1b2c3ef86fd00ee002c13782612a7206cc082400f8082093c3ef83c100220084365802700123ffc020824f00220f04034800e804f0f0409b40218782006401080111f36009c39b804106e208ec52c8212804f0f0400c80211e5a3dcc013866b21c5009e7b98f9b07820a4c796801100d200cc0138bad29160192013d0fb098a00443e18027198a38641c08a0716ae3fe4bb240278022194401340338cb6438a013ccb7075a3b9c7fc90e280430f04034916e801f4b9c65c400980d22f042e192e71759001e00c8005801e0f34003800f000a00440318009004e008439a869703fa019cbb24021806e1984019800f000a009c031824f0022007e0ca953902f500260078007101a11a44028443000a03141f18e4e800f001c3d88009003e00847c74009800e003c01e8062800f003c008802f000e003c03180370fae1f540028011001200fc4358667036e057c019801b00c6093c02881232e06471201fc00f00c60014b6b8735014d0026406844308d257d2003c00f00c600dc00287df0022087c00387350d7e006c017805b0fa61f543d885150bfa002405e8632800f00dc10f800f0022001c017c3412091001e007806304ee099401b821f0faa1f5c10c815f049e00140089275088600bc091803f0ac24e3c00d8006807f018c13b8011035500be0db9703005d00de00282ea801f003c013c00506360baa007c005001d004e022803a801f01a46984005ab0219c4337866b000a196c008804114c6009c01b955b00260dc4007803f04724b540349582807f104c406886f0102086c3fb80ff094e1004400980b017623840c9400f801e004400280410cde) (ReplayFast.packedGroup 0 0x278e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41135 : (runProg 6 (evenMask 217) (s41135,get4 s41135 0) p41135).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h64 h69 h78 h84 h102 h106 h108 h111 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u47 := (R u111 Z2401 111)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s41135 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 (R u111 Z3256 111) 127),(R Z7459 u116 116),(R u1 Z3 1)⟩,⟨Z774,Z4278,Z774,Z774⟩,⟨Z1426,(R (R Z5003 u78 78) u102 102),Z1426,Z1426⟩,⟨Z2189,(R Z5740 u102 102),Z2189,Z2189⟩⟩,⟨⟨(R u84 Z184 84),Z3471,(R (R Z7761 u28 28) u116 116),(R u84 Z184 84)⟩,⟨Z915,Z4590,Z915,Z915⟩,⟨(R u127 Z1598 127),Z5299,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2472,Z6753,Z2472,Z2472⟩⟩,⟨⟨Z387,Z3651,Z387,Z387⟩,⟨Z1106,Z4794,Z1106,Z1106⟩,⟨Z1791,Z5451,Z1791,Z1791⟩,⟨Z2674,Z6888,Z2674,Z2674⟩⟩,⟨⟨Z573,Z3986,Z573,Z573⟩,⟨(R u57 Z1239 57),Z4901,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u46 Z1929 46),Z5617,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨Z2885,(R Z7103 u108 108),Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3321,(R (R Z7562 u108 108) u116 116),(R u65 Z23 65)⟩,⟨Z804,Z4339,Z804,Z804⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5031 u78 78),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2249,Z5800,Z2249,Z2249⟩⟩,⟨⟨(R (R (R Z295 u69 69) u78 78) u102 102),Z3521,(R Z7825 u116 116),(R (R (R Z295 u69 69) u78 78) u102 102)⟩,⟨(R u84 Z997 84),Z4643,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1649,Z5346,Z1649,Z1649⟩,⟨(R u121 Z2548 121),(R Z6789 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z436,Z3735,Z436,Z436⟩,⟨Z1128,(R Z4827 u102 102),Z1128,Z1128⟩,⟨Z1821,Z5484,Z1821,Z1821⟩,⟨Z2757,Z6918,Z2757,Z2757⟩⟩,⟨⟨Z606,Z4042,Z606,Z606⟩,⟨Z1288,(R Z4939 u78 78),Z1288,Z1288⟩,⟨(R u71 Z2016 71),Z5640,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2939 57),(R Z7198 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3372,(R Z7616 u116 116),(R u1 Z43 1)⟩,⟨(R u65 Z847 65),Z4414,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1499 u125 125),(R Z5197 u102 102),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u111 Z2334 111),Z5833,(R u111 Z2334 111),(R u111 Z2334 111)⟩⟩,⟨⟨(R u71 Z320 71),Z3566,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1023,Z4698,Z1023,Z1023⟩,⟨(R u65 Z1694 65),Z5382,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2607 u116 116) u122 122),Z6832,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩⟩,⟨⟨Z499,Z3801,Z499,Z499⟩,⟨(R u71 Z1167 71),Z4847,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1837,(R Z5534 u102 102),Z1837,Z1837⟩,⟨Z2825,(R Z6972 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u46 Z656 46),(R Z4103 u78 78),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1341,(R Z4960 u78 78),Z1341,Z1341⟩,⟨Z2061,Z5680,Z2061,Z2061⟩,⟨(R u57 Z3021 57),(R Z7263 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3420,(R Z7708 u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z891 84),Z4491,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1579 u63 63),(R Z5263 u102 102),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u127 (R u111 Z2433 111) 127),Z6724,(R u127 (R u111 Z2433 111) 127),(R u127 (R u111 Z2433 111) 127)⟩⟩,⟨⟨(R u7 Z340 7),Z3614,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1072 u69 69),(R Z4745 u78 78),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u106 Z1740 106),Z5405,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2655,(R Z6861 u116 116),Z2655,Z2655⟩⟩,⟨⟨Z545,Z3854,Z545,Z545⟩,⟨(R Z1208 u20 20),Z4876,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z1876,Z5572,Z1876,Z1876⟩,⟨Z2855,(R Z7036 u116 116),Z2855,Z2855⟩⟩,⟨⟨(R u71 Z739 71),Z4219,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1379,(R Z4982 u78 78),Z1379,Z1379⟩,⟨(R u57 Z2099 57),(R Z5720 u102 102),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R Z3092 u58 58) u64 64),Z7335,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u127 (R u126 Z3292 126) 127),(R (R Z7484 u108 108) u116 116),(R u1 Z7 1)⟩,⟨Z779,Z4290,Z779,Z779⟩,⟨(R u84 Z1431 84),(R (R Z5007 u78 78) u102 102),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2212 u47 47),(R Z5745 u102 102),(R Z2212 u47 47),(R Z2212 u47 47)⟩⟩,⟨⟨Z189,Z3488,(R Z7778 u108 108),Z189⟩,⟨(R Z940 u20 20),Z4606,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5319,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2507,(R Z6760 u108 108),Z2507,Z2507⟩⟩,⟨⟨(R u1 Z398 1),Z3665,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1112,Z4806,Z1112,Z1112⟩,⟨Z1797,(R Z5458 u102 102),Z1797,Z1797⟩,⟨Z2683,Z6892,Z2683,Z2683⟩⟩,⟨⟨Z578,(R Z4006 u102 102),Z578,Z578⟩,⟨(R u57 Z1250 57),(R Z4925 u78 78),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u46 Z1939 46),Z5621,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7141 u108 108),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3327,Z7587,(R u65 Z31 65)⟩,⟨(R Z808 u78 78),Z4347,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1475,(R Z5036 u78 78),Z1475,Z1475⟩,⟨Z2259,Z5807,Z2259,Z2259⟩⟩,⟨⟨(R u7 Z302 7),Z3528,(R (R Z7838 u108 108) u116 116),(R u7 Z302 7)⟩,⟨(R u84 Z1002 84),Z4658,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1654,Z5354,Z1654,Z1654⟩,⟨Z2560,(R Z6802 u108 108),Z2560,Z2560⟩⟩,⟨⟨Z446,Z3743,Z446,Z446⟩,⟨(R u7 Z1137 7),Z4832,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1825,Z5489,Z1825,Z1825⟩,⟨(R Z2766 u125 125),(R Z6928 u108 108),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z625,(R Z4058 u78 78),Z625,Z625⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z4944 u78 78),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u71 Z2022 71),(R Z5656 u102 102),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2946 57),(R Z7217 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3380,(R Z7633 u28 28),(R u65 Z63 65)⟩,⟨(R u65 Z854 65),(R Z4427 u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u126 Z1539 126),(R Z5224 u102 102),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5840,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩⟩,⟨⟨(R u71 Z328 71),Z3574,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1041,Z4714,Z1041,Z1041⟩,⟨(R u65 Z1701 65),Z5387,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z6839 u28 28),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩⟩,⟨⟨Z517,Z3818,Z517,Z517⟩,⟨(R u71 Z1174 71),(R Z4853 u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1848,(R Z5539 u102 102),Z1848,Z1848⟩,⟨Z2831,(R Z6988 u108 108),Z2831,Z2831⟩⟩,⟨⟨(R u46 Z665 46),(R Z4111 u78 78),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R Z1363 u28 28),(R Z4966 u78 78),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2074,Z5689,Z2074,Z2074⟩,⟨(R u57 Z3034 57),(R Z7279 u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3427,(R Z7734 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z897,Z4506,Z897,Z897⟩,⟨(R u127 Z1583 127),Z5277,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u111 Z2438 111),Z6731,(R u111 Z2438 111),(R u111 Z2438 111)⟩⟩,⟨⟨(R u7 Z344 7),Z3619,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1076,(R Z4749 u78 78),Z1076,Z1076⟩,⟨(R u106 Z1753 106),Z5415,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2659,Z6868,Z2659,Z2659⟩⟩,⟨⟨Z550,Z3861,Z550,Z550⟩,⟨Z1217,Z4880,Z1217,Z1217⟩,⟨Z1894,(R Z5587 u102 102),Z1894,Z1894⟩,⟨(R u127 Z2859 127),Z7046,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u111 (R u71 Z746 71) 111),Z4230,(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1387,(R Z4986 u78 78),Z1387,Z1387⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5726 u102 102),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u122 122),(R Z7341 u116 116),(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R (R Z3118 u108 108) u116 116) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u126 Z3302 126),(R Z7508 u108 108),(R u1 Z14 1)⟩,⟨Z783,Z4303,Z783,Z783⟩,⟨(R u84 Z1435 84),(R Z5021 u78 78),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u111 Z2228 111),Z5790,(R u111 Z2228 111),(R u111 Z2228 111)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3498,(R Z7799 u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z945 84),Z4622,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1634,Z5332,Z1634,Z1634⟩,⟨(R u57 Z2518 57),Z6767,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u65 Z418 65),Z3691,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1116,Z4810,Z1116,Z1116⟩,⟨Z1813,Z5473,Z1813,Z1813⟩,⟨Z2738,Z6896,Z2738,Z2738⟩⟩,⟨⟨Z589,Z4026,Z589,Z589⟩,⟨(R u121 Z1270 121),(R Z4930 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u7 Z1987 7),Z5627,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2920,Z7158,Z2920,Z2920⟩⟩⟩,⟨⟨⟨Z35,Z3339,(R Z7591 u28 28),Z35⟩,⟨(R u1 Z814 1),Z4359,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1484,(R Z5040 u78 78),Z1484,Z1484⟩,⟨(R Z2264 u42 42),Z5818,(R Z2264 u42 42),(R Z2264 u42 42)⟩⟩,⟨⟨(R u7 Z308 7),Z3545,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u84 Z1010 84),Z4666,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1658,Z5361,Z1658,Z1658⟩,⟨(R (R Z2581 u54 54) u58 58),Z6811,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨Z469,Z3778,Z469,Z469⟩,⟨(R u7 Z1145 7),(R Z4838 u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1829,Z5500,Z1829,Z1829⟩,⟨(R Z2771 u125 125),(R Z6955 u108 108),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z644,(R Z4071 u78 78),Z644,Z644⟩,⟨Z1326,(R Z4949 u78 78),Z1326,Z1326⟩,⟨Z2041,(R Z5660 u102 102),Z2041,Z2041⟩,⟨(R u121 Z2956 121),Z7241,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3386,(R (R Z7650 u28 28) u116 116),(R u65 Z67 65)⟩,⟨Z869,Z4442,Z869,Z869⟩,⟨Z1553,Z5241,Z1553,Z1553⟩,⟨(R u62 (R u46 Z2364 46) 62),Z5855,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩⟩,⟨⟨(R u71 Z332 71),Z3593,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1051,(R Z4736 u78 78),Z1051,Z1051⟩,⟨Z1712,Z5393,Z1712,Z1712⟩,⟨Z2623,(R (R Z6844 u28 28) u108 108),Z2623,Z2623⟩⟩,⟨⟨Z523,Z3825,Z523,Z523⟩,⟨Z1191,(R Z4857 u102 102),Z1191,Z1191⟩,⟨(R Z1866 u108 108),Z5559,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2847 u63 63),Z7002,(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨(R u7 Z707 7),Z4195,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1369,(R Z4971 u78 78),Z1369,Z1369⟩,⟨(R Z2078 u102 102),Z5696,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u121 Z3048 121),Z7300,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩,⟨⟨⟨Z156,Z3441,(R Z7743 u28 28),Z156⟩,⟨(R u84 Z903 84),(R Z4531 u102 102),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u127 Z1588 127),Z5285,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u127 (R u111 Z2443 111) 127),Z6741,(R u127 (R u111 Z2443 111) 127),(R u127 (R u111 Z2443 111) 127)⟩⟩,⟨⟨(R u71 Z364 71),Z3635,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1088,Z4778,Z1088,Z1088⟩,⟨Z1765,Z5425,Z1765,Z1765⟩,⟨(R Z2663 u116 116),(R Z6876 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z557,Z3866,Z557,Z557⟩,⟨Z1223,Z4886,Z1223,Z1223⟩,⟨(R (R Z1919 u69 69) u102 102),Z5595,(R (R Z1919 u69 69) u102 102),(R (R Z1919 u69 69) u102 102)⟩,⟨Z2864,(R Z7058 u28 28),Z2864,Z2864⟩⟩,⟨⟨Z758,Z4243,Z758,Z758⟩,⟨Z1391,(R Z4993 u78 78),Z1391,Z1391⟩,⟨(R u121 Z2125 121),(R Z5730 u102 102),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R Z3123 u108 108) u116 116) u122 122),(R (R Z7393 u108 108) u116 116),(R (R (R Z3123 u108 108) u116 116) u122 122),(R (R (R Z3123 u108 108) u116 116) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u126 Z3306 126),(R Z7520 u116 116),(R u1 Z18 1)⟩,⟨Z794,(R Z4326 u102 102),Z794,Z794⟩,⟨Z1443,(R Z5025 u78 78),Z1443,Z1443⟩,⟨(R u111 Z2234 111),Z5796,(R u111 Z2234 111),(R u111 Z2234 111)⟩⟩,⟨⟨Z269,Z3505,(R Z7814 u108 108),Z269⟩,⟨(R u84 Z952 84),Z4630,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1642,(R Z5341 u102 102),Z1642,Z1642⟩,⟨(R u121 Z2541 121),(R Z6775 u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u65 Z427 65),Z3716,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1123,Z4819,Z1123,Z1123⟩,⟨Z1817,Z5478,Z1817,Z1817⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6907 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R Z596 u108 108),Z4034,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u121 Z1277 121),(R Z4934 u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u71 Z2007 71),Z5632,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2927 u116 116),Z7182,(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3353,(R Z7596 u28 28),(R u1 Z39 1)⟩,⟨(R u1 Z827 1),Z4398,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1495 u125 125),(R Z5047 u78 78),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2295,Z5823,Z2295,Z2295⟩⟩,⟨⟨(R u7 Z315 7),Z3550,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R u84 Z1019 84) u116 116),Z4679,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u1 Z1668 1),(R Z5367 u102 102),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6819 u28 28),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u106 Z481 106),Z3789,(R u106 Z481 106),(R u106 Z481 106)⟩,⟨(R u71 Z1158 71),Z4843,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1833,Z5515,Z1833,Z1833⟩,⟨(R u126 Z2809 126),Z6964,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R (R Z650 u69 69) u78 78),(R Z4090 u78 78),(R (R Z650 u69 69) u78 78),(R (R Z650 u69 69) u78 78)⟩,⟨(R Z1337 u122 122),(R (R Z4955 u78 78) u102 102),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2052,Z5675,Z2052,Z2052⟩,⟨(R u121 Z2963 121),(R (R Z7253 u28 28) u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3412,(R Z7671 u116 116),(R u65 Z71 65)⟩,⟨Z883,Z4478,Z883,Z883⟩,⟨Z1559,(R Z5259 u102 102),Z1559,Z1559⟩,⟨(R u111 Z2429 111),Z5866,(R u111 Z2429 111),(R u111 Z2429 111)⟩⟩,⟨⟨(R u7 Z336 7),Z3609,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1058,(R (R Z4740 u78 78) u102 102),Z1058,Z1058⟩,⟨(R Z1734 u42 42),Z5398,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2635,(R Z6852 u108 108),Z2635,Z2635⟩⟩,⟨⟨Z540,Z3832,Z540,Z540⟩,⟨Z1202,Z4871,Z1202,Z1202⟩,⟨(R (R Z1870 u108 108) u116 116),Z5564,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R Z2851 u63 63),(R Z7020 u116 116),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4209 u102 102),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1375,(R Z4975 u78 78),Z1375,Z1375⟩,⟨(R Z2082 u102 102),Z5705,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u121 Z3058 121),Z7320,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3447,(R (R Z7750 u28 28) u108 108),(R Z165 u20 20)⟩,⟨Z907,(R Z4542 u102 102),Z907,Z907⟩,⟨(R u127 Z1592 127),Z5289,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2454,Z6748,Z2454,Z2454⟩⟩,⟨⟨(R u71 Z368 71),Z3644,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z4788 u102 102),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1787,Z5439,Z1787,Z1787⟩,⟨Z2668,Z6884,Z2668,Z2668⟩⟩,⟨⟨(R Z569 u28 28),Z3947,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u84 Z1227 84),Z4891,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z1923 u69 69),(R Z5602 u102 102),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u127 Z2869 127),(R Z7072 u28 28),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z765,Z4266,Z765,Z765⟩,⟨(R u84 Z1422 84),(R Z4997 u78 78),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R Z5735 u102 102),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R Z7421 u116 116),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 (R u111 Z3257 111) 127),(R Z7464 u108 108),(R u1 Z4 1)⟩,⟨Z775,Z4281,Z775,Z775⟩,⟨Z1427,(R (R Z5004 u78 78) u102 102),Z1427,Z1427⟩,⟨Z2191,(R Z5741 u102 102),Z2191,Z2191⟩⟩,⟨⟨Z185,Z3472,(R (R (R Z7764 u28 28) u108 108) u116 116),Z185⟩,⟨Z917,Z4594,Z917,Z917⟩,⟨Z1600,Z5303,Z1600,Z1600⟩,⟨(R u111 Z2488 111),(R Z6754 u28 28),(R u111 Z2488 111),(R u111 Z2488 111)⟩⟩,⟨⟨(R u1 Z389 1),Z3656,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1107,Z4796,Z1107,Z1107⟩,⟨Z1792,(R Z5455 u102 102),Z1792,Z1792⟩,⟨Z2677,Z6889,Z2677,Z2677⟩⟩,⟨⟨Z574,Z3990,Z574,Z574⟩,⟨(R u57 Z1242 57),(R Z4921 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1931,Z5618,Z1931,Z1931⟩,⟨Z2888,Z7111,Z2888,Z2888⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3322,(R Z7568 u28 28),(R u65 Z25 65)⟩,⟨(R Z805 u78 78),Z4342,(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5032 u78 78),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2250,Z5802,Z2250,Z2250⟩⟩,⟨⟨(R (R Z296 u69 69) u102 102),Z3522,(R (R Z7828 u108 108) u116 116),(R (R Z296 u69 69) u102 102)⟩,⟨(R u84 Z998 84),Z4650,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1650,Z5347,Z1650,Z1650⟩,⟨(R u121 Z2550 121),(R Z6791 u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z440,Z3737,Z440,Z440⟩,⟨Z1129,Z4829,Z1129,Z1129⟩,⟨Z1822,Z5485,Z1822,Z1822⟩,⟨Z2758,(R Z6922 u28 28),Z2758,Z2758⟩⟩,⟨⟨Z609,(R Z4054 u78 78),Z609,Z609⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z4940 u78 78),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u111 (R u71 Z2018 71) 111),Z5643,(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R u57 Z2940 57),(R Z7200 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3373,(R Z7621 u116 116),(R u1 Z44 1)⟩,⟨(R u65 Z849 65),Z4421,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u126 Z1530 126),Z5200,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u111 Z2336 111),Z5835,(R u111 Z2336 111),(R u111 Z2336 111)⟩⟩,⟨⟨(R u71 Z321 71),Z3568,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1024,Z4702,Z1024,Z1024⟩,⟨(R u65 Z1695 65),Z5383,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2608 u116 116) u122 122),Z6833,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩⟩,⟨⟨Z503,Z3803,Z503,Z503⟩,⟨(R u71 Z1169 71),(R Z4850 u102 102),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1838,(R Z5535 u102 102),Z1838,Z1838⟩,⟨Z2826,Z6975,Z2826,Z2826⟩⟩,⟨⟨Z657,(R Z4105 u78 78),Z657,Z657⟩,⟨Z1352,(R Z4961 u78 78),Z1352,Z1352⟩,⟨Z2062,Z5685,Z2062,Z2062⟩,⟨(R u57 Z3022 57),(R Z7268 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3422,(R Z7714 u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z892 84),Z4494,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1580,(R Z5264 u102 102),Z1580,Z1580⟩,⟨(R u111 Z2434 111),Z6726,(R u111 Z2434 111),(R u111 Z2434 111)⟩⟩,⟨⟨(R u7 Z341 7),Z3615,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1073 u69 69),(R Z4746 u78 78),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z1741,Z5406,Z1741,Z1741⟩,⟨Z2656,Z6864,Z2656,Z2656⟩⟩,⟨⟨Z546,Z3858,Z546,Z546⟩,⟨Z1212,Z4877,Z1212,Z1212⟩,⟨Z1879,Z5573,Z1879,Z1879⟩,⟨(R u127 Z2856 127),Z7037,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u111 (R u71 Z740 71) 111),Z4223,(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨Z1384,(R Z4983 u78 78),Z1384,Z1384⟩,⟨(R Z2105 u42 42),(R Z5721 u102 102),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7336,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 (R u126 Z3293 126) 127),(R Z7491 u28 28),(R u1 Z9 1)⟩,⟨Z780,Z4291,Z780,Z780⟩,⟨Z1432,(R (R Z5008 u78 78) u102 102),Z1432,Z1432⟩,⟨Z2213,(R Z5747 u102 102),Z2213,Z2213⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3489,(R Z7780 u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z941 u20 20),Z4610,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5320,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2509 57),(R Z6762 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u1 Z405 1),Z3670,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1113,Z4807,Z1113,Z1113⟩,⟨Z1799,(R Z5459 u102 102),Z1799,Z1799⟩,⟨(R Z2689 u20 20),Z6893,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨Z580,Z4014,Z580,Z580⟩,⟨(R u57 Z1251 57),(R (R Z4926 u78 78) u102 102),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z1977,Z5622,Z1977,Z1977⟩,⟨(R (R Z2902 u54 54) u64 64),Z7152,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3333,(R Z7588 u28 28),(R u65 Z32 65)⟩,⟨Z809,Z4350,Z809,Z809⟩,⟨Z1476,(R Z5037 u78 78),Z1476,Z1476⟩,⟨Z2260,Z5808,Z2260,Z2260⟩⟩,⟨⟨(R u7 Z304 7),Z3530,(R Z7842 u116 116),(R u7 Z304 7)⟩,⟨(R u84 Z1004 84),Z4659,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1655,Z5355,Z1655,Z1655⟩,⟨Z2564,(R Z6804 u116 116),Z2564,Z2564⟩⟩,⟨⟨Z452,Z3756,Z452,Z452⟩,⟨(R u7 Z1139 7),Z4833,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1826,Z5494,Z1826,Z1826⟩,⟨(R Z2767 u125 125),Z6932,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z637,(R Z4059 u78 78),Z637,Z637⟩,⟨Z1317,(R Z4945 u78 78),Z1317,Z1317⟩,⟨(R u111 (R u71 Z2023 71) 111),(R Z5657 u102 102),(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨(R u57 Z2947 57),(R Z7223 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3382,(R Z7639 u108 108),(R u65 Z64 65)⟩,⟨(R u65 Z856 65),Z4437,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u126 Z1541 126),Z5227,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z5843,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩⟩,⟨⟨(R u71 Z329 71),Z3579,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1044,Z4722,Z1044,Z1044⟩,⟨(R u65 Z1703 65),Z5390,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2613,(R Z6840 u28 28),Z2613,Z2613⟩⟩,⟨⟨Z518,Z3821,Z518,Z518⟩,⟨(R u71 Z1175 71),(R Z4854 u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1851,Z5551,Z1851,Z1851⟩,⟨Z2832,(R Z6990 u116 116),Z2832,Z2832⟩⟩,⟨⟨(R u46 Z667 46),(R Z4114 u78 78),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R Z1364 u28 28),(R Z4967 u78 78),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2075,Z5691,Z2075,Z2075⟩,⟨(R u127 (R u121 Z3045 121) 127),(R (R Z7288 u108 108) u116 116),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3428,(R (R Z7737 u28 28) u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨Z899,(R Z4523 u102 102),Z899,Z899⟩,⟨Z1584,Z5278,Z1584,Z1584⟩,⟨(R u127 (R u111 Z2439 111) 127),Z6732,(R u127 (R u111 Z2439 111) 127),(R u127 (R u111 Z2439 111) 127)⟩⟩,⟨⟨(R u71 Z361 71),Z3620,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1077,(R Z4773 u102 102),Z1077,Z1077⟩,⟨Z1754,(R Z5420 u102 102),Z1754,Z1754⟩,⟨(R Z2660 u116 116),(R Z6870 u108 108),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z551,Z3862,Z551,Z551⟩,⟨(R u84 Z1219 84),Z4883,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z1897,Z5589,Z1897,Z1897⟩,⟨(R u127 Z2860 127),(R Z7049 u108 108),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u71 Z748 71),Z4231,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1388,(R Z4987 u78 78),Z1388,Z1388⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5727 u102 102),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R (R Z3119 u116 116) u122 122),(R (R Z7360 u28 28) u116 116),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u126 Z3303 126),(R Z7510 u116 116),(R u1 Z15 1)⟩,⟨Z784,Z4306,Z784,Z784⟩,⟨(R u84 Z1437 84),(R Z5022 u78 78),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2230,Z5791,Z2230,Z2230⟩⟩,⟨⟨Z247,Z3500,(R Z7801 u116 116),Z247⟩,⟨(R u84 Z947 84),Z4625,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1637,Z5334,Z1637,Z1637⟩,⟨(R u57 Z2524 57),Z6768,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u65 Z421 65),Z3694,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1118,(R Z4815 u102 102),Z1118,Z1118⟩,⟨Z1814,Z5474,Z1814,Z1814⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6897 u108 108),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z593,Z4027,Z593,Z593⟩,⟨(R u121 Z1271 121),(R Z4931 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u7 Z1990 7),Z5628,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2924,(R Z7163 u108 108),Z2924,Z2924⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3341,(R Z7592 u28 28),(R u1 Z36 1)⟩,⟨(R u1 Z817 1),Z4362,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1485,(R Z5042 u78 78),Z1485,Z1485⟩,⟨(R Z2265 u42 42),Z5819,(R Z2265 u42 42),(R Z2265 u42 42)⟩⟩,⟨⟨(R u7 Z309 7),Z3546,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z1013 84),Z4667,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1659,(R Z5364 u102 102),Z1659,Z1659⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6814 u108 108),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u106 Z470 106),Z3780,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u7 Z1146 7),Z4840,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1830,(R Z5510 u102 102),Z1830,Z1830⟩,⟨(R u126 Z2800 126),(R Z6957 u116 116),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R (R Z646 u69 69) u78 78),(R Z4074 u78 78),(R (R Z646 u69 69) u78 78),(R (R Z646 u69 69) u78 78)⟩,⟨Z1328,(R Z4952 u78 78),Z1328,Z1328⟩,⟨Z2042,Z5672,Z2042,Z2042⟩,⟨(R u121 Z2957 121),(R Z7244 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3388,Z7654,(R u65 Z68 65)⟩,⟨Z871,Z4449,Z871,Z871⟩,⟨Z1554,(R Z5247 u102 102),Z1554,Z1554⟩,⟨(R u62 (R u46 Z2368 46) 62),Z5857,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3594,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1053,(R Z4737 u78 78),Z1053,Z1053⟩,⟨Z1715,Z5394,Z1715,Z1715⟩,⟨Z2629,(R (R Z6846 u28 28) u116 116),Z2629,Z2629⟩⟩,⟨⟨Z525,Z3828,Z525,Z525⟩,⟨Z1196,Z4868,Z1196,Z1196⟩,⟨(R Z1867 u116 116),Z5560,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2848,Z7009,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z710 7),Z4199,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1370,(R Z4972 u78 78),Z1370,Z1370⟩,⟨(R Z2079 u102 102),Z5698,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7305 u116 116),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3443,(R (R Z7744 u28 28) u108 108),(R Z162 u20 20)⟩,⟨(R u84 Z904 84),(R Z4534 u102 102),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u127 Z1589 127),Z5286,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u127 (R u111 Z2444 111) 127),Z6743,(R u127 (R u111 Z2444 111) 127),(R u127 (R u111 Z2444 111) 127)⟩⟩,⟨⟨(R u71 Z365 71),Z3637,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4780,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1770,Z5427,Z1770,Z1770⟩,⟨(R Z2664 u116 116),(R (R Z6879 u108 108) u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z559,Z3868,Z559,Z559⟩,⟨Z1224,Z4887,Z1224,Z1224⟩,⟨(R (R Z1920 u69 69) u102 102),(R Z5599 u102 102),(R (R Z1920 u69 69) u102 102),(R (R Z1920 u69 69) u102 102)⟩,⟨(R u127 Z2865 127),Z7061,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z759,Z4246,Z759,Z759⟩,⟨Z1392,(R Z4994 u78 78),Z1392,Z1392⟩,⟨(R u121 Z2126 121),(R Z5732 u102 102),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3201 126),(R Z7413 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3317,(R (R Z7529 u28 28) u116 116),(R u65 Z19 65)⟩,⟨Z801,(R Z4327 u102 102),Z801,Z801⟩,⟨Z1447,(R Z5026 u78 78),Z1447,Z1447⟩,⟨(R Z2239 u108 108),Z5797,(R Z2239 u108 108),(R Z2239 u108 108)⟩⟩,⟨⟨Z270,Z3506,(R Z7821 u116 116),Z270⟩,⟨Z958,Z4635,Z958,Z958⟩,⟨Z1643,Z5343,Z1643,Z1643⟩,⟨(R u121 Z2542 121),(R Z6777 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u65 Z428 65),Z3725,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1124,Z4820,Z1124,Z1124⟩,⟨Z1818,Z5481,Z1818,Z1818⟩,⟨(R Z2745 u61 61),Z6910,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R Z597 u108 108),Z4035,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u121 Z1279 121),(R Z4935 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u71 Z2010 71),Z5634,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2928,(R Z7184 u108 108),Z2928,Z2928⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3355,(R Z7608 u108 108),(R u1 Z40 1)⟩,⟨(R u65 Z840 65),Z4399,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1496 u125 125),(R Z5048 u78 78),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u46 Z2304 46),Z5825,(R u46 Z2304 46),(R u46 Z2304 46)⟩⟩,⟨⟨(R u7 Z316 7),Z3551,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R u84 Z1020 84) u116 116),Z4682,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u1 Z1672 1),(R Z5368 u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2592,Z6822,Z2592,Z2592⟩⟩,⟨⟨(R u106 Z482 106),Z3795,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u71 Z1161 71),Z4844,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1834,Z5518,Z1834,Z1834⟩,⟨(R u126 Z2813 126),Z6965,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R Z651 u69 69),(R Z4094 u78 78),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R Z1338 u122 122),(R Z4957 u78 78),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2053,Z5676,Z2053,Z2053⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z7255 u28 28) u116 116),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨Z87,Z3413,(R Z7676 u116 116),Z87⟩,⟨Z884,Z4482,Z884,Z884⟩,⟨Z1574,(R Z5260 u102 102),Z1574,Z1574⟩,⟨(R u127 (R u111 Z2430 111) 127),Z6713,(R u127 (R u111 Z2430 111) 127),(R u127 (R u111 Z2430 111) 127)⟩⟩,⟨⟨(R u7 Z337 7),Z3610,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1062,(R Z4742 u78 78),Z1062,Z1062⟩,⟨Z1735,Z5399,Z1735,Z1735⟩,⟨Z2637,Z6856,Z2637,Z2637⟩⟩,⟨⟨Z541,Z3833,Z541,Z541⟩,⟨(R Z1203 u20 20),Z4872,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z1871,Z5566,Z1871,Z1871⟩,⟨Z2852,Z7021,Z2852,Z2852⟩⟩,⟨⟨(R u7 Z722 7),(R Z4210 u102 102),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1376,(R Z4976 u78 78),Z1376,Z1376⟩,⟨Z2083,(R Z5717 u102 102),Z2083,Z2083⟩,⟨(R u121 Z3059 121),(R Z7322 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3449,(R (R Z7752 u28 28) u116 116),(R Z166 u20 20)⟩,⟨Z908,(R Z4543 u102 102),Z908,Z908⟩,⟨(R u127 Z1594 127),Z5290,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u46 Z2465 46),Z6749,(R u46 Z2465 46),(R u46 Z2465 46)⟩⟩,⟨⟨(R u71 Z369 71),Z3645,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1103,Z4790,Z1103,Z1103⟩,⟨Z1788,(R Z5443 u102 102),Z1788,Z1788⟩,⟨Z2669,Z6885,Z2669,Z2669⟩⟩,⟨⟨(R Z570 u28 28),Z3967,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1228,Z4894,Z1228,Z1228⟩,⟨Z1925,(R Z5603 u102 102),Z1925,Z1925⟩,⟨Z2874,(R Z7078 u108 108),Z2874,Z2874⟩⟩,⟨⟨Z769,Z4267,Z769,Z769⟩,⟨Z1423,(R Z4998 u78 78),Z1423,Z1423⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R Z5736 u102 102),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,⟨(R u127 Z3242 127),(R (R Z7449 u28 28) u108 108),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 (R Z3259 u125 125) 127),(R Z7470 u108 108),(R u1 Z5 1)⟩,⟨Z776,Z4283,Z776,Z776⟩,⟨(R u84 Z1428 84),(R (R Z5005 u78 78) u102 102),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2198,(R Z5743 u102 102),Z2198,Z2198⟩⟩,⟨⟨(R u84 Z186 84),Z3473,(R (R Z7768 u28 28) u116 116),(R u84 Z186 84)⟩,⟨Z935,Z4598,Z935,Z935⟩,⟨Z1606,Z5304,Z1606,Z1606⟩,⟨(R u111 Z2489 111),Z6755,(R u111 Z2489 111),(R u111 Z2489 111)⟩⟩,⟨⟨(R u1 Z392 1),Z3661,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1108,Z4799,Z1108,Z1108⟩,⟨Z1793,(R Z5456 u102 102),Z1793,Z1793⟩,⟨Z2678,Z6890,Z2678,Z2678⟩⟩,⟨⟨Z575,Z3997,Z575,Z575⟩,⟨(R u57 Z1245 57),(R Z4922 u78 78),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u46 Z1935 46),Z5619,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z2897,(R (R Z7133 u28 28) u108 108),Z2897,Z2897⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3323,Z7572,(R u65 Z26 65)⟩,⟨(R Z806 u78 78),Z4343,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5033 u78 78),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2251,Z5803,Z2251,Z2251⟩⟩,⟨⟨(R (R (R Z297 u69 69) u78 78) u102 102),Z3524,(R Z7829 u108 108),(R (R (R Z297 u69 69) u78 78) u102 102)⟩,⟨(R u84 Z999 84),Z4651,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1652,Z5349,Z1652,Z1652⟩,⟨(R u121 Z2551 121),Z6794,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z441,Z3738,Z441,Z441⟩,⟨(R u7 Z1132 7),Z4830,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1823,Z5486,Z1823,Z1823⟩,⟨Z2761,Z6925,Z2761,Z2761⟩⟩,⟨⟨Z620,(R Z4055 u78 78),Z620,Z620⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z4941 u78 78) u102 102),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u71 Z2019 71),(R Z5654 u102 102),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2941 57),Z7208,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3375,Z7622,(R u1 Z45 1)⟩,⟨(R u65 Z851 65),Z4422,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u126 Z1533 126),(R Z5211 u102 102),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2339,Z5838,Z2339,Z2339⟩⟩,⟨⟨(R u71 Z322 71),Z3570,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1032,Z4710,Z1032,Z1032⟩,⟨(R u65 Z1698 65),Z5384,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z6835 u108 108),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨Z514,Z3805,Z514,Z514⟩,⟨(R u71 Z1171 71),(R Z4851 u102 102),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1839,(R Z5537 u102 102),Z1839,Z1839⟩,⟨Z2828,(R Z6978 u108 108),Z2828,Z2828⟩⟩,⟨⟨(R u46 Z661 46),(R Z4107 u78 78),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1355,(R Z4962 u78 78),Z1355,Z1355⟩,⟨Z2064,Z5687,Z2064,Z2064⟩,⟨(R u57 Z3032 57),(R Z7274 u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3424,(R Z7716 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z894 84),Z4498,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1581,(R Z5265 u102 102),Z1581,Z1581⟩,⟨(R u127 (R u111 Z2435 111) 127),(R Z6727 u108 108),(R u127 (R u111 Z2435 111) 127),(R u127 (R u111 Z2435 111) 127)⟩⟩,⟨⟨(R u7 Z342 7),Z3616,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1074 u69 69),(R Z4747 u78 78),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u106 Z1746 106),Z5409,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2657,(R Z6865 u108 108),Z2657,Z2657⟩⟩,⟨⟨Z547,Z3859,Z547,Z547⟩,⟨(R u84 Z1213 84),Z4878,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1885,Z5577,Z1885,Z1885⟩,⟨Z2857,Z7038,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z742 71),Z4226,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1385,(R Z4984 u78 78),Z1385,Z1385⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5722 u102 102),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7337,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 (R u126 Z3294 126) 127),(R Z7502 u28 28),(R u1 Z12 1)⟩,⟨Z781,Z4294,Z781,Z781⟩,⟨Z1433,(R (R Z5009 u78 78) u102 102),Z1433,Z1433⟩,⟨(R Z2214 u47 47),(R Z5750 u102 102),(R Z2214 u47 47),(R Z2214 u47 47)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3491,(R (R Z7792 u108 108) u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z942 u20 20),Z4611,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5321,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2512 57),Z6764,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z410,Z3689,Z410,Z410⟩,⟨Z1114,Z4808,Z1114,Z1114⟩,⟨Z1802,(R Z5460 u102 102),Z1802,Z1802⟩,⟨Z2719,Z6894,Z2719,Z2719⟩⟩,⟨⟨Z583,Z4018,Z583,Z583⟩,⟨(R u121 Z1265 121),(R Z4928 u78 78),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u7 Z1981 7),Z5625,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z7154 u108 108),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3335,(R Z7589 u28 28),(R u65 Z33 65)⟩,⟨(R Z810 u78 78),Z4355,(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1478,(R Z5038 u78 78),Z1478,Z1478⟩,⟨Z2261,Z5811,Z2261,Z2261⟩⟩,⟨⟨(R u7 Z305 7),Z3531,(R (R Z7844 u108 108) u116 116),(R u7 Z305 7)⟩,⟨(R u84 Z1007 84),Z4662,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1656,Z5356,Z1656,Z1656⟩,⟨Z2570,Z6807,Z2570,Z2570⟩⟩,⟨⟨Z457,Z3775,Z457,Z457⟩,⟨(R u7 Z1141 7),Z4834,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1827,Z5495,Z1827,Z1827⟩,⟨(R Z2769 u125 125),(R Z6936 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z638,(R Z4062 u78 78),Z638,Z638⟩,⟨Z1322,(R Z4946 u78 78),Z1322,Z1322⟩,⟨Z2030,(R Z5658 u102 102),Z2030,Z2030⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7232,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3384,(R Z7641 u116 116),(R u65 Z65 65)⟩,⟨Z859,Z4438,Z859,Z859⟩,⟨(R u126 Z1544 126),Z5231,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z5853,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩⟩,⟨⟨(R u71 Z330 71),Z3589,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1046,(R Z4734 u78 78),Z1046,Z1046⟩,⟨(R u65 Z1704 65),Z5391,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2619,(R Z6841 u28 28),Z2619,Z2619⟩⟩,⟨⟨Z519,Z3823,Z519,Z519⟩,⟨Z1177,(R Z4855 u102 102),Z1177,Z1177⟩,⟨Z1857,Z5552,Z1857,Z1857⟩,⟨Z2837,(R (R Z6997 u28 28) u108 108),Z2837,Z2837⟩⟩,⟨⟨(R u46 Z670 46),Z4191,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R Z1365 u28 28),(R (R Z4968 u78 78) u102 102),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2076,Z5693,Z2076,Z2076⟩,⟨(R u121 Z3046 121),Z7293,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3430,(R (R Z7739 u28 28) u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z901 84),(R Z4527 u102 102),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1585,Z5280,Z1585,Z1585⟩,⟨(R u111 Z2440 111),Z6733,(R u111 Z2440 111),(R u111 Z2440 111)⟩⟩,⟨⟨(R u71 Z362 71),Z3632,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1079,Z4775,Z1079,Z1079⟩,⟨(R u106 Z1758 106),Z5423,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R Z2661 u116 116),(R Z6872 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z553,Z3863,Z553,Z553⟩,⟨(R u84 Z1220 84),Z4884,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z1911,Z5591,Z1911,Z1911⟩,⟨(R u127 Z2862 127),(R Z7051 u116 116),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u111 (R u71 Z749 71) 111),Z4234,(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1389,(R Z4988 u78 78),Z1389,Z1389⟩,⟨(R u121 Z2121 121),(R Z5728 u102 102),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z7373 u108 108),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u126 Z3304 126),Z7515,(R u1 Z16 1)⟩,⟨Z790,Z4315,Z790,Z790⟩,⟨(R u84 Z1438 84),(R Z5023 u78 78),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u111 Z2232 111),Z5792,(R u111 Z2232 111),(R u111 Z2232 111)⟩⟩,⟨⟨Z267,Z3501,(R Z7808 u108 108),Z267⟩,⟨(R u84 Z948 84),Z4626,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1638,Z5335,Z1638,Z1638⟩,⟨(R u121 Z2535 121),Z6772,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u65 Z422 65),Z3696,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1119,Z4817,Z1119,Z1119⟩,⟨Z1815,Z5475,Z1815,Z1815⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6899 u116 116),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R Z594 u108 108),Z4030,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u121 Z1274 121),(R Z4932 u78 78),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u7 Z1993 7),Z5629,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2925 u116 116),(R (R Z7168 u108 108) u116 116),(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3351,(R (R Z7593 u28 28) u108 108),(R u1 Z37 1)⟩,⟨(R u1 Z823 1),Z4391,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1487,(R Z5043 u78 78),Z1487,Z1487⟩,⟨(R Z2266 u42 42),Z5820,(R Z2266 u42 42),(R Z2266 u42 42)⟩⟩,⟨⟨(R u7 Z310 7),Z3547,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u84 Z1017 84),Z4674,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u1 Z1663 1),(R Z5365 u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2584 u58 58),(R Z6816 u116 116),(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u106 Z476 106),Z3783,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u7 Z1148 7),Z4841,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1831,Z5512,Z1831,Z1831⟩,⟨(R u126 Z2803 126),Z6959,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R (R Z647 u69 69) u78 78),(R (R Z4078 u78 78) u102 102),(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,⟨Z1331,(R Z4953 u78 78),Z1331,Z1331⟩,⟨Z2044,Z5673,Z2044,Z2044⟩,⟨(R u121 Z2961 121),(R Z7248 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3390,(R Z7663 u108 108),(R u65 Z69 65)⟩,⟨Z873,Z4462,Z873,Z873⟩,⟨Z1556,Z5250,Z1556,Z1556⟩,⟨(R u46 (R Z2370 u42 42) 46),Z5860,(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩⟩,⟨⟨Z334,Z3606,Z334,Z334⟩,⟨Z1054,(R Z4738 u78 78),Z1054,Z1054⟩,⟨Z1724,Z5395,Z1724,Z1724⟩,⟨Z2632,(R Z6847 u28 28),Z2632,Z2632⟩⟩,⟨⟨Z529,Z3829,Z529,Z529⟩,⟨Z1197,Z4869,Z1197,Z1197⟩,⟨(R (R Z1868 u108 108) u116 116),Z5562,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R Z2849 u63 63),Z7016,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u7 Z713 7),Z4206,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1372,(R Z4973 u78 78),Z1372,Z1372⟩,⟨(R Z2080 u102 102),Z5699,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u127 (R u121 Z3056 121) 127),(R Z7310 u28 28),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩⟩,⟨⟨⟨Z163,Z3445,(R (R Z7746 u28 28) u116 116),Z163⟩,⟨(R u84 Z905 84),(R Z4535 u102 102),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1590,Z5287,Z1590,Z1590⟩,⟨(R u127 (R u111 Z2446 111) 127),(R Z6744 u108 108),(R u127 (R u111 Z2446 111) 127),(R u127 (R u111 Z2446 111) 127)⟩⟩,⟨⟨(R u71 Z366 71),Z3641,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4785,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1773,(R Z5432 u102 102),Z1773,Z1773⟩,⟨Z2665,(R Z6880 u108 108),Z2665,Z2665⟩⟩,⟨⟨Z561,Z3875,Z561,Z561⟩,⟨(R u84 Z1225 84),Z4889,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R Z1921 u69 69) u102 102),(R Z5600 u102 102),(R (R Z1921 u69 69) u102 102),(R (R Z1921 u69 69) u102 102)⟩,⟨(R u127 Z2866 127),(R Z7064 u108 108),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z761,Z4255,Z761,Z761⟩,⟨Z1393,(R Z4995 u78 78),Z1393,Z1393⟩,⟨(R u121 Z2128 121),(R Z5733 u102 102),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3203 126),Z7418,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3318,(R Z7548 u108 108),(R u65 Z21 65)⟩,⟨Z802,Z4334,Z802,Z802⟩,⟨Z1461,(R Z5029 u78 78),Z1461,Z1461⟩,⟨Z2247,Z5798,Z2247,Z2247⟩⟩,⟨⟨Z271,Z3517,Z7822,Z271⟩,⟨Z961,Z4639,Z961,Z961⟩,⟨Z1644,Z5344,Z1644,Z1644⟩,⟨(R u121 Z2544 121),(R Z6783 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u65 Z430 65),Z3727,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1125,Z4821,Z1125,Z1125⟩,⟨Z1819,Z5482,Z1819,Z1819⟩,⟨Z2748,(R Z6913 u108 108),Z2748,Z2748⟩⟩,⟨⟨(R Z598 u108 108),Z4038,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u121 Z1280 121),(R Z4937 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u111 (R u71 Z2012 71) 111),Z5638,(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨(R Z2929 u116 116),(R Z7192 u28 28),(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3357,Z7612,(R u1 Z41 1)⟩,⟨(R u65 Z843 65),Z4407,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1497 u125 125),(R Z5049 u78 78),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R Z2321 u47 47) u61 61),Z5826,(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩⟩,⟨⟨(R u7 Z317 7),Z3563,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R u84 Z1021 84) u116 116),Z4683,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u65 Z1689 65),(R Z5369 u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2596,(R Z6825 u108 108),Z2596,Z2596⟩⟩,⟨⟨(R u106 Z486 106),Z3799,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R u71 Z1163 71),Z4845,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1835,(R Z5521 u102 102),Z1835,Z1835⟩,⟨(R u126 Z2816 126),(R Z6969 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z653,(R Z4099 u78 78),Z653,Z653⟩,⟨(R Z1339 u122 122),(R Z4958 u78 78),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2055,Z5677,Z2055,Z2055⟩,⟨Z3018,Z7258,Z3018,Z3018⟩⟩⟩,⟨⟨⟨Z88,Z3415,(R (R Z7683 u108 108) u116 116),Z88⟩,⟨(R Z885 u20 20),Z4486,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1577 u63 63),(R Z5261 u102 102),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u111 Z2431 111),Z6715,(R u111 Z2431 111),(R u111 Z2431 111)⟩⟩,⟨⟨(R u7 Z338 7),Z3611,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1067,(R Z4743 u78 78),Z1067,Z1067⟩,⟨(R Z1736 u42 42),Z5400,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2651,Z6858,Z2651,Z2651⟩⟩,⟨⟨Z543,Z3835,Z543,Z543⟩,⟨(R Z1205 u20 20),Z4873,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z1873,Z5567,Z1873,Z1873⟩,⟨(R u127 Z2853 127),(R Z7025 u116 116),(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4211 u102 102),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1377,(R Z4979 u78 78),Z1377,Z1377⟩,⟨(R u57 Z2095 57),(R Z5718 u102 102),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3060 121),Z7326,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨Z182,Z3469,(R Z7753 u28 28),Z182⟩,⟨Z909,(R Z4546 u102 102),Z909,Z909⟩,⟨(R u127 Z1595 127),Z5292,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u46 Z2467 46),Z6750,(R u46 Z2467 46),(R u46 Z2467 46)⟩⟩,⟨⟨(R u71 Z370 71),Z3647,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1104,Z4792,Z1104,Z1104⟩,⟨Z1789,Z5445,Z1789,Z1789⟩,⟨Z2671,Z6886,Z2671,Z2671⟩⟩,⟨⟨(R Z571 u28 28),(R Z3974 u78 78),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1232,Z4895,Z1232,Z1232⟩,⟨(R u46 Z1926 46),(R Z5604 u102 102),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z2878,(R Z7080 u116 116),Z2878,Z2878⟩⟩,⟨⟨Z770,(R Z4270 u102 102),Z770,Z770⟩,⟨Z1424,(R Z4999 u78 78),Z1424,Z1424⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z5738 u102 102),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨(R u127 (R u111 Z3247 111) 127),(R (R Z7451 u28 28) u116 116),(R u127 (R u111 Z3247 111) 127),(R u127 (R u111 Z3247 111) 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u127 (R u126 Z3291 126) 127),(R Z7472 u116 116),(R u1 Z6 1)⟩,⟨Z777,Z4286,Z777,Z777⟩,⟨(R u84 Z1429 84),(R (R Z5006 u78 78) u102 102),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2210 u47 47),(R Z5744 u102 102),(R Z2210 u47 47),(R Z2210 u47 47)⟩⟩,⟨⟨(R u84 Z187 84),Z3475,(R Z7772 u108 108),(R u84 Z187 84)⟩,⟨(R Z938 u20 20),Z4599,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1614,(R Z5316 u102 102),Z1614,Z1614⟩,⟨(R (R Z2506 u108 108) u110 110),Z6757,(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩⟩,⟨⟨(R u1 Z396 1),Z3663,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1109,(R Z4802 u102 102),Z1109,Z1109⟩,⟨Z1794,(R Z5457 u102 102),Z1794,Z1794⟩,⟨Z2680,(R Z6891 u28 28),Z2680,Z2680⟩⟩,⟨⟨Z577,Z4002,Z577,Z577⟩,⟨(R u57 Z1248 57),(R Z4923 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1937,Z5620,Z1937,Z1937⟩,⟨(R (R Z2899 u54 54) u64 64),(R (R Z7135 u28 28) u116 116),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3326,(R Z7578 u28 28),(R u65 Z27 65)⟩,⟨(R Z807 u78 78),Z4346,(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R Z1473 u61 61),(R Z5034 u78 78),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2252,Z5804,Z2252,Z2252⟩⟩,⟨⟨(R (R (R Z298 u69 69) u78 78) u102 102),Z3527,(R Z7832 u116 116),(R (R (R Z298 u69 69) u78 78) u102 102)⟩,⟨(R u84 Z1001 84),Z4654,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1653,(R Z5352 u102 102),Z1653,Z1653⟩,⟨Z2556,Z6795,Z2556,Z2556⟩⟩,⟨⟨Z443,Z3742,Z443,Z443⟩,⟨(R u7 Z1135 7),Z4831,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1824,Z5488,Z1824,Z1824⟩,⟨Z2764,Z6926,Z2764,Z2764⟩⟩,⟨⟨Z621,(R Z4057 u78 78),Z621,Z621⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z4943 u78 78),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u111 (R u71 Z2021 71) 111),(R Z5655 u102 102),(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨(R u57 Z2945 57),(R Z7211 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3376,(R (R Z7628 u108 108) u116 116),(R u65 Z62 65)⟩,⟨(R u65 Z853 65),(R Z4426 u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u126 Z1535 126),Z5214,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2346 u110 110) u125 125),Z5839,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩⟩,⟨⟨(R u71 Z327 71),Z3572,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1038,Z4711,Z1038,Z1038⟩,⟨(R u65 Z1700 65),Z5385,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2611 u122 122),(R Z6837 u116 116),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨Z515,Z3806,Z515,Z515⟩,⟨(R u71 Z1172 71),(R Z4852 u102 102),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1845,(R Z5538 u102 102),Z1845,Z1845⟩,⟨Z2829,(R Z6980 u116 116),Z2829,Z2829⟩⟩,⟨⟨Z663,(R Z4110 u78 78),Z663,Z663⟩,⟨Z1358,(R Z4963 u78 78),Z1358,Z1358⟩,⟨Z2073,Z5688,Z2073,Z2073⟩,⟨(R u57 Z3033 57),(R Z7276 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3425,(R (R Z7728 u108 108) u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨Z895,Z4502,Z895,Z895⟩,⟨Z1582,(R Z5266 u102 102),Z1582,Z1582⟩,⟨(R u127 (R u111 Z2437 111) 127),(R Z6729 u116 116),(R u127 (R u111 Z2437 111) 127),(R u127 (R u111 Z2437 111) 127)⟩⟩,⟨⟨(R u7 Z343 7),Z3617,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1075 u69 69),(R Z4748 u78 78),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u106 Z1752 106),Z5410,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2658,(R Z6867 u116 116),Z2658,Z2658⟩⟩,⟨⟨Z548,Z3860,Z548,Z548⟩,⟨(R u84 Z1215 84),Z4879,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z1893,Z5581,Z1893,Z1893⟩,⟨Z2858,(R Z7043 u28 28),Z2858,Z2858⟩⟩,⟨⟨(R u71 Z745 71),Z4227,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1386,(R Z4985 u78 78),Z1386,Z1386⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5725 u102 102),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7338,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u126 Z3301 126),Z7505,(R u1 Z13 1)⟩,⟨Z782,Z4302,Z782,Z782⟩,⟨(R u84 Z1434 84),(R (R Z5010 u78 78) u102 102),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u111 Z2226 111),Z5789,(R u111 Z2226 111),(R u111 Z2226 111)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3493,Z7798,(R u7 (R u1 Z206 1) 7)⟩,⟨Z943,Z4614,Z943,Z943⟩,⟨Z1633,Z5324,Z1633,Z1633⟩,⟨(R u57 Z2515 57),Z6765,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u65 Z415 65),Z3690,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1115,Z4809,Z1115,Z1115⟩,⟨Z1805,(R Z5461 u102 102),Z1805,Z1805⟩,⟨Z2735,Z6895,Z2735,Z2735⟩⟩,⟨⟨Z584,Z4022,Z584,Z584⟩,⟨(R u121 Z1268 121),(R Z4929 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u7 Z1984 7),Z5626,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2914,(R Z7156 u116 116),Z2914,Z2914⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3337,(R Z7590 u28 28),(R (R u65 Z34 65) u69 69)⟩,⟨Z811,Z4358,Z811,Z811⟩,⟨Z1481,(R Z5039 u78 78),Z1481,Z1481⟩,⟨Z2262,Z5817,Z2262,Z2262⟩⟩,⟨⟨(R u7 Z306 7),Z3534,(R (R Z7851 u108 108) u116 116),(R u7 Z306 7)⟩,⟨(R u84 Z1008 84),Z4663,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1657,Z5360,Z1657,Z1657⟩,⟨Z2576,(R Z6808 u28 28),Z2576,Z2576⟩⟩,⟨⟨(R Z462 u42 42),Z3776,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u7 Z1143 7),Z4835,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1828,Z5496,Z1828,Z1828⟩,⟨(R Z2770 u125 125),Z6939,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z641,(R Z4063 u78 78),Z641,Z641⟩,⟨Z1325,(R Z4947 u78 78),Z1325,Z1325⟩,⟨Z2036,(R Z5659 u102 102),Z2036,Z2036⟩,⟨(R u121 Z2955 121),(R Z7234 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3385,(R (R Z7648 u28 28) u108 108),(R u65 Z66 65)⟩,⟨Z864,Z4441,Z864,Z864⟩,⟨(R Z1547 u78 78),(R Z5236 u102 102),(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z5854,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩⟩,⟨⟨(R u71 Z331 71),Z3591,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1049,(R Z4735 u78 78),Z1049,Z1049⟩,⟨Z1706,Z5392,Z1706,Z1706⟩,⟨Z2620,(R Z6843 u28 28),Z2620,Z2620⟩⟩,⟨⟨Z522,Z3824,Z522,Z522⟩,⟨Z1182,(R Z4856 u102 102),Z1182,Z1182⟩,⟨(R (R Z1865 u108 108) u116 116),Z5555,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨Z2838,(R (R Z6999 u28 28) u116 116),Z2838,Z2838⟩⟩,⟨⟨Z705,Z4194,Z705,Z705⟩,⟨Z1368,(R Z4970 u78 78),Z1368,Z1368⟩,⟨(R Z2077 u102 102),Z5695,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u121 Z3047 121),(R Z7297 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩⟩,⟨⟨⟨Z141,Z3437,(R Z7741 u28 28),Z141⟩,⟨(R u84 Z902 84),(R Z4530 u102 102),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u127 Z1586 127),Z5281,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u127 (R u111 Z2441 111) 127),(R Z6738 u28 28),(R u127 (R u111 Z2441 111) 127),(R u127 (R u111 Z2441 111) 127)⟩⟩,⟨⟨(R u71 Z363 71),Z3633,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1082,Z4777,Z1082,Z1082⟩,⟨(R Z1761 u102 102),Z5424,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2662 u116 116),(R Z6874 u108 108),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z555,Z3864,Z555,Z555⟩,⟨(R u84 Z1221 84),Z4885,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z1914,Z5594,Z1914,Z1914⟩,⟨Z2863,Z7054,Z2863,Z2863⟩⟩,⟨⟨(R u111 (R u71 Z751 71) 111),Z4239,(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨Z1390,(R (R Z4991 u78 78) u102 102),Z1390,Z1390⟩,⟨(R u121 Z2123 121),(R Z5729 u102 102),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R Z3121 u108 108) u116 116) u122 122),Z7377,(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R (R Z3121 u108 108) u116 116) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u126 Z3305 126),(R Z7518 u108 108),(R u1 Z17 1)⟩,⟨Z791,Z4322,Z791,Z791⟩,⟨(R u84 Z1440 84),(R Z5024 u78 78),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u111 Z2233 111),Z5793,(R u111 Z2233 111),(R u111 Z2233 111)⟩⟩,⟨⟨Z268,Z3503,(R (R Z7813 u108 108) u116 116),Z268⟩,⟨(R u84 Z950 84),Z4627,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1640,Z5337,Z1640,Z1640⟩,⟨(R u121 Z2538 121),Z6774,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u65 Z424 65),Z3703,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1121,Z4818,Z1121,Z1121⟩,⟨Z1816,Z5476,Z1816,Z1816⟩,⟨(R (R Z2743 u54 54) u61 61),Z6900,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R Z595 u108 108),Z4033,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u121 Z1276 121),(R Z4933 u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u7 Z1996 7),Z5630,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2926 u116 116),Z7181,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3352,(R (R Z7595 u28 28) u116 116),(R u1 Z38 1)⟩,⟨(R u1 Z825 1),Z4394,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1490,(R Z5044 u78 78),Z1490,Z1490⟩,⟨(R Z2268 u42 42),Z5821,(R Z2268 u42 42),(R Z2268 u42 42)⟩⟩,⟨⟨(R u7 Z314 7),Z3548,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R u84 Z1018 84) u116 116),Z4678,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u1 Z1666 1),(R Z5366 u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6818,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z480,Z3784,Z480,Z480⟩,⟨(R u7 Z1149 7),Z4842,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1832,Z5513,Z1832,Z1832⟩,⟨(R u126 Z2807 126),(R Z6961 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R (R Z649 u69 69) u78 78),(R Z4086 u78 78),(R (R Z649 u69 69) u78 78),(R (R Z649 u69 69) u78 78)⟩,⟨(R Z1336 u122 122),(R Z4954 u78 78),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2047,Z5674,Z2047,Z2047⟩,⟨(R u121 Z2962 121),(R Z7250 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3401,(R Z7669 u108 108),(R u65 Z70 65)⟩,⟨Z882,(R Z4470 u102 102),Z882,Z882⟩,⟨Z1558,Z5253,Z1558,Z1558⟩,⟨(R u111 Z2428 111),Z5863,(R u111 Z2428 111),(R u111 Z2428 111)⟩⟩,⟨⟨(R u7 Z335 7),Z3608,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1056,(R Z4739 u78 78),Z1056,Z1056⟩,⟨Z1728,Z5397,Z1728,Z1728⟩,⟨Z2634,Z6849,Z2634,Z2634⟩⟩,⟨⟨Z535,Z3830,Z535,Z535⟩,⟨Z1198,Z4870,Z1198,Z1198⟩,⟨(R (R Z1869 u108 108) u116 116),Z5563,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R Z2850 u63 63),(R Z7018 u108 108),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u7 Z716 7),Z4207,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1373,(R Z4974 u78 78),Z1373,Z1373⟩,⟨Z2081,Z5700,Z2081,Z2081⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7314,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3446,(R Z7749 u28 28),(R Z164 u20 20)⟩,⟨(R u84 Z906 84),(R Z4539 u102 102),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1591,Z5288,Z1591,Z1591⟩,⟨(R u111 Z2449 111),(R Z6746 u116 116),(R u111 Z2449 111),(R u111 Z2449 111)⟩⟩,⟨⟨(R u71 Z367 71),Z3642,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z4787,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1782,Z5435,Z1782,Z1782⟩,⟨Z2667,(R Z6883 u116 116),Z2667,Z2667⟩⟩,⟨⟨Z564,Z3881,Z564,Z564⟩,⟨(R u84 Z1226 84),Z4890,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R Z1922 u69 69) u102 102),(R Z5601 u102 102),(R (R Z1922 u69 69) u102 102),(R (R Z1922 u69 69) u102 102)⟩,⟨(R u127 Z2868 127),Z7068,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z764,Z4259,Z764,Z764⟩,⟨Z1421,(R Z4996 u78 78),Z1421,Z1421⟩,⟨(R u106 Z2171 106),(R Z5734 u102 102),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u126 Z3208 126),(R Z7419 u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3319,(R Z7550 u116 116),(R u65 Z22 65)⟩,⟨Z803,Z4335,Z803,Z803⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5030 u78 78),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2248,Z5799,Z2248,Z2248⟩⟩,⟨⟨(R (R Z294 u69 69) u78 78),Z3519,(R Z7823 u108 108),(R (R Z294 u69 69) u78 78)⟩,⟨Z969,Z4642,Z969,Z969⟩,⟨Z1646,Z5345,Z1646,Z1646⟩,⟨(R u121 Z2547 121),Z6786,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u65 Z431 65),Z3729,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1127,Z4822,Z1127,Z1127⟩,⟨Z1820,Z5483,Z1820,Z1820⟩,⟨Z2755,(R Z6915 u116 116),Z2755,Z2755⟩⟩,⟨⟨Z599,Z4039,Z599,Z599⟩,⟨Z1282,(R Z4938 u78 78),Z1282,Z1282⟩,⟨(R u71 Z2013 71),Z5639,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2930 u116 116),Z7195,(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3359,(R Z7614 u108 108),(R u1 Z42 1)⟩,⟨(R u65 Z845 65),Z4411,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1498 u125 125),(R Z5051 u78 78),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u111 Z2332 111),Z5832,(R u111 Z2332 111),(R u111 Z2332 111)⟩⟩,⟨⟨(R u71 Z319 71),Z3564,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R u84 Z1022 84) u116 116),Z4686,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u65 Z1692 65),(R Z5370 u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2605,(R Z6827 u116 116),Z2605,Z2605⟩⟩,⟨⟨(R Z487 u78 78),Z3800,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u71 Z1165 71),Z4846,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1836,(R Z5533 u102 102),Z1836,Z1836⟩,⟨(R Z2821 u102 102),Z6970,(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨Z654,(R Z4102 u78 78),Z654,Z654⟩,⟨(R Z1340 u122 122),(R Z4959 u78 78),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2056,Z5678,Z2056,Z2056⟩,⟨(R u57 Z3020 57),(R Z7261 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3417,(R (R Z7695 u28 28) u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z887 u20 20),Z4490,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1578 u63 63),(R Z5262 u102 102),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u111 Z2432 111),Z6716,(R u111 Z2432 111),(R u111 Z2432 111)⟩⟩,⟨⟨(R u7 Z339 7),Z3613,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1070 u69 69),(R Z4744 u78 78),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R Z1738 u42 42),Z5403,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2652,(R Z6859 u108 108),Z2652,Z2652⟩⟩,⟨⟨Z544,Z3837,Z544,Z544⟩,⟨(R Z1207 u20 20),Z4874,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z1874,Z5568,Z1874,Z1874⟩,⟨Z2854,(R (R Z7032 u108 108) u116 116),Z2854,Z2854⟩⟩,⟨⟨(R u71 Z736 71),Z4218,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1378,(R (R Z4980 u78 78) u102 102),Z1378,Z1378⟩,⟨(R u57 Z2097 57),(R Z5719 u102 102),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3071,(R Z7333 u28 28),Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3470,(R (R Z7759 u28 28) u108 108),(R u84 Z183 84)⟩,⟨Z910,(R Z4547 u102 102),Z910,Z910⟩,⟨(R u127 Z1597 127),Z5293,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u46 Z2469 46),Z6752,(R u46 Z2469 46),(R u46 Z2469 46)⟩⟩,⟨⟨Z386,Z3649,Z386,Z386⟩,⟨Z1105,Z4793,Z1105,Z1105⟩,⟨Z1790,Z5447,Z1790,Z1790⟩,⟨Z2672,Z6887,Z2672,Z2672⟩⟩,⟨⟨(R Z572 u28 28),Z3982,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1235,Z4898,Z1235,Z1235⟩,⟨Z1928,(R Z5605 u102 102),Z1928,Z1928⟩,⟨Z2884,(R Z7097 u28 28),Z2884,Z2884⟩⟩,⟨⟨Z771,(R Z4271 u102 102),Z771,Z771⟩,⟨(R u84 Z1425 84),(R Z5000 u78 78),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R Z5739 u102 102),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,⟨(R u127 (R u111 Z3254 111) 127),(R Z7457 u108 108),(R u127 (R u111 Z3254 111) 127),(R u127 (R u111 Z3254 111) 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41135 ok41135)
