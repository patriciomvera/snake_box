import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s27494 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 85768349745180) (lf 155659) (lf 155659)) (node (lf 1417261) (lf 9150566957436944203852) (lf 1417261) (lf 1417261)) (node (lf 121509793800333) (lf 792710506137124876) (lf 121509793800333) (lf 121509793800333)) (lf 974947)) (node (node (lf 3288604689) (lf 954863182198259752) (lf 3288604689) (lf 3288604689)) (node (lf 1387139475112869908) (lf 1117019159478976608) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1098999269653364884) (lf 792716003695263766) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3326221)) (node (node (lf 120409073885339) (lf 900814490990870572) (lf 120409073885339) (lf 120409073885339)) (node (lf 11732412989545260630046) (lf 134701583630378) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 105784551419033653416149022) (lf 8191183122324250886182) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3178821)) (node (node (lf 55528088969251) (lf 9150548930943806783542) (lf 55528088969251) (lf 55528088969251)) (node (lf 1646665) (lf 6494019600652427411464) (lf 1646665) (lf 1646665)) (lf 62129454243881) (lf 3342703))) (node (node (node (lf 882795696851353736) (lf 9150422815860589019164) (lf 882795696851353736) (lf 882795696851353736)) (node (lf 1062946280693907620) (lf 9150548947436481200212) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6375989319) (lf 693635712381304852) (lf 6375989319) (lf 6375989319)) (lf 2007253)) (node (node (lf 5570224147) (lf 1053952271081603112) (lf 5570224147) (lf 5570224147)) (node (lf 93696104730989123407855654) (lf 1103473177297993736) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122060220809366) (lf 6125039693076896153626) (lf 122060220809366) (lf 122060220809366)) (lf 3440925)) (node (node (lf 88521223397525) (lf 9150566939844758159404) (lf 88521223397525) (lf 88521223397525)) (node (lf 12819308721) (lf 134703731114058) (lf 12819308721) (lf 12819308721)) (node (lf 53332287299617) (lf 909820590197129258) (lf 53332287299617) (lf 53332287299617)) (lf 3178833)) (node (node (lf 88858040197222780681601030) (lf 918836586081779770) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57729259970569) (lf 882780300735184904) (lf 57729259970569) (lf 57729259970569)) (lf 108807751488355205487591464) (lf 3219847))) (node (node (node (lf 42334217805837) (lf 8634103132980131954716) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702695) (lf 9150621005030519259220) (lf 11879702695) (lf 11879702695)) (node (lf 62128917192781) (lf 7231952420594004721684) (lf 62128917192781) (lf 62128917192781)) (lf 16712106168)) (node (node (lf 14362591383) (lf 119853210615848) (lf 14362591383) (lf 14362591383)) (node (lf 31339772813353) (lf 134699570364428) (lf 31339772813353) (lf 31339772813353)) (node (lf 66526426865737) (lf 828750298272432160) (lf 66526426865737) (lf 66526426865737)) (lf 3195179)) (node (node (lf 4228128799) (lf 9150422829054728552500) (lf 4228128799) (lf 4228128799)) (node (lf 55531042086981) (lf 630578720528236552) (lf 55531042086981) (lf 55531042086981)) (node (lf 1603336999258325028) (lf 936849883469054008) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3391835)) (node (node (lf 26940786663433) (lf 9150639005135377612858) (lf 26940786663433) (lf 26940786663433)) (node (lf 58829979623499) (lf 6789068428839538032652) (lf 58829979623499) (lf 58829979623499)) (lf 1071985919098699946) (lf 1116987273641295883))) (node (node (node (lf 81605370723245044590002182) (lf 1026915279751708712) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11216124826914795126800) (lf 1035945569556414550) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6107603027) (lf 6789122477532624715798) (lf 6107603027) (lf 6107603027)) (lf 3195139)) (node (node (lf 3825377289) (lf 136347495825448) (lf 3825377289) (lf 3825377289)) (node (lf 1414164371814629418) (lf 134700241584150) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 122610245001371) (lf 8781442902787499622436) (lf 122610245001371) (lf 122610245001371)) (lf 3506485)) (node (node (lf 14966579351) (lf 9150611980239078457396) (lf 14966579351) (lf 14966579351)) (node (lf 1630279) (lf 6051252706886319079432) (lf 1630279) (lf 1630279)) (node (lf 108203214755541699262988326) (lf 936859780147445834) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3359079)) (node (node (lf 89464347826474012186542088) (lf 8486529204579442917448) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 42336231399437) (lf 7453160222693544607756) (lf 42336231399437) (lf 42336231399437)) (lf 131407411994831) (lf 1117012562409111563)))) (node (node (node (node (lf 548899) (lf 7527046286976412385308) (lf 548899) (lf 548899)) (node (lf 26941055082509) (lf 1117004865827766348) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707800064226900869260) (lf 7674674273965792755724) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 811059)) (node (node (lf 10805715085) (lf 1116992771199516712) (lf 10805715085) (lf 10805715085)) (node (lf 101716973740197) (lf 1035953266137808996) (lf 101716973740197) (lf 101716973740197)) (node (lf 1761367) (lf 8781478923887937257494) (lf 1761367) (lf 1761367)) (lf 3260687)) (node (node (lf 981886983952629915) (lf 7896161321232462676012) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1564859) (lf 1103492971191943216) (lf 1564859) (lf 1564859)) (node (lf 122610245099727) (lf 891803991590617126) (lf 122610245099727) (lf 122610245099727)) (lf 3211591)) (node (node (lf 55528894341157) (lf 100063075106870) (lf 55528894341157) (lf 55528894341157)) (node (lf 40136939708425) (lf 792708308187611144) (lf 40136939708425) (lf 40136939708425)) (lf 66528037642341) (lf 3391859))) (node (node (node (lf 581639) (lf 954848890426392604) (lf 581639) (lf 581639)) (node (lf 1433647) (lf 9150566961834990714964) (lf 1433647) (lf 1433647)) (node (lf 14027448519) (lf 720657310145576980) (lf 14027448519) (lf 14027448519)) (lf 8121147447)) (node (node (lf 5704687637) (lf 112156629106728) (lf 5704687637) (lf 5704687637)) (node (lf 101717107957911) (lf 1103489669972656136) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287348821) (lf 6789149501329412243482) (lf 53332287348821) (lf 53332287348821)) (lf 3359011)) (node (node (lf 121506572230797) (lf 1116987273641721900) (lf 121506572230797) (lf 121506572230797)) (node (lf 12752191664) (lf 16442523736) (lf 12752191664) (lf 12752191664)) (node (lf 7181475939) (lf 828759094365454384) (lf 7181475939) (lf 7181475939)) (lf 3342673)) (node (node (lf 88859811120685952352403462) (lf 954865383100809274) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57730333745161) (lf 7674755336560062316552) (lf 57730333745161) (lf 57730333745161)) (lf 1630363545429098538) (lf 1116978477548142603))) (node (node (node (lf 81000834017453136398098442) (lf 1035913683719208988) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12819226795) (lf 981902372954128470) (lf 12819226795) (lf 12819226795)) (node (lf 101553901350691461298454544) (lf 828743701202665492) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 16376496348)) (node (node (lf 2214780949) (lf 128649974775848) (lf 2214780949) (lf 2214780949)) (node (lf 66524279136297) (lf 1103469879568367636) (lf 66524279136297) (lf 66524279136297)) (node (lf 8120967257) (lf 87967910264864) (lf 8120967257) (lf 8120967257)) (lf 3440941)) (node (node (lf 6375596059) (lf 954862083492184116) (lf 6375596059) (lf 6375596059)) (node (lf 11953940565911115726917) (lf 6789068426640514777096) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 130307497435301) (lf 882809986475393086) (lf 130307497435301) (lf 130307497435301)) (lf 3162463)) (node (node (lf 57727112241161) (lf 7896161336625625464904) (lf 57727112241161) (lf 57727112241161)) (node (lf 99740291233317385788735498) (lf 7453151215494289850380) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 15906676941) (lf 100062001020939))) (node (node (node (lf 1433759) (lf 819754091852234792) (lf 1433759) (lf 1433759)) (node (lf 11879686289) (lf 119854284406874) (lf 11879686289) (lf 11879686289)) (node (lf 14430150867) (lf 6272631657866327261206) (lf 14430150867) (lf 14430150867)) (lf 3547567)) (node (node (lf 5972959241) (lf 8043600165833586163756) (lf 5972959241) (lf 5972959241)) (node (lf 105015911211163) (lf 1103473179177041956) (lf 105015911211163) (lf 105015911211163)) (node (lf 999920078253801626) (lf 90166933520420) (lf 999920078253801626) (lf 999920078253801626)) (lf 3522871)) (node (node (lf 6509830175) (lf 1116991671688364084) (lf 6509830175) (lf 6509830175)) (node (lf 98531217821732469624815622) (lf 6125057697579801018376) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131407143297191) (lf 130849266532440) (lf 131407143297191) (lf 131407143297191)) (lf 3309929)) (node (node (lf 58827831894059) (lf 9150620998433449492552) (lf 58827831894059) (lf 58827831894059)) (node (lf 1495237412451287052) (lf 6125012663782550487052) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 16040911023) (lf 7516979207)))) (node (node (node (node (lf 1351817) (lf 9150359765465805717532) (lf 1351817) (lf 1351817)) (node (lf 1351106279510409228) (lf 9150621000632472748108) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1695823) (lf 76972793987084) (lf 1695823) (lf 1695823)) (lf 2007251)) (node (node (lf 11879456905) (lf 1035930175722176552) (lf 11879456905) (lf 11879456905)) (node (lf 1098979476296319140) (lf 9150639029324633423974) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 47834326425623) (lf 882787997316579350) (lf 47834326425623) (lf 47834326425623)) (lf 3277079)) (node (node (lf 18143888236565) (lf 954857686519414828) (lf 18143888236565) (lf 18143888236565)) (node (lf 1564847) (lf 134702523285560) (lf 1564847) (lf 1564847)) (node (lf 14967070879) (lf 1071947978162110502) (lf 14967070879) (lf 14967070879)) (lf 3342663)) (node (node (lf 12148121765) (lf 9150611981338590085174) (lf 12148121765) (lf 12148121765)) (node (lf 57730333745223) (lf 7674674271766769500168) (lf 57730333745223) (lf 57730333745223)) (lf 66527500738601) (lf 3252619))) (node (node (node (lf 9740205152083120300038) (lf 9150548916650155622428) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 7449485359) (lf 116555749523540) (lf 7449485359) (lf 7449485359)) (node (lf 14966972619) (lf 6789140490831622602772) (lf 14966972619) (lf 14966972619)) (lf 2039929)) (node (node (lf 117110136348821) (lf 963886874261880872) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015642841255) (lf 134699301928968) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526963769431) (lf 936833391868379162) (lf 66526963769431) (lf 66526963769431)) (lf 3162407)) (node (node (lf 720662262378037388) (lf 9150620983040286703660) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12349472928) (lf 5682227753418909384712) (lf 12349472928) (lf 12349472928)) (node (lf 15772475619) (lf 999895881279586352) (lf 15772475619) (lf 15772475619)) (lf 3473749)) (node (node (lf 15436529831) (lf 9150566947541339553850) (lf 15436529831) (lf 15436529831)) (node (lf 114912455598217) (lf 1071931485487693832) (lf 114912455598217) (lf 114912455598217)) (lf 131407546245291) (lf 6442778635))) (node (node (node (lf 112711552868493) (lf 810742494416699432) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040583343) (lf 1026938369496318038) (lf 16040583343) (lf 16040583343)) (node (lf 114912791199944) (lf 7453367392674450538516) (lf 114912791199944) (lf 114912791199944)) (lf 1818814)) (node (node (lf 2214780937) (lf 1053967664244621352) (lf 2214780937) (lf 2214780937)) (node (lf 8120639541) (lf 1103483073708097556) (lf 8120639541) (lf 8120639541)) (node (lf 1558297154224275530) (lf 747687705076613156) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3178801)) (node (node (lf 10805829787) (lf 963869282746941492) (lf 10805829787) (lf 10805829787)) (node (lf 125908377215173) (lf 5903633718300100444168) (lf 125908377215173) (lf 125908377215173)) (node (lf 9003074083391570215076) (lf 891820485338775620) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3342687)) (node (node (lf 31338833158153) (lf 9150539933640156676168) (lf 31338833158153) (lf 31338833158153)) (node (lf 119860593524939) (lf 666609717644263436) (lf 119860593524939) (lf 119860593524939)) (lf 1957999) (lf 109957605818375))) (node (node (node (lf 1187857) (lf 963869282075574312) (lf 1187857) (lf 1187857)) (node (lf 3959857203) (lf 9150621008329054142554) (lf 3959857203) (lf 3959857203)) (node (lf 48933972254741) (lf 6272640665065582018582) (lf 48933972254741) (lf 48933972254741)) (lf 3227913)) (node (node (lf 10330573028832359645192) (lf 9150404810258172526636) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 104466155389082) (lf 1103496268921569316) (lf 104466155389082) (lf 104466155389082)) (node (lf 14832853197) (lf 792724799788285990) (lf 14832853197) (lf 14832853197)) (lf 3473723)) (node (node (lf 10805829789) (lf 9150503894947532996662) (lf 10805829789) (lf 10805829789)) (node (lf 127007486189767) (lf 738665111585325064) (lf 127007486189767) (lf 127007486189767)) (lf 130857387475110) (lf 3441003)) (node (node (lf 129204361732267) (lf 954875277631717452) (lf 129204361732267) (lf 129204361732267)) (node (lf 114912724082829) (lf 720652912099065868) (lf 114912724082829) (lf 114912724082829)) (lf 7584211025) (lf 125351842578443)))) (node (node (node (node (lf 1613965) (lf 819740900531290140) (lf 1613965) (lf 1613965)) (node (lf 130303739125925) (lf 8412679184486756958292) (lf 130303739125925) (lf 130303739125925)) (node (lf 7449747535) (lf 675621313871790100) (lf 7449747535) (lf 7449747535)) (lf 1728691)) (node (node (lf 14027202705) (lf 954873077803057192) (lf 14027202705) (lf 14027202705)) (node (lf 1098979476296204436) (lf 1103463281693196296) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 122609976631447) (lf 936831192845123606) (lf 122609976631447) (lf 122609976631447)) (lf 3162395)) (node (node (lf 1279039888305635348) (lf 9150548925446248644652) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12819325103) (lf 134703328591940) (lf 12819325103) (lf 12819325103)) (node (lf 53332690018385) (lf 882798991359115306) (lf 53332690018385) (lf 53332690018385)) (lf 3342667)) (node (node (lf 125356406571173) (lf 1116992771199991862) (lf 125356406571173) (lf 125356406571173)) (node (lf 57729796874309) (lf 7305793433487435923464) (lf 57729796874309) (lf 57729796874309)) (lf 62129453998121) (lf 3473785))) (node (node (node (lf 221195) (lf 1035913683048071196) (lf 221195) (lf 221195)) (node (lf 4228243495) (lf 1026937270790029396) (lf 4228243495) (lf 4228243495)) (node (lf 16040845519) (lf 747678908983590932) (lf 16040845519) (lf 16040845519)) (lf 8120901689)) (node (node (lf 5838921751) (lf 1117009263874179112) (lf 5838921751) (lf 5838921751)) (node (lf 855785096552530070) (lf 1103472078054785036) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 8120901719) (lf 6789149504627947126816) (lf 8120901719) (lf 8120901719)) (lf 3309863)) (node (node (lf 990879889489035404) (lf 8412535051706494795828) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1613893) (lf 6493884492663606050824) (lf 1613893) (lf 1613893)) (node (lf 55531981545509) (lf 882806689014251576) (lf 55531981545509) (lf 55531981545509)) (lf 3408215)) (node (node (lf 31338833174565) (lf 9150611983537613340730) (lf 31338833174565) (lf 31338833174565)) (node (lf 110514207752328) (lf 6051198665889813790732) (lf 110514207752328) (lf 110514207752328)) (lf 129207851638955) (lf 94564442800139))) (node (node (node (lf 112711552966797) (lf 918828887084204072) (lf 112711552966797) (lf 112711552966797)) (node (lf 62125695688745) (lf 1117010363385905238) (lf 62125695688745) (lf 62125695688745)) (node (lf 114912791167120) (lf 936830093333495828) (lf 114912791167120) (lf 114912791167120)) (lf 991329)) (node (node (lf 5972877321) (lf 126451354222632) (lf 5972877321) (lf 5972877321)) (node (lf 16711622837) (lf 1103469879702585366) (lf 16711622837) (lf 16711622837)) (node (lf 122610379350219) (lf 765702103586127908) (lf 122610379350219) (lf 122610379350219)) (lf 3375413)) (node (node (lf 10671579287) (lf 1053941275965521972) (lf 10671579287) (lf 10671579287)) (node (lf 14295867589) (lf 675614716802023432) (lf 14295867589) (lf 14295867589)) (node (lf 61029942616103) (lf 107759119564868) (lf 61029942616103) (lf 61029942616103)) (lf 3424613)) (node (node (lf 57728186064937) (lf 9150566955237920948296) (lf 57728186064937) (lf 57728186064937)) (node (lf 128657491869899) (lf 6124994649384040972300) (lf 128657491869899) (lf 128657491869899)) (lf 13503521126143666995278) (lf 116554675683339))) (node (node (node (lf 5435957261) (lf 98963563118632) (lf 5435957261) (lf 5435957261)) (node (lf 12550856883) (lf 125351842578528) (lf 12550856883) (lf 12550856883)) (node (lf 1531270608053633044) (lf 6494019608349008805910) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3195149)) (node (node (lf 85231410240267290920763402) (lf 8412553061706957799468) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34638576148511) (lf 1103483074916057126) (lf 34638576148511) (lf 34638576148511)) (node (lf 14832738461) (lf 7305739406784581795878) (lf 14832738461) (lf 14832738461)) (lf 3244351)) (node (node (lf 2885984291) (lf 9150539923744552026166) (lf 2885984291) (lf 2885984291)) (node (lf 126457663258823) (lf 6789149491433807593480) (lf 126457663258823) (lf 126457663258823)) (lf 57731273498697) (lf 3162479)) (node (node (lf 128654538801323) (lf 963882477960216652) (lf 128654538801323) (lf 128654538801323)) (node (lf 121510062301381) (lf 7674611223571009454092) (lf 121510062301381) (lf 121510062301381)) (lf 7584161841) (lf 1117021358502264843))))) (node (node (node (node (node (lf 286731) (lf 1116978477548240924) (lf 286731) (lf 286731)) (node (lf 26941055131685) (lf 1035940071327137868) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886822541) (lf 792710507210866700) (lf 130305886822541) (lf 130305886822541)) (lf 974931)) (node (node (lf 5436088337) (lf 100062001020968) (lf 5436088337) (lf 5436088337)) (node (lf 11363446580124630417428) (lf 128650377511008) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1098995421161226388) (lf 7674674279463350894614) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3162383)) (node (node (lf 120409073901723) (lf 8043699245025388494892) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325111) (lf 1103483075587145776) (lf 12819325111) (lf 12819325111)) (node (lf 12913153249393756454942) (lf 828753597881057318) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3195205)) (node (node (lf 29140078370853) (lf 981884781841825846) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535120453701) (lf 765686709349597192) (lf 44535120453701) (lf 44535120453701)) (lf 66527500755017) (lf 3408241))) (node (node (node (lf 73735) (lf 9150485866255372320796) (lf 73735) (lf 73735)) (node (lf 1062946280693907596) (lf 981901273442500692) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7449731143) (lf 6051252713483388846100) (lf 7449731143) (lf 7449731143)) (lf 2007221)) (node (node (lf 1220629) (lf 109958679560232) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 1103478674856214536) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 118211594469526) (lf 720660608680460314) (lf 118211594469526) (lf 118211594469526)) (lf 3490077)) (node (node (lf 121506840682651) (lf 1026915279752134700) (lf 121506840682651) (lf 121506840682651)) (node (lf 12819308705) (lf 134703731245130) (lf 12819308705) (lf 12819308705)) (node (lf 6510223393) (lf 936842186887659562) (lf 6510223393) (lf 6510223393)) (lf 3211601)) (node (node (lf 88859811084653856798556166) (lf 9150503897146556252218) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57730333810761) (lf 7674737322161552801800) (lf 57730333810761) (lf 57730333810761)) (lf 1925227) (lf 3416479))) (node (node (node (lf 9887652997286160605194) (lf 1026906484464451612) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 12819243183) (lf 1053958868554301524) (lf 12819243183) (lf 12819243183)) (node (lf 62128917192777) (lf 7305739396888977145876) (lf 62128917192777) (lf 62128917192777)) (lf 2007277)) (node (node (lf 14362787991) (lf 1117012562409111592) (lf 14362787991) (lf 14362787991)) (node (lf 3825655861) (lf 134699570495500) (lf 3825655861) (lf 3825655861)) (node (lf 5973385289) (lf 828750299346173984) (lf 5973385289) (lf 5973385289)) (lf 3244331)) (node (node (lf 6375612447) (lf 900818889037381684) (lf 6375612447) (lf 6375612447)) (node (lf 11953868503918762827842) (lf 5534689829625983565832) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 1603338648727093284) (lf 936849884542795832) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3440987)) (node (node (lf 57727649128487) (lf 1116994970223247418) (lf 57727649128487) (lf 57727649128487)) (node (lf 58829979639883) (lf 7010429357724455305228) (lf 58829979639883) (lf 58829979639883)) (lf 15906726117) (lf 98962489376779))) (node (node (node (lf 1302673) (lf 1053936877918584872) (lf 1302673) (lf 1302673)) (node (lf 11216124826914795094032) (lf 9150621006130030886998) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 6107619411) (lf 720658409657204758) (lf 6107619411) (lf 6107619411)) (lf 3318163)) (node (node (lf 5972860937) (lf 7822230229749414133804) (lf 5972860937) (lf 5972860937)) (node (lf 1414164371814629402) (lf 1103472079396962336) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 120410684874907) (lf 828752498369429540) (lf 120410684874907) (lf 120410684874907)) (lf 3522869)) (node (node (lf 14966841503) (lf 1035926877858742324) (lf 14966841503) (lf 14966841503)) (node (lf 56630687899719) (lf 6789122469836043321352) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407143526599) (lf 111057654448202) (lf 131407143526599) (lf 131407143526599)) (lf 3408231)) (node (node (lf 89464347826477860678565896) (lf 1026930673720262728) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 44535388872717) (lf 7674521151578461880332) (lf 44535388872717) (lf 44535388872717)) (lf 16040943823) (lf 125351037239307)))) (node (node (node (node (lf 9518817198302440800262) (lf 7822194192156302082076) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 1351106279510458404) (lf 8486529206778466173004) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 8707854109071898132620) (lf 828739304229896204) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 679987)) (node (node (lf 11879456909) (lf 900822184887795752) (lf 11879456909) (lf 11879456909)) (node (lf 101716973740181) (lf 9150621013826612281444) (lf 101716973740181) (lf 101716973740181)) (node (lf 52232775721031) (lf 7453367393773962166294) (lf 52232775721031) (lf 52232775721031)) (lf 3293455)) (node (node (lf 119859250954395) (lf 8043735273822407524396) (lf 119859250954395) (lf 119859250954395)) (node (lf 12819292335) (lf 1103496269726875696) (lf 12819292335) (lf 12819292335)) (node (lf 14967070935) (lf 936839987864404006) (lf 14967070935) (lf 14967070935)) (lf 3227975)) (node (node (lf 10773132750418941878306) (lf 1116992771199860790) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 48933703852103) (lf 8781442887394336833544) (lf 48933703852103) (lf 48933703852103)) (lf 62129454227529) (lf 3424627))) (node (node (node (lf 1122313) (lf 9150539909450900865052) (lf 1122313) (lf 1122313)) (node (lf 3288719403) (lf 1026937269984690260) (lf 3288719403) (lf 3288719403)) (node (lf 14966989007) (lf 720657311219318804) (lf 14966989007) (lf 14966989007)) (lf 7986798679)) (node (node (lf 46732801187861) (lf 1026932871938015272) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015777091751) (lf 1103490769484300296) (lf 105015777091751) (lf 105015777091751)) (node (lf 48934106603593) (lf 747682207518474266) (lf 48934106603593) (lf 48934106603593)) (lf 3195173)) (node (node (lf 88521223348365) (lf 1026915280557473836) (lf 88521223348365) (lf 88521223348365)) (node (lf 12752191648) (lf 134706147213400) (lf 12752191648) (lf 12752191648)) (node (lf 7181492323) (lf 828759095439196208) (lf 7181492323) (lf 7181492323)) (lf 3375445)) (node (node (lf 127005875364007) (lf 9150539925943575281722) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912455614661) (lf 936823495189987336) (lf 114912455614661) (lf 114912455614661)) (lf 1630363545428901930) (lf 94560953106443))) (node (node (node (lf 11611021453) (lf 9150620974244193681436) (lf 11611021453) (lf 11611021453)) (node (lf 16040452267) (lf 8412697199984778100822) (lf 16040452267) (lf 16040452267)) (node (lf 101553901350691461164236816) (lf 8191183112428646236180) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 16040845503)) (node (node (lf 1543675913) (lf 7516979240) (lf 1543675913) (lf 1543675913)) (node (lf 8120639543) (lf 1103472078591655956) (lf 8120639543) (lf 8120639543)) (node (lf 8120901705) (lf 6494001601647080685604) (lf 8120901705) (lf 8120901705)) (lf 3457325)) (node (node (lf 4228112407) (lf 8412670159695316156468) (lf 4228112407) (lf 4228112407)) (node (lf 117111747322053) (lf 7674512142180183867400) (lf 117111747322053) (lf 117111747322053)) (node (lf 1099008066820260036) (lf 104460584681534) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3244383)) (node (node (lf 31339370061861) (lf 954873078608461896) (lf 31339370061861) (lf 31339370061861)) (node (lf 120410416455883) (lf 7674512144379207122956) (lf 120410416455883) (lf 120410416455883)) (lf 15906676909) (lf 1116992771199516683))) (node (node (node (lf 1695903) (lf 837768490630152232) (lf 1695903) (lf 1695903)) (node (lf 97318457409680) (lf 1117012562409160794) (lf 97318457409680) (lf 97318457409680)) (node (lf 14698586323) (lf 6493992586751244533782) (lf 14698586323) (lf 14698586323)) (lf 3383707)) (node (node (lf 5973155873) (lf 819749696624312364) (lf 5973155873) (lf 5973155873)) (node (lf 102816351084699) (lf 1103478676735262756) (lf 102816351084699) (lf 102816351084699)) (node (lf 990912328639266970) (lf 1071946878650482724) (lf 990912328639266970) (lf 990912328639266970)) (lf 3359035)) (node (node (lf 2214830097) (lf 837769592691966006) (lf 2214830097) (lf 2214830097)) (node (lf 98531217821735768226848774) (lf 6272631650169745866760) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 130857387704518) (lf 3342697)) (node (node (lf 90067113590792198824411146) (lf 1053952271484534856) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724082885) (lf 693631314334793740) (lf 114912724082885) (lf 114912724082885)) (lf 1076488969238724782) (lf 7516979211)))) (node (node (node (node (lf 1613961) (lf 8412526031313100505116) (lf 1613961) (lf 1613961)) (node (lf 97318390292645) (lf 9150639015030982262860) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465227) (lf 6124994653782087483412) (lf 5436465227) (lf 5436465227)) (lf 2007219)) (node (node (lf 14026940553) (lf 102262098051112) (lf 14026940553) (lf 14026940553)) (node (lf 1098979476296319124) (lf 1117019159479058534) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 52232641372183) (lf 7674755344256643710998) (lf 52232641372183) (lf 52232641372183)) (lf 3293463)) (node (node (lf 18143888236557) (lf 9150539918246993887276) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564831) (lf 134702925938750) (lf 1564831) (lf 1564831)) (node (lf 14967038159) (lf 7453277332776530870314) (lf 14967038159) (lf 14967038159)) (lf 3162443)) (node (node (lf 125906229502117) (lf 8634112154473037873206) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933166964745) (lf 828737104132898824) (lf 48933166964745) (lf 48933166964745)) (lf 57731139051561) (lf 3375481))) (node (node (node (lf 13490069641) (lf 8412697168098940895260) (lf 13490069641) (lf 13490069641)) (node (lf 3154468903) (lf 1117009263874277460) (lf 3154468903) (lf 3154468903)) (node (lf 16040714443) (lf 738671708655091732) (lf 16040714443) (lf 16040714443)) (lf 8121147497)) (node (node (lf 14295670933) (lf 116554675683368) (lf 14295670933) (lf 14295670933)) (node (lf 100617327796375) (lf 1103503963624030216) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288983) (lf 84669375381530) (lf 6510288983) (lf 6510288983)) (lf 3211559)) (node (node (lf 990879889489084564) (lf 9150638997438796218412) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 4765294659) (lf 5903588682303826657288) (lf 4765294659) (lf 4765294659)) (node (lf 128658297356515) (lf 1071953475720249392) (lf 128658297356515) (lf 128658297356515)) (lf 3490133)) (node (node (lf 126456052433063) (lf 1035930175722487866) (lf 126456052433063) (lf 126456052433063)) (node (lf 114362699792580) (lf 5534689831825006821388) (lf 114362699792580) (lf 114362699792580)) (lf 131407411962059) (lf 7516520455))) (node (node (node (lf 11611119757) (lf 819749693805658152) (lf 11611119757) (lf 11611119757)) (node (lf 8781505959783715651750) (lf 1035945568885276758) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 941365585509941392) (lf 7674728321559367811092) (lf 941365585509941392) (lf 941365585509941392)) (lf 15973728446)) (node (node (lf 3825475607) (lf 125351842578472) (lf 3825475607) (lf 3825475607)) (node (lf 8120639529) (lf 1103490770289606676) (lf 8120639529) (lf 8120639529)) (node (lf 1558297154224275482) (lf 8781397866791225835556) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3211569)) (node (node (lf 10805829783) (lf 9150548929844295155764) (lf 10805829783) (lf 10805829783)) (node (lf 14295834821) (lf 6051207670890045292552) (lf 14295834821) (lf 14295834821)) (node (lf 1099008066820014244) (lf 909834882774548548) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3514795)) (node (node (lf 57728185999397) (lf 963880277863219272) (lf 57728185999397) (lf 57728185999397)) (node (lf 128656686547147) (lf 8781316788803793485836) (lf 128656686547147) (lf 128656686547147)) (lf 62129856929895) (lf 1053954470104891403))) (node (node (node (lf 1140957193) (lf 98962489376808) (lf 1140957193) (lf 1140957193)) (node (lf 3959873587) (lf 9150639022727563657306) (lf 3959873587) (lf 3959873587)) (node (lf 1531272257522516036) (lf 6789149499130388987926) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3293449)) (node (node (lf 10330573028833030733832) (lf 7822257251347178405932) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 102816283967642) (lf 134701180977188) (lf 102816283967642) (lf 102816283967642)) (node (lf 14832853149) (lf 792724800862027814) (lf 14832853149) (lf 14832853149)) (lf 3506491)) (node (node (lf 10805813393) (lf 954863183003811894) (lf 10805813393) (lf 10805813393)) (node (lf 127008023060679) (lf 738665112659066888) (lf 127008023060679) (lf 127008023060679)) (lf 1071983720075411622) (lf 3457387)) (node (node (lf 129205167038635) (lf 8412670172889455689804) (lf 129205167038635) (lf 129205167038635)) (node (lf 121509793849541) (lf 738667310608580620) (lf 121509793849541) (lf 121509793849541)) (lf 7584210993) (lf 1117018059967332363)))) (node (node (node (node (lf 1351829) (lf 819740901605031964) (lf 1351829) (lf 1351829)) (node (lf 130304007577741) (lf 8486466160781729382484) (lf 130304007577741) (lf 130304007577741)) (node (lf 5302214727) (lf 675621314945531924) (lf 5302214727) (lf 5302214727)) (lf 134155586912434)) (node (node (lf 1543675923) (lf 109957605818408) (lf 1543675923) (lf 1543675923)) (node (lf 1499191) (lf 1103464381204840456) (lf 1499191) (lf 1499191)) (node (lf 118211661586583) (lf 82470352125974) (lf 118211661586583) (lf 118211661586583)) (lf 3195163)) (node (node (lf 1279039888305635340) (lf 981879283209945132) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12819325087) (lf 1103496271203270726) (lf 12819325087) (lf 12819325087)) (node (lf 6510338129) (lf 891806190613872682) (lf 6510338129) (lf 6510338129)) (lf 3375437)) (node (node (lf 1368103) (lf 900822187572265018) (lf 1368103) (lf 1368103)) (node (lf 44535120437257) (lf 7453367386077380771848) (lf 44535120437257) (lf 44535120437257)) (lf 66527500509225) (lf 3506553))) (node (node (node (lf 352267) (lf 85769423945756) (lf 352267) (lf 352267)) (node (lf 7449468967) (lf 9150611997831264501844) (lf 7449468967) (lf 7449468967)) (node (lf 1712209) (lf 6494019607249497178132) (lf 1712209) (lf 1712209)) (lf 66527500640313)) (node (node (lf 84023517546408279781031942) (lf 117654187327528) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 855785096552431766) (lf 1103478675124649996) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 53332287332425) (lf 747685506053357600) (lf 53332287332425) (lf 53332287332425)) (lf 3326247)) (node (node (lf 1302559) (lf 819754095744565300) (lf 1302559) (lf 1302559)) (node (lf 46734412161093) (lf 7231754255613330292744) (lf 46734412161093) (lf 46734412161093)) (node (lf 57731139018789) (lf 7674737348549831868472) (lf 57731139018789) (lf 57731139018789)) (lf 3424599)) (node (node (lf 22542605918217) (lf 8634112156672061128762) (lf 22542605918217) (lf 22542605918217)) (node (lf 114362699792520) (lf 6124985642184786214924) (lf 114362699792520) (lf 114362699792520)) (lf 1071986469458690250) (lf 1053936877918584843))) (node (node (node (lf 918828892453732493) (lf 954857684640038952) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 62125695672361) (lf 8486529212276024311894) (lf 62125695672361) (lf 62125695672361)) (node (lf 114912656949392) (lf 81370840498196) (lf 114912656949392) (lf 114912656949392)) (lf 925793)) (node (node (lf 5973155863) (lf 1117019159478976552) (lf 5973155863) (lf 5973155863)) (node (lf 136351858475188) (lf 1103472078725873686) (lf 136351858475188) (lf 136351858475188)) (node (lf 122610379350171) (lf 6789194542823244169252) (lf 122610379350171) (lf 122610379350171)) (lf 3391797)) (node (node (lf 12819095707) (lf 98963563479092) (lf 12819095707) (lf 12819095707)) (node (lf 15369609413) (lf 675614717875765256) (lf 15369609413) (lf 15369609413)) (node (lf 57731273252903) (lf 936857580050448454) (lf 57731273252903) (lf 57731273252903)) (lf 3457381)) (node (node (lf 57727649128457) (lf 1026930672914923592) (lf 57727649128457) (lf 57727649128457)) (node (lf 1679437) (lf 6272568601973985820684) (lf 1679437) (lf 1679437)) (lf 110620845065368920025317422) (lf 1117009263874179083))) (node (node (node (lf 2214731785) (lf 1116991671687872552) (lf 2214731785) (lf 2214731785)) (node (lf 102266796671155) (lf 1117018059967332448) (lf 102266796671155) (lf 102266796671155)) (node (lf 1531272257522401300) (lf 765694405930991638) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3244301)) (node (node (lf 85232590831888008332066826) (lf 8633913990591875072044) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11732412989545260630046) (lf 1103496269055787046) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 995415378645057692) (lf 7453313359374526644262) (lf 995415378645057692) (lf 995415378645057692)) (lf 3277119)) (node (node (lf 2886000675) (lf 963870382258569270) (lf 2886000675) (lf 2886000675)) (node (lf 126458200129735) (lf 747672310840082440) (lf 126458200129735) (lf 126458200129735)) (lf 57731273498665) (lf 3260783)) (node (node (lf 1053944579064430763) (lf 9150548943038434689100) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 130306155323589) (lf 765688908372852748) (lf 130306155323589) (lf 130306155323589)) (lf 62129454063665) (lf 136347495825419))))) (node (node (node (node (node (lf 548875) (lf 6641602571436743295004) (lf 548875) (lf 548875)) (node (lf 26941055131661) (lf 1053954470105055308) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854109071898132676) (lf 7231952416195958210572) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 974899)) (node (node (lf 5436219409) (lf 1026920777309929512) (lf 5436219409) (lf 5436219409)) (node (lf 1387137825643986964) (lf 1117021358502264928) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9003002017000365523092) (lf 828744800714293270) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3211535)) (node (node (lf 102265185861787) (lf 918828888426643500) (lf 102265185861787) (lf 102265185861787)) (node (lf 12819325103) (lf 1103489672657010736) (lf 12819325103) (lf 12819325103)) (node (lf 12913153249393488019486) (lf 8781478932684030279718) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3227973)) (node (node (lf 55528357437477) (lf 9150566945342316298294) (lf 55528357437477) (lf 55528357437477)) (node (lf 48933166964805) (lf 6789194527430081380360) (lf 48933166964805) (lf 48933166964805)) (lf 66527500754985) (lf 3482023))) (node (node (node (lf 188423) (lf 9150503880653881835548) (lf 188423) (lf 188423)) (node (lf 1062944631225090188) (lf 8412697198885266473044) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7449862223) (lf 6125039689778361270292) (lf 7449862223) (lf 7449862223)) (lf 8121147495)) (node (node (lf 3557007381) (lf 1117002666804314152) (lf 3557007381) (lf 3557007381)) (node (lf 93696104703966975552176150) (lf 1103483072902791176) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 122060220711062) (lf 720660609754202138) (lf 122060220711062) (lf 122060220711062)) (lf 3522845)) (node (node (lf 86322065875085) (lf 1035922479141093420) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819243169) (lf 134704133898320) (lf 12819243169) (lf 12819243169)) (node (lf 1859683) (lf 936842187961401386) (lf 1859683) (lf 1859683)) (lf 3244369)) (node (node (lf 88859811120682653817520134) (lf 954865382027067450) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933703852041) (lf 891787498916200456) (lf 48933703852041) (lf 48933703852041)) (lf 61030076604459) (lf 3383707))) (node (node (node (lf 9887797112474236461066) (lf 9150611967044938924060) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 16040468655) (lf 9150639019429028773972) (lf 16040468655) (lf 16040468655)) (node (lf 101553310987325458780586000) (lf 7453313349478921994260) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 2007261)) (node (node (lf 117659959279767) (lf 125351037239336) (lf 117659959279767) (lf 117659959279767)) (node (lf 66524279136309) (lf 1103464382010146836) (lf 66524279136309) (lf 66524279136309)) (node (lf 8120901717) (lf 882793493800976416) (lf 8120901717) (lf 8120901717)) (lf 3309867)) (node (node (lf 2080595991) (lf 9150485879449511854132) (lf 2080595991) (lf 2080595991)) (node (lf 11953940561512800755778) (lf 5682263782215928414216) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 130307497681093) (lf 101162049798200) (lf 130307497681093) (lf 130307497681093)) (lf 3473755)) (node (node (lf 31338833174537) (lf 8412634141893413404744) (lf 31338833174537) (lf 31338833174537)) (node (lf 99739700883462732043010058) (lf 7231790286609372577804) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 15906726093) (lf 98963563118603))) (node (node (node (lf 1433745) (lf 94565516541992) (lf 1433745) (lf 1433745)) (node (lf 11216124826914660876304) (lf 9150639020528540401750) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 6107586627) (lf 720658410730946582) (lf 6107586627) (lf 6107586627)) (lf 3326211)) (node (node (lf 5973155861) (lf 810742497369554988) (lf 5973155861) (lf 5973155861)) (node (lf 1414162721943142426) (lf 1103483074513403936) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 999920078253867210) (lf 891802893152731172) (lf 999920078253867210) (lf 999920078253867210)) (lf 3359031)) (node (node (lf 1318945) (lf 1053941276368257076) (lf 1318945) (lf 1318945)) (node (lf 98530627489893313900199942) (lf 720650713075810312) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407143526567) (lf 114356189331536) (lf 131407143526567) (lf 131407143526567)) (lf 3457383)) (node (node (lf 1400875) (lf 9150611991234194735176) (lf 1400875) (lf 1400875)) (node (lf 1495239061920104516) (lf 675616916899020812) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 16040943791) (lf 126450683084811)))) (node (node (node (node (lf 1155209) (lf 774704904257503260) (lf 1155209) (lf 1155209)) (node (lf 1351106279510458380) (lf 9150611993433217990732) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 8707854107422429315212) (lf 882782498684698636) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1666396739890462770)) (node (node (lf 14026940557) (lf 963872580610506792) (lf 14026940557) (lf 14026940557)) (node (lf 99517816152213) (lf 9150639028225121796196) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232775720983) (lf 7674728322658879438870) (lf 52232775720983) (lf 52232775720983)) (lf 3326223)) (node (node (lf 119859250970779) (lf 954857685445673004) (lf 119859250970779) (lf 119859250970779)) (node (lf 12819292319) (lf 134701986283568) (lf 12819292319) (lf 12819292319)) (node (lf 122610245099679) (lf 936839988938145830) (lf 122610245099679) (lf 122610245099679)) (lf 3260743)) (node (node (lf 10773348923201055662114) (lf 8486529194683838267446) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 57729796874311) (lf 7231952413996934955016) (lf 57729796874311) (lf 57729796874311)) (lf 62129454227497) (lf 3506547))) (node (node (node (lf 2751602697) (lf 8043744272225569259548) (lf 2751602697) (lf 2751602697)) (node (lf 3288719399) (lf 1035944469373648980) (lf 3288719399) (lf 3288719399)) (node (lf 16040730831) (lf 6272631656766815633428) (lf 16040730831) (lf 16040730831)) (lf 7986798647)) (node (node (lf 12147990677) (lf 112157702848552) (lf 12147990677) (lf 12147990677)) (node (lf 105015777091735) (lf 1103492968507588616) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426882133) (lf 792718203792261146) (lf 66526426882133) (lf 66526426882133)) (lf 3227941)) (node (node (lf 121506840682645) (lf 9150611975841031946284) (lf 121506840682645) (lf 121506840682645)) (node (lf 12752126112) (lf 134706147213416) (lf 12752126112) (lf 12752126112)) (node (lf 15504023779) (lf 936845486496284720) (lf 15504023779) (lf 15504023779)) (lf 3391829)) (node (node (lf 12215238823) (lf 963872581281824826) (lf 12215238823) (lf 12215238823)) (node (lf 110514274869385) (lf 936823496263729160) (lf 110514274869385) (lf 110514274869385)) (lf 1630361895557480490) (lf 100059182333963))) (node (node (node (lf 95118293082253) (lf 9150638988642703196188) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819226791) (lf 981902374027870294) (lf 12819226791) (lf 12819226791)) (node (lf 114912858317001) (lf 828743702276407316) (lf 114912858317001) (lf 114912858317001)) (lf 1949918)) (node (node (lf 3825393685) (lf 136347495694376) (lf 3825393685) (lf 3825393685)) (node (lf 3825639465) (lf 1103475377126588436) (lf 3825639465) (lf 3825639465)) (node (lf 1794139) (lf 6789149506826970382372) (lf 1794139) (lf 1794139)) (lf 3506477)) (node (node (lf 6375596055) (lf 954862084565925940) (lf 6375596055) (lf 6375596055)) (node (lf 125907840344261) (lf 666607517547266056) (lf 125907840344261) (lf 125907840344261)) (node (lf 1099008066820260004) (lf 7674737355146901635140) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3277151)) (node (node (lf 26940786647049) (lf 8634031099575349706824) (lf 26940786647049) (lf 26940786647049)) (node (lf 129206509478091) (lf 666609716570521612) (lf 129206509478091) (lf 129206509478091)) (lf 15906480301) (lf 918836583665713163))) (node (node (node (lf 1695919) (lf 900818886352863272) (lf 1695919) (lf 1695919)) (node (lf 1466419) (lf 9150612001129799385178) (lf 1466419) (lf 1466419)) (node (lf 14698602707) (lf 738672808166719510) (lf 14698602707) (lf 14698602707)) (lf 3178761)) (node (node (lf 5973155849) (lf 8633895976193365557292) (lf 5973155849) (lf 5973155849)) (node (lf 104466155454634) (lf 1103483074781839396) (lf 104466155454634) (lf 104466155454634)) (node (lf 999919527894007962) (lf 6789167522324991524902) (lf 999919527894007962) (lf 999919527894007962)) (lf 3391803)) (node (node (lf 6509830173) (lf 9150422830154240180278) (lf 6509830173) (lf 6509830173)) (node (lf 98531217821735768159698950) (lf 6493992579054663139336) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 130857387704486) (lf 3359083)) (node (node (lf 90068884478223274941366282) (lf 9150639012831959007304) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121510062301387) (lf 6051252709085342334988) (lf 121510062301387) (lf 121510062301387)) (lf 62129856913489) (lf 136347495694343)))) (node (node (node (node (lf 1220749) (lf 810733702350274588) (lf 1220749) (lf 1220749)) (node (lf 97318390292621) (lf 1117004865827897420) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465223) (lf 6789077440436839301140) (lf 5436465223) (lf 5436465223)) (lf 1859795)) (node (node (lf 11879587985) (lf 1116994970222805032) (lf 11879587985) (lf 11879587985)) (node (lf 9002839869819446395028) (lf 1117021358502314090) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511432038939215151126) (lf 909809595080851478) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3408153)) (node (node (lf 15944730714125) (lf 963864884700430380) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911309471) (lf 1103496271069052996) (lf 105015911309471) (lf 105015911309471)) (node (lf 14967038111) (lf 792726998811541546) (lf 14967038111) (lf 14967038111)) (lf 3195211)) (node (node (lf 15369347237) (lf 9150620988537844842550) (lf 15369347237) (lf 15369347237)) (node (lf 57729259986953) (lf 828737105206640648) (lf 57729259986953) (lf 57729259986953)) (lf 66528037642313) (lf 3408249))) (node (node (node (lf 13422952585) (lf 9150566931048665137180) (lf 13422952585) (lf 13422952585)) (node (lf 4228243499) (lf 8486529211176512684116) (lf 4228243499) (lf 4228243499)) (node (lf 14966972615) (lf 738671709728833556) (lf 14966972615) (lf 14966972615)) (lf 8121032793)) (node (node (lf 116560313417877) (lf 1026937269984591912) (lf 116560313417877) (lf 116560313417877)) (node (lf 105015642742935) (lf 134699302060040) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426882121) (lf 738678305724858400) (lf 66526426882121) (lf 66526426882121)) (lf 3227943)) (node (node (lf 990879889489084556) (lf 1116987273641852972) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 5033730115) (lf 6051162634893771505672) (lf 5033730115) (lf 5033730115)) (node (lf 1876069) (lf 7453367412465659838520) (lf 1876069) (lf 1876069)) (lf 3539285)) (node (node (lf 126456052433063) (lf 102262098362426) (lf 126456052433063) (lf 126456052433063)) (node (lf 936859236700815496) (lf 5682263784414951669772) (lf 936859236700815496) (lf 936859236700815496)) (lf 131407411962027) (lf 7516520459))) (node (node (node (lf 13758603405) (lf 837764092583575592) (lf 13758603405) (lf 13758603405)) (node (lf 1450033) (lf 1053959967663194198) (lf 1450033) (lf 1450033)) (node (lf 941365585509941392) (lf 882786896731209748) (lf 941365585509941392) (lf 941365585509941392)) (lf 15973728446)) (node (node (lf 5972959255) (lf 1117018059967332392) (lf 5972959255) (lf 5972959255)) (node (lf 12416639157) (lf 134700107235348) (lf 12416639157) (lf 12416639157)) (node (lf 1558297154224209946) (lf 7453250307880231714852) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3244337)) (node (node (lf 12819112095) (lf 9150566944242804670516) (lf 12819112095) (lf 12819112095)) (node (lf 15369576645) (lf 6789077433839769534472) (lf 15369576645) (lf 15369576645)) (node (lf 1892455) (lf 936856480538820676) (lf 1892455) (lf 1892455)) (lf 3375461)) (node (node (lf 57727112224777) (lf 8634040106774604464200) (lf 57727112224777) (lf 57727112224777)) (node (lf 1053962173398221003) (lf 5682272791614206427148) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 62129856897071) (lf 112157702848523))) (node (node (node (lf 2214731789) (lf 1026919677798285352) (lf 2214731789) (lf 2214731789)) (node (lf 12282405043) (lf 1117012562409291866) (lf 12282405043) (lf 12282405043)) (node (lf 1531272257522515988) (lf 747680007421476886) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3326217)) (node (node (lf 1269787) (lf 8043618180232095678508) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 134701181108260) (lf 1564735) (lf 1564735)) (node (lf 14832804045) (lf 7010591501604692099110) (lf 14832804045) (lf 14832804045)) (lf 3522875)) (node (node (lf 88521290514576) (lf 8412670160794827784246) (lf 88521290514576) (lf 88521290514576)) (node (lf 127008023109831) (lf 8781388844198808289288) (lf 127008023109831) (lf 127008023109831)) (lf 62129454243941) (lf 3506539)) (node (node (lf 129205167055019) (lf 954875278705459276) (lf 129205167055019) (lf 129205167055019)) (node (lf 130305886871749) (lf 738667311682322444) (lf 130305886871749) (lf 130305886871749)) (lf 62129856716849) (lf 126451354222603)))) (node (node (node (node (lf 1613973) (lf 9150404801462079504412) (lf 1613973) (lf 1613973)) (node (lf 130303739076749) (lf 8634040113371674230868) (lf 130303739076749) (lf 130303739076749)) (node (lf 6375989323) (lf 6051225691885624573972) (lf 6375989323) (lf 6375989323)) (lf 2040053)) (node (node (lf 1812111379) (lf 1026930672914726952) (lf 1812111379) (lf 1812111379)) (node (lf 34638441930791) (lf 1103469878763061256) (lf 34638441930791) (lf 34638441930791)) (node (lf 122609976533143) (lf 999881587628425238) (lf 122609976533143) (lf 122609976533143)) (lf 3277083)) (node (node (lf 1279038238836817932) (lf 8486484153190006341676) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12819292335) (lf 134703462678598) (lf 12819292335) (lf 12819292335)) (node (lf 53332689952801) (lf 7674755355251759988778) (lf 53332689952801) (lf 53332689952801)) (lf 3457357)) (node (node (lf 30239724216359) (lf 9150485882748046737466) (lf 30239724216359) (lf 30239724216359)) (node (lf 57730333745221) (lf 7674728314962298044424) (lf 57730333745221) (lf 57730333745221)) (lf 108807456308923179341512744) (lf 3539321))) (node (node (node (lf 614411) (lf 1116978477548699676) (lf 614411) (lf 614411)) (node (lf 7449600047) (lf 8634112170965712289876) (lf 7449600047) (lf 7449600047)) (node (lf 53331750395977) (lf 765693306419363860) (lf 53331750395977) (lf 53331750395977)) (lf 13872496543862660726840)) (node (node (lf 118209782210711) (lf 1026938369496236072) (lf 118209782210711) (lf 118209782210711)) (node (lf 855784546461073558) (lf 1103492968776024076) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 66526963769429) (lf 792721502327144480) (lf 66526963769429) (lf 66526963769429)) (lf 3408169)) (node (node (lf 2214846491) (lf 9150404814656219037748) (lf 2214846491) (lf 2214846491)) (node (lf 55530505183301) (lf 7453115184498247565320) (lf 55530505183301) (lf 55530505183301)) (node (lf 1603338648727339076) (lf 891813888269008952) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3490135)) (node (node (lf 57727112241189) (lf 1035930176393625658) (lf 57727112241189) (lf 57727112241189)) (node (lf 114362699776136) (lf 6272559594774731063308) (lf 114362699776136) (lf 114362699776136)) (lf 1071986469458690218) (lf 94565516541963))) (node (node (node (lf 253969) (lf 963864884028997672) (lf 253969) (lf 253969)) (node (lf 11215841098488869093392) (lf 9150611998930776129622) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1728595) (lf 693636812966674454) (lf 1728595) (lf 1728595)) (lf 3162371)) (node (node (lf 2214764553) (lf 128650377510952) (lf 2214764553) (lf 2214764553)) (node (lf 1531963) (lf 1103483073842315286) (lf 1531963) (lf 1531963)) (node (lf 122610245066955) (lf 792723700276658212) (lf 122610245066955) (lf 122610245066955)) (lf 3424565)) (node (node (lf 14966579355) (lf 1116991671688233012) (lf 14966579355) (lf 14966579355)) (node (lf 15369674949) (lf 5903651732698609958920) (lf 15369674949) (lf 15369674949)) (node (lf 61029808136231) (lf 936857581124190278) (lf 61029808136231) (lf 61029808136231)) (lf 3506533)) (node (node (lf 57728185999369) (lf 109958679756872) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535388921925) (lf 6493929530858903093260) (lf 44535388921925) (lf 44535388921925)) (lf 13503521126143398363182) (lf 1117010363385823243))) (node (node (node (lf 3288473609) (lf 837769590141796392) (lf 3288473609) (lf 3288473609)) (node (lf 1482805) (lf 1053968763756265568) (lf 1482805) (lf 1482805)) (node (lf 121510330671253) (lf 765694407004733462) (lf 121510330671253) (lf 121510330671253)) (lf 3260685)) (node (node (lf 102815008792731) (lf 837764096207568940) (lf 102815008792731) (lf 102815008792731)) (node (lf 1432179320012849198) (lf 134701315194918) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 1826911) (lf 7674674288259443916838) (lf 1826911) (lf 1826911)) (lf 3350935)) (node (node (lf 87650737709102135901454371) (lf 8486466144289054965814) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1035945575865450695) (lf 747672311913824264) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 66528037642343) (lf 3285391)) (node (node (lf 128655344107691) (lf 981896875395989580) (lf 128655344107691) (lf 128655344107691)) (node (lf 114912724033677) (lf 765688909446594572) (lf 114912724033677) (lf 114912724033677)) (lf 7583965233) (lf 810733698323644444))))) (node (node (node (node (node (lf 286739) (lf 7379472334386467536924) (lf 286739) (lf 286739)) (node (lf 24741897609229) (lf 112157703012428) (lf 24741897609229) (lf 24741897609229)) (node (lf 8117504253868195217548) (lf 7453313345080875483148) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 811091)) (node (node (lf 9731940489) (lf 100063074762792) (lf 9731940489) (lf 9731940489)) (node (lf 1387139475112755220) (lf 136347495825504) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1098999269653250196) (lf 828744801788035094) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3244303)) (node (node (lf 119857371906203) (lf 9150503889449974857772) (lf 119857371906203) (lf 119857371906203)) (node (lf 12819325087) (lf 1103490772168654896) (lf 12819325087) (lf 12819325087)) (node (lf 12913148743045081579550) (lf 882796792335859750) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3162439)) (node (node (lf 55528894308389) (lf 1026920777310273590) (lf 55528894308389) (lf 55528894308389)) (node (lf 57729259987013) (lf 792708307113869320) (lf 57729259987013) (lf 57729259987013)) (lf 57731273269289) (lf 3359091))) (node (node (node (lf 319495) (lf 8412670146501176623132) (lf 319495) (lf 319495)) (node (lf 1062946280693858444) (lf 981901274516242516) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14027448523) (lf 6789122476433113088020) (lf 14027448523) (lf 14027448523)) (lf 8121147479)) (node (node (lf 5704491029) (lf 954875276826345512) (lf 5704491029) (lf 5704491029)) (node (lf 101717107957927) (lf 1103486371437723656) (lf 101717107957927) (lf 101717107957927)) (node (lf 999917328870719638) (lf 6272640667264605274138) (lf 999917328870719638) (lf 999917328870719638)) (lf 3178785)) (node (node (lf 121506572230805) (lf 94565516967980) (lf 121506572230805) (lf 121506572230805)) (node (lf 12416589985) (lf 1103512764549021776) (lf 12416589985) (lf 12416589985)) (node (lf 6913040483) (lf 93465468403754) (lf 6913040483) (lf 6913040483)) (lf 3293521)) (node (node (lf 88859811120685952419553286) (lf 8412670162993851039802) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 57729796874249) (lf 891787499989942280) (lf 57729796874249) (lf 57729796874249)) (lf 1630363545429098570) (lf 85768349646859))) (node (node (node (lf 9887797121270329483274) (lf 8634112140179386712092) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 11745452199) (lf 1117009263874408532) (lf 11745452199) (lf 11745452199)) (node (lf 101553901283135817486237712) (lf 7674674278363839266836) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 1941725)) (node (node (lf 117659959279767) (lf 126450683084840) (lf 117659959279767) (lf 117659959279767)) (node (lf 3825655849) (lf 1103466581033435156) (lf 3825655849) (lf 3825655849)) (node (lf 6510288969) (lf 936836690403262496) (lf 6510288969) (lf 6510288969)) (lf 3375405)) (node (node (lf 4228112411) (lf 9150503893848021368884) (lf 4228112411) (lf 4228112411)) (node (lf 11953940565910847266882) (lf 5903624711100845686792) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 130307497681061) (lf 999900279326097464) (lf 130307497681061) (lf 130307497681061)) (lf 3490139)) (node (node (lf 57728185999399) (lf 9150503904843137646664) (lf 57728185999399) (lf 57728185999399)) (node (lf 99740291179273090748661770) (lf 7305577262904345001996) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 15906726061) (lf 1116991671687872523))) (node (node (node (lf 1695889) (lf 1116987273641295912) (lf 1695889) (lf 1695889)) (node (lf 11879702701) (lf 1117010363386036310) (lf 11879702701) (lf 11879702701)) (node (lf 6107586579) (lf 6125057705276382412822) (lf 6107586579) (lf 6107586579)) (lf 3514795)) (node (node (lf 3825475593) (lf 9150395803058917769260) (lf 3825475593) (lf 3825475593)) (node (lf 105015911276715) (lf 134700912672800) (lf 105015911276715) (lf 105015911276715)) (node (lf 999920078253867162) (lf 936838889426518052) (lf 999920078253867162) (lf 999920078253867162)) (lf 3408183)) (node (node (lf 2214846493) (lf 9150639001836842729524) (lf 2214846493) (lf 2214846493)) (node (lf 98531217785703672605851654) (lf 720650714149552136) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 127008828350631) (lf 122052770775128) (lf 127008828350631) (lf 127008828350631)) (lf 3178857)) (node (node (lf 58827831877675) (lf 1035937872975020104) (lf 58827831877675) (lf 58827831877675)) (node (lf 1495239061920104460) (lf 6051225687487578062860) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 16040911055) (lf 128649974775819)))) (node (node (node (node (lf 1220745) (lf 774704905331245084) (lf 1220745) (lf 1220745)) (node (lf 1351104630041640972) (lf 1035940071998275660) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8707854109071898083468) (lf 936825695286984716) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2007267)) (node (node (lf 10805715081) (lf 102261024309288) (lf 10805715081) (lf 10805715081)) (node (lf 101716973625493) (lf 1117018059967430756) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106488855) (lf 882787996242837526) (lf 48934106488855) (lf 48934106488855)) (lf 3227927)) (node (node (lf 1286173) (lf 8412670155297269645356) (lf 1286173) (lf 1286173)) (node (lf 1564855) (lf 134701986414640) (lf 1564855) (lf 1564855)) (node (lf 14967070927) (lf 91266445148198) (lf 14967070927) (lf 14967070927)) (lf 3293511)) (node (node (lf 10773348927599370608674) (lf 1026920778115612726) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 44535120453641) (lf 7305739390291907379208) (lf 44535120453641) (lf 44535120453641)) (lf 66527500738633) (lf 3539315))) (node (node (node (lf 4899282953) (lf 963856088607408156) (lf 4899282953) (lf 4899282953)) (node (lf 4228259887) (lf 1053958868151566420) (lf 4228259887) (lf 4228259887)) (node (lf 13893198023) (lf 6493992585651732906004) (lf 13893198023) (lf 13893198023)) (lf 7986667575)) (node (node (lf 14295474325) (lf 1117004865827602472) (lf 14295474325) (lf 14295474325)) (node (lf 101717107859607) (lf 1103496267042521096) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973401685) (lf 7674674281662374150170) (lf 5973401685) (lf 5973401685)) (lf 3309861)) (node (node (lf 121506840682637) (lf 8634112148975479734316) (lf 121506840682637) (lf 121506840682637)) (node (lf 104465954111648) (lf 5460866824533992112136) (lf 104465954111648) (lf 104465954111648)) (node (lf 15772459235) (lf 96764003287088) (lf 15772459235) (lf 15772459235)) (lf 3424597)) (node (node (lf 15436464295) (lf 9150548933142830039098) (lf 15436464295) (lf 15436464295)) (node (lf 114912455614601) (lf 74773770731528) (lf 114912455614601) (lf 114912455614601)) (lf 131407546245323) (lf 112155286634507))) (node (node (node (lf 112710479126669) (lf 1116978477548830748) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040452263) (lf 9150566962934502342742) (lf 16040452263) (lf 16040452263)) (node (lf 114912724066449) (lf 8781478922788425629716) (lf 114912724066449) (lf 114912724066449)) (lf 1949886)) (node (node (lf 5972877333) (lf 1035953265466703912) (lf 5972877333) (lf 5972877333)) (node (lf 66524279119913) (lf 1103478675661520916) (lf 66524279119913) (lf 66524279119913)) (node (lf 52232909840411) (lf 747687704002871332) (lf 52232909840411) (lf 52232909840411)) (lf 3522861)) (node (node (lf 6375858207) (lf 9150539922645040398388) (lf 6375858207) (lf 6375858207)) (node (lf 13758963909) (lf 666607518621007880) (lf 13758963909) (lf 13758963909)) (node (lf 1099004218327990436) (lf 891820484265033796) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3318163)) (node (node (lf 57727649128485) (lf 954873079682203720) (lf 57727649128485) (lf 57727649128485)) (node (lf 129207314784459) (lf 8191020978444014092300) (lf 129207314784459) (lf 129207314784459)) (lf 1067481769849749676) (lf 1116994970222805003))) (node (node (node (lf 113261375897744) (lf 954862082686615592) (lf 113261375897744) (lf 113261375897744)) (node (lf 3691421747) (lf 8634112174264247173210) (lf 3691421747) (lf 3691421747)) (node (lf 48933972369477) (lf 738672809240461334) (lf 48933972369477) (lf 48933972369477)) (lf 3211529)) (node (node (lf 10330573028833030750228) (lf 819749697698054188) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 104466155454618) (lf 1103492970386636836) (lf 104466155454618) (lf 104466155454618)) (node (lf 14832853205) (lf 6789194543922755797030) (lf 14832853205) (lf 14832853205)) (lf 3440955)) (node (node (lf 10625756950164884652048) (lf 9150485880549023481910) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 118211393167559) (lf 6789140484234552836104) (lf 118211393167559) (lf 118211393167559)) (lf 127008761233574) (lf 3391851)) (node (node (lf 102816082665643) (lf 1117002666804641864) (lf 102816082665643) (lf 102816082665643)) (node (lf 130306155323595) (lf 6125039685380314759180) (lf 130306155323595) (lf 130306155323595)) (lf 62129856913457) (lf 136347495694347)))) (node (node (node (node (lf 1351821) (lf 9150395794262824747036) (lf 1351821) (lf 1351821)) (node (lf 130304007577771) (lf 963886874932985940) (lf 130304007577771) (lf 130304007577771)) (node (lf 6376005711) (lf 7674521155976508391444) (lf 6376005711) (lf 6376005711)) (lf 1859763)) (node (node (lf 14027071633) (lf 918844280247222312) (lf 14027071633) (lf 14027071633)) (node (lf 1098977826827436180) (lf 1103458883646619656) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 122609976631495) (lf 936831191771381782) (lf 122609976631495) (lf 122609976631495)) (lf 3522841)) (node (node (lf 18143888187405) (lf 963864885774172204) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819325111) (lf 134703328460868) (lf 12819325111) (lf 12819325111)) (node (lf 1004422578034032798) (lf 792726999885283370) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3244363)) (node (node (lf 15369412773) (lf 9150639002936354357302) (lf 15369412773) (lf 15369412773)) (node (lf 48933703852101) (lf 855758701897170952) (lf 48933703852101) (lf 48933703852101)) (lf 66528037642281) (lf 3449251))) (node (node (node (lf 106507) (lf 1026906483659112476) (lf 106507) (lf 106507)) (node (lf 7449468971) (lf 8634103163766457532500) (lf 7449468971) (lf 7449468971)) (node (lf 16040714439) (lf 6789149498030877360148) (lf 16040714439) (lf 16040714439)) (lf 8121032761)) (node (node (lf 3691241495) (lf 116555749425192) (lf 3691241495) (lf 3691241495)) (node (lf 855785096552530086) (lf 1103512759717183496) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 5973401673) (lf 738678306798600224) (lf 5973401673) (lf 5973401673)) (lf 3260711)) (node (node (lf 990878240020267148) (lf 819754094670823476) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5033746499) (lf 6272523563778688778248) (lf 5033746499) (lf 5033746499)) (node (lf 57731139264581) (lf 7674728341350577111096) (lf 57731139264581) (lf 57731139264581)) (lf 3359063)) (node (node (lf 26940786663461) (lf 1116994970223116346) (lf 26940786663461) (lf 26940786663461)) (node (lf 936859236700815496) (lf 5903624713299868942348) (lf 936859236700815496) (lf 936859236700815496)) (lf 131407411765419) (lf 918828887084204043))) (node (node (node (lf 13758734477) (lf 900814488306286632) (lf 13758734477) (lf 13758734477)) (node (lf 26941189365801) (lf 117655261151318) (lf 26941189365801) (lf 26941189365801)) (node (lf 114912791199888) (lf 7674755343157132083220) (lf 114912791199888) (lf 114912791199888)) (lf 991345)) (node (node (lf 3825393673) (lf 1053968763756265512) (lf 3825393673) (lf 3825393673)) (node (lf 16711622839) (lf 134700107366420) (lf 16711622839) (lf 16711622839)) (node (lf 1558295504352788506) (lf 765702102512386084) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3309873)) (node (node (lf 14966595743) (lf 1026919677798645812) (lf 14966595743) (lf 14966595743)) (node (lf 125908377247941) (lf 7674521149379438624776) (lf 125908377247941) (lf 125908377247941)) (node (lf 61029942616135) (lf 936856481612562500) (lf 61029942616135) (lf 61029942616135)) (lf 3391845)) (node (node (lf 31339370061833) (lf 9150548940839411433544) (lf 31339370061833) (lf 31339370061833)) (node (lf 128657491853515) (lf 6051207673089068548108) (lf 128657491853515) (lf 128657491853515)) (lf 61030076833839) (lf 1117004865827602443))) (node (node (node (lf 3288473613) (lf 1035926877187244072) (lf 3288473613) (lf 3288473613)) (node (lf 12550840499) (lf 1035953265466703968) (lf 12550840499) (lf 12550840499)) (node (lf 12544182333624451366932) (lf 747680008495218710) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3178765)) (node (node (lf 50031738724379) (lf 837764095133827116) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638576148527) (lf 1103478676869480486) (lf 34638576148527) (lf 34638576148527)) (node (lf 14832803997) (lf 7231952430489609371686) (lf 14832803997) (lf 14832803997)) (lf 3162431)) (node (node (lf 2617548835) (lf 954863184077553718) (lf 2617548835) (lf 2617548835)) (node (lf 117661570236615) (lf 6494001586253917896712) (lf 117661570236615) (lf 117661570236615)) (lf 66527500755045) (lf 3539307)) (node (node (lf 102266259734699) (lf 9150539935839179931724) (lf 102266259734699) (lf 102266259734699)) (node (lf 130305886871693) (lf 6789149493632830849036) (lf 130305886871693) (lf 130305886871693)) (lf 7584161873) (lf 128650377510923)))) (node (node (node (node (lf 1613989) (lf 837755300114546716) (lf 1613989) (lf 1613989)) (node (lf 792728653582860428) (lf 963886876006727764) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449731147) (lf 6125012668180596998164) (lf 7449731147) (lf 7449731147)) (lf 2007269)) (node (node (lf 1812127763) (lf 1035937872303685672) (lf 1812127763) (lf 1812127763)) (node (lf 34638307581975) (lf 1103472077786349576) (lf 34638307581975) (lf 34638307581975)) (node (lf 122060220809414) (lf 6051252716781923729434) (lf 122060220809414) (lf 122060220809414)) (lf 3375389)) (node (node (lf 1279039888305586188) (lf 981879284283686956) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12819292319) (lf 134703462809670) (lf 12819292319) (lf 12819292319)) (node (lf 6510288977) (lf 909820589123387434) (lf 6510288977) (lf 6510288977)) (lf 3490125)) (node (node (lf 56628540153895) (lf 918836585008037946) (lf 56628540153895) (lf 56628540153895)) (node (lf 48933166948361) (lf 882780299661443080) (lf 48933166948361) (lf 48933166948361)) (lf 108807751456828358694338600) (lf 3187075))) (node (node (node (lf 1155085) (lf 8486529180390187106332) (lf 1155085) (lf 1155085)) (node (lf 11879702699) (lf 1035944470044786772) (lf 11879702699) (lf 11879702699)) (node (lf 62127843418185) (lf 792714904183635988) (lf 62127843418185) (lf 62127843418185)) (lf 2040052)) (node (node (lf 12215107735) (lf 1117010363385823272) (lf 12215107735) (lf 12215107735)) (node (lf 1515577) (lf 1103496267310956556) (lf 1515577) (lf 1515577)) (node (lf 6510288981) (lf 7674674284960909033504) (lf 6510288981) (lf 6510288981)) (lf 3457321)) (node (node (lf 2214846487) (lf 837768494254080052) (lf 2214846487) (lf 2214846487)) (node (lf 55531042054213) (lf 7674476113383164837896) (lf 55531042054213) (lf 55531042054213)) (node (lf 1603338648727339044) (lf 7674755362948341383224) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3359067)) (node (node (lf 31339370061863) (lf 9150620990736868098106) (lf 31339370061863) (lf 31339370061863)) (node (lf 1663051) (lf 6493920523659648335884) (lf 1663051) (lf 1663051)) (lf 1062978719843958954) (lf 1116987273641295879))) (node (node (node (lf 647199) (lf 94564442800168) (lf 647199) (lf 647199)) (node (lf 91882494582086001678942224) (lf 8634112172065223917654) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 5839167571) (lf 6051252714582900473878) (lf 5839167571) (lf 5839167571)) (lf 3187075)) (node (node (lf 5972959253) (lf 1117021358502264872) (lf 5972959253) (lf 5972959253)) (node (lf 34638576050203) (lf 134700241453078) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245066907) (lf 792723701350400036) (lf 122610245066907) (lf 122610245066907)) (lf 3473717)) (node (node (lf 12819095703) (lf 1026919678603984948) (lf 12819095703) (lf 12819095703)) (node (lf 1026937276964864197) (lf 693629115311538184) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 108203214782563847118798886) (lf 108858631192646) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3539301)) (node (node (lf 89464347826477860678582308) (lf 1117002666804510792) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 44535388921869) (lf 7231799293808627335180) (lf 44535388921869) (lf 44535388921869)) (lf 16040943847) (lf 119853210615819))) (node (node (node (lf 5435957257) (lf 900819985864507432) (lf 5435957257) (lf 5435957257)) (node (lf 1387139475112869924) (lf 126451354222688) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1098999269653364932) (lf 6789194535126662774806) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3293453)) (node (node (lf 120407194837147) (lf 9150422824656682041388) (lf 120407194837147) (lf 120407194837147)) (node (lf 1432179319744348190) (lf 134701315325990) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 53332690034775) (lf 828753596807315494) (lf 53332690034775) (lf 53332690034775)) (lf 3547567)) (node (node (lf 1351717) (lf 963870383332311094) (lf 1351717) (lf 1351717)) (node (lf 126458200178887) (lf 8781397851398063046664) (lf 126458200178887) (lf 126458200178887)) (lf 62129454243913) (lf 3309935)) (node (node (lf 128655344124075) (lf 981896876469731404) (lf 128655344124075) (lf 128655344124075)) (node (lf 130306155323533) (lf 7674638245168773726220) (lf 130306155323533) (lf 130306155323533)) (lf 13577312605488242360368) (lf 954848888546983964))))))
set_option maxRecDepth 524288 in
private def p27494 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x192210ec21d0c911e860a486828f3f1b9436c4797845a06dc3c7c07704121e3a3c8ce0106cd1e3e01b8dfa8cff00dc33f478d806e3812232c0270f45116e232845a8f1708b4716465f8052197a0f5c03b03d51e1e03f8e308f0b105c6f74781845e098a1e4c03d0791141e21285068eff08cc6ff477d874a3682018c023006103e601c80f88343009c0d04047806e011a0f6c03b03d903ee01c80fa86d300a41b4436780520d9a021c03700850f1e01e83c686cb00a41b2436d80520db21b5c02906d5069601381a48353009c0d441a3804e068a0d3c027034d02ee01280ba878b00f41e24045806e0112024c03700911de622083e48eb31e5c3c5473b8f2e1cea3a9c7970eb11ab63c886ac8d071e7c34147138f3e1de237fc79f0e251bd637f86f48dc71bfc37146cf8dfe1b3a352c6ff0d491a5e37f86968e8f1d4c3a3473d8ea61cf2399c7530e651c7e3a9871e8d471d4c35147738f0a1dca3b2c7850ec91c763c2871c8eb71e143ad46658f4a19920bec7a502f91db63d2876c8ec31e943b046fd8dfa1e023b5c6fd0ed51d4637e87508e531bf4394474f8e9e1dfa3b4c74f0ed11abe3a786ae8e9b1df43a647038f421c0a355c7a10d5518363c7860c8d531e3430646658f0e18320bec6a902f9002e332800a9c7b009c71e4d8f812e363a2a6c61f0a990a563118294852f188c14b44818c4212022a5c61f0a95154e30f85528a9f187c2a745518c3e1542243c621090d120e310848288ff188423f44858c421212149c62305250a6631182988523188c1484d9f8c46367a730c5c50c91397e1078e5d8dbe1b2e3c286ca9cb717243244e598b9a088272bc22f010209726f0c153017d115604b84548d6b08e4013814705be378418086b50f221be238cc6fd0e311a6633b879f0d3119fe11680771bc2081433f4e55806e01dc10480429ca705747244e5182a60abc05f4e4f82a601ba344c3730945018634480609c9b0264725c42900dd392604c8e47885601ba702ce05008d39162fa84469c871c1c3364e2d804638b2720c6b90ec538fe28d84489c7b08cc6f04e3b8e121c563d087149c7308fc0374e37812a05d271ac08b1c6709040374e3187361112717ce0d0d8538b60e082631b4e3782715c41300460cdc1c783668ce319c43c886d504c538a639084469c070ad42b7468d8d1a01821e4c5a50791362e28e8d8a9bcb008c70146838d0601823d1cde503451e266d382628d731e8c3c4860c8cff010c33f86b89bdf147422446fb8efa1bea330c00b00c237bc33047058f221c12388c6fd0e21389e6eb8e129c0b381403046858d0a018234dc2df00c21a6c07c4d8b80c211246c586829c4b383433d41eb85be07aa711c46309fe134a710c03b03d51bb63d186ec9c3f0aac1964e1d8e521bf434046c58d8a19fe3a7867e9c371b7c35fc7850d7d199e33387329c3309040d647418f461d02345c68b00c11cb63d1872c9c2f09c41404e1584e20b8a709c27104fd3846216806e9bcf057c6f34df784e237da707c7910d6938363c886708d1f0094030868f017537de13f8dbb05c51bae3d286ea8d831b046fb825e8cf31e8433c4e0b9bbe097a6f5c60d1bd61d526ffc03b004e05ec6ff81ed0d6638263d086c09c0f009c6ff4e058d061e7c33b46b1801a003c09b465f8cbe1ac2343c68700c1380e03086830cbf197c33680308e171e443854e018d721d3c3874dff82f6068a6fec8dd03ce224a6fdc0431bf3097433c8df78f421b4a36bc42700dd1a3e34787910d0d198e33186d69beb093415581ac8d3b1df434e4ded9bda1ac26f9c6b10cbe1b4412e4df18f3e1ac2383c79f0e0d1a6e34d8def8f421a12348c6910efa1ada6f6c79f0cd937ae3d287869bd3198c35c476f8f461dba6f3c2ad017d379635c80610cc61a2a6f1c24903f537860bd81a09bbf0184368879f0d05377612681ac9ba3057c05f46e98c420d2c27a847e8cd319a43744dbb9ba21baa320c6210c811e6e27c8dba8ccf199c3cd4ddb809e103a6ecc0f70231375e3ca86db8f461b6a6eac62304ea0a4a6e9c61d05ae1902372c7a50dc937463d286d89b9f118423a42a381720a8a3c5c78b0c193736350872f8f2e1cba39fc73f0f4a1a7a6e5c097066119ae335873f09a137263a387530de5371e3d2873e8c7f187431f4dc589a618343a187970f151cde3d287369b8707e41784dc1850236fe35086dd8f2e1b726dec24b03f136ee0b9804f026936e631784b3017212526dbc60f1af936d612481f68cbb091c0fc446789ea17241ab840488b71184233834300161c043cf865c88a31144033845a9b67117c2394db1849207e26d7c30905dd36b621783d89b5736ac5d5838d174936ae6d08bad07222e8a6d4c25f1b4f1ac43cf86d09b4b10d40b0849d0a2d1bde3cf86f69b47019c03581749b430e8c1c58ba69b3f09dc1484d9d885e0dda6cdc43900dd366630a84a09b2f055c28b4d95811e364e0a981748e931e7c3a44d918c3a19026c7c42b08b136363838d8b8f3e1c826c4c42f07a1361e21483ab06f1361621483af06f1360e21383d09b0317346bfc6111afb13e43244d7b8b6235e612581fa9aef0f042d547578f461d5a6bac3c109ad35ce30a856f1ae315ac6b7c24f0359287e50f8a31095a295a50fc4b1097a287a0dac247036935b627f846309a135ae21f84431411) (q (ReplayFast.packedGroup 6 0x31b45b880d119692d8e3168dea96a311a4251469196a2036c5b140bb83521a4405d4b89836e2e221fcc3f90c913f660e18b6c9faf0c241964fd589e619227e9c0a91c2e1b843998f729fa33da470b4fcf838206ec66d4fcd8b96064c78382909f97172c2a94fc98a5a15ba2dcc5b70b7215aa34cc22d08c9197e32f81a2813b01e40a48115099e39cc34c809c9f8f13cc09c4e6d82ee388611d81a28d3b13dc23f40fb888a39b4392409d813a045407d467d89be043207cc2df040a19f407c80071c4119f634e867d00850c060a7823d060138861158e20824b04940824fc589e20f2c2844fc386ba006c2a845b3886616cc1e9494b9aee1d163b987448e8f030415e46038c4a189c31486030c02196432b894b0eea1d1c53f898914ae3edc18784fd0a161454289864f14d217a42ef84d309a201bc54180f50782281c3cd883b01ee26d47e0c27905dd252e53f898914ae3edc187850b0a2a144c3278a690ba217a42ef806f1506169c2d483c103ca281c795892703ce3c6c4da45378db21b8c332879d0a6e18f2409c813014a02a441348139026029c4a54fbf84e603dc6e24a0b8a5214ac505473f89a61cfc08d4fa780823e9a7dec4690c35398e1dc8e6307793eee294853c9f73180c3028f6c9f6f0c3c3284fb588da139479084a69f6705547974fb1826a00540994faf879e10327d6c52d0a953c2e2948f0b0b4d3eae2e9852b0b4d3ea62e6805904453e9e08f8dcd08f13e96294853f1e133c243af428381460a0a74fce9f00613e8e0538f729f430bd43274f9f8c2e0a42646c62d17c7067c7204bdf991a2f8c1ee8bde991b0f7c1f08c8c8cc30cdc3304f9d84d60cc27cdc3411f331aa47cbc73308e53e562e8864e9f2714fc7c8c75b0dbd3e3e13780a505013e3613782809f1717743a7868a9f13308c0898bb89f0f06147c2c5290a7d3e0e30b82969f030f042d34f7f8b1a14fa7bec52903ce16a27bdc3c109a13de625f8dce9eef0f047bac1e70b550a8e31782a29ee7117c25784749ee314a40f383c10b593dbe23084bf01523db623a8f6b85023da637187349ecf191c09a4ca783ce329a7b2c7730de13d8e0c28f169d87106c7614f618a1613b27afc6230c913d7608a8bf09eb7091c0d74f59812a3c727abc241035d229e45a88a7067a22627aac03b04561a2a7a9c09908ad3d462ae836a9e9f00f420e86829e9b076c0eb8d029e9708e40a786869e9314642824f4782b60ba40824f45812a3d0e0ab806e86fb10dc1be4f41847e084c0fb41d783ae2e240e28cf283af07640df81d716f93cfe2c7858913cd3cf62be85830aee278a6b4c5831ad2343c2ae8d5e9dd711b47754f3b8a52150279cc3df07ba2f1279bcbcd01b22eca38cc5c10b8a0f42005c71900153cd621b864c9e67025c0448bca9e63133c1e24e21840a010c3628e209e5f09240374f2d8136027c5da4f2b84d2173402882229e5308ac0bc820303d93c9e211855706cd3c9603681ae9e4705640634f21885e0de278fc2e91b693c76120826a825b0cac09686489e370c0c13c82ec9e3313e402c813892bf257c78c887b0b1a258278cc5970b1221d24afc96910f216444af4f178a4e14fa78ac45f095211d2789c7610ea93c4623684e68dd311ac3744f0f88d611fa786c08d08ad3c2e29e87530ee13c26371827e9e0f185c2a84f0589de11ac2404f038e5a1d5c29e860708e53c0623584849dff0d5c2424efd86a23bee23484829df3153477bc01f0a953bd623484809de70d5c2a84ef19b76385a777c4f1079e1392776c4f31dd704042734ee9815e1212773c46b09c91fd605882968fcb1fd43f24ee581560472771c16502353b86367820e8d3f1bac34f4edf83e616f276ec27105c91fd632d87f49dab00f401b8ed49db700f401d8ed29db309dc76bc3090ca2193c176824b087217aa76ac44107cd3b4e29485ac9da30c4421985ea9d9f118426b4ecd804e1c3c3858de90d0e000c0d14ecb807a107c3414ec9811201ba763c79b00dd3906720855e97ff01fc039807d17fd3b160ed8ec3866e0e54760c3671c87390c0184ebf82ae025c7234ebd80fa076c1d080309d7714c42dd4eb9848a10b42f545098a123ade23684e49d6b05640824eb38b9a1032758c4df020d3abe121826a9d5b09dc0824eab82b202fa754c07907c6011a73bc5c31ced1b0610181790d813a9e24680ba8ac7158c30d4ea589ea18843244ea389ee1922750c37f076d1a6e01d82350d353a7e6f681a29d3b10a41bc4e9b88d211fa74cc7590e86134274bc46109a13a56122864e9d2709d41484e91886a0dfa747c4170d053a360b080be9d1717142df4e898bc61932743c52f0a953a16183806e9b37058c6cd4e8388d21ba2740c521088939fe24480c09cfb068c00483669cf70a6c0d34e79845a15642f785da9b3709446cd4e778a5e16fa73ac27105c139ce1f180449ce310a41bb4e6f8852114a338c671006136a630e86488b3f08b42ac85ef1b52068a1a3c1a30d661aec38187110ed60d1c1b484ad0b3d38a63418e289cdb38340184e6b886e0de2734c6650db1399e2fa82629ccb0ccc1b34e6388520dfa718c5c7044138be1288e2d886e01ba360c22b0d8207b2702c721088938062e288dc8e7b1cf43544dff8cd218326fdc5c7044537be339866304b9368604b81748f4b38bc01847a3825e) (ReplayFast.packedGroup 6 0x185c17650a58dba1d4c14290a50a81370613780a50586370408e50a58672028c24250a39f260a1a850c26d0501427e277846b003e427600d8484a13728ac486903b11650c1e0fc830705d9242623189089f2f3eec7cb875ca133117c5274ddb89f2376a84bc461123942560548474a1270b0413f4f0386823c0a848c0a3050d423e0f28224a11b02fc2534f6b9ed611ea845c7690e1d41c6838875ca11309bc3168664a10f0d6c2a9508584de09fa841cf6b1ee503ce39a869701e5420605c87350d2e03ba83fc183118941f615f8d90a0f7061c42f50798082083a83bc26f050941d613c830305dd1e7e150879f1f1941ce3ae875f0dc61ccc142860b08f141c6399847aa0df061c78b506d884e0f4a835c3170ca141a653d84a914b936ce1a08db2a0cf10bc1e950658766004c1dd50639b9a3c52830c3d9084e103a4edc4c90996276a774c4f506b23ba26e4cdc905c9417e82e865b0cae28ca82eca310cb2291a82dc06b017d4166227806ea0af11e482ac7330eb9414e25e84c113b941461a68faca09f0564083504d8f2a1b6c39682812097182c23a5049812e1162823c3090ca13ebe3168faea08b12ec23a47cd8a521f326d5c7710dba0a1a3becdab0ef938a60428e28a087054419650419dba40a66dd8e128b5b1d643b885aca00f0d3c207500386b63fde0ca85509f9f213c0558a469f7b1b741404faf8eb21dc27bfc15100dd3d462c18a769e9b09a41134f4b8cae2a0a625cc47184e14746254f49a00e11ea79fc24703fd3c7616d832a9dd712ec25e84a913ad3b8625e84a912a53b162ba8f0881f701fc07d402b80563d32758c41b1d891a6e0a3869a8cff009c33f4ea7811e00d2739c0851ccd36f60138f4a968b105c7a4459f8386167a3c5c07d0f151fde0e28fce8fe3400c7fb47eb89e23eba3f3c6211f791f8e0a68ea68fbf108c7a847d98aee3cfa3eac0791ce507ae11a81ea8f0b020c3c2478181021e02283c14f0a0d1f4e20990288f8b057480b47c389f22d123dec15301811eee0488f1c8f7315d478b47b789e63baa3d8c073008d1ebe13b82ec8cfb057433e47ad82ba3ac23d5c5b51b791dde12381f68eeb0ba4327471f8aba197a2f9c03900763b72106c20d0be51b3621c824b00dd17ce2d5863f0ff516ae32c87ea841b1f0c106865b0b5517c60c4820e8b571eac323803d006e00ec3f385c70b861ee43f18189041e1b1c3668dc70e3e0fa419c83410fb211fc01c803d08ba11ac26b87de841b1eac10685ab1db61eb42e5863f1efd16ae3d587750e3e3b5410685ab0eea1c7c76a87710ea61f8c29487cd0f6116ae2e587b8841b00f401b803b0be216ac3bb87750d9e1c7c820820c8be300dc01d85f10be608322f8c03d006e1b3438f85f107cd1eae01c803d006e00ec3d585c30b9617243e987d50f6e1ebc2d585ad0ba2182432785f3041a1b1c37582e50f891ebe01b803b0eee1b3c106825b0f5d1eae3d587f10f5b196c3f147ab806e00ec3d587ad0faa17143fb87bd1db6062477087768f5b17343ea47ab8f5a1eac2e385cd0fa63b6c29487710ea61f343d747ad806e00ec0c4820f0d921b1c36e876d1db61eb4304827f0cae0afc6c887ba8f5b00ec01b8189041e1b1c3b68edb0d921d4c36e87cd0a7e16243dd8d91057e09fc1378dd30f591eee3fc85c50fad1eae3db85c50f763b6c29487710ea61f343d54f7f8cae1f027b9c0a91ee51f360c38f7e8f8b0c243e647c38f8a1f0a820c5fd07cd1f1632d87c4a07f0c24327503d861e193a81dc57b1ec540e612081b28d7b15ec0c281e11e2e1d5c35e4ec1854e06c20d2cec1034940de29785c30a991c6638c85bca06b09dc177503386660da2817c08d00b5395e1018e569feb10cc12585b70bd5197e760865e9ebb11b4285849e9e23142c7884ca386823cea5f5cbeb1eba328a5a1c0e51685162e2c5902e9c0f162c2bf8595151527a6296856a913f27a42be8597113d27a6452858113d136ae7038daa8efb381c5d6877d175d381e7038ff4a06340bc4f28597113940be2cc859511a9225e1a0833f112d40b6520834114213cf62ba858b0b1227a24f0c9e51e7a2782815c46b09cd40a619a83dd0789409e5a680d71831409625784b3097228ca811c03500ce0dda710c55d1c41408627c8138a03f13d4242501d88c211ca80dc3f30c9140662668516a02f13840834beb822e04445f55015845a1e3a809c11700ea0112808c4f71de9403e30a8484a01b13d42348484a0170824023500982ee0682803c7350dc60a1a802c391073a2e627fbcff71a9e0ea46a84ff7873e3fda801c389072a0e4c6ac500182f611927ffcf910a85381e1c98395071e3592119c2331c0d1aae35586d2974f2e9c1c28ba09ff33fe45d24ffd8bbe193a5d4cba907c22cfa7fdc61f0b9235f27fccb9f070e2eba7fbc3a11abd3fd67fa83a5074e357a7facd5b075235727f9c63d0cca1e4a7f8c52d0a993fbe30a84a297132e245be4fed8c4635f27f5c6db050d3bfe27a8ef496bb11a427a8efe968f0f3c2dd4b458b9a01642074b33866e0f12598cb31168e2cbc0898b4496632cc4599811516b92cc608b811116613fa60c485429d8300247604fe7868a1c0c3374fe58a4e14f27f1c4f11ebd3f8616c8d909fbf172c3244fdd815211ea734ce6904fd2e1e0db81bb170d3c267848f169fb7))) (q (q (ReplayFast.packedGroup 6 0x186477447438612370c823910f0c9d1b263a186c90c7e1cbe7a58a848d9312543108ca30e5e195c3a190d1124e25ec39782d10e5e1d0c85d897b0312195c294849509ee09f431f830905da079485287530d92082c12a90d785b60ca2852c45d1dc22622397c4950c42328c39747b7859a2332397c97b0e8618fc49481890f6e29ac2948a5908c643444c5862f04de1cba734c72b08e93716165888292f725ec32b8743222a256a4bdc7430c7e44544ae47438cb212543108ca30e851d4e3a986dd050e09fc0518609226612123a1d0d112f618fc88a8daf01ea371432d80f514ce388c3a18e690e76265a734c4630a5244ea6e2c93d0e76254a4bdc4950c4225ec651c469061242d4327497ba22a18fc24a87b714e614a4527892109ee25ec0c4830921a20bb44c281e5214a1dc47ca85a892f718fc4aa87b782020bca397c60d0dc609fc16088cc8d530d048388ca2892b354c24a86a90e5e1eae32b8a788e5f1964354c4950c7e354c53d8a3b222a25846e180f5020229b47de90d721cd125624a87b70e5e1aa44a88dc3208e03d427e87ab12f63d2c294865714d2180c4ad898908c209bc6e24a499c3a1112354c4950f6e1cbc31f8a85125229ac7758dc3208e1aa407a84fd12ba25ec269818913161d0c13786dd21d91cbe32c8951092a2924230863f0f56370c82380f509fa134c3a1872f0cb63de44b44a498c7e1edc87b47ab8c4609dc18490470c9e1ebc28990b504961eac32e84970ade17aa511c5130c9925ee18491131e35254631f905e8d5309dc3118dc30612411c07a864f0f5e13f42e890b503ca1174898874509a512566e1810121a2125451186a9217644548908a55122a25444bd8a490a52062413782c508c239a2890c4950d52195c541849514461aa432b911512b6117c25690d1217614a44c4826f058a19947cc85370f2609fc29d863c945f15dc2c888c68d53288c6e18101092a434431f8a8514b23bac4c585290c5e44544ae826f0d521ccc7b94a239b86040424a90d10c7e28bc519890d142e288c4b985292176118c88a894903123b8613782c51cd112568688dc3020203d431f86590cb63b8488a8495228e293c8908980a28f370c08080f5228e29cc8908996a28f117c2948a751c461d0c89dd13b13313b8632c914712f112564a98955127a3b8422f8494a2731d5c3968f85227211d224ac62f017212528a3ca2114524094856510ba2161b628a2d0b300dd450e22f85291f3145067c88f3aa27f415479d466b8cd61d52030c0610e9a140289ec05520414296137913b08ba429289dc26f0c5e1d6289cc0a3226f05fc14b513582fe0a42899c3390a8144c629485a8a25f06247d2512d811e04e234ac6db0d2944ae295862d0ba6157e0cf855ea253193c893c4390ca113a628783cb09d142b605c862f08c6125627f8e23215a1252892c43307b141662269058a2471d142d3512184de0b0c7b75107a20e439a88fc189210944760c2911a925f149c497497592ea02e450c473b88c613fc39d8e22a2370d0480e90550a8536c61a08f969aa718fc88a8db0981b0cec6aa8d5307be30322ffc25b0bfd3db613784611ed9446622f8f989393131c25989c893a7130c25789d2a22f131c4e8511586121ebc889d0bd03f144462e884fd0c99443e07e84390a2d3e862e88fa09adb42b46b6510d88620f52885cdc709a544260568197052d441e3a1872f2039424e13781832125441627e90c4a207006409b4db988c613fc6dc51018cba43fe15582eca1fb0d542a750838152420a6d8d0c31b6143ee21883d29b6336c487d90dfa1be257287dcdb121d7196486e4db19b6243ac87cca6b21ef196c53a50eb8cb242e632b8a689b6342e47fd90eb1b62196c54a905f142a11841e090db1f7b1d0c3978f7981523de26d8cdb1217228cc5048eeb150a262c1e0826f21b61d0c16180a91f7943ae32c8657150636c47fd90eb08c2281c1e090db0e861b744c4892704de0b1413f8183119543d61b983baa1e714b42a750f186e615aa877c3730add43b6161827ea1d343a423950eba172417a874c71d0e61439e23084d29b6341d407e8f1b0cba09e46d88fb7207a1d1c2898499049617ac30f852d0c351ede28587b6a1cb12fc26189dea1c7096c1054eeb94d6118451944ab89563bac2649025144112ae87290e30955439650b8a33096a272a871c4ad0982274a255c9df0956296285cc35d21714386219864ca1bf196c4b450dd8cae256a86dd0d709a1250e26484b912a121b64a185950b2e21b24a1c8790b36250a86cc4b31231435e27e9046a1ab10e46cb50d38972132c4e950d1a0ea36c407e80c0a19f019c28b50b9a18613dc74d90b8a19b0c2478e81211b8542e682390b9208e13dc24283091b8603f40908517065a432e036806704d543266d683d520b6129a863c3090655431617a8650a0c3418420650c38202370a860c23f03f142fe3038f950b4d42e618484692171370e1848dc305e242f6125864ea177189c314897a9b6309e418b8db1057942e630c82ef02ba42de28b84390c9d42d617687ab0c3542ce0b9832c8e8f0c0c13c8746a163060c13f50af8ade15b421b8376a0a31724828473b8e861cec6dc50ad8e761d0a83dc18920f536c632e82ec85e70bcc6d882ee910b0b141678884a15709e43f350a987460e741c88d4ca14f) (ReplayFast.packedGroup 6 0x154a901c4f709094656125919497d3045c0888be8a24f298c2578a408e3f108c38f4fe7866a0f847f38cdb80e600c23fbd1270bd5072e12581fe837f072c3fb81bf1a5606dc68147f78fee073c0de8cee8fef336c0e18ccc8397072c0ec81d3038e332a0e5c1bf0372072c67941d783ae1fda0dfccdf19a206fc6714c29a30e1942612c4f5090d0c2e185864e983f307c5dd4c21979a30840898c28983f307c0898c248abb2f145dd8bc7084605dc19983850ab92e4e4678b9311aa23842ba88daa367235443d818910cd23660c1818512c1233e8d988d911a615f446752018cae221a46cc5770b1223628d9c5850b22165c5444b9397262a3c2c08a8a972715ec2c68a928b27164c5474b59851e0cc2069d1b316b203540698b9296b346cc5aa80eb16b146ce07480e701a232125a9cb5301d246ca5a9cb7101aa2d4a6ebc657101d12d625a86270b360b3c31e8dd7216147fe0688c1aa3fb0eac73851fb866e106c1b351f984e60b8a8fbce390f5e3c6c16d51f582c203126efc2311bbe39ca8f9c9fb017225c28f8c22b04c547be40c8801033e20e28f6c247035947ae217837ea3d309d416a91e780360a4a3b5c5591cda1aec3b5859ca3cb3b341b391e3800a00242324e8187163a028dac5c32369478601280270549477e2bb8560a3bb093c0d951db82be03128ecc0ab1f19475e2778f10920b241c32c8904a3ab185487dc4e721f613aa8e9c64d0a16474621883d0a39f186425051cd81623c128e5c913097e24a28e4c4c9098a24328e3c4f5081d47162b483b8a3870b546ea4e9385aa3a4a1f8c3f11e1945262859148a3833afc214849ea37f054404b86d6a37b05440824e45810a3912723c09302c6391a8ddc24700dd46e620d833706c946de199838508e20d0a8dac52f0b7940ae277902aa367034463651b180fa00c28d7c1871e9546b60c38ec4a3570d442e58fac9dbf14c476f51a982020bba8d3c5b707a5388e07b8e22a34b032c5b3c0c916cd468e13886649e273c4c2b051a1817231da868cedf03e6429a76fc5c71dbd402e1a88faca00715a48a54e73846239ca759c0591d653c3e27990d089d313c42744ef38b9a400a710c5c91de51fae03b900a8f2317143f5440989de3c3a203c4090c8e101a2aec55d0f2238828cfc26904ce01ba8cec309065a09a46e1519b8c9a094432851998bd2193a8cbc0ab1c2d465604b8e10a32737646df8e16a323193c125810705e1463e1e584e49b9b118405384751b9a37628c6d1870c9e1944195918b865246261228f44a30f0c4c188806ea30b10b43265183a04e31245c980cb19094606113822504ce07fa7a6c04d1e9945fe00c801d026145c68b8826a9ff31fc47fc40f980ee03e2284c4f3226613ac284815d00dd45f60a8810ca2f7006c09c517999d22ebc0dd8d0e93e313244f8420b83ce082a86cd0d9125145de371879d0c7934560ae81309803058c1774bf397e63454600820719b92fce5f9820304122fea5f9cbf3040a335a8bac23f03f545ce236861aa2e308fc12285bca2df08fc0fb516d83ce0b828b5c159018145a62978ef89def185c77b5167858e0b3449e516584ee0a4a8b1d075064640d416d5027a04e03840668b58a177056c0864c19949e42ec5324b4da2c630a45a680d11831458e8b08b5901ba318a8b0c0c901962d928afccc5173e037462a515d849207fa4b3c96711cd07b62d281ec9f3311847cc515b849a06ba8accf2121f6127a8abc43506f145566648baf22a7034464d50998e8a4264514515181fe139a5c2c76d0b511fde5c28b6f0fee3332869c4c921a5077e0c181dea29f060c70949679282079c4b34b8f871a0e9c5c74f9f9f3e15328a6c06b06f145262369132970b45245c2514b849e06ba88bc4c50992272a16fcd271a960b7c65950e5a1ca445c5195149839a06dc5bc5147893e450630c82b6939312fc4e44b8599de1fdc5c241d783ae07740ec81c716ed44fe2e38648a277057409a4eb389f23aca899c4f309c925ae138826f12d512ee21e84baa24323340cf8a80a22b070c0ed8b7889770cec25d8d54a21f171c889910f0c3e171c6be51138c3e3f52887c1f30a5e171c2df85bd08660f42742c3051d09443632b8a1ea1ef0134134822293ab10d41dd49cd93aa2732876ca47095e299a50ec59110c9275626184af13a9273650e84b713993ffe7ff827e9d1b128c746849ea1a3040427550cd8312061c43350c98a52169a2bcc5791525430e2c785910b12228a85dc3c113f542963ca863c949b118422f8a4c9dd302e46424d7584de44ba442c3411109354e49a818912d125ee89f901c927337ac3dc4909863603f41774885867e271a3d5c46112111d16230846314411b2618c90bd05d9125624a8d530d9218fc3d58a7a8e871d146ba472f910a0b2c49c46c98cb2125431f8d5309ab196c54744958c7e13543978743092a13dc26a86c904da186431f8ee90cae25ec168848506723d2c0c489269e97450413f4ee98e861354364827721b91d0e364863f09aa09dc4ae8929031209e44c5826d21860c246e190470e86193c07e85131e3a05cc54382c300de3b142f48a8089ab196426a863f1947196c54a497b84f209dc8664753a21a432226ac6590a521b2431f84952186196c1848dc3208e193c07a84fd0ba229d43a985a70e8a13523a9c3c1142a)) (q (ReplayFast.packedGroup 6 0x156c5e8508b977a2ee45df821f0406073c43042ff85fe2f0a800c07f00613cce1938bc086c3023c1b0843b00260ecc01a4f1f810a17ec2244e0b87162f323c4c557178a3f641c38f27211616723bfc3350d17004c5e24671807640022edc3eb20d90bce040814305e5167e0db82030efd11961f58bc4828b05145de82330d761bf42ed85a30b4a2f242708dac828b10d40b182491e5e0ba40478bb7027e2ecc0868eb509b6477c0fb405d80ba15640e182330d761bf423285a30b4a2f240a28dac88cb17bc0e1822d1cf210642128bcb179e11940bd8bbd0492391c3388b2e88cb17bc2ac81c3045a1e240d142f38bde15640e1822d05e600ec01c8003177a2ed42cf81a305d2092410086bb03f61bf42d185da85e708b401384650d16382c0bd874f04022ef42ed8f1f1b6a168c17382f29703156474f8b80828b070c09d805f028a10ec9368f33176e04f40a19276a4db10bc2f78559038608b47978bbd02f608cc2cf86bb1be2080c37e866d1772176c2d1906707d62f1475e926c828b17bc2ac805f027608b45e58e73178e10bc93a9279178605147978bbd04661aec39486fd1c8a176c1ed85a307a549e60a7814724ef2f3c2708bb4a4eb10bc2f78d8907b20f6c2d184471cf21d3c3934145979639cc5e385ef027608b493a8bb5028a05245d98bcf093a030293ac55900be13845e78143176e05cc7a38bbd04661aec37e85dc9d3f000c74f5273807a104c6f25271893a3cda937c14b176612748b5526b97a239ce9358e73039e2ee40ed926d80222cba935c557046217d420a92698da21c4c2ee52678ce600c2932cbcd07222f42931cbd124c306f45a2c01117711dee11e841906ee0de4244849d0aaa2f3c5e6814f0bba2d143a6877aa4bf17b42f78bcb177e090c7264ef19de238528efc04d0271472e8e58b9f071e35528e5c38307122eaa872d0e5222f132c88b51c9935612fc4db4c6383b607346744c6181be035460a46918d222d9466080d718c51a4634880d901da3182635c52723bd2f76635820704062f72635cbd7040a31aa471d1c923952016471880b01522012471c0a5014e238a8a8c4f322a1314e79c8c5298af497c62b83e11795497e1f183dd1791497654284bf148940b68168a8aa4b71054290838b0891496632c88c499a31c8c38a83c6970308ec0e48de496fb12b445e4ad3963a03945694b6f9c3a111a081c10320692da65b48ce31a0606ec5ca4b6996d207240de8b6e96d333340ea8b7883a3074466881dd16d107460e881d316f92dde0ae84db02112db60de81c916e9097612e8b7716da2e025bbc25d039e07540de8b76a4af0e646ad5255812200d277ccef906bd3e062958f80a2470eac2a54ee18c523b827c4c45f095a11d2610c461014e11d25f5cbeb184139761a88e9a999717ac3264c9f8782448c2684c2f840e08146174c238b9a35f260ec6170ad52e1610581e7170a1b1a5f7cf8918392fb65f68c9f022a308a5b6c1c903b6075466546618836198259cd14f1cba082a59bc11517dd2cd659b8b6d166a080c59c4b6d840a081c5b64fd9977214ec5e24b819fb22da25b5c70b06cd2cde59b8b6b04122e0290bc531242d421e2e49086a4a717242a5500f89ea0d5c8078e20a4a33a0c4ee4ff78b960d747fb524f8c3e3f7a175c2eb0c354936285864ca497367c8b2c01b22c9490e32c92418cae262283fcab520fe2c9291bc39b248148d621b8e4e926f196449b522f861e0ca283fc38f163d41ee03f807d1615255e719856c91cb21cc4ab818511c92a9e83d907f12452526304827e81cb48bc07284c509922a9c921861f0c42188c51588b3030e2522553d22f0def038c55a40e581c6037c07280a3246a48dc37b8645249604e237bc6210c3a188c4a7861f147622e40c39243154a2a7c16d8323064e0a6c5538017154608bc311861f0c4218744a78a3b1172061c54f81990402043c3228643026e2a5c11180f500ee079402190410cee1bdc17e524380222bd291ad2432469492e0068a9ca28b467c8a2524983e63c6a923c527248b37ac29e52438c3a188c26280a9014e205a920c01f163148fe0bb923d845a068a380c7070e0148ee30f861d0c4625840558844a47320f40558a32a46f187431184bf0152257291ac61d0c42188c4a780a5105548ce41580a9102d48be917861f0c3a188c054895ea45f187c30e8621245e48cc51d8597147148ce30e86210b2248c62c68a46a45f187c30e8621116a22e42c488b69bbf02146ef42e583ce0b92916c5310b7948ae7db91892079157e316855e83bf386c0ef522982ae411a8c5c309225219448c5864ea44f0bac3d690b4a44b1d8436c518ba316431a911c5312443177c2de521f82c6145a751c6211d4548760c382c104de3e92158c5731bba0ac430d521b89da3ad4253521985ea0b8290bc5df0ad548562ef903ca427172c0c98ff0a423172c2a6520f811e05d28c4c439231148362ef864c99e714543284c0182ba30025c4c5df0ad91aae0cf82730541097612e8b8916e5097612e81c10376337a12eccd1039a33ca0c5c07d045605e410181cd04ba1aac0c551f180fa076c2fd91f082df14740b7520b845e1e3a904c62109de1922335c4610a520d0429e83c10cd5481e00e847e9ef7118c7bd47c58b8e07cc17882ed0c2e1f142df4df3841201dc6f952058b92) (ReplayFast.packedGroup 6 0xe342ad8f1f0e4a1c2c7078e7c8d3310cc34c5147976e06840a1813d179e451c5da4e6583522edc2908bcc9c8710541c18e649c1706a45db841508722f3c93b851d1c211f7e5e38bbb045a01fc208926b17a610cc21c8bc9179e382c3ef927523c91f7e0a1814d176e2ecc0d487df165e390c8dc527d829a053c94e5271806219d439484490a322f323f1c43524e20dfa073c0e717820abc3f152619c1a38fa799c52f0aa11f7e0d08e7e8a0f2cbc0408bbf03420914120823f17a62eec5de8559039208cc35d87110a0e2f1c1ca87df0912030479b4507965e02045df8241177607241228bd30ab208fc5de82330d6e1d3437d8243178601ec180c1a1018202fc244849d05362f3c18085070d6a0b74266926080f701ec5db8081177e2ecc06b8f328c770684038807f179602045df863b17a639340378bc7084e48d419b8bc8a4db171c1135261821a2ed291ac3951e4d478e0d086730cc601bc719824f177e2f4c04081db017546ee0a18f4ea363026431d51478862138428b4ecd8b6e072a1b6d2751d9a478c1b64fb3864a2eda796cf2d17a50a565d982951e6e2cba7c5c1db17a138be7178bd09eab0684796c05d17a12e262988b889cf306840e181c9177e4a0c59743d987b20f4c27884e69b1712743474cd185de07fa2b2c5650c351dae0d080c08877106421d8bc918ae1dac2d2833519a11bf60a18d8a8bbb156411d81c903461aec37e85dc9ca30094013927d1765393e122806f08723eda71fc1c12361384678f8bd08ed701fc21d8bc918ae104c2224713886e068434cc245250518ee1228e1083db08dc0f6448f834208a41189283177d0ec63258bc283431a6459781a1070238fa0d0cbcd07622f2c0d08417179e05845d9815701aa2eda0d0c1a1176e4a1c5d981610e262f3a0d0c3b1179601fc31d8bbb027606840a88155165e2ed45e180390472123c6f2407f80fe020c3b5448f83922f421d8c63b17761a645978bd124c21a6459781a9176e2f341d880d517650ec634c8b2f07622f4431d8bbb02be00445e18bb9047205dc73c81a287631aec3888e5117a21a64597863b17760e041d783b1179a2f1c5e2855b2066122c2478e4f179d39e62aa855b1b0a2f1a728c6991c7e2cba727c161176538fe03180349c5f072411d8b808f1314c42db856c8ef70e9c3c44081810201f43b5cbb703522cba05dc231017518ee31d81611f6e1dea31dc63b0ed522f61d48bd08fc703445d94789882e37923bdc06903591dae34c8b2e8e9f0574328471b864e2eda389c06309fa01ac6144699a51a2edc0a98f368d27124c1b540bb8bde098a02ec06f1e5e08a41268243177a2eec5df803b02f602ec0d1807d0d321aec02e86fd074e39e45e585a524da2f222eec23b08221772347c43706fd0aae3478bc30d262ef40e98b2f055647b20e9d1ed03a618ea347c22f047a1a3a349c22b046e1a3e5df8bd3013210b471941a5872a07242ad81a48cab10c45e7463b97660a560d4928883a7004c1208bd105660abc5e081af00222ee47ec829521e6074c43a8dd305a223522ecd00103ba2f041578e18872302547274361882a0e9c80086750e5219cc3b4866d0e261c1c03f836117a617b42ab8f27088e1674715833307d21c6c3b685d90bba08dc7694361882a0e9c80086750e5201fc21c8bcf0bee38fa1a3c413066a0f1a15dc24f086e17aa0d4c2bb03522f1c0d08bd1179a0d845e58013178a0ccc1a380111fb239445d9848f072218ec0d7914b04822f4c3478bbe8c7706ac8798ebf094a22f21c8cbd1002600447ec81a123da38640d890f321150d1e5e882bb179a2f0431d81a9178e004c0d080111fb2364446a90f32296236c2ab8bd285772f4415d839117a106a65e881a9068e0e460088bb9039e0c9c5df434783522f4415dcbc103a62d120d4cbd10342023c0d48bcf02ae10d4037824f17a638cc5df85ef23762ef40088bb9043e080c43241a98352400c0d041a989fa06840d48654853b0a7c71e86bb0e22123c81941a197762f4404781a117a6004401a8bb90702004c0de8fd90ed62f342f6855d075e2f2a0d0cbbb17a2023c14e8bbf03860aec5e381a1177a00d400883af1772087c5e582030bf6219215dcbd103862f340098bc506660e442ad822d00222ee47ec8177068d0a761228bbb011e0a741938325057648d4349429d979a2f441938d91064a2f045e1829d038e18ec44446938576054c8c4914701811a3e2f78788835309340d682b5176637d45e080db1799068621b808f1f66092c5e1806f1c9e08e40ab815117662f3c14f8f2d03521a4c6f48b4502ee06840de8bd083531f8c5e640bb8ab615645e38e2f17a5001e1238bbd007609045df824f17a600941148085083217d47c5400397a617d420c80850aaa08a4036848906e61dec5d98025029600045dd8247177a3d543a785dc8003052c012829f00021a1c3478e0f000e06a2000c001000602ea714c5f51c514a7e09f8141253b2ecc15a8bc2a5370ad40634ded9bda00c294cc0d1176d4a5e0689295817e2eca155c2b505562ecc06b8bc0a5270e545e85291893a2f3a6c5c4171b154a3e597928d81d22f322b3c5670c354a2e0479289976e4a1e06a8bcca50b15645e85283812201ba0d3cded034d4a060ee8bd0a4ff03b45e6527d856a2eea93dc161018149de1c1868aa4eb)))) (q (q (q (ReplayFast.packedGroup 6 0xa7411b80bf00f50a7609e8b2f066e48d438686fb007a0e5414d927d1bca01ec15a82fe80ff01fc11b4263882210d45e7813d165e09040d08e4d17960e9c2f6807f24e1074e0e98144847749fc5e04237827a2cbc7618bc9084e0d845e541d3827e2f4c09e8b2f034208ec0a48e3900de2ef4283824304662f0c35b86fb0e9a074c5e384230351074e09e8b2f034b0c0479b4149847604f459781a100da10440d281a9178e393421a842f17962f3c5e485ed074e49cc2ee8149029e05ec5da8bc3177a0ba47a08177177106a61ca865e834b04f459781a100f618ec3878de91cf602fa09fc1a1048a04fc03741459eae2eea09fc1a123622f2c09e8b2f08662f2421b8bc71c561c4433a870f1bd21c2c01e8439179e10441d3807f027e2eec01885d925022ecc5e08327253104fe09e8b2f034236f40d28bc305364a5c7d9413d846e155409f813d028a2efa09ec13f046e15540e98bc7027a2f4c5e881a103522f2c216801300de2f14127824b04a20e1c1998bbb177a2f0c0e18233179a1aec14e8711176639fc1b441a9827e08dc2aa81d3178e04f45e98bd1034210541c685fb05f6093c03784331c162f24392833716d504fe5e88091177e0bcc11b826317762f440488bbf01262f2c2fd81d3178e0e3420a855503522edc0d0813f1766399478f87250e4e1c2c331836b0f02122494d8bc2827f2f440488bbf01262f2c0e98bc7071a105411b8555027e3c7c392870b1c861a2a09fc237027a2f4c0498bcb01222efc038855503a62f1c5e881a9176e14745e7813f045e0ec209fc13f071a105401483c90e0e1a0c0028366879317ec1c687670cb21682131c1d3178e0f245e8423783a62f1c5e882371776098c1e4c06500ce02440498e79177e2f2c7328e7c84c7074c5e38bd1046e2eec2ad813d17a606a45db81a104c60bec5df91b1048a1a645e5806f179210541c68439066e2f3c1b38d8d0f090bee5dd81d3027a2f4c5e881a103860bec037842d0fbe2f2a17dcbd10386074c5e3855b027a2f4c0d48bb7049609445de8bc30466369c3c0426383a62f1c5e882371776156c09e8bd3034205145df85fb03862f2c216801300de2f141258251070e2ef45e18233179a1aec14e8711176639fc819414583a62f1c09e8bd317a206a45db81a12362091434c8bcb00de2f2403f8415071a10e419b8bcf06ce14743858725028a111211bc13d22962f4a0e9c23717a204f45e98713177e074c0498bcb0bf601940d78bbb045a070c17d87270cc6098a17dc23717a204f45e98713177e074c0498bcb0bf610dc0d48bb706f21a3c1c0928b0f0a097e9488bb2846f2f4409e8bd30e262efc2aa8569177608b40e182370daa383c0d18177168908de09e8bd30e262efc5e885691776070c11681d301262f2c2fd826283a704f45e98713177e10dc5e881a9176e06840378229049e092c1288bbb177a2f0c0e1817b03a615540d18e0f0daa395c5a241d383522edc09e8bd304a22f0c0a0824b177a00ec3898bbf17a2093c5dd81c3004e08a40408d85179617ec3c086d50da2383c3418e3d082e0a7c5e78d8b176504f65a28bd1027a15645dd855503a601940d741d397a204f42aa8557178e36145e585ed083201fc2ac8bbb1eb62ef411b81a9176e06840e98381075a2f145e68521089210ec393842f0cc638cc5df81cf03db080c12f41d39e4a0de209ecbd1027a004c5e681d3177600445dc81bd0ab9074e0e987e5027a2f1c2118bd100262f141c3833306ce1c4401481a9176e3d6c5de823703624a7c34680811eae2efa0e9c0110ba204f42b88bc708462f440098bc5070e0ccc1b3870b005206a45db8bb921e607b40e991ed177e02042f781cf0f6a4a7c118868683db2f4417d8bcb00263f645dc813d178e108c5e2838706660d9c3848e09012606845de908b02f238cc1208427179209ac10081ec85f72f3417d87e5027a2f1c5e8838d0bda01fc211802903522edc92d87250e521c2c1b3836b066e12242458bc9179e451c218848f0d190bee09e8bc717a239cc5df8091071a17b403f84230ba206a45db81a10ae238cc5e6925b0e4a1c2c1b3836b066e122c32a8bc8827b2f4409e8429085e2f2c5e482fb06e200440098bc5080e3ce48798fd90732271217dc13d17a210a45e585ed03522edc21a8bcf0a3a29fa0a2c0131e7104f65e8813d028a2efc179c1cf1689051609e81a1012238cc9318bba827b068409e8bbb028a2efc0488e32828b04f45dd81a9176e05145e782f3178605041e48bcb08320bea1e4c093075e00d217dcbd10bde2f2c3da87b31bbd0bce5e885ef03522edc1268e47035a2f2c94f8e5108320bca0a2cbd10bde123c0d48bb7034210940a181451786093403781ad012639445e582f38f6a377a0a2c42524d21e0209ecbd103522edc09e8bcf028a2f0c1798bbf0bde0f243c042f3827a2f3c0d48bb70286109424781a1012238e45de867100fe2f2c1d78458828b10945e881a9176e06841798bbf04864a0a09ecbd1091e06a45db81a105f6017c0a0813d17862ed492f814485f72f4424782fb177e17bc13183c98daa383c7368b4485f7123c0d080911c724a0c5de824304662f0c35b86fb0e9a0bec14f830117650bee11986b70df61acc38a81a10d6a0bec5da82dd021a13342708bc9083e1dfc1e442638102098a73ec22d082a) (ReplayFast.packedGroup 6 0x2db45bf81d519a50d9e1a091ae86c33e0c2a74301868214f217fc359203d0bee29690fc85e714c42b981ad23da01b438c42aba3d23a4a14ec1e505c10a560c38fa484cb0dcc7e442638b9a089a12fc27505aa0ca41958f59056d094e32e82bc848f091c05380a91029091e41480a5129908ee49a89290882241a070d02501c213142648a16846f10c47a140b7816e300c5fa820317f908ce42780a512d103ae0758c6081c3409452c9025097e2882066c0cd182e320c0708b56819b03345a580d7188d033606680cb172105460a8920e83db09e408640dba306036c0f68c1501c62d520f6c0d9019e2d220eec2310f1d074e8e5839b1749034e0698690835702ac7e8847a83530d2c61241a58b9615420d1c4ad1b6506862e381f30b7d053e0c8814981660a5a0a2c5d30a562e1206dd02701b603b45a1413d882e053c34140bb822e482a05bc0b71a2e081c66f40b78412081466c408181063a3a03dc9e10fb23cf44f7405f879a171475d400984ee0a5a003d26d1e7d000600082948007147428240018002000c04a8bb7027a4a3a001cbcd027a2cbc45e876b000e2f1c24e8bcf179a04f45978bbf00062eec930872500122f2c20b85191c2100265e6813d165e000404b80e9176d001e5df8003177608b409e8b2f03821dac24480070cda1c1c6f8926524ea068c0048368800f04f45978bbf00062eec0e0800100e22f341c98030800704f459781a1017e0abc11d40018342017c5e38003000210d45e7814d17660304001805f178e000421a8bcf029a02ec5d94001800600045e58007177601ec09e8b2f034202045d9814b029a2f0c5e78f2f1b362ef45e985f5016e1e2a040c76b01022f0c001814500be2f1c09e8b2f00f6001c5dd81c1034202ec5d9814d179e366c79640bb80022f2c0a2805f178e001c5dd807b027a2cbc24e8bcd179e0e9428c92610e4a3842040c00300be2f1c0a5814f04bd000e0a48bbd00022f2c0a2805f178e01ec0038bbb045a04f459781c10102008c0d080bb0d0e00f45e4842f1e5e01bc5e1824b17a606942aa80031d3e0e046ce41a5800e2eec94287e4817705245de80011796017c5e3807b034202ec0d283791e5e01bc1bb8bc30496000a0d2c13d165e008c03d8081000e2eec116805f178e10bc5e481c1086a2f3c7a786d100022f2c21b8e6717a505260008bcb028a017c5e3807b000e2eec116813d165e07040408023007619c43438555017639ac6ef8bd2817704f4597807b000e2eec1c0926080bb0e6c8004001828a017c5e3807b000e2eec116813d165e07040408023034210a40008bd100de092c5de803b00ba1a1c3388e0d0aaa3af46c38bc480bb000402f8bc70852068403782511786053c0a38bcf24de2ed2000cbd1029200045e48bd300be2f1c214814500f6001c5dd822d027a2cbc0e080810046068402e81a51d961b4405d41a59786053c0a08bcf1b1e2eda0a4cbd300f6001c5dd813d165e0704040838124c22f4436a80ba80032f4c0a2805f178e01ec0038bbb045a04f459781c1010205245e1800123d63c841c08bd11e6e2e0424e814f179d000600381a100be2f1c36b807b04aa2f4c0a48253178605145dd813d165e02042aa8001070238bc93c87891b590006003805f178e01ec5e98149178605145dd822d027a2cbc0e080811b3a12240008bb3093a2f345e7814f17a20ea45c0414980be2f1c2148145027a2cbc03d8007177607047aa4145827a2cbc79b805f178e04f4597807b000e2eec0e081a1017e030414d849d179a2f3c20b8425083a2f2c5e98bc917a21b5c1d4824b177a052471e405f8342069402f8144816f0a6c0d080b72529069609e8b2f00f602040038bbb045a070493a81a917a1051614a8e7f034a106c2108bc9028a2f3a0d2c07b000e2eec116813d165e0704040836c828b05145e5842b027a2cbc0d086d7034a0e041c4846508a5069603d8007177608b409e8b2f0382020438f8bd317a2092c2ad8bbd046605266f8866d1c7d051603d8007177608b409e8b2f038202041c7841524ea197a063c4db020d001e0038145049e2f4c03d8149179617d409e8b2f17a2076c1d388a2800f05141278bd300f605245e58247177a00ec1268bc30452020409e8b2f034206949358bc717a2074c5e787e30aaa0dcc0d580c71766052c00341d3827a2cbc0a7877a834b04f45978f8b00f506366f78030829305141238bbd049e2f4c03d8081027a2cbc5e881db0bde05245dc86c1027e168c2d286d5179238342ed8ebd178905265e8807b027a2cbc0a2806d23c63af400f8bc4828b01ec09e8b2f028a2f1c7c58148828b05145e581a11c95052609e8b2f252605145e58bd100f6020409e8b2f034201bc2168bd324ce198c05d4145834201bc0d7813d165e2f441d3807b0bf6076c0a28bc706e2228a0a2c555027a2cbc03d85fb03b602047398bd3086617845e48e2b0e1e198c8f88265177a080432e413f845607b203dcbbf00f62f42073c38f200101fe0dd817720020634357867280f701ec2aa814500f606842ac855b17a62f1c1228e2c80f704f4597807b039207745dd8bc11c32039c38d407b827e2f4c09e8b2f0342074c03d8bbb0ae2052471c806f177a090c1198bc30d6e1bec3a681a480f704fc5e9813d165e0684719841104c62f1c03f8bcb084e10ac1558bc9179e)) (q (ReplayFast.packedGroup 6 0x1564189918d233e1c6a6f9c0a31cd137be22f8f968cd70f041a0866b22223c2a6f4c5df0d6a15b26f2c63f1bca31844f74de58cb6195c4ef4b63860209cc5b14ddf8a62177c2e04dd58b62193a0d0c1f3214e06826dec35d1f8612126d9c019002e19524f2c1891d8922164e8888513c936b62ef8ede9b4f13c47304b4b8bca193a441c8831695366628584a08c13194432682f50ba20b8430485a89b1b45f409c46c585d204220f5c20702f2010c36281ea96770264719453d8a7a2cea6c3c2c70d5536160c985cb1f3d360e0c982269afb117c31d4c9199220a5a3fac0b10fea18649014d5b8172123a6a6c0b10fea186424042f7836e2a820cec273033a0bdc1504d1781a2032454c4c13814e304a688c5272231337e020821099a70c3c15e4cad8c3e170c3244c9d8162480a64ac4ef1e012cd659a8bf301b2141a23bc45f08ed324e6ff82a4992318642424c8b8b963a8a63cc05904c531ae058920318d318641494b7b839a2dea632c01d22051d1e75a8f2302b21d1a630c65913b930be3238c149857195c4654c1d8cae306e32c88ca982f185c2b78d6f183930562dd85bf1807092c0fb4bef8cb6213a5f6c65b13852a9e27b848691cb029c7c44007800e087a08bcaa711c904465f78bed022e04445f34bfd9816045c66149e38d9e082a2c9c593218640c44f1859b11a5164e5fe89ef0b2623825fec58b206216344524be5826212540864387870e495a380cd591abe0e0c6b2433387c60e0c1998e430e020d125f0c4e117bd137626e91d097bf07b4176810c977b14745de4bdd8cb229e2211ccbd1806044c656436b88460daa2d2c5a510292f6e4578a150b1a28325e9c41307be111470e804697a301e40418bf0979f3e143ad8799179b180c31e4bcb992232645f28c5d1836327404e8c94891f2f7c2478be107c6324a5e4c4fb0c9112b625684bd11752f1e01d803d1a3d112620c85f508912f1600d801d0aa12f0e50f90ec978307cc6fd4bbf8866469a3d0c0390f412ef62098083237638125ddc06300d611625dcce270c792ede18482ec976b49ec15e4b2f965e3662013c025004e31da5d9c85f0cb621925d2c46d09412e8e05b8b9b90be19644334b99883238a25c2cc2f00012e0649889350aea24b2066c0cd1baa02fc0af815306552dfe32791890ca10336066829896e736d419440cd802203325b5cb6b02612db6098813909e642ea5b5cfc70fb12da604c84589107122486984b313bd22064418889097a22025abc8291c7646e20f1ce1b03c5285e2e58355142d2d561a0907106012d2e86989d7098e29625a4c6170ad9169e23180f70b4d2d1e0c3858d0af12d160b684bf1b992d0e8bb8e169667177c75d415582aa33ca597d1571fdd2a2607b8707a32e36fc3834a17832a154a4f8c3df08261e324f0cfd11b9d274e03a878c929f48cc05380a5129d272e61591a518c90a561388294939313144f849c5950e12fc52349658552128a49fc9a9103e02ac49f49599d6a128211ac239046a33b24a6cf69050925262858f110ca2056c08248bd88da142c92691d70fc63ad42538fb50bbe419a455c5131e69229e32c865714ad13ae2ab84ea8e87196c50a46b58a621ad2349c65f0e8510862108692913b189463548978832391207cc14701f100ae0e0802a9053106c599481587ba0d1a3bfc3a70efd1bee04c86fa8fcb17347f142bb8ad20aea1f8c42707e11f8e2778ee68fbf170c74347d982b204323dac1c120290c6618c91908a1311b428447b3862242f2015c25500551e3e03e8eb08f17033c8b041d983b244523c4cd9d1ce2102a3c0c0b5003a1022360c1f70d8201b42b683788eff0754800477b849616dc0fc476b8a061a9e3a486a683a7074c8e5839307160e145ce41d383a61dac1cf839717451dae6a683a51731074e0e98d4e8ecf09340d9474d8a4e07142ba905506011d0e61184948e4f186482384df1b5d1c7e4ac865b12c91c6e0b983308d5718b435547138d960842388c37f077505a60b4878c8e1f09b435c470d8b9a19222afc5270abd1c261a0845f014e3e9a0e9c1d31ab51c1e05581188df710b422c46d1836e37ca15bc2b7017d1b060fe81f70a6201b41bc46bb8d6e01bc2888c288d6f143c744450d8a1a454235ac5df1d7617042e387768d5f14c40ff46999392274c4e584b7142d1a5627a847e8a0f141c5ee8bda8d23067c05c82a481df02e4077468b8b0244aa343c3091ff919c613882848cc332e463980d116f1169e1e087430b4d097e187825e8ab31564328465f8b8a35f232ac5c31e650a7632785bd05ea0a7231dc2730d711776285846d1ddd17660c487570db6252429f41c5895236ca0dcc1c5037116861a0857984e23ffa2b8c5e70c9915761a692048ab715dc784455986560ca48c4864e8aaf0414085815d09c914f65ce83df1735123e5ef8c8a88cb119424788aa8a0f00fc5ee8c69041231e2247c8a708ca0cec44e4465912e229a229c08900b510ee6c48d83076910be20e8f30884b006c00b8136883f00f433043c98b523d9417043b19d0e4182077c0a5058603bc34a8f8c86db061c2c890a283a3191c1ae81c79e0e0a5a0e2cb69038e074203dc07b1c0e07142c7858315110716703836d151d06e65b481d1038a06e45b943898b8a2d1a1b6c5351c0e15e21b4c3691a2233ac0dd8bb086d3) (ReplayFast.packedGroup 6 0xf042d6497d8c4a25f2635c35318d53ffe1b98fd988d23a327e8c2d1059621a2286c50d08da42327dac6191d193d0e05682989e73479c1484ef7897226b2771c6070a81206632c88189a770dc428b4cd3865a03d47714a77a05e29da2d6c2730b5925f6313862912f929f632c8a7c9073196441c4bb58b96014c1134b8fa15e0dde1bb806d035927ae27b81971a99182616d918a8b37079c07b90408b2b1734752458382ba041a2a5cb8f17220e5469d45478b923f8a105c17f092a26244938a83136a42140f386df0db21b2c3b986eb041639d4304825505ea4664327832d2166179c7a144b1816a000218ecf19063a12c42e187df06a2152a258cf1919a60c7479c84b1061e160c1a885950a8e166c30c8fd88b2b160c1a88ef71fa213d400886511ffe2ed2258cf1919a60c7479c830f201641442c1835113d6427c30c84b08b070d44879830f0b29152e2a585829e733c6418e85830a963ce42a486470036121a2a5c52d06ba152a79ccf19063a3fbc2c14eb78a2e3eda691d16b03da0af268cd1b51cee178c1e8431d85560c72258c52d0a92194432785e70a2e018c0b08457057a400c79c431d861e0c742588d189a372ed47db4d198b06334c445c01f0022398a258c31d19a612c478c852d0aaa005c0ca801f00221f7c92986510c9e46642f381f91e36222c1de8f531d7e0cb2445cf190fbe334c29a845106ee222c68c8bfb1a460ccc68d486d802e45ea18ec30f0639166e7338dfd00d2030218ecf19063a160c66983550b2b157481b854f0aa6185430b86471cce19446fe806900da45ac87d8516863b3c6417d8f190a5a484481b886d0b360c742ca48998a5a42ba2cdcf1910da14b49089037233216560fc8f190a5a484481b8f1b111643cc66986310956004c00e8c3d1706335c0ea80a90b36165444c4e1f82c20af2669cf1913360d546694dfd8c9e399c12782bc99a737f44cd8f190fbe0c3c7db864f1cce093c6698e1f057a127400883b89c3f185c929801113ce0ef2669c30f0c9e1f7c733824f1f6e153c902861713ce334c24e83b29bfb266c78c89e98a5a41441b989e91f92179c1aa8e1f1e71240628584ef1f6916ce48085b3249927ae2968fd921e5273e8a284fa8b3722dc2cd89ce9337195c32c89dd0b36232a480c50b1d6d228626284c91461222e48085950b2e215c45081e711152406432859b13d6266c0f3890090cb37f44324d838b96360a75ec54f0aa6185475e457d983615f432c88c6a02b02cc1b04fff9ffe06ba800c06900c609aa7ffc06d1d42279e032806d08ad160e2c18631113e228c2c289e68963287c2cb84ad895a12c279ccf390a9d3fbe1ae90f29fb3152c323909c9c3f115c04b8f531c3e372e7a98dcb08ad3f462a5861521393ece7ad914b0b793e9e21b90649f3f196440045838cb2160a7a8c6171ea13e5e00880130aa53d4677b854c8b07166c2c188c694ef006400683bc9437131425c8a1a94b7163c7a84a3594b629dc78a8a349f1711a42534f83a05610c47ac40ff82e213cc07f8fb08a1b11b42864f6982e20caa7acc46b09de13aa7aac659022d094e13c8303092a094a7a7c2790606094e83a8f1b209e094a7a0c62108d6186a79ec353077a003c2414f3980220eda458c4e50c8a186a258c8b1096222ca79bc31d00dd3cd600e83b69e6700341db4e0b84f2382c1774f318442005c1114f2fa40e120229bc5890aee3cb20d5c27108be465c29b81aa9e5b196453f4f259f6e10e481e4f199d963c2e2c8858918353c2632c883a9e0f132425c8a569cdb39b470b4f0186060caa773d16b05793b7e21c91448bd317a42f3806e9d97195c5ee494d88be02ac4a64ebd8c8e11fa75dc17f211d381e27c8e069d6b07940bf90291ce93ac675584a09d5f016427c81349b93079c6e44e9f89fe3efa747c27902ba0bba744d04f057939f61848fb71cfa40f2743c4631f7d39f69138f1a8b5b079c2d64e7b84de156a6e4c3c108c603dc6e484d69cf3142c32840ef82da12cc0774e7381ee42b2736c0f7221539a60cf8cab1d6a31da43fc2cb05a621fa733c7f70c9d39963aa876d2261395e0c88c909ca30ddc90b4d3582a6031265ac0fd233d317e0b981711b2e1b3408082f09813144c0374c07a33201ba5b0c4f71e0a36325a9cb5316c232d406c8c5e96c32d4c5b04c0586623abc1954ba984e244ba3f1c42d080d19f633e87e296af124c5ab489b9146196c44d4b3d98122cf41ef83dd18092cf669a83e3180d14f629e8ba907ba0f8c59e4c09981234fc1f08d368fc71f8c3284e4d8cae2402725c5130ae136366c681369c8f144c74445afa29216bc9264e458ca243543274e43975e035c64d4e3d865a38ee198830f05b538ce85d8cf302192dfe1928b7e8fc71f8c85d48a59146195c4524e2f80f63512716d14d017d38ae10488569c5301ac2f54e2788be24e270ec309216e411a70dc08b00b538463b787629c1745ac15c4e098af636c249cc5270c5624e21e4c1e70791381e02c8f190f863acc8df81369bff3c0c85249e388c202a44a6c94d21291e3617a8e14849307fc0e582490c9d1a962e2922082d705ac7c243c38c46308a0f4c5cd00b208920b5c9e30ebd059e23080a701ee14a46e78dcd0e621cac39a816b02ce1d6c3b98dc70dd61a9429f84d709a604740c283c309fa1e340f486088e37))) (q (q (ReplayFast.packedGroup 6 0x97c74990f303620dec8bc8ff90cae228a12fc9750326097c0788631095606ac5d78e7110fe35145ddc28f210125d60788631095606ac5d78de521463a4c5dd833919120afc5e687950eae1cb47dd8974977718c42558baf1ab20e6c6b28bbb208203048a98cc8a147379400f8e71975e35647fc839b1ce235924bac9752103316c061894c92eb028c061847b12ea326a7cec01d001110d600c918085230194034817481e303c415f843521020a4414c861709563ce400e800f0a9e3e72840c1972101227e44f89eea103004421a80f1057e3ce42558f9d8b26390a79cc0c304ea3ce2774c8e11ab7196c4664d3784264302694c9351497196c4944435a0fa03c2158ca4b0c9a10d41584c85803a007c14c4ba78fe22e9a5cac8bf1112356c4574b8d9a6e2e541d3839917192e565ca839b1a7112de26384b714b1275e0078011053127462e48ea492df003c0088013052e1864241454b8efa11441fd8ea480db01b40338da31f390e3e2a58b951a860e3c69e469994ba02e44c84697944202e44bc40f3915e0f0446140f1990a0b5416c80f10d32275c41189d113be25bc0b68fa3014e4202078c2d901e61a6482f8cc105b20b5432d883d119a422c7d180a7005e1cd434b80f09983196c52c40f38d3223844f78a87109e299c523802f02da029c0798fa2990b1a647748d29190a0cac04a817502ae1942642c6991dd23644189830f064a03146608c852146196c84550a394b205b4418508b8172262a694c3311a52368c8458d410bf63512774cd9114ce0aac0618ee9133142762cc8802a12b079c489508f9e66422a846c43d1429422e5b490490661422604b845694bf09142f54993932602e452f50719fc241524f6c9ed152a166446f5055952a196c54250419b46412269bcd4317220e8469b4c89803a0a6263fcc89190617d463f5035814e15d45aac52716a940ce807835709ea172400b90609b3311b46cc41c79b9e40740518339038d1c3e31e87950a521c3c89c500b8a56118480550318b96444a7aed14920ce3d72817c2c91bfd29467c48a5085cf072c173864ea0570d746484fcd86aa3f32814c5290eae1ae47c2826d2269407e2949244a0230d5c64a4fc9832e421a7c7c5cb1ebd053e0c98351029d11be2378fba9f07061c842460584fe181431e4f6b8a5a1f9a7b0c0b910b93d6601a800d001e44b2348c2730d21302628a8c089e87172c2a6861722113c26026806e9d630374664414f834a185c0a74e8f80da4702597c52d165d0c5618a8e8e889302142244003882e000a740c0831d0105be041816e9d0b0b0c7c746c582b61b126a6c4f71a990b9e173915c8eef3a148fb46d185d2489a360c22d0da1107e3bb86c086db00a420f42cf859e0db25ccc23117310c660348318876317241d8408182860202001c14300053a1e1d392369437286c8934e81882a3a020b7c14302dd35c62e1916899a7065c7a14ca19a7234f41c18d42983702c48084bfb89e211b42858eb11e212f767ac83d300d604147c14a4b8bce46324cdc45f1b61008602a8020929b032c64d48b7809e408241dc6191075221e231863a907702cc17f47af98b6332406e8bae8c6f188c3d790350ca2489c32746358636300432845918c9e144c8c345778612399a172cdcf149506ae32b81aa84cb09cc17241ab83563f22105c659131106ae0d5826513360d442c8831d09ee196431b895b249e15dc10590f28b23065c3fa426584ca3f222bec2cb0af909964cd831d0c62196431b8c1b20be26242c882db12b615641379083114e377413245919336084460d41ab8cb215dc7e481ab0422266a2bec2d3110d119e51c8591116d08460cb82fa8357195c812899b03563f242be821106a23a0c27a90510b92328423342118422306a2bbc57714fd08464cd8fc90afa0d4418e91ab21e605fc32c863708ba26245418a07124e421402086df0dc21b2c351820f0422079c12a89b51b860c24669457da04a18d42be4633931212f44bb457d8afa3f2418e86310cb218dc82f845d131202ac8ec826f0dc23dac39983391f12373c7d688a714d2191c2859047129106ae32b81ab183515de2c288ca8357195c6b8899b0aee41440d58e83089e113418e8bdd230e30a48cc84fd20b205742888dc308ba189c32c88a713122a0c53489b50a523a1a2bbc6350cae11744f38d71205e196450389271506407c02081fb136a079c5fd41aba1d606ac22ec6571e1106ae31a899b08ba113c226831d0c6206ac32b86590c6e417c7968989150615dc13791d90a56157436c817f211225346148461114e142c53441ab93361174227844d1ae218c48288c29230e466482c815d0a2a370c31986570cb218dc4538bdd136a06ac82f445d8cae35c418e86310cb218dc31a905f124e26244ad8a07107601048ec80ab0dc21a8c3998ee51b9e11d47c4906d01ea29a422e8f61114d409e0558f889ae3266c78c85cb063a35c42be4c1b9e5a161460d50258cb2256a80fc9e70612411c75f842b1ea60cb27e4cbdd0b22306a799c42b230915f62be85970b0a3cb26b8c61f0a5a448c2b58c171f9235cc2b246278c4e18a44bf45779e5a15dc5ee4d1586e614b46b882649943103c8f58f32969306b45a4498d8c5218944c6483f8a5620fa529c0b914a5307e68a851697d302948c94b37983e2fa459b8ca0a017) (ReplayFast.packedGroup 6 0xb6416a839d040217342c98ea50032439470c8d651992352c5d78c111a1e358c5e88141004608e44f8439d8902007c14f8481003a00248b7811106b63bfc16c90e509020b5400c8623053e00241fc8321064e164c1ce8bfb1c65131e1fa901a87f30fec1fc448190be1fc42148b69053d115630b9210874b167c3d741118222065c228885702220a7c190832705b20b541ad9037074a191c2e58019003a0a5c00481d10c323ed48b790e520ce155c1ce8beb0356208c84e884e874b15347f884548223044400f885682230a7c19382d905aa0d6c44c829700123ed46f288dd114a0d7c782801902160e94441811109010e761ce84c6914b37941cc80991cdd226642b80b306bd215e42b885f8732379242bc29f013239bc3f8c54b1bc904460888b3081e703cc46f44c796be2e5c5d58b4117062dc45b28bd1022607aa240c4c7099620f214fc481053e3794820801f0731120614f81970901167e2cf89ca8f5f2d6c5b38b4e8b3f03748ff4481853e120414782d906b63bfc87283a58b261eba1ceceb118b50e661d2839907520e741d18b9c8a973fe43f89005174d120614f819705b21204872845106be0e9a25dcc5718a63142240c29f06b60a3c21fc01f1df50e961cc83a5073e0e5c5d643a597420e946ab429f853e421c21f44558c2a2cbc7168e8c887f0b5422a829705b20a7c41d90e507b6152c451843f0032164c6088baf1a5e33a4687807304121ec41168df888ab007421fc2d9087e439422a9041074d115616c843f21ca0cb46f3859322a910fe14f835b08d21a5221ec59304ba10f45d68c59019632620e8c1d1205510f621f843d088622b221fc8cb087e22a214fc29f052e002416c82d506b61154872848109760a446d18de10a96473c45181571d92360c0fb859e89770b6414f845521ca0cb41918de716991206872835f0902152c19688a31bc211945cf8c550196323a240c35f064637d48af88a308c9115616a835b053e0a5c7da86170c32002416c8f050902120c6c4864703a2152c00c8227182a07f42c9825d17450a7e44c8da308aa005416a8de105220c8c16c80b321ca00742a588a3053e360c32a81f917e6216c42f88590976215a14fc8a308ca35246478d07053e2e1a44fc47f0c8e154244cc32d05aa02cc2a582d921ca228c00e8de706b622642328b2f0a9d22666478b9f01a23312441c4cb098e23321adc35b01a600440078035001a00240b9809106ef2db4196435b9fc20d6c00f888286b7220c642888306ee0d6c0698d4d09563a4c1bb859316f62ebc06189ed19920c9c0958c7908190dde441801f01a6220c4b789eb1d2640dc255845106ee0dec3be889f11490dde069888312de3a4c0568297182e0ddc44c48a592ea22924b7c35f003e3532441c0d316e6065c0568360874f37941ccc3a711060e641cd8bae91072eac1d08d6490a727bc4e3844113bd052627b84f906bd034e069896f0291152e4e688dc8a0f02e4283440d982234bc6748baf193608246318852829337940a4801f01a60524206837b0a951036069840d05aa02cc14b8617171e305a088c11103762cda0a4cde501a6220c0a4869501a6220c80a8bba829318640a44bbb881a0b6425b84511775220e20682d901a60a3c0cb8593184a114425b88831bc932264c58c698cb626625b9c593096e39c46f2489f8356227a206c0d3081a2dca633c5cf1ebd2f6649088f111fe24a448c8e7310212eee2c98883874e2ebc1cd8d64896f12dc441440d803e034c059840c96e702cc14c487f8cae15f225bd0d3096d1036634848281db13d420640d781ae33fc06c8c7281af03b406b8c748f2f319c638820717b103c66a18d3907c6302a069c0d3001a03c400889d7001e004c81180351d260b6414b865500ca018c0478091012612ac6f28593035a3ab4674887f182234bc5f5879690ff342468383831a15034e078827d01a63a4c7f084ab206e164c5d7897519d22dcc664887f06460c9c6a58d2f0316349c8f68d0f170e0a7c69a8c9a970f4804444487f81a63f8425580f1206e21fa5b9cfe101a612ac07890370b262ebc74989ed8186454a069c0d305563f842559165051e065c5c340d381e2034c5b9819313da0a440fb4b739fc22dcc255828f05aa2e1a5b9c0d301e22eec6c2852f0b8632245b989ec991302548b84bbb9fc212ac43fc59310fd034e7f080f101a60b541478bbb032627b48b78db5065927b63ef85c30a5e188c4f64bbb89562e1e2c98b7ba1022eba4f6ce7720363be2429cf6110a5273614881ac874f35646aa83a7173d237670c8ddd0659228e4518b8716e2070466e48a399e22dec66740d39e72034a2cfcbf31735041632c885e81e303c44e6810513ae003c0089023006a0b5416c82970012305c0328067012241c445181ff1bca06c42f58d2f19d2349c6b4859f1a1d041607889cd11ba3f8474988a320e204144bacbaf19d245e40e68e191a5d237607889cd1fc2228c5d7887f05aa2eea451c1ab13d921fe79c88659c86351212fc6570cb22a0a082c65711b903c612f800d01e218c4255800f002200d4004806500c6023c04881ff020a2fac10f8bf31bad097e0788631095625d412f887f10ca484c2e58ed9086921960d58baf19d23a4c13e8f9d03fa349c0c58d2f1c3245e432b886490ff065c4ba425f92ea03c431884ab0356)) (q (ReplayFast.packedGroup 6 0x28d64538f8920bd249629e8a6091d7432c9414797830a1e5c66b81e711d51e5e4df896d0f2e26ba475c84d14ca265c509804101722f5a1c6ca8b14ba26441c6819f017231c2464c8c911d5245651a865914a2426a47bc99311d71964348c925122a23ac34888f6932706ac31e87950eae061481d8f8514f91cee39d8a6d137203dc42248c9830a40ec6368f85132512e626484b9122922a645484c9097222ea454c1ab0c7a1e543b78b9b24b2196446488a9111e3dc44604b37966e23325b9cb73000e00740078e62849b40e40d9824d16b529865c98a6092170c9c14881b304b915060c28ba10a81240e4818dff12152e8e478893111fe18ec3b1868a974340ec81644c7908a29b44dc8699098d2e7e4ea89c2973b196c5404b978e86196c41e8a59136e169c53547978172067c3cb4b8f9172238445788cd11b623543a688be970712a44c544ad895a233445f84a9117128be32c88c5115222cc5178dfe96f7149c74f4831895220c25b9c2971116001a5b8c0c919910e1e1d983b9084e0e1a0a2c65b028a24a25b6cc9b16cf27b45b2c65b0aad2d7e52f8b5b85220cb25a7c84f169b196c41e47438e862822539ca7315092476548857b11bd23a6474819f12392d2e3ef81aa9273270c53a884f0aae131e07b8c5c895f26ac4bc8a41144224e451d43019682131c3a284af14ba20c44fd8527014e0c025a0ca29118626145388a4f106a067c05c8c1294ab12e452a4a73938229944cb884d1ce629ca062d1db23ea031259bc8c3117e22244018e73112905164668a81136e096c0a24b318646365c3284a6192fa195c31e87950cb21d5c4658a7914fe40ec4934a3f8f6607da18dca3306822822081c31b0205283e52389f5878609cc4f8c62f228527b68458a5893af2a047138a5893ab24d42ab8a9503ce31ea4e6c84b14c629c47118a80939720ac4188f151079271e4ea8710910b466c2f5433d867a22124bdc46906a6120a0e2ca63148228440e28a8087870f0c50a493984e624e21c6c38d151925d6833850c92df0d0431685271f31253648989f7008220aa2a0c5411e76149c54849498a4e117c7cd40c5818a194c0348e28922335e46f1864e91fb29ec5428a331dd636c246ed0e516991cee53d8a6d14ba1cec4c848ad83ee36d45a54499920e204449890351225056e24c8de70ca10426084815b0e9d2296288915091330ef41b78456910740744fa4857802a4182429cb8518591fc61dc87f089b3136432642e59f120b920d1ca0f14c2068c51f480f8a2e332a406c4610682491a405c4ef129120262e28ea4900f13142308ff28f6b0d2c8e3430780d20c1a180c34120ae0c021ecc9c507b11ebe1a98c908a7b195c783448f897614f4065848e8e033c8473585ba871b26e40f3892c8717291484a89aa870f024c22b438588be491a19fc38521520cfc6ab838b1aa10e1638083871aaa0e346a7433f872e0e146ae433d867a0cfc51d46978b8a3a2c60185ba867f0cec19f8a0c867b0cf419f89f68b8330bc275459f9ad6214a2abc9990172299a263c82b1356244c4fb8a290d2e010407b8bd48943173c5e444818cb629644db898b14f629ac540827309010d6e1ad8a870966299a240c4631271116640788fd1222249c5a2891e887b281c25e89f48847291c53a897b151d107e52084bf15010f6650a8a8f15262d5452343c38682291a1ccc84f148e29d44e18b45150d0dde32d8a6a86b7213c533899913862a1c7398a7483a3185c2f1864d08621702003c399000e00440078009006a01940068091052e0e740fb8063011e0ddc756809300ce004c16c835b03a2195490290e507a62fcc5f58809100e3034405439d843e089c2e381fe86b70b5416c80070022003c0048593006a018c14b800d0122023c1bb8ead0c2e186405f8065035a024c033801306b607dc05b832d073a0de4746439d8b2615b45c4864b07b22f2c5cd839d0786107c0db8cb7019230d220fccbb019230e21e1c423197a34c428e880c873b34b468681b719cd0e664eb8006853f39ac3be418b89ea1c32003c007211e001c642885e8293416c250414188a20e62088c8af0cb222a2003c00702223fec003811109f2188c0a083270c92308c6f290cb16d20e6420180ad204105060a082d9000e04442c9835b183643946978baf003a0f0c00f82d506b609f46748009052e062c6938fb503ee092c20f414185b2001c088859305aa0d6c13e829f21ca34bc0a0828f1fda37941cc854b07fe10a482490208283164c5d7810f19d2062c6f28d270732152c8f684291a1e11643da804f1821001e1ad81110292001c0a080ad064e065c0048297003245fc7e38b6b021a05748e7437583263d0a0a4c007064e0522003c007032e0e7408882d506b602b400482971f6a00641bb8de1239e455c1ad811105aa0e74056829700123ed400c837702e60c8c0b88375180d0e9e62d894d175d0e760038197000e0d840568110800f044416c82d5028211441ce83a70292378400f8de506be02c421e8053000d05261d38111028205241af80b100a604e21d3c3a7022205041af85cf1d450fe62e38ea2874f0e74088814102920d7c1ad80b1003236342d79208873b04440a0835f0162007c004429f88d232720a0c11105b20d6c60d845121ca0e9a088c1111f92188c14f81110902131c1fc8321064e) (ReplayFast.packedGroup 6 0x1286921853d0c523b2c0d5810b0f2a1dbc1c586590cae097c7be89268903195c4da438581663c12146c0db0a62177c003864d0c9e0c4c3d7851703470dc421886b50ae5042e43f863c81b70a3406d81a30d2e042c4bc8981132a262c4cc84a113221d3424087e512e1042e06d828d03461a5c1f7810b20aa2e4c1c385c104e60e142e68fe321321cec2408bc30a52449c2e98be2870b2e4c1c384c7070a13521c6cfab1c221a2a172c273033e14ac720863b0ba61b9c2ab82a483470a348869243051a170408581ab0d2e036c1c5905f12fa0b2413981a30c7a17347f187950f260e3439682e48d2f1704003828d0216036c2e581931f9a03841269181001a228c13383211ccd1706146810b183a0e1c46f88db1112225445f88b9100614ac139845f0cca1cac7d145618a5618ec32b8795143e2f32254c45f095236c2248c9bf135e27044dc89b71356268c22f84a91c110a36085828d01b6034c5c9824d018a3ba464484910a732a0432d8a928923067c5b38c76851b036c08580d30a7a490c4be828d1d96307412680c50cb2124432b8a7e892306ac164863d0f321d943ca8527033e18ec44e8c770922229a146c0c5049a06ac14644eb911e196c449428d8cb24904146888e87eb236c45f88b9095a252445743ed8cb225ca1d9c88f205e267a085c0db07da042c0e28b9307660e1c1fa84eb0a72158425089788ac31f941c2c2731786417c32d8743150229641a083848a7341a451d44eb87ea0ecc1c380db07da042c0e28c890fca1356139905f098e13545498a670786344226ac65b0e862a044a48a58898f135453d43f587de0ece085910d24860ecc1c5897d01b6042c1f681c51726417c3f281a38c7a1e5439686571d963c0c0d189f90a4e35f21f9c65714610fb608580db038a2e4c1f683ef0e760fcc24084ad07ea20c441e43f587e612845e1838721320fd43b190f90cb62a0452c8527033e3efc245856089432e0c4c0448187de0fcc84c84a1057e2d3c644838704e612045438a8113ae149c0bf86651be60a62250cb4f07ea1b9c3b18c89070e2e4c87c84a10903120432d8a6689030e1c87c80f709fe3efc88385270a72120454944a184e623345408a59033e149c2b082a509263efa1fac3870e822734293863b13022614711898a87e70e1c84c8a41146620ac4bc8a2116f628a21f7cbed136d0fb6085910d01b6042c0e28b9307163b2c43f838c87670b2460e438d92fa18f43ca905f071a20e429383b30c7620621d9c46108be20b21c6c97d0c7a1e543a08657149a0e3431d89891306388c4bf438d8a4e3cb21c5c6570cb226d2180c63d0cae1e544d48f03134107160c990368217036c2e380d3036248245c981c501b6030c0d880d30b8e48245c9810b0cb230ac92090b9051a0c0407b91ef234220ba180ccab18ba067c529428d936626b40cf91a0838b0d6c0a7865b0389074639e8db8838b29ac466883d13162a044f680f71cd1053e32d89b681a7053c06940db96e61864354800701b6071441d828d03a20c021c3c387130218ac4ca43878c5a18bc531430183fa06c4070873b14e62cdc5ec81851116333c66b81e7137e067c4b6428d800e13c47f184eb05170fd48f583ef076507465b986a9000e036c0e2897d107606c413680e1051a0744145883f05a606ac4be8cff0c7a23a43ca87ab0d7240a4497428b92fa0b4c14541d190fe0742146c0e1018606ac4be82bf051218f43ca87930eae1b940e888c9051706ac31e87950e5a1d5c2e041d1835625f4070863d0f2a1cb432c88b31182308440041c58c2e188c34b8e6123d60fb41f983b281b71aa45b984c703a20e1c14581fd036209b406180e1051a0e342418541030a1d7439981c50af60e2c05183010512004406d44839226241c4788931123224cc1a0862d0af6103622f901e860306143cb8c6d18660034229878a851b23344578867117e22e440188d502da1c22145c1d1070e1aa420641d18d52188c0e884a10906074626380070d522dcc0d888ad03a20a2c5c7830110650a2e5b988ad03a2131c00381b1051646346e586cf051a1d1477444c78d52131c1c3840d01c221fc0d5897d145e18f43ca87930eae1cb437288f70b83245432c8a2b014e20da206c5cf24110e1e00386a916e6185c30c86b70b822e4c8f587af018603841c38a7720ca007c0098f5308191ebe84f84ef01661eba263c6a916e609b4263884112fa0384407887f104d21062638483851615641888313090520fe43f8992901f25f443f88a8890701b4407428b800e2dcc1a986190516120a263cb73115a074400381b1183a131c419cdcb231a1b3c1468745837202440df44c78d520afc49244af91e224c43168ba2893315ec33543019726042c003828b0512030c5a084c71272126450d8a77060112665c98833095e061424c44af8e8a12bc637911b23e520ce45788db117240d44014827835618f43ca87930eae1cb4413883312061eac3328529125d20ce0c2903b1f0a211c5378c211479209e1728827121d0b96172883308c21994610883f108120ce0538832904f28944f988271432269c6e48a368d9f0a6400f80111d411aa60cb8b73000e0d5430b854e88eb4044819438b94c23e143ae875f0e661b3c4e5838b0d5211d422f89fa8717244c1c5907913ed29865228a9116aa284a528c2d31b89))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3841088516894b001c0588fff09ee3a8c10885cf09330d4c72b42118bbe4834327819b243d042e10881c7183a21fc921810b0603195c450410b8c52233c08587990f261d943728ecb06020f6432c8a2d1bfe280a1ecc6ab1f42157a180c629119e0c021d9c62907662692108c1c7042201b21ccc0170fe908460038c6b057e3a8c27b80b11dea08442e385248423233c4be86571e0e042c3ca87930eae1b9439b8c1d04221a44477891f1b72245a108c6591d963d8c53f41c7800e08440e342c983c2196412f8a071eee29a20b1c64d21e2193c2b581631a75071e0038a17038e01b44f586a8838f01b44f58c1d07160e6432b88a1038d078632c8926838f3cb432c8a691312067c16482730b0a18942e18bcd0f2a1e643c9872d0d7e1b940e38dcf054a05fc06581e0873301b44f5905e869b149c2308b6285e7268c4df89ab136226e424c89c0849b14ac23083c10c5a16b20cbc5150219059e5438a8512520a8446640db8c5a067c2bd8f13207501b6036800701b60dcc1ec90511d062fec0b392170356202c1cc416780da001c06d837307b23a0c5fd819320a20f6c179866707321cec252824d181241c40cb86f5069a0a84471891312421efc0b346f590060a84408434d869a22e2333d24307b201b40038e8317f618a432c865720be117452888a10c7a199c38442f380da001c1ec8e8317f60e2c0a78398849b0dcc179419784923caa0c9c3112331051647d88f511f223cc230870e81b701b41ec873d000e3a0c06d8b930aba065c0bf819303560e640a2907081b701b400383d91d061cf437a806d049a0f6439e8109000e3a0c06d473d8bba170206dc65701b5129e294880681b71d343a280db169a129c1a6c8cd097e0d32253c4a7033e1cf465540db905625e445c80db14511d364df889512da20844db89ab033e05b405382c71a0630e465d828f001e242a37ac3990afa22845e687950e5a1bd422e87098cb2308453446f58cb228c2259c46104e63232253c74d13150d3646688c302da37320cbc00707b20d340cb43d9800e01b425983d90dea1c2425383990f2e202e2de873b0b1a356a39dc73b1089129e1b9846d0a1619446e884a68f2f01b438484b30dea001c1ec83730f2e1c2425986f500da0f640a78e4b07a21eac838880d101620d4415866b1089202e405873a901b282425f89f69017196c519866b14d51ebe00f82968f5714c46f447978cb6282447e82f38bbe0bca39dca7b14da2d1451d4709800e01b41ec83730e12485c0d5470989661bd432b88a10c061a5a252c6511ba2129237ac06d07b23ffc00343d989662e4c37a87090e76291c42780a707b11cee03684b30e12093437a8b931ab60fbc39d878b8a16194418980bf17491cee08487450e7620744c589790e9b2d144c2474594e229044258b4515011cee139862d033e32ac39e88351056211440688248e131bd42598b9300da202c0d881090e122a4c53a89991386213c47080db833e036a384c06d1016042437a81b109662e4c39d83ef0e122e745c9819f19562d3439ec0f706ed1cee0848895100622bc46688c302da110407b8ca5196205546d046f5896601b435a86571142490c5c986290d2d1ad600380b312f513562348f2e8967001c0368d15036212cc26a85c1049213ec0848f8f0d6a1adc37a8a93152a29d449a89991386213c0cf80f7194d1bd637a87098cb6262a37ac6b70d9f196c5428a81141229ac1c6c3c107191ade46d8889112a237c45c88c301e6219c316852b08c216b235ac06d000e345425984d50b8213ec7c786a98cae082e10586290cb2097c82f892714fe26d4534900b140d1706236850b249a194412885eb115610cc90d44d5800e0d540cbc1970ca912ce00380b31df9036e07b8caa81a70efc73b406d89661354069806d01b6188c90987e509b23ba425490550b822f0c5478999141e299a2e0d055098e163482f865b1316296418d82730c5e1032254c9af136e26ac4dc85bd138212a44d144d580da036c26a85c101a7036c03684b301a60fbc84c92130e760d6c82a85290d5229d44cc884f14ce2a1c3178e9e8d5342641ad90550a520ddc32d883d1316296407b82730c5e18347df86f509fa43148fc435b8b8e177c599920d0c9e10c490f40d38966036c03684d501a61aa439d859520e20d6c1bb8b4d0a52196c5cb898b14b2174431784630c9a13f47df46a989660fba2dec895138616344dc44b38b7a12ca313c6570c4e1a5e32c8c1d2486417c53c902f140d13662e385df1666136432445bd80da036c06984d50b7a17062ca8bdc8b7b1354292457389923bda292c53d0a2f06ac76586570c4e042c32c825f2486229c3ca89b514d214a444344d58a62171c2ef85bd051b47b45c4406d80da038414684d501b612847748911098e41c428b80c3173d145e1508a4a89ab01b4259c28d01b612840d5825f01c2195c313857d0cb2417c4538a7908be1c3a250c211000d0a3606d81a38bbe193c6ee8b888337177c29881a280db01b414680db000e08441c2873b06b6066c25082a120e1128686c8bd8854316340c2825b02d6053a0cdc8cd117e12cc59b406d81b60a340038211070a12842e8864d0c9e0bd4189851700da0dc415f92430a7a18a425085d11d9606ac08587950f261d5c372838b04e60a840cd85730a4a185c29f80b3226d) (ReplayFast.packedGroup 6 0x13cc003814501c205f42548181029e030c0b385e7030a07440e2858d0d32068a0e2ca95151e26644fa8a668347163453d8a0d0882325c7a98457190205cc04981cf23be2d647ed418582fa01b408584f3005a036c003814501c2030c05081c516ca326a0c0c889115e235445f88b911be09cc1a089f082fb00b406d81ab00da042c2798007028a03840508626829f01b4085802d01b6030c05084f31726001c0a280e11936059c0a78b650389059e279864d0c9e144428783110e36467c8c38323009a477c5ac839c829f001c8ee8c1d029e34bc52f8eb91f4d053e68781b7038233a40088bae828b02c424c40db80da042c31185c71fa90286036810b09e63e3c016c10b00da028401684f318cd00b60d1802c81431284016c06d021605140a78167030204cc8e680e1092200b420f80a1132215ec4ca40a1870e09cc0508a8b205a298c8a18a4081430b1c2bd819f0a560932016c02d12e225e44c8899713362602016c38704e600b45488a8b205a298c2068a40805b0b1c1398387033e071c295824d090614ac0cf82c704e6079c2a086bd030a036c3aa802d02d605f4372876d0cca095c35582a51da6028417c836c849b28ec52e869908be324a0e3ca13151a29944a48a44838b28cc53d8a8514b20c6c6f74181829e0514036810b09e63d7c2d78b93018647340708b6c82cf053c0a2806d0216001c444889511b62354139862d02ce04cc1fa80b106a632520b3c145029e01b408584f31ebe16bc8e68b8e829f0514036810b09e63d7c07f89eb0b8604cc05f80e11dd20fbc0a78167133216044ca416782ce2a445498a63017224c40f3825b190245d463d41678b02067c2ab89d523da31d20a7cee907de053c15f8cd2829f059c634816720be0e1c82a865b1526053c5334167870e262c5408a33150a29640a7c45f05c905160a2806d021613cc7af8b930b9e16bc4be91cd01c2195c34b414580da27ac08584f31ebe170c099838b0cae15f432c897d0356295c4c48a3114fe2a0c22f85608267452428589748217042c0368623028a13e47fd8c231cc2053c09981812132059c2de84c7049a0bcc2948ee90b1a2a1c4cc81c514cd059e84c84c707de41542948ee9038e3e1c15081670eaa29d44cc8a670e6e36e20e3c8f11252248448c81c584e6071a0c0c1931c9606040d4cc0918510606719879a829f042c0368623028a308c27c8e611ff62e4c0d484c707de053c82a85291dd2060449a8a7513322a4c1e18f86830314a4150892108c212ba0a7c8b91226291c1508a44828b01b40a2810b03020dd40a784a5038a074426382f3069a22bc2c68a14869b0934230834107820d344e28a8708e61cc4395871d1b8e0f9428d84d0869b0d042c688cd097e43a43bc42f391be163454a424d94ea163446141d1917248c451d41c586ea417c0e28742838f18bc0e841c5898e43e40e3866b194623f20a7c06d021605140c08375038a2e4c0a741c78cd649720a7c14f05e6071c5088971140228544fb8a131416174c25941c7898e0bcc1d981c70cd641520e3c979148e29041c68a44838b001c05884f70931060600381c700da05142e38ea3038a042c5c9814f07de06045088971140227dc506852704e618b423082c70c1a1ae433483988303042c03681450b8e3a8c0e28b9307de053c87c8181098e0d0429c85c71d463f943aa875d0dca1d84399901d01c2391c38d82bf07b212fc4c54181821601b40a285c71d4628cc32d8a46829f222444a88af1172230c46a834d11b50516085806d028a06040a7824d10ce241c48989211266238c49684611b62163449a424d829e060403681450216093220fc91d15190f0e316827308c237aa1d9ca6d130a29c45148a6b058e12fc78186e707331d8c1ec424d9dd2093454a89c5151e0f0c0c28422849b131c32d8166829f042c694806d000e042c0a28181049a14b40b191251222053c54a89c5142a270c53a81e70782347a0a7c007021601b40a28181049a14b40b191250732179c4888d5b04b6053c32d8a0914d62a141e081e71a2617dc7a98d1c8733244469483b3152a28544e1839914e90ece1f790f90cb6282454283998782079c690424d99121adc69483ef21f21b3c54a8a471526093450a418180da051408580070732071c0c04399947e34620c0c1811911071e2af821083033ba45c9818104e643e426381c7120e244c471896f1261071e139818520be11843a1911b0682107c31692468303268c4d589b1137223fc8e4911c828b02c427b8d8d00320e62085c87f0216490a099c1a900d9042e0e3862300da042c27c8e611ff6308c1ed8007076604cc60e814504be0c0429482730c5206ac1c08bcd179e1e543c9818503021d5c3b7863b0dca3eec76d91e108b6196448d4145983a18a412f8301035605140c28bce8767071c036810b1ff6188c27c8e61184606a460e83b3060218a40d58bcd0f2a1e643c987570eca1b941ec905f04be14a47c390970c750ece60e8629060206ac5e681450f2a06143ab8bcf1e2e26ea0d4c007016206a20e3c06d02163fec76541339fda13e400380b11ffe31ac1a584851b1a0fdc33e813306462cc42f3864e821721fc32c92430216071c03684a50a2e157c76583010c5206ac5e683b30f2a09cc82f8f0313fa129c502455f9c960f443d5451780da071c08584a5000e)) (q (ReplayFast.packedGroup 6 0xc3c021828904ee0afc5e687950db60d742a98bdd0c8e0cb459884690fce121413680a3050243aa021c053245e187c029903700b614b40c782bf061e244419684530cae010a0c7c27906063c6c83a8f4f0cba45cc3a382bc80b7016c0c7835d020b153c30a869c80b70b2c81b805304ee0c3c81e8e6700ca093c125805b006a02dc12e8104840739f483a418f831e2ed41239037031e125402982770c6211446748d2f1aca0934147864703fa349c10182ad06f60cfc72642ad803a004c1d3916b22050a3e6978ce905623e5c1bd8c11051e1df4715424d9a5e33a4087824d03fa349c10182ad0a9e356430a8b2f22b20abc6b18d0f07ba06dc42c42ad8c8e187c00e854500260e9c88182ad055202f48b98bde849b0a6c158854d1f2e2cbc0fe82af0499063e0c782cb8b960b2c11342f986064572130d07505263b9a123d22f00a5063e1448277016a34bc62d8247100a096c60e41798a163eda021c289016a09dc29a8bf3100a00046198c3d187e05e4115807704c21b5436986ad0cf2063c02182f306990b2e2e582b18032154a0f0c30f0ab1014e029828903c20b4449b41e18596014e9218c1d0562014c0f084f70416397429e420b8cae0be20f0c2b100a60b9413b8c8b06ea0e62029c657206e082c02981e10b960b9413782770c6210f47f8905f0c5212f45418a6914fe0f04230819f0a5639048888e988353392c0d440538cae0ac481b81e105ca082c02983b30672069430b852d1dad0ece13b86290c7a1e543b787410e5a0ecc1848fdd1486289c1e090bf21b50ece44189fe852f04c410a832c8417078481882b080a7172c029918083c3195c1d99037052e0b9413b863103c2082c1ba81830cb2097c21e8a1f14d226d472583c103ce24441e88cd4876740dc17282b104ee0e641ba86571eba287a1ccc65703c10a5e14b82b185620a247e882d305610d3632c890c85e702ac7dc904d0c790ac6158828904ee195c17989771276206c05586030c6618f43ca86db0e5a0d32179c2b10c620bcc82f43978a563b821c6c5cb1fe10bce32b903705620a2413b845d204a18c48ec80ab0cb21b7c37088cb140e2a0c36586a30e660bcc51a9053071a249c02081831dca083c07a81e71b8626d21c6c61f0b96192468a84fb02061702158c289054a490c60e82b106a210248798655051218c432c865704be29fc5038a69033e0f041eb81b105b633ea1c3c091044d0e1616d833085630ac42e592090cae19644ee84cb14d2281c13b83850b460f041eb8d62870b40dc541437f8e261b7a1bac62922ee424a172c65905124372158c87f183a0a2413b86590cae1174301924313ba281c4ad89270082424c13781830dbe1b8c25a86cb0e3a1e7452b820f0c7a0ac40f28a6906ea0b941f44375877e0f0473b825e86db0c241968da324523b221a6cf8d0502412c4bb42f989963182179d243058a2f343ca845d0db60b1431891d920bd0b961cb83e6858f142c8b9904704f50ac6277810311790a9632c865724860b144ad42a19d120bba14bd03709290a4e7ad90fe851f12ac5d78c631a5d0a2e860832105d90a26318800884ef40dc0d5424d98222ebc6938d0f1a5e070433f4009855600220e9c563038f074c1db8de480173c6c18b800b02b642d20e2c0171b19053e29886a5029d068e8ae823f19a1064645581d282b745040ad82bc829f14c40a7861a830b00741de806c83031634427417d80d20c7c733417b897243620b3c35f067e37920a7d20d09ba377a0a2c5df236904ce18f8f36815b018c867402d924e196449a400b8eea04c2004c009015a036a004c02d0016036c13b89090c4600240038bb70612411c3d986930c9e144c604801f228a42cc85a8f532506125c1da40db805a002c06d81038a16411a06dc00b04ee00b46d7830919e6041a036cde50a963a7442f402d801609dc01683092352242470e402d801601b401687e5026501b603681910016367c15f800904ee2edc03681ef03e636bc79191ed061204cc081838501c20054007801d208e143c270919f065a228c75f8b95035603845e687950e5a228c32c80da826709dc6d78635020d042e020893481b722ec40088e51165031640188af0082219a04dc657140d01b6005802d861218da013ce651f09002e085802d00163f142ee850b00da1434003864d06e62212005c00b00da00b408580270036064c27986230136186430b82890ab244f4212817305623dfa04dc00703260a4c04d88a500224164058c01f0779026e0c9809b0bce02c43288c29064622da013c06d0216002c0168193015a009a058c51109be3b1a04dc64d0c9e143c26f879b230d009e00382970c32229489e8055069e41640b98407079601ba005c02d02161f9406d806d005a042c2a380c5172604cc0fe81b1001602c414780e100222192005c5471726009c003838109e63d7c1ed84cd1e0a038462d828b1a4e343c64d8d63178e05ec04d81451d22002c6af41459ace19343478b571abd04ce036802d0216036c06280ad0a8e2e4c2798f5f07b6133414c82971e0a3b0417380e1004e343c693803b02f604cc28781451ac60fdc2708136828b316c64d809b00160dfc6af400b866e002c41441338c3219348998ed10ca1036e016810b0c46369a050c5e50bc601ba016c10b00da00b406d8133005a036c050806d0216) (ReplayFast.packedGroup 6 0x18c432b86592486117482f86030fd226d417980ab232e287c36c86e10bba371c37286a314d2232c2308a8901ee39b40ce814309ae3b9420e89d286db0c241cc42978b9a0f3c6d387910c1e01442df81f10d750a36146825f10120a72146d0eb053a18c412f865908ba417c2e282f3052e0a3491143518dfe381214ec5350c62002414e409b8cb2026a14ecf19054a07fc0bf90eb0cb2195c0cc9243183a09bc842921d0ab61b6412f8a7f0dd6177c6d685c70a620a744da42ad855a25aa165c01523010b261a0847883ff01b415f81e103fd0a5e31c86572486249c1658a7e840f004c64a41ff90fe01b20f6c25f20a9063e1608f82830b10e462f416f89de22f2041c0830df9027e1878d1a80db010c78c820702de3edc0c7806d030a027c27b8ea3043607b40b8913a83db010c78c820702de40f40c7806d030a09a4727409f82de3c940c780431e32081c036818504d240f412286311f6e0c3c0f684570bbe0f540879145245630240ae816101c2352c6b28c9b196633246b18083004a027c20980d10d362ebc693800f052d07b62888e4e830b40f42ef82451f6e3c64318826b0b9e40040b98099011602440c280ad17ca007487a885e830b3a8c0bc8fd502cf0384594406d82de40f40c78f2500863c64103863114be01b491585c71d4609a481e8245061e3c947db9145181205740b080e1193633240688baf001a003c098406d82de3c940c7903d14be010c122830f1e32081c135900102e6026404580910ab201b40b3818502622dac0f68f570579059e1878fb7207a3c6c13c9075052616c469182bd1d4612741dd816680db05bc0218f19040e063c81e824504d60244045809902e63edc0bc8fc7003a271c036418f80863c64103816f061e42cc7db903d065a05c43668f25014201bc127818f043e00341a6418fa07a174478c85cf1d46063c18781791faa184c68d416f80863c6410381ff05ca0c241a8832506da0f0c1c283210c960c4c0878d471986467c8d881430822350c164851d02de1224353850487870c84134864b0626043c2669187236210446a38cc31a86050c28e876b02dd0d461b681ff00863c64103863100120d442f382db0e350e76318837580120b6a1b6c0431e32081c0ff82e506120db41ba8325070a0c4c8cf8a2305910e1627b8ea3043642ec09a437580863c6410381ff05ca0c241b68385230e0dd41a88e4b0a490e160b98f4d009a42ec7b343758c6200242e38f4d044e461c32684310b76183c3d1838486db0b940ff836d04d21934287918686db010c78c820705ca0c2418881ff0c9a143c8c3804d07390d46318800905ca1d9c60e81bf85b606fa172c63105c90b2678c82c8869b097460e42e580120b6c2ac42c98c62195c3018a1f0d2d07fe31880431e32002416d81fe840f0b2460e41ef9e4a3edc81e830f24923c6c13c9075062a07bc3d6919f06da1fdc11386430aca081a164c34d207a0d4416483c305ca061c32b8659136a09c42ad8fa506e90f0e7928fb7207a0c3c9248f1b04f241d418a919f03de1b343d6836d065a1fdc04782270c86159412e43b389820bca1ccc7c50ca10d46318800905920d3481e835121d630740c386570cb2249c4da8271225e156c1bac25f0bbe29fa1a8c043069a3edc81e863100123c6c83a86d11eaa2bd21a6c2c905ca30743188187069a0bd418486570cb2117450389b50af237dc19c834101ee417c2048a68869b061c32b865924864874137825f0ab63ff453f432f84de09c443e42cb831239ea164c0431d950ac631882ad80121822147c4c914a906860f981a105e243442198cb485130a242c48a1c851321842cb892a84ef3e447f4425195ea2bfc0dd8ab4848f094419641ff9eaa338a0d2c0ad0d99041613c8ee705dd016e03c8bd280a7117c8d1404380860bec021805300b60d44082405380a60c3c0d2903703fe099c73341ff834a172c02d861f044e1e8c19641a580a60c3c81b8053048e40dc02982891f6e0ca415f81a524f637f413686590cae0fcc52b908312b50696029903d0ba240dc02d827702f2063e1808495179a1e543b786590cae0b244da405b80a60c3c021805b06a243cc81b8053207a3c945af8e6680b70c0481b8053051209dc30f81a50a5a43cc9088019031e244402d41a5a06e014c1448277207a3c943188a5f0bd60a4419782bf032f195c32c845d20be0bcc4ad40438c62010c872835d1d79010e81b805300860694187903d048a065c645826b200212540fe808b0ab207fc1ae846b0d39065e0299037008640f47db8245034a187c31881970b9609a42a98035003a0a3c8c087a3181249ec46e428f9e4a41d407e87772315065e0299037034a010c81e8245092a3edc187827704d605cc0458559057e2f343ca828f015a065c7b38131003a154a147c72d0c6205e47e380a31469093627b80af1b1907fe27b8321064e2f7c09a41a5808640dc029824d0a5a0a3c2e5826904ce069400c822503fe40f47db83151c9d0a3e1268fef0086093402990371c36187c296818f22ea0a2413b805a849b010c81b8053048f0c3c81e82451ccd081e83a82bd054205e43a3405b816a349c6748c1118b6081c40240438086016c029830f1e4a064c19690b302e201ba021c05b0a5a010c2e5822700320692021c053061e0ca4029805b0a5a40dc30f818f1e4a))) (q (q (ReplayFast.packedGroup 6 0x333400d8c36891b0e8c2608cfd00e211141ef8bf7011613746774025804a2fdc0438089029b12e45bc40618746130426e8cfc804b130467e8d01082e0e8c038803700c231cc012814d0d061a343908751088a0f6c1ef8cfb1b121334280848d19fd01862608cfd1a02105c1d1807100ce01940308cb9011e0e445bc8cef096600c433a872909bb3c7c68144b389662de226bcb79004633bc01b84c119fa105c1d1807100ca0f7c02d8445040208143908ced0f4204f40fb8ca905d233d2030c037098233f4680841700c2122426b80810186340c6c8831d0fd9135e1d184c119fa01c4390844507c60f7c67b8cfb1b3a33fc1d680e916f101866808143006e130467e8417074601c426e868300c21c84266844507b60f7c26b44dd8746008c5bc80330fa10e8e2608cfd19fe0e8c68144d79b1233ea268c10f0226405c65444c98ef633b2260c09316f2025c25cccb9096b03a467f4047808e0114102810f1e8e33b2259c02b19dd12be56b86488953187434943899f22384a06dc28f01b61cba0b5c27103123e140f3816b1f4a1d5412a82bf0dd64864194410d821a1c340b981710c1e02841c444a78c1e0e221a7c34f080d12962ee8fc50a16108a0e5c1cb1f510fa616d83e8888f1ffc052886e88233f3c4b443f5814a3a140b683f486ff096c849818306fd0fb616d8aec81a7079406984d687ab09e41dd433d902606444a7430390a2420c42d42fd87aa214a16ac5d7078d09462f684468473266406d898e83eb002c24a41b787da239a005c00b05aa492a005c00b195a0cf418e800b24920a3c0cc806d036e2bd473041b7867a0a3c924819900da002c730833d063a3c6c13c9215082207d4924907506060a6c5898aff094e08e417e86f91c1e40240db825111d62c3a17ec31d06062c4c16e829b05f90cf690a92491ba60cf4311861f1726102e0cc8af5024f049c8d9433d9e360c0c6ea800b0c9104a604c840a824f129446c90cd11cd002e6b8830320ea12a4091832d1e3607d4924826b0c8e1914865865f1ea63a8c6e9812723860a3c0cc806d067a485483a81270606048c1968091219604a432282790822002c38844a9a492191410144a7a002410a139c27104e621a2252c8d511b224b2079c06d01e5126624c8e66894302940b691928933443c1cc41df8b02096c0cf81df2125098613c8260892f096c248c1831671001e00382da835f093c0d78565054e305a0dbc22d036e40220bbc1770d8206dc91e4483801e04e221ac01f0869068618481a1073111e65b4822688e71a2c9128f8c88df0dcc746445b88260f743c341f183e208921c3c00d070e00d2220c76723ba193a21ec0991bb510e6021835724091096807804287cb0f944704423910a193220fc33f00261df220ec5cb0caa4602208cf5b22b60bb21f4c3e9065510366dd867088070c9479843ff832a421a1ecc5cb032a0d742a942cf87b20b4416743d987b223321fbd07d001106060c0880287eb36fc08f43f381ea1e321f6c913015620421f4ce3706510f96166896887b30b344ae43d580022e141048c3a878703dc4aa403f8b8e0f0c338817f044e088401f81e5023e1a7c73a43c38db21b8437586a31cea047c0f2803f1bf50cf6872833d06be0b4c2288d54870b3c9475b4359815e0d4c9014207815e081a186c30d1ed10c461ac80af090d0b4e2cf8a87211a27ba167c2d310e50a3e15f81e0851b06640ff424d8d5e3cfc2b742378c26308a10ec4f900aa401a0cece2519b50646318800901b73c2c15280da82f7143c8c740db81b6067427c83850c421c34318819102f62dfc86b417b81b606440b98171070a0c448c3817b181222ac05f8f8a82f7036c0c88173070a18840ce8693230e05ec14e824d00aa036a0bdc0db032205c40ce8311070a188434985350c620c8c404817b1c5e41641a58173230e08dc10e8406846f08dc870421d81b60e140ce819109f23a8c0958403090d064610e80db070a18840ce869310120c44189828d1ba23a0c6f281911c96132c8c38ec7179a013c3ca90210ede028c7199149249a0efc2e890c90e3e0b3c2ec862911d906467418ea306260c4448090bb09f204d4763840307fe00340c8428d833a036c1c288090c421a4c0bd83110c6214d416d833104d6013c7aa828c82f718c42b9828f02f62ea44a1410d89f217343868613077636dc6c08059026a0f0c086832c878742ec1c4864b1ddd0eee18489090d92411c76f864e870b0c0431882db1a890db68c3864e859f1c7c2ec8b4311f50a762878570821b1944327815d048a392408684e1081506860d08bc084bf33a468781b71a5d08763188f1c833b036c318853500da058c0ce825f0c4213dc10e80af16c10a3627b8bcd179e1e5438f87571fd6150c0518339192a363212fc63101b601b429a8163033a05fc87586570cb2026c82f85a11369067618490d704d2099c109865105e2057460481011c39058e0cc806c81b7036c152819d0356163c14e8de50a6e177c29883890bbe14c40b140db8c62036a0cec63101b60a7412f862109ea1c340ce90eb0cae19649218d75124d097e0ce90eb04be0a3432c921d116609bc314852923b20bcc36f86d90eb611bc332428da43a3e7a12fd0eb033a20641f685290c6202ac17982cf1101067614e828d0b9a3a9414690eb04be0db414e820107b6) (ReplayFast.packedGroup 6 0x3a52043c30f06590206021806500ce024c048808f03f20f4c004800d090602d44a784bb05fa241a024c0110aba40dc009854f0aa63f2c0248647180a003c006861700c216cc0aa8d8d241d01861838495241d0126048808f066101162c8864c805701941228956804f165c2334025882a0f8c1c180448007000c0408cb9004a33f40158bf7004e2de406b815319fe038c61b804919de05d408781211952018467a80f919da4654682801b199a075c0ee4061810232e40138b7901ae0c3c6f04049810232e40138b7901ae33fc0718c370f7a37840a9802b17ee01cc0128cfd000605d4192810f024233d48a08ca91d1e38e467681eb00363332013c02719fe009467e801319ee020465c80030146033c63981531b2a2a9c02484f900c233ec4f386d680c333fc0158bf707c227246c8880c8093028c0408cb919fe033c6398d95005604dc0f08eaa8057020465c802b025630dc00680608057020465c800302ea00345bc80811972054c63980cb00910096015800d0056020465c8061186e04ac0018d93004900ae0158cf7010e30dc67f801301c62de2043c02b003a33da041c8a11389011603c8b6f008900ae001802b07020e6c01a8b7880572fdc043802b010232e40418b79004601e401b832519ea039c1008ea90cf619e47068cdb013a38dc09d8685046a084c0dc409d84ce020465c82011d5219dc67a808315f205c48cf80fb046a08f410b8d050c9204b48c48433024630dc6808cfb013a32a207dccf500f200dc0408cb900061a0c09e814b028e34046398ca908623aac8b58509056e09e48be40e7810232e41928cf501062de40118079006e000c073810f0faa19dc37f826b200208a411f82450d0604f46768d050296051c68085a518e632a467d8be11d55039e0408cb9200238da015c08716f233bc5fb802b07c619ec38b87250f62225c10082051a0a33b43bd824b03f233ec2d18346810f2fdc008800f199a30dc681853b07c6021c382834908e233fa043c081197219ec3ea810f022a054465440838832105c68291891a0102060408c3701be33fa040c4b5001e2de2030cb7901c633fa02dce251d51012600a8c36808f0f8c52487d4804b035c5bc400399fe011c5bc800317ee02240748cb88007016c033800300ca012465c8f45008e2de467f84c119fa018c06b80e3186e030424e801b004a33e202dc4c119fa0f8c67b804716f233fc071801d186d0126280804799fe000c1d184c119fa01c40318087011e2fdc65c8521008e33dc1f18049021e044c65484d1020e33ec266841306a21f4a024c08717ee130467e804719ee0f8c67f808f197214840488cef074601c43ea86810e5205342254047808e33e41d183ad1bc9011e67f8047002633da023c08f1972021c5fb84c119fa0f8c74087250e0a46dc013c00f186d00966778ccd01ce38943f5400588320942001c003098233f4680851919fd000e2608cfd1a02105c1d1802519f200145fb80471972023c04a8b7919de000c67d83df09ae016c12b80fa8007023c5bc809519de000c2608cfd082e0e8c0388027088a1c8c33c87b1040208142644027812a33bc04784c119fa019c1ed83e3004e33dc67683d30b4601243618e0d003e039a024cf29003e3332015ce0d0055011e01b8029098233f41d18047010612d45bc8091029a33ba023c003098233f420b83a3096a2de40488cef045e08ac67a8ced00c21c94391870b0e2a19e40238cfb066e0f7c8dc842f078a124c65484cd18e60ba43ec404780e201942db802703f23b3410082e9099e0122013c3db177d000e01484c119fa105c1d180711a0a009c67780951972000c67d833707be11145de87250e46076438a82d4800734140138cef0122025465c80290746130467e8063008e02043c287210e92000c73f86608103009c67780951972050c2608cfd082e0e8c03880670baa0764392874b088a140c1ed808083b30e8c031870b06d6108424480c118e5011e65c8d05006e130467e83a3010617b46814027806e00a42608cfd082e0e8c0388255046217d422480830e4a1c8c3908cb91c1a19e409e87a1011e039c67a8ca9008e0f8c2824005804a33e40148d010746130467e808b011233bc65c800519f600f40138d05046217d4041402799f60cdc0448cb9011633bc0438b790052130467e8d0107461744013801919ed009e20b845b07ba03ec3928723177a07640e687050e2a08ac1a28027102905362fd8d0281cf2de40eb80e6800b022c67784c119fa105c1d1800509b9020626683d0800b022465c80870052130467e8417074601c439287210e1612cc04087a1000a19846548365091245aa012cd01004a123467d814d17ee12ce0458cef046208ac6828ced177e01443bd414d9a02130467e841709661a043948061029912ce6808025091a33ec25c8b790122023c6778cb9046208ac6828ced177e0f6c3f59013096512e62468cfb098233f420b850d19de025425c450d874608c411580611a0a33b43928bbf1c1a0f6c66d82570f61133e0898ca8891b130467e8417091a1c943918e0d0e2a19e4267814d99de0254048814c8a0312d45bc44cf898233f4117822b19ea33b42808bf707be1fac66684cf0a0b007c67b44cf8fa61f5426684cf021e1b14654402b8056336a280c4c119fa021c0448b791972340c3bf80dd0967)) (q (ReplayFast.packedGroup 6 0x5ee32d905109ea27bc82f8411208905d63d682ea82d712543688dc282cf196c08d8a8f0612193c2ef85e7208e064c0a38f1b05e226640b584950b06213c285816682d7057430f8fdf228a031a08dc65b0612193c2ef81ed0bce17448c582bf208e064c0a385350a5205ac49a817502f609fc7a586df0dc21dcc35190c90b52079417880f502ba17a48a2919f1e56213c7eb874302ca0f8408d417b830e23820bac3090c9e177c0f685d123160afc0a3800904da09bc17683bb047207940f785a902fe08cc6d5416b8612193c2ef81ed0a5214d432d85d123160afc8238147001208040c484951b8603d40b5817504da09bc17682390cba094c285805482eb13f413f86df0db21dcc6e386650b52134c0f28a751e36142c4cc862f14cd05ae32d884f031214a4184864f0ba20afc004860b04fe1b7c3b985a903ca3c6c5db89990c26185c2c182c702cf03bc53341559efa3e848b641538306078c85840798c7e01e20a8c4811ba626da03cc07913690536841895080f3195c4db404780f2011a0a1d03d05b504d60a380090c42196c533814d142a04d44cc81431b720b0c07783c10e72213c0f686db09ee3a8c842913f0b86354c54741358cb6299c27f8463028e0024266828f1f6e3c941c2830f1b2e057483a89c302a60cb40a884f71d46086c09a414d8cb6299c0a384cd0c4213d43868d29029a26647db8f25070a0c3c6cb8153a0020cb20a8c84f046639b20a6cdb9058603bc39c884f0db63fec88f8a8e828f002486f41439ada36e209ec0a5107904ee7108042826f0a3c0c8412d80160642095c84d106a0f04412412584f20a82091c28f05490486324861305d9035e00480d681f30fdc07c411589ee397207cd07d01ad039e4a784b081af0a3c1529167051e0a9443d82c3111102e60c981f70289026603e87a51e510166008838680ab0c5c082403383022112010c4f91ff600846d48ea31faa35fc0bd88a5006605cc0378c290326142c5c98166806700847f184f900b2035c6bf817b1b5238f421e826b230e3a52010c4f90c86173405c86930c3211b4030802100aa40048658b7f0066027c7d8913d05b6045404c918c80672dfc120803280ab00840308e3d0042039c2e68ffb0b8a02e4030819908da18640b9817100aa027c0df405580aa193c2f480f880ab0c3c8c3829d0ecd00866e98121032606b40104033967638d4763811520410086090829d032613e405c85cd0c861a4c03080e71ff6066430a856d00aa00cc010825d200246c408a8ec680673d6424186b100663dfa090c4f9017217342e280611ba6039c7fd81990882015409086b11f622dfc12e412189be138c32687e30845039e2e68ffb0b8a02e4321869300c211b407380f509be138c7db86510c9a0bd42e8813b024230a42168055080d04860b9804f2042101c051809906620afc09640e78f3613a48c386510c9e144409085e901cd048605c879b0b9a13a48c386510a22171432786430d2601842358ffb0332244423684f9231a01bc6e982bf048a030402a86b102420cbc59a830310b9048659a8850822b04942718406817317142e686431ff613e434980b900ca05cc027879b204203d4051812110da045409581231fc23fec2e685c50c861a4c05c879b01ea05cc0279021014613e4032812110da045409581fb114a04dc272864d0ca20efc2e882f5027604f4431886110aa43247b28e14827b13ac70a86ef0de21b743b9867103123dd4468413b90ea1c7c428886b0a5209cc1e44137a042028c07a850b09c23c8c2038e4906620cb415f82f5025a21c4434850710a104b619782810db21b9437582e310fa0a8c44641238012048a095c79b009e01941878fb72166138472984068247307443388df112a049c43d8889081a0992090c1ad207a078480181ae822b02e4032879b009e13e4452817b022a0264941840709c2194419081b8822b02e40b9804f2042003c12e40b98c7e002402c80b881f73d5409340b989f205ec45291870b8a01bc8cc80b91ff62e4c07d850b0c9e093c52f825d040e038412f40fb8012194c7db8a5f21ad02e627c817b114a01bc8c391990172039e60e80e6817313e40bd88a500de461c8cc85c50b9a3fec32784a91ba612942e88d7b14be463419682d90f7a02e4469865b118902e615f85c50b9a03ec438871f10d2214443b887910d6079c05c857518f903ee2e6832f176617140c4827f0dbe1d6c3b980fb1efa235c3dc8e0081f7224c4f2889081cf17142e686431ff600245c9886711be235443d869302d6225206bc1e918f2173475987c31e9a360411f88a50dad01667fd819900b2173475982971b0208dc1e588a50776467c1248222819f18fc2ae80431dd20bec02480cf0ba2039c06b864e81cf033c2e8804904ba456c32740cfa06e0124067825d01f2039a067d037019e01248658a5f06d240f481c40e781ce03ec5d881cd19d503ee0ed81cf16e903e68ee824f061e1fda073cd331716075467040d7848640f419081b30371033e1aa8fca8103172c112404980260122030c63f0011012600885530c8e39742ae8fcb001a18fc021854f0c2e012415f90370102003c1b082db019e0c8c193806105da035c0bc8d8c81af253c06b406180c207f206bc1650c2e0bb417e91bd11ce244c40888ff23aa2a2449040cf85b6021c04ec26b0486) (ReplayFast.packedGroup 6 0x1f2c10187ce807b00f401c8fbd1d9d040631f87ee807700e401b8061026e18fc3e381010f9e17cc37986a300761ea4772820d24121f6a01dc0610f8e04043e785f30de21dcc38e86cb006e00ec279812b0fe617c476d87c10ff204343eb8ed50ff504ae030861f0255040603083090e4e040c3ee815b0f5204047878eed114a0bc432786cd030a16dc8ce415b8f8e00e401b820d24121f6c05590631dc904de0308039006e1fbc0a281370f4e374c6e087c8826f1874030812b841a3f52092c011074d048632c81910a6a08040308137028a0c740c485d90f2a048432b80610c6206640418f07099649440364121863a0a3c31e86050c023e4a079c30516b503b60f08144808b012c1fc804480970164022863f0b8e018405e822300c609a402582271bca007c00882db01ae0cc46d08b8c808b18fc022859503fe065405e8de5008a01642ca81ff00c2007c00880db05b603b2022c04509ee018405e80590c42493c386845105a6164c06b82db1a85011605e859508a201642348595017a04840b7875300c209ec7198621008a035c16d82d3195e34fc62380f30255011630d8249003a006c00a800f083a087c299826903a60112090c0bd00b2001c8c540f3814a0f0c4a040bd86a63bec00d80bc819f064476540bd817a3a0c77d8269001e22641dc40bd9d36191c77d8015044d016602c80af803e006c77d4059815e01641ec80cf0a661f9a02cc05908d21a2474980af12f604843c0904f1e5e41d432382ca80b30f640ba80cf015e11a431080bd024a05e48068485192a191c1eb81ff051e01640c584510b260b4c0ad8d6104ba03ca0bcc125019e11a431081790317159481e4179824a15541ec8175017a0a3c310818b00da0064228859305a6056c6868ce71a5a05dc6074125819e1f9c1ec80af0a6502f623480bd0c8e481a05ec3d9019e02bc2348621017a00541129181215614cc092856705f20af2092cb51017b007405782cb1d4602f40928015044e38dc7804125855e379c2048124828309fc0d740ed88a22e32067c279015e11a47978647086a3bec00d82ca815f06e42e3801d003600540578e8309ea03b420783cd08f102be31f81b902f2007400d85c70c2e00541178227001e11a4057843b0b76033c1b78f531e79033e25183b5017a46c2057c28f00c205e413c81b9003a006c057822f03fe003c0a080ce8373171c90481b902f2185c23482ff0b8e362477d835316661c020dcc43f0372006477d41b988d20bfc0bc83f903fe08bc11580610b8e06e41138efb04f20a3c23483530026033c24f84a3017a0aa4724838e845f171c904422b88d2259432041e383c62092114c27f028905e63f3817904d2088a0bcc5c71e6216d481e415b80da49541698451175a31646a1832701ba331a067c9d9128a26744ef84a110450126067830f02b614bc296861706aa40f47db8dfd1b1601241dc415b86aa065400d8efb207a3edc0bc84fd0c7e05fc30f828f13d2452c0ad861b04da09e4114814704fe1b646e3822f0456238c48989e3124108be0418a4713c629d2115c65b07de417c53588cd092e3a5c0f683bf0b863052114c26d00c20a3c18e8301179a1e5436d827f21d5088e7238c29008a1794604421b82f21e2a10bc0131849084e5688648825f04bc19842078026121a102c157241d07ee13b911e83ef05ec03c414983ee02d41bc915708d205220fbcfd9016907c6007848683d7067c160800283d3096c66f41e3928e28045f489a2834b41d418b8f1b20d605740d2864e83c3385c03c40858bf2076203bcbff010a01dc59f41df84de1e7a0c7c527031e061c2bd8f92814f111c05380a90ff9077613789e483b318fc0ebcc1d11c1017e02f8e508133073404c41bf8582077a0dcc5c703e106ce27b83108137026c3a141afa1d625a202fc5e100bd056e30c815a83030a9c149417b8156118407b8e6d220a3bc20bac2d70c8105ae890898a82cf0ecc4a84145a1d618fc4ae40b98bbe40fc05c412188d20d6208dcd290cb6262c0a382c103be14e408c83ef092e07b49068d29028e04641f782710f6e046c17a830f0c96262c09086e705462964511924d028a1b64375916d05c207b40f285310e3105160a39093119904860a3811907de09c436d86ed223e45b41708a7b03da07940a2411b828e1edc5438d2902320fbc32785df03da125c46641198326051c18490470c9e179c2ef81ed02362a1c0b3883d023234a46e1816b131623340c1909306fe1b7c020875b0d9628243e690e314f607942e4858309b604820b5c3090c9e411c2ef918b04f2094c880850b0209046608d8193208e0c2432785e70bbe059c41e918b057e051c0b580f502ba467c7eb8165014a046435086dd1f1a0a1c4c5817f03dd05ae184918b00123f0416d416783da0c2432785d109fa12548a283bb01fa1454288823705e22964535874303ca252c7bd411b8612193c2ef85e7208e064c32d811b151e187c296817b02ce09b417682ef0c6a05ac8a2817482f7196c0a3817f02f634a40c188e082f7196c08d838d151d059e32d811b151e187c184864f0bbe07b42e8918b057e411c0a3827f0dbe1b843b9873302ce07940b58fdf02f6308c81887431aee29d20bdc3090c9e177c0f685d10b52181c32d811b151e411c004817b0e8635dc53a850b09de299c82f84111e29)))) (q (q (q (ReplayFast.packedGroup 6 0x411c8c58e1d057e0694053815d03220bc469b805503fd01ee18c857680ab165432b8039908643ac1798a388027004c81e80ce804b0044735809c8027004c012842d2091009600980391bca3a9c14f40138072022c02a80130bd63c9421b863100f6379403080db000e0092009c0eb0026178c8cf820281d7015401c8de5062633cc1be841e811709141234055885a2da402580ce802701840098191007237944ed8659032226340a28a5b1246261c162863d0f2a1b6c84988c480270154009804b9f6e0c3c025832c8027379401c8f2506f2022c009833e81173794792803906f21df2012c025071d015681e86fb1e4a00e46f28379207a0914792900125061df2027d18b001609e41454039819e3794010830f207a4854027808b0212015415d82bd05ce132c01c40558042022c90a830f03260152045cfb7062a062a02acde5099604241268039863a00e2027cfb7242a0c3c18e81930042413c6d29075049a132c01cc2df0cb20542010c039019e008402a80610072036c0b3850b02ee1e5436d804f03e63c12027c061024a05da010c06101d6013c0b385110a1e142c02a86310042467c0458173230e01bc0ad90d70616072c036845700221a3c04ec01f038d022e0308e3c804318c4030808b004205cc71d90b28043022c03080eb0072058c010819902ce14442878631230e01bc00990d70616093c1a6408b96fe0184075803902c60084279809d0116007409c41f3814607ca075c039037d013e0b385110a1e013c050836c809f059c027803900c205cc0df80eb04070cb4094c30f019d03ae1348162809f13cc288850f01d60f3c2e285e50c9601bc859804f025106fe03080da82cf3edc0c880391d95040e1a5840680ab0c2439381030c6201842ac864f05b60c7413c826100aa14f459485648247048c22e41258f2a049422e407580c214f403a41258e5a048e31888a720be409c875410da48643ac22e82c502ce379207fc1ab00c200ee30181be8073081c30f8631041a00e42798ffb1faa03fc08685490b862d2c00d8f5d0182049201cc061040e02d43188215042e00e40918c4905b605dc01d82028073081c01c42178c62086c070403980c200e210ac20700c200e41038631021a08340bf806121d6254416882871e923ee437183390f3a2d2c31e4039807243aa106c61f008613c472d4207a13e10e203ac2a500c201d45e642038f2a1b6c0f9c65901d9014e315805283d724f40cf887a83d319447228c1e838b0c7c70f8650837f43ac5dc838a827704ec0df828f02ee1e5436d8e1304fa0a1c32b893e827706fc296813b038a05dc3ca86db02fe0a3c1438e130cae029440f41c5837e05dc3ca86db0a5a04ec0bf81c509ee0a3c7a0835d03d107160bb87950db606fc296813b051e05fc84884f7038907a630c826d050612120dcc52d0371074e00880130aa106fe15590ea837b440408241b9832a3bcc02141ad86aa3eb20c5c10720e905de32c8657063a0a3c5e68f071142132c02c8de5124e01240908a7882d3411c6e18103092a14540834037806e2e620a7ca13120e079c4d1412f842a04ba078c0790cb20fba075c4a71b4d034e3758dc701ee034c76e40e7a446190c0a740df8caa4572038c18303d100d601a80710c7e29d2053d2291fad024e4aa8a4f13623f4c51440758cb21e5436d818a80e31964534404d84c607fa023c309009a0e6201ac63f0cae0dda014c1f5040500960128035011e330c0488d2b00ce01940068c0b16220044007902319c631341bc855502ee000c06481ad190e0acc24d8566804b00d40478cc3012234ac0498d4300e200346058d3d00521054008800f0026338c6268d3901e232841048bfd004a226c023825902d1009e4a7831d0679001600881bf014e0e040068d91040206e4009800f0532009c32385cd0b8e04e40368207129e039c6268c31188200144af818720da28341f08c44804f00340078299002606e40df80a71b22089403a80df12be02940548027042e2a9c036803281bf037c6614027804e074203acc4d184e30c462481bd01d6000c8f682b5065500166268c27186231040008c47172606f429d8ea900ea0f8c2aa800306661a0462187292006001462741bfa4aa0cc2053c1bf1b22076400681d3066209a413380110372004c007829912be07ac1d781f3014a02a4053806d10062a9c45c40a79c0e085c05341f398623104624853b11aa0c7403684c51ae61a544a841eb85320cac0f58c311882311c29d85ed189e366c62588c483d7029405481eb00da200c45c84f7027107ae2e687b5043a029a0f0c16d184d06fe0df81d39986003c62680df81be35120dfcd91172606e600880131f95068640e8803102206fc427418b828a25ac11441798cae3cb20b7c5391322222449e896d030e0e24095415b83260a7403740fd81fa3ec2026c309034207cc32890d1009a0bc40ae80a0826f0b6c0f5412b8af641ba086c0e121ca366478880491d5504064a388170082239a025c2911d7d00de01b85ab0cae00da01ec1831cbd00ee83a84db20d500e60548950806f040401d863f0fc201843e3820d007a1f6c01b816d021900de01d81010c7e1f8403087c7007a1f6c1068039006e012c3ee846309fe1cfc086cea30f51012e03080f9020200ec31f87e1041a1f1c01b86211d46012c3d483f50942) (ReplayFast.packedGroup 6 0x187406b861f0c1e2c440028ae506562e4c552804b06e2380c04e40818c3a035c03d861f0c1e184c193832516222e4c1b8856f0f7a0ae470c40278c3a188c06b86450c3e18843218027064e2c44576895f01120742013c61d00f61884070861d00f61914310862315e6005c008801b22f60304013894f014d019e30e862300f6187c03180670122025413480810026049c5718a9f0182022a05fc56f172502de30f861d0c4626e44a08187112900ce30f861d006500ae30f860f0c3a4004865826b00ea00ac5c940b18c3e18745ed408f831248ea03dc06d00f5020630f8623233e066203dc08100f6183c30e862121de43940478b28815b02b454d8a9d153e006c68b40ad81162b6457180cb00362b22045c0dd01a22b1400d8ada810302040568327055e022c5738ae1015f191432180d101922ad400784ae8117187404080ad063a0abc193861f0c46022c0cc87bb024e2b8c54f80d115b5022e03d8241011502b603d80810c8a187c307861d0c42190c3118b11063a257c2c981d106e643c40548213016a0c348d8800f1e69029e54c80d11591027606880bf15b90146322861f0c3a18843218623016a0142047c61f0c1e18748778592810301ec0408267011709a40d44089803602a410940818c3e187431181990102049c1f640818c3e033a013c61f0c3a18843118ae1004e2b1203dc61f0c3a2e4c0368b11064233cc009807500da2c441909129233d01d630f861d0c46102a036c61d01ad01560938aca80a30cf4109402180423f5a01dc021218d00e60228168804318fc1848003004239e401c8013023201ea01cc02100060c245bf81690c7e01841ea90d68043411c1848003004240f47058279020a06f40c281810ad207bc102801f0fe1008631f8309004206143274021861248a403083e88007000c2ef864f0646364400185df0c9e0c8c18482f516fe48340c98ebf242a004c0108173028e018407c8165007600e40f1924d13f500ee0308165007608cc4cc8a87109e270c1fa803f021500ee03080f902ca01449268d35198231fc01d908a80a303e432d883d004a29ac8c98078804303e42ef864f061248340098223231a066c01040439302299c48c81dd14b900ee63480ef17dd00e64b88a0901de2092012c13d0289008622882d3096e3502001c01300c235c431f80211726009431f80d71ae218fc0108b9300720c2418783250ece004c29c8061162205bc001913f033e07ac0ec88d5065e3b140bf926d1c6204bc00a8803014a3132012c199024e03e467140218c7e01840a185e3211200942f285e300c218fc16d8fb702ae3b246b88b93064e004c936812701422fd4673808f02e6031411d825d1eb602da009c01300a20654009805100aa00ec01080431ff604247e5801300a200640408455206e068a01dc03b00aa004c028924f0b9601b40218e59044e100406f406d80a20654009403b80760b9202ac2b100770144009830f007609e436481b9093100ee009805100aa01b414783d9007501b602a903d061e3c940098051249e00842f2806d07b233cc4e7406d80a2004c90a852f00aa010c2e58fb302fe05dc3ca86db051e00843188061070a071413682290cb6050202ac01307fe0146009802100c201547fd806d00ea0144024828f011206ac88b809c80a3008400980551ff601b404480510115022623a801b01110146009805500ea01440108ffb1d0600d407c80610c62196422e905f03ee43aa04ec631032d022e03081ab021901d6009805500ea421a044c5c909ea10941ab885680eb05fc028806d035601d4028806d002601547fd8021027605f41c2406d802601547fd802100da411c2c18daf0b923d42036c0550026187c29785c9182a406c92940558042022c0288013008628fc0308d19035605fc044807510fe01b401a8d1500aa11844a8408b804201440098043147e018468c817f0112022c15280fe811702bc29e40898042004c0218051147e34640bf828f01fe14f4024820a8077004c021817f007501b688b80fe80ab010c0bf863121d607b4921839702f100ee0d58061060200ea028d18b0026187c014839c80972b9456e80d1154900e65bf83288027033c01c80131f6e012c0b8903d02e61b34792828f231217a47d4806d08ae009601280110161012e01c8013207a3edc1878f25051e0084045914519e60574757806d0036005c0f4403982ee1e5436d8013051e01840fa80548027004c01c80cf011240f42f2830f013a33cc025822320b2014479585b7069d0276067808900963edc010838502c20c3c722831d0c6201842ca80b501c2326c5b88c5a8113033c0bb80390f2a485418e81ff02fe1d5c7658f1702f100e606780391e4a40f452f830f16b6399a02ac659009b045c0a28e1300f100e609480390097196432b8ecb0242249a01cc03919e614f40d58061037e2f343ca872d009607fc2ca81228097194401c815702c206ac008801b074900e632785e70042004c01c85e9233e0b9419683850096023c0448373013a013201cc06101b6058c02a864f0ca206ac01080130bd2029c7418657015a00e453c84bd147102b60908458814f0084056405580aa00840538dc3020e01540538dc306121d3a053c12d1d95015602a90470a260c2428a919f065a00848c58631020e458a02ac309073206ac01080610a7a)) (q (ReplayFast.packedGroup 6 0x1430f861d0c86188c0118b931eb62ad4587802715ea08840e68c1d024d009e002861f0c86188c03640238062008c025861f0c4606640134023806600c400e8569156a2c9459680230bea076407c81cd16222bd4743801f002e37d40378b1915862c4c57083e3029600da025c031003a0014321907f1bca0edc00f8019044d00ce0188005161d00c600e80050c8a187c321862300662c2c025801f002e0664582840f157600c4798404b809600140198aa30c3a2bac0ea81d680970014019801d0bee2c2a019c01d0066012c2f785fb164e15a458d83951bca0edc00f80050c3e1874321862315e2006455f822704120a24093404b8066076c0284033803a2abc2fd80050c8a187c321862303b2073c54f80170332007c2078a971e622aa4018d1ed07c60c74058401d800a012c0338033003a0ee40188aa315622a7c04981cf00d500c60338033003a0ee4025800500622c345758b0503aa14ec035c61f0c3a18845c988d5116a0dcc5be403180ce00cc00e83b90c3e187431081db00622e4c1b984ac80a318740eb403180660e04025801d00fa019c0ed80310ce61da4331866d1be20ee45798b170a760144590806b00e601ec2f78b2b05763fd42d18099160101ee30f861d151e04fc18e81b5160101ce1c08555238a16742f78b2a80d7012c57980670c3e187457e8b930aaa48fa028c04b15e6019c00e8b170a7600cc1c0807d03b600c43378703077210a47f3833515820d1404683db08ad0076019838100ce012c1d5807b00a201ac558801d00e62c8200ec005161a2bcc321801907d6176c04a801d044e2b040ff809680e700cc0358ab1000a2c341d58b1d00ce1e3c2aa809080d700cc1d5808900e601ac042808080d7019c01983ab00e60224035801d15a501ae30f861d00d61e3a040c04b00ce001430f861d160e2bac0ea806b1d8501ce04480330702012c002807307b60fac1fe8aef1612020455e407380321884044804b00ce00cc1d5807b00a20e04002861d0c86188c1138073003a07fc04e8aeb15762b3c4a68101011e06da04ec04b03fe190c00282270c3e1874311809d024e2ae204ec06703b6012c0ff861d0189025e2d1861f0c3a18843118099041206dc5c085b9159901ce0398005021e02545778b09157a073c0188e251ca90256322801d01290226025806700660eac03d80510c8a0224556801907d6007404b809598ca46fc09c40518c1e093c2b580508113025401983ab01123c3404a803307562aac0258a9f000a2a8c1c080670c3e187454b8097021e395433d870b00d647ea04bca9f000a2a8c54b82090c86089c310861d0c4600740ff81b71531025601983ab15560cdc20d808900962a7c0028aa300f60e0403383db07fa2a5c3f5867b0cee1c2c37f8f2723f60f1c55b85550b46093c2f540338066019a049ca9f0a762aa2048c05100cd01ee033861f0c1e187405f40679e66019c1c0804b156a2bd40028b0f039a01f4018866f0cf201ec045808d230d022e57a8005161e187c30e86430c46089c5618127051a0f6c3f5408995562ac430786130c3a190c3088427085a10ac2268aad0b762acc24f88b10a7a122c60c4067956a2ca432286431bca019c00e80e5095d0216002807d00e600540728ace810307340ce87ea80e7001403e8073157501ee328842b0096001403d8b19156a2c3c57a807d039a020404b8d8f08ae0e041ed80310cde19e438187eb15860fc45918335068619143218b2908e200542574081800a0cb203dc04b000a2ad45878af5162601f40e6807b1b1e3afc1c089e700620f6c1fe866f158619e43f5407b956a001458781cd0c8a190c57380191586007405d84ae8097007c0254075800a07240e18aa280a3187c30e8b92809701441dc804a80d715545c9405180f601d40258051156201ac00d8ad480d70e0430f861d172615541b9806b01962b7a035c005161a01bc0618afd053601aa03dc04b00a20ee403d801b01ca2a6203dc01b01d2038c06c861d0c422b14564832301c2127432840758c8a190c03a801b095d01d637b8b2880df001430f86430c460abc8f6806d9e620662025cde500662ad4033804a80a301b45528051162101ae0e0822d034e38fa028c0051606076c04240338c3e18742c940058066001430f861d24aa164c55a403380d601ec01991fd00a100ce03d800500d63674322864300de00cc3c4406f800a187c310835f00a101ae0028de500d62c7c1c98b2880d700146f283a9072a2c72033c3a9073e2c62028c0051bca01ec30e86210956012e58b83a1165100ce00c84048057187c311802795ea3d5403a40058026187406b8613004e01a40358005064e0c941c8817105720142002c02700de187403380d7005600cc002832b02be012a019c61f0c3a18840e8862312be02a403d8645064200cc040800f016a02b407e80b71c2e1b84399808915b22a740ea80d90115022630e80a9016e385c37087330c3e022454d81d501d2022e46a88bf0a7611da044c0d501a22ac2040c61f0c3a18840e8862312be02a45648ac501aa2b52019c61d0c460b6c30f862103a2257c05486450c220abc0ac8161020a3ec427385bd016a00cc56380f7012501be30e86230c8a18843218ae7015e2b840ac8fb1016a253c25740278c3a019c30f8623004e049c133806f0102022479282da8113) (ReplayFast.packedGroup 6 0x7406e8b930a4e002431f80dd002a03ec29f875f0dc6005a00ec63f017625ec05180bd002a045472e8647022e02fc068801f003a00cc742807303062e1a019c0f9050d007e2978fc2803b25ec051863f017a003c36e80b10136036c01c80410065005e06e80b1017e062400b82850cb60ab200bc0dd015e06bc83b806e802b05d4035846906ba1a74035804900d60d7400b87df0029005e02c804e802b01ac1ae80170036481402c806101b600540fe81ed08a2029c03e80b101e2010400e401780b207f40f6806b06ba0184147846916ba12142288647022e048400f852d1ed6154403e8017167a0aa40e9848e803f007c06c4087804a196c04f406b80d602cc088406b8c7e01640cc806b09aa13dc02c8469009e2ddc4ac404f9e36002c02780f303f101ae26a84f500b213dc03584531c36021a035c4d509ee036c04580dd00d6062405f408b80b202c2035c4d509ea016427b8117016203740359075051e022c03c816d014a047c6df802880d703dc5f380d5008201ac048411184ea1ebc77d40e7805a076408880dd027201dc13881010dbe1b643ad86eb025602ec90a81930bbe193c17a82e103ca2d240734139801604e40374111805a060c049811100ee002c099806f011a424c36f86cb19be09540104111805a060c040809302021b7c365871d000604440468db30082083c0f28e77077e0f9c291851f17e1044613885c301023a8c088802a82330184067411182323dbc82e40a18a563ebc7d540958ba217a405080bb1f0207b203ec9050126044404a810500f903660f680a708a234946b083c101b104e60c78687017504d606580888267462c1ba81f507aa0184018803a825f025c092c65b0139047e6ec8125023d04b60c48f9300510496092807a80b704b402d847a824b010403e401f81f2007c09781250cb6231a097c96314fe212425089bc803f007c09781d8806b04340708034805f00bc6f2412f8b0e3792096c4c31bc904a62218de4824f0d8c6f241258b323792091c4cd09f5048626683d6806b139c01a411d89da00d208dc511006904662798034822f13bc01a410d88da00d2085c0f902a5042607c8294820f03e4248410581f2125a081c0f9168d004600881b0820303e48a740ff81f211ca07ec2cd06cd03be07c91ac80a301441ad40eb8b9606b2074c1fb00fd03960c48e130dbe1b643b986eb04e20552070c50b006901d607c921d1c2601d2036cb9b03ce01b206fc6ed0db6384c75d8e748027004c91c40dd8026131a019c013006500de0098036804b004c01240db80262d3a06cc013029d0356009810081a3004c0d040cf80260f92065c0130235031600981188187004c09a40c1802605aa05fc013028d02ee0098538816f004c4b340b1802634a2057c0131aa502b60098fce8157004c18d40a780260b4a04fc013046502760098a668133004c4d740978026296204ac013128d024e0098a148123004c504408f802620f2046c013109d022e00989408113004c4664085802624a2040c013150d01fe009898a80fb004c4d1407b802623fa03bc013138501d6009896c80e7004c478406f80262662036c013112900ee16d803a80d7035c250406788d600d202ecc8b12a1012e27c804a804f009c01a405b8676379202bc0ab1de100a60c48286800b00140144051800a1362025c0051cc1010e002870c80630014611402b800a1922007c63f002601840258e8300a21ba400782110061003e74186e9006a01440d98147001e010c2e6802a8087010c07c8b4f219a34a41f7859b03d90156002913e80a3004c08c8031869613d40f88030808725844c88a7b14ba03bc42240378086254a007c595001e1134227834b1d06374c01b804b0dd213d40f8813303320e147db80131c8a05840938b5280970d2c27a804b213e005c1d8404b8696481201bc0b32385003e374903d101200dc007834b077900de1a584f51d06121430c9125020600341db868f0ad2027a019c6a1023a03dc1f7403186963a0c731402b869613d402b9060804f00147ea402389e200d2008c5c31ade004200fc57f1bc900760f38bf880330d0477182c880032f140004011a3da48b2002c0190022007407280130032001430f861d0c86188c5798127001a089a00ec019001e190c002801d044e004c30f861d0c46015200ec00d0033008c0028019003a2bdc03a8b0e803b0064011801d03b6070457f401d8032008c5508075156900663118019002e007400f861f0332080401180050c3a075c01380770066190c322840f0c3e18840158afb162a08b42328381031900ae2fd8b1900ba19bc33c8ea91585009e0028b0b15462aec582805b00b90066011801d000a187c30e86430062075c0138b0b15462bac57b802b161e0804113858b00fe14ec00c8b04804f1874011803103ae00740138033955e17ec55a40278c3a008c01881d7003a009c57d85fb15fd009e013861d004600c40eb80330aaa007430f923f0d6637c433c866d1c7e162c592808b00ba006458c4033803a2bc42fd8af4806300c40198a9f03822ba2019c1cd05ed00c60028aa315d606ec57b402b804e1554011801d000a187c30e825d03ae00ac2c580310bf62abc57d8af120f637b491f40318c3a187c311800501f62baa013c023003a001430f861d17262ad45878b2515fe07042fe81d68047))) (q (q (ReplayFast.packedGroup 5 0x5406e4025812600840168041003a079c0ec803d0201008600e82710022026c32d80db016200840f681d90202041c36f86d904aa1dcc375916d05ea193c67986512166025407040218232039a00fc1250021004e00380110186045c0338f2e802302040108025249e0074030814504e200440f68091005e02ec2e9852b0066254401c809700260f042308c9f014213f47db807e8027172c030814503da009c07080131f6e007c03f4039a49e174c295803312a2172c030814504e2117c31580530eb21b643b88f81059e009c8cb808e8067001c6458117012e169c047402f804200942968ff700c200840128091003a051416e895100c20b3c05480ed0dc203ac399805a804b00740308145002207b406e80890b1a0422010c01103da00740308145010a0414044401181ae00842e380110bbe2ccc8e98050802301840108145005e000c00e8033012e0044792830f1f6e0cb427e919f1fa6046c02e8463011e00947364011811202ec030814500fe004409b403380c2051400185c7003a001c1118e4700ca018c134832d05ea0c3c05d807f0c5a02240608d8703be1b9c0098f0901bd00be00e80dd004200bc00380ab02060222017c27100a202ec0778088804300740108271010a00bc06e89e50176485409a402f804214bc2e1802f004e00cc03381171b7900ce0428091011e01040098000805f02e405d8021010a00740198097011209c412d85810216032c024802e806700842e18091003a09c42318033011e3a8c0a64033810a034c3638071011100860308144800314bc2e18db30001007600e80f100c2001401d401d803a03c40108267018a15da00fc0ff0111007602380f08037008c0214019a252406200bc2791ba604cc83a8f1b002e086401590470c6a031a00bcdd3026607ba006c133001900560c48341050a41cc370873300310036027801500de001c82e80bf015a462c00682bf01063db200ac0050cb604d2006c0e1208d002607281ec800f18fc00380090b2618fc00380dd00120054234800d0d6a011405384f501ae005c19c847e802f007400d801703f604a4037401d805a04a4042401b828a04a40d7400d801a006c0048450803718fc00380dd1d4a17341fd85c5201a07b405880bf0146035c294812c802f05140748084801b18fc00d40078c7e002400a80070c7e035c004801716ba029c2288c47001a2e440718d40801b00247538009001a18fc06b801716ba029c22880cd188e005465f80c919063aac09880868037035c6a18015001218fc003401786ba3a6c004801508d213dc23e801b113e14b40598148801311a400a846f12f6028c31f80bd0176) (ReplayFast.packedGroup 4 0x3c405480d70002385c36c86eb025e000c05480d71c2e1b843998f7902f6023a009d05f0152004406b800100c2004c0478097002a01e407686d90dd605ec001c02301c2000c01a40158026004404b800d00c2462c00b82da802700042e4905f0152035c0099047005613f40118f790e561cd46e386e321ce03d48508dae8027417c25f80a90022035c00080f101b6196c4f0816d013a008c38380f50069004682f80010022172424480d71fa603c41849083208e00ac894826d18024064011401181ae417c7e980f10152035c06e8f730e6a1b8c0148489000202c418480c50036411c023801900d2399a000c0110cb60002001c3f30ca1000603080cf00c2004c000801d035e3f4c82e4001803a01840008015035e027400f80030b8e088c1348331065a0afc17a80211e9a3ad487b40218002007c0018015013a088c134832d05ea0cc415f80550026417403081af01260074008808d015a048c8cb803f00ae043407086df0a46044c07a871d00420f9a00fc01500c2033c00f4021877e047200fc1ed003a018400a81af04e2004c82e809d01260b74000801103b203f406e85cb01523dbc070802704923edc328808d016a100c16d81e0802b196c0084001803e02fc008865b0042043c00e82710026024c056802d20ba010401281ed0002)) (q (ReplayFast.packedGroup 3 0x14b42e48fc308e900260038001000613d4021891103da003c030819901f6164c66c806d000e07b40308001000613d402180fb01ba003c2c98f850eae1e0c3af86e31222066466c80b701f2042403a804d00ee01ec1878f95025217fa003c0010006003c002800700bd0016002800313a20002002c06100062e4c00084f5008603ec0cc80bf017603742938001000613d4021853f0ebe1b8c030800f000e03e4709837b19ca049c01b80050131000e05f80d70002000c09980f100623fec02580b100120372001c0030026004406b80610612031481f912901760054023800b001a00da00ac7f714be03ca001d05f0022) (ReplayFast.packedGroup 0 0xc7e000c0028001000e002c06280088017))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27494 : (runProg 6 (evenMask 217) (s27494,get4 s27494 0) p27494).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3076 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h64 h66 h69 h76 h84 h94 h96 h108 h112 h116 h120 h123 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s27494 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4914 u84 84) u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1076,Z5730,Z1076,Z1076⟩,⟨Z1968,(R Z6988 u108 108),Z1968,Z1968⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z342 7),(R Z5092 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5845 u112 112),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R Z2185 u108 108),(R Z7244 u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3380⟩,⟨⟨Z635,(R Z5255 u120 120),Z635,Z635⟩,⟨(R Z1579 u63 63),(R Z6478 u108 108),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2423,Z7594,Z2423,Z2423⟩,Z3632⟩,⟨⟨Z868,Z5479,Z868,Z868⟩,⟨Z1818,Z6818,Z1818,Z1818⟩,Z2673,Z3825⟩⟩,⟨⟨⟨(R u66 Z87 66),Z4977,(R u66 Z87 66),(R u66 Z87 66)⟩,⟨(R Z1124 u94 94),Z5759,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1995 7),(R Z7064 u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u1 Z402 1),(R Z5134 u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1363,Z5978,Z1363,Z1363⟩,⟨(R (R Z2238 u108 108) u123 123),Z7294,(R (R Z2238 u108 108) u123 123),(R (R Z2238 u108 108) u123 123)⟩,Z3454⟩,⟨⟨Z679,Z5290,Z679,Z679⟩,⟨(R u96 Z1637 96),(R Z6658 u108 108),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2472,(R Z7676 u116 116),Z2472,Z2472⟩,Z3689⟩,⟨⟨Z938,(R Z5539 u120 120),Z938,Z938⟩,⟨Z1834,(R Z6861 u116 116),Z1834,Z1834⟩,Z2691,Z3868⟩⟩,⟨⟨⟨Z267,Z5043,Z267,Z267⟩,⟨(R u71 Z1161 71),Z5781,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2044,Z7129,Z2044,Z2044⟩,(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨(R (R (R Z541 u67 67) u73 73) u76 76),(R (R Z5165 u84 84) u112 112),(R (R (R Z541 u67 67) u73 73) u76 76),(R (R (R Z541 u67 67) u73 73) u76 76)⟩,⟨Z1396,(R Z6086 u108 108),Z1396,Z1396⟩,⟨Z2256,(R Z7449 u108 108),Z2256,Z2256⟩,Z3519⟩,⟨⟨(R u7 Z713 7),Z5338,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1729,(R Z6727 u108 108),Z1729,Z1729⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7759 u108 108),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3735⟩,⟨⟨Z976,Z5582,Z976,Z976⟩,⟨Z1879,Z6891,Z1879,Z1879⟩,(R Z2771 u125 125),Z4247⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z5067 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1206 u32 32),(R Z5808 u120 120),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u57 Z2089 57),Z7192,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3319⟩,⟨⟨(R u12 Z560 12),(R (R Z5190 u84 84) u120 120),(R u12 Z560 12),(R u12 Z560 12)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z6226 u116 116),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2336,Z7521,Z2336,Z2336⟩,Z3569⟩,⟨⟨(R u71 Z749 71),Z5406,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1765,Z6779,Z1765,Z1765⟩,⟨Z2637,(R Z7835 u116 116),Z2637,Z2637⟩,Z3784⟩,⟨⟨Z994,Z5693,Z994,Z994⟩,⟨Z1931,Z6911,Z1931,Z1931⟩,Z2863,Z4643⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4926,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1088,(R Z5736 u112 112),Z1088,Z1088⟩,⟨Z1973,Z6996,Z1973,Z1973⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z362 71),(R Z5100 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1316,(R Z5854 u120 120),Z1316,Z1316⟩,⟨Z2189,Z7256,Z2189,Z2189⟩,Z3386⟩,⟨⟨(R Z649 u69 69),Z5268,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u127 (R u96 Z1583 96) 127),Z6510,(R u127 (R u96 Z1583 96) 127),(R u127 (R u96 Z1583 96) 127)⟩,⟨Z2438,(R Z7614 u108 108),Z2438,Z2438⟩,Z3644⟩,⟨⟨Z882,(R (R Z5491 u112 112) u120 120),Z882,Z882⟩,⟨Z1822,(R Z6837 u116 116),Z1822,Z1822⟩,Z2677,Z3835⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5018 u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1129,Z5766,Z1129,Z1129⟩,⟨(R u71 Z2010 71),(R Z7078 u108 108),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u12 Z456 12),(R (R Z5141 u84 84) u112 112),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1370,Z5998,Z1370,Z1370⟩,⟨Z2243,Z7322,Z2243,Z2243⟩,Z3477⟩,⟨⟨Z687,(R Z5296 u112 112),Z687,Z687⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R Z6694 u108 108) u116 116),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R u57 Z2512 57),(R Z7693 u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3696⟩,⟨⟨Z943,(R Z5548 u120 120),Z943,Z943⟩,⟨Z1838,Z6869,Z1838,Z1838⟩,(R (R Z2741 u54 54) u61 61),Z4115⟩⟩,⟨⟨⟨Z271,(R Z5048 u120 120),Z271,Z271⟩,⟨(R u71 Z1169 71),(R Z5789 u112 112),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2055,(R Z7133 u108 108),Z2055,Z2055⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨(R u12 Z547 12),(R (R Z5174 u84 84) u112 112),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1403,Z6110,Z1403,Z1403⟩,⟨(R u12 Z2261 12),(R (R Z7484 u108 108) u116 116),(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3530⟩,⟨⟨(R u7 Z720 7),(R Z5375 u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1738 u2 2),Z6738,(R Z1738 u2 2),(R Z1738 u2 2)⟩,⟨Z2605,(R Z7772 u108 108),Z2605,Z2605⟩,Z3750⟩,⟨⟨Z980,Z5663,Z980,Z980⟩,⟨Z1897,Z6895,Z1897,Z1897⟩,(R u126 Z2815 126),(R Z4343 u112 112)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z5073 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u96 Z1222 96),(R (R Z5820 u112 112) u120 120),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u121 Z2112 121),Z7203,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3339⟩,⟨⟨(R u12 Z564 12),Z5214,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1487,Z6350,Z1487,Z1487⟩,⟨(R Z2345 u125 125),(R (R Z7562 u108 108) u116 116),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3579⟩,⟨⟨(R u12 Z765 12),(R Z5415 u120 120),(R u12 Z765 12),(R u12 Z765 12)⟩,⟨Z1789,Z6793,Z1789,Z1789⟩,⟨Z2658,(R (R Z7851 u108 108) u116 116),Z2658,Z2658⟩,Z3799⟩,⟨⟨Z1038,Z5700,Z1038,Z1038⟩,⟨(R (R Z1949 u46 46) u54 54),Z6919,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u127 Z2869 127),(R (R Z4661 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z4935,(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5745,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1977,(R (R Z7032 u108 108) u116 116),Z1977,Z1977⟩,(R u121 Z2952 121)⟩,⟨⟨(R u71 Z366 71),(R Z5110 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1336 u94 94),Z5864,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2204,(R Z7270 u116 116),Z2204,Z2204⟩,Z3427⟩,⟨⟨Z653,(R Z5274 u120 120),Z653,Z653⟩,⟨(R u127 (R u96 Z1588 96) 127),(R Z6562 u116 116),(R u127 (R u96 Z1588 96) 127),(R u127 (R u96 Z1588 96) 127)⟩,⟨(R u127 Z2443 127),(R Z7632 u116 116),(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3651⟩,⟨⟨(R u66 Z907 66),Z5497,(R u66 Z907 66),(R u66 Z907 66)⟩,⟨Z1826,Z6843,Z1826,Z1826⟩,Z2681,Z3854⟩⟩,⟨⟨⟨(R Z164 u2 2),Z5027,(R Z164 u2 2),(R Z164 u2 2)⟩,⟨(R u7 Z1139 7),(R (R Z5771 u112 112) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2018 71),Z7085,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3071⟩,⟨⟨Z485,(R Z5148 u84 84),Z485,Z485⟩,⟨Z1378,(R Z6014 u108 108),Z1378,Z1378⟩,⟨Z2248,(R Z7390 u116 116),Z2248,Z2248⟩,Z3498⟩,⟨⟨(R Z699 u94 94),Z5305,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),Z6715,(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨(R u121 Z2544 121),(R Z7730 u116 116),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3712⟩,⟨⟨(R (R (R Z967 u67 67) u81 81) u84 84),Z5564,(R (R (R Z967 u67 67) u81 81) u84 84),(R (R (R Z967 u67 67) u81 81) u84 84)⟩,⟨Z1857,(R Z6883 u116 116),Z1857,Z1857⟩,Z2749,(R (R Z4163 u84 84) u112 112)⟩⟩,⟨⟨⟨Z289,(R Z5057 u84 84),Z289,Z289⟩,⟨(R u71 Z1175 71),(R Z5796 u112 112),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2077 u112 112) u120 120),Z7146,(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩,⟨⟨(R u12 Z551 12),(R Z5179 u84 84),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u12 Z1410 12),Z6130,(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7499 u116 116),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3545⟩,⟨⟨(R u71 Z733 71),(R Z5383 u112 112),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1752,Z6749,Z1752,Z1752⟩,⟨Z2611,(R Z7801 u116 116),Z2611,Z2611⟩,Z3757⟩,⟨⟨Z984,Z5670,Z984,Z984⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z6899 u116 116),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,Z2825,(R Z4485 u112 112)⟩⟩,⟨⟨⟨Z334,(R Z5079 u84 84),Z334,Z334⟩,⟨(R u57 Z1242 57),Z5830,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2151,Z7215,Z2151,Z2151⟩,Z3353⟩,⟨⟨(R u12 Z570 12),Z5220,(R u12 Z570 12),(R u12 Z570 12)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6382,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u126 Z2382 126),(R Z7584 u108 108),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3594⟩,⟨⟨(R u96 Z787 96),Z5462,(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1797,(R Z6802 u108 108),Z1797,Z1797⟩,(R (R Z2664 u116 116) u123 123),Z3805⟩,⟨⟨Z1053,(R Z5710 u112 112),Z1053,Z1053⟩,⟨Z1954,(R Z6942 u108 108),Z1954,Z1954⟩,(R u64 Z2886 64),(R Z4683 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),(R Z4959 u112 112),(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,⟨Z1109,Z5755,Z1109,Z1109⟩,⟨(R u7 Z1987 7),(R Z7049 u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z370 71),(R Z5128 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1340 u94 94),Z5958,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2228,(R Z7285 u116 116),Z2228,Z2228⟩,Z3441⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5283,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u127 Z1594 127),(R Z6622 u116 116),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2459,(R Z7663 u108 108),Z2459,Z2459⟩,Z3670⟩,⟨⟨(R (R Z912 u81 81) u84 84),(R Z5506 u120 120),(R (R Z912 u81 81) u84 84),(R (R Z912 u81 81) u84 84)⟩,⟨Z1830,Z6856,Z1830,Z1830⟩,Z2685,Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5037 u112 112),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5776 u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2023 71),(R Z7105 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u64 Z3090 64)⟩,⟨⟨(R u12 Z503 12),(R Z5155 u84 84),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R Z1390 u123 123),Z6046,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R u12 Z2252 12),Z7413,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3505⟩,⟨⟨(R Z704 u94 94),Z5321,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1712,Z6720,Z1712,Z1712⟩,⟨Z2570,(R Z7746 u116 116),Z2570,Z2570⟩,Z3718⟩,⟨⟨Z972,Z5575,Z972,Z972⟩,⟨(R (R Z1868 u108 108) u116 116),Z6887,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,Z2764,(R Z4227 u112 112)⟩⟩,⟨⟨⟨Z293,(R Z5062 u84 84),Z293,Z293⟩,⟨Z1189,(R Z5800 u112 112),Z1189,Z1189⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z7165 u116 116),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨(R u12 Z555 12),(R (R Z5184 u84 84) u120 120),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u96 Z1433 96),Z6174,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2323,(R Z7510 u116 116),Z2323,Z2323⟩,Z3563⟩,⟨⟨(R u71 Z742 71),(R Z5399 u112 112),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u66 Z1756 66),(R Z6760 u108 108),(R u66 Z1756 66),(R u66 Z1756 66)⟩,⟨Z2620,(R (R Z7813 u108 108) u116 116),Z2620,Z2620⟩,Z3778⟩,⟨⟨Z988,Z5685,Z988,Z988⟩,⟨(R (R Z1923 u69 69) u97 97),Z6904,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,(R Z2846 u63 63),(R Z4563 u112 112)⟩⟩,⟨⟨⟨(R u7 Z338 7),(R (R Z5085 u84 84) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1274 121),(R (R Z5840 u112 112) u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7227,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3373⟩,⟨⟨Z620,Z5229,Z620,Z620⟩,⟨Z1565,Z6410,Z1565,Z1565⟩,⟨(R u126 Z2394 126),Z7590,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3609⟩,⟨⟨(R u1 Z817 1),Z5471,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1814 u67 67) u97 97),Z6808,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,Z2669,Z3818⟩,⟨⟨(R (R Z1072 u69 69) u81 81),(R Z5722 u120 120),(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,⟨Z1961,Z6977,Z1961,Z1961⟩,(R u64 Z2896 64),Z4715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4919 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1077,(R Z5733 u112 112),Z1077,Z1077⟩,⟨Z1969,(R Z6990 u116 116),Z1969,Z1969⟩,(R u57 Z2940 57)⟩,⟨⟨(R u7 Z343 7),(R (R Z5095 u84 84) u112 112),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1312 u58 58),(R (R Z5847 u112 112) u120 120),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R Z2186 u108 108),Z7252,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3382⟩,⟨⟨Z641,Z5260,Z641,Z641⟩,⟨(R u96 Z1580 96),Z6494,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R Z2425 u63 63),(R Z7595 u116 116),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3633⟩,⟨⟨Z875,(R Z5485 u120 120),Z875,Z875⟩,⟨Z1819,(R Z6825 u108 108),Z1819,Z1819⟩,Z2674,Z3827⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5000,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1126 u94 94),(R Z5761 u112 112),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1996 7),Z7068,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z440,(R (R Z5135 u84 84) u120 120),Z440,Z440⟩,⟨Z1364,Z5986,Z1364,Z1364⟩,⟨(R (R Z2239 u108 108) u123 123),(R Z7303 u108 108),(R (R Z2239 u108 108) u123 123),(R (R Z2239 u108 108) u123 123)⟩,Z3456⟩,⟨⟨Z682,(R Z5292 u112 112),Z682,Z682⟩,⟨(R u96 Z1638 96),(R Z6666 u116 116),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u64 Z2474 64),(R Z7678 u108 108),(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3690⟩,⟨⟨Z940,Z5540,Z940,Z940⟩,⟨Z1835,Z6864,Z1835,Z1835⟩,Z2719,Z3875⟩⟩,⟨⟨⟨(R Z268 u2 2),(R Z5044 u120 120),(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R u71 Z1163 71),(R Z5783 u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2047,Z7130,Z2047,Z2047⟩,(R u126 Z3204 126)⟩,⟨⟨(R (R (R Z543 u67 67) u73 73) u76 76),(R Z5170 u84 84),(R (R (R Z543 u67 67) u73 73) u76 76),(R (R (R Z543 u67 67) u73 73) u76 76)⟩,⟨(R u12 Z1397 12),(R Z6094 u116 116),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R u12 Z2257 12),(R Z7451 u116 116),(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3521⟩,⟨⟨(R u7 Z714 7),(R Z5360 u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1734 u2 2),Z6731,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z7761 u116 116),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3737⟩,⟨⟨Z977,(R Z5584 u120 120),Z977,Z977⟩,⟨Z1885,Z6892,Z1885,Z1885⟩,(R u126 Z2803 126),(R Z4287 u112 112)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z5069 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1207 u32 32),Z5809,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u57 Z2095 57),(R Z7198 u108 108),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3326⟩,⟨⟨(R u12 Z561 12),Z5198,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6294,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2339,(R Z7529 u116 116),Z2339,Z2339⟩,Z3570⟩,⟨⟨(R u71 Z751 71),(R Z5409 u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1773,Z6783,Z1773,Z1773⟩,⟨Z2651,(R (R Z7838 u108 108) u116 116),Z2651,Z2651⟩,Z3786⟩,⟨⟨Z996,(R Z5695 u120 120),Z996,Z996⟩,⟨Z1937,Z6912,Z1937,Z1937⟩,(R u127 Z2865 127),(R Z4651 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4927,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5738,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1974,(R Z6999 u116 116),Z1974,Z1974⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z363 71),(R Z5103 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1317,Z5855,Z1317,Z1317⟩,⟨Z2194,Z7266,Z2194,Z2194⟩,Z3388⟩,⟨⟨(R (R Z650 u69 69) u73 73),Z5269,(R (R Z650 u69 69) u73 73),(R (R Z650 u69 69) u73 73)⟩,⟨(R u96 Z1584 96),Z6514,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u127 Z2439 127),(R Z7623 u108 108),(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3645⟩,⟨⟨(R Z885 u2 2),(R Z5492 u112 112),(R Z885 u2 2),(R Z885 u2 2)⟩,⟨Z1823,Z6838,Z1823,Z1823⟩,Z2678,Z3837⟩⟩,⟨⟨⟨Z141,Z5019,Z141,Z141⟩,⟨(R u7 Z1132 7),(R Z5768 u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2012 71),(R Z7080 u116 116),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z3032 57)⟩,⟨⟨Z459,(R Z5142 u84 84),Z459,Z459⟩,⟨Z1372,Z6002,Z1372,Z1372⟩,⟨Z2244,(R Z7330 u116 116),Z2244,Z2244⟩,Z3489⟩,⟨⟨Z689,(R Z5300 u120 120),Z689,Z689⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),(R Z6698 u108 108),(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨(R u57 Z2518 57),(R Z7695 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3707⟩,⟨⟨Z961,Z5549,Z961,Z961⟩,⟨Z1845,(R Z6874 u108 108),Z1845,Z1845⟩,(R (R Z2743 u54 54) u61 61),(R Z4123 u84 84)⟩⟩,⟨⟨⟨(R u66 Z285 66),Z5049,(R u66 Z285 66),(R u66 Z285 66)⟩,⟨(R u71 Z1171 71),Z5790,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2056,Z7134,Z2056,Z2056⟩,(R u127 Z3257 127)⟩,⟨⟨(R u12 Z548 12),(R (R (R Z5175 u84 84) u112 112) u120 120),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u12 Z1404 12),Z6114,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u12 Z2262 12),Z7490,(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3531⟩,⟨⟨(R u7 Z722 7),Z5376,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1749,Z6743,Z1749,Z1749⟩,⟨(R Z2607 u116 116),(R (R Z7792 u108 108) u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3753⟩,⟨⟨Z981,(R Z5665 u112 112),Z981,Z981⟩,⟨Z1899,Z6896,Z1899,Z1899⟩,(R u126 Z2816 126),Z4363⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z5074 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5821 u112 112),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u121 Z2115 121),Z7204,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3341⟩,⟨⟨(R u12 Z565 12),(R Z5215 u112 112),(R u12 Z565 12),(R u12 Z565 12)⟩,⟨Z1490,Z6358,Z1490,Z1490⟩,⟨(R Z2346 u125 125),(R Z7566 u116 116),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3589⟩,⟨⟨(R u12 Z769 12),(R Z5424 u112 112),(R u12 Z769 12),(R u12 Z769 12)⟩,⟨Z1790,Z6794,Z1790,Z1790⟩,(R (R Z2660 u116 116) u123 123),Z3800⟩,⟨⟨Z1044,(R Z5702 u120 120),Z1044,Z1044⟩,⟨Z1951,(R Z6928 u108 108),Z1951,Z1951⟩,(R Z2874 u120 120),(R (R Z4663 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z4946,(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,⟨Z1103,Z5748,Z1103,Z1103⟩,⟨(R u7 Z1981 7),Z7040,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u71 Z367 71),(R (R Z5112 u84 84) u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1337 u94 94),(R Z5866 u120 120),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2207,Z7278,Z2207,Z2207⟩,Z3428⟩,⟨⟨Z654,Z5275,Z654,Z654⟩,⟨(R u127 (R u96 Z1589 96) 127),(R Z6594 u116 116),(R u127 (R u96 Z1589 96) 127),(R u127 (R u96 Z1589 96) 127)⟩,⟨(R u127 Z2444 127),Z7637,(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3661⟩,⟨⟨Z908,Z5499,Z908,Z908⟩,⟨Z1827,(R Z6844 u108 108),Z1827,Z1827⟩,Z2682,Z3858⟩⟩,⟨⟨⟨(R u66 Z180 66),Z5030,(R u66 Z180 66),(R u66 Z180 66)⟩,⟨(R u7 Z1141 7),(R Z5772 u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2019 71),(R Z7091 u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u64 Z3076 64)⟩,⟨⟨(R u66 Z486 66),(R (R Z5150 u84 84) u112 112),(R u66 Z486 66),(R u66 Z486 66)⟩,⟨Z1381,Z6018,Z1381,Z1381⟩,⟨(R u12 Z2249 12),(R (R Z7393 u108 108) u116 116),(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3500⟩,⟨⟨(R Z701 u94 94),Z5308,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u1 Z1663 1),Z6716,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2556 u81 81) u97 97),(R Z7732 u116 116),(R (R Z2556 u81 81) u97 97),(R (R Z2556 u81 81) u97 97)⟩,Z3713⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z5567 u112 112),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R (R Z1865 u108 108) u116 116),Z6884,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,Z2757,(R (R Z4177 u84 84) u120 120)⟩⟩,⟨⟨⟨(R u66 Z290 66),(R Z5058 u84 84),(R u66 Z290 66),(R u66 Z290 66)⟩,⟨Z1177,(R Z5797 u112 112),Z1177,Z1177⟩,⟨(R Z2078 u112 112),Z7147,(R Z2078 u112 112),(R Z2078 u112 112)⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨(R u12 Z552 12),(R (R Z5180 u84 84) u120 120),(R u12 Z552 12),(R u12 Z552 12)⟩,⟨(R u12 Z1414 12),Z6142,(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7500,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3546⟩,⟨⟨(R u71 Z736 71),Z5388,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u66 Z1753 66),Z6750,(R u66 Z1753 66),(R u66 Z1753 66)⟩,⟨(R Z2612 u116 116),(R Z7804 u108 108),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3763⟩,⟨⟨Z985,(R Z5673 u112 112),Z985,Z985⟩,⟨(R (R Z1920 u69 69) u97 97),Z6900,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,Z2826,Z4539⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z5081 u84 84) u112 112),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1248 57),Z5833,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2157 u46 46) u58 58),Z7217,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3357⟩,⟨⟨(R u12 Z572 12),Z5225,(R u12 Z572 12),(R u12 Z572 12)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z6386 u108 108),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u126 Z2384 126),(R Z7586 u116 116),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3595⟩,⟨⟨(R u96 Z798 96),(R Z5466 u112 112),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1799,(R Z6804 u116 116),Z1799,Z1799⟩,(R Z2665 u123 123),Z3806⟩,⟨⟨Z1058,Z5711,Z1058,Z1058⟩,⟨Z1955,(R Z6955 u108 108),Z1955,Z1955⟩,(R u64 Z2887 64),Z4687⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),(R Z4963 u120 120),(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,⟨Z1118,Z5756,Z1118,Z1118⟩,⟨(R u7 Z1990 7),(R Z7051 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R (R u121 Z2964 121) u123 123) u125 125)⟩,⟨⟨(R u1 Z389 1),(R (R Z5131 u84 84) u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1341,Z5962,Z1341,Z1341⟩,⟨Z2230,(R (R Z7288 u108 108) u116 116),Z2230,Z2230⟩,Z3443⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5285 u112 112),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u127 Z1595 127),Z6634,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u64 Z2462 64),(R Z7669 u108 108),(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3671⟩,⟨⟨Z917,(R Z5529 u120 120),Z917,Z917⟩,⟨Z1831,Z6857,Z1831,Z1831⟩,Z2686,Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5039 u112 112) u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1148 7),Z5777,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2030,Z7107,Z2030,Z2030⟩,Z3091⟩,⟨⟨Z519,(R (R Z5158 u84 84) u112 112),Z519,Z519⟩,⟨(R Z1392 u123 123),Z6058,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2253,(R Z7421 u116 116),Z2253,Z2253⟩,Z3506⟩,⟨⟨Z705,(R Z5324 u120 120),Z705,Z705⟩,⟨Z1723,Z6723,Z1723,Z1723⟩,⟨Z2576,Z7749,Z2576,Z2576⟩,Z3719⟩,⟨⟨Z973,Z5577,Z973,Z973⟩,⟨(R (R Z1869 u108 108) u116 116),Z6888,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,(R Z2766 u125 125),Z4239⟩⟩,⟨⟨⟨(R Z297 u69 69),(R Z5063 u84 84),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1195,Z5802,Z1195,Z1195⟩,⟨(R (R Z2082 u112 112) u120 120),(R (R Z7168 u108 108) u116 116),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,(R u64 (R u62 Z3278 62) 64)⟩,⟨⟨(R u12 Z556 12),(R Z5185 u84 84),(R u12 Z556 12),(R u12 Z556 12)⟩,⟨(R (R Z1444 u76 76) u84 84),Z6178,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2325,Z7512,Z2325,Z2325⟩,Z3564⟩,⟨⟨(R u71 Z745 71),(R (R Z5400 u112 112) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u66 Z1757 66),(R Z6762 u116 116),(R u66 Z1757 66),(R u66 Z1757 66)⟩,⟨Z2623,(R Z7823 u108 108),Z2623,Z2623⟩,Z3780⟩,⟨⟨Z989,(R Z5687 u112 112),Z989,Z989⟩,⟨Z1924,Z6905,Z1924,Z1924⟩,Z2848,Z4583⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z5086 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1282 u73 73) u81 81),(R Z5841 u112 112),(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z7234 u108 108),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3375⟩,⟨⟨Z621,Z5231,Z621,Z621⟩,⟨(R Z1574 u32 32),Z6430,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R Z2396 u112 112),Z7591,(R Z2396 u112 112),(R Z2396 u112 112)⟩,Z3610⟩,⟨⟨(R u1 Z823 1),(R Z5474 u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1815 u67 67) u97 97),(R Z6814 u108 108),(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,Z2670,Z3822⟩,⟨⟨(R Z1073 u69 69),Z5723,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z1962,(R Z6978 u108 108),Z1962,Z1962⟩,Z2897,(R Z4723 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4921,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1079,(R Z5734 u112 112),Z1079,Z1079⟩,⟨Z1971,Z6993,Z1971,Z1971⟩,(R u57 Z2941 57)⟩,⟨⟨(R u7 Z344 7),(R Z5096 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5848 u112 112),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2187,(R Z7253 u108 108),Z2187,Z2187⟩,Z3384⟩,⟨⟨(R (R Z646 u69 69) u73 73),(R Z5261 u112 112),(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,⟨(R u96 Z1581 96),Z6502,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R Z2426 u63 63),Z7596,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3635⟩,⟨⟨Z877,Z5486,Z877,Z877⟩,⟨Z1820,Z6829,Z1820,Z1820⟩,Z2675,Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5010,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1127 u94 94),Z5762,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1997 7),Z7069,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u12 Z452 12),(R Z5136 u84 84),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1365,Z5990,Z1365,Z1365⟩,⟨(R (R Z2240 u108 108) u123 123),(R Z7305 u116 116),(R (R Z2240 u108 108) u123 123),(R (R Z2240 u108 108) u123 123)⟩,Z3458⟩,⟨⟨Z683,(R Z5293 u112 112),Z683,Z683⟩,⟨(R u96 Z1640 96),(R Z6682 u116 116),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2507,(R Z7680 u116 116),Z2507,Z2507⟩,Z3691⟩,⟨⟨Z941,(R Z5544 u112 112),Z941,Z941⟩,⟨Z1836,(R Z6865 u108 108),Z1836,Z1836⟩,Z2735,Z3881⟩⟩,⟨⟨⟨(R Z269 u2 2),Z5045,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R u71 Z1165 71),Z5784,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2052,Z7131,Z2052,Z2052⟩,(R u126 Z3205 126)⟩,⟨⟨(R (R Z544 u67 67) u76 76),(R (R Z5172 u84 84) u112 112),(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨Z1398,Z6102,Z1398,Z1398⟩,⟨(R u12 Z2258 12),(R Z7464 u108 108),(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3524⟩,⟨⟨(R u7 Z716 7),Z5361,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1735 u2 2),Z6732,(R Z1735 u2 2),(R Z1735 u2 2)⟩,⟨Z2592,(R (R Z7764 u108 108) u116 116),Z2592,Z2592⟩,Z3738⟩,⟨⟨Z978,Z5657,Z978,Z978⟩,⟨Z1893,Z6893,Z1893,Z1893⟩,(R u126 Z2806 126),(R Z4303 u120 120)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z5070 u84 84) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1208 u32 32),Z5812,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u57 Z2100 57),(R Z7200 u116 116),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3327⟩,⟨⟨(R u12 Z562 12),(R Z5201 u112 112),(R u12 Z562 12),(R u12 Z562 12)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6310,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2342 u125 125),(R Z7550 u116 116),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3572⟩,⟨⟨Z758,(R Z5412 u120 120),Z758,Z758⟩,⟨Z1787,(R Z6789 u108 108),Z1787,Z1787⟩,⟨Z2652,(R (R Z7844 u108 108) u116 116),Z2652,Z2652⟩,Z3789⟩,⟨⟨Z1023,Z5696,Z1023,Z1023⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6915 u116 116),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u127 Z2866 127),(R Z4655 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),(R Z4930 u112 112),(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5741,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1975,(R Z7012 u108 108),Z1975,Z1975⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u71 Z364 71),(R Z5106 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1322,Z5858,Z1322,Z1322⟩,⟨Z2196,Z7267,Z2196,Z2196⟩,Z3390⟩,⟨⟨(R (R Z651 u69 69) u73 73),(R Z5270 u112 112),(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,⟨(R u96 Z1585 96),(R Z6518 u108 108),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2440,(R Z7625 u116 116),Z2440,Z2440⟩,Z3647⟩,⟨⟨(R Z887 u2 2),Z5494,(R Z887 u2 2),(R Z887 u2 2)⟩,⟨Z1824,Z6840,Z1824,Z1824⟩,Z2679,Z3840⟩⟩,⟨⟨⟨(R u12 Z158 12),Z5021,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u7 Z1135 7),(R Z5769 u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2013 71),Z7083,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u66 Z483 66),(R (R Z5145 u84 84) u120 120),(R u66 Z483 66),(R u66 Z483 66)⟩,⟨Z1373,Z6006,Z1373,Z1373⟩,⟨Z2245,(R Z7351 u116 116),Z2245,Z2245⟩,Z3491⟩,⟨⟨Z691,Z5301,Z691,Z691⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R Z6710 u116 116),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨(R u121 Z2535 121),(R Z7725 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3708⟩,⟨⟨(R (R (R Z964 u67 67) u81 81) u84 84),(R Z5552 u112 112),(R (R (R Z964 u67 67) u81 81) u84 84),(R (R (R Z964 u67 67) u81 81) u84 84)⟩,⟨Z1848,(R Z6876 u116 116),Z1848,Z1848⟩,(R (R Z2744 u54 54) u61 61),(R Z4131 u84 84)⟩⟩,⟨⟨⟨Z287,Z5052,Z287,Z287⟩,⟨(R u71 Z1172 71),(R Z5793 u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2057,(R Z7135 u116 116),Z2057,Z2057⟩,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩,⟨⟨(R u12 Z549 12),(R (R Z5176 u84 84) u112 112),(R u12 Z549 12),(R u12 Z549 12)⟩,⟨(R u12 Z1408 12),Z6122,(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨Z2295,Z7491,Z2295,Z2295⟩,Z3533⟩,⟨⟨(R u7 Z723 7),(R Z5379 u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1750,(R Z6744 u108 108),Z1750,Z1750⟩,⟨(R Z2608 u116 116),Z7798,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3754⟩,⟨⟨Z982,Z5668,Z982,Z982⟩,⟨Z1900,(R Z6897 u108 108),Z1900,Z1900⟩,(R u126 Z2818 126),Z4379⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z5076 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1235,Z5826,Z1235,Z1235⟩,⟨(R u121 Z2121 121),(R Z7211 u108 108),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3351⟩,⟨⟨(R u12 Z566 12),Z5218,(R u12 Z566 12),(R u12 Z566 12)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6362,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2347 u125 125),Z7568,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3591⟩,⟨⟨(R u12 Z771 12),Z5429,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1791,Z6795,Z1791,Z1791⟩,(R (R Z2661 u116 116) u123 123),Z3801⟩,⟨⟨Z1046,Z5703,Z1046,Z1046⟩,⟨Z1952,Z6932,Z1952,Z1952⟩,Z2884,(R Z4665 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),(R Z4949 u120 120),(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,⟨Z1105,(R Z5750 u120 120),Z1105,Z1105⟩,⟨(R u7 Z1984 7),Z7043,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z368 71),(R Z5113 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1338,(R Z5869 u120 120),Z1338,Z1338⟩,⟨Z2212,(R Z7281 u116 116),Z2212,Z2212⟩,Z3433⟩,⟨⟨Z657,(R Z5278 u112 112),Z657,Z657⟩,⟨Z1591,Z6610,Z1591,Z1591⟩,⟨(R u127 Z2446 127),(R Z7639 u108 108),(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3663⟩,⟨⟨(R u66 Z909 66),Z5501,(R u66 Z909 66),(R u66 Z909 66)⟩,⟨Z1828,(R Z6846 u116 116),Z1828,Z1828⟩,Z2683,Z3859⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),Z5034,(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R u7 Z1143 7),Z5774,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2021 71),(R Z7093 u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u64 Z3088 64)⟩,⟨⟨(R (R Z489 u73 73) u76 76),(R Z5151 u84 84),(R (R Z489 u73 73) u76 76),(R (R Z489 u73 73) u76 76)⟩,⟨Z1384,(R Z6022 u116 116),Z1384,Z1384⟩,⟨Z2250,(R Z7407 u108 108),Z2250,Z2250⟩,Z3501⟩,⟨⟨(R Z702 u94 94),(R Z5310 u120 120),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u1 Z1666 1),Z6717,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2560,Z7742,Z2560,Z2560⟩,Z3715⟩,⟨⟨(R (R Z969 u67 67) u81 81),(R (R Z5569 u112 112) u120 120),(R (R Z969 u67 67) u81 81),(R (R Z969 u67 67) u81 81)⟩,⟨(R Z1866 u108 108),Z6885,(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z2758,(R (R Z4179 u84 84) u120 120)⟩⟩,⟨⟨⟨(R u66 Z291 66),(R Z5059 u84 84),(R u66 Z291 66),(R u66 Z291 66)⟩,⟨Z1182,(R Z5798 u112 112),Z1182,Z1182⟩,⟨(R Z2079 u120 120),(R Z7148 u108 108),(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩,⟨⟨(R u12 Z553 12),(R Z5181 u84 84),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u96 Z1421 96),(R Z6154 u108 108),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7506,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3547⟩,⟨⟨(R u71 Z739 71),Z5395,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u66 Z1754 66),Z6754,(R u66 Z1754 66),(R u66 Z1754 66)⟩,⟨Z2613,(R Z7808 u108 108),Z2613,Z2613⟩,Z3775⟩,⟨⟨Z986,Z5676,Z986,Z986⟩,⟨(R Z1921 u69 69),Z6901,(R Z1921 u69 69),(R Z1921 u69 69)⟩,Z2832,(R Z4543 u120 120)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z5082 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1265 121),(R Z5835 u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z7223 u108 108),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3359⟩,⟨⟨Z599,Z5227,Z599,Z599⟩,⟨Z1553,(R Z6394 u116 116),Z1553,Z1553⟩,⟨(R u126 Z2391 126),Z7588,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3596⟩,⟨⟨(R (R Z806 u76 76) u112 112),Z5467,(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1808,Z6805,Z1808,Z1808⟩,Z2667,Z3808⟩,⟨⟨Z1064,(R Z5714 u120 120),Z1064,Z1064⟩,⟨Z1956,(R Z6957 u116 116),Z1956,Z1956⟩,Z2888,(R Z4699 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z4964,(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,⟨Z1121,Z5757,Z1121,Z1121⟩,⟨(R u7 Z1992 7),Z7054,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u1 Z392 1),(R Z5132 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1346,Z5970,Z1346,Z1346⟩,⟨Z2233,(R Z7290 u116 116),Z2233,Z2233⟩,Z3446⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5287,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u127 Z1597 127),(R Z6638 u108 108),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2463,Z7673,Z2463,Z2463⟩,Z3675⟩,⟨⟨Z922,Z5530,Z922,Z922⟩,⟨Z1832,Z6858,Z1832,Z1832⟩,Z2689,Z3864⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5040 u112 112),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1149 7),Z5779,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2041,(R Z7114 u108 108),Z2041,Z2041⟩,(R Z3095 u58 58)⟩,⟨⟨Z538,(R Z5159 u84 84),Z538,Z538⟩,⟨(R Z1393 u123 123),Z6078,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2254,(R Z7442 u116 116),Z2254,Z2254⟩,Z3509⟩,⟨⟨(R u7 Z707 7),Z5325,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1724,Z6725,Z1724,Z1724⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7752 u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3722⟩,⟨⟨Z974,(R Z5578 u120 120),Z974,Z974⟩,⟨(R (R Z1870 u108 108) u116 116),Z6889,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,(R Z2767 u125 125),(R Z4243 u120 120)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z5064 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1203 u32 32),Z5805,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2083,(R Z7186 u116 116),Z2083,Z2083⟩,Z3317⟩,⟨⟨(R u12 Z557 12),(R (R Z5187 u84 84) u120 120),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1447,Z6194,Z1447,Z1447⟩,⟨Z2332,(R Z7518 u108 108),Z2332,Z2332⟩,Z3566⟩,⟨⟨(R u71 Z746 71),(R Z5401 u112 112),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u66 Z1758 66),Z6764,(R u66 Z1758 66),(R u66 Z1758 66)⟩,⟨Z2632,(R Z7825 u116 116),Z2632,Z2632⟩,Z3782⟩,⟨⟨Z990,(R (R Z5690 u112 112) u120 120),Z990,Z990⟩,⟨Z1925,Z6906,Z1925,Z1925⟩,(R Z2850 u63 63),Z4615⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z5088 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1288,(R Z5843 u112 112),Z1288,Z1288⟩,⟨Z2180,(R Z7236 u116 116),Z2180,Z2180⟩,Z3376⟩,⟨⟨Z628,(R Z5232 u120 120),Z628,Z628⟩,⟨(R (R Z1575 u32 32) u63 63),(R Z6434 u108 108),(R (R Z1575 u32 32) u63 63),(R (R Z1575 u32 32) u63 63)⟩,⟨Z2401,Z7592,Z2401,Z2401⟩,Z3613⟩,⟨⟨Z833,Z5476,Z833,Z833⟩,⟨(R Z1816 u67 67),(R Z6816 u116 116),(R Z1816 u67 67),(R Z1816 u67 67)⟩,Z2671,Z3823⟩,⟨⟨(R (R Z1074 u69 69) u81 81),(R Z5725 u112 112),(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,⟨Z1963,(R Z6980 u116 116),Z1963,Z1963⟩,(R u64 Z2898 64),(R Z4905 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4925,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1082,(R (R Z5735 u112 112) u120 120),Z1082,Z1082⟩,⟨Z1972,Z6995,Z1972,Z1972⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z361 71),(R (R Z5099 u84 84) u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z5850 u112 112) u120 120),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R Z2188 u108 108),(R Z7255 u116 116),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3385⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z5266,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,⟨(R u96 Z1582 96),Z6506,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R Z2427 u63 63),(R Z7608 u108 108),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3642⟩,⟨⟨Z879,(R Z5488 u112 112),Z879,Z879⟩,⟨Z1821,(R Z6835 u108 108),Z1821,Z1821⟩,Z2676,Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5015,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1128 u94 94),(R Z5765 u120 120),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2007 71),Z7072,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u12 Z453 12),(R Z5138 u84 84),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1369,Z5994,Z1369,Z1369⟩,⟨(R Z2241 u123 123),Z7320,(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3469⟩,⟨⟨Z685,(R (R Z5295 u112 112) u120 120),Z685,Z685⟩,⟨(R u96 Z1649 96),Z6686,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u57 Z2509 57),(R (R Z7683 u108 108) u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3694⟩,⟨⟨Z942,Z5545,Z942,Z942⟩,⟨Z1837,(R Z6867 u116 116),Z1837,Z1837⟩,(R (R Z2740 u54 54) u61 61),(R Z4095 u112 112)⟩⟩,⟨⟨⟨(R Z270 u2 2),Z5047,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u71 Z1167 71),(R Z5786 u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2053,Z7132,Z2053,Z2053⟩,(R u126 Z3207 126)⟩,⟨⟨(R (R Z545 u67 67) u73 73),(R (R Z5173 u84 84) u112 112),(R (R Z545 u67 67) u73 73),(R (R Z545 u67 67) u73 73)⟩,⟨(R u12 Z1402 12),Z6106,(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨(R u12 Z2260 12),(R Z7481 u116 116),(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3527⟩,⟨⟨(R u7 Z719 7),Z5371,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1736 u2 2),Z6733,(R Z1736 u2 2),(R Z1736 u2 2)⟩,⟨Z2593,(R Z7766 u116 116),Z2593,Z2593⟩,Z3739⟩,⟨⟨Z979,Z5661,Z979,Z979⟩,⟨Z1894,Z6894,Z1894,Z1894⟩,(R u126 Z2807 126),Z4307⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z5071 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u96 Z1210 96),(R Z5814 u120 120),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u57 Z2102 57),Z7202,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3337⟩,⟨⟨(R u12 Z563 12),Z5206,(R u12 Z563 12),(R u12 Z563 12)⟩,⟨Z1484,(R Z6342 u116 116),Z1484,Z1484⟩,⟨(R Z2344 u125 125),(R Z7559 u116 116),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3574⟩,⟨⟨(R u12 Z759 12),Z5413,(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1788,(R Z6791 u116 116),Z1788,Z1788⟩,⟨Z2655,(R (R Z7849 u108 108) u116 116),Z2655,Z2655⟩,Z3793⟩,⟨⟨Z1032,(R Z5699 u120 120),Z1032,Z1032⟩,⟨(R (R Z1948 u46 46) u54 54),Z6918,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u127 Z2868 127),(R Z4659 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),(R Z4934 u120 120),(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5744 u120 120),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1976,(R Z7029 u116 116),Z1976,Z1976⟩,(R u121 Z2951 121)⟩,⟨⟨(R u71 Z365 71),(R (R Z5108 u84 84) u112 112),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1328,(R Z5860 u120 120),Z1328,Z1328⟩,⟨Z2198,(R Z7268 u108 108),Z2198,Z2198⟩,Z3425⟩,⟨⟨Z652,Z5271,Z652,Z652⟩,⟨(R u127 (R u96 Z1586 96) 127),(R Z6526 u116 116),(R u127 (R u96 Z1586 96) 127),(R u127 (R u96 Z1586 96) 127)⟩,⟨(R u127 Z2441 127),(R (R Z7628 u108 108) u116 116),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3649⟩,⟨⟨(R Z889 u2 2),(R Z5496 u120 120),(R Z889 u2 2),(R Z889 u2 2)⟩,⟨Z1825,Z6841,Z1825,Z1825⟩,Z2680,Z3841⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z5022 u112 112),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u7 Z1137 7),(R Z5770 u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2016 71),Z7084,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u66 Z484 66),(R Z5146 u84 84),(R u66 Z484 66),(R u66 Z484 66)⟩,⟨Z1375,Z6010,Z1375,Z1375⟩,⟨(R u12 Z2246 12),Z7357,(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3495⟩,⟨⟨Z693,Z5303,Z693,Z693⟩,⟨(R (R u96 Z1657 96) u128 128),Z6713,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u121 Z2538 121),(R (R Z7728 u108 108) u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3710⟩,⟨⟨(R (R (R Z966 u67 67) u81 81) u84 84),Z5557,(R (R (R Z966 u67 67) u81 81) u84 84),(R (R (R Z966 u67 67) u81 81) u84 84)⟩,⟨Z1851,(R (R Z6879 u108 108) u116 116),Z1851,Z1851⟩,Z2748,(R Z4147 u84 84)⟩⟩,⟨⟨⟨Z288,(R Z5054 u120 120),Z288,Z288⟩,⟨(R u71 Z1174 71),Z5794,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2069,Z7136,Z2069,Z2069⟩,(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩,⟨⟨(R u12 Z550 12),(R Z5178 u84 84),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1409,Z6126,Z1409,Z1409⟩,⟨Z2310,(R Z7497 u108 108),Z2310,Z2310⟩,Z3534⟩,⟨⟨(R u7 Z725 7),Z5380,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u66 Z1751 66),(R Z6746 u116 116),(R u66 Z1751 66),(R u66 Z1751 66)⟩,⟨(R Z2610 u116 116),(R Z7799 u108 108),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3756⟩,⟨⟨Z983,(R Z5669 u120 120),Z983,Z983⟩,⟨Z1905,Z6898,Z1905,Z1905⟩,(R Z2821 u120 120),Z4415⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z5078 u84 84),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u57 Z1239 57),Z5828,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2138,(R Z7213 u116 116),Z2138,Z2138⟩,Z3352⟩,⟨⟨(R u12 Z569 12),(R Z5219 u120 120),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6378,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u126 Z2380 126),Z7578,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3593⟩,⟨⟨(R Z782 u32 32),Z5452,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1796,Z6796,Z1796,Z1796⟩,(R (R Z2663 u116 116) u123 123),Z3803⟩,⟨⟨Z1051,(R Z5705 u120 120),Z1051,Z1051⟩,⟨Z1953,Z6933,Z1953,Z1953⟩,Z2885,(R Z4667 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z4950,(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,⟨Z1106,(R Z5754 u112 112),Z1106,Z1106⟩,⟨(R u7 Z1986 7),Z7048,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z369 71),(R Z5127 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1339 u94 94),Z5954,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2226,(R Z7283 u108 108),Z2226,Z2226⟩,Z3439⟩,⟨⟨Z663,(R Z5282 u120 120),Z663,Z663⟩,⟨(R u127 Z1592 127),(R Z6614 u108 108),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R Z2449 u112 112),(R Z7641 u116 116),(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3665⟩,⟨⟨(R u66 Z910 66),Z5504,(R u66 Z910 66),(R u66 Z910 66)⟩,⟨Z1829,(R Z6852 u108 108),Z1829,Z1829⟩,Z2684,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5036 u112 112),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1145 7),Z5775,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2022 71),Z7097,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u64 Z3089 64)⟩,⟨⟨(R u12 Z499 12),(R (R Z5154 u84 84) u120 120),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R Z1389 u123 123),Z6026,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R u12 Z2251 12),(R Z7409 u116 116),(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3503⟩,⟨⟨(R Z703 u94 94),(R Z5320 u112 112),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u1 Z1672 1),Z6719,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2563,Z7743,Z2563,Z2563⟩,Z3716⟩,⟨⟨Z971,(R Z5570 u112 112),Z971,Z971⟩,⟨(R Z1867 u116 116),Z6886,(R Z1867 u116 116),(R Z1867 u116 116)⟩,Z2761,Z4211⟩⟩,⟨⟨⟨(R u66 Z292 66),(R Z5061 u84 84),(R u66 Z292 66),(R u66 Z292 66)⟩,⟨Z1183,(R (R Z5799 u112 112) u120 120),Z1183,Z1183⟩,⟨(R (R Z2080 u112 112) u120 120),Z7158,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨(R u12 Z554 12),(R Z5183 u84 84),(R u12 Z554 12),(R u12 Z554 12)⟩,⟨(R u96 Z1427 96),(R Z6162 u116 116),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7508 u108 108),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3550⟩,⟨⟨(R u71 Z740 71),(R Z5397 u112 112),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1755,Z6759,Z1755,Z1755⟩,⟨Z2619,(R Z7810 u116 116),Z2619,Z2619⟩,Z3776⟩,⟨⟨Z987,Z5678,Z987,Z987⟩,⟨(R (R Z1922 u69 69) u97 97),Z6903,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,Z2838,Z4547⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z5083 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1268 121),(R Z5838 u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2160 u58 58),(R Z7225 u116 116),(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3372⟩,⟨⟨Z609,(R Z5228 u112 112),Z609,Z609⟩,⟨Z1564,Z6406,Z1564,Z1564⟩,⟨(R u126 Z2393 126),Z7589,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3606⟩,⟨⟨(R u1 Z814 1),(R Z5470 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1813 u67 67) u97 97),Z6807,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,Z2668,Z3809⟩,⟨⟨(R (R Z1070 u69 69) u81 81),Z5715,(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,⟨Z1960,Z6961,Z1960,Z1960⟩,(R u64 Z2895 64),(R Z4711 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),(R Z4976 u120 120),(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,⟨(R Z1123 u94 94),(R Z5758 u120 120),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1993 7),Z7055,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u1 Z398 1),(R Z5133 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1358,Z5974,Z1358,Z1358⟩,⟨(R (R Z2236 u108 108) u123 123),Z7293,(R (R Z2236 u108 108) u123 123),(R (R Z2236 u108 108) u123 123)⟩,Z3451⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5289 u120 120),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u127 Z1598 127),(R Z6646 u116 116),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u64 Z2471 64),(R Z7674 u108 108),(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3677⟩,⟨⟨Z926,(R Z5535 u112 112),Z926,Z926⟩,⟨Z1833,(R Z6859 u108 108),Z1833,Z1833⟩,Z2690,Z3866⟩⟩,⟨⟨⟨Z247,Z5042,Z247,Z247⟩,⟨(R u71 Z1158 71),(R Z5780 u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2042,(R Z7124 u108 108),Z2042,Z2042⟩,(R (R (R (R Z3118 u108 108) u116 116) u123 123) u128 128)⟩,⟨⟨(R (R (R Z540 u67 67) u73 73) u76 76),(R Z5163 u84 84),(R (R (R Z540 u67 67) u73 73) u76 76),(R (R (R Z540 u67 67) u73 73) u76 76)⟩,⟨Z1394,Z6082,Z1394,Z1394⟩,⟨(R u12 Z2255 12),Z7448,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3512⟩,⟨⟨(R u7 Z710 7),(R Z5337 u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1726,Z6726,Z1726,Z1726⟩,⟨(R (R Z2582 u54 54) u58 58),Z7754,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3733⟩,⟨⟨Z975,Z5579,Z975,Z975⟩,⟨Z1871,Z6890,Z1871,Z1871⟩,(R Z2770 u125 125),Z4245⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R Z5066 u84 84) u112 112),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1205,Z5807,Z1205,Z1205⟩,⟨(R u57 Z2086 57),Z7188,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3318⟩,⟨⟨(R u12 Z559 12),(R Z5188 u84 84),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1461,(R Z6218 u108 108),Z1461,Z1461⟩,⟨Z2334,(R Z7520 u116 116),Z2334,Z2334⟩,Z3568⟩,⟨⟨(R u71 Z748 71),(R Z5405 u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1759 u97 97),(R Z6775 u108 108),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z2635,(R (R Z7828 u108 108) u116 116),Z2635,Z2635⟩,Z3783⟩,⟨⟨Z992,(R Z5691 u112 112),Z992,Z992⟩,⟨Z1928,Z6909,Z1928,Z1928⟩,(R u127 Z2862 127),(R Z4623 u112 112)⟩⟩,⟨⟨⟨(R u7 Z341 7),(R Z5090 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5844 u112 112) u120 120),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R Z2183 u108 108),Z7238,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3378⟩,⟨⟨Z629,Z5233,Z629,Z629⟩,⟨(R (R Z1578 u32 32) u63 63),(R Z6442 u116 116),(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨Z2402,(R Z7593 u108 108),Z2402,Z2402⟩,Z3620⟩,⟨⟨Z864,(R Z5478 u120 120),Z864,Z864⟩,⟨(R (R Z1817 u67 67) u97 97),Z6817,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,Z2672,Z3824⟩,⟨⟨(R (R Z1075 u69 69) u81 81),(R Z5729 u120 120),(R (R Z1075 u69 69) u81 81),(R (R Z1075 u69 69) u81 81)⟩,⟨Z1966,Z6987,Z1966,Z1966⟩,(R Z2901 u54 54),(R Z4911 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27494 ok27494)
