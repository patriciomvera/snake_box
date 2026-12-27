import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s43097 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539285) (lf 972858889278717972) (lf 57349)) (node (lf 1026919682631049378) (lf 112163071557696) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 125907840311429) (lf 864791192469504054) (lf 125907840311429) (lf 125907840311429)) (node (lf 16577847527) (lf 138002265882656) (lf 16577847527) (lf 16577847527))) (node (node (lf 1155211) (lf 14227767307) (lf 828752496758816804) (lf 1155211)) (node (lf 130303739125901) (lf 810733698323644444) (lf 130303739125901) (lf 130303739125901)) (node (lf 129756131049668) (lf 1053947874377547840) (lf 129756131049668) (lf 129756131049668)) (node (lf 811091) (lf 1130514569493037112) (lf 811091) (lf 811091))) (node (node (lf 1812127763) (lf 1116992771199516683) (lf 7969876249829001691198) (lf 1812127763)) (node (lf 101716973740181) (lf 128649974464552) (lf 101716973740181) (lf 101716973740181)) (node (lf 16577667287) (lf 1026943868799320160) (lf 16577667287) (lf 16577667287)) (node (lf 3195139) (lf 6493992579054663139336) (lf 3195139) (lf 3195139))) (node (node (lf 1286173) (lf 12214255656) (lf 1286173) (lf 1286173)) (node (lf 11584834533905444192282) (lf 8412670155297269645356) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 123710025195727) (lf 1130525561656688652) (lf 123710025195727) (lf 123710025195727)) (node (lf 3375405) (lf 6272631652368769122316) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1597573) (lf 3514795) (lf 765696601867157530) (lf 1597573)) (node (lf 127005875298467) (lf 128656283091016) (lf 127005875298467) (lf 127005875298467)) (node (lf 126458200178882) (lf 1035927978309894198) (lf 126458200178882) (lf 126458200178882)) (node (lf 58830516477995) (lf 1130514568150859812) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 112710479093893) (lf 85771235573788) (lf 7969786164642314584102) (lf 112710479093893)) (node (lf 7449468971) (lf 819740902544556060) (lf 7449468971) (lf 7449468971)) (node (lf 1958095) (lf 1008916276150272072) (lf 1958095) (lf 1958095)) (node (lf 1859795) (lf 1130514570298343492) (lf 1859795) (lf 1859795))) (node (node (lf 10182981046450943836164) (lf 1008916274136809483) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 101717107957927) (lf 112158642372648) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426882121) (lf 1130485978969063432) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195149) (lf 7453250292487068925960) (lf 3195149) (lf 3195149))) (node (node (lf 6375612447) (lf 105564659515436) (lf 6375612447) (lf 6375612447)) (node (lf 105565935550638) (lf 8486322028001467220020) (lf 105565935550638) (lf 105565935550638)) (node (lf 6510338081) (lf 1130514567077117972) (lf 6510338081) (lf 6510338081)) (node (lf 3522869) (lf 7453313345080875483148) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630683653) (lf 3260783) (lf 765702099425329184) (lf 4630683653)) (node (lf 31339370061833) (lf 128657088397396) (lf 31339370061833) (lf 31339370061833)) (node (lf 13490495625) (lf 981901273039798330) (lf 13490495625) (lf 13490495625)) (node (lf 15906726093) (lf 1130514568285077542) (lf 15906726093) (lf 15906726093))) (node (node (lf 647199) (lf 125351036780555) (lf 6789194546121779052586) (lf 647199)) (node (lf 35737416622121) (lf 8634058096983858167836) (lf 35737416622121) (lf 35737416622121)) (node (lf 14295916739) (lf 8486466160781729382484) (lf 14295916739) (lf 14295916739)) (node (lf 7986798679) (lf 1103503968992739416) (lf 7986798679) (lf 7986798679))) (node (node (lf 1237015) (lf 1026943867054456843) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925142) (lf 1117018059967332392) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136904298930377) (lf 1103489669972656136) (lf 136904298930377) (lf 136904298930377)) (node (lf 3211543) (lf 7969876220142187741192) (lf 3211543) (lf 3211543))) (node (node (lf 10625756950164884652048) (lf 117659824472116) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 12953567408) (lf 8043699249423435006004) (lf 12953567408) (lf 12953567408)) (node (lf 15772475619) (lf 1130507970141470742) (lf 15772475619) (lf 15772475619)) (node (lf 3244351) (lf 828743699054985236) (lf 3244351) (lf 3244351)))) (node (node (node (lf 40134925950981) (lf 3539321) (lf 6789149506826970382372) (lf 40134925950981)) (node (lf 1053937981860438154) (lf 125359358771296) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 129207314768067) (lf 8265096213702441074752) (lf 129207314768067) (lf 129207314768067)) (node (lf 13503584176538181550126) (lf 1103500667370799146) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 2214731789) (lf 1026915279751708683) (lf 882802289357127728) (lf 2214731789)) (node (lf 3959857203) (lf 864790088797028392) (lf 3959857203) (lf 3959857203)) (node (lf 119311307530389) (lf 1008923972731666518) (lf 119311307530389) (lf 119311307530389)) (node (lf 2056411) (lf 7010429355525432049672) (lf 2056411) (lf 2056411))) (node (node (lf 50029725442067) (lf 100066027552796) (lf 50029725442067) (lf 50029725442067)) (node (lf 11511308769138242404404) (lf 7084369473998944649260) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 1126021967331868826) (lf 137998104789004) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3293473) (lf 7969660049559096819724) (lf 3293473) (lf 3293473))) (node (node (lf 15235113123) (lf 125356540198966) (lf 15235113123) (lf 15235113123)) (node (lf 55530505183301) (lf 1008905281033994292) (lf 55530505183301) (lf 55530505183301)) (node (lf 15369543845) (lf 1103483074110750746) (lf 15369543845) (lf 15369543845)) (node (lf 3342667) (lf 7969741118750436147220) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 548869) (lf 3211609) (lf 855766396733489174) (lf 548869)) (node (lf 1026919682631049348) (lf 123158187999296) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 8412634141899923931268) (lf 918834387998048310) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16711999717) (lf 1103473179177041956) (lf 16711999717) (lf 16711999717))) (node (node (lf 1155085) (lf 15033524320) (lf 882795692287361060) (lf 1155085)) (node (lf 792728653582860428) (lf 6641602571436743295004) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 129756131000460) (lf 8265096218100487585864) (lf 129756131000460) (lf 129756131000460)) (node (lf 2023669) (lf 1103503966845255736) (lf 2023669) (lf 2023669))) (node (node (lf 10403094675) (lf 128649974464519) (lf 10403094675) (lf 10403094675)) (node (lf 1098979476296319124) (lf 1026926274868150312) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 122609976631447) (lf 1117015861346893920) (lf 122609976631447) (lf 122609976631447)) (node (lf 3260675) (lf 7969732104954111623176) (lf 3260675) (lf 3260675))) (node (node (lf 18143888187405) (lf 13690830888) (lf 18143888187405) (lf 18143888187405)) (node (lf 69823350956091) (lf 9150566939844758159404) (lf 69823350956091) (lf 69823350956091)) (node (lf 122610245099679) (lf 1103466581033435156) (lf 122610245099679) (lf 122610245099679)) (node (lf 3506477) (lf 7969732107153134878732) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1335443) (lf 3457381) (lf 6272631660065350516762) (lf 1335443)) (node (lf 126456052375714) (lf 117661435084876) (lf 126456052375714) (lf 126456052375714)) (node (lf 48933166948361) (lf 1008911876090232890) (lf 48933166948361) (lf 48933166948361)) (node (lf 130307900137643) (lf 1103503965503078436) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 7526974222789667537028) (lf 1053928084040663068) (lf 7453313359374526644262) (lf 7526974222789667537028)) (node (lf 11879702699) (lf 85770363158556) (lf 11879702699) (lf 11879702699)) (node (lf 53331750395977) (lf 954875279644983372) (lf 53331750395977) (lf 53331750395977)) (node (lf 2040053) (lf 1103512763743715396) (lf 2040053) (lf 2040053))) (node (node (lf 117108525670547) (lf 1026932874555457612) (lf 117108525670547) (lf 117108525670547)) (node (lf 135802505339063) (lf 1035945568885194792) (lf 135802505339063) (lf 135802505339063)) (node (lf 66526963769417) (lf 137997836353544) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326221) (lf 792708306576998408) (lf 3326221) (lf 3326221))) (node (node (lf 4228112407) (lf 117659287601196) (lf 4228112407) (lf 4228112407)) (node (lf 105015575691422) (lf 1035926877187293236) (lf 105015575691422) (lf 105015575691422)) (node (lf 1843422) (lf 1130525562193559572) (lf 1843422) (lf 1843422)) (node (lf 3473719) (lf 8191264172823892541452) (lf 3473719) (lf 3473719)))) (node (node (node (lf 11074084997) (lf 3482023) (lf 999889283538255904) (lf 11074084997)) (node (lf 32438747504683) (lf 123159664394326) (lf 32438747504683) (lf 32438747504683)) (node (lf 58829040083011) (lf 1008926169741606970) (lf 58829040083011) (lf 58829040083011)) (node (lf 1941677) (lf 1103503965637296166) (lf 1941677) (lf 1941677))) (node (node (lf 1302673) (lf 136347495235595) (lf 828755795293700138) (lf 1302673)) (node (lf 11215908654132681342992) (lf 1008892086894460956) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14430134419) (lf 981901275455766612) (lf 14430134419) (lf 14430134419)) (node (lf 16712130775) (lf 5460866824533992112136) (lf 16712130775) (lf 16712130775))) (node (node (lf 10256777031044682629126) (lf 1053967664244621323) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1515577) (lf 6715425585324827770924) (lf 1515577) (lf 1515577)) (node (lf 1117012018962530504) (lf 134699301863432) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3326231) (lf 5534689831825006821388) (lf 3326231) (lf 3326231))) (node (node (lf 1335331) (lf 126455917625396) (lf 1335331) (lf 1335331)) (node (lf 5033730115) (lf 8043735278220454035508) (lf 5033730115) (lf 5033730115)) (node (lf 15772442787) (lf 137998776270870) (lf 15772442787) (lf 15772442787)) (node (lf 3547567) (lf 6493992585651732906004) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9740205152083120300038) (lf 3383707) (lf 7010528450110397169700) (lf 9740205152083120300038)) (node (lf 26941055131685) (lf 15033417824) (lf 26941055131685) (lf 26941055131685)) (node (lf 8634058123378647646346) (lf 9150548936441364922432) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040911055) (lf 1130534359763107882) (lf 16040911055) (lf 16040911055))) (node (node (lf 3288473609) (lf 981883684142137396) (lf 855785089639366712) (lf 3288473609)) (node (lf 12148170899) (lf 1008905279020367912) (lf 12148170899) (lf 12148170899)) (node (lf 1098997070630109332) (lf 1117010363788755030) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 8523735135) (lf 6789077433839769534472) (lf 8523735135) (lf 8523735135))) (node (node (lf 85231410240267290920763402) (lf 112160655638556) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 136902151184567) (lf 981879282807029804) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332690034775) (lf 1130496974353940492) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227943) (lf 6125012663782550487052) (lf 3227943) (lf 3227943))) (node (node (lf 29140078370853) (lf 12214845494) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926681079912863791333380) (lf 9150639001836842729524) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13208400242012121219110) (lf 137999044706330) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3539277) (lf 7969786154746709934100) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 286731) (lf 3440987) (lf 7453250300183650320406) (lf 286731)) (node (lf 56628003282983) (lf 136352327729216) (lf 56628003282983) (lf 56628003282983)) (node (lf 14430101705) (lf 963870384271835190) (lf 14430101705) (lf 14430101705)) (node (lf 16711999689) (lf 1103478676735262756) (lf 16711999689) (lf 16711999689))) (node (node (lf 81000833945388945089052676) (lf 16644137080) (lf 972867685371740196) (lf 81000833945388945089052676)) (node (lf 1062946280693858444) (lf 6715425576528734748700) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7449747535) (lf 8486466154184659615816) (lf 7449747535) (lf 7449747535)) (node (lf 2007219) (lf 1130514569895690302) (lf 2007219) (lf 2007219))) (node (node (lf 12013723795) (lf 1008911876090232843) (lf 12013723795) (lf 12013723795)) (node (lf 1499191) (lf 954873077803057192) (lf 1499191) (lf 1499191)) (node (lf 16577650839) (lf 9150639029324633423974) (lf 16577650839) (lf 16577650839)) (node (lf 3547567) (lf 6789149491433807593480) (lf 3547567) (lf 3547567))) (node (node (lf 10537353364) (lf 15033172008) (lf 10537353364) (lf 10537353364)) (node (lf 69823216705591) (lf 9150611975841031946284) (lf 69823216705591) (lf 69823216705591)) (node (lf 1008928926708908190) (lf 1103472078591655956) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3244337) (lf 6494019602851450667020) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1089541) (lf 3408231) (lf 6789149501329412243482) (lf 1089541)) (node (lf 31338833174565) (lf 128656551526476) (lf 31338833174565) (lf 31338833174565)) (node (lf 14564270277) (lf 105561572507706) (lf 14564270277) (lf 14564270277)) (node (lf 129207851638955) (lf 1130496976098770982) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 139275) (lf 94567328481320) (lf 8781478932684030279718) (lf 139275)) (node (lf 11745452199) (lf 8043699236229295472668) (lf 11745452199) (lf 11745452199)) (node (lf 12396644407632502259728) (lf 981896877409255500) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2023543) (lf 1103500669518282826) (lf 2023543) (lf 2023543))) (node (node (lf 117110136348821) (lf 1008922871206674443) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015642841239) (lf 1053962166686400552) (lf 105015642841239) (lf 105015642841239)) (node (lf 119311441764553) (lf 1130494775062216712) (lf 119311441764553) (lf 119311441764553)) (node (lf 3260687) (lf 7231952413996934955016) (lf 3260687) (lf 3260687))) (node (node (lf 12819095707) (lf 128654404042796) (lf 12819095707) (lf 12819095707)) (node (lf 35738356162593) (lf 8486367063997741006900) (lf 35738356162593) (lf 35738356162593)) (node (lf 6913040483) (lf 1103472078725873686) (lf 6913040483) (lf 6913040483)) (node (lf 3359035) (lf 6125012668180596998164) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221601413) (lf 3473779) (lf 91264834125856) (lf 13221601413)) (node (lf 90067113590792198824411146) (lf 136353804124246) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99739700883462732043010058) (lf 123153758814266) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1957999) (lf 1103483075184492586) (lf 1957999) (lf 1957999))) (node (node (lf 1433739) (lf 810742500255236140) (lf 909820588586516522) (lf 1433739)) (node (lf 12953460911) (lf 94561892663336) (lf 12953460911) (lf 12953460911)) (node (lf 48933972369477) (lf 1026937271729553492) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577650871) (lf 7231754255613330292744) (lf 16577650871) (lf 16577650871))) (node (node (lf 118209782145171) (lf 1117021358502264843) (lf 118209782145171) (lf 118209782145171)) (node (lf 35737953558569) (lf 7822230229749414133804) (lf 35737953558569) (lf 35737953558569)) (node (lf 52232909840411) (lf 1130525561388253192) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277083) (lf 6124985642184786214924) (lf 3277083) (lf 3277083))) (node (node (lf 11208532131) (lf 12214288438) (lf 11208532131) (lf 11208532131)) (node (lf 15235326147) (lf 8486466143189543338036) (lf 15235326147) (lf 15235326147)) (node (lf 195719848542244) (lf 1130534358420930582) (lf 195719848542244) (lf 195719848542244)) (node (lf 3260741) (lf 7453223277486374420500) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13422895236) (lf 1138728) (lf 7969759141945038684196) (lf 13422895236)) (node (lf 1351106279510458404) (lf 15301853284) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 44535388921869) (lf 8412724209487914467392) (lf 44535388921869) (lf 44535388921869)) (node (lf 1076488969238724782) (lf 138000521101360) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 5436219409) (lf 1116991671687872523) (lf 7969876246530466807864) (lf 5436219409)) (node (lf 1482805) (lf 918834384642424872) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 1008926171754922074) (lf 1761367) (lf 1761367)) (node (lf 1040505) (lf 738665108095631368) (lf 1040505) (lf 1040505))) (node (node (lf 87421711769747) (lf 123155772080156) (lf 87421711769747) (lf 87421711769747)) (node (lf 136351858475188) (lf 864785694911365164) (lf 136351858475188) (lf 136351858475188)) (node (lf 52232909938767) (lf 1130507969470382092) (lf 52232909938767) (lf 52232909938767)) (node (lf 3457321) (lf 7969687071156861091852) (lf 3457321) (lf 3457321))) (node (node (lf 99517413499043) (lf 14362001466) (lf 99517413499043) (lf 99517413499043)) (node (lf 125907840311491) (lf 981884780365168694) (lf 125907840311491) (lf 125907840311491)) (node (lf 1958119) (lf 137999715434528) (lf 1958119) (lf 1958119)) (node (lf 3260753) (lf 828743700665794580) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162463) (lf 972859988790345750) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 117661166649416) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 117661570236610) (lf 981884782781349942) (lf 117661570236610) (lf 117661570236610)) (node (lf 2040009) (lf 1103486373316771876) (lf 2040009) (lf 2040009))) (node (node (lf 95118293082253) (lf 85771235426332) (lf 6789167522324991524902) (lf 95118293082253)) (node (lf 4228259887) (lf 819740897981153308) (lf 4228259887) (lf 4228259887)) (node (lf 1695947) (lf 9150566955237920948296) (lf 1695947) (lf 1695947)) (node (lf 2023603) (lf 1130525565012131902) (lf 2023603) (lf 2023603))) (node (node (lf 7748434236364146507923) (lf 105561572507659) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638307581975) (lf 954875276826345512) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106603593) (lf 1130480481410842632) (lf 48934106603593) (lf 48934106603593)) (node (lf 3260681) (lf 7969741112153366380552) (lf 3260681) (lf 3260681))) (node (node (lf 1302559) (lf 16643981352) (lf 1302559) (lf 1302559)) (node (lf 96114251522628260181950494) (lf 1116987274044571692) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 53332690018385) (lf 1130504671472320532) (lf 53332690018385) (lf 53332690018385)) (node (lf 3391797) (lf 7010555458514021908492) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4630585349) (lf 3391851) (lf 828746999200677914) (lf 4630585349)) (node (lf 31338833174537) (lf 119860995244116) (lf 31338833174537) (lf 31338833174537)) (node (lf 14564270217) (lf 981896874993221690) (lf 14564270217) (lf 14564270217)) (node (lf 9224435015574619766954) (lf 1130504672680280102) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 253963) (lf 100064886702120) (lf 7969876236634862157862) (lf 253963)) (node (lf 16040452263) (lf 7896161312436369653788) (lf 16040452263) (lf 16040452263)) (node (lf 6107603027) (lf 1035940072937799756) (lf 6107603027) (lf 6107603027)) (node (lf 8121147447) (lf 134704670638160) (lf 8121147447) (lf 8121147447))) (node (node (lf 954862087519248530) (lf 1026940571136852058) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 135802505322647) (lf 1035951066443415592) (lf 135802505322647) (lf 135802505322647)) (node (lf 136903762043081) (lf 1103483072902791176) (lf 136903762043081) (lf 136903762043081)) (node (lf 3195157) (lf 8191183105831576469512) (lf 3195157) (lf 3195157))) (node (node (lf 14966841503) (lf 105565196386356) (lf 14966841503) (lf 14966841503)) (node (lf 4362477601) (lf 8043681235024925491252) (lf 4362477601) (lf 4362477601)) (node (lf 15504023779) (lf 1130496975025029142) (lf 15504023779) (lf 15504023779)) (node (lf 3506491) (lf 7969687075554907602964) (lf 3506491) (lf 3506491)))) (node (node (node (lf 73735) (lf 3375481) (lf 972885277557686304) (lf 73735)) (node (lf 129204361732267) (lf 126458467762266) (lf 129204361732267) (lf 129204361732267)) (node (lf 113813212455107) (lf 7896107289032050409536) (lf 113813212455107) (lf 113813212455107)) (node (lf 69826438324271) (lf 1130511270018580522) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1695919) (lf 918828887084204043) (lf 7453313364872084783152) (lf 1695919)) (node (lf 12953460881) (lf 1008900880973791272) (lf 12953460881) (lf 12953460881)) (node (lf 1531272257522515988) (lf 8412697199984778100822) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 16712130745) (lf 6051198663690790535176) (lf 16712130745) (lf 16712130745))) (node (node (lf 117659959222418) (lf 136348771008632) (lf 117659959222418) (lf 117659959222418)) (node (lf 66524816023605) (lf 8486313016404165951532) (lf 66524816023605) (lf 66524816023605)) (node (lf 1558295504352788506) (lf 1130485979237498892) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3178785) (lf 7010429357724455305228) (lf 3178785) (lf 3178785))) (node (node (lf 11476983971) (lf 116560447045686) (lf 11476983971) (lf 11476983971)) (node (lf 14161633475) (lf 9150566944242804670516) (lf 14161633475) (lf 14161633475)) (node (lf 15369789637) (lf 1130493676758532122) (lf 15369789637) (lf 15369789637)) (node (lf 3162443) (lf 6789149498030877360148) (lf 3162443) (lf 3162443)))) (node (node (node (lf 106507) (lf 1138746) (lf 7453277329477995986980) (lf 106507)) (node (lf 97318390292645) (lf 136355146301546) (lf 97318390292645) (lf 97318390292645)) (node (lf 1495239061920055308) (lf 1026926276613275712) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 15973843120) (lf 1103486374658949176) (lf 15973843120) (lf 15973843120))) (node (node (lf 96766755176584) (lf 864791188308672523) (lf 8781560007372927746104) (lf 96766755176584)) (node (lf 1387139475112869908) (lf 100064014286888) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14564384979) (lf 9150639022727563657306) (lf 14564384979) (lf 14564384979)) (node (lf 991297) (lf 74772159660040) (lf 991297) (lf 991297))) (node (node (lf 8043492070650799079562) (lf 136349911810076) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1414164371814629418) (lf 8486421102795223040044) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 105785658228184424664121374) (lf 134699570298892) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3244331) (lf 828739301008474124) (lf 3244331) (lf 3244331))) (node (node (lf 125906229502117) (lf 15704342586) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377215173) (lf 8043645207327418089526) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892519) (lf 134702522892320) (lf 1892519) (lf 1892519)) (node (lf 3391829) (lf 882786896194338836) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 90117) (lf 3359063) (lf 8191327227616722354196) (lf 90117)) (node (lf 1026915284114751620) (lf 116561118134336) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125908377182341) (lf 7896107283534492270646) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040911015) (lf 16844980256) (lf 16040911015) (lf 16040911015))) (node (node (lf 1269899) (lf 14630469643) (lf 7969822192339821985828) (lf 1269899)) (node (lf 97318390243469) (lf 981870486713860124) (lf 97318390243469) (lf 97318390243469)) (node (lf 112713499443340) (lf 1116998269160849472) (lf 112713499443340) (lf 112713499443340)) (node (lf 811059) (lf 134702523088952) (lf 811059) (lf 811059))) (node (node (lf 3422773267) (lf 105557411708939) (lf 972881979022901310) (lf 3422773267)) (node (lf 99517816152213) (lf 8456192040) (lf 99517816152213) (lf 99517816152213)) (node (lf 14564384919) (lf 1035951068054077536) (lf 14564384919) (lf 14564384919)) (node (lf 3219847) (lf 6789140484234552836104) (lf 3219847) (lf 3219847))) (node (node (lf 18143888236565) (lf 475176) (lf 18143888236565) (lf 18143888236565)) (node (lf 1564735) (lf 954857687458938924) (lf 1564735) (lf 1564735)) (node (lf 123710025195679) (lf 1103512759985618956) (lf 123710025195679) (lf 123710025195679)) (node (lf 3391789) (lf 7010501415318493364236) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1204363) (lf 3375461) (lf 828746997589868570) (lf 1204363)) (node (lf 127005875364007) (lf 136352864600136) (lf 127005875364007) (lf 127005875364007)) (node (lf 1646665) (lf 1053942376819408950) (lf 1646665) (lf 1646665)) (node (lf 1630363545429098570) (lf 134701180911652) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 112711552835717) (lf 918820090991050759) (lf 8781442903887011250214) (lf 112711552835717)) (node (lf 4228243495) (lf 918820090991296540) (lf 4228243495) (lf 4228243495)) (node (lf 16040845519) (lf 1053952272424058952) (lf 16040845519) (lf 16040845519)) (node (lf 1859763) (lf 134703328395332) (lf 1859763) (lf 1859763))) (node (node (lf 10182981059645083369476) (lf 1053952271081603083) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 101717107957911) (lf 1026937269984591912) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287332425) (lf 1103466580228128776) (lf 53332287332425) (lf 53332287332425)) (node (lf 3244301) (lf 6789194527430081380360) (lf 3244301) (lf 3244301))) (node (node (lf 2080595991) (lf 109962706092076) (lf 2080595991) (lf 2080595991)) (node (lf 105565935550622) (lf 9150404814656219037748) (lf 105565935550622) (lf 105565935550622)) (node (lf 53332287299617) (lf 134700107169812) (lf 53332287299617) (lf 53332287299617)) (node (lf 3359031) (lf 828739302619283468) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630814725) (lf 3285391) (lf 792723697592205344) (lf 4630814725)) (node (lf 10920724719606218145828) (lf 136353669906516) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 14564270217) (lf 1035944469373550650) (lf 14564270217) (lf 14564270217)) (node (lf 15906726061) (lf 134701315129382) (lf 15906726061) (lf 15906726061))) (node (node (lf 647215) (lf 125353654517800) (lf 7010555475006696325162) (lf 647215)) (node (lf 35737416605737) (lf 9150566931048665137180) (lf 35737416605737) (lf 35737416605737)) (node (lf 14295916691) (lf 9150548947436481200212) (lf 14295916691) (lf 14295916691)) (node (lf 7986798647) (lf 1130525566756962392) (lf 7986798647) (lf 7986798647))) (node (node (lf 30238650327059) (lf 1117015862219309152) (lf 30238650327059) (lf 30238650327059)) (node (lf 9076626847213796245654) (lf 125352782102568) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9150593986187843240136) (lf 1130511267736879112) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3227927) (lf 972852292208951304) (lf 3227927) (lf 3227927))) (node (node (lf 87046201075363972919820304) (lf 119858847760436) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 106115624272048) (lf 8486421107193269551156) (lf 106115624272048) (lf 106115624272048)) (node (lf 15504007363) (lf 1103489670912180246) (lf 15504007363) (lf 15504007363)) (node (lf 3277119) (lf 855765297221861396) (lf 3277119) (lf 3277119)))) (node (node (node (lf 9740061023700435124228) (lf 3187075) (lf 7453232293481722200100) (lf 9740061023700435124228)) (node (lf 1053936882281627786) (lf 126458870415456) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8043708269824413548682) (lf 9150539929242110165056) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040943847) (lf 1130522265135022122) (lf 16040943847) (lf 16040943847))) (node (node (lf 3288473613) (lf 1053936877918584843) (lf 7969876242132420296752) (lf 3288473613)) (node (lf 3959873587) (lf 918833285130780712) (lf 3959873587) (lf 3959873587)) (node (lf 117112149942421) (lf 8486529212276024311894) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056429) (lf 7231790284410349322248) (lf 2056429) (lf 2056429))) (node (node (lf 50031738724379) (lf 10469457948) (lf 50031738724379) (lf 50031738724379)) (node (lf 11511308769138242404392) (lf 8412535047308448284716) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1126020317460381850) (lf 1103472078054785036) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3326241) (lf 8191020978444014092300) (lf 3326241) (lf 3326241))) (node (node (lf 8338730055520019054755) (lf 126456051843126) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55531042054213) (lf 1026919679543509044) (lf 55531042054213) (lf 55531042054213)) (node (lf 9003074083391570215076) (lf 1130504671874973722) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3375437) (lf 8191102047635353419796) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 155655) (lf 3277145) (lf 7231862349700968775702) (lf 155655)) (node (lf 1368103) (lf 125357211287616) (lf 1368103) (lf 1368103)) (node (lf 8412670170696942895236) (lf 954863185017077814) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15504023753) (lf 1130494776941264932) (lf 15504023753) (lf 15504023753))) (node (node (lf 24740152582149) (lf 15301959780) (lf 7969876235535350530084) (lf 24740152582149)) (node (lf 1062946280693907620) (lf 6715389547731715719196) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1695823) (lf 954873080621727816) (lf 1695823) (lf 1695823)) (node (lf 2056437) (lf 1130525564609478712) (lf 2056437) (lf 2056437))) (node (node (lf 12013707411) (lf 136347495383051) (lf 12013707411) (lf 12013707411)) (node (lf 9002839869819446395028) (lf 1116998268757737512) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430134423) (lf 8634112179761805312100) (lf 14430134423) (lf 14430134423)) (node (lf 3285391) (lf 8191093033839028895752) (lf 3285391) (lf 3285391))) (node (node (lf 1279038238836817932) (lf 14227767336) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 35738356211759) (lf 8412724198492798189612) (lf 35738356211759) (lf 35738356211759)) (node (lf 1008928926708973774) (lf 1130488178797658132) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3522861) (lf 6789149493632830849036) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1597587) (lf 3506533) (lf 6493992588950267789338) (lf 1597587)) (node (lf 126456052433063) (lf 119860458373196) (lf 126456052433063) (lf 126456052433063)) (node (lf 48933703852041) (lf 1035933474257109050) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407411962059) (lf 1130525563267301412) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 7527046280383705464964) (lf 1116978477548142603) (lf 828753596270444582) (lf 7527046280383705464964)) (node (lf 11879702695) (lf 8043645193033766928412) (lf 11879702695) (lf 11879702695)) (node (lf 101553310987325458780586000) (lf 8486466156383682871372) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007269) (lf 1130534361507938372) (lf 2007269) (lf 2007269))) (node (node (lf 117110136283283) (lf 1053954470104891403) (lf 117110136283283) (lf 117110136283283)) (node (lf 101717107859607) (lf 117656200593448) (lf 101717107859607) (lf 101717107859607)) (node (lf 12691792317210438565960) (lf 1103472077786349576) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3162383) (lf 7969786148149640167432) (lf 3162383) (lf 3162383))) (node (node (lf 6375596055) (lf 119858310889516) (lf 6375596055) (lf 6375596055)) (node (lf 1581121) (lf 98964502691892) (lf 1581121) (lf 1581121)) (node (lf 15101313240) (lf 1130534358286712852) (lf 15101313240) (lf 15101313240)) (node (lf 3522871) (lf 6051207677487115059220) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13221568645) (lf 3359091) (lf 792724797103849504) (lf 13221568645)) (node (lf 58827026571307) (lf 125358687682646) (lf 58827026571307) (lf 58827026571307)) (node (lf 58829979623499) (lf 1035947767908483130) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906676941) (lf 1130525563401519142) (lf 15906676941) (lf 15906676941))) (node (node (lf 1433745) (lf 8456044555) (lf 7969822195638356869162) (lf 1433745)) (node (lf 11215908654132681310224) (lf 9150638988642703196188) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14698569923) (lf 8412724220483030745172) (lf 14698569923) (lf 14698569923)) (node (lf 16712130743) (lf 5682227753418909384712) (lf 16712130743) (lf 16712130743))) (node (node (lf 10256777044238822162438) (lf 1053967666459263076) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 35737953558581) (lf 810742494819418156) (lf 35737953558581) (lf 35737953558581)) (node (lf 1117015867454570696) (lf 137997836746760) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3162395) (lf 5682263784414951669772) (lf 3162395) (lf 3162395))) (node (node (lf 2617548835) (lf 128654940913716) (lf 2617548835) (lf 2617548835)) (node (lf 1614019) (lf 8486457135990288580660) (lf 1614019) (lf 1614019)) (node (lf 8634112179769926238370) (lf 1103500666028621846) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3178821) (lf 6789140490831622602772) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9664798852) (lf 10469212171) (lf 7231889378995314442276) (lf 9664798852)) (node (lf 26941055131661) (lf 126459138850916) (lf 26941055131661) (lf 26941055131661)) (node (lf 8634058124478159274122) (lf 8265123235300205346880) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911023) (lf 1130507971886301232) (lf 16040911023) (lf 16040911023))) (node (node (lf 5435957257) (lf 1026919677798285323) (lf 7969849224932702535736) (lf 5435957257)) (node (lf 12282388643) (lf 98964502642728) (lf 12282388643) (lf 12282388643)) (node (lf 9002984002601856041108) (lf 8412724223781565628506) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8523735103) (lf 7969669054559328321544) (lf 8523735103) (lf 8523735103))) (node (node (lf 85232590831888008332066826) (lf 116558702215196) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 136902151184565) (lf 1026915279751823404) (lf 136902151184565) (lf 136902151184565)) (node (lf 69825498701915) (lf 1130500272888872972) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260711) (lf 6272586616372495335436) (lf 3260711) (lf 3260711))) (node (node (lf 55528357437477) (lf 12885426234) (lf 55528357437477) (lf 55528357437477)) (node (lf 112713432342723) (lf 1116991672091082804) (lf 112713432342723) (lf 112713432342723)) (node (lf 1612353544697692198) (lf 1130525562596212762) (lf 1612353544697692198) (lf 1612353544697692198)) (node (lf 3178833) (lf 8191147083631627206676) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 286739) (lf 3473755) (lf 7231952421693516349462) (lf 286739)) (node (lf 56628540153895) (lf 12885934144) (lf 56628540153895) (lf 56628540153895)) (node (lf 15503909065) (lf 8265123229802647207990) (lf 15503909065) (lf 15503909065)) (node (lf 2040037) (lf 1130500274499485732) (lf 2040037) (lf 2040037))) (node (node (lf 81000834017446539126980612) (lf 1032199) (lf 999889283538616356) (lf 81000834017446539126980612)) (node (lf 1433647) (lf 7527082315773431414812) (lf 1433647) (lf 1433647)) (node (lf 6375989323) (lf 9150548940839411433544) (lf 6375989323) (lf 6375989323)) (node (lf 2056439) (lf 138001460625470) (lf 2056439) (lf 2056439))) (node (node (lf 14161207443) (lf 1026926274868150283) (lf 14161207443) (lf 14161207443)) (node (lf 34638441930791) (lf 963880277192015912) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076798002144061571222) (lf 1053968765098475622) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3178761) (lf 7231871349203642138632) (lf 3178761) (lf 3178761))) (node (node (lf 10537353356) (lf 15301640232) (lf 10537353356) (lf 10537353356)) (node (lf 96111964126363120197550110) (lf 1026915281496997932) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1008928926440472734) (lf 1130494775867523092) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3260721) (lf 7010528436916257636364) (lf 3260721) (lf 3260721)))) (node (node (node (lf 872488965) (lf 3457383) (lf 6494019610548032061466) (lf 872488965)) (node (lf 22542605918217) (lf 136353133035596) (lf 22542605918217) (lf 22542605918217)) (node (lf 1646789) (lf 963880277192015930) (lf 1646789) (lf 1646789)) (node (lf 9224444023324234498250) (lf 1103478676869480486) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 253969) (lf 98959536488459) (lf 7231979452087373643814) (lf 253969)) (node (lf 12819226795) (lf 8265060165114212745244) (lf 12819226795) (lf 12819226795)) (node (lf 12396644407632368042000) (lf 8412724216084984234060) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 8523817079) (lf 1130522267282505802) (lf 8523817079) (lf 8523817079))) (node (node (lf 117110136283269) (lf 1053958868151468043) (lf 117110136283269) (lf 117110136283269)) (node (lf 100617327796375) (lf 1117012562409111592) (lf 100617327796375) (lf 100617327796375)) (node (lf 136903762043093) (lf 1130496974085505032) (lf 136903762043093) (lf 136903762043093)) (node (lf 3293455) (lf 7453313342881852227592) (lf 3293455) (lf 3293455))) (node (node (lf 14966579355) (lf 136350985551916) (lf 14966579355) (lf 14966579355)) (node (lf 4362592305) (lf 9150449850652492824628) (lf 4362592305) (lf 4362592305)) (node (lf 7181475939) (lf 1130493676490096662) (lf 7181475939) (lf 7181475939)) (node (lf 3391803) (lf 6272586620770541846548) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074183301) (lf 3506547) (lf 909820588183601184) (lf 11074183301)) (node (lf 90068884478223274941366282) (lf 14362329174) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99740291179273090748661770) (lf 125352782102586) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826438324327) (lf 1130504672948715562) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1695883) (lf 94561892663307) (lf 8191264189316566958122) (lf 1695883)) (node (lf 106114751766673) (lf 864785690750451752) (lf 106114751766673) (lf 106114751766673)) (node (lf 48933972369429) (lf 1035944470984310868) (lf 48933972369429) (lf 48933972369429)) (node (lf 2039929) (lf 7969624018563054534664) (lf 2039929) (lf 2039929))) (node (node (lf 118209782210711) (lf 128651317035019) (lf 118209782210711) (lf 118209782210711)) (node (lf 66524816023607) (lf 7896017206044386557996) (lf 66524816023607) (lf 66524816023607)) (node (lf 1558297154224275530) (lf 1130534357481406472) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3293467) (lf 6272559594774731063308) (lf 3293467) (lf 3293467))) (node (node (lf 11476967587) (lf 105565330604086) (lf 11476967587) (lf 11476967587)) (node (lf 1663171) (lf 963869284760207412) (lf 1663171) (lf 1663171)) (node (lf 1603336999258325028) (lf 134700509429786) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3342661) (lf 7969732111551181389844) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13422952585) (lf 11543085067) (lf 8191120070829955956772) (lf 13422952585)) (node (lf 11068262641749675245580) (lf 128658296356966) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 42336231399437) (lf 8634085138372831739968) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958125) (lf 1103500667773452336) (lf 1958125) (lf 1958125))) (node (node (lf 9731940489) (lf 98964502642699) (lf 8191237175415384080440) (lf 9731940489)) (node (lf 31339638579237) (lf 981884780365135912) (lf 31339638579237) (lf 31339638579237)) (node (lf 52232775720983) (lf 8486529214475047567450) (lf 52232775720983) (lf 52232775720983)) (node (lf 1040481) (lf 747672307484590088) (lf 1040481) (lf 1040481))) (node (node (lf 120407194837147) (lf 125354795368476) (lf 120407194837147) (lf 120407194837147)) (node (lf 136352328261814) (lf 7822338316140471222316) (lf 136352328261814) (lf 136352328261814)) (node (lf 69825364451415) (lf 1103489670241091596) (lf 69825364451415) (lf 69825364451415)) (node (lf 3522857) (lf 738667307118886924) (lf 3522857) (lf 3522857))) (node (node (lf 125905692565667) (lf 15033172026) (lf 125905692565667) (lf 125905692565667)) (node (lf 125908377182403) (lf 1008906378532044854) (lf 125908377182403) (lf 125908377182403)) (node (lf 16040911015) (lf 137999849668640) (lf 16040911015) (lf 16040911015)) (node (lf 3293521) (lf 7969822183543728963604) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 1138821) (lf 3277151) (lf 8191327228716233981974) (lf 1138821)) (node (lf 88859811120682653817520134) (lf 123158724870216) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 126457663258818) (lf 8486511180285328752694) (lf 126457663258818) (lf 126457663258818)) (node (lf 136354878750920) (lf 1130507971080994852) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 112710479126669) (lf 774704907143184412) (lf 7453250308979743342630) (lf 112710479126669)) (node (lf 7449485359) (lf 7527091322972686172188) (lf 7449485359) (lf 7449485359)) (node (lf 14966972619) (lf 981894678385999944) (lf 14966972619) (lf 14966972619)) (node (lf 2056419) (lf 1103512763341062206) (lf 2056419) (lf 2056419))) (node (node (lf 1220629) (lf 918844280247222279) (lf 1220629) (lf 1220629)) (node (lf 93694038668630720082395158) (lf 981896874993221672) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 66526426882133) (lf 1103463281693196296) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293449) (lf 8781397851398063046664) (lf 3293449) (lf 3293449))) (node (node (lf 2214846491) (lf 1032232) (lf 2214846491) (lf 2214846491)) (node (lf 106115691372719) (lf 7084369478396991160372) (lf 106115691372719) (lf 106115691372719)) (node (lf 53332690018337) (lf 1103486372243030036) (lf 53332690018337) (lf 53332690018337)) (node (lf 3424565) (lf 7453277316283856453644) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1409392645) (lf 3441003) (lf 7969876230037792391194) (lf 1409392645)) (node (lf 31339370061861) (lf 123159530176596) (lf 31339370061861) (lf 31339370061861)) (node (lf 1646729) (lf 1035940071326974010) (lf 1646729) (lf 1646729)) (node (lf 9224444022773874507946) (lf 1130507971215212582) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 385035) (lf 105557411561483) (lf 972868784883367974) (lf 385035)) (node (lf 16040583343) (lf 8043735265026314502172) (lf 16040583343) (lf 16040583343)) (node (lf 6107619411) (lf 1053954471447314508) (lf 6107619411) (lf 6107619411)) (node (lf 8523800679) (lf 138003608223824) (lf 8523800679) (lf 8523800679))) (node (node (lf 954862087049461892) (lf 1053962166686400523) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 135801968320663) (lf 1053965465221333032) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709622493385) (lf 1130504670667014152) (lf 123709622493385) (lf 123709622493385)) (node (lf 3227925) (lf 8781478916191355863048) (lf 3227925) (lf 3227925))) (node (node (lf 999903581552459926) (lf 109963242962996) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 106115691389105) (lf 900818889976905780) (lf 106115691389105) (lf 106115691389105)) (node (lf 15772459235) (lf 1130500273559961622) (lf 15772459235) (lf 15772459235)) (node (lf 3522875) (lf 738671705165398036) (lf 3522875) (lf 3522875)))) (node (node (node (lf 188423) (lf 3408249) (lf 118753162035232) (lf 188423)) (node (lf 129204227498147) (lf 128657491050586) (lf 129204227498147) (lf 129204227498147)) (node (lf 120410282221763) (lf 9150485886046581620800) (lf 120410282221763) (lf 120410282221763)) (node (lf 69826438291535) (lf 1130514568553513002) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 927837191354318986) (lf 981879282806915079) (lf 828759093828583472) (lf 927837191354318986)) (node (lf 864788446912544912) (lf 1035922479140667432) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1531270608053633044) (lf 9150566962934502342742) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16711884985) (lf 6124985639985762959368) (lf 16711884985) (lf 16711884985))) (node (node (lf 117659959279767) (lf 10469310492) (lf 117659959279767) (lf 117659959279767)) (node (lf 66524279119913) (lf 8633886968994110799916) (lf 66524279119913) (lf 66524279119913)) (node (lf 122610245066907) (lf 1103466580496564236) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211553) (lf 7231790286609372577804) (lf 3211553) (lf 3211553))) (node (node (lf 12013854883) (lf 117659958689846) (lf 12013854883) (lf 12013854883)) (node (lf 15235375299) (lf 981883683269722164) (lf 15235375299) (lf 15235375299)) (node (lf 125909316706469) (lf 1130494776270176282) (lf 125909316706469) (lf 125909316706469)) (node (lf 3195211) (lf 7010510426915794632724) (lf 3195211) (lf 3195211)))) (node (node (node (lf 221195) (lf 12885426183) (lf 7969786163542802956324) (lf 221195)) (node (lf 97318390292621) (lf 15704506474) (lf 97318390292621) (lf 97318390292621)) (node (lf 112713566560397) (lf 9150620994035402981440) (lf 112713566560397) (lf 112713566560397)) (node (lf 974947) (lf 1130507972423172152) (lf 974947) (lf 974947))) (node (node (lf 1204243) (lf 918834388870463542) (lf 972878680488017976) (lf 1204243)) (node (lf 1387137825643986964) (lf 105557411708968) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 119311441748119) (lf 1053962168028708954) (lf 119311441748119) (lf 119311441748119)) (node (lf 794689) (lf 972852292208558088) (lf 794689) (lf 794689))) (node (node (lf 981871590655615114) (lf 10470015004) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1414164371814629402) (lf 8633995055385167888428) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 105785658228184424395685918) (lf 137998105182220) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3260715) (lf 855760899175350284) (lf 3260715) (lf 3260715))) (node (node (lf 125905692565637) (lf 16643981370) (lf 125905692565637) (lf 125905692565637)) (node (lf 117111478853765) (lf 8265006136212335362102) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040911075) (lf 138001057775648) (lf 16040911075) (lf 16040911075)) (node (lf 3424597) (lf 7969876226739257507860) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 155653) (lf 3408215) (lf 693636808134836246) (lf 155653)) (node (lf 1026919682161262724) (lf 117660629778496) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8412670172896167502018) (lf 8265042165009354391606) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16577781927) (lf 138003608223776) (lf 16577781927) (lf 16577781927))) (node (node (lf 1400971) (lf 15033171975) (lf 7453340379872779288612) (lf 1400971)) (node (lf 130304007577765) (lf 1026906483658653724) (lf 130304007577765) (lf 130304007577765)) (node (lf 129756131049612) (lf 7896125307828606435400) (lf 129756131049612) (lf 129756131049612)) (node (lf 679987) (lf 138001057972280) (lf 679987) (lf 679987))) (node (node (lf 5570256915) (lf 119856096297018) (lf 8191327250706466537534) (lf 5570256915)) (node (lf 101716973625493) (lf 918839882200645672) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804250415255) (lf 9150639026026098540640) (lf 135804250415255) (lf 135804250415255)) (node (lf 3227907) (lf 7231862342004387381256) (lf 3227907) (lf 3227907))) (node (node (lf 18143888236557) (lf 12885426216) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738356244535) (lf 8486484153190006341676) (lf 35738356244535) (lf 35738356244535)) (node (lf 123710025162959) (lf 1130534357749841932) (lf 123710025162959) (lf 123710025162959)) (node (lf 3440941) (lf 7231862344203410636812) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1335435) (lf 3391845) (lf 855768595756744730) (lf 1335435)) (node (lf 100067236438178) (lf 13422805064) (lf 100067236438178) (lf 100067236438178)) (node (lf 48933703852101) (lf 963875879145439290) (lf 48933703852101) (lf 48933703852101)) (node (lf 1630363545429098538) (lf 137999715794980) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 112711552966797) (lf 981870490002604060) (lf 7010591501604692099110) (lf 112711552966797)) (node (lf 7449468967) (lf 981870486714007580) (lf 7449468967) (lf 7449468967)) (node (lf 44535523156041) (lf 1117002667207360584) (lf 44535523156041) (lf 44535523156041)) (node (lf 1728691) (lf 1103500669115629636) (lf 1728691) (lf 1728691))) (node (node (lf 10182981059645553156100) (lf 1117002666804314123) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 105015777091751) (lf 116556688949288) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526963769429) (lf 1130488177992351752) (lf 66526963769429) (lf 66526963769429)) (node (lf 3260685) (lf 7231916385199915925512) (lf 3260685) (lf 3260685))) (node (node (lf 4228112411) (lf 112161729380396) (lf 4228112411) (lf 4228112411)) (node (lf 105565935485086) (lf 819754096684089396) (lf 105565935485086) (lf 105565935485086)) (node (lf 15101313240) (lf 137998642053140) (lf 15101313240) (lf 15101313240)) (node (lf 3408183) (lf 7969822179145682452492) (lf 3408183) (lf 3408183)))) (node (node (node (lf 9463472261) (lf 3309935) (lf 882795691481792544) (lf 9463472261)) (node (lf 10920724719606218129416) (lf 14228111444) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1663051) (lf 116556688949306) (lf 1663051) (lf 1663051)) (node (lf 1941733) (lf 137999850012710) (lf 1941733) (lf 1941733))) (node (node (lf 81605370723245044590002182) (lf 126453166161960) (lf 7453277332776530870314) (lf 81605370723245044590002182)) (node (lf 91880723694654925561987088) (lf 981870489130188828) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14698602707) (lf 963886876946251860) (lf 14698602707) (lf 14698602707)) (node (lf 7986667575) (lf 1130534362850115672) (lf 7986667575) (lf 7986667575))) (node (node (lf 47832447049751) (lf 123153758814219) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651826838) (lf 128651317035048) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1008925627905638600) (lf 1103492968507588616) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3277079) (lf 8191327221019652587528) (lf 3277079) (lf 3277079))) (node (node (lf 10625756967207516225552) (lf 123157382692916) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 12953518256) (lf 918833288486420532) (lf 12953518256) (lf 12953518256)) (node (lf 15504007331) (lf 1130514567211335702) (lf 15504007331) (lf 15504007331)) (node (lf 3309887) (lf 972858889278324756) (lf 3309887) (lf 3309887)))) (node (node (node (lf 9740205138888510980100) (lf 3219847) (lf 7969741127546529169444) (lf 9740205138888510980100)) (node (lf 1053937981793255562) (lf 128657893703776) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8634004080183119200394) (lf 954868682575216704) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943823) (lf 1130525563669954602) (lf 16040943823) (lf 16040943823))) (node (node (lf 5435957261) (lf 1116987273641295883) (lf 972874282441506864) (lf 5435957261)) (node (lf 12282405043) (lf 963869282075574312) (lf 12282405043) (lf 12282405043)) (node (lf 119311307415701) (lf 1026938371241181270) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007277) (lf 7969660047360073564168) (lf 2007277) (lf 2007277))) (node (node (lf 50031738740763) (lf 105563585773596) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115288719541) (lf 819749698637578284) (lf 106115288719541) (lf 106115288719541)) (node (lf 9224371956382669815962) (lf 1130493675819008012) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3162407) (lf 8781316788803793485836) (lf 3162407) (lf 3162407))) (node (node (lf 1351717) (lf 128655075131446) (lf 1351717) (lf 1351717)) (node (lf 55531042086981) (lf 8634112153373526245428) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892455) (lf 1130507970409906202) (lf 1892455) (lf 1892455)) (node (lf 3457357) (lf 7453250299084138692628) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 548871) (lf 3359067) (lf 8191093041535610290198) (lf 548871)) (node (lf 30239321546787) (lf 126456722931776) (lf 30239321546787) (lf 30239321546787)) (node (lf 8412670172895966150788) (lf 8486466144289054965814) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2040039) (lf 1103475378200330276) (lf 2040039) (lf 2040039))) (node (node (lf 42334217805837) (lf 15435874315) (lf 8191237164420267802660) (lf 42334217805837)) (node (lf 1062946280693907596) (lf 8043555121041219354652) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5436465227) (lf 8265105225299742343240) (lf 5436465227) (lf 5436465227)) (node (lf 2007267) (lf 1130534360702631992) (lf 2007267) (lf 2007267))) (node (node (lf 14161191059) (lf 8456192011) (lf 14161191059) (lf 14161191059)) (node (lf 1098977826827436180) (lf 105561572507688) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16577716439) (lf 9150639028225121796196) (lf 16577716439) (lf 16577716439)) (node (lf 3318163) (lf 6272640657369000624136) (lf 3318163) (lf 3318163))) (node (node (lf 86322065875085) (lf 14362001448) (lf 86322065875085) (lf 86322065875085)) (node (lf 69823350956087) (lf 9150593961442522431532) (lf 69823350956087) (lf 69823350956087)) (node (lf 8265145767599913156766) (lf 134700106776596) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3178801) (lf 7231871351402665394188) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597603) (lf 3539301) (lf 7231862351899992031258) (lf 1597603)) (node (lf 1035927981531652258) (lf 125358016593996) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1477229061658452036) (lf 1053947873035026490) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 131407411962027) (lf 1103512761596231716) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 7527046286980976582794) (lf 85771236130844) (lf 7969822193439333613606) (lf 7527046286980976582794)) (node (lf 12819243183) (lf 8265006121918684200988) (lf 12819243183) (lf 12819243183)) (node (lf 12396576851988690042896) (lf 8486484170782192386124) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007253) (lf 134703731048522) (lf 2007253) (lf 2007253))) (node (node (lf 99516339626117) (lf 1053954472319729740) (lf 99516339626117) (lf 99516339626117)) (node (lf 135802102669479) (lf 1008926169741606952) (lf 135802102669479) (lf 135802102669479)) (node (lf 12691900407449987481672) (lf 1130493675550572552) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3211535) (lf 8781442887394336833544) (lf 3211535) (lf 3211535))) (node (node (lf 6375858207) (lf 125355869110316) (lf 6375858207) (lf 6375858207)) (node (lf 35738356228145) (lf 8265006135112823734324) (lf 35738356228145) (lf 35738356228145)) (node (lf 1843416) (lf 1130488178931875862) (lf 1843416) (lf 1843416)) (node (lf 3178809) (lf 7969669061156398088212) (lf 3178809) (lf 3178809)))) (node (node (node (lf 10000375941) (lf 3391859) (lf 828753594659684384) (lf 10000375941)) (node (lf 58827831877675) (lf 126458199326806) (lf 58827831877675) (lf 58827831877675)) (node (lf 58829979639883) (lf 1053962166686400570) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906676909) (lf 1130534359494672422) (lf 15906676909) (lf 15906676909))) (node (node (lf 1695889) (lf 810742494416699399) (lf 7453340383171314171946) (lf 1695889)) (node (lf 106114751783085) (lf 1053928083168247836) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698569875) (lf 9150593983432754987092) (lf 14698569875) (lf 14698569875)) (node (lf 16577781975) (lf 630578716770140168) (lf 16577781975) (lf 16577781975))) (node (node (lf 10256777044239291965446) (lf 1117018059967332363) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 31339772813353) (lf 7084360466799689891884) (lf 31339772813353) (lf 31339772813353)) (node (lf 1117015867454554312) (lf 1103500665089097736) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3195163) (lf 666609712812425228) (lf 3195163) (lf 3195163))) (node (node (lf 2885984291) (lf 136351522422836) (lf 2885984291) (lf 2885984291)) (node (lf 13624713411) (lf 954862085505450036) (lf 13624713411) (lf 13624713411)) (node (lf 1876069) (lf 1130525562327777302) (lf 1876069) (lf 1876069)) (node (lf 3195205) (lf 7010501419716539875348) (lf 3195205) (lf 3195205)))) (node (node (node (lf 109960827576452) (lf 10470121500) (lf 7453250307880231714852) (lf 109960827576452)) (node (lf 24741897609229) (lf 128658162139236) (lf 24741897609229) (lf 24741897609229)) (node (lf 1679437) (lf 8634058116775067467840) (lf 1679437) (lf 1679437)) (node (lf 131407411994831) (lf 1130514568956166192) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 3288604689) (lf 1026919680415924276) (lf 7453367412465659838520) (lf 3288604689)) (node (lf 12282388627) (lf 100059450884136) (lf 12282388627) (lf 12282388627)) (node (lf 1098995421161226388) (lf 8634085152666482901082) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8523604031) (lf 693629111553441800) (lf 8523604031) (lf 8523604031))) (node (node (lf 85232590957989897477251082) (lf 117658213859356) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 105565532897460) (lf 94566456180780) (lf 105565532897460) (lf 105565532897460)) (node (lf 69825498701911) (lf 1103483073171226636) (lf 69825498701911) (lf 69825498701911)) (node (lf 3309863) (lf 6789095450437302304780) (lf 3309863) (lf 3309863))) (node (node (lf 55528894308389) (lf 13422362682) (lf 55528894308389) (lf 55528894308389)) (node (lf 117111478853827) (lf 864791188308705334) (lf 117111478853827) (lf 117111478853827)) (node (lf 1892579) (lf 1130534358689366042) (lf 1892579) (lf 1892579)) (node (lf 3211601) (lf 7010591491709087449108) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 548883) (lf 3490139) (lf 828744800177422358) (lf 548883)) (node (lf 56628540203047) (lf 112163608428616) (lf 56628540203047) (lf 56628540203047)) (node (lf 15503909059) (lf 8634058111277509328950) (lf 15503909059) (lf 15503909059)) (node (lf 1876169) (lf 1103483074781839396) (lf 1876169) (lf 1876169))) (node (node (lf 81000834017453136398098442) (lf 1032203) (lf 8191327236412815376420) (lf 81000834017453136398098442)) (node (lf 3288719403) (lf 8412526031313100505116) (lf 3288719403) (lf 3288719403)) (node (lf 7449731147) (lf 963880279876485192) (lf 7449731147) (lf 7449731147)) (node (lf 2023651) (lf 1103500668712976446) (lf 2023651) (lf 2023651))) (node (node (lf 12013756563) (lf 1116998268757737483) (lf 12013756563) (lf 12013756563)) (node (lf 34638441930775) (lf 1008916274136809512) (lf 34638441930775) (lf 34638441930775)) (node (lf 1777753) (lf 1117019159881777254) (lf 1777753) (lf 1777753)) (node (lf 3211529) (lf 7453232278088559411208) (lf 3211529) (lf 3211529))) (node (node (lf 86321998758028) (lf 15435874344) (lf 86321998758028) (lf 86321998758028)) (node (lf 96114251527134608856825886) (lf 1035922480751755308) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1004422578034032798) (lf 1130496974890811412) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3309873) (lf 7453250294686092181516) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1409359877) (lf 3539303) (lf 7453250302382673575962) (lf 1409359877)) (node (lf 31339370061863) (lf 13691240524) (lf 31339370061863) (lf 31339370061863)) (node (lf 13490495625) (lf 1117002666804314170) (lf 13490495625) (lf 13490495625)) (node (lf 9224444023324234498218) (lf 1130500274633703462) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 385041) (lf 98965375057960) (lf 7453340380972290916390) (lf 385041)) (node (lf 16040452267) (lf 8633995046589074866204) (lf 16040452267) (lf 16040452267)) (node (lf 1728595) (lf 8634085144969901506636) (lf 1728595) (lf 1728595)) (node (lf 8121147495) (lf 1130525565817438282) (lf 8121147495) (lf 8121147495))) (node (node (lf 810733704834072708) (lf 1117009263874179083) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 105015642742935) (lf 119855223881768) (lf 105015642742935) (lf 105015642742935)) (node (lf 123709622509769) (lf 1103478674856214536) (lf 123709622509769) (lf 123709622509769)) (node (lf 3326223) (lf 828737103596027912) (lf 3326223) (lf 3326223))) (node (node (lf 12819095703) (lf 11543756844) (lf 12819095703) (lf 12819095703)) (node (lf 4362592289) (lf 864790092957876276) (lf 4362592289) (lf 4362592289)) (node (lf 6778806339) (lf 1103473178237517846) (lf 6778806339) (lf 6778806339)) (node (lf 3440955) (lf 6789095454835348815892) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13221666949) (lf 3539315) (lf 101160438923296) (lf 13221666949)) (node (lf 90068884532267570048622602) (lf 123159932829786) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 99740291233317385855918090) (lf 128651317035066) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 61030076833871) (lf 1130507971483648042) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1433759) (lf 94567328596012) (lf 7010591507102250238000) (lf 1433759)) (node (lf 12953460909) (lf 900814488306286632) (lf 12953460909) (lf 12953460909)) (node (lf 48933972254741) (lf 1053958869493825620) (lf 48933972254741) (lf 48933972254741)) (node (lf 1693419988264353848) (lf 5682263782215928414216) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 100066162565266) (lf 128652189614186) (lf 100066162565266) (lf 100066162565266)) (node (lf 66524279136297) (lf 8043591158634331406380) (lf 66524279136297) (lf 66524279136297)) (node (lf 1558297154224275482) (lf 1103463281961631756) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3326235) (lf 6493920523659648335884) (lf 3326235) (lf 3326235))) (node (node (lf 12013838499) (lf 109963377180726) (lf 12013838499) (lf 12013838499)) (node (lf 1728707) (lf 8412697181293080428596) (lf 1728707) (lf 1728707)) (node (lf 1603336999258325028) (lf 137999044313114) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3408201) (lf 8191093040436098662420) (lf 3408201) (lf 3408201)))) (node (node (node (lf 109960827576452) (lf 12080734260) (lf 6789194542823244169252) (lf 109960827576452)) (node (lf 1351106279510458380) (lf 136354877866086) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 44535388872717) (lf 9150593972437638709312) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958065) (lf 1130525564072607792) (lf 1958065) (lf 1958065))) (node (node (lf 11879456909) (lf 100059450884103) (lf 8781532985775163473976) (lf 11879456909)) (node (lf 31339638464533) (lf 1008906378532012072) (lf 31339638464533) (lf 31339638464533)) (node (lf 12618104422856315822162) (lf 9150612001129799385178) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 1040449) (lf 792708304429383688) (lf 1040449) (lf 1040449))) (node (node (lf 120407060603027) (lf 126454307012636) (lf 120407060603027) (lf 120407060603027)) (node (lf 136352328261812) (lf 7896125292435443646508) (lf 136352328261812) (lf 136352328261812)) (node (lf 69825364451359) (lf 1103492968776024076) (lf 69825364451359) (lf 69825364451359)) (node (lf 3162411) (lf 747674506507845644) (lf 3162411) (lf 3162411))) (node (node (lf 125906229436579) (lf 15301640250) (lf 125906229436579) (lf 125906229436579)) (node (lf 117111747322053) (lf 1053942375476838454) (lf 117111747322053) (lf 117111747322053)) (node (lf 2023655) (lf 138000118136864) (lf 2023655) (lf 2023655)) (node (lf 3342673) (lf 7969849205141493235732) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 738675003700281370) (lf 1204357)) (node (lf 88859811120685952419553286) (lf 125357748158536) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 126458200129730) (lf 1008906380545622070) (lf 126458200129730) (lf 126458200129730)) (node (lf 1925227) (lf 1103489671851704356) (lf 1925227) (lf 1925227))) (node (node (lf 112711552868493) (lf 810733704162213916) (lf 6789194543922755797030) (lf 112711552868493)) (node (lf 3154468903) (lf 8043600157037493141532) (lf 3154468903) (lf 3154468903)) (node (lf 16040714443) (lf 8634085142770878251080) (lf 16040714443) (lf 16040714443)) (node (lf 2056403) (lf 1130534361105285182) (lf 2056403) (lf 2056403))) (node (node (lf 46732801187861) (lf 963880277192015879) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104730989123407855654) (lf 1026932871938015272) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332287348809) (lf 1130484879457419272) (lf 53332287348809) (lf 53332287348809)) (node (lf 3326217) (lf 6494019600652427411464) (lf 3326217) (lf 3326217))) (node (node (lf 2214846487) (lf 98967589650476) (lf 2214846487) (lf 2214846487)) (node (lf 106115691372703) (lf 7527091336166825705524) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510338129) (lf 1130507970007253012) (lf 6510338129) (lf 6510338129)) (node (lf 3473717) (lf 7969786150348663422988) (lf 3473717) (lf 3473717)))) (node (node (node (lf 2483134469) (lf 3457387) (lf 8191327230915257237530) (lf 2483134469)) (node (lf 26940786647049) (lf 125358553464916) (lf 26940786647049) (lf 26940786647049)) (node (lf 14564270277) (lf 112158642372666) (lf 14564270277) (lf 14564270277)) (node (lf 1941739) (lf 1103489671985922086) (lf 1941739) (lf 1941739))) (node (node (lf 253959) (lf 112159514787880) (lf 999890383050244134) (lf 253959)) (node (lf 1450033) (lf 954848891365916700) (lf 1450033) (lf 1450033)) (node (lf 14430150867) (lf 1117004866230616140) (lf 14430150867) (lf 14430150867)) (node (lf 8523800663) (lf 134706147213392) (lf 8523800663) (lf 8523800663))) (node (node (lf 7822230220957683957892) (lf 1053962168901124186) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7010591510958326464662) (lf 1117015860944044072) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136904298930389) (lf 1103486371437723656) (lf 136904298930389) (lf 136904298930389)) (node (lf 3277077) (lf 7231979435594699227144) (lf 3277077) (lf 3277077))) (node (node (lf 53330676293661) (lf 112162266251316) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115624272048) (lf 7822338320538517733428) (lf 106115624272048) (lf 106115624272048)) (node (lf 15369789635) (lf 1103483073842315286) (lf 15369789635) (lf 15369789635)) (node (lf 3162431) (lf 747678904554356756) (lf 3162431) (lf 3162431)))) (node (node (node (lf 319495) (lf 3449251) (lf 6272640672762163413028) (lf 319495)) (node (lf 783720904639398026) (lf 136354072559706) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 129206375243971) (lf 8265060184905422045248) (lf 129206375243971) (lf 129206375243971)) (node (lf 13503516619794991923246) (lf 134701583564842) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1187857) (lf 981879286095626284) (lf 7969822198936891752496) (lf 1187857)) (node (lf 1466419) (lf 1053936877918584872) (lf 1466419) (lf 1466419)) (node (lf 1531272257522401300) (lf 8412724221582542372950) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1121531563521802424) (lf 6493920521460625080328) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 963870386419851410) (lf 94568469331996) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 66524816023593) (lf 810742499382820908) (lf 66524816023593) (lf 66524816023593)) (node (lf 122610245001371) (lf 1130488178260787212) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244321) (lf 7453151215494289850380) (lf 3244321) (lf 3244321))) (node (node (lf 15235080355) (lf 119858981978166) (lf 15235080355) (lf 15235080355)) (node (lf 1613893) (lf 8412724202890844700724) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 1130496975293464602) (lf 15906676933) (lf 15906676933)) (node (lf 3260747) (lf 7453232284685629177876) (lf 3260747) (lf 3260747)))) (node (node (node (lf 352267) (lf 12885426187) (lf 7010591500505180471332) (lf 352267)) (node (lf 130304007577771) (lf 16644030584) (lf 130304007577771) (lf 130304007577771)) (node (lf 130305886871693) (lf 1035933475868033088) (lf 130305886871693) (lf 130305886871693)) (node (lf 974931) (lf 1103489673193881656) (lf 974931) (lf 974931))) (node (node (lf 1543675923) (lf 981884783653765174) (lf 999900278654894136) (lf 1543675923)) (node (lf 1387139475112755220) (lf 119852807700520) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 14967054551) (lf 1117012562812010586) (lf 14967054551) (lf 14967054551)) (node (lf 3162371) (lf 6125057697579801018376) (lf 3162371) (lf 3162371))) (node (node (lf 981870491076804746) (lf 11543085096) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1414164371814563866) (lf 9150503889449974857772) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 105785658223678075989245982) (lf 1103500665357533196) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3309867) (lf 882782497342226444) (lf 3309867) (lf 3309867))) (node (node (lf 125906229436549) (lf 1032250) (lf 125906229436549) (lf 125906229436549)) (node (lf 125908377247941) (lf 8633941017687197483062) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407143526567) (lf 138001460477984) (lf 131407143526567) (lf 131407143526567)) (node (lf 3473749) (lf 909808493958610964) (lf 3473749) (lf 3473749)))))) (node (node (node (node (node (lf 286725) (lf 3178841) (lf 7010456384819777716246) (lf 286725)) (node (lf 8412526040113556504708) (lf 119859653066816) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7822338331541218279556) (lf 7896125297933001785398) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892581) (lf 138004682096672) (lf 1892581) (lf 1892581))) (node (node (lf 1663115) (lf 15033171979) (lf 7453367401470543560740) (lf 1663115)) (node (lf 130304007577741) (lf 85770363011100) (lf 130304007577741) (lf 130304007577741)) (node (lf 1062962225558880396) (lf 918844283602698312) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1666396739890462770) (lf 1103500668310323256) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10134659219) (lf 125351036928011) (lf 8781623064364780814404) (lf 10134659219)) (node (lf 1098979476296319140) (lf 1008911876090232872) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14967038163) (lf 1053965466563592288) (lf 14967038163) (lf 14967038163)) (node (lf 3252619) (lf 7453223270889304653832) (lf 3252619) (lf 3252619))) (node (node (lf 15944730714125) (lf 13422362664) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356244527) (lf 8634058105779951190060) (lf 35738356244527) (lf 35738356244527)) (node (lf 123710025162911) (lf 1130485979774369812) (lf 123710025162911) (lf 123710025162911)) (node (lf 3457325) (lf 7453223273088327909388) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597579) (lf 3424613) (lf 972862187813208090) (lf 1597579)) (node (lf 126455515504802) (lf 116561923440716) (lf 126455515504802) (lf 126455515504802)) (node (lf 44535120437257) (lf 981890277923356730) (lf 44535120437257) (lf 44535120437257)) (node (lf 1630361895557480490) (lf 1103500666968145956) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 6346382602072256233604) (lf 1026906486276390940) (lf 7231952430489609371686) (lf 6346382602072256233604)) (node (lf 7449600047) (lf 1008892084880883740) (lf 7449600047) (lf 7449600047)) (node (lf 53331750412361) (lf 8265096220299510841420) (lf 53331750412361) (lf 53331750412361)) (node (lf 9224480056518695862450) (lf 1103503967650562116) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 99516339626131) (lf 1026932871938015243) (lf 99516339626131) (lf 99516339626131)) (node (lf 105015777091735) (lf 981902372551442472) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426865737) (lf 134699301470216) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293453) (lf 7453277314084833198088) (lf 3293453) (lf 3293453))) (node (node (lf 6375596059) (lf 116559775957036) (lf 6375596059) (lf 6375596059)) (node (lf 864796144030826654) (lf 864790088797077556) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101313240) (lf 1103500665894404116) (lf 15101313240) (lf 15101313240)) (node (lf 3424567) (lf 7969876222341210996748) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10000343173) (lf 3342703) (lf 909817289648668704) (lf 10000343173)) (node (lf 1400875) (lf 119861129461846) (lf 1400875) (lf 1400875)) (node (lf 50032947060803) (lf 981902372551442490) (lf 50032947060803) (lf 50032947060803)) (node (lf 1941709) (lf 1103500667102363686) (lf 1941709) (lf 1941709))) (node (node (lf 1187979) (lf 128652189450280) (lf 7969786166841337839658) (lf 1187979)) (node (lf 11215841098488869093392) (lf 9150593952646429409308) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14430134467) (lf 9150566961834990714964) (lf 14430134467) (lf 14430134467)) (node (lf 16712130791) (lf 1130534363252768862) (lf 16712130791) (lf 16712130791))) (node (node (lf 10256632915856606773254) (lf 123154631475296) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076653868811560468630) (lf 136347898544168) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1117015867454570708) (lf 1130514566271811592) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3293463) (lf 8781623031379431981064) (lf 3293463) (lf 3293463))) (node (node (lf 10625756967207516209168) (lf 125356405981236) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 1597507) (lf 7896161325630509187124) (lf 1597507) (lf 1597507)) (node (lf 15772442819) (lf 134700241387542) (lf 15772442819) (lf 15772442819)) (node (lf 3350935) (lf 6125057704176870785044) (lf 3350935) (lf 3350935)))) (node (node (node (lf 79791760605864921497911300) (lf 3416479) (lf 6494019616045590200356) (lf 79791760605864921497911300)) (node (lf 1417261) (lf 136354475212896) (lf 1417261) (lf 1417261)) (node (lf 8634058124478226456714) (lf 8265105220901695832128) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 16040943791) (lf 1103512761998884906) (lf 16040943791) (lf 16040943791))) (node (node (lf 2214731785) (lf 94567329153068) (lf 7231979461982978293816) (lf 2214731785)) (node (lf 12148170915) (lf 981883680853491752) (lf 12148170915) (lf 12148170915)) (node (lf 1098997070630109380) (lf 1035945570495938646) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16779215084) (lf 8191020976244990836744) (lf 16779215084) (lf 16779215084))) (node (node (lf 50031738707987) (lf 109961632350236) (lf 50031738707987) (lf 50031738707987)) (node (lf 136901614297269) (lf 864785690750566444) (lf 136901614297269) (lf 136901614297269)) (node (lf 1826911) (lf 1130494775330652172) (lf 1826911) (lf 1826911)) (node (lf 3211559) (lf 6051225687487578062860) (lf 3211559) (lf 3211559))) (node (node (lf 29139809902627) (lf 136351656640566) (lf 29139809902627) (lf 29139809902627)) (node (lf 97926090784102505085681668) (lf 1035926878798266420) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1612353545167495266) (lf 1130514567479771162) (lf 1612353545167495266) (lf 1612353545167495266)) (node (lf 3490125) (lf 7453277320681902964756) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 155659) (lf 3391835) (lf 6789149499130388987926) (lf 155659)) (node (lf 30239724216359) (lf 128655746220096) (lf 30239724216359) (lf 30239724216359)) (node (lf 8412670172896167501956) (lf 9150548930943806783542) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1892553) (lf 1130496975964553252) (lf 1892553) (lf 1892553))) (node (node (lf 80999653353768227677749252) (lf 15704342539) (lf 8781532974780047196196) (lf 80999653353768227677749252)) (node (lf 1062944631225090188) (lf 8412490002516081475612) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6376005711) (lf 8412679177889687191624) (lf 6376005711) (lf 6376005711)) (node (lf 2007251) (lf 1130511271360757822) (lf 2007251) (lf 2007251))) (node (node (lf 10403111059) (lf 9329164346) (lf 10403111059) (lf 10403111059)) (node (lf 1098979476296204436) (lf 918844280247222312) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14967038103) (lf 1117018060370149476) (lf 14967038103) (lf 14967038103)) (node (lf 3350935) (lf 6494001586253917896712) (lf 3350935) (lf 3350935))) (node (node (lf 86321998758028) (lf 14630469672) (lf 86321998758028) (lf 86321998758028)) (node (lf 34638576148527) (lf 1008900882987483180) (lf 34638576148527) (lf 34638576148527)) (node (lf 1008928926708973726) (lf 137998641659924) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3211569) (lf 7453232280287582666764) (lf 3211569) (lf 3211569)))) (node (node (node (lf 873787397950750852) (lf 3359079) (lf 7969732114849716273178) (lf 873787397950750852)) (node (lf 26940786663461) (lf 126457528238156) (lf 26940786663461) (lf 26940786663461)) (node (lf 1477229061188648968) (lf 1116998268757737530) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 131407411765419) (lf 1130534359360454692) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 7527046286980775231620) (lf 94560953106443) (lf 8191183122324250886182) (lf 7527046286980775231620)) (node (lf 16040468655) (lf 9150485866255372320796) (lf 16040468655) (lf 16040468655)) (node (lf 12396644407632502292496) (lf 9150566957436944203852) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2007221) (lf 138002265931850) (lf 2007221) (lf 2007221))) (node (node (lf 117108525670533) (lf 1117004865827602443) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015642841255) (lf 1035947767908483112) (lf 105015642841255) (lf 105015642841255)) (node (lf 123709622509781) (lf 1103473177297993736) (lf 123709622509781) (lf 123709622509781)) (node (lf 3244303) (lf 7010591485112017682440) (lf 3244303) (lf 3244303))) (node (node (lf 10671579287) (lf 126455380754476) (lf 10671579287) (lf 10671579287)) (node (lf 35738356228129) (lf 8412580087702768582708) (lf 35738356228129) (lf 35738356228129)) (node (lf 1859683) (lf 137998775877654) (lf 1859683) (lf 1859683)) (node (lf 3277113) (lf 6051225691885624573972) (lf 3277113) (lf 3277113)))) (node (node (node (lf 11074117765) (lf 3424627) (lf 909818389160312864) (lf 11074117765)) (node (lf 58827831894059) (lf 128657222615126) (lf 58827831894059) (lf 58827831894059)) (node (lf 58829979607107) (lf 119855223881786) (lf 58829979607107) (lf 58829979607107)) (node (lf 15906480301) (lf 1130500274902138922) (lf 15906480301) (lf 15906480301))) (node (node (lf 1302667) (lf 810742494416699403) (lf 8781505956480817807402) (lf 1302667)) (node (lf 11879702701) (lf 1116978477951549468) (lf 11879702701) (lf 11879702701)) (node (lf 1744981) (lf 1008922873220038740) (lf 1744981) (lf 1744981)) (node (lf 16577781943) (lf 6051162634893771505672) (lf 16577781943) (lf 16577781943))) (node (node (lf 84023517546408279781031942) (lf 125352782102539) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 66524279136309) (lf 7379508371979579588652) (lf 66524279136309) (lf 66524279136309)) (node (lf 1794139) (lf 1130522262853320712) (lf 1794139) (lf 1794139)) (node (lf 3244315) (lf 6051198665889813790732) (lf 3244315) (lf 3244315))) (node (node (lf 2886000675) (lf 12080627764) (lf 2886000675) (lf 2886000675)) (node (lf 14161584323) (lf 8043744285419708792884) (lf 14161584323) (lf 14161584323)) (node (lf 195719848542276) (lf 1103512760656707606) (lf 195719848542276) (lf 195719848542276)) (node (lf 3227973) (lf 7231862348601457147924) (lf 3227973) (lf 3227973)))) (node (node (node (lf 109960827576452) (lf 327691) (lf 765702101975515172) (lf 109960827576452)) (node (lf 26941055082509) (lf 136354743648356) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388921925) (lf 981890280339488832) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407411994799) (lf 134701986218032) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 5436088337) (lf 1053941275965161483) (lf 882806687403638840) (lf 5436088337)) (node (lf 819754100241744018) (lf 864791188308672552) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1098997070629994644) (lf 9150593986731289870426) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 69826438225983) (lf 6789095448238279049224) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 85232590957989897410068490) (lf 119857237147676) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1116998273120780468) (lf 9150449846254446313516) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 69825498701855) (lf 1130504670935449612) (lf 69825498701855) (lf 69825498701855)) (node (lf 3408169) (lf 7010456379322219577356) (lf 3408169) (lf 3408169))) (node (node (lf 55528894341157) (lf 14227767354) (lf 55528894341157) (lf 55528894341157)) (node (lf 117111747289283) (lf 918834384642457654) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504007335) (lf 134701180551200) (lf 15504007335) (lf 15504007335)) (node (lf 3244369) (lf 7231952420594004721684) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 548899) (lf 3539291) (lf 7969876227838769135638) (lf 548899)) (node (lf 88858040197222780681601030) (lf 116561655005256) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15503909071) (lf 9150566945342316298294) (lf 15503909071) (lf 15503909071)) (node (lf 16711983305) (lf 1130504672546062372) (lf 16711983305) (lf 16711983305))) (node (node (lf 81000834017453136398098436) (lf 1138814) (lf 6494019617145101828134) (lf 81000834017453136398098436)) (node (lf 3288719399) (lf 810733703289798684) (lf 3288719399) (lf 3288719399)) (node (lf 7449862223) (lf 8634058121173113978952) (lf 7449862223) (lf 7449862223)) (node (lf 2023635) (lf 1130522266477199422) (lf 2023635) (lf 2023635))) (node (node (lf 14161240211) (lf 1116998270033264704) (lf 14161240211) (lf 14161240211)) (node (lf 31339772698647) (lf 1026930672914726952) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287348821) (lf 1117021358905032810) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227913) (lf 747672310303211528) (lf 3227913) (lf 3227913))) (node (node (lf 10537304204) (lf 15704342568) (lf 10537304204) (lf 10537304204)) (node (lf 96114251527134608588390430) (lf 1053936879261270060) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1843297) (lf 1103483073708097556) (lf 1843297) (lf 1843297)) (node (lf 3375413) (lf 7969759128750899150860) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2483101701) (lf 3359083) (lf 7231952423892539605018) (lf 2483101701)) (node (lf 26940786663433) (lf 117661971955796) (lf 26940786663433) (lf 26940786663433)) (node (lf 1777865) (lf 954875276826345530) (lf 1777865) (lf 1777865)) (node (lf 9224444023324234301610) (lf 1103483074916057126) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 647185) (lf 100059182333963) (lf 882796791798988838) (lf 647185)) (node (lf 12819226791) (lf 918820094346887196) (lf 12819226791) (lf 12819226791)) (node (lf 5839167571) (lf 9150593979034708475980) (lf 5839167571) (lf 5839167571)) (node (lf 8121147479) (lf 1130534361910591562) (lf 8121147479) (lf 8121147479))) (node (node (lf 954848892909928580) (lf 1053959967663112203) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135802505322663) (lf 1026943867054456872) (lf 135802505322663) (lf 135802505322663)) (node (lf 136904298930391) (lf 1130500272620437512) (lf 136904298930391) (lf 136904298930391)) (node (lf 3178773) (lf 7969822176946659196936) (lf 3178773) (lf 3178773))) (node (node (lf 14966579351) (lf 100067638165556) (lf 14966579351) (lf 14966579351)) (node (lf 35737953509409) (lf 7896107282434980642868) (lf 35737953509409) (lf 35737953509409)) (node (lf 7181492323) (lf 1130494776001740822) (lf 7181492323) (lf 7181492323)) (node (lf 3473723) (lf 7010456383720266088468) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13221798021) (lf 3252619) (lf 107757508788256) (lf 13221798021)) (node (lf 90068884532267569981440010) (lf 125358956118106) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99740291233317385788735498) (lf 136347898544186) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826438324303) (lf 1103489672254357546) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1695903) (lf 864785690750451723) (lf 7231952435987167510576) (lf 1695903)) (node (lf 11879686289) (lf 981879282806915112) (lf 11879686289) (lf 11879686289)) (node (lf 1531272257522516036) (lf 1117009264277127252) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 16712130777) (lf 666607513789169672) (lf 16712130777) (lf 16712130777))) (node (node (lf 117658348609682) (lf 136347898544139) (lf 117658348609682) (lf 117658348609682)) (node (lf 35737953542185) (lf 8264952087519248678956) (lf 35737953542185) (lf 35737953542185)) (node (lf 1558297154224209946) (lf 1130484879725854732) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3490077) (lf 6789068428839538032652) (lf 3490077) (lf 3490077))) (node (node (lf 15235063971) (lf 112162400469046) (lf 15235063971) (lf 15235063971)) (node (lf 1859779) (lf 8486484157588052852788) (lf 1859779) (lf 1859779)) (node (lf 195719848296484) (lf 1103472078994309146) (lf 195719848296484) (lf 195719848296484)) (node (lf 3490121) (lf 6494001592850987663380) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1138699) (lf 12214951990) (lf 7010555471708161441828) (lf 1138699)) (node (lf 1351104630041640972) (lf 15436071014) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1495237412451287052) (lf 1008911878103760960) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1941681) (lf 1130534360165761072) (lf 1941681) (lf 1941681))) (node (node (lf 11879456905) (lf 100064886734902) (lf 909828285167910968) (lf 11879456905)) (node (lf 1387139475112869924) (lf 1026920777309929512) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 12618104419557713788950) (lf 1026940570264436826) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 991329) (lf 882780298318970888) (lf 991329) (lf 991329))) (node (node (lf 711654513434574986) (lf 128653330300956) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 34638576050203) (lf 8412634126500250615852) (lf 34638576050203) (lf 34638576050203)) (node (lf 105784551419033653416149022) (lf 1130514566540247052) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195179) (lf 765688905285763084) (lf 3195179) (lf 3195179))) (node (node (lf 99517413499013) (lf 15435874362) (lf 99517413499013) (lf 99517413499013)) (node (lf 125907840344261) (lf 100064014319670) (lf 125907840344261) (lf 125907840344261)) (node (lf 16577781927) (lf 138000520839200) (lf 16577781927) (lf 16577781927)) (node (lf 3375445) (lf 7453367392674450538516) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1335429) (lf 3342687) (lf 747682203089240090) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 126457259802696) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 126458200178888) (lf 1026920779055136822) (lf 126458200178888) (lf 126458200178888)) (node (lf 61030076604459) (lf 1103492970386636836) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 95118293049477) (lf 819740903416971292) (lf 7453277330577507614758) (lf 95118293049477)) (node (lf 4228243499) (lf 8633895967397272535068) (lf 4228243499) (lf 4228243499)) (node (lf 1827023) (lf 9150593976835685220424) (lf 1827023) (lf 1827023)) (node (lf 2056371) (lf 1103492972534120516) (lf 2056371) (lf 2056371))) (node (node (lf 10182836931262867980292) (lf 1008916274136809479) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 93696104730989123407757334) (lf 1117004865827602472) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 66526963769431) (lf 1103464381204840456) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178765) (lf 6789167505832317108232) (lf 3178765) (lf 3178765))) (node (node (lf 4228128799) (lf 11543199788) (lf 4228128799) (lf 4228128799)) (node (lf 864796144030826654) (lf 8412535051706494795828) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 53332689952801) (lf 1103489670777962516) (lf 53332689952801) (lf 53332689952801)) (node (lf 3506485) (lf 7231952416195958210572) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4630618117) (lf 3539307) (lf 747687700647411744) (lf 4630618117)) (node (lf 31338833158153) (lf 126458065109076) (lf 31338833158153) (lf 31338833158153)) (node (lf 119310502109321) (lf 963886874261880890) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906726117) (lf 1103492970520854566) (lf 15906726117) (lf 15906726117))) (node (node (lf 385055) (lf 119856096297000) (lf 8191327237512327004198) (lf 385055)) (node (lf 35737416622125) (lf 8043744272225569259548) (lf 35737416622125) (lf 35737416622125)) (node (lf 14698586323) (lf 8265105231896812109908) (lf 14698586323) (lf 14698586323)) (node (lf 8523800631) (lf 138004682096720) (lf 8523800631) (lf 8523800631))) (node (node (lf 954862087519248516) (lf 1117012562409111563) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 9076653869361651925158) (lf 123153758814248) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136903762026697) (lf 1130507969201946632) (lf 136903762026697) (lf 136903762026697)) (node (lf 3162391) (lf 7969849198544423469064) (lf 3162391) (lf 3162391))) (node (node (lf 10625612834976808796176) (lf 116560312827956) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 12953567416) (lf 7896125296833490157620) (lf 12953567416) (lf 12953567416)) (node (lf 15369789603) (lf 1130504671606538262) (lf 15369789603) (lf 15369789603)) (node (lf 3211583) (lf 765693303332274196) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1122313) (lf 3473785) (lf 6494001601647080685604) (lf 1122313)) (node (lf 8633859947400709554314) (lf 14630764634) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 129207314784459) (lf 918839885556187200) (lf 129207314784459) (lf 129207314784459)) (node (lf 13503584176538449985582) (lf 138000118448170) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1140957193) (lf 1008900880973791243) (lf 8781478938181588418608) (lf 1140957193)) (node (lf 3691421747) (lf 94566456066088) (lf 3691421747) (lf 3691421747)) (node (lf 119311307530437) (lf 9150593984532266614870) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056427) (lf 6789068426640514777096) (lf 2056427) (lf 2056427))) (node (node (lf 1269787) (lf 98966515908636) (lf 1269787) (lf 1269787)) (node (lf 11511056563710617616424) (lf 819749694074175532) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1126021967331868874) (lf 134699569905676) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3277089) (lf 666609716033650700) (lf 3277089) (lf 3277089))) (node (node (lf 12013887651) (lf 123157516910646) (lf 12013887651) (lf 12013887651)) (node (lf 46734412161093) (lf 9150593965840568942644) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676901) (lf 1130500273828397082) (lf 15906676901) (lf 15906676901)) (node (lf 3293515) (lf 747678907372978196) (lf 3293515) (lf 3293515)))) (node (node (node (lf 614411) (lf 14227767303) (lf 7231952429390097743908) (lf 614411)) (node (lf 95119232770189) (lf 774704900767809564) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886822541) (lf 9150639008433912496192) (lf 130305886822541) (lf 130305886822541)) (node (lf 974899) (lf 1103492971728814136) (lf 974899) (lf 974899))) (node (node (lf 1812111379) (lf 1053942377691824182) (lf 8781623057767711047736) (lf 1812111379)) (node (lf 101716973740197) (lf 123151745237032) (lf 101716973740197) (lf 101716973740197)) (node (lf 122610110881943) (lf 9150612004428334268512) (lf 122610110881943) (lf 122610110881943)) (node (lf 3187075) (lf 6272631650169745866760) (lf 3187075) (lf 3187075))) (node (node (lf 981871590588432522) (lf 12080021544) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1414162721943142426) (lf 918828890439909420) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123710025195735) (lf 1103503963892465676) (lf 123710025195735) (lf 123710025195735)) (node (lf 3326251) (lf 972854491231813644) (lf 3326251) (lf 3326251))) (node (node (lf 810742502000967812) (lf 109964048269376) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 117111747289221) (lf 9150449851752004452406) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504007335) (lf 134703328296992) (lf 15504007335) (lf 15504007335)) (node (lf 3490133) (lf 7969903248337021779988) (lf 3490133) (lf 3490133)))))))
set_option maxRecDepth 524288 in
private def p43097 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fc7268297046e46fa906c48d1d7d482e37f87eb095948060b591bd818a1d345adc8650e590d860788ebe84930d848f08e691c0e47345ad80c9037206d40d88ec71ba237b48db91bb237a040402d807d0dc21b7c8cc80c50492092c62a8169189a1d2c2b591ff8dfe47de3ac81c0a333040402d91f696b7381c5ad9199030247fc8fe83c51bda0e9406591baa3bf477c3995199a3c239a45ad91e723320cd4726829d039e01741888e07239a3a3490080cb01ba0e941d583c5037e03dc3ac8d530dfe08e43b28216a4034784734836111422d6c8f39199066a393414e81cf00ba0c4470391cd1d1a01f4900920b24120ab473b48a18dbe0204041819311520934450520b80ba08d41db8217037e1d944318758a4130e9406d83ab0916481e0df9205818a480e8e08758a40346f4703519996b6479c1888e07239a1a7c3498dd100b60d0c15b83a507560f148cc81470e7e1bfc3ac91ff237a06fa8ffc18123fa37b48dd818501ea36128fec6e123f7020c0bd51bba37606140408d84a3cf0e841d482ad07892d6e5ad91e71cee0eec1d291f381920b6a8f3d1e11cd20d841348e2f04d636140278081052a2d6c3708e07239a47cc6a991f50302029c06491b302f60c4419383251bda37447268101039e479a8fac05901da473414a807d23ea06e40da81b11d8e37446f691b723f3040406291f78e561cb439786ff0e061c1c3ac874d0e8607040b58569029147d614a83a9074a0c941d5870b1c9947ce02791f181e601aa8f7c1b1232d2d6e1b091e11cd2032c0688293056e0ab47268e7704d209ac7178d85009e029c0c08b5b07420eac703870b23d147b608381548e1708dc07691cd037e1d7c3858793059547ae02e82170eca1bfc38980e9239a479c0028062a3d301ac6a951e780ba08dc0a3821723cb1d14421876aa3b7051c03191a58e7e2e1e431871296b70c94726836123c239a436f80cb055a39dc134826b1c5e3614027806b1aa608dc4c1824d132d236e0df811f11a31d6c466c8650e710d8646d91db06c223341b28b87075123368ed8361077639dc46d897d234a0804717822f1c9a2e1c19283a886c347948ed83ab11b625f48e791a5135a4784734807d0dbe3a348f382011c5e07b411f823b16962d6c46888cd1aa639dc5c3824f01ee0ea406d8e070622122c75f80ef018a1cac37f87ad0de20d828f3ce8d12fa469434f868b23cd47968ed88db12fa46944d6869f0d162e1c1d491e506ca3a348f3c3070612014c10181d11c9a08d411c8d5322a639da8f2c20116ba07b471751db91b62e1c1d248dba3b6236a5c3c97d01960adc1568e4d1cee08dc1178d531c5e2376024806a91b71b8446e88db239e478473486df019206e40da81b11d8e37446f68101170e46d28f1c8691095478636f91d1810a47428ccc0fb0202466289bc087226d477e10b91dd8e1a1db28edc6e10dbe06e40d88ec71bda47662a891b4a3af0114035483990ce20e28eac32702a9474e3b680c50e1a1cca8e3c6e1238d474615982608403080400f8208887f10fc03851cf9c0e47360cc86e1033606746f68dd12397020c8e340bd817e02f48e4c1cf042d471e087817ea38b0b148e1c0c50f1a4706431872aa37f1b8436f80f1058a1e3437f872b018a12348da4b879bda381c8dd91b700f61b8436f8551170e2da4127816b0e9a1c0c39680c5237b03bc75f51bb8302060c0c28dab1b0a46e602680a6a36f1b8436f8493236b453c75b51b3819246c606583a8a35f0adc8d6c1d1044946ae0da8154a34b184c8d251a9856e469e0e88226a34b467c4d951a3819603dc8d0c3c50749467e37889b4a33b0f2c1d1519b804200b40ff51999bda465e3709195810605fa1d1c69d0d26106c20e849f0a250e861d180d50741464e36f82bb0ce2464606b83a48f571ab41fa84e68e231c443d55183a3061ec28c7c6ad0a661b728c6c1db03ba1a9a8c5c85b0f33219c3cc51898d5e462227ac6c109e946261728308a30f1b2c35483690db9461689e802e8f4721a43d1518390d21e5a8c0c4b909b1213e42786868ff721743fd517f822a1a9a8bec6db0b5945ee40a88210f7145e63fb880d90d220328bbc6890dcd45d60b1837ea2e71554343881110ba213a401c86910051e6e42e879aa2e30f048b7c2d905a2036a8b6c4bb0aa945ae33986e6a2d300a401585caa2cf026c0c951658d361a343735163856609728b0c2b104bd457e32583fd09014576320845f0901456e28c9159896e135a8abc01d0056101a7d3cfa704de438a8aac50f0a0e04628a9c0f700d545462218070a24b0f4c892514f810e12641e9846aa29b041c09a514b826a00a41025149858e451e3b288630f191ef643187bca28b210c3a25143883645062f685f50d4d44fe069802ea27b07540eb86a6a277126420c5139810e1b7c6a89137893611aa89ac305026944ce25180daa2631a543508512a25f1234257481990c62062896c107026d44ae36f8c54a2531104037512790c61faa892c0870932118a2c7cd470aa235422c5c58f01ae162a891c1fd03ea00ba890c69d0d1e1b9a88fc2b504c144760ec825c904b219c412511b8d3a1a3c88cc64f0dcd445e3528697035e06c41a0511588961562889c11702f1444626084c3005d443e0ec82b1045944362b484bb0aa5442e28e84a90859442610983510485) (q (ReplayFast.packedGroup 6 0x4a8e37086df229e351a90ec05d046e487292dc6df00ee01ec03e8ddb1c6206c492d529981ba4a62947d28f00b61b8436f814702920c4427883a1075607142cb858b1c9615a42b68cfb229e187c72052a186220e841d582caa53f453c720529d8922391294dc05b018a48e40a7529981d2038c69891d71acd4a3e07d8101251d4a5e07880c4a52b0bdc8c1837aa52721a43d85291879a1222947d1ef1bb54a3606b83a8a5171b8436f914e98ff31fc3788c80a51306740d18dd4a50f21943905285a3860b1a941c31123914a0637086df249d49fe92e8ebaa4fb17448f1c68723c6208a374c6e919f549ee02780a6a4f301f402e81cf24c2094c3b3927790ca1dda91bd2370ed149d602e9260a4bb127c92e52739c82351c93080e9229149c60cd818524df0314048926d8e56218c38f526b81020114053526980da499e022804703291c3e062870f0e69499639780c4a4c707241325261839e086292fc69f0d260d0c1e283a0a4bb1b8492a525ba32e0acc92cc02904c9495e1598264a4ab143c2ca52538dc21b7c24a914f1cd9471e04191c6a46b016c91a525181f604048f78ddca49f453c6f3524d892e492e0809234a493018c0028146a48f1d0c0a35245891648ca921c04700d5490602d8146a47f064c3708d691c1e37746fa8e5b1cca09bc0c28551151948f691c80c4a46b48d4062523b90ae1d0a91cc743246f215c39752358e6245140a35233818a1ccc164870d8e1a1e52918d2311bd606ac6d652318346069c6e6522f8c3e3712916c07b00fa3772915c0f101d2352a3d6c7ad2453218c39f51f980b647e28f5c05b006e039c8e6c063238303148e0871295ff0adc19282248ea3210c3a8470b81924682381c6e30cf1092637186df04921c0c040870b06c20adc57f828b03b2099257fc24915fe3a3616a83a095ff3afc1888361066a374402d8e07239a47ac0a387430e0e1cbc74682490e0609ec734807d056e1b7c077922907560e940dc8ec70b5246dc2cf80c51676093c57f522986c2381c8e683351ba20c4402d91eb028e1cfc37f875901de1b840e285970b3e3b1c0dc9227893e1642907c3ab037d47ae07d810123de37b2746c70b06c248947468e2f0e06483c11f91eaa44b0eec8e7c32507410d863858e2f0e06483c7268361046647aa1b0d1cf06c1488e18883ab242d486e8a382c486c31c2c7178e4d039601743818081241e09241b08e77055a09ec734807d053a486c91183a90622085c3b488570e5e036c24580c4a4470924381827b1cd20a7403e805d037206d47638dd1236e031439787070ed24724188831707420eec746521b8e06381c90780e723d7475c6a943618e1638bc72681cb0e06020412482670dc61b7c15e828b0566099401491ef1bda01ec8f5836123d147ae15987030102483c24591b701b606e476351e9852e017406291c50e5e0eac38383a10ed20c4410b470b8e06483c124826704fe0a0c0278e691cee01f414a870b033206e40da8ec71ba2381c8db805b01da031439787070ed247ac72691e9238a47248fac3ab06220e828f5c70b03321c0c124827f1cd201f41418e77052a06e476391b7036a374402d8e0701da031439787070e8606c46f6810101aa07448dfc2250622051a385c70304920a0c73b827f1cd20a5403e82670e1606048fe8ded23ea47ac15b83a9074a0cd41d58dd100b6068c8df51eb9c0e1c0c12482831cee486c6a9827f1cd2393402e91f5052a01f413391cd23d60e841d591be970f2e1c3b251bfa37e3afa8fac70304920a0c73b804f241e47d472691e9846e47a28fac70304920a0c73b82b703a208941928e8d048247d2910c1a3028d487e15b83428e171c2c703521d806a018a385c70b23eb486c6a9470b8e06092413f8e6923ea0adc72682831cee0a548f583a107561c2a8f5c70304920a0c73b823704fe39a40e7805d01da0a541338311042e47ac3b28dd10dfe0c9c3c68e8d076e0b1290dc703009e483c0355217858a451c10b520190c61d928fac70304920a0c73b827f1cd2013c90783a5078a47d48f447038e06033c90d47039b0a092490a8e0701c20ab403c92171cd2480490d81b9036a06c47638dd11bda064c0c2810100b646dc8e686df2332031414e8e4d044a0c440a3873f0e821bfc38187590e9a07040b581690ad6093c566521b8492485470382ad1b0a099c1d283ab243606040c291fd1bd9486e07091cd00f206fc3ad87030e42023c018803322a6354a900c6e30492485c1478e691b0a485470380e1239a0ab403c920f005207448f78e4d1bda017414e8185241236141248e07005247bc6f68185242e39a4371828f03a2393414e805d005a03848e680790dc21b7c06b81b9036a11ac7638dd11d6e46dc080855124014866432874ca42f361412492151c0e03848e682ad00f2099c37086df04f20994717801f005200b40ec803d1c9a47bc6f68185011e1c7c37f874b242e0e9406b81b9036a11ac7638dd11d6e04042a8816aa42f47bc7178249242a1a7c34583bb1d1a0c1c1188d851c0e37b40c9818515020bd409a8daaa42b1b8c36f828d052202141599210a41f092437186df018e032406583a505a6483c1469213852248460e98264a41f092406480cb074a0b4c73b83ab2366033406382670dc21b7c04e80f308ce3afc70383c51aa63adc8e6832500b2) (ReplayFast.packedGroup 6 0x89c36f8a7b0de2183453c42f58f4e4b545278ddf05ea349412082371bc6376c1928de5078227e217aca4f05ea362c371804700d6032c91f8678949f0bd46c592d30f4e4b546928a4f25960eec1cd8de3047e08e46ec92ef1bb54ba6278858b1bd54b2e52787a70d3e1a4c36f92cb06820da497452cb949e1e9c965832b077d4b2e36f8a7b0f4e1a7c349833f06d24b2a97ac7f50f8e1ca2527c2f51b161e9c96a92fd055a0e940da81b91bd64bfc1928ddb149e08cc97a52ff8d3e1a4c6f18343047e4bbc6ec52fd9bca27e636f89f8a5f71df440e8726a5f3376497bc0f505060b6a97acdd9060a0dd293dc08101ea0a0c93d42f585ea4bce36f8a7b0dea283a387c70f0fe94a561c4929493f329ec4fc8389141d4bae0ec82b104c90bd63d382f5101f0da440752e9a59629ea4bbc9cb148204744bb42f58f4e046c97492d50dbe378c975835b05ea29e46ec91872542349411c82411bb6377c978c2ab25df0744976c5f9044d4bae36f89caa5d31a2c34f836506114b9e1558224a5cb1e743b8c8490ee14b0e9618d16a5c700740228d0d832e05f23d3cd0d0f4e1b7c4f2839114f54b860649242a3cf0aac8d64d0b81aa032468582da9a1b1b7c4fc4be987760e823d3c6df13f21b7c4f292e30f4e1b7c50747a78f4e2fa41df83c523ce0ab40d881b51bc636b418b91ad1bb52fa668683bb17d20ea4688c2bb0e052fa66868be9036206d40dc8deb149e0dc2686cbe90f4e4b746f28d0d1cd6344497083709a23020c370817f1a2205ea970c1410366293c74c4d11805200740848d0b03fd343615e83c09a170a0c0cb4be986d6203e97086df25951e9e97192d50d161a7c3d38307061a203c5f492bb077637646ef822f0e06376c15d85f304552fa634f868b061a4b543708de51c36020c084817d232e04b406a80c900d634fc1198e3b17cb17e4115480f86e61b7c1b58a0e8f4f1e9c96a86df069a272a3d8c867101d1e9e97086bf05c64b5436f86f117ca0dec3d887b510d221743cb87a705ee0c740f6821317d234343038d1097d31b7c30686131a152f9697086f10dbe2fa435f82e325aa1b7c1bd87b510ba1e9c18e82130c1a2f92970c6df14f5293e2b386e10d261b7c34e8a7b14b615ac2b98a6525c2293a971c6df0dea29ea970c5370a254b7e39980c4a5bb37948e38dc0a5b736fc8e38de28ff3219c3fc4b3b8de62cea96cc2e105f14b5e170837aa5ab1b7c4cb52d381ee490a968c2651ca92ff61d586df17fa4b448954c238dbe30b45fec6df17fa0e141c88c8097fb1b7c611838917f94b461c68bf4a59f0b8417b52cd9d22125474e52c781061b7c96352cb8de229e2964c1b107514b1e1318261005203548cb52c38dee341a95fc6f91a2d471e0d791c6a533020c3709298a57b020c3708033006a35c46ce9299821206340be525f85c60e441bd47398e72219438a51a39bba187c6f340bd817a4ad28d0c0c92345163e2c78d2482cb05942ba8dea817b0aec92f80bd057a468292fc2bb017a0af436f80d7036a19c42f9925e84130a5414b8e30817b0af405e8703057625f495e92c325320c946ed923f1a6208f47058053258200a4104523f808e48fa94cc0bd057a1c0c4be92bd05764afc94491e1245a1b8436f83a107520eac06b81b90ce217cc6db8e312532392c02d829524664b16249929ea5870aec0c892c3064a46cc1d48225019e007c05391e912b94b0e0c88df31bb6364c0c1895ca57f06d419383a8a57b0af438182bb036247bc1d483a5005200741928365247e34c40ff823d1c154aee08491eea373032406791b8a3d347a495d8d570306357295dc189030a362a8f4cd8f1baa061c6b040bd817a4ad415d923f003a47bc4be822f23d148fe36f806b00e203343078670a3d3267c37089ab0092499c6ec816312b902f605e92b523c248ac91f801d23de48b48f49149046e4aac694804f00a6064c68c8d1d031225728eac1b523a948fe8f0923f23de48b495a922b017a47a48a48237255608246925245a48a19c2104c68b0dc21a744da89ab133e1bc40b189b312ba1b6c0c88305027608242f084e6a3d334cc11b897ca2930aec14b805d0dbe073c8f4848b0ce217948a49260a47f4ad415d922b017a0a5c105805d23c21b8434f86df0d3a00a4011802b257a032406b81b5037219c423585e5257606c4053922d02324b0495592bf247d4b0618281fea57f1b8436f8ad715ba4a142269272a577008c01586e10dbe035c2358029052e082c02e869f0d3a05c49168119024e07fc9558ad715ba4a1422692baa57b00ac0118029256a0aec91580bd052e082c02e91e10dc21b7c1d483a507560d940ff92ab15ae2b7445791c509161134338846b0bca4aee9398e5a817b4ad415d829723c21b840cc80b3256e0ea41d28311064e0eac1b292890106465c0bd8029003a04240cb81ff23e24aac90d80bca57338040ce8dc4a52b0b8494a5289a51236b40cd8daea56f06646fa819b033a37748e38db8a56b0af4381465b80ba1cc43b580c50cb6087a959c25316b703145ad87768eeb218c3ba52a180924542383c6e10dbe453c72d46ff80ba0a6c062872f0e0e1da439586ff0f1a4a82958c08505661b7c130826504ce07248f452a1a5424722957c8570ed14ab60a38db8a55708bc11b8d2ca55309bc1358e0ea54f1d74952c8570e2d))) (q (ReplayFast.packedGroup 6 0x240e36f88f98be619c2224c15f101e06cc0d891c70332035c06a80cf00b21b8434f86930dbe082c1a3890315e636bc6e08dcd01ce0a8c9aa88f926ae342c0628d590e561cb4397803310c6219442b871f0e021da493182331b664c746dc81cf0892087c0be85e5030219c40478dd1049a1bbc5fb526381aa033c36f91c9042e498c6dc48f9a38e06c45798dc1054636bc07389030d3e1a4c105834700b20f046dd8237076223e49b04af380be2bcc979936f81ce48ac6fb52f395e6240c8e381b10d3e1a4c105834702be203c0d9819901ae035402c92f3046e08cc7358e751bee384c9a488430e8a1d7c9a89375269d4bce481819925e60a8c600534181aa033c36f91c9042e476e9318df498030164924881d0eda085c009800723b52bce48181b30332035406780590dbe300497982a326822bcc924881d0eda472410b92631cc9492602c871b0e8e49229a0cc0125e60a8c481819901aa016407380df1ac24a6499a8d8f1bea03f48e491e5028d2bce60092f30546240c0cc80d701aa016436f8af310861cc43b58217043a00442f280c50ce24b5624b91b695e730049798903238e06c434f869304160d1c579935125aa2be291bd23704392bce6008903238e06c434f869304160d1c3708af2a5e7240c8e381b10d3e1a4c10583470366066406780590dc24af46fe8e9901ce018c38987170e32218c42b88430e7e1d749a88147029a306407d856d268130060af880f036208cc9b98c0126c6386a600cc0101aa4dcc11993671206471c0d8869f0d26082c1a3815f101e06cc0cc80d700b24bcc9a4884326ea4ddc30f937126de4bdc715537783664b4c9a886751d8d4dd63708c1907122fc29b8c05904664d9c0af880f01aa035c0cc81b31206471c0d8869f0d26082c1a392f32692210c06786e10dc61b7c30f936f26b63ad29b7c903238e06c434f869304160d1c37086df0dde30649a8936da29e38029a8c75f0e8a066406780590dc2051c0a680fb0ad24d060be818103814bce9b4936f1c5619d4717936d1c4930069b9823326ce240c8e381b10d3e1a4c1058347036630049a892f326d24dc49a08e2aa6e708cc9b38903238e06c434f869304160d1c1d5935125e64da49b88e0f05aa4b1a9b8c1b326df4c7473286751cd2397c9b6c5a90dde167c60e536b90861f0a9b4cdf5263a37c29b3c0e701d6380a979c2a31206057c40781b30332035c06a80592692210c3a2875f0f860e5c979934f8332033c02c86e1269d4d46481815f101e06cc0d8819901ae035406780590dc237f470d80e7263a39549a488430e8a1d7c9a7c147037e03ec9a8490382be203c0d981b1033201644818319269e37f474c82370466083c0738e6b1c364c7472a807d26c60eac33a8e9d1d26125c9b2c59f2407031490181c4a6c74c7472a80d701aa033c37086e30dbe4bdc33a8e9d0c3e3a449adc467252211aa481c1b1238e01646d78dc101ce0a8c9ad83c1241e08dc1d8936112060e4448c5361a38e36bc0d88dc1076206cc6e6935503324d7e062935d8e56218c3c682caa6b7471c6858d59006606cc6e69355036237041518daf01ce066402c80d526ae031439688650e021cac43187590e261c7c0af880f0192033c3708063041a11240be8181037e023c1d5935984ce0b6a224d1c71b5e035c06786e10dbe00ac07d810908d600646c38dc5089206240484d0ba38e06cc6e69355036237041518daf01ce066402c80d526ae031439588630eb21c4c94c8d87006a018c1198db31a1649ea9abc07d00f236e499a8d58a6ab1b8436f849326a7453c6e2534f8362035406780590dc21b7c18c92bd1bfa039c03187130e2a218c432872b0e424d3c05d8297053a39ac72a92c7266a09941338d710052023c9a8c18102f94d3e0d88dfd01ce06cc74c819900b21b8436f914f1d2201fc9a6c4930189483e73583191b75342e0c091c7033236cc6d7920f1a154d2e0cc80c901aa1b8c1478df1241e0b6a9a4c29d039e01f436f87310ed6031410f85e50caa19c48db8ec6a68f0ab496453458202068c03e8377063205a4987923b0e9d1df640e877c9c271b7c7098e4f242302149085343864e2fa298ec1d326394d0637786751c5d4cfe0cf93298b3e4ca299ec1b709fe055a99dc46b1cd91f3e42b87cea673074c1465337820e4752998c293266a38c41509330a66b020436f827b04c14cce94e93318cea39328c5d18b259d4cbe93680c4a65b013c13f81d303fd4cae39680c4a24f031489384aaa653123c06284b1224f449c3954739806a0164073818300ca1ce408f532781ce37ca992c0ff01fa376c8e38db6a647393c1bb8e6aa6430214975531f8302061493d8d6ea63b1b7c042827904c54c6e95381bea6330c941e04aff83a22bfa98bc6d306e14c5608391aaa627016406f808f00ca4c469528722a61f04040a3530d86ee0942985c4bb0ad21552984c5691a014c1e0d89305855a0e92981c07d04a11dc6121877110bd05ee04186e105560b6c06480f502f6465c0848196a603020c370801d00a6013c68652ff8dc61b7c148828f25fb0aa413252eb8dbe4baa979ce0525ab1bbc969c6751c0d4b2e33a8dd093f31bc453d480f8f4e4bcc40789f88f67219c3d9523f80b2039c0ce81bf028e293e91d875c93f34bcc1e2869f0d260bd48e387a706820ab41a191ef0052) (q (ReplayFast.packedGroup 6 0x108c06b84271d1e4d161e58418a6630e6418883a1063205040dd86e10b2e162c998933389fa3a5a998c5a31d254a7e1cc819303020c441d083191bca05040dd856701ce01640328069006e08dc94f920ea64f1b843a7874d10ae21943a1875b02924be60e084f10b2e162a929c3ab070e0c441d08e3b070a0e344fe43878756039c1cc81990192035402c83871b1e376c03d930f0e7e1d1443188430e3e1c4c3989253018a4c9c705803700c608f471a82db2662099c97c8d66a64f039c06480cf00b24c9c03180310066359c93d80a71c6a09fc10453278732376c03d83ab01ce032406a82c11c6a49ec16d8d6704ce4c9601992f8a4a74b1472581b91c760ec49998e349b1f0e640cc80d7019e1b8437186df1b1e4bcc9298ddf101e49246ec931d0cea37b49ad91a2a493039c1cc819901ae035402c86df0466072c6009249054a20746f6876d2649494e0cc92f31b1e039c02c807b261e1cfc3a2886310861c4c398876b24a635ac22480330466018a979c0e7046e0a5c600525380b20664987874510861dac39f88630e261c7c6c780e701ae035436f925325e6300403182a5000e00dc95e932584364c062f28670a5e7039c06480d500b208cc16d826726024bcc152867525794c0603d80d5019e1b7c0e4800704ca35a497cc185011d4bce398807b033203143b580d701aa1b8436f821f0bca19c495e86550cb633ec62a816315994af6734931d1c5d494e02c8199261e1d14421877b0ed61cc403d80e701ae032406a86df039e0a74062821f0bca0b6c338826704a609449a4865506ee06e474e4d8f81ce066406480d500b2363c03d930f0e7e1d1443188430e261cc43b5877b248e08dc1198449266a0b6c97b82671c1e073c14e867504a6031410f86551c5d11260cc80d701aa1b7c70981cf053a031410f92530bca19c473b438787560e640c983871b1e01ec1cc819300b206646c7930f0e7e218c389874510861dac9238233046e1d0c42b874f0202060406a844902d605a42a8929f1c2639d412381b926454a7e06a933525ee38ac70781b9268a386a923c0e70332035c06a80590dbe30040318297053a0a9400380371c26086c99a85e50ce239a26c7c0e70732066406a8d8f18020a5c14e8ddf266a37726c7c39901aa08dc119924688930e640cc80590dc21b7c22488430e8a4c3c927444981ce1c642248d8ea48f4be46ef44498ed60e640c986e10dbe453c01b800701aa388492382370891491e073819901ae035402c86df1802086c15182a50bca3a4433883609b1f0e640c980d500b2018c11b823325163884224d2f71cd90e1e1cc818101ce05040cc80590dc21b7c6ed807b02024c3c3a287431086215c398874f02d205ac94f807b03321a7c34985511c9606e41a38e3b17fa0e1c22680c48733066406b80d5019e1b8434f86930dbe471c0d881b308924bcc9c08399068e4c9c71d8e4b1be64dec9bf8e31258e09941338029005a05f423581811c8201fc6c783b126ea38d49a893351086359c392808e9b1f4dec99381bf247e1d7c99288431b261c9494c808f1acd0e6699093890e424de41cc472180fa01fc3834399a6424e0497981b1033201641cc8e551bea039c6c780c50e5e1c8442b8005248d363e99080d701aa1b7c15388f91cd11c8697993211bea039c0d88e552702066406480d5019e0164370872b0e5e218c42b871f0eb21d0c0a3934f01f60eac1d8817d1c9e060416d8d8f04ce023a1ccd36727024bcc0d8819900b20e6400292bd028e0a7c91e4399a6ce4e0497981b10332035406780590dc20e640be802901f6051c3a288430e62031414f82a1044e180c74e439980be4c049b781b126024e2c0c0938927024bcc0af880f03320164062872b0e5e1cc46c7886310ae210c39087590e861f0c135824d029a37dc73581c10ada0e629c5c29f052a39aa980c1810362066406b80d500b21b7c98093671b1e031414f82a111f23a726c7d38125e6066402c872b0e5e218c42b87590e86051c07e8d8f269e4d2e37d81c09b1f358494c8d8ea6030604990815f101e06c40cc80590112037c0cb872104ce092c13680c50e56218c3ac817b26960efc0e8930125811c8606f938125e606c40cc80d700b2023c98987230e42108c42b88650e861cb40a680c509e20a7c1508e9d0c06107a9c4d32127024bcc0d981b10332032406a80cf00b21b8474c8e051cca039c03e829f27120314395872f10c6215c38f87590e864d3c0a383ab076203ec00280fd1cea05f46d482db03024a64133808f1b014e260d986e10dbe4e169c29387a29e3ad29c2c0d701aa1b7c24a88f91d8d4e069c081b30622112472593211cca057c40780d701aa033c37086df044a00b4579846b1d8e4e0e30f8eb4a70311240d8819901ae035406780590dc21b7c9ab93271c7637cc962937b26fe38c4963826504ce00a401681d302fa11ac70581811c8201fc9c088650e42023c6b393351c6a0ec414c823d23894e06396875b018a0e2c0df537f8892057c40780d701aa1b7c9458e410c3e39349bec5f10ce14dee01980351ace4a646c952c58dc21b7c9625379892e2bcc8db5377854e39a29b9c3b105954dc674883151d014d8637086df229e38829abc31101aa2f92979c44902be203c8e38db7264236e49458dc50c3e2bcc6e84d0b8b3e12c2579c0d701aa) (ReplayFast.packedGroup 6 0xb46b8846b1d26121474884710aa22c6a923d2d1020201ec0cc80d700b21b8436f8e9301d6123c062872b0e5a1cbc431886510ae1c4c380874d0fb61da410c85e5229e3a442a8816b0302491c1e380092493106c2118066a48f0324067805900321144018803308da02a46b8519990ce2136426868697f34b440cc805923322fe410b519981ae035406786e10dc61b7c14b829d1cd639541329335005a35c42358e93090a3a442388af09c17112410680d50dc21b8c1d08311251638042a88d6f052e0a746fb8df5266a3584701848508e22c6a6b7c05903324d045fcc76d103a1d1c98744a78892050434f869307060d1c2534aed87122bb2541c07b06320a8c0cc80c901aa0164987874510861dac3bd9341046e08cc6fb936905b6073c1bb879584ce09423c9c8570e864c3a253c31913a20e244f44449841a37ca1c7c6e126ea0e141c68c4e870f1b845fc8c6f0722309a106c3990332035c06a80cf00b21b8436f80e7070e0e3c0dc820d1bb6392c9628449094e0c445f48e390cea39343c98e3104ca4cd498e802d1ace064c705846b030a08fc720855115051e4e92d82a1018a1cac397886310ae1d643a1928e894f0e1c1c7820d0372392c1cc8ddb01ce066402c930f0e7e218c3ac81c50b3e3912224c0d701aa1b7c9be8702841b06e407383990332035c06780590dc21b7c2248d6f248e129c3ae875f10ae210c38287170e861da439887930f2a018c11b820f041a377c73a807b0202031400c8493078e4cea3cac0e703320164001800502921e5411b820f1cea0314249928b1cd91e5627880e701ae035402c806908461e54709829d24c2363e2f2841e8f2b039c8cc44a79ade06e40738199038a129c39f88630f1a363c3ca9199852e0b2a6c7c1b9046e1e5673a859f1ce1129e0cc80e7038a35bc0dc839900b21b8425382371bbe39d408081490ad215b452f44a78332039c0df8181038a491c2248311074235bc1e281b907320164924807b020246640a487910f2a363c42b881d1cea1c5c399829700d203142538ebaa49337646f58d8f029203ec07e8d8b226b014c89a52479ade039c1cc819901aa033c02c86df0466364c389871710c6215c39f875d0f2207140df91991bbe0a5c162826704d209846ee5199830206e40cc8101030606140a48d8f1cea36046d48297058a099c8dc4d8f8dc215a42b68b349adf112418b83110372039c0cc8be91d1635bc70b8d930e2e215c3ae81c50b3e3a126b7c3991bc601ec073819900b24c7498f8e5323320a74062849325163a02224c1b901ce0e640cc80d701aa01649798449101e49246ef8dd9263a377414e93491802210c11c875f1bc606fc1dd81811b1d11260cc92f301ce016403d8101261e48fc39f87450302061443188431b1e1c4c398876b1b2611241dd8d6e9b270164119803700c535be07381991b2635946b7931d047235a414e8c009b2749ec92382391c2d0e3e1c380e70732066402c838f1b264bcc9408de51cd60404987923f0e7e06040c28863266235c4389806524f600dc70d528183320e3c6c992f3070e039c06a80cf00b21b7c1518c0104664d3c130928102024c3c91f87430302061442b8d8f0f820f041c983771ad249ec707528187321b7c06a80cf04c2203c6ef8ddd0cea37b430f9280a69f364c0cc838f01ce0a8c600823325e60e1c1cc934f1bbe3764141819305aa363a9a7c101247e06046c7932785aa0f026c9c38f02820e640dd838701ce066406a80591bb638ec080930f269e48fc3a18d670302060c42b8d930f8246e49ad8e31053e494e1bb8392871f05041cc81bb0d3e1a4c1a3838701ce035402c92531bb638ec18a934f1ace0e3c0c081831b2646e49ad8e3106ee4dbc99389eaa6df0e646ed8e3b1c620a7c1338d931c7201ec0cc80590dc638d41e0828b060a0dbc9b78e4d253a48ca9b7c0d701aa1b7c3068670a6b7099c02c933504fe38d47058299047a00dc162806326a34a943c8438fa69e359c1cc8ddb070e039c0cc80d5019e016436f81bf253e1d7c1c78377108638c43c9826504c24cd40e982671c6a382c11e82c4a69f0e646ed807b070e039c0cc80d5019e016436f8185037e4a7c3af8377108638c4392826104ce00cc04753278332035499a8e3106ee4a7c0c18d9305aa46e294fc10100f64c9c0b4525382820e640dd80e70332035c02c86e106323794968807b0202494c0c0819103264a7c0df804d07821d743af885710861c1438b87430fe20524278858b0b2e4d3c032801908460f1c20c534f8192033c01b80391c363a3c14180ab08da11ec749912f1d21494e1cc83191bca01ec96880e70282066406480cf00b24cc4749934f006200cc01b80391ae2386c74780a7015249ec133847b241e3a4411b8297091a47121c3c0e702820e640cc80c9019e01641d5838706220e8492983191bca01ec94f933125a23a4c9a78031006600dc01c8d711c363a3c054927b08f6483c7488237052e12348e08068a69f0e646f2810100f605040dd80e70332035c06780590dc21b7c032871310c61bf439f801902920f1c278846b0b163a442d683c91d1e4cce2188418a5a3035406786df0392073c968533182820e640dd8e9308564ccc9a7529f87320c441d083191bca0404073819900b2060499881c10eba215c38b8743253e05242788e93269f)))) (q (q (ReplayFast.packedGroup 6 0x1b7c06a937d041911261bb8c48841b08340da84490ecb1d9415282a71c751d9672682a31d3911269b3820d036a11241cc819901aa033c02c86df0eca39346f68e071d3a3b1c8db807b018a1cac431871317f239a413281d31b2638ba5fcc3991bda01ec0cc8059236e031439688650eee1d3406486e10dbe0ddc0e7825104ce46ec8ec816c8ecb4d9c10681b508920e6437086df0eca392c74c8deb17f239941bb8d651c2712549c34d6597f239940e783991bd601ec0cc80590dc21b7c062872d10ca1ddc12b8c6f8c3e4e1a5fcc3991bd601ec0cc80d701aa033c02c86e10dbe099401681c903a611ac7158eb5046600dc24a92488ecb4d9c10681b50dc235941e08765249a2fe47098df31c76390471a86ef18dd384e06a9261228e08dc1198e12a4c306d41e080d5019e1b8436f81c903964b441328e130dde37d472d8c6f876215446375147892e066402c807b018a1cbc42b87690e56218c3c681b50782085c18892630dde49848a38e010aa20e3a931c0d5019e1b7c72a8e6b04c2099c16352618dde451c1d89261071d451e03d84970dc231bc8a392618aa239b2926c20d036a0f0424b83990332376c6f28dd51bbe1bbc11b83b11232451a3b2c20d036a359424b8399033201f43b28ddb1bca37546ef82370762451a6b2c49726ce0e6437086df1aca203c6ed924d229e468a926c3990332035c06a80cf00b21b7c1329335263a00b40e48d5d1bb201e4019823324930314907c7c10e56179443187132491359624b9367041a06d40cc80d5019e016436f807b018a1cbc398885710861da440d876517f235946f98dfd1c0237d49b486ef0aa20994119857d00524d04278831102b1359624b93670332016403d80c50eca2fe4398884310361cac43187130e3e08340da839901aa033c36f920f249a1bbc6b285511cb6098499a8267264a35da926c07b01aa033c36f8e5504c24cd413393251ae135969b381990af2167c72f839901aa1b8499a931d03262b140c28d931ac9483e3708e3b1c8238c43778551266a064c6b3818515892fe606b80d5019e1b8436f844508d600b413287068ecb125c9b3819900b201ec062873110861f0c10681b50dc21b7c8a781990dc21b7c5fc8dbb0eca3a426ddc6ef06ee0ed41ca4bf98dc21b7c5fc8dfc9847187c6264bf99c020ddc30f855118992a0e210841b094f10dc289420d841a0e646d684491b9a033c06b86e10dbe03542538db904ca00b42358dc50aa236dc0e98db3046636bc6e485a90b3e2cb23e0d1d30431129e10684491b9a4d546db865b073236b403d819901ae035402c86df053a1f046e886710bca2a0c10c876d103a1ccc2534a83846e19d46dd47c1841a11246e683991b5a1b8436f928b1b8a1d962a886e98c3e1ba2253c0c501ce36ba224c20d036e36dc22482371b7619d41cc8dad037237041198db3263a36e41bb865b00f60a8c6d780e7033201642538dd10dc21b7c12b877710ca453c3968dc5092a0312253c1b7041a36dc22482371b7619d46e882331b664c746dc86e10dbe187c9a94449841a06dc6db81b91b8236bc34f8693068e11245fe838f0cb60e646d6807b0546039c0cc8059094e1db440e8733018a11349458dc4894f0a8c10b8385071a2c0a224c20d036e36dc32d83991b5a01ec0dc8dc1054636bc073869f0d260d1c0cc80d701aa016437086df089208642f287650ce236ec6e8914f1b8a1254062872b0e5a218c432871f0eee129c6dc83770c3e095a3b2c65b073236b403d8daf01ce37040cc8059057a0f046118e0b1ba219548a3465b81aa033c36f81c9039e09946dc444980b208340db81b91b820e646d68db71b5e039c22482a30eca218c3c6865b0596483a32dc1b7041a36bc07383991b5a01ec6db81b91b820a8c0cc80590eda207439980c50ed2215c3e087790e4e129c6dc81cf06ee0e5412b86572595129e1cc81b71b5a01ec6d780e701aa033c36f8261266a099c9928d58889301ec151819901ae035406786e10dbe498c3b68769103a215c39987c1018a0e4c1bb8db904ca00b42358dc5091a3722106c19901aa016434f86930282083422484a717f20e0c1518319068e196c926926101be2a0c9a08d610ed24cd442b8df50f82494a930c3190cb60a8c0cc8c00a4b71b8436f849526d92a0e926838307822a0a926c3991ba9196e1cc8dd5046608dc18c82a30332035c06a80590dbe01ec6fb936726d2073c1bb8bf707261f043e1885710861da432d821f2602381a5fcc20d17f237f28a3c2a500b203a49af4e0b852e035c06a86df0ce2179410c8d6fa28e0b2a5fcc20d248e38142538449073237545fc8e0b1ade0a5c14e8df71bea476e16a91e09adf0e646ea807b0332035c06a80cf00b21b7c6b783171bf60eec6fb80e9249a381c33885e505961e4442b8769043249848ed524d9bee125c95886ff1be92fe61cc8dd500f6066402c8239046e08cc6fd8df726d249345f444a7841a0e64253924717f23752923c1b91bf92fe603d84a707561124106819900b238145fc82370466491c1d08df726d249361889367053a493496952478332032406a805925a239ac70d82db263a4bdc33a936304ce39546b88e9d053a037c24b92b297f303540a0820d094e38141d5844901ae033c370869f0d261b8c36f8e0b068e2fe49238297053a483c72a8265266a) (q (ReplayFast.packedGroup 6 0x1e560b5816d02020ddc6e0477981aa035c10681b91c5e0e64990922d033201643ca877901892ff65798db30372059c37086df1b5236fc8a792cd06ee313c626865717f936fe6d48af301aa035c1068db3037238bc0db816707324c8491681990192016437086df018a1cac396886310ca1c4c3a687770fb646ec8a78dbf020205bc1bb8e9126624b44729c00900c936fe6e08dc524c24b426d4caf301aa035c1068db3037238bc0db93210f2a36a26d9c16707320834990922d0332035c06a805915e636cc71781b504920a846fa8db924a236fc0b5874f0e9a215c43287430eb647d26dfc20d264236cc57980d501ae38bc12482a11bea06d46dc91b7244a394c0cc805903024d040c28d6924f646e47078037047e018c38988630e7e4c3c1888e8c9b672bcc10691b726b6059c1cc9321245a066402c86e10dbe031439688650e9a1f6c92d9225036a09246d9816b002a04046dc914f1b7d36ce1cc820d264248b40cc8059018a1cb443287db02ce46dc37086df24c6453c6d98015020236fe9688dc49b671b7c370914f236e498c1cc820d264248b40cc8059018a1cbc42b87430e5a21943ed872b10c61c4c0b38db31b5e3804968814909e24a7a6d9c6df0dc2453c0c08399041a4c84916819900b2031439788570e861cb443287db0e56218c3898167236e06146d9933b09e24a7c9688e811aee49ec6df8e20a53f035c02c83c7001210642118064a4c706041cc820d264248b40cc8df51b72394c0c28d6924f636fc707525b8e5a21943ed87770e9a48b40cc86e10dbe496c0b6816b002a498c1bb8e9d229e4b4474852638e62210c40d8e551bea399473486ef0af2167c72f525b8332032406786e10dbe06048fc91bb24b637f48a78183030a3a446ce8d710c3e013422a846d0151496e37086df06ee313c626914f0dde4e0a8ddce071d3a46ec1bb826702de004c12851f98dc239547328e690dde297a39ac7350189361e1bb86df24c50e566e685511b89095676385512369059e106819901ae035437086df072a06e40db82551c5e059c8fc914f12064b341bb9249245e361a924cdd1092a3712917c059253d47e699089030f2938be717829f0542240c74e4e2fa6423954481928e82cf09541ca81b707320834990922d0332035c06a80590dc21b7c062872d10ca1d343bb914f12061de40b381690026040412b922f1ba1059e1ca82550ef21cbc42b87430e56218c3ac81b90ace0664370816706ee49223bcc72f10ae1d0c39588630eb206e410693211caa4b2c6fa4255872a06dc12a8af30ef2361e92d8e068ef308349908795018605840b18181236e0e64916819901ae01640c1818517fa12549458dc51b4235dc93d91b91c42099c01b81cd04a21de442b87050e2e1d0c00c806526760f1c21184f108312ff690691b48f2b1c1c24a8e6884ab0e540dc820d26422bcc12a83b5a51e4be212ac395036e2bcc0b1818107320834990922d0332032406780590dc21b7c062872b0e5a1cbc431886510ae1c4c3ac874d0eee1f6c3a18da9229e0ed470392471c02498430f845304aa11b40468267015a35821dac16102c606040db81b9236e0e641069321245a066402c86e1030606143ca933b261e13c4188858b0b2e07146c38bfd0c3e0ed47484bfd87320834990922d00b2095c5fe8007266201926c3c3b51d391e566c38d5924f61e526d4c399041a4c84916819900b2031439788570e8603546dc930f18df0c445f2439587320834990922d033201649a7935b072a06ec579824905420314395872f10c6215c3ac874318de36a46e691f51c0936a6637820d26424d3c1cc839503762bcc12482a126b648b40cc86e10dbe15448a78e0123f23712637c399041a4c84916935b033201649a7839503762bcc12482a1018a1cb443287770dc21b7c0c081631b52058c0c08399041a4c8491691b726b6066402c934f072a06ec57982490542031439688650eee1b8436f8551229e38040c181851b4235dc93d91b904ce38ba1cac20d26b64c849a78399245a066402c86e10dbe06d49a98377053e03149aa872d10ca1d343bb8af302d2004c128825704ce0e546378ec6872b0e641069321245a066402c80c50e62210c3e191b7019203542a891b50dde4c7c1ca535b81ae035437086df12064b549c2535583020834990934f036a4d4c14f8377073248b40cc80590dc21b7c062872d10ca1ddc57993551d8e36a6702914f0306061475a8da91b02187c8dc826704a94d569a983770aa246d437789fca36b1b8436f91b4a6a71b8436f8e99229e1544748534f8e0e154473252f99caa0a8474e5249a48e492497c933aa3eb06fc8fa930e9b7f08fc8f54db380b236fc6ac927b1b6600dc11f80629c5f0e641069321245a094412a81cd1c5e187c9b0534989ca15329a0cdf5030636523cacdb91ab236cc8dc81cd0f294cee02c8148a64b08ac16d831107560e4a98fc3ab05b54c06106932107324b4e40791a31bd94b4630f8456a5970e6410693211bba066402c81b71b724c3c94f8385037d4b1637086ef0aa22b12947c29f26ed4a0695287eea4c7187c3758c54a4c30a7c1bb8015002e05bc2278256a49b1bd467d52499d3206dc6e051d98e5603125b3c3b106ee2d9a8dbc70315e72bcc1065147a7160a6472a4d658dc21b7c249924e97f319d46ef420d81ae) (ReplayFast.packedGroup 6 0x313c2248c9ba5a23b0a399c6df0dc2453c398884310361cb443287db034a058403d8167257a1ccc3778579193616649cb87071cc61144218846f1cb14e5e1549396a7370164062872b10c61c4c03380070f814e5e36f808504c21ba616b80da8afb058403d80590dc21b7c06980d9091615f474c81a7229e128474887651d3a0314395872d10c6219438f87db272a00249cb86e91ca94e5e36f816504c235c4133847101254e5696884511caa11c40b28d709b531b7c370914f1d22058403d80590dc60f1c00480150792019c0b58e8f0466060470d84330bc2015c93d8485081115f6245816100f6016437086df034a12843b280c50e5a1cc443288430fb6206c8a78da924c215f4658837725a2313c761c6ef1d6932c637086e30e661bbc2bc84a908a232c4383816509091cce75a8e6508a205942388d808afb01640b084a1091601ec0d28765018a49840b3872d10ca1d34398884310364e6c6d4842b08461ccc40e88450e5e215c3b483c7002a005c0b783770afa13c420e85e5043e0e44330457d834a122c06c80d30dbe1bfc2be8dcd1cca3b0c13285032729498639688650eee1d340d2807b236a4af49309396a737069424593999c9616747264da98dbe1b848a787311086206c39688650fb6069424581611ca64e5c6d4859d8dde16742bc4da9834a122c06c80d302c201ec6d453978e5a21943ed874d034a122c06680d302c201ec8da92bd08a20ddc236846f08e205b47558d85030201440544da99b523ad49688e648afb1bbc2be4e538e56218c3898e52889316a40b086e11d8e381c95e859f0891394e02c8e52a72b00a40ab5331a66216529c9c6e10b22165434f8693055a0e941d485ad077613fc1a15391818a48e40a4538f8dbe4df615d937ca71b4d84381538982be066c9448dfd270b0cd41d453838336380a9c0c6e10dbe4dfe043846aa6f70a6c1528e34a6f30c6430f8bf4a6ef0aac06d48f98dbe124447c91b4a6eb109c255529f810e1b8436f846b079a119c37182ab253e036a9b7c3b118594db60349363a54e07129b0c6df11f14d7e93f8dc88dff069403d86fea6b7128c75f5355a622024a579c16700b21b8492e849f1b6e16540808af282c305840b393418dc2127c99ac5950b224cc627e85aca57b1cbc42b87691cd202149758e4d07061d940b380590dbe4af415482330396099410b802906220c640aa8dd0a63f1b7c251931f11f30ae447c531f82ce128c0d2867525f249748dc8e311c9e36e411b93018632300297cc299054638d28dcc6df056a4df237fc10106324a6a0b0c6e10dbe453c0b043b3a61e37320b0c3b302c203ac75d416585524cd20b0d1b907663b1c75a849500f6057c0b3805902c23a642238e650542187c0b28e4b056e0ea418883352462492c1ca4165a3720ecc76384471cca0a8403d815f0dbe36fc73a8237168a1bfc0b28b009b7f01ec0b38059055a0ea41d28e0506220eec0cd8dbf1d15111e03d816700b21b7c04292eb0566392c13283a9054a07240e983111c5608cc10b876d103a1ccc92880c482c346e41d98ec702c24c846c38e6482c346e41d98ec7092a01ec0d28059054e031439688650eee392c0b08e650c3e0ddc0e7825682c30ecc72591b91d8e125403d81a500b20a9c06281611cea08dc15391de82c3021439688650e021cac431871f076601ec02c86df05524cd413082651b02099c0e4803323ea023c223816100314b369878dc8a5970f3494fc0f5091148960758ebe87671b7c370914f07653a761248e9ca3eb00cc0494dbb818a1ccc40e88450cc10ece8dc85511d6e4b540d3807b00b23abc07591f50526031439888430f860ecc72d8dbb1d220adc1568e411cda483e11b86fe87674b5403d81a71d5e03ac02c8293018a1cac431878d01a20acc97582a91d2239047368237076547d62a88eaf01d646e475b92d5034e01ec0b3805923ea483c91252639d6e0ddc92dc6ef1d5e16a4700859f18a1483e02c86df010a4bac1328e41005a07240e982a51c4203141198037241d47d62a88eaf01d646e475b92d5034e01ec0b3805923ea489672d82a1018a1cbc398885710861d0c3b487c31b764d4c1d483a50622496c9128e40a4b701648e48239046e3a041dd8e6c9b77154475b81a7054215446dd8e00a3eb034c8dc85511d6e4b540d3807b02ce016436f92eb04ca390401481c903a60a9471080c504661cbc42b8769042e0c440aa83a9072a0c6474851b98dc21b7c8a791f51d6a01ec02c8ebb01d612348dc8293055e0ae415d8e751c963a6411b81a523bd48be11b922ea4a3066c702522f9ade4722912c335261e0e526d4c0590dbe4bac1328e4b03a60a8c6d48e2aa3eb46e415d935323720ae415782930aa2069c03d86e10dbe453c8fa4bfd97fa03128fac0591d5e39b472080eb091e08dc8efc0c50e56218c3c683b387660b2a8ddcd77051a2d9e1358b66a3731b7c250937ca36f09a405e4e8d894219c26dfc1cf047236ce8ef80c49b530314119803717fb1cbc952806695e713c40a4420da642397a0b3d367041a035c06a86e10dbe059c8a7890326011e5674c87798dd23a421cccdd11d3a04041bb816e82cf059c1cc820d264248b40cc80d701aa016437086df1b6606e40db8e2f15e62ff48a787790f2a1d34432872d018a49249668377189e313491786571c0d))) (q (ReplayFast.packedGroup 6 0x124c98f8e648767122c8dc416d873205b4381420d9cbe0acc106416d820605b40828e4482db1ccc1d9829502ce05b4310c2bb07520c441d283ab00b248ba1d9c16d05761ccc081820d82ce0ea418883a50756016436f8e5f010a4bac8f082651c8a099c0e48237052e485a0b6c7950206188403d80590e660e641d99321228e031439688650eee1d341068e930206058403d86e106ee24140b7816d002603fc0c0825104ce09ac1348da51af638949b08053019a029a1d9c3b30f2b0e643814621834a3a4a1d9c6210e66040c0b086e11c8a0ecc74946218e66040c36f8e451cbe3a4c1518085056a099413081a50392099c310473382060e64738410382c2059c370869f0d261b7c081848b0922123439991b511f24e3c8a7925d1d22390498f83471b8a0ddc18c8bf0876708dc1d9410387321b8c08186788c4301ec02c80c50e5e215c3b48161046e471410b8311071d040e08184a1271d040e081810589424d82081c1670dc2128408181a50346111c92a8dc082071884250816100f6016437086df020638ec8a791b9046e0a5c7488e55018a1cb42f888650ce21d343ed80d101964a14133826b04d235c470d804f0156029c236818108aa09340b641038c4219440b0807b00b21b8436f8299018a1cb4432874d0f2a0ddc6268c4f02de041408185f1189616dc35d85e7109b466441847958c420a6425091b90f2a17c4211842708360f2c72c46218ca20e640b0807b00b21b8436f8e6b034a453c25091b91cda4d84727932325f2313462785f1018a1884625872d0d7621942f3874d106205bc4338105020621323cac07b00b2031439788570ed21cb4432874d0e56218c3c6871302c238c472a823700ce0014003816f042e0e1416547798eca4dec1b0444984120a7471a43b386ee2bf21ccc16707324c8415583b30916112448187791d3a12543ca4779a5aa1de23cad29f1d5d11262458491091a4d848da43b387320aac0b38dfb07660e64155932100f6059c02c844907520c4419a8af3120609243ca8e5e95e701ec02c8e5f0b3a1e5615080c50e5e215c3a18059259911261d9839905564c840b0857912063a4c3ca8e5f0dc211222bcc49f0942397c2ce8e930af21e4e37083770dde313a2cec4a11d7d11261bb8c4f0dde3afa1d9c3990556059c6fd859d07320aac99081670dc211241d48311066a1e4c9b08249266a01ec02c8e6507660a8491e479388920e640b382ab07520cd418883a507560e0c2ce93210f264d8474e44498b3a0e640b3844926c21e549a08e988f2b4c843bcc16102ce4d042bcc6e10dbe3994763914f06ee308c75a444980f601642ce8399055638bc062932102c21b8436f86750892395474e914f0ef1112639888431036159c1cc932102c21b8422486ef189e15e41bb859f1be916761cc82ab264201ec0b380590b3a0e0c1d283a927120eac1888335094209243c98ec30542031439788570e86127c1d9c05907651e4e03d80590f260a84062872b0e5e218c42b87590e864c3c3ca479380b236a46dc87930eb9293e52781c48f2b2bcc6d7459d8b3a127c223459d87324c8433a81610dc21b7c2ce8e551d3a453c24f87948b3b0e649908675076a01ec02c80c50e62210c40d81610dc21b7c930859d1d860ddc6268c4f0ca617e46254ec3893e39926fdc1a52711111e0d281a71d310e660b3869f0d260e6415683a507520eec1a184471b7f36fc33a92d524fd36fe24593930e65111e2239383088e0e6433a8249055a059c1d283bb00f63a147228167055a0ea41888059054a031432cc72b0e5e218c42b87130ed201646df444782ce111c9a08ec2888f0e6433a82490d261a7c1568167074a0eec1d483430756058403d80590dc21b7c2238df324ba16a4725859f19e233b40e286592409111e0b39341088d36fe11c8063000e085a223c2a500f60164062872f10ae1da46fd8167055a0e941d592491b7e111c7324dfb82ce0ab41d48311074a0eec02c8dfb0472085c8e481cb26d1492603d8059054a4d9291bd23701893b0e0d392509c270a748e44da99bea2bce2cf81c487330e64749839902c2059c370869f0d261b7c5798da90cea453c92e834724923afc94e83191832195c60a4da98dc21b7c33a92d51c263b1a579c1a500f601646d486750eca031439788570e862bcc6d48399093e059c33a87650dc2165427885670dfe4d7a729c185258936a60d2839902c201ec02c86e10cea1d94062872b10c61c4c75d8e451d7e1bbc62783771cbe4c746c98e248afb21943ed43998732059c370857d266932c604282a901b5326e04384668afb127c1ccc16100f6016437086df0afa1ccc1cc8e991c76069c8a78e910cea1d9474e80c50e561cb4397886310ca215c389874d0fb61d0c9ca83c7002a36a4211842b08323a5c278850302923702399c6e10dbe123c2469386873306942be816100f6016433a8765018a1cc4421881b27321b7c370914f00f6069402c80c50e5a21943ed81610e6610ac7298cb106ee313c64d81a500f6058439688650e9a0ddc0b780fb02ce0e647628e638a06055a658c7311086206c39688650fb606940b0807b19624af2729c42300f6069402c80c50e5e215c3b4872d10ca1d340b086e1078e005400b841b02de179410f839114bd1cce36f86e1229e1cb443287db02c201ec729873306ee) (q (ReplayFast.packedGroup 6 0x8366d781a11b9902ce106805f016602fc0b6810302ce016436f8ddb1bbe08dc125808523c20acc1328267074a0ea40e492228497040c02f80b3017e05b40b3859d0c423772106c05f02da040c0b3869f0d260ab41d283a907760d0c8e38dd5034249746f5405fa5164d9c0b6805f02ce0adc1d48335064a0e94990820d078a1b84233808302ce05fc07d91fd030205b41d48311074a0eac081880f15e6093c12582d5133d119e0b68167074a040c407859d1bba0a54127824b1bbe12848b782d511a908360b6805f02ce0adc1d48325074a08341e286e10106059c0bf80fb005247f40c0816d056e0ea419a8311074a0eac990805907322bcc066848b00fa48240628c4f1b5d08360b6805f02ce0adc1d483352642040c6f3922d1b5a059c0b683a906220e941d5810300b21b846ea8de9091a0314395872f10c6215c3ac8743038a05342cb859f25d1017e0b6869f0d26017c10691c70ed61126983934707760d0a106c0e70206375202fc16d02ce1b8434f86930dbe017c14983a507520eac188820d0106471c8fe817f0686060401480fb077609942248af2841b05b405d81031bce376c14b829d1bbe377498e816523c237646ae82671bd200dc6c9847126a9017e0b681670dc21b7c233808302fe00a492b873f041a05b4081880f00b2017c3a682491206125494e86550cae1c1c11b8b03049a49ca3a6c73f09164e3c0b6473f88ce05b439f82b30e9a01f403f8e5a8e9b040c407820d02da119c39f82b30576240c1248059018a1cac43187130e9a187c9078e408e7f1b84041816702fe03ec01491fd0302471c0b680590dbe0e941d4826507560c44579807d018a1cac397886310ae1d643a181bf028e36ba233c20d0206377c6f38ddb08ce19662468de888cf08dc0818de700fe05b40b38059018a4ac4397859d1bba215c15d876925060ea2106c16d0206059c02c869f0d260ab41d283a907760c441a18141238e4b6c6f38ddb00fe19646df80c482db1b8436f816d08ce040c0b692dd1bca1b84041816702fe03ec014820d0ed6203c03f873f1c764c8472a838f0c3e3a7415c8d651af606ac74c8d9589464d826bdc059189e03126b2c48b26c1313e02c872f10ae1d0c8df473f820605b496e873f033a37f239fc20d02da39ac08192dd1bca1b84041816702fe04246ce876b243a1c4c431873f0e560a5c03f80fb00b203140a4848b092613c42ca8e9898471c0c24e936082db1b7c370914f02d92bf624a920c95070ec40df4905920a3742481ce6d1c9e187c73b416d82da0834381416d89424d8425086e102ce4cd410684a102da020c8e381670dc205fc01585f10d261a74541416da5f2040c0b386e11bbe379c6ed80e9046e05b42ca850f1b5a06a4980416d820601fc6ef823701d201640b68deb1aca477a3b5c0e701d237da3a6c6e10106059c0bf81091c9e365490e8e3088d717cc113438fa716451c727420d8206203c37086df0cea0e3c74e820d0c3e119e8a78e90841b0e3c10682a91ca90e3e33a81670dc21b8c36f838f0e9a4c8415583990b3a021c233846b25964dda3a6c6e10dbe453c33a8765071e040c407816700b21b8434f86930e9a020c8e391fd02fe0e641a38181005603ec08482a9120616542788afd1846187c7208dc51b42073c27e8319006a3acc0a5873f0e8a218c42187370ed6048410f84d50bca31347504c23a38e396c6dc81a918452bf637081670b2a01646e88dab1cd239340d48319006a073c27e8afd1d8a1cfc3a2886310861cdc3b58121043e13542f28eab189b10cc20d49038552471c081880f02da240c611870711f239046e286ef06322fdc12682cf16c9308e370808302ce05fc07d91c70206203c02c807f092a187c7188db90632051c3a288430e6203140738df49207040c0b686e10106059c0bf80fb238e01647348ec715fa01f496a874510861cc491280c48e9b059c9cb859c87331b841cc459d82064b4a1c7c103101e1b8436f8903071e4c842ce8e5f0c3e1d32579cdb9247e37d21c7c10312062bcc0b680d901a619d40b386e10dbe1d946f491c702fe00a407d8265229e4d9c1c74af381b2034c081880f02ce1b8436f935b093637a4757817f0c3e00a41328e5e9207036406986750206059c370849f02da240c990928f15e605fc01492ec9207040c24f816d0cea1d9407580d901a6059c37086df15e6471c0bf802901f609948a7838f8916040c4078059071e01f4062872f10ae1d0c57e861f1c82240c6e24afd80b237444818e4c871f122c06c80d300b20e3c7188db900fe0c64062923925592bce075848b01b2034c081880f00b21b8436f8ded229e468c6f3931d02ca098403f8dd91aba099c062803708e249b404949058c3e36e2481c319028d1e561518e308733020c8fe817f0212036c07a8196841b040c0b386e10dbe379472a808304190e3e08181670dc21b7c6f38e5b041b49640bf416d835206b46e691c71bd50586062920b0e55040e9b387950732040c0b6838f041a1b7c24580c102c201ec3708e7126c2391411b914915fa0934598420d841a39c21c7c38f0f291cce1d88c26871f1ccc0b6848b020605840b386e10d3e1a4c36f8e9326c20ddc722914f1d5e124c9af927f06320d1c5f84387871e0e1a399c7330f2923e637086df270d1d368a78eae8e6705b41d98e550e0e) (ReplayFast.packedGroup 6 0x17c1d983990946036c07986ff1a6d0e661e092f9034a01ec1cc91f10dff017c6988d2924564aac02e83b123890e663708df71cea15442d48e710b3e31ac624838919e106ee04581bb0732017c6a386df01ae035433880c9078238043b6876a87331b7c0dd80d701aa19c4064808b0d3e1a4c1e08707036e0d1c1cc86ff06ee1db402f8d311a6e34a469083b106322fb23b6c0450af10e6634f869303761c1c0db83988af3183c03741bb811606ec72d837700be351c73686e1078238041d8876b01e601142bc806d8dc2309c618805f1a8e3ad42b9856b184a30a403685a68ed7396c73686e323751da614580aa8e671cc4062470781160f04124810304a31b8c146819304a20ddc38387330aa238145b38d808e671b846138b69076209ac6b047078dc237dc6b58e75030a154455242518dc2393c6b48df51cca06141d885511555092602f86e11a6634dc694858f06ee1cca0ddc2511c620ddc0458e3503761b841e082491be603cc02283b1184e15442bc8e4a8b3b123494b4251811606ec97c86e107820924079804504a215e625185910b2a16b4036c53500d9094602e81a500f615e41bb81cf0e0e1cb4432877704a2099c2ce47078caa39c47018ebb01da4d3232ac48d018a03c40778df68b3b011407980810dc649ac0559269086a12022bcc5a90dc2393c6fa8e651cbe0ec42a8859f18d5092604583c10dc21a7c34986e3090a064c12484a30b2216542d684ff07330d1c2bc42498dc60a3437085a904920ddc3838551154a30e46248c2716d202340de8d60849316a47278d691bea399472f84710762167c62e41bba5f2069403d805f1a62352c6998d3700ba03c424680c50e62210c3e18377034a017c3708d290caa0ec425185910b2a494c2d6831909fe3482045c6df0116033c06a8199037637946f38ddb00fe0174151824925a637b498e816504c212546ec8d5d04ce00f41cc816701ca37a21ccc4711bd1092615e8bf88377022c06a80cf00be1b7c1248d3f0376167472a41bb8116092474886751d3a187c1cc81bb248e017c69f80c923ae1d967498e910dc61b7c6b88485032611c40c28ab4873306dc1cc47458092454a124c08b01aa033c02f869f0d261b7c33a87650492351c7208745068e371418c87690b3a396a3b4ce4100ba3adc03d81990dbe0ddc0e78bf717ea195c329821f0eda20740bf92de849319d43b2808b01aa033c34f86930dbe1d141a38249263a05941328193089e01ec02f86e10dbe34c46908d531a5234b468c805d0632125401e818501c22a7c938844b15390926045869f0d261d141a3867504911d3e97091e88493092406491d70af11d3602f8d530b1e354469487931a6605940c98e531a311d1604581b70cea1d343a2420d8aa21e4c106474d81921cf23a2c5a900be1b846a9858f1aa2352c694873f8dde167c678473d887601ca37fc0c900be475c69945798dc612140c9873d06ee15e439f83191c8a37cc37f8d668e7f36bc6e486ff1ab11cf672f8df51c6235a46dc8471030a0c6454d47079b02381475d86ff830a11c455146558b52017c370858f1aa2352c69486218b3e31222bcc6e10dbe2fd45f8844b17dd092602f8d3306ee15e2045c08b00be1884692408b8116017c3108d3e811701ec33a808b0dbe0214154826104ce059498e81a50c42017c1248d468c43022c04286df0552167622782648493017c6a984951a620174124444f81ee092e00f806a8493017c6988d4b1a5a3464151803d08e203940b3d32f0125022e045867525a606940d1844724ba3702045d22d0dc2059c33a92d30496022c7488e9d0c3e092499a8399a6a60e62124c49f049102ce21d806e81171a7c349834701661b8436f8377011639046e28eb700ba073c080831917ee2fd437786531d6a087c24f85950eda13c440e8747029d022e34f8693068e02cc1bb857901ee022c2ce83191b0e3742045c3770dc21b7c47a88f717e22fd42268551120a187c22781011c9a3b1c24f81cf0b2a13c437f814f0e8a1d0c42188570e121dec3a7801904a205a4018808b04ce06040538d848b3b361c726457980be1b7c6988d2126f2354a125c67525a61a7c3498167068e39547188db91cd20c649a086e11cca4d3c3778c1882cf059c33a92d324ba092c7488467a6a63a7430f83999d3237f437086df0b523a4c12ac59f19d9092e92e92d306ee092c6c3925b11f1092e92e8255041b3b1c2d4820d1d7d09261248e9124c63ad2124c5a904923a646c38ec684931b8436f85510af208346fe8e9d0b3e187c676420d8dc20ddc3c98c490b3e381a0bfceaf01de38020b6c05f1a5203bc6a541679cb619d46ee925d1cca15448fc4075809601d2081c04523e102ce059829f053a38ea059c7951ca9017e0b3816d00be02cc15b83a507520eac1888335020605fc944820d09360e620bfc103184602ca081c16d0166059c15b83a9064a0e941e2817f02da02cc0b382b707520cd418883a507564c841cc8103041a128c124417f82da02cc0b382b707520cd4990805f246236542ce40b38dbe1b848a7816d02ce1b8436f80b3010605fc01492570166471c0b6824b02060922127c8430e79040e02f8103101e4adc30f92b8849705b40b382bb074a0ea41d58311041a128c9c7420d8dc2020c0b3817f01f647f40c091c700be083491f81ab1c09))))) (q (q (q (ReplayFast.packedGroup 6 0x17c69482f50dc21b7c0c98d19030a2b02124c06d002e0ab41dd83a5037203240679343251201fc1248165a63a05948f083b504ce007c035805f1a4a34a42c78d2d1a32040401e818501c2023c0b5871f04a3218c3a54249802e0ab41dd83a50192031416d91d7041b1b8c0bdc745051d031602f817a80db005c15683bb074a06e406b93432512041437086df1b6e36b46d7865b1b9a0e5424980c500da051e9268c6c818b005c9a182ad07760e940dc8dad072a36bc3708165032635640c28aab0dea2b12036c07f0dbe36e4482829d0ce237242f280ef23a6087a00bc05f0d161a7c34986e300da057c8e38017028e0ef41a087a7018a351c7488e6d1d0237149b883ad17da08349908e5b049a0924146828b2532011407981d1061208a4037860b0409083634f869300da471c0a38341002e0ef40628dc51cda3a4474083ad041a3902124cb6116be0e245b2420d862e08d457740c580da005c0a382490d3e1a4c8e38341077a020c02f8d3f1a6e348469d8299075a0c540628aef25d608d4698414780da017c223806d00be094400b820d26420e3c1e0806d0492031603f91c700be34dc9158d211a52016c0d483b1089a347407e84670366354424980c50e561cbc43188570eb21d0c0e2814702920c442b4838688cf017c8e38d2100b601fc37091fd030206fc3ae875f10ae210c3a1873102920314278848b092616546a8444d80be34cc69b86e32532042468c828d232e09ac0d98b710dda3542106c06d00be0834223c2491a7d0e66076807f0b3a168c8ff872a841b01b402f820d04a309246a3420d80da471c34f8693068e005c1e0820d04930e64128806b23e20324124439982124b848cb420d870e057c3d3844d00fe4be48e3810500be34c469b922b1a4234a418c81a907620314577872f2556215c3a1808b1a3a0c141b6408b81fa051a00bc06d00be0e64045806d02be005c3d392e7003e00a48cb80c900d6022c990805f1a8e05ee69986750c3e354a00bc06d041a022c036805f1a8e19d46a9805f264234cc30f8495053e471c690805b1a52067c03f82ab1a9605b4062872d10ca1ddc3ed844702f6099c1298017039a114c696847125ee3462223c73110861f0c14f805f1a52067c18883ab072e1bbc6a881b326810ed636f92fc811701b4045805f0733083469f4251808e020c37092e28493065c8fe408b80da471c34f8693068e022c106c0f701061b8403591d7003a011c686410580b601746db408b82be1e9c8e3808300be1b8436f8d311a8e34a4690805d054601fc0cf83190cea354c24a861f1a664b1c98e8165055209941338d2d1a3200a4070803d02ce465c22581b318321bbc6a8406d81164c84036810525a505fe0e88097857211aa036c06d1d22022c9908e55012e05fc74e861f1bfa017c69f81030ec905fe6fe83c10dc23a4c9b084a30b523a642a8859f19e21bd4635406d812e0f04045932100be1b7c0bf8d471cda380472d876b07620ddc02280f3186230b40368d951d6e194c2bc8c2a83770744101417f812e1c0c04582b9012e0f040bf93210dc64d8406980cd0946094402285f300de089c22081d109021da20bfd32100be34dc1248d950731025e04b8e9101164c8472a86751d3a187c02f8d3f01ee37f437186df1d261d94022806f0886110474b85ad09023a3c2d1846f1969025e04b81bb08ce017c6a380f7011619d475b93211cb606941da82ab245a3abc0bf8491018a0834223446780b619546e2444781ee0aac396873110ca210c3bb87c3261a111c9ac420da642396c02f8d47039207341138e21009215e20ddc08b0cea08340dd444f8042106a223c37701ee069415583ab05aa494c99283110af2007c973420d8556113c97641bba642017c6a98d871a65025e0459321012e3a4472a810508cd025e0459321012e396c1bb805f1a8e03dc75a8e010b523abc2cf806b008e011493391e9154d025e04586750e9a111c990922d0e8a08340dd8e0501de123404b420d9d76083472f40978b524a3c36f809703763b1c73283770c3e0734484862196b6095a0ddc5a90dc215441068e690e7e37d204bc6e11c1e38ac6f883770aa21882045c0971bce022c6f292f91bbe0f046ea81bb0e0519560db925c837737946ed865900fe03b40cf805d018a1cc442187c30e56218c3c683b10dbe4dcc919826703763774042911e8377017c69282f5049a09ac1c98d5d042603cc3b68c2a812f06ec0458e910e0639ac6fe819b1c760a5c02e807b012e39ec1db82351d2639ac6fe80ed26ba195204bc0970f251bfe15a8670812f128c7358dfd01da066c1e08e3b052e017402f8d3f00f61b7c74986550e56218c38f879501aa0324338876d0af235c40188049030a11c404b86ff25511e56370869f0d2616442ca85ad0a6e13fc1a383728f2737f47358e990aa20f043708e930b52167c1dc8c6a8e0f490c8f446ff810a1b8c36f921304c106ee04581bb0e050e6602f86df1aa634cc694861f06ee4dba0ddc1bb056a1b7c042826503a60984133808b25f2069403d83991c8239b47108e0100ba08bc1d880ed076647121ccc08b0dbe06ec04282b504ca074c0e4801f0732032406b86710dfe15e402f8d311a5248ac955805d0762382a37fc01f00be15e469b43998dc61b7c04282b504c209940e98291003e099c97c81a500f6) (q (ReplayFast.packedGroup 6 0xb41024beda69606fa5f4c5a303812da6219841896cf17c42104b618292451400c4b5f819603241d24b5b8c260802579c3cb080d2b2e0168408958b10ac0344ac1a27a080a558c6a90dcd2aae3ec91f6954f13540904aa587a2085a551c3c5073d2a7627885e508412a6e89e8206951b4a94033499f894224261e5841a84931f641244905879610cc20549038fd612aa47cc2bb074d23de1e5840891eb0f2c20543b987721672452c8a50e350f4618883a6879f0f441e786a691ab018c8d287c28f471e8c3cb48a19142055a452c70d058d2286368833e868b00ac0ab433d867a1a641a2444d80b211320b3c07902cd1f0602e87c09137017491b486981c249c2433c19d23d5219603e930c90c703ac9ba485d891e342a42bc29926e5215603f92d08e7303fc39c485380f24c4a428c0532295022e0ce808a909f067499d484b833a4bca424c07923e9211e14e92788b1f017c2c7484580a64b02385c0cb0e15210e370913880cf0164033406380b2018a032c05900c901a602c806882d301ec0b4421780ba085a049c0790125094e03e825282d701ec0b5416f80f605ba047c079011d114e03f84528437017410d421f80ba087a10cc05d0431087602e821c829f016c0a7414980b605220a5c05b0295053602d814c88a301fc228445580fe1152048c0790121025603c809484af01f412b445780fe115a413c85d109d208642e88268f07219c3c1470590ae1c1239dc8570e751f6643191d88dfb218c37e47c990c61f623ddc7c90f751e863e487a08f171f243c547738f921dca40ac82110291ffe41087fe8fcf20843f347d790421f5a3abc8210ead20f6424883c9067212441947e590921f92414c84910511c264348708906f21a441b482f90d220ba3e3c7c7108d207e3e3881e8feb1f1c3fa47d38f8e1f4a40ec81d1089206e421881a9017210c40547af90861eba3afc8430ebd1c0643287008f9b21943e6468790aa1a1a407c8530d0d1f8642886868e13212c34340198e120062382c70500311c0638080188dfb1bf400c459d81ce01642ce439386ee069414f83928fb701640cd80e9046e00d40c1859c8f8b017470947c38202016c91044678336119a3cac6c9231d1e4e04291608f0f02148b14463810e118a057c081015d02ae04080aa86171abc185430d8d5e0c32232c08708c911a604384688c6b1b7c31a4265810a099212ec08504b9097e042825e84c302141304777810a4472131c08504c513a635684e88ac31b842b046398dbe18e22b1c6e10ac5157e370855e8153020405440a78102029a056c0810159178e35585e289df1ab427744eb8d5a13aa273c6ad09cd13b635684ec8c6f1b7c31b463b8dbe18ea319c6df0c650c263578308861f1abc18743078d5e0c1a36ec6a90db91db6041911282f3020c0bc4177810605da0bec08302f91596370856480db1114036476b80be4a8a3b4c3d322751d9602f8d528e9f017c6a8474d80be353a3a5c05f1a951d0e02f8d468e7f017c6a1473180be34ea397c05f1a6d1cb602f8d328e57017c698471780be34b2383c05f1a511bb602f8d208d17017c68e465b80be346232cc05f1a49195602f8d3e8b3b4c6c031446780f603fc0c18168889b168c215936c8893171c01744478c821b9a1dac71710ae1e4416543958f3a0e3e4248786870f03a490e43618c9e0a2a18ac29901da0ec416242f58c9e120212ac1a500ba0c6498742498fd612ba0bdc2990591059640e87c4818b08d40624147862e3002062c2391e4d01b600b869f0d2601b48e3844880db005c03683a123b601b4062814702ca005c5f482ad075206d437086df182a05ec02291b3016505ee02f8d211a760c5c6984165818a0bd400b82ad00da0ea40da81b917d21b7c1ca85511c963a2c18b89e4828f031417a8017055a01b41d481b917d21b8436f8193028e05943a78ac082cb005c1d481b9036a1b7c1ca85511c963a2c0b28317153d051e02f858f062903160628103057a051c5fc92d2828f01b400b8193028e0ab41d480c507421b840bd82d50e9e2a941268a8c82f709246fa41659c0a06146c04147802e0ab41d481b9036a2fa4371844b072a15447028e4b1d16360418b8185090a2a6a036c16501ee01b4042824b076901b60b2810300da064c07b86df248647a456686f115961864039406d802e1a4c34f806d068606d492e819302ca03dc37181471baa37ac6ae84851bd216a42cf84710e0e2aca0a3c0170326059407b82ad0d261a7c0368343036a0e94370817b028e09547024147832603dc370814704ab154438388a4828f39940a38d8082f7005c0b280f70d261a7c0368343036a0ab406d817b1bea187c2508360841b1f1c3f0417b802e0594349869f00da0d0c0da820d02ca03dc0c986e10dc6092492191e9154a09340bd8a8c84931b843718d69030a397c24284711561083615680f701b6122c03f85510896392c7328d8100ba0a740709271006201aa0b2c017055a1a4c34f806d068606d41d291db002e1a4c34f806d068606d4062934100be163c02f8d511a521b8436f8d4b0b5209520a3c18505aa228444d406d8622005c156807f07764d0c1d29289019e03240dc806d02ca005c15683bb074a03240a391d7002e0ab41dd83a50192083416d41478622092400b82ad07760e940dc805f0dc21b7c2c78146862b) (ReplayFast.packedGroup 6 0x23b244ec0870102121244cc1eb23ed21de6a5886d1122487444b889910ee229c456889d049a227a453c897243a18f444c489f81a2033c1d488ff1ef522760428955113a06140c38fbe913b255404080851ea6060c7bb4899810e006c042802501061b9c34786af0d1a48246e285630c72226444f88e9127a229c45f4899803600946e286af010a227444c88a9114f07a41268e0c913f020404181631ab636240c48dd2912f034406780870752005a43bd09b10ee031c921802504ce211406882250102020c44b889f117223f40b1864711f602347e18f66912f426c43b80c72486009413388450c8e225c33b863d010e02140418eff113222fc45e88c702c640d244bc02504ce21140639243213621dc323811b010e021444b83bb0c8a18f449489392022252a44bc64707820e0c31e80810106229c12688a9118e24b444b808d20523f0e7b482331d95229e17183790f721d5c32288a7127202140418163031640ac8144eff810a07ac8148897049a419c77f823720b9225e7e188a891131bdc444486da43a21b243cc5b3049a189243bc0870106485a436c87710da21e4011801b06d604d406880cf0752225c1c88f7aa137008c00d8136a023093422590cd20220c6484d522589b2488e17c92218f42200290ec0812067020c0c9502b84de40ca814c081010a020c7b3902904d640aa90bc4bf0ac540d6126844b2069352e0678d4a9287250c3798958a4273714147520f8c920a32906c83d0f6d408641485ce9f6707ac7404955810202140418f6b204206247d948ff91fe0e444aa51f78b6617427e1c16312793dee04080831edf3dbc8fb8fc3030e3dea456c6f111593dbe7b79024a4171abc37346fd839e1bf2904c02300361abc356813ca3ff021c04191fd898a158a8fcc03300ca4c444244fb78d921b727b7cfb703123dba8fbc183030a3d627bfc1871efd47d615881d9044d47c68d29240a3d72c8c0e8860704052c8e15591a6963301440554b1196462c641f08b10a3d3127c8a151df83be078435351db80fa0a5496f4c4d879631328ecc1011d8539b6736937ea3af01fc24987d8a3a70a8c0d69264a393038c0768ecc8af716642bd51bf81ea09ec05551bb836205da8dcc4a1083d46d615482792347074c12e518f80563aec8888136a2c71bc437c8c7c9bd312f46f451618b6617528a5c05718914526238846f1eb50c7e37a89d286370c6c33f831ea28f00cc2388090a2771544228513384d644ca80bc42b084e405a89cc053027544ce04792fb260544a6301822ca23f187c2294aa780822a9a88ec0850566036a889d14f224a43e632086349d8f03f40808f4a9d8b0f2c028847f015619342064ec380b64e4275fc057005d3aee2e18eb78d9e1a9a75ac5e30c9619340574eb381b20334113801f00dd3abe28181af021e0572755c4fd1d43127c20f4e5f8932397a74cc19d247a053274bc1b105660e7a749c6cb06ce1b72748c0f501553a3e05281969d170ab41d44e818b62174273dc4b70a2e136273bc82f104539d641285d09ce316c493e4e6d898a158209fc10902ed04e609f801d027139ae25f87aa9cd312fc2734e658a7a392a72fc3d30835396632486e69cab208441d440f8dc21b9a202c4050042103a729c05108f60f342034e4f8f420bda726c8130fca11da725c4bf09d1391634185ce9c831fe441285cf0d02135a71dc4bf09d938d60fc830c9c631b441a04e2f897a13aa715c4bd09d13896172830a9c4320dc3c04e1b87fa178a709d18325b1383e2dd86328ff701ec03f8de5097220443fd84d89c170acc1d24e07825e13b2702c5bf0b7a00ba701c4bf0abd1ba616786e89c0304c41864dfd823a062a6fdc78b04ed37de3f288129beb0b5433c4df385c20dfa6f8c1d304bd37b603f807d0b66189a6f5c6df0dcd37a609884e89bcb12e42ac4ddf85664b226eec07f092a1f626edc01d03fd37661e59332909b21342f44dd580a202a26e8cc9b25224dfa6e6c03b00b603846e4808b24521c7a6e4c189011d371635786ab040937062e086329b7f01140544db9898a157a6dbc1af021e05da6d9c64f090d36be2ad876c989f023c62781c09b5b04540bb4dab81ee36a602591289b4b06bc0aa459d8762067c2ce4da183520c649204d9d898a15fc2af4d958402080c17383089b0f0f2c2878c149b0b039401f84750125180603d805d054606946d944498b9211222fdc5fb0c021a9a6c0c5cb0d4d35ee35686e69ae302040ca4d6b87ae0f54353462180fa0a7c1bb8620970f2e1c10c4255863209548f282169acf0ab416d4d658ad207026b0c1cb1b262e1c10b4d5d85ca0c1a6acc43900dd0e561ca82709aa7127c2104d51892243e42f88c4c9a9f123c3ec4d4b804605526a3c1b501b5350e01481349a7f00cc213847500ca34ee98880909a6f10ac0328d338e3a1fd42584d318cee1b9a696c1b702a934a632086389a4b0eec1cf4d218c7a1b9a613c63d184d347691491f6954b0a740e7807d00ba49949578aa49a3312440b04d0d8c920a3a685c1b9185533b609b813f02160c1a65ac531097a1eaa636c66501b531ae32386e68f8f1f1c32e4c5d8bca106a627d2870eb531261e7840a985b0ce419886a698570aec8994c278b7618e2612c73b0e45308e31e8638982b127c20c4bf98066018a5fac2e106f12fc623a809097df))) (q (ReplayFast.packedGroup 6 0x23642368649163202ac00f8021009e22bc23280d904be1f9e46c807d0c8a1f9c469907320de16a4820859f12820f9449848d3a09e1fa60f681e911c11f9e03f807908ee1f8c3f492930f163e54469478191b201fc03c807d11c619144a481ef04ee1e043c4880d0fce11dc1ee83e507c224cc4918927110e42d427384bd097e241a85ac53f0dee25427cac07b00fa37ca457c021009a38ec234488f8196033412f802d08c90ee644788b30c92191488688af040219dc03e807f20da01e47ca864511b2192423690c5077203cc790823d209d0ee603c807d00fe3e5400180b9015a02ac0c0804520a63c8411e83b8915f19244578fdd81960982457c8b30c921e4c8868645115e19dc100807900fe3e1c7c786451f3608bc82748eb8946230615a80da915f1e4c32288d908da02b4055801f008a013c026825f05660aa40c0807f00f201f47ee8f27118222bc475904f918207bc4574f279e4e3c1c11b90789e4f08bc1198f269fbb418c85a8fdd213e413c78a823d26cd443645988d908da126c6fdc3d308c924ee24f84fd1bb1238e32488e2926f11dc3c587e8920f01fc49b910d1275234e03c807d120e234c495c1ef04ed249e29d85a491b3191446c8647124d236632388d891df37b40f78dfb107d2366324807900fa236431e81ef125623ae13b8e211bd9233e29884e691671924467864511d618f44778ded107620842d985d103d622ca9bcc2ab04554dde014801d04094dd6083801d00564dce715840aa6e30c84114536f83a208a29b6c6a506854da68d28064a6cf00d42ce431584d20c529b2c4a326c306e42c85239839e48e2813c05302793dfe1f291609ee33dc47bf90269a2b1b0435b86bd1a294d7e36886cf08394d76368850f06852c3e1f283e3161d156e08b855a985703cc615535b8856168c2585355a3ca05329a9c1cb0546085a6dfc0f31b7d4d3e13c85e1269b074c1015347897e15829a0c1b3027d059e072849102cd4cee35383cf266b17140174a9593d2273c1a78a7c951f0f242378450951317c492a479383b21e4a542c10f23a92a0632085c708ba18ca53fca7f15022a240f68a8e950307a40f58a9494ff29fc54281ef15014cce32482daa64b4c94630851b18e94c9628b851f18c54c8e34a868d0d361a848c682ab044d4c7e13d931d80a2029a98dc0f724cd4c4e0398071019a008420c408f8312023a987c60708154c3625c84d6a4c7072c93153078aba05e2981c19d01da3b0a97ec1ff0bc54bee1888e969f1f01e403f8f8e9ee306240c18f70a5f31cc437352f39c96101a047c26f011d4ba60c492e8a5d701f40e78700a5d3038404852e38da20d1a612c03b01c2309296ec6a109d94b6e14b829d1e394b5618c884aa5a709bc04952d18aee207c3a452cd8bc20c32965c1cb042d4b260748237052e1f647618713000a018a962c1cf0f814b060f792bd85fa4ae647d85d6a4eb0a7493a4d618466358295bd2af0431498e1179262a56306740e251b7a36e1cb2956c06d0e854aa635592a38c961b9a434c07b10d14a7e1519300a123424411990baa53b1e6417e50d7a14e08dc86b4c25831230928ecd2292481239e35588e69ddb117c3194ed78c9e02942444ed583464762766c1ed259d3b2e7658ed71d92061476a4ecb9d963b340c38eec9d9706240c18eca984b02446128120900b2094402529788da1032948c5b10b9d4a3e25b84f4a5070b541e2527f8fea12b293ec64d0dcd49e611782331e55393e7278e80a4e70b7c0f685b11d021b0c8f152718f9a0f9a936c21f23ca053a935c27905b549a691092d8a0eb08dc1199074a4cf110c0395263852e1f02930c6a10d4a078a92ec1cb054a086292dc4ab151b2a343f75237808a48da21fc04b087d49660108027005a44442755257a27e106a92ac4a10835494e15b9384a4a303340658670a49b11ec903c3cd08c544ce0cf83af240d156e2ad91948fbf4634112475388a6197440e87de82d30ddc135875302d2001400991328ea71d4c3a8877d0e4a2194003808ea49315440b75133852a44ca923c1a30202053a91fc05b03564b7a91ec55d224948e614e821ea46f03cc03747c784a61f1c3bf48bf917e1972912d2250d4d48be29a85a4a45b064c0cb81092329489624e862b07b61192409c83d1025485e41b879690c31e8443086d4a41f271c4b9811d147948260ab802301b545ce113802501b54336171816322e5428e25e909b8da21a9a83bc04700e1419e29f87aaa0bb0f8c81ac5b30b9d19f633e867f244940ae1f085cea0530f8c7204fc38326064402680aa9f831f9c4154fbf85d204ac1864fb58c9e02941464f9980a202ba7c1d0992152187c8584f7b8b661744727ce4f10593dde04080850c9a07e41474b87970e019a77fc61f2145374e3568c6a9b1307ac2eb484d842621324aac5391f6d252e30c8544927b14dc7db493990da034406783a9077d203e407892d8ffe135a494c7ff101d239e32286e690ef3f047da81851ead21b6436889110ee23b437888e6921f191c44e48ff8a76139a47ec5d111f720a43ce48ed8102021416a920e91d30b7c17c487790da224443b86f1121d230e2978e2a917f207496f48bd9f7606147a748b984e20af433c48b587520f02456c26d04d23e62454c799259d229e7c1826b20ed227e44f81e903de230a44fc8b503d6) (q (ReplayFast.packedGroup 6 0x4ea9ffd3ff142d5006a008a1a898f131c89154078936326aa02c4c70d4d500e22283dd0901500628c8a48a7ff147451b53fd825a07f418653bf85be07a49df53ed89361192839c3df22b51f963f287fc9d6f12e488a4cdf8d5616e475b4ccd848e022413b4529999e14a46454cbf94ce288c2918a42993f0d5c4cc4bff97fe26dc4dc83531399323624d85929913322483993f5148532266448c8d193d322665f8ccd0a423222646c51b0a4e3232639ca250de2288a5ffd3ed18e62ffa64fcc9f0a32337a610c6b30d721ad461053fb82ae0cf29fcc54b09cd4fde5da835d15d54fd628f852914314fce50d852114911636066858ca7e3020c6b853ef93a60d344c24c7386b20d2c4f34bff98e62ffa985d30b13b94fb61a7835913a54c7e09088d10381492e02d924a8d0b12d4342931f09d94fae2df85b924ad4fa625e853309cd4f9e1e68468a7cb013405353e38da634129f0c647156133662b58cd895b307bc56c53df99de1bcc67e53dd8056008409a53db8d9e171435353d98ae615ac66f40a181420ffc2444adb83da2b6a57bc34f06b62bda56bc1ef15ad33762b98cdca7af015420453d58d9a1a9a9e9c8fd05f94f4625f8df580ae014c27643db8c8a326c234849d1bea0f6a9e7c6491be94f364148fb2a79712dc496c3e320ba24b441553b987ca4ee29e4c4b719b54f1e0f781ed15a54f1637889cca7871bdc68053c1897212dc52353bf869a0bda5efccbd17bd4b0e02b840a9c830f947204d05a5861bc468253bd819a036416d5223a44613729ddd2631ea14ee608e939322c14e3e9c7882aa76f0f9481a53b583da2b7a9d9c3e50b9d4ec63ce88291d014ebe16f86c30e114eb62db86530bcd4eae16f82f6a7531b3c1a14ac795922b1a9d3c6f514f94e961ab8b46a74711dc7e085d4a74311dc7e09034a73f0af49cec6510cf14e6602780aea5fb2e643798b8c95b307b456c43db805a00841ed505381b2033497e4cbd8dee414a564c6f7159132de65b86f31979343e68786f319fd4bf616d910c87b70f6c1e692fca72f178c30a8406a72b013c0544aad8dee1be455647a3863a1e8c4745393905620b43d087ff05f64e4634284daa71f1ffc26e5063a0c61bcc37b8cd69a0b1bcc6824c73869a2c2a567c6f718e52b1e56786f3158d2f7e5f586f317bd4e2e0f68e80a2b30f948ac420787a6081a9c4c2bb0cf14e1e37d86f312311fee08e87faa70b0ec43778918a4a7032c06692528b43021c01781350b4133662b68cd89c0f0ffc703483b90764afe410903498cb042409a4c6398ca1bd46314c6598ca1be466b4c7f98fe1bd495f4c7598ea4e0e37b86f90de231da63acc750dea1bec6844c7599061bcc63a537b8de6284a5d9cbb31f031be47c04bb397d61bd45d95371805200ac13280d926fd4d9e06a80d724a54d6e0d883a4a69f00ac010813aa6470084102531f82360be2975c3f71dad4ba6263802ea5a71ffc415525b893a0ad4929c265005a4dfa927c1af021e05e2924c85b0f321fe417c868509b1484e08e897aa3a74a7442d51c98b3e09228c1c4c90d4d44a608e8964a21b127433c4c7985a60a42638cc710dea1bec6804c7198f21bcc63850a39be6460c9674c6198c21bd437d8cce98c331843798c64975b428c5f086f51759434e1f1915a904f1ed4171882688031004868c1fb0bc531ce37c8c729d33016c74c50c5823a25c285ac34f06b62602631c6f118c5428e37d86f3176942160ec82b104c941e61b883bea0eb032c0648265005205da839c5230a4a145c649506f8a46145c50c506d8a3e28da831cccd0de2333a564c6f11591414e3788be0a09f1a1417c5047939a410637889ce9fbb1acc35c8ba49f031bc45da4f2181d6496a3a9c4950ea505a614c8168989f03846274621834a1882226c0eb08993c1e075935a811f03b404748ad8dca484a0a3c239028d229e45688a69c1f03c41654dfb80ba474a6e4c0e7038115ee247857a84ab0a8c12a4c2b810230aa6d7c03d25a5369611c90749a7f01749754bf1834e4922547c6ad214525260728bf0928300ec6e4493381ca34fa432c29f10c92176077885c90af03b442b4855892a2152429c03310a524c60ed9370924f015c9a74923891a2a3a483c1b3260d23e607a931e91c700ec97448e1836a494a46fc0e92391236615c912891a706e447c48b3821e3692045c05b0115212606f88488e1703d4385484380be210a457c07b0dbe1b8403f924e911f1b840be802b0dbe47ec06b937f0362005a3f4c63f1c1d156e0d9855a8fcf17bc9914777836636ba1dcc2b10eed02c631e80b1077201e403f86490c8a22cc3f382011f0d1f9e322864911a51e0664d8465097e16861e684ec87730ee4058807900fa22cc32486450402234c7c043b9877222cc32488d908da097c06c8dfa877322cc46c846d005a081e24c8464816322cc1dc8207016216a43c0864900fe01e403e86451fba434c86890530b3e237c47789408163192446c864508da02ac0278045015a06040588003017201fc03e87e721a641b479087e920a6018c38c875f0b4207023f3c46d015601340278045003e02b43c9825f05660aa4469818100fe41e47838fd120c6421411b9367208d081e45983b911b211b445780cd193611940168021079a0f642b08649111e02bc0c684ed1166191410387e6915f) (ReplayFast.packedGroup 6 0x1a7c96684ec8e1707fc91b870b03ea07e432286ab0dce1b7c131872d0a9a1d3465f947928ee09344f9852513dd1c2e0ff94bb0c8a1aac373875b0d3e516a1edd05921723d048718ffb0fb640ea0ffd4bb0d5619143c786e70dc21b7c34d81ff1c360f6ca5d86ab0c8a1b9c00b869b0bc6014470d94cb29761aac32286e7246e3a3400b41ffa9761aac32286e7246e533c1a483bf0e164cb4396807d009e1b8436f870725060f140ff80ab005a0744a63846d0e564ab432c805d053a4dfc421819b0e9605b424591c8a99f52ec35586450dce48dc39894cf1d1b0eec39786df256a181c74654cf8d56191437394cd802e11143b554c98de24a2637b8a689ca70d6c4cd478f8c8a5324303878f069252ec91b86ab0dce1b7c34d85e300a2394c00b87430e1601fca66859725060f1405591d105a219d4956874b02da11b4396876515fa089c47082a1298e1bb4944805b0491533672980170dc21a4c34e8349246e15343a68c89078a4ab49bc88e1073a489aa64d4bb0d56191437386e10dbe013c3c7834929920f6c00b94cb8e164a0c05554c98d561914373804f014a07fc01494c728151e3ea5d878f0eb5526607a9498a48b0b5414583c1233b0acc1324e8d85763a323bcc5290de232fa3adc6450c0e0eac91b808103021aac373869b0e621c5c2f18e53002e0eec3978707245649140c88659266e066c3768101233a165c0e1875b0ec24864386816b0b1e46dc133809905160b2468591f50ef146de36f91d1236d46769a4919ca48b394c00b86df23de531c8ab80a504c646da3c7d4bb075648dc32286ab009e4cb437385e10e0e1b7c398872d0c0e1e3c03e818d0cb2066c1b891390052041c0ff86ed04ce0b5402d872f07820a5491592b507364912129c61f04a51e3e996804f0756191435586e70dbe1b8439f87310e5a1a2c02094c903fe099c05282d507b61cbc00b8743052a2bfc1e4872b032248ac8f782c901f634fc3c754c98322531e01680290dc246548f780d7298b4e0400b54c38d3a1b9aa60c3d908c552fe1a1833f036a055a263c6ab29621aaca5284c6a97b3cdc86e8237215952ee3038c750b5a52e675585a8a8ab0324a2a54b7856e089a646cc8d0ac552d615d8670a967127c20d417182e2064268bcd17173152c6172909aa95f0d744cd48a191420cf29e4c4cd02ea4f24a56d3ed0ac54f262af856108ca05d489f4cc399864f24663417382e61582891d10d19353c8e891949f1e454fd6367949d0d4d3c8e093830895f72ed49678c308ea7187c3a94af98796527a577caf916060e145864aed95f62bb45774da59e463c0c6d29060a7e74fd49f954ab83d24b3aa54c343294f044c3534d179a2e093462b54a58da2460aa51c6390cce0972a50c127005d527e17382e9005d525e1f99496a93b0baca4e5499a4a219e2a47c0d70835141628284fb0d4d327ea4c86e686b30d643788c9e96df1bd45b75479a8f232fa791d48f1e455276176802e95f70e341c88afaa9370ae41135499a326005a964c05d2591525e098949099b715b466d5495861e0c341728372a92706d41d254919f7e0c34173802ea91f08f41178f10a7ff04c41874ca58da2132417686a689eb12ec2b984f499434444017812909d114a66528ca10a514b8e9b285910b1606dc97153f7988a4b3c5e653a5814a121266bc6a5067d0d665098359274a2faa1acc35927ed32966528cd70a463422650c5270a4a3282524c38513f915ae2b58a550ae62922837d06f27fd523652f856914a53c8e84e8da51e45327e4e68c9f1421522e50889e706a226621a9c35306ba2602a44c10b021a1a9a607c6b3181d521e1ab8a12a90b0dd419e4621839e1882a41c0990325520606d809924594fee1ba93fa99cf1ad4673547f97360e445d3547d8c8637aaa3dc09905a60a3228cc519148537462428dd108b244daa3cc9a70a4e268aa3bca410a4e2882a3ac527146d1466511851914a151ce29785aca8e34ae417b546f8de227a2a36c9e7069a2662a35c5b3205551a612384450c4d0e9e06580c9074d519e1e5841c8c4716cc31154658de21be45094b27896e2c9aa31c85b0da9518629b85aca8bf4bd42574c5b994a1bd462d545d8a6a16b27d3cfa72115516e1a48306981f1af435f8c0ea8b30dac1df54578a8216b2a2ac0cd0b29514e1f18d88a8a30f846c44cc3897212ec6614af795ee271a884d10905ed513e8b783c4a66b1b3435385c38b864cd2a26c64707ea1202992c6f114d1319e9928c66a897146c6705449a7b600baa23c3ef09d9511602b8409288700b4101533b8d9a4ceaa20c7f50ec54e969d28c82a2c345842258823101a155aa1fc6f314f950f63238488a8774bd4255483b9076507a2cec2370b3950e628d8a48a86f29843798a70a76b07bc9da5435a5a63dfa884c8fb22c11dce4168773221150ce37986fb142524a649484daa8631ccc40d8576a85f021c06d542d87c6203a56bc1ed15ad50ae33b83c4a85312f429993e9284f13a4a12c05511ed508e3eb882aa84314cc71553b5a76a2d729f7c5b1233115ae2b5856d148d0d2e9f7834b06ae2602a0fc5b30c4950763c5882ca83707ac4bf541983de3deaa0bc2130bd1204e4098622a82b136c9699034a82735ac210541187ca4c34a07d2d30bad503667886f127bd489e9138512a81706440c99409809a)))) (q (q (ReplayFast.packedGroup 6 0xde2811c05502693ee62e0907096c73ee45b181872045002600480eb00ce1c743fa871b0e1a124470786fb0961553e084810d0ac1233e25e88ce9f7b198c6e04fb983122d8a7b4c18903063da210ec2a30439335e34b8cd69f630adc1124b9f973e3d427bcc02100dd3db67b08fb9030a3f125cfcfb1030a3ef25b1cf7903063db25a4cb49173e07a45b14b4983da07ac5a4554d860a0f12a98c0372a61552e01b8064aa930c144285547804e1022aa2c6f114e1550e0808148aa8304040b5553fa3be0972a9ec49b0aba481aa9dc49b240d54e60ec846aaa6f153c0bc5535a3be1e1a9a8d351058954ce9538062a00f067c8035531847a018aa97c88f0cb154b60198064aa5716b449d85a8aa5302344d9552782ee548e00e952286f70b8c1bd5525836605da8e1c29b2386383aa91c02b0811293e0ce8a4f248154860e582188fa71f4c394551f8c862ac25f4c0ef17d154760ec82b10449546e065806aaa3303540aa545b821e516aa8bc0470275545624c83d30841544e10081bb2a230b941b280530611543e5098a69037a25eaa86c3cd27d9538e31f94e2aa1719241455509820e0562a83c2b9045554160da815aaa0716042d25501823a23a2452c0e9114a019aa7fc48d095953f60989188a9f71a9434c851295f71abc57d54f98dbe190455854f7a222139a332d10d0cca18caa7ac365231153ce1b28d5ca9a716cc414883d29a61742a78c6e1241545ee02b8e8c8aab45ec2aa54ef81e212b2a76c3c9008600625fec05917f953ae2fc8c4c985f00d407f818301ce05ac6178064a82724c42109413005a0cb411454e9835613cc3ad41e184c209740f08632a9cf166c0d08dc8a9cb13541f354e38b7618d273dd2d9244239eaa70c0e900cd022e073808b006a4da2a6fc71900c953763178464a9b7039c0df92a700c953661708708a9af39dc2f554d5904a20e474094d3a83e0794123828aa9a31ab435384e10619023e01d808e9c1f0a6c70750718c7a41c26d9c0a51b6510063278400a4b718bc92d4e1b8c96386a615c1b9185536be0718dae928303844a05497a29e005a8c7c02d231d35462468d50a80b06743ad53fd884e00e403253d980c6001c10c4ed580f63b52166c2d3059a036a9c4c6b70da9455e02a9157026d4cee023806ea5ff20942eb52f98976058c2aa5217823a4b628dbc055080d460e1569388a1eb0a4414782cd04c931e604c8c78890f02040438486a0a705447bbd4b30a253c8e0a8834299df5274a524cdb81e602aa0b4c0e302d1245e37a8916985f486438a48458972136a3c7c38913a107fe0dc83a4817b07fc05e86450c0e07ee72f8484817b07fc05e81fb03f23ddc617878f0806525a0fdc1ff0c8a336c0fd83fd091107ee303884506b207ea64fc4bf098646520fdc0bd108a07fc32286ab19de30bc0fd8375193d345e03887309a2b11a400b4cef817a336c0ff83f30c8a1aac2f0828f05221b9c8fa94cb1b561b8423492ac99b721141ac8cda99cf198c335826499b702f442281ff06ea336c67381fb00e21cc49544ce78c8a1aac14882d700e64be266dc84506ea02f40ff86450d561e3c0fd8c9f80e24be2641c1970326042489c4c7d80aa04ea63dd3d919b633ba62bd0a504663cba3c7cc2f0c8a0a3c04286ab0bb21e3c97f86e6985f191414782910bc60b3c2df85bb04c92fae3689404976734546734b6f851e0a441678264872b07f479140bd83fe21141ca834916de191435586e70dbe1a7c37093fd06120c1c038812703ea196c05e8017193e3a342444b99930a0d544e94b6f908a0d641cac60707292bee1728eba872b2bec28a884503fe1914355839518ea1b9c36f86e1168f37442d24395872a21140ff86450d561b9c36f869f0dc24ff464f8071002e196c05ecd67017a1cba1cacb47108a2dbca658394968f2114a324271849a09c257dc60715f52c2e25e933a95f7191442281ff29962d1c244848507e2414c9c0920b16162bea5a3d4cb0d56191442286e70dc2327c63e4afb95f60e566418b99168e2fac62b8d17058607a41ca94aa96df2114a658b0b8de22dbc63f8bb30dea31ec6178b0b0b6e194c12694ab242e1892834c72f017a196a64fcc9b277a448a63ec6450d56327c834867895f71be463e8afb0d6a2182863c3f32187130427650718cc618d2834cd67002e1b9a7cec6cd23051e3e322878e9f27439c87986ef21e9229e45390c31f2609bc8344e8d810e3a325dac6e117693e5e7cb90c71f3a09b483d4f97a0e209a41378f96a0e33e241359070976b527484d4b718e5e005c8db871695f72ed45868b7103d22beaa67c2a904c1426e262909aa9971b7c47354bb85520972a3cc24d06f151de02580709f4b420c7d2826f21b9516e0d78156a3e703548f94d6796be359a422c1ff0c8a1aac3738193032e211495d9326817b478405e826b0e59252601f8948908b1aac373869b207621142f1539783a6098a422c193032e531c95d8845077d4cb637887da9ca7394c53486f714f94b3633a8634a39306c48ca4ddb8052376a81dc193032e020ca6381092576015400b8e8d879a00ba729c6f1197f1bcc53347db9ca6273a3c7c01f005a4e5a3adc0fd02911c2e16a829083ff191404094bb03fe1d6c38585a90b5a15242c3858522de513c1e0867906ca0aec1d4475b8c8a1aac09886e70d3a) (q (ReplayFast.packedGroup 6 0x95616782d504aa039c06f8def25ee357a12ac6ab0d5219242338255084619d430d87750506561470e47758846016435586ad04ce1dd470e8e231c5a1014215846d090a389cab785f9120a38a470482a51ac600c40b381a11bdd1dd6211868d04ce09e4adf86351d46122472b8ea9054256f42fc82070e3e38f474f8775039e094a12ac4670d561ab416782d504ce09547118ea325ee09e402b8d79115a4a5c8fc425588ce086c35686af04ce09546ad8d751bfe35cc42981810312409c6cf4d7580ae1aac35689049ab71ab43578def1c3a358c4298181031236443a9c0550279095623386ab0d5a0a0c70e805104aa0f34ac4425588ce0a0c70e8def04361ab43578e1f0ea6019401a82548ea7123435586ad0e3a1fd478384ad1c4e11b421e840488cf0b541ee80391b9e1d4c1418e23084e0194952871d0fde119c6c28e1e88cf0a0c032871304a2388c13d8e0d04361ab435786490fea2174714849b1ab635d42368ed7014612cc256813d120e165c2488d911bae38b4233936506ee38626bac68d259a326a6adc54f0aba375c0cd86ad0d5e30bca048d908ea70b546e7803907ba086c35686af0c9212243a98d791ac6109c13c88ad00ca1c743fa885d1afe360c2518d851aea118c2a7855d1ab6064c0cd8c2f204e35526c2c46f29fd360e3468d830c6a12449f684ad08de35d23a9c21b0d561aa41338d850846109c30d86751c463af42f282791cba3ee415082070ea63ab26c2c0391b46388c6c28723254a01926d1c0390d5a1abc03288530e2a06040c49287204e36146d14dcf8d521abc1ba83591bf11d4e1e484730ea536d635586af05ae19243748cb101023ebc147425598fa364210dc6a90d5e0b541ba86af0d520b541ac8db50436041c0848de12b921abc35593771c2a00a416782d5074a09526dac0d70436041c6de81091bc2068c35786ab26ee3854ae4805901f600ac00e80290d5a1a3c167825503723a242b08db5027135960d191450ea21d7c0a48d6502d536d66f0807b0d561ab40c0819304f60294728840d08c6073473e8e7f29da15443a8816a84ab36f43448691068239e41128e370466072c12a421b804600a434486910d521abc34782d7059e0b541ba83592b9a36d408c8dbd0436036c0b881b1068239e4112959f063238da10dc6910d1e36d408c95c905aa1abc354835906ea1aac9bb8e152b263a1c74180eb01f600ac00e86ad0c9210dc205821a9b6b1abc35482d506ea1aac9bb83591c2a57340878c859bc21aac35686af1bf206440c1920f12be07b44ad421b8d561aa433a861b1b6a086c3898d9327fa17e471e421b8d521aac30d85e50f92086c24c849f082e17e42408e3f1c9238f42378923084e32142b98c868437480491482331b42086c92e927506223a6c74b8e669b6b17946e78dc327fa17e43898db5240208cc92e55cf8d521abc1b78bff1d0d573635486af06ea0d646cb55cb92fe262c08e895a9a6f03ac69b55c9803a0b5c16a95c69a731aa4357836f17fe34e2ae3c06b2b8157161ba8e36ab874bd425655c18d521abc1ba83591a7122b60168021115956160289584ab7f1aac356840500ae12141e6840aab7b12246b98207109211c474f478f8f1e274a909d213139d2fce1c4838d17e556ee4c88985037a256aadcc6f5167d56de113834696132b849e38b08ab6b2894ad9c6f513fd56c61a68986ab5f03dc03955ad930a1bd44cd53f1897a4f527b8c13127e1121e32584869edb3dc47b6501d8a7616b2243c3fd090d3eee1fc88ce9a1b02040428d0c9f5f006c0128204902714ec27445538896204c2a948bd917a3eba7b9cf73203a061c7dd4f75830e3dd278dc087010a308a786cf0d0c3e3c6aad5c185038156a6272840a85df00b401582eeab4f192455852dd87fa4b7470d55a58056132ca92c5632a4a157a613c085010e309a868c64d08064342a99c0f5015107ce2df81f31c35071ea9981c6ab331aac3579598ab47167c0d081c4ab431d141e25311a6222122acfc6ad0d5e56764db959b93b204744b04fc18d5a1522737c6f713212fbe07e81ab02912f7607580e91cdd086e0e5823304352d5e3788b2495d32ba45ee81eb16ad2e2e02b8bef08152b6656c8b8b03d22cda23cc4791f82175aaccc283040120d634182f68e231c4441a559783d62d42ac9c5150d52564cacb85ad14cd565e354943eab27564c35686f1148956563788a24ab27149499295918a2a16b2ac7c6f51421173e8f185ceab1b10a42158ea2ab174a1c471558988f61032ac3c0eb27f955fe013957eab0b1aac35688f4ab0750fc5335581939a07bc537557f8d561ab4372801b010e1214206548d8dea33a22b5c56b291a29a28e1c0f1238555f63678346aaf7144c2989254aaf30b84126837eaaef190c2e08634a82f1b0ca0b557581320a42ab9c1ed069a55c616f8f7aaadf13f43b4556d87060de2565c01f159555ae02680aeaad30adc19287deaacf0b9c1835565884e438aab1c3fd09cd33be677802eaac31314a60555f84260b8c18e555da92a0dd2aadc6af06e9555e0749556aab31b8c1458b70aaaf03b40788ef8a6a3167c0e1531faa6208f49a84cdb8d5a103a5b5c0fd033a4c7a5a5c04519b52b465b58b4b03da2b42aaad4c5079a005a8a6c4bd1c56139c02a914caaa7230c297955180aa139a838c39105c6) (ReplayFast.packedGroup 6 0x3d2c2f284f1039e4fb47ac82ad1eaa0aec7b286cd01b203446ab8d55082a19bc71e8f5d0c3e211c7a7913d005e04548a153ed852606a418c9355043d2a6e0378ec88cdf179412380d11aae355430e866f0b8255dc42394e30d4e3d3ca4f8a9a95ab17947b082930096015c7648f4f01d610acaa5871324022b547a982b11ea208cca904ad59e9e179412392b11ea20aac7aa828904d208f456a416587621f643ac92df02ca0c4419583931e923d2c91a81bf01f647e29ddc19d033e4dae7a483351eb14b3608894a6a563073414e82330431219e07b8ec91e9a3d7c06e80cb10ce3d4495888d3044d4ac606e80f71d923d7c7a688671ea2032c11380dd01ee3b247af8f4d10ce3d440ed81dd005a067402c80cd1aae355420d84211af2108c2788f612a96168c3898719254a48a43af8ebf029a4ac47ac831107560e9a469cd571aaa12342478f5d1ec630a4a8a486780fa067414e82331ac2219c0a3929f0622123c2488f571eb23d8c7b283bb11a5494e0aa8f48a2ff06847a645fd856e355c6aa8029022a17f435394a50d9a08b22fec029056e17f411350758a1e3d8a2adc4911ebd0e662b18594865f156c0dc849f223a03741598d571aaa0e647aa80f7236a3b247a7832f1ea235840a383111a4a3d5a197d51d23ea1b3c19785ff0d4d0e662ad849f037244746ab8d5507323d743b4855d24a614348ca863122fd0e66966855b093e06e488e80dd0566016c6ab8d5500fe123439a820d07323d8449d84fd1eb6452420c83c908a600b430e82648733037402d848d00fe1ccc3af80850b460e640e28181075646ec83a8e97003a00ac980c5c127e94b3602d8e5f29663aac7ae802b1ec246ec0c08398a58b01247a7822f2b5e3d5294bc43b0bf23acc20d521381ee036a8fcc18102ed409e0cf82990fb13ff61d7819f00fa0a7c399913326d606041c981771e953afe03e829f24c93af611f82331eae0cac7a84ead879e3afa754c199033a066c7a48f4b09fe043c0ab4ea7a67a3d8274fc44128ed3a6e75585e50bf24eea73fc293052a0a5c14d8f531ea254e47b24e7d876e071273cc4911ec9092e125822680cf03ac03347c785421f1a733c7c31e9539761e48da91eb5395e03e92c49ca30c44724cf531c7f3a5c7a54847845e09a44234e3d8aba453a714c29700ba1f0494281c9039e099c3c38f529c3f3d3407c819f1a163d625c3c00300222e1a70ed3011e9138367a58dff83363d326f0c3b11eb1375e7a6819b11663d2a420c2a70922106420d84f10a1e140c2f28f631ec21bbc0d686610af6206c4204dd59c264b5a6e7c4331511373604c81969b7b191c7e14db592d625c429289789b470c1c8c48d8580a604da6c1c4bd2af52d8e301950690ef2d8c43b4d798a0213e43534c298a0e14348c64a498f1e2924509478f8f1e27a25fdcbfb072230a26bac5b10bd5358e7118e1d08ea358a0dfc0e7037d35b637b8b8e9a7b34d41d88d3c9abf484c5224c4f8a221a9a5ffd49d1c612cde0a98ab38da2144a546c9a712ba04744ce45538976154a1b7d1491ff10b3e1678ffd08e63d7a167c47508de3d7212ac0eb151a361210dc6a90d5e0b541ba821b166e37e210dc25504361ab435782d5059e0c4469c951705aa1abc35482cf06222ffc1b78d9704ce357c6b682551a72086c3248e83189e2acc6de4c4f92821c943af87232476062401d86a90d5a0674a028c4f17d213c42cb95cf0872150a6afc2d5059e0c4412a8d74859f357c16a825505ae0b3cae3801f25d9025e25080970c0600b42104d5f84aa0b54ae08d5f04360b5c16a864924862ace55986a90d5e0dd41ac8d73ab263a1a559c6a90d5e4cf46bc8359020610fcae68d731d1216a46b68e83032e12240c484750b3e2aca6bcc6a92ab5357e6af86a90d5e0b541ba825504361a2434886a90d5a1abc16a826706862ffc69c8d6d1b7a3734a8b8d969abf0954344869105aa357c1a18d75820634e26afc6af0d520b541ba4c8581fa48d212ac6a90d5e0b541ba8254894b124469b42559aea16b435786ad04361294a0482d50d520d646fc95cd04aa32146ba859704f60b5c3248e830b5206cc99e8dbd033a357c21185490b0a36d26afc0e72a961c6438e875f0fea0704259818108da357a6bac4a504aa086c35486ad0d5e0b5459b8df901ce5024ae695931d0e15342118e832a9635d438e92290fea35e442e8e889af31aa43568547267a13c4a028dbc9aeb039c01b87131aea3a1c215954a9aeb1c4c07386a90d5a153421180649abf1a343478dd5015239f401086751d0618d42138d5f1b0a39fa59bc6a90d5e0b541ac481987ca12dca0a44a585aa35d425282d504ce214c0c086a90d5a1abc1ba835902722064ae648498dee2cda40cc1891bf1129612a86ab0d52108c33a861b0bca12946bc8ebd103217e4721481981be08cc92e92010e26364a252c42304aa0b540758d75094a1aa4355861b006e364c031823f0bf21aa435795c4894b10ac21384230d561ab413387130e2a2064943884908da12a42528471080a3a7c7528499224a1da4ab78db50a9e13c475381990aed35fe02b840c9ae71aa43578d729aeb1aa4357837506b235b26b9c37506b239f26afc46527da11a406b81770ac1356e35486af06ea0d6470a48ad87921dd209ec04d02791dd62378d850c3e119e3f6857d08a5))) (q (q (ReplayFast.packedGroup 6 0x3d842cc8f6503b23d4c150807d09221ebc016801f0822106ca75842308763d6c764805908ce444c262918d0a223d240d591c127f9119e2488f5d059e3a6c30f83c908cd10467b28f53054201f43d780cd093210447ae863b0c3e2a6c2bac599092201642158c9d1b3a328c64b84b10aea1c3a790c02d08425454a90841d0916127c7ae8f651ec63c847a881d91ea6187c21b843b08663d847648f5b229216641e4846710c53c8624f8f6309163c82962c1a126513c862118437087610cc7b08ec91eb645242cc83c90072218c79087ed046615f47a7845303a6187c7a9520583524a9402d87af1d7e3d4c389800f0fb20a8c7a885f323e946c60d4805b0f5e37ec3f38713254a48a40a6924109e2003c30080971ec91f9e3d78d571aaa4ff47ad83cf00ca108c2158f610fce17e46bc841c9bf706a402d87af0006001401b92411e9e48ec59186031eca180624882a724c90c4e02e81cf00fa1ebc11c83130c021f147a592af1bf63afc7b181a91e92043c99e8ed5958a3d82754c05d1ea601f438987d91c3f3d640cf8f4c9bc308dca7044a58846129442e8f62894b3d6c2d1843b1bc23b247b280390949378621185a30f5e128415e843b0be2313476480f91eb64ff438c871d0ebe1fd474d80871c3e342c6f081c49d371ebc7ae82cf091a12aa48dc4a101760abc909801b22a50eb6278854f0aed0cbe073806484a70eac3d78f4d034248149f6424b8542094a10ec21d0042454c7aa8e7f1e9a03b41e98f5d00fe0f2c7ad802b1ebe120c167848d04963d842d184250956246c3f687eb0afa1f64813892303363d642a791c91e95092e7a680ed1d523a6c9508f4e843b52cc10e85f91ea1087624f84190a1e3d2428384f1296617947a680bb1aae35547af824b0f5e17b42f88f65054a3b54936821d1e963d64962808300de4fd48d8421da966179424f841909e2143c7a4819d043a3d643d78e571daa3d4c1978f4a84973d7c248824a843b0c649aa821c84972a247b240bb84963b2405d842326ad092e05d84231ebe1ebc1258f5101ae10ac2138f611eb631346ec893b0bca17c427885031ec63d947a48e67054a49b476a8f5903623d2a05dcf5f0f5e092c7a880bb0922123c2468f651ec63d740db81b903660f4c7a48f591e960c641d68ec90f86451438c8ec79b9e16269fe8f5a875b3d7c05d848d1eba123c7b183ad1ec210e4ab743ad84963d447af80bb091e3d8c0dc8f59036e3d247a681b31d8e12347ae83d309223d943d785a31b421d243fa84b308da081c89286630b12548205dcf5f03323d3405d8f59036a06c40dc8f491d8e3d8c1d68f6109e605243a488418fea21721d6c8412a7102ee7af87af075a210476480bb1e9a092c7a8805d03320a8c9b48f49036e4ca47b1536984963d4402e8f5f0f5e02ec0cc82a324ca4abc18c821f002648d205dcf5f0f5e092c7a880d700fe01ec05d8f5d1e960f4c0d781b103663d247ac8f6324da13c4279841908723d82420cf5f0f5e092c7a8884100f6000c0078f4b035e06c47a48f5926d23682420c24b1ea2568c7b295bd052e2102aded5a31eca3d7c3d783ad04963d440cc939b046e2102ad1cf5f0f5e0eb41258f5100ba066406b82a524ca4e6c952823327fa01947a78f5b006200141e584330bc2106448284f11c563b0cacfc5031e9156267aa8c6f8cea3d923d7c0ef1e990eb62f283ad1d9210ec06b80c91ef2106a1d6c7af04963d44151821504223d6463783ac8f5f179406b87af2af731347ad47af9ebe092c7a8805d033200e49fe87af0e26084c91487d900f6003c7a59241035e3d22a9ccec90192499a9abc0c900e5399e24b84931eca3d741e98a8898df469403447af84963d4402e8199239a01ec7a581af03621eba3edd1df04c91ebe70e8f588adb03b47a643ad836a06c47338f48862b03a41d68299263e099c13483b91ea5092e63780c9049606d40db8f591ec60c54764806b003e56247b286ef13350c56abd824b1e9a039c02c81b71ec606d47ac8c6f0332018c38c92a50ebe1ebc18a951d1ea63afc1afc48f1ebd0c561258f4d036e3d8c0da8f5918de06641888153065626347ab83af06c60d7c0e282f10ada1f6a125c24b06294bbe9778f4e862b3d347a48ec918de039c9ab8f652b1207440ec8f4f1ea600dc03187130e3648a43869539062a3d62a9cc199036254e47638148a6af3b242ad93572af700dcabd8f4ea6af31bc9ab80e70332567c031800f23e1567e02c8c6f0332039c9ab88d5239a3d2c15381b11eb131be637824b8bf2032406a824a98df035476485f9234e08ac7a78ebd047e3d247ab832518de3d32ac4c0d508d50c5618a884098df03546378ec901ce3d6406b80d51aae3554abd8f4f047a08fc7aa8f570cea3d9415385f9044e47d4a098f5309e230a403e8f63092e3a62abdc0d525dd556ea8e807d1ea554e62f984f1005a54862508420a9ff0a847b282951eaa17cc43354ed836a0572a53c0f70556092a9f6c0eb2b4538f624683c908a5210633a8f548cc33d9424880f10bca0a4c06c84f1082621047a4805b035249b47a882b10bfe3d4c8ed881d0cba198430f86ef1eba3d8c88984fd1c7949b60d4805b06324794932929b255e004c10f51e5801e00449364841882a210271ec57f1c963d843068778908f087c8f292468cdf3d240d58f630346) (ReplayFast.packedGroup 6 0x45c7b184fd1ec208747648377029610ac7aa8747228a043c8ee87191ea20194003821e86ef00ac05b8419022e3d8c27e8f61016a052c3a3914523ba10ac38c839906ee3d4208bc7af005602dc20d85e50832132427880b31e9202d407d8d571aaa06ac247929b00f647947a58f51022a0cda05bc117228a1c6422b8ec9016e3d440878f551ebe0e662b693fd02df53ac7ad410f8052043c155816e816f115c7648117228a1c643a391dd084602d41bb83991eaa02dc0874457822e1d243fa843508723d347af8f61094a3d54087891b1cf10e6621985891ebd0dde11b8de1000e085a08bc0b31e92045c19cc19d1e99052e0598f4901f613c40a5411781663d2407d9240821f02cc7a4805b016a03ec015811705560ab41548f511eb23d4c0d4807d021e1814932411781663d2405a80fb0056008c05d8d571aaa036c90980dd1d923d340ce9241246a451403d80030e323d2c0328115022e17f20b7c55b08d63d92087d23b255e053c54e9238816702d407d802b1aae3554087811102263d2c03d833908ae02cc7b282af05760ad415c8f551eb23d4c7a8856d06ee01740b787331ec61dec7ae8bf1092646f20b7c0b30bf63d92059c1130222355c6aa9141067202cc7aa82ab1ea2017422b810f1e9601ec05a816f0c621814995416f821e3d2c19c80b31eaa0ab47ac82a91ea60ddc1558f51039e115c06c80b501f600ac93b921904ae05bc30e861f0a9e4dfc7ae40b3867203640898111005600a46ab8d5501663d4419b842102a208a2059c339019600741cc823701663b221ccc56d08ae0ce406c810f1e9601ec01583991ec6125c2b28ec90c421794315c43b083518862b680cb24c623747a7456588ae043c7a5807b016a0ce406c8113022200ac6ab8d550aca17f621191428acb4e6c5fe85e5007255ea1ccc3390226044401583988a23215c7a6439981b20e6222bc10f1c190e666ab8d550a1e450421043399e9a0ce47b2855b021e3d2c0cd807b016a008c05d845701b603742fe8f5100ba1cd43fa83991eba044401585110bca545420d915508463d8c42e8f5e8a2317f47a8810f1e9601ec05a80230176115c06d80dd0aca14443158f58873302ec2888f59073205441d4439986723d9424a84450aca008c05d845701b603742888f590bfa3d440878f4b022602d401584210bca18b41cc8f62867302ec2888f59022604440158d571aaa1d4419c86a70752054431043398176144419c8f588bf735546ab8111022617ea3a8c4570a223d6408981111aae35542fd94b48c5b01ec0d3862b91360c441d446218b8254822b2c0230176115c06d85111eb217f47a88113022200ac6ab8d55228610ec7648239046e3d5c7aa832707760e9a19cc3390751115e22b85fd1ea218143108f53091603342888f5900ba043c7a5807b016a127c24c84a11ec63d747b281a70aa21cd410688551cba3b2411c82371eae4d0c7aa44578bfa3d4430286211ea6043c7a58113093e12642508f630aca3d747b281a70aa2187c22b8b308c43043c7a58dff0932043c7a585fd1ea21284014826508af3d74245807b016a017439a820d0c3a1fa422b8551093e3d8a22bc48b0056007422b8455079211b47ad857b88661022288c57b094215ec08981111aae35542fd802b0af61ccc2bd8605021e3d2c2fe8f5100560444089881b0c561d4407d80291aae35547b186211eba2fc41bb8f5304ca18b435385112a4118867a586210ac24dfa310c05d0c3a18bc3108f529037355c6aa87331ec6124c7ae877baa42375c62747338a1e5482315c57b0c0a043c7a581a50bfa3d4402e807b0226044405a8d571aaa1ccc1af8f631ebe12347ae850f0bf654522bdc6051eca043c7a581a50bfa3d4402e807b016a18ac318873310361dec278810f1e96069428785031ec63d84377857b1ebd1dee0878f4b00f602d40d285fd1ea201743188735041a00ac3bd8f632a2a10747ae84331ebe15444918f5a8ef700ac6a946318222043c24b84951ec63d748aa95148c5702ec31586cd0d9e056a315c5e51eca043c7a581a50bfa3d4402e807b0226044405a80fb005600740148d571aaa1a9c2e085b904ca3d4c0e783770c56219412b82670c3e3d742ad87331cae1d440b782030a9e3d3c89b81eb1ec61bbc629462b80f602d407d877b24ee1d44995816f092a153c8a78f5c8c0b1ebc7af45fda22604440898d571aaa0cec35380290bfe089a19bc5ff0c0a1a9a05acf211d36355c6aa85fd1eba0cdc7b282a7016a3d6219bc02b00522364301862b05da4cf205ac2931d3600a41128f5f0bfa3d7424c8f2105423d4c3188e9b018602fc05a80fb0056355c6aa831105da0cd419b94a50d4e3d2420c84cd2482108c892874908da49fa2fecf211d360a4c014844526520bb49aa8f59066a17f47b282a11ea61e1c3218dc1044d17f601586032a4213242fe8118a6ab0bb47908e9b0056355c6aa82a7053e3d947a986030c5a4cf6a529520a6533a6c149911380520892790ce9b1e423d9415090851ea53c8674d8293005211aa74dcf51052e3d5405d802305263a6c1518f5901b60a747a980290f0e0b4c7054e9b9ea20a942508f649baf12743158e6c994706b46eb83271eb1327672f8ec9192f10cc7ad8a9b80721c3e2cc848f1a6d104605d815683bb3c846ab8d5518523d8c0ed81dd1af2)) (q (ReplayFast.packedGroup 6 0x1f02189c2531eae3d7c3d78f5505a20774764805901763d4c03e829d24ea4abc8ee8313088a036c245849f25be3d8c22bcca3247e3d22222cf53010e23142358f5c86273d4c03e87af03ba3b2402c82af055a3d947ac8e1f0c01094e7af8f5505a2077476480bb08ae3d3c2338f5324ea1d9c90092770e26094c2228f5d010e036c15782ad1eca3d642488312888b115c7a784671ea63d5416892750ece49dc900871304a63d7c0ee8ec90176111424683131eb20ab406d88c508d717b42f8863b1eca187c4634253839e0a7403e8f5f1eaa0774764805901b2122c24f849909423d8c7ae8f650496094c9ac44679ebe3d540ee8ec9017632c449384991eb63d7412ac039084e095222bcf5f1eaa0b440ee8ec90176115c3899201256249747a98f65094232c222bc1dd1d921ebc6c942a9855249aa1d6cb2323ce0c5e303951285a33d7c16886751eca0eb47a885e5062e397c7ae849500fe0a940ee8ec900b202ec3d78457055232c416d849f04f23d8c7a78233006e45fc8e644578f5e0b4433a8f65075a3d442f283171cbe3d7424a807f054a07747648f53039e187c1db8f5b0796313420e94b301b24ef47b1933304ce18dc12585750efa3d8491f959e876f125421388ac862f108c1d68f510cea3d94152843708663d7c7ad8457017632c47a981dd1d9200e47af87af1ec20eb47a88491076e021c06d82ad062d0ede2338f5e85a30eb47a885e5017619d41688f651ebe0a941db8423086e10cc7b08f5b08ae32c406d8f53010e119e23385a31e99115e24f84211ec50ede05d855b03ba3b2402c83b71cbe127c7ae8f6300fe094a18bcea9062d10862198f5b086e3d840ee8a9b1d910ede06d802708350eb62f282ab03ba3b241c98f5e8647463411342c7a0ea3d2210ec269058d07760ee8f6508762a24010807083bb3d7c248865108423d5473f87af1e9a0c8c7a4819d08760edc0ee8f51043a01f403f807b1ea63d747a587691cbe13c42f291e524da3d641888dde843b10ec1d6821d1ec50eb67af87af09220c8c7a4805b08423d5473f8f4d033a1cd440f843b0b3e092423684571eba1da41d6912488af3d7ca3b914883bb10ec7af8d571aaa17e494b8eb3126207741eb841f17d608a21dbc43b1ebe12442108f551cfe1ebc7a683231e92067402d8f57076e08747b1859f08ae1d843ac870d0fb2383c03e800f046a3d4c5278f5106225472191c3231ebd115e2b68e7c864710447a68323034241d2208c0b308210c8e1918f55084303dc39e4323884239fc7a680b30176355c6aa83231eae0edc7a687af016602ec0ab85030a1e3d8c2d5848f110e22149014323887601cc989815500e2033428583230042450a210cf4d0166167c2d18ea71ec50f46024807087270e4c250839983ba4bb21c9c32d017645ca0b7c0bb093e05bc155832d22e505be24f8d571aaa3d540b7842109e2143c6148f4907321c4c9148229044e0c4415b814d03523d620b7c16f1ec210ac3d7802d078e0f2c1e98f5b1eba12348fa949b1ea61dd47b2416f886e3aaa0b2d3bb01ce0c4402c80b3017605947aa816f1eae0ebc7fe855b1eca3d7c0df844d091a123c7b08f5d1ec6180c27e9514837f08fc7a785f3164505be0b28f5506423d7a0b2c29f00fa4eec073831100b202ec15e83d102ca122c0df845700ca0e4c0b74457891600e40b741bf876206fa1c9c4230852399c7b08f630bf23aaa0dfc0b301761c4c38c87bd0ebe0e4c0df91f91e950f467aa8f57076e09041c183c313090cb69bc8b231e9e00dc7a68f5f00b2037406593bb06423d5c11f8063254a089c8fa88d31ea63afc433936a86430c441958325065a0c847a491b11eb10dde01b8317865e3d320a1c2370ada4a9403441178ada12c2004cf5b007210ac11b82551eba1c743fa871b0e1a1c4c914842b046e0a5c2b680bb0932397ca8a8c4d09e23d6c64b8f630a1e3d240878f5905960eac004811707a2053208bc0c10346045c7a5400980721c4c9008715085608dc14b856d00b20acc15d8f531eca01f43e284910fb200240a18d3e821f3d240d48e1c81f70f2c6e740b78342475a05ac54f28a902ce0598f49067202cc7a480b708ae3d4418b8f5706323d641bb8ec9021e03ec2f28311016a02ec23584a51a4a3d52252c0b50ada043c07d85e506ee3b2411b8e571ea602cc7a480b706323d641888e29094a01ec1d58e3e894b15b471482cb00224adc3c8446b855a0acc7aa8f530ada08dc72b44578bf203ea1bbc43b003a01c20a5cf5f091e3d8a087c0fb1ebe12442f88f6481f73d7c015810f0836108c0598f490f5e052c7b183771d9203ec06081a31e9610cc7ad93fd0e3a1fd4256846d247a0b3a08bc0390f5e09542568f5d08da48f207dc02b021e108405983771d921ebc2788f4901f6052408b914509221c647638f6486ef00ac087862a82971ebc015810f083602cc7a481ab091e045c21d8ec8822f00ac087841b0846108427880b31e9202d407d81491d86451400194de821f02cc7a480b501f6122c24f84991ec63d747af81ab00fe1ebc7618f5f0f5e02cc7a4805b0916127c7b181ab016a12647ae807f0fb21c4c01584f109e610747b0843108723d6c9fe8ec8816f02dc24f8f6301663d2424581ab1ebe1ebc07d80b509323d7403f9234816f3d7c01580b70836179420c80b50f5e) (ReplayFast.packedGroup 6 0x248bd8f4f001e0c4405b8f49035203740ee8ec902ca3d5492091a52a6105960ee8ec906423d5c11f886e829702ec0078003062202dc7a481a9001203740ee8ec91ebe109c8f8806481773d7c0ee800901f2002406e81dd1d92016405b8f490352499491d8311016602ec7a683210f863d5c7a591f92265050e18880b71e923d640d4800901ba03340ee8ec900b24a7c6b082371e9e3d547af8117821e1f6493292350e264abc00993fd043e3d6c2f28c4c821f00247af80b71e9203740ee8ec900fa003c7a99241124e45147ad871927f902de0b28f51016e052c08b80091e9a03740ee8ec900b205bc11c8f57064e3d640cf82a30fb201f47a981651ea20774764816f04663d3c004810f1e9a3d7c06e89271eb64ff433a871d1eca1fd42ad81431e0e3d820b7c16f075605947a88117240202dc18887c51ea6002408791b51e9e4d4c5af8f5882df05947a88117240202dc18887c51ea610443688009021e3d347af80cb03ba3b246ab8d55130a0b4ca5d953f039213ec10b8f61017e11320b2c1dd1d9200240878f4d016e0cd47ac81651ea60cac7ab83af065a0884a5d91b505a63d3c75e8984816f043c208800903ba3b2405b8f51065a1b340b740b780123d34208850f1ec606847af848f0a063d842d181dd1d9210ac2d5811701ba016405b821108262c546028921041d084659c8c1b111a083e10787d8816f00247a68f5f0822140c7b085a30a1e16ac7b1811701ba077476480590bca32747ae80b70422085457a416f801210440658d571aaa142c3ef41178012043c20881dd1d92355c6aa81171ea20cb4366816f1ec213ec8c692e700123d7c7a6841102de3d8427f8f630b3e045c7a8875901ba0cd419593bb1eb23d5c1d781c482df104400481dd1d92043c08b8f51065a1b343898f5f01ba031c0598d571aaa10ac1bb93fd1e9e3d6c8f381d106663ab208bc8070e2600247a68f5f082213c406e81dd1d92045c1198f4f02863d8421585a3065e4ff429580311eb6133c0a2c5e11209050e2818410822f00247af841101ba077415c8ec8821f10442818f6103ba3b24087842b1ebd043e208850f1ec6140c7b081dd1d923d540878f51001203740a187ef1ebe123c2cc84b0821f07747648f55017602cc0aa832b1eae0cd47ac800901960c549774009816602ec12b8009093e3d8c0d58f4902ae095c004849f1ec606ac0878f4880130774764825302de3d4411b825705623d240d48f59017644747a98009022e1c4c90087c5028a2632158c0090821045e0048f5f03ba3b24129816f1ea208dc2b6806700d23d6c211934480133d7c0ee8ec904a605bc7a882370ada02ec1588f59223a3d4c00485e524ea480438981170573140c76a411783ba3b24129816f1ea208dc7af80bb05623d6488e8f530012179493a92010e26019c7ad841304ae3d240d181ab1e963d8c041850709fa036c56a866e8013095c7af81dd1d92094c0b78f51046e15b40878f4903563d8c27e8f61085601a46268008821f3d7c087816f1ea2094c0ee8ec90a06143c7b08f63085616640a187ef022d0ac612b81a9035a0b1a12bcf5f021e094c0b78f51052e077476482370ada02cc05d82571ea60ac47ad8039084e019c5fe871300fe00449008f5d042e1264188911d08ad0ac612b8f53010a3d7c087825302de3d4414b81dd1d9208dc2b6805901760f2c158926500fe3d7424c911d01b63d6415a82b90bca19845c382cb88461da215cc07f1eba126462642b184ae3d4c0428f5f04a602ec15882b90836447406d84191eb20ad433042b983ba3b2402c82530ada05bc7a8829709323d7411b849f1ec6475c3c682cb0756095c7a980bb0572382c7ac42b984a605bc7a882970ada0774764805909323d7411b849f1ec6475c3c6851084af3d7c087825302de3d4414b81dd1d9208dc2b68059017601f40e78e5723b649942f2877d103a4a940338f5b07960ac472f925508363d747b280d90c3e470c12b865f07560e245528f5885630774764825302de3d44211814280cf00e42138066821f3d7c1af8f6304a605bc7a882970ada077476482370296043c7ac8491091a3d947ae80871a150aa62f891b8829702cc05d81570a1e052a0b7c16f1ebe0aa41588f5305723d9406c82530ada077476494eb0bf23d6c72f83b71eb905be7af81dd1d9217e4210816f1ec50aa61548f5e843b0a5410e42a98bf20e642fc80bb094245ca129c1dd1d923d547af82531ea20aac2fc839284a73d7c7aa80bb088a094c248848d1eca3d74157942e84a73d546378f5505a20aa47a9829d1ebe1ebc0ee8ec900b2094c03e9265255e48e41888445016602ec1898f5d010e036c15684579eb20c6492943139eaa0b441548f53053a3d7c3d781dd1d9201641898253888a0aa47a981cf03ba3b2412982391eae3d5416880bb0182387c15683bb01b619d416d80871eca099c7ae861f0f8d11161548f53053a0774764825304723d5c7af87af1eaa0b4402c848b093e12642508f631eba3d941898ca303563d22189c61f00fa22fa154c1dd1d92094c11c8f5704663d3c7af87af1eaa016405d8cb10552249c24f849909420eec7ad8f631eba3d947a68f59084e01fc152933e84a73d7c3d78f5505a202ec1298f57062632c4233848b093e12642508f4f1ec63d747b281cb00fe497415291dd08ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16f49f5486f85d64f6a433c3cb21852196968875a90af1da424248558c6618e425088c0906b014c8c2481b81c256aa403c13502720154734433b8346550a199c02b005a0ccc0aa815901aa1054116433386660cec6b547e780a20f3423d84088fa70ad43178df08f8f1a5c9b646ef835a1bbc6dd47c58d2a1a8c34d835e8f8304bc09485c28f7b0adc11547afa846442a3c7c6491af51e3610985ea8f0f1b0caaf45f78c920b542fb870a83c708840f142f58ed20bd23bec5b1282d1dee1f2915920421ff23b7c5b10bcd1d9e37084bf27a22b022f4c5b70ca617a23b0d5610d4d1d4630a80bc8e8f1d1c29094748e8f285c28d8a188e7b41bca008a3a8e23139428b468780fa4aca337c0552b5119862dc93d48cbf0bbc6b5463186820d0c15b83228c5b0adc116462b86d60c1c34c86dc8c43126c319460b8b624eca302c4bd1c56509427344c785ca131a301c60b234d180617191988bfb00fc1f387d3012117ee0f788250f3220d42e845f78402081432493388b130d444dc4575894606e40c98589032e15d42fb808322de1ab435781092a2e03e22fbc193032e4aec8b54589857607fa2c1c19d038115d68198d0a8adb16c436086868acb0b84a38455b9fea3fa47d68ee51f8a4b547f044a582ee05f40d9855e80131254004446788ce129458e451780aa4d3c205451193aa0d444ff44ff9ad61062256c01f005204da252cb1108ce0f7c58b446b825a049c2e14467961e2c4222bc975147e04744e4444d836a0adc1cf44458852539c953832e88432fa44688aa68823124c89d43ff87ca50521dbc10d25d10ed6aaf8711282d0de6312920d06f10ebe1728afb28910e663248cda872704240bc4389809a02a21bbc309202a0ba40ac435f9ad6107219cc60d0a950cb60f693d2864331ec68441738b0605ca18cc6411dd90c5e016825d04c60ad4540421983da086417e4315862a0c5c77a823320950c5e11e822f1de50c568218ef1046e40fa189c6491b790b6e014801d04050b4e9cf824285a32f545738b551f662f5a163c6df1a410ae63338c6c856339d43b74257a93e0c32129c3ff09d90896a8894f2843f0b941838e3103ee0544017421991f6174a10bd4f316bd0856327829084230b94a79836529ea0ef419f805323d5083e1078a671486145c528420f841e50e451d420f8a4a41b20eec6970d4a0d020edc6ab24f9076606a8226837f01e414a826b250905be17081ef2af20934495818705f5059625e95628297047493484dc828f0ba40938e3482870fd4277410f8c9a178a061c73b024102fe0af8df2817707dc099830c8173193c9d240b788f64f9a059c78f14920e341c889ea806f011c6ac401181de353a007c2ab23ce2c8c18b82da80130f2488f4007800e0c4400880b91ea1001e0ee800901f200447a88007016e3d24004800f1ea653fc05d400f817e3d640088f51001e02dc7a481dd1d92002406e80b303b2043c7a588d5006e3d3c13c8786817f00247af80111ea2003c05b8f4903ba3b2400380c3017e03741538dfb1eca018c389920523b1043e8dd8dcd0f0d00460088006801f001c0078f5100230a5c1529588801f001c06181dd1d92003c7ac8299054e3d547af8f6502860c840df8f56801f07740878ec8800f077400380f90011001e003855b18dd001e0ee8ec9001e001c7a88011021f02e41928f57048208fc7aa80bba5e23d3a05cc00901962f92008c0b71e920ce400780071ea2004405b8f49001203740ee8ec900b247340028037246a3d3c18880ba8023355c6aa807d1ea607643c390850c861b9a003c011001203740878f5501720eac1da8011001203740ee8ec900c6051c00180068173004400780b71e9202e419c8006828f02dc19c8f48800f043c7aa8011016e3d2400480dd019a077476480590fb249948e692c90e264abc00384f100d208642118d8e817302dc7a4800901ba0774764807d00f602e47a98f4b25f63002087c011001e02dc7a4800901ba07747648f4d033a051c6008f5706220eec087807d00f63922087c0b71e9200247a6819d1ebe037406681dd1d9201643ec91cd0e26001401c8ac51d863d6c7b084f11bb1004600780b71e92002406e80cd03ba3b2402c8237046608e47aa8f4f1eae0eec7af8f4d033a043c3ec871327fa00447ad80051d8613c408bc3cb16d1043e05b8f491e9a067403e807b1ca2043a008c00901ba033406381dd1d9202cc6ab8d5527fa01947ad842b0bc2015c7b089050db631346ec83cb06e65274585400f816e3d2400480dd019a077476480591eb206a40088f551ebe003c7a883191ac2045c7a7400f80223d540078f590287077476491e71e9e00dc004832d016e3d247af81a901ba0164973951d03b63d4c2fb8ebf254a1f9a008c00f03ba3b24008823d046e052c7a781d11ea1004600480dd03ba3b2405b8f491eb206a4008929f1ea1004600781dd1d92004401b8f4f0177074400480cb0449004605b8f491eb206a40ee8ec900b2002406e91cd001e3d6405b8f490012032c03e800300223d4c05d8f4f03a6052c0a18713240205948d68f5082cb0c6410b414b8012032c0ee8ec9046e08947a84143801203740ee80631d9102ee00780b71e923d640ee8ec9047a02ec7a88319116d02eeaad800f9eb2050c7a880bb02963d6c7af80b300fa3d4c0ec807f1eba) (q (ReplayFast.packedGroup 6 0x3abc4b34ebf895a0c323b9c1eb1f660b0c3b94ebd8ca2505a759c831282d363e2d88d8e9d5f04744dd4a1587ca2852754c64f24153a9e35482c69d3702b407a86789cff1abc1634e7d864e5412720ce4128c539e63278ab09ceb19e410d8c6a95f72bec8fb4e678c9e02941474afb95f620b272ec5d90d4d395e22486a69ca306f450d413d810204f401791111c930fbc2734e3f825a528271ec10702ad38d696681569c5319049054e1f85c2393a6ddcdbb061938760988dbb1c01383e0988e010d4a13a2706d0951e8a08cc85f4dff845e34ba6fdc647241537867eb8edd04663f226ebc541230d373e09884ec9b7b04042a7816a9b771a942764da18c9a35ea6c9d39105f1363e41493b2842b029410a4d61834207026acc1311aaf13b435283089aab08d47804d518d8e1b726a7c649241534fe11e8f1882df208c41692930f161e840b74d018c6618e415a953e96170acc5854cef819a02aa66ec6692aa92c1637893c295d32b6457448bd960a22f25f5c61f21b12c167b9818903063d9a57dc78b04e12b9e046800695471bc45c746fd8dfa0f424a0c07b249523ae06783a48dfb0744024860f0df9002623680088d671adc3594093891a11c425592f50125236e3788b3e8fbf14ec27747dda22213b2266cbeb19dd132e26684cb005d1ce637c8b048e6f0f6457d4705892212c237ed51b044d16762728138893b190c2e4825b0c69116e22d81a3033a06a4812445b88b6066c0d2900888b7401c8024411893a53721cfc08511d50e1e0d88dac86ef16c40f685d2866b33746804169a3161b520aed4b32261049645f8aeb024707ac0f68b5c823f131428940638de2294a007cff1001e047c6db903901fe01ec8c4830f0612352c174806321b649ec8da91e71f46432485581cf00ba048c0aa81b5077e47ca091c03b04ce07dca4f83c70e0a1c8c4a0905480c70c24174811f2312018c8d590e880c70c24174830f23123fc4007811f1b6e40e403181231f46061c0b490c92a32468a031c30905d20c3c8c4800f023e36dc81c82f11fe207dc0318155019201ac82a87391e69048e007804f02ba029a08fcff1202a415400782f123120c3c184811f1f460204027815d24f602a486d812501da40e40c181031e6a00d44ad8335046e048c874411f833a03f401d818901c2047c46d873b0eba4d2a007c00f03ab040c0cb400f861e41548c4818105e23fc479a803501ce07548748335001e405219ac19f01fa047c46d8737076248a486d8da123ce42aa0eac30f032e07548c483a083ab3a14741815d078a013c1418d95254602aa0aecff11d063a1406580c901ea03cc86d90551e6a00d40ae818123120c2435286990fbe42ac2ce8aa321d1057682a8ff101e63cd401a80f521b60374178815d202a36dc81c80ff0306066c08f88db049e0eac1d8871921d20e1c19a90aa82bb032c06480dd01ea436c82a8ff101e63cd401a819d1fe203f41789189061236b481c818311b60eac1d8839f21d10496573845b293d003e459800e824746bc855400fa312352c7f8903901fe01ec01a805906120ba418781d503020bc408f87370246037406f80e91f46436c0278283001e46d401790ab21920f1c37e41239fe20bc401a8181207203fc08f824f0e3246246a5814106120c3c032812321f6140c1bb41238852048c02b90ee80c70c3c21181f700c601c479a406386120c3c0fb91891a960bc40f880631fe2048c87d8035293e0f1c17482f10a062be475783d302ba43bc81c90f7036e41541ef80ff21fa060c208811f049e1f72091c42915f243ba031cff1084601c479a803500c60494091818101fa03fc80a8db72071018e82a824f0e321cec3918267084601c479a803501ce25040318fa30506436c11b90ab0bf208a2692c07d052a4992690d3f31445091697282449a130f949c793b299fb06cc24d919700564e02658c485263a120264bc1ed2762325a651c5b120553276ab186a11c35325e1ab8ecc8a4726ec4e28523137d31be30c86130d9212f429993e9229a18141f78f7682cb14cc0b24c6d86da1e52629c3cb2965313ea4e802f0b922a3a617c01b2a8d30a624e8462966f161c59b4c1ba3060e92608c2bb074915560a8811886f715541bd47c783ba0adc3e34c0581a252746024aa997562aa408e8c44828b015c0a24c058da2487c5ff4bf981be2fe25f8ca39023a270a5f2c4bd09cd2ece2f68c4c970f49a48c04b69870637525aaca4312f204744e64b398d4618c2598c6f514d12c761708f7a82970f8c0a54b0f961e282a58bc2a3053e426258ad22105f52c462bf85a8961f264c1ab89c696171a64348869f0d4a1f6a57ac11129d92b9e08a817c8d671ae43598c1095ab31ec67e481b8336206a2f4c6bb0bd12b160cd8c2e888b00e42224aa5833a053254ec6ad27e1116e22d95a495371244a7746658c7a1992460c029118105a60d28168950311bc71e47c58d1a1f12226c64f29e10cd619a844c949348548344a198c8e12024c2c6df2a3d24c606f952c924f0b54a8547478da61d1a385c6490e15248631e8fbc923712f4aa94905810255fa0d7c1af23952376013918e91b3192492248d585da52a2469c63d294523463248b6e918f128c97148c589163542460c01d279122fe17893b4916f1abca5848ad8dc2426a3a3c6b3176514663a38518910b) (ReplayFast.packedGroup 6 0x16f410150bba172109c85d50c18bc24aba79dc0e124052fae934841e818b031411a82371e75031606290c117d6437a062c239018929b6a5e8a6d046a08e47954a6d9e32090485042a3853a0a9415190ce946329045368a5b282228c2957d4430815427e2448c9aa12f479c8d783bca0eb00ac010813687b73db41ed896712d60f7c4b447918bea13fa162c0e9052e0b143c892a5255e4f6282fc2e50d9e0cfc1ce82e50d9e41d2796c5f51ad644fc27f4f1d848208fc11c905e9e2b52246d140c5818a3cb430f8f1c9dff425c77f909e9e1b3c3478a52b781ce0712959ca4907794ac602a8057061d4a9e1b2886ca54741dc1e894771b7517762ee83f308061784905929709ca1d3280fc4e507de407a94fca670a3a294294bc36510da5242946d07707a20c3a93fc30d0d4a13aa84dd4f305ca0e7484d527d86d653cc17286cb07360e748d39074a4eb3f14184505d87c64e3c82e526d8d7a4eb2935c5b3285949a606c928ca25b0c1c18480532259498e1f1940f21a542068408f35046642aa790c5df0bba3c84183515f9c0a527454750c7a26e16a20f9d2dd090e0ff432590c70912013c3ee81f3014e03349bf915e8c47209441c90352806188a929c4bf24420f342b145c39d76170c9fa45438a8642b2925c68109b5146e28d8e40a48b0214040828e9a1b3434374957501b549068638dbb0806524279dcf331e76187c78f5239a46e36ac148425783e2095a91ac3fd1c75489e29093caa03f407c1845221897e52b49a344d189a240d290fc1ed2755486697580bca4270bdc33f86d4a41b48dc83b8196a25344a450152058452007c0385181a6f2541c33c4bb184262ec2292c2370a493a363708d4e98bf08dc86a4b6b9dae3a3405c4b4d8e621e3a584d3c7161207ac5a646018972180248dc6f118bd05c6297891a82b703bc5b5415982b205c40ad4e1b9c36121c8c092dca3070f54273501f8d4a407a8a6c5b92299455637084468e0b03c438243ad85aa0eb2687c0ef22a92c165828d0e89c7138c8c14e298dbe38a2900c1b123f5230601588c095eb0cc457a43b58d860ed23bac48d0ee906fe07181be865b0d6c19643af8d5e0eba6d1c2e51b4535960808d64838f039c0e347678d5a1d9a813c0ed204d00460d08010a3ff03a498f51f9a3c254d28aac1a126a10e561ca91dca197399ca348db28147028c02a8488a1871054a4f44658d4a0c048aa413fa186119406b813f2195103602a840c944f0f8c1f08a26a193035c8644e8b9d1623fa8f9c527148947c63789004986f0f8c1f08c3680c7148403148eb81a223aa8f5c6e123fe131499a4af98d5e2be499a5155a88e407e1738fc504a6527a748c5150b5a083a745c3fb07da3f1488888129cd7065c084819299b306e4745428385063a42452c53b1cd239aca8191c307da1192292c29711490cd666c83348a3f147c292944a9eeb19248aa89269ed310c42894b9f973e3da47ba901ea3cb334c2928d02a16b42d44bf51df983a149460551dd860e0c3c096949ea3b738fca4f8308a3b3032c06480cd075245c2377c35513d1125e24b86eea3af014c0174d85860e0c2416d8d849d7f0b9c75f47e58fca11da8e6c64719b5472e8aa828aa2eb0b8c1269174a387430c72551bd8c9e35ea8ddc3f305ce3f127a4c6ad1e9146d652483c09237105448d51b180aa04da8d6c139000d46ae37a8c94a34b1bc437b8c1ca3471bdc59f4b3b96762d128c7d489026d463604e8484a317013c0298196a09f1e848274aad8992414a43bc87715594616378899aa307043463e51818b7a16fc7e2517f8da60d6259bc4bd0a5e2cda8b4d069002d333e07c82b8998b06e4913451f999e147c66250538da2414a608c1b1182145569ca828ca29b16f40ae514982ae0d0289dd16929113ef67de8a4aa26725cc516808d1359447e8b48ca4a22700b40108202a217007405550db8de21bdc68150d983ba0c8a19ac33519d5432e9a3849b218507860f08636a19338eca939346a18712fca9281090ac5426ea899075a0660d0a837c6f715d141b645f8aeaa0d34ab4524504ba01200ba821c04709d9237601088dca07f0c247d08da2a0670b941938157020e0c22815c52113193f160998fc4a04b164c0d985629eb70a2c7ad828ca04341dc3984be59c7e065a48dc91b17c94026aa884e8a00f246c2978be588122f92802ca530a3629127feca530a3e29a27d1c33f1f460d0a7fac10902f93f5e12690ca9f930d94a7e4c4f8dbe313a7e2c12b005d3ef628d8a3c9f5b16042d44fa3873a055a7d0c10706853e7e46a94be962b0e7406d44d9896e047458a84d89ee707dc0174c5bab2a316a7b3c52f17c93d9629785a49ec7191ca784f61878a0efc74581b90b513d7e05281929ebb1da46e04f5b809e08127acd1df04c53d5e6b591429eab0d5c4dd47b5897649ca0b7c5b302dd17562d987b50f6e20841c7883d0baa24ac239862682df05bc2e84f538dee286a7a8c6ad058d3d3e16f8e4e9e9b015c8884f4b904620dca0f4f49897a4cd2790c6a509cd201eaa7880682330464129802e9e0313b46dd84c3098207dc0f8802e9deb0b84a0c4eed9dda3bce779847108de3e7a779d0ed08ea3e82778d13d04093bb67d190f708e643ba76ed1c907813b561b883c49d9b523c8f64ec99c6a0d1a763c6a509fd3b0e0d881909d5f))) (q (ReplayFast.packedGroup 6 0x9b41b592b10c1a1194202840b078a0efc9f0802d079a4ab493e862c88cb0dac7b8813127fe407c18494450d3e569a136c0630a9204c40cb80bd00a223dc09881911ee2374c1f7901f1d1e531c101929684230464031821106d61b7430986930d324f8418481310809084608c8063017a08440988e0f08ca13a2108c063017a046428c84050e9a37ea08cc063023208441b5860d1ab23a842d4854484231da403185491ee204c470e886714323c040cb918b19de106208cc063042235642d6873d0e9a482c33b83bd023218347498bea823308440318d590b5a1cf43a6920b0cee0ef46a788e7023212948c4826c894b08440318d590b5a1cf43a6920b0cee0ef408c8d4f11ce04b449c826da2264392108c11900c60d941b58305017a13bc28c874d2416353c33b911311b1046603183ab1c3a18ac28c80bd0e9a482c33b86730c8e31cc074c61b0bca17e46768f1908ce422c7a0910721c6497415280e91add018e25292a304224a9c2528063060a09b408c851509d213bc232c69d0982015c6e9840884db07d42f081fd0fb90466108806305fe0c14953836b06ca1294357861b04da015c163846503e20e6416a8d4f2222223c26f83ef02321c0c73e8cdc89bf4f9c00b921523664e52232c4a500c609b4a2286471ba61d343b48dd9019a32c2136c21106d631cc252821100c60c1471d836b254e0d941a486af09da3c0434e8dd3058e12d41368a6f217629e453e89e713f629744bc85b3181e4332136c6b30daa216c41290970de229c44da94511469018e031821106d631ca031c4a504220dac1b286af04da1194815806305aa249c6a7872f2a3a11e6955872a80c73484163902b0a2a11e4473806288f31b8423c83cd226e169223ccb710776005a031c3dd1ba63e6403189b314de25e451981eb011a3b3c215847888cb09b41ee84a504220d947df92a706d60d243578b9109ca137c2ee830d058e1a7c2328d4f0ed2549478b8a33133226cc53790bb14f225e44fd8a5d03d6058c8b04f178d661b5442d882520be467c6abcd892a892e4613684a50e9a2e446e988e715952e462528211254e3c5c1368fbf20120f2c01745bfa5ce2d8c33c426d84220dac13685150b5a3482136c4a5042209b400f802d252e0d9435790a1058e16fc1cc870b1a9e11a41c491b3002d16fe357821104da00b4163836b214216fc30d8b910dc211a42fc92ad16e12e4613684a504222e441b582e70b7e186c2e285f529a116fe32285bf0bc52e46136874d042200b41b2920b0cee236620c9269078109b6357826d058e2362136c21106d612949538d571f7e1abc1638dbb02660c0485080af21363cb46bd87170e7e196c131872d04da2df41f08b90a1431da450c509b858e02bc7968d7b0e2e196c131872d04da467a796c61b0dc63cb284bc6d510b6209482f4d578c8a178c35185bd1aad2e7e45e8233173d417e3788b43168a51ac5904f178d4a13046abcfc5061908469468e7f042124e60dd905e84230f1410883070d3e480a108d283094a3c5c10885ad09ca4284184869f11cd084678b85ad1e2e4a0c2528d57060604ac10889390d5e138429e90b7212e0ef452488e7219e17d430d5097a12e426c88988e700da1daa84dd43d213611a433b8cdaa137425c9568fa38cee35ea108c4a51e2e4a0ca7a90b7042213947d185e128893e8e3238cdb168d084625294f502560b9410888e70c0e1a4c86f8fa284234a0c252927509ce1a5c84d8210a4eb129478b853d2506544c82fd05f0c35437e8d48b23077942ee5288a5d0ae629f285bd27b07893c5e78b83070d3e42da78bcf170a9634843a690b7a4060f1278bc60d2506184c889841c9a433c5c690448789ce121c88850a180ae13946ca502ba05626627d8d49f24e93c5e9f9929e9da73d0476984751e853c4e7898f17085242da789c42b084a3c4a252c4a5116b0f4403994f30196032416c88b49edb008420e44a5a1763afca7984a51a7e3db41b585490a323ec467690909f63129485d8ebf1eda0dac16a867529763ec27b6c63d25060f14183867529763db283dc76912413ec67dc94e30c353db635186348c6f4d3431a8637010e1122784c36b0789129685d84a5246e1c2c75f928d20ee01cc1b5830d01920b642a485191b5a098c7b64d3fa5ce3ec41e04ced99da49e4784823720f533b68508d3f20c9129625290bb0c0e1914a3387c50bc51296676836b0a9214643a690df21763afca79861b255e0f047d884a51bf61012252c3c106d6152428c874d217653cc1d586af0ed217c42fa86790c8e49a420c8ec709fe00ac01084a5060202bc1ed52afa55e33b2848d18513313e5e8488233084e422a7b6cf6d1f2e2572964c055081533b685d94f3077e0c3c676802121cb49a420c50dfa1763afc46c50bb87a242ea860d56521c942ee96483c12176437c1b585490a322bfc1d590c1003a008402b804f0ed2106424180d702ee0f6a860d0bb21be0dac2a4851925920f0457f92cd0e9a0eac35790c118d602bc1ed81b102ee239c16d52cd83f2186c2f893cea593437c957c36b0a9214643a692038cee482a86fd0bb06121a64a7a83bf070e0f1493d90df240633642d55203877e53d42a4860d17d5437e2a2873d0dba3db456350bb860a014c1819283026e3614015860708393c6685d8f18a19f014c89e86a7106a) (q (ReplayFast.packedGroup 6 0xb9435781f11c7e3ab439b8db2994f264c1ae8a0a916b06440cb804f1169132e1e78ca6875f132c1d745ef8bde463a665c6af15813316081874505191636064858c973329742258a3286a70d4c5cc4cb39e9647da653d13d1b010a0e0278282991b19246864c77a03a00fa623ce81188739dc3be4abf8d86084ca6b8fb2909b0b8c4264abb8f4a20949484ab9957e2ae425d8aba9883183c01f4b2789722c9a61fc22926de559a61cc5b329aa3aca55fc4b9096e2afa28dc51b0daa216c61c84b91c8246642d88c3a9873310c63b8c3e8a373104623851b187131ee05d830703e23ec263bc4bb27dd07ce91a81f2856f4de411582b7078118de16d8636985f185401f4c0fa52645d25cfc6fd173e01ba5a0c2bb16811e063c095232a492fee01783b7020e144a5f9c3f31f892e7e5af833e972352640534b8d857218d25a0d35b03fe1582220c44109cd234e32088d2870b0e145f98bfa967b128c2d24b3b8c8e0fd42444b1fa84e139a116c0d9045906f60de897895ab416482d84271df518ce72f81e1005a18ca55ace030ad5285650b8a1514392a8e09994f6953b40d49488a7291cf0e844734781a7ce54348648780916b065c05580c92329171e2d885e71cee174218bc5c7062e22d21c2cc5118ee0e1460e46338b8e18ca517d1111d1506f653381bd1421111e36f844692e31a948dd84e692d339444ff42c5858a3cfa0f0c41b24aa397c06c81e091a71b7c6bd46338c7a234c31949398a3a277a473c0b30b1615ac88248dba61233da45ac45d1a511f6e64685608ce71bcc53b432198f60c8456a856919d10eb63788ffc82331a7c074c3d120ee0c3201fc8b5007d018e14482910c861f6a01fc06301d200fc473806311b61b4401f80e929fa0b94a79867302323edc78483ad0a060d0a46dc03f00c6236c07488e7a43a084610883c491b700fc07480630ce61a7c18481310232184c074928300c600fc339869f01d20c240988119060e444c3069459114749a420d41198a9a0462434d1dd03e207dc8ed465799960f7c659424187c20f8c653403f848203a433992830d3e0c1c85b92b30d3e0c1c36f93970e5a42dc38388db0bc2196ca9781850dc61b7c39f803f0cea1d2c244876508ea228c55b8ab50cae0a8443448db8d3e0c1c37086df2a26453c95648d98dc21b8c36f80172aaa427a120c0e90ce61a7c18383c524f61b8436f914f002e1d0c52491e700d903160628eff1f060904786484983720ea2316c62d0a2519ce90186728fd3275c1098a2e8fbb3c4c78c467381d20f1231fc63f0ce610a421590e08ce73ca42128f248c7f430479545198336067432c91c70dd904666f487790e9903a6074811906d61b8436f914f002e0eec37180bd0a3103a66fd80e884231d842d440e9a4060464074836b017903a608c80e9080a018c108852f06d6394a074c11901d20dac031863f0ce6153231fc4bd1b9d03a61e0836b0c36018c08c8de90b5a1de41d586af0be24f3c63980e905fe0c1416d918b032247ac8e4411982320eec31f928b002d1d862c3858522dd1b361c8897a8d472e7c765463fa4060462162d103084e44020fec5ed1af106c637b8998823304641b281b103fa07e416283c1236a46cc05345bb8ca6266a162c8e703630dac16281b087b716ec31f8854836306c435185ad03630dac0d883db0a9a1de43a688e6898b084c4ba43db823206c40fe85e103ea0c1495387dc8363046418282ff06d60d9403183ab0d5e186c36683c10ec215343bc92cd0e9a10148d782db222647549cc83db036205e426291e9023d1d86031836b0c361b343b0811905fe4a9c1b286af0fd2548ca228acb1d5a0e6426f47e980c612f408c830509d91d8636f811905fe0dac03186af0ec218fc90547618dbe186c36689210b8219943b0436f9cbe49543f442cf859e0dbc7fb47d58dbe170454e42e99db208bc76d411982320ba4351c0630ce713f42d445dd8be2186a174c5ad02330464174864b06d6386c2a6836500c6181c33985dd0bc519ce35185bd229a3b34186462d81ae47b22eec64701f619e2174c36b02320b16323851882330dac08c92a7058a15349208119061a0f041c3836505ce34fc1b582c50a2a1a7c0318c730bba0f74316861b05d2353c0288673085a10bc5cf8969095225c2339c6730dee50fa339c7d5104a19cc5198cff28a22e32339c7d5104a355c551462d8bba0dac16283dd0d5e0b1c6398515167618b481a882b0fae10b433984a90dee2c7a339c8db167918b64248b408bbb0dac162854d023236ea28cc61b0be219e2174c30d254e430a162c6af06d6046418682c50ef20f0434c869f0d4a55a4676826c858b018c08c830d05d2392c1e086990d4a475466294fa82330d941e085dd06d60b142a681331f7e018c25e83c106024a9c08c42c587824cdc1b5836500c60eac28c87791d7e455c69f8ced058a013405782670c5a119c8a6810e8c5b3d0485c90e321160a5c8ff42c586d61de48ab933700c60eac162914d0c5719142f142c599da186c23385e51e8242e48718fa7058914661e083650a3217768d983888a3304cc7df8063097a0f0418092a706d604663578a49266a239c30d40638232483403144a5a46e065a232d019202e3baa136ce6f133108462028c2f159604c47078f4d09d1046608c821104da184c08c80630422) (ReplayFast.packedGroup 6 0x23a437891a51ada1ae42fd885b0daa1b4c767860f0a5123a665e832d91d21bc44e78a45065a56543078a771d9a27a2474c6f1152e23a442d89610d7234c2474c7990bf62a344748a8a8caf446c47f45278c9e137e16a8c86869f1f2448142778b9a09dca6442d387c634fa13bc2770de228d213bd4650de21bbc13b8c77069d09de378946f069e28b40f28277007e4f3c307865105a62c946238cd285a70f942eb8a771886266a13bca2d069e444c6bf86f128de00fc0f282d3136a137c66a8abd23ee0234416878b04ee093462244df8c1e137a169c34f007e28b48898d7f0de251bc0f2863d0c1e29dc2d88e810562208c41784df164a084c169877c89bf0f94516936f273226d44cd8a7712f602341098f8c869f137c64684df069e2a5429384df145a079432b82df0de23dec65d4a95945a2a543318ba5a79e080254ac4df069e149c26f8a2d03ca195c16f8e4f0de232e232bc6f11811149e26f86f11789137ea3286f1152a1bc42938a2d0cae080433f82d5073219246bd869d09be214427645278de228b40f28ba50402149c33f89cb23ee20a442f867f145a0b547ee864907321b546bd85150d3a137c27345279fba2f345f38e410c1e149a5d2ca2d03ca16c47408823105e080416a86490cf22e9475e8aea8a4f2eec2938bcc8aa715cc2a94ca98de2355a26dc3e509b5323637c891a95e3058ca974ae383d609da516ca2d28c9173e16f85ce869f2b8c1ad834f15e1322e65e835b1cdd309e31e80d505662e325f0c3e10ac92e7636986f7158e418c5f0867c945b309c0b894f326590f7e5168a3d07be287250aca2714292b8e5ce8ae2984f309c0b88c6f86924a0a613c1711a52373a610c60d18dd121e1fe848687b7309c1ed4257803e095a60fc34d243d2ab60158aac955306d455441e38b8a078a60ec4c11c912e0e37086df229e005c24f936103724cc25a2c6df1a0104f6026813c966b4b1ca9f4497854e125a590c0ef25891dd61e48774956f0b547ba45d583de1752554d0332a0925060d18940900f201c72548618de2357c6d347818de2357a23cc193032e04248e4432d8a4e19f20b8c171299109660f686d30f020b847bd8d0482e335643788171065a09645818a870c921c2c6bd83991b7e54bc0b18b3484b305c412c8479065b307c12c86f105ba0cb45908a87164a2d1408e93b707fe413c416432d90c22adc6548cbb023a16cc196486183da0bc44308cd50b66357c196486185e20f942eb882d0f422182452c6d303da428c37b8ac902c650323c0c6f718a1096616e82f102e21b4c3c0947d0d1a0b5449393271daa199412c839d19191e0616e86f102e219fc60f865716422adc61e8ca903da485c47d8b828caf195c3c081ed13351e0617085651c9e322c1f2860f19a5195e1788b03155231140f683e52579146e6a68e73047a389a175c4bf114a30743c082ea85bb53240b8865705b90e066ef819285bb41043788171183e00fc80e8927007e4f3c15a94f30c1e30841238e8d0e160b541e083a9070603240dc83890b560c3428a853505ba1b54677851b10b62af466481630f660e026acc65702e1321e9e788bf8ca2534a23cc64905aa249c3858d7b210a36fc23c872e8cff1ab4a3e4657a43a192499385a918f2342c9e741718de228d46438c1f0de222fc0b88d6d0dee468c32b882d0f424b3c62846578dee22fc74094511a06183c7a941718de2307c64388bf1c3a05c4a798657136a17ec42d8d59105a1e8417b867f1a6135662eb85d107ba19ec7b386d50a4340742904d31ab221b52643c6f102e253cc4e746578cae28d25c1ce810bae32e41f1860f190d195e94489cf117e26d42fd885b0cae20b43d082f70cfe1b546ac945d2009195e2eb865707ca2c92430cd5f05f9195e6c48c8b07ca183c5c14171a99246144308c7710c21bc432b8c1f1c3a26d430781710d66148436a885b0bf62f1441285fb28a22eea60fc6f11c3a29c2430ce1d0de2218453889b503d600fc73f945d0d66401436a885b104a47dc6c48cbb07ca3352430ce1d0de21b4c430812306e20f1470a8e171a6121865f18c1f172656444304c8b87ca0f846454ed987ca175a767c6d30dee46945ef8d031d9b22fc7a74d0da03a186a32bd1850de238745388d0d13d1090612086569d8f0544318409381ca024a290ca530a422892759c4b729b13a6e25d94d89ca703648c8458181b63f0c2d485811ca52ce6350869b16713a2e25e83f320a6100c1f9915e9cef470c7258e69079a04fa72bc12f032d394e8e48e51a21648b270ed4c90c8a1aac373869b0f2754ac2f142eb983a38ea0f1c2eb03c5098e36791d10f26098c1308f5903be0364abe850b1d8d386e25e8e2b20124f7482981349c1f06dc9a34e03887a16b233ec11d0cfa492436a4de981ee0a42430c6b910c24efa5cec3551739373e85a835506b626da6ddd0831e6e08f486e4c1da7ba04fa5f0cbe1069e307254ac6d315292fe69888bf882cf0a940b34db3807e51926c0d3bd0cf135be05692511d3535668f98a249aaf52bc5094d3f8a4e4c32694ccd128ca4614aa2803f0de227a4378860f1a1b29dc4da8abf8b622afa67fcfdb1dc208cc7e64c5798ae41f267bc6f10ddf1bbc4cd4cef9c8228d2668cc2f28c921960d588649707334c6688b83164933a636f8e5697073ecc5c14cdd824e)))) (q (q (ReplayFast.packedGroup 6 0xd2433e82e5231231ec01682e50d961e5430681d881f3027407c467d824631bc33e4b298d761af45944b4f93362cc6a4389ce95b72b6c5ac44ad939607b456e430b85ca257c256830b05b62676a5f91a9234e0d0406a815692bf0b946ae9189025a049c0dd94be8247048c4af8b311411257e37d812326f519f6a19867c928326841ab899c8cfb26445048357138917a64b2835712bd12b625681d983b252dc7d094be83b30d0419f81d91c7908c635d86bd1981048e36585cd0692048c17294f3007e0b6ca898955297d048e8c385150d5217341a4831104022e44575860d0c320f14a2794cf263619dc33a848b081e08c43ca85e902461c5c88f93e1232a10142818a15208a3c14835908f205a402c07382a1128117a61a485cd230e18641e2931b0cee1aa420782310f2a1834575820107560a0c1888b6b0e2e447c9f09195080a119c816850306c6402a118c2010a8a162c6bd87070e961c5c33e874e8247048c0f5823103da2d644e58b4f16a217a48148830977b26444c68995130e1ebc4c44b6b8b9a2daa56ec9cb03de2b725ddc6cb0d52436419e4bab81ae107a5cec6470cf12e463068619171f18f43194b6b95d21bcc8364b47873a054c19e423b84762d1a5b2c98907ca262a5a3cf1d1aaa3bf211dc23b046208fc7874a87950e2d1a27dc4fb18592d1e4be81ed13391f0e1768f228f5b1bcc6af436386c61eb43e146738ce6298a5a2c12f07f613b259ec5c1224a2d12592c53d230d2c2609a8e3a95d70e741df45c783de171a55ec6a10d4a3e7a3edd45b1c1e1f6a557c3e317792a864128e8085e712e4407930d05e61ff441485d2952f50d426d47af87c21ebc651416f83de05ba54ad48d18d1240e5578c9902c630d23edc4bf0fb50a0e2e689030506009400d8203121e28b22f9c5f306792a2e15e8afa915b453c83442839952240c2e6932d29e6544c16d803f05ca1abca648349115a2a2c6c283c50b5a0efc29a839d297e48b43498c6b05052a2e65494c918ee4cb2456d4f3044a080c0eb9513069200fc17286af0dc222b47cf86970b5a14ec6c283c502e63eb48b74a8783de506a2b9c57325f12a169d48107297d28d62e68b088bab09342ea957894631b7c98043af8dc20eba2aac4c90aa927e6602948f074925ee04f8e5692070d249418ca891d30d24172912d0bf24ea2452c6d11aba07c4172864910a60d0c19f81531835225e1728023019e23ac8a447378dbe190c39b8dc090a7526c5918678843f1b44172830703e2462483a912d043e20ee8d483428fc3049c5b547a7aaee18e433694c083bb0e940ee477d85ba5192359d38305bb33dc12c803f0da60bc412181812992487463b945d1cfe1acc2d48e910daa216c7b091d9104a070c16e81e523160c148fb819701563a343be41c3807e165c21186af075611b43238f6318d63744081874b0e0e05b428c81c3288212ca3bec5cd14611c26052864f1d5240ec24442599b9e0962196c60f27f10ace300883484b3090c19682b304b11bbe21e8ed68caf35344298d7c856702940c982d5264e377c7da42598cae0acc36986f1234609645ef46b98d2645da342c10728150ace19686d30c82459434282b320f11a162e6865704020b1c98b8e891bf23854574859f1d0519f62cf8ae8856706e41d482b3057643e232bc6d306e23d82300c02d2645149e99b8a850321117e7e18e5123290cb6369832d05aa3b52196c5cd063308040b842438de21bbc12142b18c821b7c3318e7484ef243c18c4243a8ca1bc412186b913d1090e13b82430c9e0cb401f86d30de20ac437b91a5089a2cfc67882d5279e19443078d030b6230e43be8d051062234c831860118a10ac613b82430c9e0cb435786f11c523aa422f82b089a30fd432b445f8c9e1abc714840f007e3aa444b8527279e217c30792510daa14542d28b3d229e342caaa8a1885632b343d3912a84871b4c19686f104ee117c12186f7159246945c78b3f1ec62264a068c51181e208a121c45f065a00fc37882770da61bdc68291a50c1e2e3c59f8d030c8207ac2d88fb304260ac44118243105e0af49ce877c88bf0cb413b8e29007e1abc3238f6318d6117ca1e843d168d117e34f860f17220134027830c865b09dc26886ad065a1bc4369845f0c9e1b9c20787090cfa0b7c35c8f7b03ca1ab432786e70b660b542938703124e1e743f08651048e1a141ee883a8cfb1ab432786e7111e103c5fb8aa10cfa3062384c88f0da62a5c5d58bdb0cfb058c1b88de288bf19f419686f108be2d9477a8bf68cfb09dc19686f116ba191c5d5824d15d6048c57d939f196513462689041065a1bc4605957316491346820832d0de213444528aa089a31bc44f482df0d7216cca80867d0f3a1e5c41484d10e112296ab98a8688bf0b7cab9941915bd0cb63788277065a193c22f88a5159a1ab462a87a78dce103c3d3816319f52296474845f865a22944fc86f104ee199c476831908be1b4c37b9063173a503429484b90c1e2cfc93991e488bf2a848ef867d18150c66327845f22aa1a3c346855f0ac60c640d9918d0571229619689cb0da62f7c333d3cf0cce4c9c42485a8865b240c19693e30de209dc76786f70b82198c7dc8c5123460c6412388a4865b0cb448186f10b5a145429786b30daa216c2fd89b492070cb44e588e98d5a111c13b432d865a) (q (ReplayFast.packedGroup 6 0x87c046813705ca0d241d791891aba07dca39912d20ea38c46028413007e07fc2d443af85e6023409b82e50b9a0d24a398d8485e7087c367813702460a0c2e6834905e60fbca7e8d5d2312049c096895f03ca07c408d83af198629e43f084f714850fbe10f86cf026e0b94091828306920ffc25a91890572357411186fd07de44b41a084590dc207fc85d874e88b30d2409b82e50d9e46246ae81f709ea0ae21f7c137096a0d246ae81f705ca087c8c482b90dfa088411183ff02460a0c04686af18f604ac51788dd075e54bc1f78a3307961cfc1f0890287df0fbc50c943d08b24bdc9c644b5826e0b942e68349096a361227bca97146513d635785ee896b087c09b82e50b9a0d248c48d5d057204cc0dd43ff843e023409b82e50692089401f94f50572088451788e885e7087c367813705ca1abc2e683490dbe17047cf86a7044608841798d5d2312049c096895f1c7e33741d786430e6e1e9c336827f2902445c0c942f3843e1b7c1a481370d5e0b9436785c11f3e088411182f31e2a4622179c6af0dbe17043539111017609747dc421f811a04dc1a482f3085a087ca7e8d5d231204b408d84f5114a1b4409b82e502461abc14185cd069206ec19f8a7914860ffc8c98d670e050ffe2e68ac118d612d41ff8a32843f0d2409b82f305ca173427b821f1b0913de046947305e510b6a2e803e85e7048c09b86af050617341a482f3085a53f48c4830b02361a4c27a8c6b14f228cc6318819152910b6179808d085a13d40918283026e046c17286af069213dc6ae81f103b21a4c3248e8d18d635ec6618a7914660ffc63144f7824604dc17285cd069234346c244f59cfe04da216c13706130b941a4830886c7074442942f3826e0b94357834929e6437c1df8aa906861a4c1794357a5063612046c123011a31d215cc6cf1509023609b85cd069253cc01f8161027e02320b0c60f21bd04fe09f9283168e0b94368833f07360d0c0a894f32b4208943578203269a444c0eb8bb5232a058415c846906ae4ab41e243578a1622da15cc63d078a0a7616c8b8c82c300fc211846d0c8e459c90580db0e5a22bc395874b0916017414e870702da14640b0413f85ca1b441a1833f29e65684a7a803f044a1abc89682c70a6212f465a92831cee332cab588ac811b04dc01f860f069204dca7995a129ea0eac09186af05060c4486f808d29fa049c5758547041e055c09f942b081d04fe2c58321232a3d1485f901b207a08e41b1408da50653cca7a803f044a0b942e68203269a444c6c290b703ae2cec56392fd196e023415c8d05027e4f7c2c5832108d2112c7d442b98c7a308c66d9124826f048c1418891026d08c69c985d6826f04dc1418123139904de091835906924a0c09b812306b20a0c1a4823103da0d5c36f863d078a2bac37382d922de1a3415c86210b510d5e4d98a7913f62a2c1e242318506048c4cc413782460a0cac1412382460d2411883570046006c8c4921d026d0d5e3ca8025047e1b2c44b423f97b653d2118c12301a6009c3658349046224f436e8541083108c611885cd02463ebc063801b00d60204011808306ae04ec2168d710bd222f411f8eca885b048c0698027069210b44aa842f8c1a106a216d18712960d5e11885cd02463ebc063801b00d6034401180250d960d243ca860d044e52fc11d869f1f4508c643881238d9617341a48123127a1b7429e82310c1a0c2a118c2310dc2569c216812306921b2c36e853d085e2dac2a084f507c6183449e89411b12208c5a7835709af1bd44dc435786ae283450289eb0b621aec759442f869208c437086a905e510b61a486cb024624f436e853d0c1a150428a83111316261c4ca83e30b624a44411882b100620bc3eb898d096e1b04216928f085e13dc2f5876f01d606ac33e42f3a8561b9a168c7170dcd08c61a486cb02461b7429e8541127a1734306830b05e608c416884d706924a0c27acf5513fd135e9e0851506920f8c26b87fd0fee20a4401928313862cc42e989c109ea27222e9c35706ee2832168c349127a173436586dd0a7a183418585410a2a4f042e982d107c620145dc42d18b9a135c3fe88291b120b441bb8b848ba7174c4dd88059346287c51289ed0b623ecc35d82e123c5174e1f184d70ffa1fdc41488031b1220142e985b1135d201609281ed15b613d45a94231869217343658123127a1b7429e860d06160bcc28a8b6b14724a0c53d8805046212ec51b480596a22f1c5e58bcd1f66201427a4231947e27bc52282e1046239c2185c2e5061646240ec81f11ab90bce1a48123127a1b2c3068b91164e1b742a08515125a270c4c38995169e0f8c2d88b2909ae0bcc3fb8ae5100613d2496c6cb0dba4a0c49e8b270a82145435485cd0402261c49683c5263619dc1638ab115ba1c5a5c8c3490d961b7429e898a96d726fc1ab8a0294f707b4acb49c3931e270c1ab8a068cfb0a9460043b783da498a091c349076e19f409186cb231235740f882e517210ede3068b6b069219f409191891aba07c453d8a3b03ee046c17286cb0d5207641db821f024e1b746748515143641745324a7b8692048c5b5867d231235740f88bdb03ee0b9436586a917ee0edc30686dd043e14540938ce918c2046c3798a2520ba29ea5fbc3490d96151436e4bdb85ca1b2c01f8b9192aa18440ec4b6b8246) (ReplayFast.packedGroup 6 0x1bc437c8a351c2e183c8b586e703aa19dc13182070bf2031205cc0b90b9a0284097860f11ed02e609880a10efa001c2e686d30172139c34e813702e21e3c100413789ce130425e869d025204bc09886ad06ea04dc1108223194244fc06380cf2412077205cc13101421df42e686d301720cb41ba83d90c1e11621ecc02701a2034c1ec4459825e04c42e684e10d5a1df400380b90da60284196837508b221bc094802f08ba03242fc841516be4fea22ec12f07721df400380b902621b4c2e680a109c20cb41ba84590d5a21bc102845d04464bb222ec6ad02621b4c1ba845920ee04bc1038e590dce02ac33b8eed1b4a1ce222cc60f20410cb60988007174a05c205cc6ad0efa04bc09484e1026202842e686d30cd619a405c813106ea19a433584e1000e0f6419680c916be17cc20a8e3c865b009c334866b025e1ab4035873108b21054196445981b61b9c18981b30b510f66270921d025204bc35687c1293a00bc9fa8221298a524c9d440b9800e05c47d78201056618042fb94c501322c52050c64719b6028470383b90b9a1df400383d91ba6453c3078017017201c4101873116e20c9495643d98d5a21bc8a794c7000e191c00b80b9090a51348f0923703c61cc41008305032102861dc85cd0efa453ca26864701422274888869d0d5a02e413181e3241608021dcc77d0d9e248431e86df0d5a11641dc83d908c21e3c59e43b98c1e116436780070b823c6c49086df0d5a1b4c22e886f0d4e28c4176812f201213b48bd81710f1e170436786ad0dbe1a9c1728fb9077241ec8fc85032909117625e907a88b3170478d8663124218f422e845f0c1e116222fc6ad1c0e28c222cc4bd1eb90cd67998f390aa23bba17fc2ff066a3392217c4590c2a10ba11cd0e7216608e479e442f885e02f422cc1d3010a4d34010804f17ca0802220c41b0bea450c28384fe885f184c100934d004239fc6f880d9085d0fbe1fb80bc877f0e8400b43af936609344fd4373891a11bc431435980720194ac380e720a10bfe19a88da858b2bb4577423f8df62c32074c03f06e6183401f823f0d3e03a41d094cc847f08fc17f803f06e61abc11a423f807e0dcc36d803f047e0dcc1ac946724fd0ae64d589a5089626c211fd313077e0ae411f83af007e0b1432383ee87ff13144b043bf857200fc11f8357075e1cf42a282c5089a239a162c5450e7a10141d080b305890ebe01f83730db63a842d543598d5e0c0411a43578c920a0a15cc03f2b690a0e0818de900e508fe01f861306e508d636c835e83eb107c20e80cd1ef107662218440837756044d941378d2e2af2046c62f0ce1006e0378da92085001e00380cf01a204dc0438017074a06ec01f83491aba031c040801b011a01ac3019068826f001c09b80cf011a07640fa82e506921b3c44b8cdf0a1607720fac2e5000e034c06880cf018e008c1a4917311d6228209bc13703b302340038023069206ec01f81d9243a368c29d8f21241507660dd80070692009411f8889128506ee00381bb10e222441ad88748377184c046c007011a222a003c0070c0e0ae2003c2b90c2a0ae41a4800703b2462414182e50da230bc6ae80530612184c0fa81bb017a368c5f98aa30a5e1c1cadd835706860cfc3958153260a08d439743578dc6214a184c06b0dfa468419f4283800e0d2415c81d91aba462402981f50506131a15cc1d9000e02341a482b906b224f463842b9a9e600fc0b0813e83b30764303808d0572076430683588573001ca7a803f29e60764172834902c20ae20ecc00705ca0d240ec8d5d2312049c4ce86cb06121d441d743098692001c0ec8d5d05ca4624093899d0d961a4c046803f0c2a2bac1df839b1bf64a0c1a48b05078a0b642c041d983b218541ab41d98612076483a841c83b3001c1ab83ff06120d240fa82e503b21a4c3228d7a885b00fc63a43ff800e0d246ae43ef883e46e46c043098612001a1abc00706ae0ebe046834906160d666538a6e86170b94365830b231204ac4ce8d5c86af001c172834906ae001c63b8349000e53cc1ac81f1011a08fc5824359807e0b9404683491b0a0ebc5824007800e0d241f7928306b10fbe3098007011a0d249418b0e826f04dc1ac43af8a7e461a062cb0d018a320210fd49d005e1334447821e85071aac350869b0b7a0a0a179c78116a90a0e368949d1d8e00ba108c1510246301411341f78dc239e20eec7c703b9048e36887c2800f4cb409180070c260d62091c1230c0e001a091c349024608440fb421f85da15520fbc123000e1aac1a486450dce1ae434d869f0f26376c4ce4007824602341a48007127a29ba003c007011a18345374007824607dc00381f7011a375c53741f7811a2c3a003c08d03ee29bc1a4942b0d520d2400383c515d6103c16c845e800f048c592808d241e04e43198d6f2266001a0fbc64703ed07fe7509515083a0f542af41f7aa2a519c24040ad936628cc09c8b55015a2b9c4bc4123991607dc0918a6683ef048ca1f41bb803a00ac0a889f917fd04de0468613161d048e0468613286d023609b85cd011a009400d83490506048c6ae820312b223b448b408d811a04dc2e68349043e0bcc0fb81bb082a21a20ddd18908d604b40938d5d0d9e0b94357911303764ea419f8153085a07fc1d28d671a2107fe36788350a0a14242d341f785e6))) (q (ReplayFast.packedGroup 6 0x1fbc20892a5013a11ec3e990a70172019a1f4d0af2156123c1f487290fea06fa1f4d0af001a098c85483d3018e0fa478880f7213a413414d829521624264208862f08da453c6d788e320c23f64aa781d323ad0fa6855848f011e0374699808f1261098e855848f011e098c3f787ed254a1f3c2be928707d2427407a80f708023e2a1f4d0ab05320a6c14a90a521620fa47c585e9124625242a785510302480481843e981e63c44858808f215603ec853803908de019c1e48a8107d208f46594263811e42ac06e84ab08e211bc7c590a701ea427414d8092801b42ac857848f001a3e2c07981bf1e224134855808f01ba07f602c87ef0fd64a94008800300c906fe04790ab01ba12c2006d0ab215e123c04780dd019a01e4006900f00b606ac3ec87350fd6207c255846d08ea11c485390a9224a153c2bb84f109e63764856400d801a4132049c0fb2161003603c90ab215e123c04780cb037e13c40fe87c900220164000800d1e2203dc84e8263215211c4049845304ce09bc135861d20c237c484c426380b23c4421d876883fb023c85580dd0e261fac255847508e2429c8548769086a54b478841bfa15e068403c90ab091e023c06e81fd0fb250c43f5854f095611b423881be83fb023c02c8f110876247448f85030b55023e85580cd1c6e38e4211808f215a10ac2128f11214e03dc07983cb01f642747c5904d083242c42d184f105360fdc85782630342450c0fe850b00b6403a1fbd0ab011e42b42158f1101ee427421290a701f642c414d8491084603341e5841909e241342d180f31f1601e406e80c91b0e403c02d819d0492125c555847107e33f641c2c5e32151098e855808f215a1094853842b1e22012c1e580c7293a41342d180f70b56098c1e18385214907f6855848f00f20374124943108da11c42a781bfa24a42a2047c4232156033404780fb055217c4853850309fa0fc472f900f215e03dc07990a91de63e3c02d909d1f1641341fb871f0f92004454082950c3a1bfc84c408f884642ac06e80cd018e38dc71c90b1092217cc8578603214e31341e58dd9176617940fe85f509e2140c27c900f00b606ac0478f11037e427407a8f8b209a01e42cf84971fb2139402a94892186098c3a990a503020a9c284449783123474a0242638192032c063949d075106fe02d90af2162037406480cb018e0af40df8f8b00a2527482683a9078642949c28496837f42ac858829b057a42bc0d5805b092203740668e371c7201e491f8497103a429432e861d161642647c181bf1cda098c05c408fa156124406e80f701e642747c5904d053601e4997808e8c0717cc85790ab092203742138f1101ee03cc84e8f8b209a11d41fb859f28bd17ce85584910846037406680c9127655bc27e90a721521064213807f08de00ac78880f701e6398c826909d1f16403c1fb829b00b60674997408f80960fdc236847121520f34047840709ca3f621fbcdaf25424182047c3f7011e178483045ef885217a607d90a68bc706040c2903102124c1a27fc4fd055110064988f1087ef1024337846d11c63f621f8cf112156109c62690a686c31fac783428f91f64b3a12cc00704b22bda0cac2e103de47dc1268afb1ef6208c15e8349252655b41de40bf832a091c05f41a786121cc20b6c01720d246bc57f8167800e1cc205bc64d016e059c2f0827f0911059e36f80b7210a1704370869f0d361a4c34e846d0c9a099c27f83f707e248e4a9787170e5601740b682910cb64ab401e925b10861d2c3b281a702cd05b613d939d15121d9205bc69b08021b8436f85c10c9a099c2f1828f1d6a0d8405b8dab002e4ab439687430e2e05b42e9838311c219d40e68afd1d3a1bb430f82a100b61a1a2f1c64d0dc21b7c2f0914f0901174e28c87068b83184c90c45bfa6ce465a2dec7ff2495162614a8b208b0336443734575800e279a2afc70b231617da2aac03f06d62552284c0e7155513fe35585e30dc61a9a27bceaf142d08c608e823089eb139463e44c7803e350a262cc2b0ae912d668580810ae912162a7858a801300840158027005a1b7c370805f090a12d4395805d2516005c3a192ad074246cc934919d239201fc39783ab007e1cb496d9559039e18048cd826700120aec6858d470e9e48c4915849324650026133872d0eca092c2f086130efe1cfc05e820d00122ada25ac6e30b7d121691b806f019a46cc46c446bab62001c4ea445d88ba2edc01f91ab18b1117e1b380e888bb325422f845c86f30e441bc445f88be184c647446190b60794454445f88be07b4589445f88be30cc2308e1f1921117e22f8b1288c33254378860d1925117e003834d180511763788c9288b326dc2c4897e87b354ec2d243b982c64a521a9c00706950cb64f486f313bd0b6e53e839113f5098e353913d022a45ea111c0e700d1077614b822f259507560038353291504de0cb81930212545a062c44f00e102ee34f830c817308ec6d240a18efa1b3c05c80a10efa173436980c529ea525405d82db0ece22d205dc0b9018a1df41728f710142173478080bb0c1e219c20440c581421df400385cd026e03140b880570c02183c20440c5818a02e43be80070da60dd463a86ad1cb21a74398897b102601c209bc0c50c9202e435694c309d9031636980a107721df400385cd040205c41ba80b90d5a) (q (ReplayFast.packedGroup 6 0x1fd438c880b0a560dcc278810c82930004212842b214e3c4402a806e822f02e485690ab01ba10cc8538e6908763c44ac3871d0fea04541b990a92a2a44942f8846d2162124443141158b46413206ec433119d02e621b80b8818f490c78840b9a156037423680b90a66031a086c7692151037685584e5214e00dc267800114364cec78880392b0e1c4c38a92290f9a0f9c00a83c921521da4ab78a2509e2140c857856f0292403a01bc001084e00dc78840c789ca429c00084751f16013491b80ab1e224a0c2138c5a8173139485390ab099e000401b87691e2242a421380392b0e11bc1e492710e2902561378bf8812704e409a810d09cd023e8a09466807b3ebc159401181ca570c048400d800201aa002c4750bf9000e2218073000300047c580f31e2203d484e8003215e4134855808f001a4264002827f0172088c420871c801b016403e8588800b003406581df04b9000600190af209a42ac2cf848f011e037403c80c709561fb43f587f1250e1d7c0028d0f0122000401e8033002241847888745213a0afc04a400581263f648268005019206040c28400818f42ac23a80c7214d024e8558003215e41342cf848f011e037401d81890126429c063943b0121031e00290ab019a11b4238920721510016001800d0d4a15840028181001a03246d64005800a4132049c47528762522002c003215e0684855859f01ba070400190af2156023c42087628007003404790ab01ba000c8268263022e429c0bd8f1106b200e438987150e320944943875f012640c4002894929b607047c5859701ea163484e854f076205ac8528101035100160019455029a3e2c82680932062060c7ec804d001a042c08b90a702f6023c78883590e261f2400290ab018e153c49190a907a6527c09a4093822e429c047817b1e220d6438987c9000a003485580c9022a05e44838092829b045c853808f02f63c441ac87130f920014826800d215603240c2814d206242a408a81790a9e248a0bdc005209a003406480f31f1605ec0c28dad206105ee08b90a7215603cc7c58005001a000c826826312921c7c128817b15ea0e1ca2a900f1b7a40c20bdd0ab01e63e2c08b90a712921c943af80f7213a0034001904d04c6037454190a4800b00140bd80f3032505ee00290310302045c853800d00064134131808f215603747888359007224cc389871929b63e2c128875f01ea070484e859707621634852854f15ea05ac080900e800b060408b90a7001a000c82682630d321a9404790ab01ba032c71b80051e2201641ac8933254a3e2c07a80990136427459a923d213242a42468d24800b060408b90a7209a023c85580dd01ee03cc84e8f8b08ea252400287270e521c343fa8a9b2162131485283b102f5098e0cf819d214a06a657a900e822f000c08b414d83120e4a049c54f0661001600686990d4a032c71b826704d60532001c00d215613c400190a701263c44ac387130e321c74914875f0fea13f428790ad201e001419d90a5206206a408a826320990cc649190a884c7168c6e483730302241c85440938006429c278800d2156037406480f31f16413427e850f215a403c2d1819d092e3f6404987230e4a48ec3af833b0b0640c40c08dac812742ac4a48181030a4d048184003a156000c2488092829b2cd484c4003800613f485640038006053400680c700960f2ca4e91b2829b000c0068f1104c605348074263a156413400287490fea3c1a002d04d033a13c404790ab01ba2a944278311000a0e841d580c0829b0cc40888d2c80074134852814d1e2203dc1e18003087e42b2001c14d1e2203dc84e83b10532067c0018f8b2156168c03c887b1e7505360cf80031f1601e4278808f2156037402c803309fa42b42d180c1065e1c4c38c92290fb21d7c1c5881b1b9205348188181037f36dc8074003811e42ac06e80f301ea3c4484e904d0762067c27e90ad0182000c1b040c18b464d8c197400da15600341c28f8b0182429c0df82631c6e38e4248848d216242a4283850d08f64892131c263215a0d3c788904d2156168c69b83a7216203042f443a7800a000c0df84f1070a3e2c82680f5213a003414d93030a1e403a1b0c059204e0d820dfc0c1214e045e06681168183098c856834f1e220e147c5904d2156168c07a909d001a023c1ac87190e3a1d7c3fa870506e642c485483d3037e030495b83ab076242941d3935d0be2354a1c2c38520990fa671b8e390dcd0e161a78f110066098c856800d011e42ac2d1832f0e2a1c6438e92870ebe1fd440d903107e2429c1c2846d08e20fa21c2c08f2156037406488e3012212ac7ec848d07090fc61a78f1104c642b4019808f065e1c743fa8715250e42ac2d1800d019211d44a4837311c60fc21c9c5e31fb10d3e13190ad001a023c85580dd019203cc7c5904d0b4610448538475088206040c481851fb240c42f183932152153c246834f124511060798f8b21561044853847504c642b482685a3011e03744a487250e521d7c3fa84ab01822fa2208c00d019a38dc71c83cb086a1102200c39320610fde81883e9aa7a42a2131c00d019a38dc71c84fd086e1e44750400d84c6003214ac4370a0213e47ab4263a156027685780678b3e4132006d0ab215e123c006826321520f4c1f48f8b01e603d4788909d05360a540df90b12132) (ReplayFast.packedGroup 6 0x1600290ae8077000c0008c2b037244747c14015a46e3c42002c437001a13f449d849f08320f5400284ed02190016755860d00090046812858a800b13f42a54003801a3f648268003000a3e2a001c09d0022000c27e8003209a00440068fd9059644943b4923d0a9e10e48188ac51e21000e82690ab01de005485390af0342167c00181c1030236fc788842700d22172001c015214e1d7495295871e22000c0084015801a3f6400a803b1f150056008843d00a2000423d8b19079a38e42038da10fcd0046006804b1f1600540228067214e11ec21a801080cf02440258f8b002a011403a90af00ce40c4856800d1fb20004054847b09de42ac85384250b321354061852b0a5a13c4369810d017236d2061c00d1fb203fc40488cd154e02e60c1904c802b01d400a90ae80eb01d40258f8b013b11f41f44075801a3f6403a90a70936019c818804b1f1642b404e8021008a118c788854f08522b14826409d80ea429c0258f8b000202a4048c181209a00347ec90ad00ce40c407f819b084242aa03ac04b1f16000471b8b1928fa5432033c067215e15740d98075030247ea03ad0ab215a012c7c58067215e126c2ae924d214e00347ec84d5008201d4807904d0b46056a03ac067215e15740d74067a15642b42cc8075209a068407781c10ec61fd404890a700ce2172048c0ef0b3206840e087630fea109442e407580963e2c8558015215a1664247800d1fb206046df846d08f6429c212807509561fbc91d94e9037d01d685580ef2099012e0068fd9007700148264033801a3f64002c18900090056856800d1fb23c4401a870f215500461e692f32249001685580e5001a3f6401d8075215a0044853842509aa25240028723002a030a008c075215a42ac072800d1fb200ec00083cb006642a4238848d01220044394842308561fd478884af009615e42cc94b3215d00ce0338075215a42ac000904d0b4600cc6d48f1080eb42ac03a809d01ca00347ec803b087213f428190af201e037c07e8741250e23344a480910242429c23684cf00962bca04ec075215603940068fd90076022421c8769215211c424680910e3e1ca43e487f5095e02e449d809c8173165c21c8769215242ac85384831246153c2c590af0ad228a203ad0ab001a3f6401d8f111266429c0a480b908e242a403a84310ed105268558f111266429c072842300ce0f2c49d90a9118a42bc8a384710e461ca491d87f5095e165c06f833928cd037e0068fd909e2140c5f7900e80eb10f4278800d1fb2019cab78503215e403c0d5875b228a1c64498843f1e21019e211800100ce06a406f4067a15e108c1e6876900ea44942a790ab09e200347ec848f0292403c03388648293108c0068503029238ac025840680eb108c3b484f1000211b423d8f8b02f6403c03a814882f700347ec81ab0eb61d04943817a8353108cab780c7215906160768a82821b00040868da9215604341e584330ed242a40bc94671e2203ac2cb912f0fda4a1c0c28f8b00a24c3a0c2c00d1fb205ee471904c82f311b4238840700a23e2a0b5c00d1fb206dc0d9900f209a40c40c18582821b043485385972156000c788814d215210dc3b4414dab0e4a041b9411780fe12342379126821b00347ec90a7215642b421284d50b2e045c7889587021a1c743fa83732152183ca8a4117a14e42ac8568425001a3f6426a843b142d00de01c832e801b00342d6803681bf01d478840c7885642aa006c00d1c6e38e406f8437018e429c02a84e5079646c447a91b70216192c42b81fb0b723e72063d0ab086e00049218f11018e123c24690af2ade42a206fc037000200341c493e501be14ec29784e505e9037e000800d07124f9471c8ea90271031e00680370b2e045cac3928110c5003601b85970302031c7c5804d031a4134818819b01be429c85580ef03821d749529587001a3c4206fd52b006d031e01b80c72a56429a019c0df126200cc38c90af0ebe35820a4d0ab1e2210ac28190ac818f060400080c7126642aa05cc93101be34ea019c0ef006624c438a8719250e1d7c0489147103611b41fb40378172429c219803680d3068407787ef0fe207f4952875f126201a4aa592b71f160b04830927b213902e605c90ad215600040a490af0b32123c82692431e22561c222871d03021fd408b8862829341340a4900f036e127c28785928293052478880470019052685580b9215a168c07780370846561c38c871d0ebe1fd42c181810966045e000846d08ea0e247c541098c22354a05cc437006f413408b8109214e02e401b90aa8173052405c803f12d2259a05cc149017204e20a4c00126763c440a48109214e0604855814d12663e2a0a6c0011c7206341898ab08293045c05c854c822f42b405c87791f6e42b405c873c822b2fa4855410980aa02e471b8e3911ea0f2c203846d021240c408a91b10052042c083900f022e16e47ce94890d8e32242a141178796397c20e841b2966267c1b790a909e2036424590af067615443a0857d08aa09947c14115817201541e588f5022a0094011860724ad045608a80b900aa23d42ec805511ea0f2c2038e371c7252242fa841d0d920fba08ac0b900aa23d41e58114821302e402a88f5010604241e591b1022b0e5409d40b9a15602e485681170292286c85580b9022a42b2086d5870e3a))))) (q (q (q (ReplayFast.packedGroup 6 0x569c3718c79133601ac379874d0a7a2642156c6a90536019c136899303ca0bf43ce947d105247dc4cb42a7ab5a266c8c28999054e0a6c033826d1326260c17082af12fa003415682f70f3a20a43068e8113290abe354898312b607dc72c898f0c32223c0b182230cb10ab614d806704da264c0f7918513321bcc4c88983054e256c1a4893d0c3226340b78987132e498c469898a854f0a9ca7c9090854f09b44c982a713060a6c4be8997032a019a153c26d053602942af42a1932a18444c341a785ca001c6fd8365044a069ca79429d8c1a424214dc29b007e56b214dc619212109b60ac861304d90a4e2aa8066850714f429f8bbc82d705ac610898c82d705ac7a8899682d70a0c2d8846d13361aa430e8653081e05aa141c99b00ce1b0431e8649132e25f432985c684e31b7c37089970b7605aa137c6e10b7d092e34a824a84d703446134263800e144212cc25922fd068e0d1954084af009412b425180922e7a127c20b1f2d09361fc8e8a84971a3459c4249ab5e0f02122c6df0dc2002468a422387a20d5a0d2d36f221e249a071c1ef0b660b8412692cf214644243ce879700820e3c41e9293125609c4312862717ea038c0c38473054e12540d2926e83fb0b840f792cf0f3a1e5c41e929310f21baca3c41278c7a53cc1b29189044a10bc57583c5024e112414e41fb9b9a520c08d815f1ba9077e91b94770911070612292ce837f3fc436d9000836f0f840f692b9183d06be0f68aa083531b6c39841a18f3a20a454e94368337183c53a40818a7e020429d95828313001c16e81d481233f2416e40818dee14ec9924069a46e064a033c9cf00ce01a404089c680d341044e686a90b9a0242033c067137e273c4de90470102271c0d089c90336270403490d325a6328a040c15900e9019e4e78081137a06a4033408181021ab40ac9041139a024630680911391019e4dd89cf00ce27140ac89c7034241044e489cd0d7616c46518823031220bc59285eb136e084c4bf4091858e02420d4c61927890686820860d1399066e03a89c72082273430c89bb1946208c41786bb0b6214dc4bf86f51372461c3c689b68313135c4e74185aa0a0f020bdc645081d05660ac85a882f3280c37a8a4482d7266c4c4898f0aa6265a0b4c9e5089627720adcb9914f1056630386151d5616b20a6c6b702d10526519952912f1049662f8f2e82432dec3298b78822b0ff41fa861a81cb1b44072410d8d56198207fc12516862e4c0f48be2801b2a1c00640ef983a412a072c375067d0386ac98d4c81bf1af425b8928818f54240ac40c38de627a205fcb55235902e60038cf6806f001c01b40a9800e373ca3689cc813b48dc09b40919396271c2db89cf0ca61aec32386231062179a040c067138901d637989c480d318644dd40678de6273a028c613241d012e30686191cbe36e2022cfd51fc608cc773403b814a02fc733403786961162019c3d1050500162db86530009005630c803e802710cca33400d935a271c0f48992801741bc0dd4005849a0b8c1bc400180024132001c4a32969000685580331f1600348538001000a11b402880ab0016000c8548e39079605e46d08408800b00cc7c5800b000a016400a4005800a42ac2cf80ef000642a424981a100fe09240198f8b001a429c00290ab0b3e03bc00190a90926068407d90b105360a8484e909911f2060425794410381003600580331f160014855859f000642a40a6801480170014855859f01de000c8548493001a3f642118433214e01041e4846f029a12ac78887ef08721f3ca7290ac800b000c8548005091a42aa002c005215a004c858800b0bde3c44019804b1f15002e00990b1007642940cf8005215a42bc00190a900fe00347ec800100163c4401a80e7065e024438c8b170ebe0e7c0b585a32155002e0068fd9215e004c858800100764294033800b008a2c5c1cf81b32062060c07f819f000a42b48558033084201a47c5400b800a42b400190a9001a3f6402d800b201e42ac0198f8b006e429c26a846f00e9011685780132162128c01d90a5033e00148568003215201fc0068fd900024b7c38680331f160204022809d0302060c053903104ce06cc06d82af213a0ec4164409d833e000c854807f0fb21d6408a4013802600cc7c5409180b20242009c005215a004c063804b1e21004e01d90a5054e067c00190a900fe00347ec80131e22016401a80e7012347041974013802601a68538037886a48da009c03b214a0a9c0cf8005215a000c854807f001a3f6426a80371e22004c02d800b201e01a47c5804b00ea11bc8554075800642a41e4800d1fb201041f387cb0fa21f2412784510242153c0c08183249e40c2034c4731849004e00190a900fe0014856803b214a067c15380371e2200347ec801300963e2c07084732b164caa009c005215a00ec852801300cf03bc8554013800642a403f819f054e00dc78883c9001a3f6426a804124ca4cac6ee873b0f9e49dc3ac83e708da11cc7c580451b7e2d2c0c08267030a2a9c84e8013237e092c84c403780b210a407391c1006d00ee00290ad001a3f6485585a300763c4401a8d36807700cc7c58005215a42ac2d180ef215e012c00080811a1642c40dc80032152127c01d80db223a0a4c1569099213a1c143f98775103a429c32e83cb086a3172025c423246d) (q (ReplayFast.packedGroup 6 0x197c20d418b8d160dac35480290056376c08882c10d4e184c33b81e10b95047ea478154820f0ba41b591870012041c1ff868b02ba092436483490d52397c08f8089059e120c3f4411f80ce0a7496c879f0eae197ca59811f0316058c52c821313b9092636482e906d6461c3548c4d0796034c06680d7093e05a4345824902aa144c08f84bd0eda051416083bb19fe0a7413086a31d8a2ac2130c6cd12c109262648513022239749ba4169898e01545fd410782ba1b2400482e906d61aa40b494770e560f2c124810720450926a3b8edb1fc23f7c0e0c42b036105a60b4818f80e601c4066844e82d31f740d8415d85d20dac1a49187149a019c4ed86c3042605a415089db02ba294a0b4c2e9001225b41b580670236047451b841d28ce49620aec3910539012ea3b907709dd0026174836b230e05a4306800917a230340ae8cab0c321174309804a82bb183430c815c809706dc67140098c1a05a430c815d060e18648c382e928c2092430994290c1a00241b58e5f065a106ca598b8f0402036406680d700960984115818f051233b20c7c2e9049218341b58349230e0af40c781c117422f0c5eb8ba9139640445ac41c1880a0702183c60d0c3200248c388a28513148c14e8a6b14e606544d7424587020a220b4c6190bca0ba41b591870d52057418386132852101400482c7241a52cc20d8e5f065a36e406c80d7040208ac1d48245156219dc0d887dd04263c9c0b489d6838308040d8800d053a1f740e0824f085210ac844418f916647b40aa910b031d0cb654493ce80131b24174836b230e1aa4004865e860f0ba4183802100e2461c2f2802d0452009c22e815d06d63a8420f91b928ce169c06694f7279e1f74309873d01560804109824f1da6301a183c5e508390576354864727c253e420782e9230e00248a780170a4e0e8a083c10702ba5222180d20d0e990ba630c803f00ce0c1c36e86971f6e186417485ad09ce1cf217ad3dd08390ba617a816b060235448c385ad05d20cb217ac16b0c26461c4f082f506010c4e109834d00010c1e7db86191aa2519a116c41d083e00b411643019aa216b433942f59aa2461c109834d00021ef49bc83bc85d3084c1a681ed00024dbc84142d1820601242fb42cb89e21072164c3ad0de214848f842c19bc20ba411e82371f8d0afe0fc830685734a8483b8e2485672b5477c842920ad0abe3248200855b001c1d042a78d921abc18083cf27c24f5a150c2df0f450a76150829d13d61bd44fe429d82d6186415389f50c1a27dc4fe86f313e606c401f8067053a07b44f78e8124c620b44f887a1127a307c1b489d0853b0a744fa82a7854e184c4fd42a78dee05644f9429d853a0a864fd86f113f90a7603389fd0de61bd44f989eb164a18344e889f702d616c460f81ed11f9024e04984ee8507001c1b48730806f00dc141863d136216cc0d88647134a0f842e682f104022a1c2e8882b0ffe081c14e89a92852367420282b9210d0a764d281b109e241cc4d3853d163e18341ea841c850700dc1788a87050651844d4428385e2173410086a909e24c4c168403785e20a0c1a49283006d0a0e141853d0b590a0e35485cd05e20a0c72c829d014a3b5c28b8196853b17340d88a27080a483439f428382d606c40f685cd053a0a0c2028a2705e204e41508fef1f9e1b6c1e88ffb1dc610ac7fc42a1853a0bc489486f51abd0a0e0b581ed05060b847bd82a112d629045018277148a0ee451c42a183da0f8c2b2428393de258c1f18282853b0bc409c8649044605ac0f6898515621cc4345836912ee55cc7bd82e113a10a0e08e827183da0bf410c85bd0f3d06c60d88a210c7a1b7caca8ab1144509b637091cf292d06c651295b313da06c450e816b007e019c0f6846b163906c63098c7282d74244157816b0a2a09c436e8349054e09b44c981b116ca262c4c4829b00ce16c43058823105620b43ff87a11b26134c9d78981230e56b2138c2a704da264c0d88b6513160a6c03386b10d8e1b243658995131a26042d884b70b9d06c6848861904da264c30689950b620a9c4c489871946208c41781b1131a09c4558863d132e49b44cd41b184da0a9ca14416ba12205ac4c6899b0de651844c8416ba12209b44c982a7131205ac4c5877b0b620aba0b5c4f121221aa40b5811b054e09b44c9829d132a0a0c2d884e904e21a5c352861906bd05ae84882a702d6183430c82ac82d70a9c136899302d62d944c584dd0ffa20a414d80671c8a488a0b5c16b0362263446189910dee50844cc41b183620d24153829b00ce0a844cc83750d6e05c436a81e523a50a860d8834902d60a9c4c4829b04da0acc4c88e650a7a13bc4c782a107b200347ff844b130a265a159c26d132618644c387af055d06c60d882b3131906c60b588c313221e540d842b382d60a9c14e82b309e209b44c982ad0c360a0c7f942b3853602047f98619015105ae14d816b0152186414d816b01520a9c30682ad853602a41a4898904da264c4ca85b11a12262c3ca82830b5a2ef20b5d18513320a9c4c4829b055a04e414d826d132605ac157c60d13290a8614d806705fa23ec13689930bae3a041f082a0855b46144cc86a90536019c1368993055a25f44cd82c7130607f44cb42adab5a46144cc82a70536019c1368993055a0abc4c58b6524460b844c142af825e) (ReplayFast.packedGroup 6 0x62c13e8281048a0f02047c60d001213c400940118022023c2f084e6811f004434e85df1af50046174836b04020044273869d0f1d0046174836b0c02004402b857a80970ba41b5804b011e012474f8092811f012c174836b0022023c02b85e10c021864204408f8c320ba4047836b100e16b400484f10ad61d3c02586a90c26214427586a50c1a08d2025c2e906d6023c40385ad02d6002427891870756012c2b584ef2a12031c060861301c503068069095211a412478580e7033a00e421480c12125038e03381ed286d031e30c9076809716b4174836b06920f7430680e30c2e012c08d86a900ce0a7496c82c70341012e74f918705d2004402580c702d6038c1fd953300120dac04788070c1a185c2d6806701de1a8c0af84f10ad60f740858811026e04243ce882922da295c1bb8a58826f16b400491872616277a085c0670f36208408489e106ee278a084c067277e307c16a89ac81df25cc4b789750f6a2582071c60d001213c4a3340c7a6f24b9c30486111595012e74f808f01de038c8c382e9001213c406386a90bf2012a071ce9f05d20dac04788070b5a05ac00484f119da038c219856b03623c2c215909281df002427891870309038e1748e9f02d633b41b5808f0b5a00242789187062a038c4e281ed0c32519c3048a6081c714742cd85a300ce06c40f686110c2e29ac4f082132179023e00484f10b5a023c25f858a811f0ba41b5808f0022139c0718ea724a5038e00484f10b5a162a047c77720123194274404b84560364a094045a0ee04dc12487aa80230ba41b580670b5a0042019c1950539004630c80330022023c025816b001213c4174836b230e1cf402280e30c1a03bc7e9959d08ae084c116906481df07a45468fe9047a08bc77292051fc1038e00484f100961cf4ad782a0808b0ba41b58b5a8067184c01986190c1a0ba4004836b0c020b2a019c64f008a10ec01940458c9e07dc008808f00960024278858b001213c48c380450c12185c39e80e32a3a4de414540e382d60024278856b1c190116071816b001213c4174836b230e042407781ed05fe400c022873d16c6184424e8228821313c4907959d03da042493984570c221cf42b59094821313c425d8bf11571038e0b5800909e20ba41b58349230e038c07781ed05fe400c77380450e7a08f430893791fd503be00484f10ad63f52071d20f2b3a25dc0f69570818f1d3c3a684f30dd900460478e8f009603bc8c382e9001213c406394f9011e05ac1b583490022003414e82e1259e1e5c9498f95021212dc07189ad1ef626c2071c29d286e4b3c3cb92931f2a1e84170856d0216038c0fe8892821718345394109947a269c520887f01c5004610084f102163f4c7d5873d09e63f5424f810907aa0f4c008408f80960ba41b5813901de023c09e8137069200240b5811b02161c5c9f0413d8d524464052903b1dad04de09c811f820604da085c1e903da2b645688e7b170103be00484f102ba185c39e408f827244e46ed85c126ed012e174836b023e061c263804b090e014c64e404b85d2047c0c395490c3205ac004836b230e1aa40d8804b03da00344f0947d058206ba025c2e906d6131c00484f1230e21b402584c309c604f43b484828097012c38b800909e2139c077810b0d52023a0c3ce4b023e13a4261817d05d213bc1fe836b0d3a39e410083dd0012461c30c816b0692234c558847f051209845a48fd3205e3e240c38960851308040d882c1053a00342b28fd3205e3e240c38972823f047c27484ef032e11fc890411f8012047ca7c861902d60a2415781b105831474530957314c90abe30c804b05431d349f042898236047ca7c82e90c3205ac004836b0692461c13081af16920bf43ce882913c247dc4f24261927206c2124c10325c2327c0c941afa37a1a743a6906720ed062e8e894cf0781057695486170601047e954869d2ac504469d9868109b500260b5860d0011041e09a8b832911014616882008013186400482e906d6461c0ae81070236092402883d1023e04442f080570bee080208fc05102360ba41b5804f023e17843009372823f0ba41b5805107a2092408d9187022338bc22b84f72b3a084c3ee405183160b5408d942100a20924174811f06d6461c22b959d02821b24174810306921aa410986c30e560f041c191d50636132408887a90d4e20cc2d785ea80a30ba41b586c902360a2422b918700ce566c36182df04260d241e08383063a1e940d7805083170ba408d836b230e38ac130411f82361b24174836b230e1c2c15082e90316046cad78249230e22cc351870b0d920dac1a486a90582184c53f8717055e4dd41e7811e855f046c7178457151a483c6af8abf171e2a6454881fd153d062e385818a85430a24130ca8d00ce09843ce93bf2b35062e174836b06920abc14e818b02360b3c54682a100cd0b3e26484e885830444177811e855f046c36482e906d60d241448a8d00ce0a74150d4ab0f3a09864148260851312f47178c530a25098622b8fb300a109268c38248820f461c0838249845208ac01680d9083507862ef82ae831747541e041558bc2452a083c15d0d920024174836b230e05540c7810682ab4f7409c841b296612f4316410782ba1b24083850b230e0ba40aa818b00560cb20c5c2e923aa4c9a0aac68b06d61aa40c5815501ae))) (q (ReplayFast.packedGroup 6 0x4367098f948183221c37988948143028453a80c1007e458a060d01d0142436c53a40a186161b2c74980070c320ae43988d5d01420b9435780c109f620ea050ce930a06092a048c10d0da62b1c369818901221bc408a86f70142340a048c1150da6049c0488c74824f32f40f78e4f0dee0b844f941158da631d437881150a3e049c16e80070da61bdc5ef89f319c207bc0a6412785ba001c08a810d04ce173436994f306ca0894101934d004a1bc428f86f71592049c4f98d070a8e3f5a08ac2670b9a1acc9c1812f29e608941018025022904be37886b3000e1b4c65e81ef0bf61bdc42d89f301ba0b842948e4f0c1e340a086c6f70de20604121800704ce17343698b3f128e31d40868d07113220a442f812f022a0b249c48ce0825f1bdc3788b3f0302090c0868d07113220b43d08007138a52ac4f94115a9e60d94a89813e821b1bdc3788b3f03d61b4c63a89470302090c00382670b9a27cc0868d030d6a3ecc41688290f42217c96786d5138a53cc1b29513027e3ff2086c6f70da631d44f986f1167e07ac0c08243000e099c2e68fb90c1e091c01f89c5040215948518a2d07ba058c8ae940c81bb001c36a92130cf623f204fc39b162901a604f81910f1e027c06e8023097a0434272810d00d21cfc32c86e10dbe060428184fd229e1dac376858f03461d543a5820d1245043637086930dbe453c00b931524d20574289409f813e04c409480dd0046043408a82d726760db43ca81d51699045604f8129021a19240c68023051a3a5c356947d1af609bc00b409f822a027c015810d87320b5476e409f81ba12f42769421021a027c05e8408813f12f400f809f0cfe37d4468410d822a0b5425e8e07014a193c04180231f6a04346ef802f02ea46f436f9371002d0456a10818481df03bc56a8425056503be0778ef6821b4ce41484057805a190c2e480568217190c10281d700af096c0854045859a0f12011c4bd0cfe04bc0118045196a14c446783ed021a1b8423480170dc21b4402b8f69093e057202bc0570da2001c0a88187064e0c22086c0230d5a19fc097813d008a233c36884bd0c1e132a026c00704a21cc2022c04d004612f46fa8045237a1ab4022812f097a3aec09e9007021a10b425e86ad008a04f43688ef10045011602f86e1004619fc0038311097a13c420a8417229e53140228f6709da139c9b092bb0a0622bc1e892310dda1dac398874f0cb20c9424981010229011625e80231bea1b8c09e8409113a12f40118df5027a102433f86e1229e1a6c09786ad008a31ec0f8947702da0c14052821e808b12f40118df5027a1024a62867f0dc2453c02f8007062213c4a399361008a1c4428183d10dda1dac34587310e9e03f403f83250356124c08ad1690e564ab413f92db0e5e48ac94d4045897a19fc368800709d2144c0b48151008a061a011c0dd004604340038311097a045437184ed031606841488dab032906861888007031648dc0cad55d0e61062e371826707560b541458291264248dc39587170e5e077414b92ab2456486a0c2c8c318e90456026812f097a1ab48a0404d827a043430d40238c9219fc011801f009a2dba011cd7b022a0424011867f062213c438b873f0dda010c02d8185005a0f1c5b79299115e196492381010e821c040e581cd0e564c843964185800e1cc43708185031644dc00b832500064ab433c418b800e1cc437086d11b06453c00b92b5064a4ab439741858dda001c39886e1062213c42f2914f002e0c9495d872b255a19640e5872f052e211a011d245025e12f42728ab30796127ca5980230dc20574a624023897a1ab454785c30f82008a08ad245027a0434097867f0da2001c25e86ad02a2061402a8109030e0f3c2e181150811061e370914f0e62475400b4185897a140c273413d83b6001c34d90d11f76345c303813d0a5e3eec34d90d1025e19fc2788187002e0c94193831100e21d0c0c286ed0e564ab403f92bb0e5e19642e9922b052e040494d92b5091652d20c3c0b70dc219fc1e98468830b001c3988017064a1cac3a1806d0e5e0a5c19386ed00fe1b84188868b01fa174c915929b256a124c463874e827b3eec34d90d1016e1b8433f8007097a139c1f993e7002e04f409b8327082e2acc0aec5ad26c104f600b8007027a04de39891a100dd043633f853327d204dc1fe83f307f2043437087950c124f9c09ec017064e0e8a086c1370c9a4fa4299812f097a2a3c08685db248a093209bd4210a6612f480493e9026e04d4ad3813d014a40ea09ec4330c0904d60118134826f14cc749412f8d3e1e3a091cdf50409042e31a8c290c71042691b8de900dd041e17b89c481df2b5421582b2804710cc01140e3aa1e1bc40de40238056007401180290da2038c964866f17f62e0c356812b1c361324176914081c7007403884c902a20bb401586d1000e1aac0718c0502461cc4086832281c71aac00e81510056008c01486d101c616745fd914d020d038e00e84c905da00ac01180290da2038c5fd8aad1706337a071c36702b24d22063d2cf13e503062828e3081274c641e2408f9b2e366437340118c1a186400484f126260042025c64310a9004630c82e90db2002427885ad00221cf43a6836b230e1aa432f841c8023183435482c70022012c04784e709de04bc90e94f7230e0adc930869d1af6) (q (ReplayFast.packedGroup 6 0x1e453c85b300ce29f414e82e101be2c44528403180d200cc002934f081a29bc5198a4307ca046c9d3818100fe165c03c806700fa2304a04951702763df47688f85006207b40e3407d946601e452e815b0fca2112034c07914f229bc2d980331466065c0c8808902be01f40348a4307ca042452e815b0181042614e8a7d1622290c002806705c2294425b86bd1d22203a034c19102be065c0448033146601a40588a51073201e453c8a3314ba056c25d84771bee4452060c3e51c9a3ada03ec19102be01e453c8a6f006628cc00280671366175414e403380fe4e9c508807914f20014033807d018226cc0ac803314dd030616a821480fb0a7403e89b312f2030406dc15914dd030603c8a79000a05bc033407d80fa01fc00280670c9e030409c80db0dc2103c0ed810881b725e403f800500ce29740b180db03b61b9c084ca6f00f6364206dc88f1b150306327807d12f201fc26891bd19b6223c52e81631b161964051810880fb25e403f807914f20014033811b16aa07cc03e8a6f053a05bc4d9864f223646f466d825314ba0424578407f83ca001403380c1105a1e8403f40c182b229bc0f2807923ee29e2058c3dd07c21f7c511407f853a02a49674079ab060014033815914de01e403f816b01520a74967879d10520e3c04089b30cfe09dc1588a430b5a297430d85150dde2d545c340818c7a3ecc53a8fb90cc6091c45c407f82b229bc002806700f707b44cc407982b229bc519800500ce01e4003816b053a07b4967879d10524e2c53a860f17c206c203cc63d000a019c4f3807914ea46040b58371062501e64f38a3302b229bc00280670c1e05ac0db81b08077046c01d400594fa563c0028c4114e9001603f8a6f053a0a6c2f285b100f253cc4f382db000a1c2c16a81a5020608ec1da8651279d001603c94f313ce29f414e86af136600141638a7880f301fc537808100f601fc537808114660a6c0f28e8100f2290c1f2882b0ffe16c453e86bb053a3a3452e93cf09722114328884d023653d44f34081807e0a7453e86af0c8e3d8c52e861514de020403c870914860b1c35c84b914f2069c2d983af13ce1afc4139070810300fc7b18a5d12f2020465a80c113ce02c4a7940c1996a290c25c829d02c629f416d86f306f6299c2b3922e816300fc17283650da2058481f40819ec6297414e897902c629f43578a51217645b440b87bb24be279c1b294f32b4254bc635407f94fa056465f407d8102050a03dc03f053626cc51981eb1cfe29e4ac1807914863dfc41587ff28ba2944748915880f329f4ac186f518ee284203bc0770df201fc03b807b00fa01e400386f111e6232c37b894502b202c40f690a3121901e609e8077018201e203fc07900fe30bc058407f80f201dc378807705ba53cc0f2807f1cfe254a058c0b100ed030616e80b18de2253a03fd1f71caa37b203cc0770de2246203bc077018202c403f80c100ee22ec03c88d702b21834489888d021a50747d9407980fe01e409795a680ff01dc03f407980ee01e403fc9150dea255a03cc07700f201fa060c6f5112902c69c3891080ff4e1c48886f5128901e605889852b4e01fc03c807d0dc222bc0608d69024e35da060c8af298e1b840528721233a099400b80d9193502c603f807d016222bc9638e5b19fa16a2058c0770c3202c408a8ab10b5a14dc22f830f0bbe462c6ca40b195624f84058818d025a036c33b80c0825b232c37a88ba81b721f41618872818301fc03c807d1f363e4431482068163064c9f0811528ae04b405585ad0b52032406685370b2a18340ff4077818201dc00885410a7a00fc058809d01b601fc03e8985022a1b84457872d0e86049e9b8826e8163030403b80110a8200fc09380670022150401f8515016104be44788ae81631aa4058840f10d61fec4414127818201dc008853d1101036e06d811581622ac206dc07d115e4b1c3964077818204bc08a80db12a237b441f87bb024e01dc47241279bda20fc3c5810d11910456060812f1192036c4a88ded107e1e2c086864911c9043603c807d15c5036e31e810d11ca37ac03c807d0d5e1b9435686ab11e224d44a680db0f1224aa086c67f0c8624d406d87b900ef242c03b807b00f201f47ca837d06fe23c41c182e30d5e240420783651aba53d47fa83bd24f609e47b540db80ee22ac03d807f00f21d5c40a8dfd1bca23c4a78893e80ef049c09f895128fa1a3409888f1022a0e0c03b928305aa0d24332890b021a07ec08d826b1d86036a09fc13111e204f44a68ded107e1eec7ca890a827b05640604131824e0454060807f00f21abc63b870928fa24d44978951027a1f8c23b83e50b5225340dc81db028e465c45741278182049c4a888e5119204c447886af18ee24d409e8823030205644a685a903d63dfc0e1892e827b01ec03f880d106e37946f6893f02f62532098c0c1025e01e403e88ee824f232447294cb129a07ac09383c5069201ec03e8e7f11e2428c4854127a996253447281eb0dbe01e403e82bd04e61e144108fb3111a183c31e89251af6514c49a4115818201fc03c807d07820af408a88f10d5e31dc4648935264e239409389512996111c4a6892f03d60f9449b8272824f2324093812f82b22532093c07900fa07ac6f68e2104e5045648583c1057a01e403e8f950f6e0e3c993827511c9) (ReplayFast.packedGroup 6 0x37a020c01907964d7c172803f0d5e0104025815102264d143b486a71ca6005a025d477000e01a428588b70dbe061a020c019008217b4a3340418a060064012815102a62ecc34d83cb26be0b9401f86af01a603647298417227e3ab411380551d265574450402580320f2c9af82e50d5e007c012802900821a6c2e28e0503ae107472f841b18922b2c70080cd0046191c6584041805251dc1e5935f05ca1abc0038041009601a428581870d4d01a69a280d702ad012e1e5935f05ca00fc034841b08320884278834301be012a034c01f07964d7c172803f0932394c00b8347068208841b3841d000a2a3c668840a809700a4012801f07964d7c172841b083208847a4834308160d9c66880048083007c1e582e50082106c20c87d5261d010601280cd01ae12641ed88550c822b2a00cc6af00d20f5c01082e5004e00b41e98019002e133401583d50b86107c06b80cd01b2010412e804b04c9010603b806900561abc1eb802105ca009c01683d30032005c26683d50b86107c06b815701b2089c45080cd00e6122c8dc8d6b0d9600fc188861b02b202f431581f90a96348489a8177277a029c3ee863f0ab6119422d88df0546321200cc06907ae0f54010802b004e00b4172803f0d5e001c0388019026e13342e18e53083d006603b83d507a60f1c010802b004e00b417286af06520c941938d6b19d2041439f86ed0e5647bc9568b5f233a1964397872d2ab204040e78305256a1a2c68580410e0e48ac3a7801903063592034c03f017601a45af807280d3038c01f80bb1ca601a419282e50d5e01b414a841880db1dac036872f15124ad2071c0bb007e038c5af80730e961cfc212874c81c701dc0348a8901760c9c192836705ca00fc3578311021a032406b8199037201cc20d8419228603bc2d591310fba179427884bd09921de42328115060a038c31f8ced052e555c425812d1135038e3bc803f11d6359c08780e31d7e3b5c093824f02d5049e7a18f411e8a167c12040e39c7e038a08ac8eb025e18fc6b382571ee65572086c06901760c9c9af82e50d5e043408a91e90a2504560868115097a141c2788069151202ec1938325007e0d9c188955d07a21f7409386770b4a18fc3bc812e824f049c05d412f80ee0a5c23280ef2aae212c74c812d9e8612447a34127807e306a08ac5070b5601a41b384bd0ef20c1483b86a101760c9401f88eb0c56186c9828e0b19da078c0778e3f2b750436034803f06ce30542d58c7481774d7c17286af01761da420c841d002e035c2fc85ed1d9102ee9af82e50176140c27c8347022a105ca62810c822b1abc72f841b002e036419140bb80d20d9c01f80bb0212105c30d80bd02b203bc66881bc8213106ca62810881770f440399077019a02ec084841a821b0b9435785031af217fcabe410985ca1abc8a0850b0bf255f206fc5e506221b7c3b5826d298a01b439583270e5e1bb414b80df0cb2211c95a81c9039e339c39640df98224ad2034d35f01be48dc03980cd0836106407a806907a2085a034c2e50d5e38c4034833e81eb03348d088d881bf4d7c17286af000e1cc406f80f515120b9401f861b08360afc3228d8081eb4d7c17286af0c1a3a4c20e850309f218c206fd1410bda17e446a8cd7275206d42858156818709ec1e240bf81ea030c01f8619017e0d5400240c3817e0d5400280f5017e0d440618a0b06921834506861904264a340038c3f0e56283455f8d4f1341036e1f08aae818702fc1aa8613000902fe05f85750186001c0ac91a4818702fc2ba835d000e274c00380bf0aea0b744f040bf8c3203d405f803f04c503061ad80c2817f042406d8597017e030403340bf8212037c00380bf0de22e8a084c42301be00fc003831e81eb4cb4061806681b7036c06fc00713d1036e37980da817f0d6c05f40db800e277a061c0bf01820d3400380c281830d4c1a6800713be00441a68007069224f429e854113b627644ea8613076e278205fc34d0ae902c63798a5e815f297c2a080ad8de62952044c07d250501fe29e801080fb1b6c008407b8f2a14cc008836c80f30cac5b140698a160cda022c1ed051e4e2a019cb33000e305c1a68bd8800b560c03c800500fe00cc018804502b601a44d9814900f62d5409c80ad017e032c06680af01ea326c00f8fe71fa2097c1348fe480f705640028079006600c4022807d00d205240ad8a3300fe29e453781bb0b664e8c7c3956b016101a603c8033008a056c52e803112f201fc9d38a1100d2192403d407d88d200b401580210982168203dcd7b111e0a740b186591bce36fc234802d21e901a606d8a43006200140198a3312f201e453c806700f64ee2022c00500ce0564537807b02b229bc0028067006225e40198a3300f229e49dc82eb148500c60ac8033146629bc018804507c240745114045806201a408d8a6f274e28440198a3300f229e40028067112201f425f8fad02e602240af829d0baa26cc166804507820d245b4408980fa00c425f803300f248841e9856280fb01e453c8a6f006628cc0ad807d032602249d0407d80f200c45378a7902be01f495f881080fb01e4019815b14ba28cc53c91150aae12ec2b38f6514a100c6034811b14de00cc519807914f2290c1f280310112064c0af807d14ba21148bc8eb680fb29bc0198a3314860f9400280690236)))) (q (q (ReplayFast.packedGroup 6 0x45740ce81171a8a48f469183a902020c4460d83ab149d01e600586e5006a19e430780590a1e0d143994039886600d2016c0350846002c372867917ba183c21b84332b263a947398eb9007201e4713808f005a095438d8eb10e1a08740468e6080f3002c73980350c1e108c35586e50d5e08041b182670a4a391a03bc28b011500d60d8803500ee002c372867901f6563203bc0350362002c37286791a92109407d8d40806b00d403c8d4c806b016400586ab0d5a127c03b80791ce63a942029585079624242368d7d258600d404a8e2680f3016400586e509fa038203bc1b1084e016400586e50cf213fc75c40358bf200d2034c6ad0d5e04e202cc06900b2025c68f95930a063532034c059012e564c00586e50cf22f7403480f100ee109c07d809080ef01dc00586a90d5e06c421b84331ce63b047438ea5091e0dc403c8039064e391c74a81ad053208dc05340f18a063ae2048c5031d4901a6344868f1b8e129c0d880fb084e370a02cc00b01e22f7402c80972b261aac35486af0d1e01dc0878e731d0e169475c8ec11b9639f41b8832b091e516c74a8e470ac206b414c832105fe08dc0488068821f1aa435685a90a8d03c60789593086e3532078c00b0dca03861548678812f050400586e50cf21aac34486a90d1e025c25385dc812f002c37286790d561abc04b860109422d9a04bc00b0dca19e40b580970069023e005851a80cb002c5ee80f11a6900d601a80651a5608dc7044065847a37fa01ac00b1a6a38441198e32805b08f4a70400b806a086cad786ab0d5e0804087802d006a1da435586a90d5a1b94357861b04362484100806510ae1014005808b1ac5002e0058035036200b435586a90d5a2dcc5be8b7716f6489c5ba400b8d561abc13382010015019601a86ab0d52186c01686ad0dca019471187690bf256142408e431d4608cc2334065806a06c4213842b006a00b435486ad2b0a1524752400b80ca099c01a802d0d561aa435686af0b5a32240058e2680cb00d4354802d1f8100d635686af00ca047c032808f030201dc211802d057a1a2434886a90d5e044c1ba837107560eec0968def1a5638640cf812729b6082c01a834701c23642096c065005a023c35486af02260dd40c0807708461aac35486ad0d5e0014033816b001a05c40f681e90dde02947de8656822701dc35586a90d5e0014033816b1c2a07b4aa2408f8d5a1abcacc8c8280cb019435686af02721aa4179802d0d521ab468d80f724ce3a446d340658d5a1abc09c807708461aa437280050226165c701812d1b1a023c6cf80e7007201941ba871907560eec3af81c5033e366a096c6ad0d5e1e02089c6ad0d5200143578139005a151c107886081c31ab4357945b0d0900b601680778d5e1aac3548259000900b60968503025e01dc0708113025a054c01686ab0d521ab435784170826143c0d882d50b4e08048b787791c4e227c4588905049e391a097c12d005a1aa4356812f0826143cad785a70ef23532097c503025b044c0708077005a1a243488343077655f2089c0e104160af43548113024f00140b587710049044e03b86ab0d5e0b5400640e18d521abc1b886ab0d5e086c10086a901c103ae1198000805b00b435586a90876186a054c1bb1b2100b6016807784361aac3578201001a356a016c6a9000a086c01686a90d5e02a43558201022611b40938d2b1c12388c70a80590cea186c07583bb1c5a108c6f78e19054a01da093c21b0d561abc04d4077833e01da070ce150117026c0dd402da94e00b4155822b01c2022a087c00d1a55038629a800704360384012885b0f321aac357810e81c31aa4002408b8d561aa430d402d96460aac10d86ab0d121ab4357868f0456089c188801f005200b4093832b0a2652cc211813b01c200346f78db101163642093c0071ae50456967829c820f1e6437b81068227096418c410f8dee043657480c7818e2712084c0bf02d503be37a8a0681bb0374570408d856a443404640b7a50630bc077836900ce02dc00240ef985e184c1b840bd852e012a05bc159016e0794003802510b61e6496780bc816f19343558a2d016e1b9a071c619005d03765d88b9a81371bc407f40518de23112012d46501ba532404d928306ca00940ac800702e20b54028864911da4f3c993839d0736038c7ad80ef28f603e625a85a881df4f3c16a86491622472c066805726f9038e908827f199d009616a88ed28ba4c9c11180f90049026ea64815901ba001c37880df0a5e14d4017831901fe080448780e30b5215fc2c285870ec248b48b88b9d013612d2071c64703be1c5c09c8d5f0b01037e2d694c881bb1bdc3788a690592001c06f86f10daa1adc3a38c4117a603740f68b2a81bf0564aa240bd8dee27ca026c0070d3e013470b407780ee346205dc07716c1029e03b8bfc80db01dc380406980ee4a12025c0772465010603b91c4805f00640d840258b52342c5ce40198082009400c947707964d7c172803f0d5e012c034806d11d63ab40178055061901b600c83cb007e0b949af80250082029c0368108814f0f2c9af82e5007e029a034c3cb26be0b9401f8069014f4d1406c8e5325da0d1a034c3cb26be0b9401f806900db036472984172b6d01a61e5947700961abc5d98ca480974d7c172803f000e1b7c398826d068e394c20d841909e2) (q (ReplayFast.packedGroup 6 0x640b881e525fe036c9678c36807700ec023864f0dc201da01dc06500961df4012885b0f621ecc3cc8859062211b4023803300a200ec02e8045097616cc2da86f10df22b340b1916d1be64b5c2ac8571035a0a7c1cb84530afa1efa02ec05d0de21df4023802314a501763be802510b61e640258051259e07b43fc805d036200cc1698b5680a3014408d877d0096009442d929d03da1bc458140518efa009442d804b00ca209404681ed00d60144276911b008d02363be802510b6019441291f70de23152035c3dd206a2c02028c77d004a216c3fc805d036200cc169805080cb017402385cd0da60ac430d405d808e0174025877d004a216c3d9879900761bc437c808d008230c202ec06500961df4012885b00ba4a740f6918480bb0bc43c0404b8efa009442d8839104a011c369804b1b660b94032806b00ba0fac048809320ea53d463f409387d63b5a048c5b323ee079418690cb20e90176025877d008e009442d882500ba40d41ee806b143211348a7405d808e012c746804b0122011c035864f00ba431c24040918da63414035c6df012901762198db28097012c36f808d008d012e3be802510be011c32789cb09be3e02023c6f128ca0b74012885b0f32001c2e6804b16da011c07f92cf16b9011e023946500962e5c31e82dd004a216c41285cd29e608940f286370cc63a045ca404b808e519416e802510b620940258db329e6079474080910c1e344a025d46505ba011c003802510b617ec3c188250b9a03fc18c89cb1d02175c5f383dd287a33347dc4047a8ca0b74012885b104a17348fb81e529e6026a022c6b71d35010602286e305aa0a4408180450dc60b54145932104ce0eac397872b00ba0a5c95585d324564ad41d98040808b01143a286e10782040c23c4045a5061b8436f94970dc21b8c36f8267075611e41dd8aff0a4e174c04c80a504fe1cbc0828209256a48ac25a874f2246012c2498742806302dc0498031020639ac0cb85ad008e14ec8a9806b027616a41e083c501960d944244031806202741e08a490e5e026407c92b48063011405380310b521b84a0380170776059c66c4031812601dc142809f008a04240b88030813f150400840938126483408480df00fa0382049d20d007e042406f80e10132487413383ab06e20b541e080930a4e027c245809d0e0e1464397872b020a03b405e40e1878a1cc4143807681bf00fc2af40458e120112061c539002102c687990ed0aa240da01dd2cf25b2079401d4003800644ea057c00302a902b6001865e8153000c191403d800600f2053c00328f9018e00180628147000c71a409d8006396204bc003066502560018c6a8123000c163408f800654fa046c00322310206001948880ef000c373407580061a9a032d1cd11a6453ca26405980b20564a644059a8ca1bc416e8a70808b000ca3e864f1d1e44640528f5f0146531c1028b6e806701940408077007e297c03a8045010201dc01981b10162304c02c8ceb036e2cb203bc003006601dc0088515010200fc02281b10a6e14f44ee8067147205ac52382df0d8a41cc25b88010f424efc4d5947d14b649ac0464033945602040848077002200cc9f0920d0351011603b8613012200cc03b808100ca023c01781b127c201145ea8bc107c2328c41587ff012a2f248ad8293179d025604081b1005e01145ea809100ee00cc032808f27c22f04651882d0f420da40038b250f2a1e3c08687af179d011614e8a5700ee00cc0408065011e4f841b480070362011458d83e10aca079456b892701861c2a022c091000e0112048c03300ee0204032808f27c201dc02c8081005e001c0d8860d19e62f5c6258b2f195a07b45f0408fa41a0a0a045c41d0026460a040c61900ed01e6300810a80d300bc074403380660192024c3e3036100e60f6816a806701dc03c80331bae06c4008853d0a2a001c034861300ce295c14e8a39029625ba019c049011e022c040803919ea4f7c0458ac3198e047460b82df00662e240f782fb04621e741f1882903623a040cd403381162b0c08e8c1700d2192416a80332a021e743cf88290ffe04446578667173a22fc67c408180720124047808b182e33d40408cf5166619fcab98cf88103022c60b8069171207bc0198b3327561e74414838f03de22640408cf8809300e40458048811f01a4045803917b1022e0348067002201e429b8a47002201e40458515011e25bc4ee82df0c26136452b81ef006d023e00880790a7a28e2046c61314ad022e057801080f302b452f406980ee1864034407780720012034c03f00cb03bc52f400b805e03a47b3800b1185016601c8613009305649ef40398de2297a005c2a708bd000e00186ab0dca1abc0058049040237140e98cc48017016400184432b2600e4001800b0d561aa437286af1c4e06ec081829080b300e4001800b0d561aa435686e50d5e0f4491b809d05222d5403480a8807300e400186e507a2077c516403981be110c0014035947643144e2402d884a06c2001c03500161aac35486e50d5e00b43078679000605fc8fa80771a55000e0168035086e35346a4800b0d221aa435686af1a4e16b42d18003078234f469c80e518cd000e0168035086e35346a48d270b4616b40058d351a5e0a5c02e80650dca19e430780391a82108c02c82bb0372000c03c93651a3e) (ReplayFast.packedGroup 6 0x1b6c0028019002200bc2788015002e252a00ac02f09e200540848019007e04e402a804f008b063c76f80131fde024c7f8402f803200bc51b80050186011a017c0050c3200140b58019005e00440288545002e01143098a4a80a30014023c16b002a006401f80110a6e011c3d68034808f00140088015021200fc00c81390a2a06fc002803f002a006409c8109002201540c78edf1b321b240498fef09f231340a280d91f9602a40754045817e0124138403f800a013c01f804727c100fe00286130032013c2028015006205ac084803f20fe4a0c006403f800a0054084860d0c260f4410090df1e620b5486b402f802a019a00cc0050022006429f800900aa519a011c12116fd006600280110032001401f80450c1a004436d802f0a7e01fc0048109090a1da420f841d01ae00aca9b8022807f0014008853f0012183401f82f5005f0014008853f005e2ac436d804782124834398402f800a004436d942a80170014071800b005e005437980bf047d002e01780bf002a002c583800b2b71005600a8004805f001430c80050c1a00cc007805d1e5e011c007803300ba3cbc0288009005e08ac0a2806480a3519c023c07d21cd00be002802f0c3200ce01f83a0805f0014007804f00ba05ac01780010556018c306936e805f05ac02e800f04160144023800501b2035406886130c1a1ba4889841a801f001400a800501c602ca005c00b006600bc059400b806600bc1d08005005e01d449e807723ce1d14005804f00f614f40848f2f02d6020c181800f012605148734083800a1b5c79780af047201f604990e880f7001436e86c702123cbc875809128ce439a017c0051d261504017407780ea05ac00280bf0c1a4dbc00080510c320f4203ac0050c320014306802f007e02cc01f805d005e0e8461f8065808e05aa031c0bf1e5e41f411e90d480bb4a340029237005e00fc1d0806907a2483483b807100e60464ad786c9003a032c0648177061a1a94031808f01663dbc453895c80af00143068fb7083d01563068004809f18640024027957601e2011c04f0162024c19a40198db64c6c1e2400b8e62017400c8007058a1952004c005004601ec30c80090a66008c3649421097a4fa41e58057121100269f4853300461b24a108417097a104c0958133004e00241d0955515f2020c04380cf1a96144c032800b1279009e299860900aa009c7178c4d08060fcc2f080d32921009e02a860902ca185c36485330012008c25e81330256026c442807505ce25c4013925680af035c8f68f7680ab14cc0048c6d0047008c020c6130009008e011802f0a623a4c0024023a8e60014299800918e200149f48077008216bc2d9808d004601544e5402380821a0c03b811b000e001401185af05f21e7441485b327d20f7402b805580aa021404380fb0c75015e25685d6808300149f483dd0a66002403b811b0046001c03e805725820104569407d800a14cc004807d1759015609480550046313c18b83ed285101f6002853300fa1864302407d800a14cc9f48b370012191c2d28c1b15621614aaa4077a8420012027c09d21ed00ce03b803e8063013c1ef401780ee02240ac8017014200c404a803f02120bcc907800d0402101403e804f20fd00c603b8033002e028401f82f30062004429b8073016a16a203bc09f000900c601f82f32b96004436d805c802f046c2d48017078a45f40024017832206cc018921d032e0b648b7849b00ee465c00b801d077649a405580071432380c09b40778cee01da050c07f0009027687e85512071026e36f8207077d026637a8a768127109c0d8406180c206c2048c429036100ce3708032809b1a4c026408981120012046c055026901e605f878680d703cc07a400989e20022032c59323fa164202ec0bf0e61016602d80ba807b4ddc01e405781820862029c0bf0769014605f81248037076400d404f8b9a2852025c0bf1b75011e05f8c5680831bd456f403b8df644a2012c4a9036100661568730800b0014023803b00b2009442d8799003202e470e81e50081011e6688018805300a400e802b0421010637b80c68077056400cd5450032001c3be4019808e192401d869d1af6006201dc77d00820064012885b104a36cc025803b145a07942eb83dd11fe4e0a020c03b145a012c012885b104a010400c803b008e173436981e526ee175c1ee83e1036223fc02b805d00a2081402793d100a60dd40be887680bb23fc0118b4502460dd403c849d03a21f6c5a0833c80af0104012885b104a175c1ee801907c206c447f91f7159e012e012885b104a00ec0b88019009600ec00c81710082009442d882503ca175c1ee83e1036223fc2e88683020d014600f802900ae07c458440459c7600ca020c6f9003200ec0238045123601043c74045848600ec516802510b6209400c80470df2246c1cc804b008a1bc461e40458066090c012885b0f6200640238023007601145e28bbf0ae62a4a025c1e50b9a0d946208e810141011601d8243145a118401240198efa00643698c63004a216c412804503ca006476c86f90076246a022c03b1459006601d8171004a216c3cc81e50032011437893f6808b011c16a80448033079402382d500320116aa694f4803300ec012885b003206c497f83e50f3220943078e8118764b3c5e14019804a216c3cc803b0846))) (q (q (ReplayFast.packedGroup 5 0x4c04a8009000e002c21f84f5080a2e2c76f8f03003e0034747920e8007004c00d809500be05ac030800301260104005801300ce02542788023000e140c27e802b1212014420d901321e63fbc1e38601035603f483f81e700b100ae01180d9006e029a00dc04f0035007e01c80668037006c06c841e8037004c2a2801b0046007c0538037083d007e00f802b0839007e5d58156803b008c03980710196032400f801d044e055c044833c8037008c003869d0e6201ac00d40258dea01a2011c055004600b401280350de601f201ac023005a1bec012c035010205ac4ef8109004a298a01ac16b13be002c0338a7706261ef49bc936f0142018a012c213071a0094000402d80264544010804f24ce033420d40258f7a4de49b78062804701540848013006a002c01180251abe019c37a80a4804b002c0098035004604e40128fed013e026c5f540258016004c01a80230272027c04d802502120112012cd5f2b3a0e3405280668047004c04d920d0026026c00581090e62027c04880ad182a16a2009c109009e02742d680230006004c016803d011e015c93480a880273a7c02a80130005008e011808d0079008e02780250552008a012c04f0006004c07b8f6d00dd008e01e808f0046012c0b54023a1fe013c020800b246e000c33c86490c8e07847d2908315d2009431e8022809729b49b7804a8027004c055802d03823cc2055d0f101263cda054c4a1093e43cc7c9859914d1004600880dc809b004402640378022394a002c0370009029e5dd8004814b004489440a1802202ca04fc93d000902767db80048137150400240958a720012048c6d70009023e3658004811b1b1c002408b8022280a044c0110749021e0088a00810b0044505408380222592040c011141101fe0088a0e80fb0044509407b80222b8203bc011175d01d60088a0c80d300444e9406580220db2023c6db000900f636e8004807700444d040358a7a0012018c011174d00660088018800704240028619000a00c400180351e6a3edc0fa4035800a00c400190fb012243bc7db9466806300146a88003800a000c30694b8800700f400880031fe2002c01880350076019a01ec18100621514278905500063fc42528f3501ce140c80a819d280a48ec3ae8bec806301540184003800a3a1400586d7008e43bc01e80551cbe184c001403d800a05ac00590770dae3a1427080310c1217e401e90808063001400487690a7a3aac55a90fc800700c424184810c82000ca044051883e106c004934e808f13d438880050dae1764040403f80d2002a017c0090115006637a947e802f00440bc401581c60012008c0050022) (ReplayFast.packedGroup 4 0x26d2000c0010009000e02a800700060262003c05500ea000e0018007008229c2003c6f500820214001c003000e019c0b5807d192e0a72003c00900ce05ac0f680070dea1e749e6803a80130034004811b1d1e019c0b581ed000e1bd43ce8d8f010d00360338009023a1bd4041400980ce05ac9c5806702d607b441687a10019000e0018016800b16c40294003809e000c02a802e80030004012804f000a00242f28b8e800b013c133801500ce010437a86f3010a001404040098ca61bd403f40018dea00040278041007e05ac18880a10012022c042829d0092009a000c6f50002010403b83110d76179403d8011003200c403c87a9106635d2000c2f106220002006c10905f9002e00a8032800301940004007821204540334003808e000601180070002027c009809b00aa0074398841f083a1f1400580970005002e01180070002027c009809b00aa0074398802b083d000e011808f0002027c06b803701460cf2000c0550006004c00d809509e2008c0038041001a140c27e801f00520004066802b00e61cc2000c023000e0c440058051083600841e380711e623ba479c8edf0086016c0d580fd029e1d0403681cb039a00048fa8f1e8053008c003804d1e0600ac062401f8046002c0f28601009a00ac20d400d8036008c01480410006)) (q (ReplayFast.packedGroup 1 0x540208055000e05ac0428075053a01f40008068800f003c001400580aa02640b58003002a028402086f514e2000c005805d002a19544f487731a9e) (ReplayFast.packedGroup 0 0x2780050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43097 : (runProg 6 (evenMask 217) (s43097,get4 s43097 0) p43097).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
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
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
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
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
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
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  intro h12 h64 h76 h80 h84 h93 h94 h99 h104 h110 h116 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u35 := (R u99 Z1765 99)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s43097 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3715,(R Z7163 u104 104),(R u1 Z3 1)⟩,⟨(R Z912 u84 84),(R (R Z4827 u12 12) u76 76),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1757,(R Z5442 u127 127),Z1757,Z1757⟩,⟨(R u99 Z2656 99),(R Z6328 u80 80),(R u99 Z2656 99),(R u99 Z2656 99)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4011 u12 12) u76 76),(R Z7526 u104 104),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1112,(R Z4905 u84 84),Z1112,Z1112⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z5649 u127 127),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u57 Z2945 57),Z6548,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4363,Z7772,(R u1 Z398 1)⟩,⟨Z1317,(R (R Z5111 u84 84) u93 93),Z1317,Z1317⟩,⟨(R u99 Z2223 99),(R Z5842 u127 127),(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z3319,Z6795,Z3319,Z3319⟩⟩,⟨⟨Z652,(R (R (R Z4753 u12 12) u76 76) u84 84),Z652,Z652⟩,⟨(R Z1473 u61 61),Z5271,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2429,Z6092,Z2429,Z2429⟩,⟨Z3527,Z6947,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3763,(R Z7295 u80 80),(R u65 Z23 65)⟩,⟨Z958,(R (R Z4845 u12 12) u76 76),Z958,Z958⟩,⟨(R u99 (R Z1817 u67 67) 99),(R Z5502 u127 127),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨Z2738,Z6380,Z2738,Z2738⟩⟩,⟨⟨Z291,(R Z4068 u93 93),Z7584,Z291⟩,⟨(R u7 Z1145 7),(R Z4965 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z5692 u127 127),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u121 Z2961 121),Z6608,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z462 u12 12),Z4487,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1369,(R (R Z5147 u84 84) u127 127),Z1369,Z1369⟩,⟨Z2250,Z5964,Z2250,Z2250⟩,⟨Z3373,Z6823,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4771 u12 12) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1601 u93 93) u127 127),Z5322,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u64 Z2464 64),Z6148,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3570,Z6995,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3822,(R Z7399 u80 80),(R u1 Z44 1)⟩,⟨Z987,(R (R Z4864 u12 12) u76 76),Z987,Z987⟩,⟨(R u116 Z1860 116),(R Z5543 u93 93),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u126 Z2806 126),Z6428,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4167 u84 84),Z7633,(R u7 Z315 7)⟩,⟨Z1187,Z5032,Z1187,Z1187⟩,⟨(R u121 Z2117 121),Z5756,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3032 57),Z6690,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z493,Z4651,Z493,Z493⟩,⟨Z1390,(R Z5181 u84 84),Z1390,Z1390⟩,⟨Z2285,Z5998,Z2285,Z2285⟩,⟨Z3424,Z6859,Z3424,Z3424⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4790 u12 12) u76 76),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z5365,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u121 Z2544 121),Z6200,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3609,(R Z7072 u80 80),Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z157,Z3864,Z7491,Z157⟩,⟨(R Z1073 u93 93),(R (R Z4883 u12 12) u76 76),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z1914,Z5610,Z1914,Z1914⟩,⟨(R Z2850 u56 56),Z6478,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 Z336 7),Z4231,(R Z7707 u104 104),(R u7 Z336 7)⟩,⟨(R u57 Z1242 57),(R Z5075 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2166,(R Z5801 u127 127),Z2166,Z2166⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6739,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z606,(R (R Z4736 u12 12) u76 76),Z606,Z606⟩,⟨(R Z1417 u12 12),Z5209,(R Z1417 u12 12),(R Z1417 u12 12)⟩,⟨(R Z2344 u110 110),(R Z6044 u80 80),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3473,Z6897,Z3473,Z3473⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4807 u12 12) u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1724,(R Z5402 u127 127),Z1724,Z1724⟩,⟨(R u116 Z2602 116),Z6254,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3670,Z7103,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3726,(R Z7193 u80 80),(R u1 Z7 1)⟩,⟨(R Z916 u84 84),(R (R Z4831 u12 12) u76 76),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1761,(R Z5463 u127 127),Z1761,Z1761⟩,⟨(R u116 Z2694 116),Z6350,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z247,(R (R Z4024 u12 12) u76 76),(R Z7541 u104 104),Z247⟩,⟨(R Z1123 u94 94),Z4921,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z1976 u104 104) u110 110),Z5665,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u121 Z2949 121),Z6558,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4405 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1337 u94 94),(R Z5121 u84 84),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2228,(R Z5852 u127 127),Z2228,Z2228⟩,⟨Z3323,Z6802,Z3323,Z3323⟩⟩,⟨⟨Z663,(R (R (R Z4757 u12 12) u76 76) u84 84),Z663,Z663⟩,⟨Z1557,Z5290,Z1557,Z1557⟩,⟨Z2440,Z6106,Z2440,Z2440⟩,⟨Z3533,Z6955,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3780,Z7308,(R u65 Z31 65)⟩,⟨(R (R Z967 u67 67) u84 84),(R (R Z4850 u12 12) u76 76),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1833,(R Z5514 u93 93),Z1833,Z1833⟩,⟨Z2755,Z6390,Z2755,Z2755⟩⟩,⟨⟨Z295,Z4108,Z7591,Z295⟩,⟨(R u71 Z1158 71),(R (R Z4978 u93 93) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2041,(R Z5716 u127 127),Z2041,Z2041⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6626,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z473,Z4532,Z473,Z473⟩,⟨Z1374,(R Z5160 u84 84),Z1374,Z1374⟩,⟨Z2259,(R Z5972 u80 80),Z2259,Z2259⟩,⟨Z3380,(R Z6834 u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4775 u12 12) u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5335 u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128),Z6160,(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128),(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128)⟩,⟨Z3577,Z7024,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3830,(R Z7408 u80 80),(R u65 Z64 65)⟩,⟨Z1025,(R (R Z4869 u12 12) u76 76),Z1025,Z1025⟩,⟨Z1877,(R Z5559 u93 93),Z1877,Z1877⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6438,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4183 u84 84),(R Z7647 u104 104),(R u71 Z320 71)⟩,⟨(R Z1206 u56 56),(R Z5041 u127 127),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u121 Z2125 121),(R Z5767 u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3047 121),Z6713,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z515 u12 12),Z4679,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1394,Z5193,Z1394,Z1394⟩,⟨(R Z2292 u76 76),(R Z6010 u104 104),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3430,Z6884,Z3430,Z3430⟩⟩,⟨⟨Z811,(R (R Z4794 u12 12) u76 76),Z811,Z811⟩,⟨(R u1 Z1666 1),Z5374,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2551 121),(R Z6216 u104 104),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3620,Z7084,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3881,Z7503,(R Z166 u12 12)⟩,⟨Z1077,(R (R (R Z4888 u12 12) u76 76) u127 127),Z1077,Z1077⟩,⟨Z1922,Z5623,Z1922,Z1922⟩,⟨(R u120 Z2857 120),Z6492,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 Z340 7),Z4284,(R Z7736 u104 104),(R u7 Z340 7)⟩,⟨(R u121 Z1271 121),(R Z5081 u84 84),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2185 u110 110),(R Z5816 u127 127),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u64 Z3219 64),Z6754,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z620,(R (R Z4740 u12 12) u76 76),Z620,Z620⟩,⟨Z1427,(R Z5227 u93 93),Z1427,Z1427⟩,⟨Z2402,Z6056,Z2402,Z2402⟩,⟨Z3501,Z6919,Z3501,Z3501⟩⟩,⟨⟨Z875,(R (R (R Z4812 u12 12) u76 76) u127 127),Z875,Z875⟩,⟨Z1735,Z5413,Z1735,Z1735⟩,⟨(R Z2635 u52 52),(R Z6276 u104 104),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3679,Z7124,Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3737,Z7232,(R u1 Z13 1)⟩,⟨Z924,(R (R Z4836 u12 12) u76 76),Z924,Z924⟩,⟨(R u99 Z1796 99),(R Z5480 u127 127),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u116 Z2700 116),Z6358,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨Z269,(R (R Z4044 u12 12) u76 76),(R Z7557 u104 104),Z269⟩,⟨(R Z1128 u94 94),Z4937,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1987 7),Z5675,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2953 121),Z6580,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4443,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1341,(R Z5128 u84 84),Z1341,Z1341⟩,⟨(R u99 Z2235 99),Z5864,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3339,Z6808,Z3339,Z3339⟩⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z4761 u12 12) u76 76) u84 84),(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨Z1566,Z5301,Z1566,Z1566⟩,⟨(R Z2451 u127 127),Z6114,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3547,Z6971,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z35,Z3786,Z7322,Z35⟩,⟨Z972,(R (R Z4855 u12 12) u76 76),Z972,Z972⟩,⟨(R u99 Z1846 99),(R (R Z5520 u93 93) u127 127),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2764,Z6404,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z302 7),(R Z4124 u84 84),Z7596,(R u7 Z302 7)⟩,⟨(R u71 Z1167 71),Z5004,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2055 u56 56),(R Z5731 u127 127),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3018,Z6658,Z3018,Z3018⟩⟩,⟨⟨Z485,Z4563,Z485,Z485⟩,⟨Z1379,(R Z5168 u84 84),Z1379,Z1379⟩,⟨Z2270,Z5980,Z2270,Z2270⟩,⟨Z3386,Z6840,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4780 u12 12) u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1614,Z5347,Z1614,Z1614⟩,⟨(R u57 Z2509 57),Z6178,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3589,Z7055,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3839,(R (R Z7418 u80 80) u104 104),(R u65 Z68 65)⟩,⟨Z1044,(R (R Z4874 u12 12) u76 76),Z1044,Z1044⟩,⟨Z1893,(R (R Z5571 u93 93) u127 127),Z1893,Z1893⟩,⟨Z2825,Z6454,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z325 71),Z4192,(R Z7673 u104 104),(R u71 Z325 71)⟩,⟨(R u120 Z1217 120),(R (R Z5059 u84 84) u93 93),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2138,(R Z5778 u127 127),Z2138,Z2138⟩,⟨(R u121 Z3060 121),Z6723,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z535,Z4715,Z535,Z535⟩,⟨Z1399,Z5198,Z1399,Z1399⟩,⟨Z2310,Z6020,Z2310,Z2310⟩,⟨Z3446,Z6888,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4799 u12 12) u76 76) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1695 65),Z5385,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6232,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3637,Z7089,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z3980 u12 12) u76 76) u84 84),Z7508,(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R (R Z4893 u12 12) u76 76) u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1928,Z5632,Z1928,Z1928⟩,⟨(R Z2877 u127 127),(R Z6516 u104 104),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u7 Z344 7),Z4307,Z7744,(R u7 Z344 7)⟩,⟨Z1288,(R Z5091 u84 84),Z1288,Z1288⟩,⟨Z2189,(R Z5822 u127 127),Z2189,Z2189⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z6779 u80 80),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z626,(R (R Z4744 u12 12) u76 76),Z626,Z626⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5246 u127 127),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2412,Z6068,Z2412,Z2412⟩,⟨Z3512,Z6928,Z3512,Z3512⟩⟩,⟨⟨Z895,(R (R (R Z4817 u12 12) u76 76) u93 93),Z895,Z895⟩,⟨Z1744,(R Z5423 u93 93),Z1744,Z1744⟩,⟨(R u116 (R u99 Z2645 99) 116),(R Z6296 u80 80),(R u116 (R u99 Z2645 99) 116),(R u116 (R u99 Z2645 99) 116)⟩,⟨Z3692,(R Z7132 u104 104),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3750,(R Z7283 u104 104),(R u1 Z18 1)⟩,⟨Z940,(R (R Z4840 u12 12) u76 76),Z940,Z940⟩,⟨(R u99 (R Z1813 u67 67) 99),(R Z5487 u127 127),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6366,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩⟩,⟨⟨Z287,(R Z4052 u84 84),Z7568,Z287⟩,⟨(R u7 Z1137 7),(R Z4952 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z5685,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u121 Z2957 121),Z6592,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z436,(R Z4467 u127 127),Z436,Z436⟩,⟨Z1358,(R Z5138 u84 84),Z1358,Z1358⟩,⟨Z2244,Z5956,Z2244,Z2244⟩,⟨Z3355,Z6814,Z3355,Z3355⟩⟩,⟨⟨Z705,(R (R (R Z4766 u12 12) u76 76) u84 84),Z705,Z705⟩,⟨Z1579,(R Z5312 u127 127),Z1579,Z1579⟩,⟨Z2459,Z6132,Z2459,Z2459⟩,⟨Z3564,Z6983,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3803,(R Z7357 u104 104),(R u1 Z39 1)⟩,⟨Z978,(R (R Z4860 u12 12) u76 76),Z978,Z978⟩,⟨(R u99 Z1853 99),(R Z5534 u93 93),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2770,Z6412,Z2770,Z2770⟩⟩,⟨⟨(R u7 Z308 7),(R Z4132 u84 84),Z7608,(R u7 Z308 7)⟩,⟨(R u71 Z1174 71),Z5012,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2089 57),(R Z5746 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3022 57),(R Z6674 u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z489 u76 76),Z4628,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1386,(R Z5173 u84 84),Z1386,Z1386⟩,⟨Z2276,Z5990,Z2276,Z2276⟩,⟨Z3413,Z6845,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4786 u12 12) u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u64 Z1626 64),Z5355,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u121 Z2535 121),Z6188,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3595,Z7064,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3858,(R Z7464 u80 80),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1053,(R (R Z4878 u12 12) u76 76),Z1053,Z1053⟩,⟨Z1898,Z5589,Z1898,Z1898⟩,⟨Z2840,Z6464,Z2840,Z2840⟩⟩,⟨⟨(R u71 Z332 71),Z4211,Z7691,(R u71 Z332 71)⟩,⟨(R u120 Z1228 120),(R Z5066 u84 84),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5790,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u116 Z3106 116),Z6734,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R Z4732 u127 127),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1407,Z5203,Z1407,Z1407⟩,⟨(R (R Z2320 u46 46) u61 61),Z6036,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3469,Z6892,Z3469,Z3469⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4803 u12 12) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1703 65),Z5395,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2589 116),Z6240,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3661,Z7097,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z3996 u12 12) u76 76) u93 93),Z7516,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1103,(R (R Z4899 u12 12) u76 76),Z1103,Z1103⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5642 u127 127),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),Z6534,(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z4319,Z7758,(R (R Z386 u80 80) u104 104)⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5101 u84 84) u127 127),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u99 Z2217 99),Z5833,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R u64 (R u62 Z3277 62) 64),(R (R Z6788 u80 80) u104 104),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z647,(R (R Z4749 u12 12) u76 76),Z647,Z647⟩,⟨(R (R Z1469 u30 30) u61 61),Z5263,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2425,(R Z6082 u104 104),Z2425,Z2425⟩,⟨Z3521,(R Z6936 u80 80),Z3521,Z3521⟩⟩,⟨⟨Z908,(R (R (R Z4822 u12 12) u76 76) u93 93),Z908,Z908⟩,⟨Z1752,Z5435,Z1752,Z1752⟩,⟨(R u116 (R u99 Z2649 99) 116),(R Z6310 u80 80),(R u116 (R u99 Z2649 99) 116),(R u116 (R u99 Z2649 99) 116)⟩,⟨Z3708,(R Z7147 u104 104),Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3716,Z7167,(R u1 Z4 1)⟩,⟨(R Z913 u84 84),(R (R Z4828 u12 12) u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1758,Z5445,Z1758,Z1758⟩,⟨(R u99 Z2658 99),(R (R Z6332 u80 80) u104 104),(R u99 Z2658 99),(R u99 Z2658 99)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4019 u12 12) u76 76),Z7527,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1114,(R Z4913 u84 84),Z1114,Z1114⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z5652 u127 127),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u57 Z2946 57),(R Z6550 u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4371 u93 93),(R Z7787 u104 104),(R u1 Z404 1)⟩,⟨Z1322,(R (R (R Z5114 u84 84) u93 93) u127 127),Z1322,Z1322⟩,⟨(R u99 Z2224 99),(R Z5846 u127 127),(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨Z3320,Z6796,Z3320,Z3320⟩⟩,⟨⟨Z653,(R (R (R (R Z4754 u12 12) u76 76) u84 84) u93 93),Z653,Z653⟩,⟨Z1553,(R Z5276 u127 127),Z1553,Z1553⟩,⟨Z2431,Z6098,Z2431,Z2431⟩,⟨Z3528,Z6950,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3775,(R Z7297 u80 80),(R u65 Z28 65)⟩,⟨Z961,(R (R Z4847 u12 12) u76 76),Z961,Z961⟩,⟨Z1818,(R Z5505 u127 127),Z1818,Z1818⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6382 u104 104),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z292,Z4077,Z7587,Z292⟩,⟨(R u7 Z1146 7),(R Z4968 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2023 71),(R Z5704 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2962 121),(R Z6610 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z464 u12 12),Z4499,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1370,(R Z5151 u84 84),Z1370,Z1370⟩,⟨Z2253,Z5966,Z2253,Z2253⟩,⟨Z3375,Z6829,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4772 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1602 u93 93) u127 127),Z5325,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2472,(R Z6150 u104 104),Z2472,Z2472⟩,⟨Z3572,(R Z6996 u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3823,(R Z7400 u80 80),(R u1 Z45 1)⟩,⟨(R Z992 u52 52),(R (R Z4866 u12 12) u76 76),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨(R u116 Z1864 116),(R Z5546 u93 93),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u126 Z2807 126),(R Z6430 u104 104),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4168 u84 84),Z7634,(R u7 Z316 7)⟩,⟨Z1193,Z5034,Z1193,Z1193⟩,⟨(R u121 Z2119 121),Z5759,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3033 57),Z6692,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z505,Z4668,Z505,Z505⟩,⟨Z1391,(R (R Z5182 u84 84) u127 127),Z1391,Z1391⟩,⟨Z2289,Z6000,Z2289,Z2289⟩,⟨Z3425,(R Z6874 u104 104),Z3425,Z3425⟩⟩,⟨⟨Z782,(R (R Z4791 u12 12) u76 76),Z782,Z782⟩,⟨(R (R Z1657 u80 80) u128 128),Z5368,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u121 Z2547 121),Z6202,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3610,(R Z7073 u80 80),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3866,Z7495,(R Z162 u12 12)⟩,⟨(R Z1074 u93 93),(R (R Z4884 u12 12) u76 76),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z1919,Z5615,Z1919,Z1919⟩,⟨(R u120 Z2852 120),Z6480,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u7 Z337 7),Z4239,Z7708,(R u7 Z337 7)⟩,⟨(R u57 Z1248 57),(R Z5077 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2171,Z5802,Z2171,Z2171⟩,⟨(R u126 Z3197 126),Z6740,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z609,(R (R (R Z4737 u12 12) u76 76) u93 93),Z609,Z609⟩,⟨(R Z1419 u12 12),Z5216,(R Z1419 u12 12),(R Z1419 u12 12)⟩,⟨(R Z2346 u110 110),Z6046,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3475,Z6898,Z3475,Z3475⟩⟩,⟨⟨Z859,(R (R Z4808 u12 12) u76 76),Z859,Z859⟩,⟨Z1726,(R Z5407 u127 127),Z1726,Z1726⟩,⟨Z2611,Z6256,Z2611,Z2611⟩,⟨Z3671,Z7104,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3729,Z7207,(R u1 Z9 1)⟩,⟨Z917,(R (R Z4832 u12 12) u76 76),Z917,Z917⟩,⟨Z1762,(R Z5472 u127 127),Z1762,Z1762⟩,⟨(R u116 Z2695 116),Z6352,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨Z259,(R (R Z4028 u12 12) u76 76),Z7542,Z259⟩,⟨(R Z1124 u94 94),Z4922,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1977,(R Z5671 u127 127),Z1977,Z1977⟩,⟨(R u121 Z2950 121),Z6560,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4415 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1338,(R Z5125 u84 84),Z1338,Z1338⟩,⟨(R u99 Z2230 99),Z5853,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3324,Z6803,Z3324,Z3324⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z4758 u12 12) u76 76) u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1558,Z5292,Z1558,Z1558⟩,⟨(R Z2448 u127 127),Z6108,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3534,Z6961,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3782,Z7309,(R u65 Z32 65)⟩,⟨(R (R Z968 u67 67) u84 84),(R (R Z4851 u12 12) u76 76),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1836,(R Z5516 u93 93),Z1836,Z1836⟩,⟨Z2757,Z6392,Z2757,Z2757⟩⟩,⟨⟨Z296,Z4115,(R Z7592 u104 104),Z296⟩,⟨(R u71 Z1161 71),Z4983,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2052,Z5720,Z2052,Z2052⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6628,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z476,Z4539,Z476,Z476⟩,⟨Z1375,(R (R Z5164 u84 84) u127 127),Z1375,Z1375⟩,⟨(R Z2264 u12 12),Z5974,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3382,Z6835,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4776 u12 12) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1606,(R (R Z5339 u93 93) u127 127),Z1606,Z1606⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),Z6168,(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,⟨Z3579,Z7039,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3833,(R Z7412 u80 80),(R u65 Z65 65)⟩,⟨Z1027,(R (R Z4870 u12 12) u76 76),Z1027,Z1027⟩,⟨Z1879,(R Z5561 u93 93),Z1879,Z1879⟩,⟨(R u126 Z2815 126),Z6440,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4187 u84 84) u127 127),Z7648,(R u71 Z321 71)⟩,⟨(R Z1207 u56 56),Z5052,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u121 Z2126 121),Z5768,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3048 121),Z6715,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z517 u12 12),Z4680,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1395,(R Z5194 u93 93),Z1395,Z1395⟩,⟨(R Z2293 u76 76),(R Z6012 u104 104),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3441,Z6885,Z3441,Z3441⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4795 u12 12) u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5377,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2556,Z6218,Z2556,Z2556⟩,⟨Z3632,Z7085,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R (R Z3975 u12 12) u76 76),Z7504,(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨Z1079,(R (R Z4889 u12 12) u76 76),Z1079,Z1079⟩,⟨Z1923,Z5625,Z1923,Z1923⟩,⟨(R u120 Z2858 120),Z6500,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 Z341 7),Z4291,Z7737,(R u7 Z341 7)⟩,⟨(R u121 Z1276 121),(R (R Z5087 u84 84) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2186,Z5817,Z2186,Z2186⟩,⟨(R u64 Z3220 64),Z6760,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z621,(R (R Z4741 u12 12) u76 76),Z621,Z621⟩,⟨Z1433,(R Z5229 u93 93),Z1433,Z1433⟩,⟨Z2404,Z6060,Z2404,Z2404⟩,⟨Z3503,Z6920,Z3503,Z3503⟩⟩,⟨⟨Z877,(R (R (R Z4813 u12 12) u76 76) u93 93),Z877,Z877⟩,⟨Z1739,(R Z5417 u127 127),Z1739,Z1739⟩,⟨(R (R Z2637 u35 35) u52 52),Z6284,(R (R Z2637 u35 35) u52 52),(R (R Z2637 u35 35) u52 52)⟩,⟨Z3689,Z7125,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3738,Z7249,(R u1 Z15 1)⟩,⟨Z926,(R (R (R Z4837 u12 12) u76 76) u127 127),Z926,Z926⟩,⟨(R u99 Z1799 99),Z5481,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6360,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩⟩,⟨⟨Z270,(R (R (R Z4045 u12 12) u76 76) u127 127),(R Z7558 u104 104),Z270⟩,⟨Z1129,Z4941,Z1129,Z1129⟩,⟨(R u7 Z1992 7),Z5678,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2954 121),(R Z6584 u104 104),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4447,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1346,(R Z5129 u84 84),Z1346,Z1346⟩,⟨Z2238,(R Z5865 u127 127),Z2238,Z2238⟩,⟨Z3351,Z6810,Z3351,Z3351⟩⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z4762 u12 12) u76 76) u84 84),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨Z1574,(R Z5302 u127 127),Z1574,Z1574⟩,⟨(R Z2452 u127 127),Z6120,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3548,Z6973,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3789,Z7332,(R u1 Z36 1)⟩,⟨Z973,(R (R Z4857 u12 12) u76 76),Z973,Z973⟩,⟨(R u116 (R u99 Z1847 99) 116),(R Z5523 u93 93),(R u116 (R u99 Z1847 99) 116),(R u116 (R u99 Z1847 99) 116)⟩,⟨Z2766,Z6406,Z2766,Z2766⟩⟩,⟨⟨(R u7 Z304 7),(R Z4127 u84 84),Z7597,(R u7 Z304 7)⟩,⟨(R u71 Z1169 71),Z5005,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2056 u56 56),Z5732,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z3019 57),Z6660,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z486,Z4575,Z486,Z486⟩,⟨Z1381,(R Z5170 u84 84),Z1381,Z1381⟩,⟨Z2271,Z5984,Z2271,Z2271⟩,⟨Z3388,Z6842,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4782 u12 12) u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u64 Z1615 64),Z5350,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u57 Z2512 57),Z6180,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3591,Z7056,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3840,(R Z7428 u80 80),(R u65 Z69 65)⟩,⟨Z1046,(R (R (R Z4875 u12 12) u76 76) u127 127),Z1046,Z1046⟩,⟨Z1894,(R (R Z5576 u93 93) u127 127),Z1894,Z1894⟩,⟨Z2836,Z6456,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z326 71),(R Z4199 u93 93),Z7675,(R u71 Z326 71)⟩,⟨Z1222,(R Z5060 u84 84),Z1222,Z1222⟩,⟨Z2140,(R Z5782 u127 127),Z2140,Z2140⟩,⟨Z3071,Z6727,Z3071,Z3071⟩⟩,⟨⟨Z538,(R Z4719 u127 127),Z538,Z538⟩,⟨Z1401,Z5199,Z1401,Z1401⟩,⟨(R (R Z2316 u46 46) u61 61),Z6028,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3447,Z6889,Z3447,Z3447⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4800 u12 12) u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5389 u127 127),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6234 u80 80),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3641,Z7091,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R (R Z3983 u12 12) u76 76),Z7509,(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R Z1099 u54 54),(R (R Z4894 u12 12) u76 76),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z1931,Z5634,Z1931,Z1931⟩,⟨(R u120 (R u116 Z2905 116) 120),Z6518,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4311 u127 127),Z7745,(R u71 Z361 71)⟩,⟨Z1290,(R Z5094 u84 84),Z1290,Z1290⟩,⟨Z2196,Z5823,Z2196,Z2196⟩,⟨(R u64 (R u62 Z3267 62) 64),(R Z6780 u80 80),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z629,(R (R Z4745 u12 12) u76 76),Z629,Z629⟩,⟨(R (R Z1445 u76 76) u84 84),Z5258,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2413,Z6070,Z2413,Z2413⟩,⟨Z3515,(R Z6932 u80 80),Z3515,Z3515⟩⟩,⟨⟨Z897,(R (R (R Z4819 u12 12) u76 76) u93 93),Z897,Z897⟩,⟨Z1746,(R Z5424 u93 93),Z1746,Z1746⟩,⟨(R u116 Z2646 116),(R Z6300 u80 80),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3694,Z7133,Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3754,Z7287,(R u65 Z20 65)⟩,⟨Z941,(R (R Z4842 u12 12) u76 76),Z941,Z941⟩,⟨(R u99 (R Z1814 u67 67) 99),Z5489,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6368,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨Z288,Z4056,Z7572,Z288⟩,⟨(R u7 Z1139 7),Z4955,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2018 71),(R Z5686 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2958 121),Z6598,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z440,Z4469,Z440,Z440⟩,⟨Z1362,(R Z5140 u84 84),Z1362,Z1362⟩,⟨Z2245,Z5958,Z2245,Z2245⟩,⟨Z3357,Z6817,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R (R Z4767 u12 12) u76 76) u84 84) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1584,Z5314,Z1584,Z1584⟩,⟨Z2461,Z6134,Z2461,Z2461⟩,⟨Z3566,Z6986,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3805,Z7373,(R u1 Z40 1)⟩,⟨Z981,(R (R Z4861 u12 12) u76 76),Z981,Z981⟩,⟨(R u116 (R u99 Z1854 99) 116),(R Z5537 u93 93),(R u116 (R u99 Z1854 99) 116),(R u116 (R u99 Z1854 99) 116)⟩,⟨Z2771,Z6416,Z2771,Z2771⟩⟩,⟨⟨(R u7 Z309 7),(R Z4139 u84 84),(R Z7623 u104 104),(R u7 Z309 7)⟩,⟨(R u71 Z1175 71),Z5013,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2095 57),(R Z5749 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3029 57),(R Z6680 u104 104),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z490 u76 76),Z4635,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1387,(R Z5174 u84 84),Z1387,Z1387⟩,⟨Z2279,Z5992,Z2279,Z2279⟩,⟨Z3415,Z6847,Z3415,Z3415⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z4787 u12 12) u76 76),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1637,(R Z5362 u127 127),Z1637,Z1637⟩,⟨(R u121 Z2538 121),Z6192,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3596,(R Z7068 u80 80),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3859,(R (R Z7479 u80 80) u104 104),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1056,(R (R Z4879 u12 12) u76 76),Z1056,Z1056⟩,⟨Z1902,Z5596,Z1902,Z1902⟩,⟨Z2842,Z6472,Z2842,Z2842⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4221,(R Z7692 u104 104),(R u71 (R Z333 u67 67) 71)⟩,⟨(R Z1229 u84 84),(R Z5068 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5794,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u116 Z3117 116),Z6735,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R (R Z544 u67 67) u76 76),(R (R (R Z4733 u12 12) u76 76) u84 84),(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨Z1409,Z5204,Z1409,Z1409⟩,⟨Z2334,Z6038,Z2334,Z2334⟩,⟨Z3470,Z6893,Z3470,Z3470⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4804 u12 12) u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1704 65),(R Z5396 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2596,Z6244,Z2596,Z2596⟩,⟨Z3663,Z7098,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z3997 u12 12) u76 76),Z7518,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1105,(R (R (R Z4900 u12 12) u76 76) u127 127),Z1105,Z1105⟩,⟨Z1957,Z5645,Z1957,Z1957⟩,⟨(R u57 Z2939 57),Z6536,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z387,Z4328,(R Z7759 u104 104),Z387⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5102 u84 84) u93 93),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2219,(R Z5834 u127 127),Z2219,Z2219⟩,⟨(R u64 (R u62 Z3280 62) 64),(R Z6789 u80 80),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R Z649 u93 93),(R (R (R Z4750 u12 12) u76 76) u127 127),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5264,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2426,(R Z6084 u104 104),Z2426,Z2426⟩,⟨Z3522,(R Z6937 u80 80),Z3522,Z3522⟩⟩,⟨⟨Z909,(R (R (R Z4824 u12 12) u76 76) u93 93),Z909,Z909⟩,⟨Z1753,Z5436,Z1753,Z1753⟩,⟨(R u99 Z2651 99),(R Z6312 u80 80),(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3710,Z7148,Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3718,(R Z7173 u80 80),(R u1 Z5 1)⟩,⟨(R Z914 u84 84),(R (R Z4829 u12 12) u76 76),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1759,Z5447,Z1759,Z1759⟩,⟨(R u99 Z2659 99),(R Z6340 u80 80),(R u99 Z2659 99),(R u99 Z2659 99)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4021 u12 12) u76 76),Z7533,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1115,(R Z4915 u84 84),Z1115,Z1115⟩,⟨(R (R Z1974 u104 104) u110 110),Z5654,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u57 Z2947 57),(R Z6552 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4392 u93 93),Z7791,(R u1 Z405 1)⟩,⟨Z1328,(R Z5116 u84 84),Z1328,Z1328⟩,⟨Z2225,Z5848,Z2225,Z2225⟩,⟨Z3321,Z6798,Z3321,Z3321⟩⟩,⟨⟨Z654,(R (R (R Z4755 u12 12) u76 76) u84 84),Z654,Z654⟩,⟨Z1554,Z5287,Z1554,Z1554⟩,⟨Z2432,Z6100,Z2432,Z2432⟩,⟨Z3530,Z6951,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3776,(R Z7298 u80 80),(R u65 Z29 65)⟩,⟨(R (R Z964 u67 67) u84 84),(R (R (R Z4848 u12 12) u76 76) u127 127),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1829,(R Z5512 u93 93),Z1829,Z1829⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6384 u104 104),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z293,Z4092,Z7588,Z293⟩,⟨(R u7 Z1148 7),(R Z4971 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2031,(R Z5707 u127 127),Z2031,Z2031⟩,⟨(R u121 Z2963 121),Z6614,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z466 u12 12),Z4507,(R Z466 u12 12),(R Z466 u12 12)⟩,⟨Z1372,(R (R Z5156 u84 84) u127 127),Z1372,Z1372⟩,⟨Z2254,Z5968,Z2254,Z2254⟩,⟨Z3376,Z6831,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4773 u12 12) u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5326 u127 127),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),(R Z6152 u104 104),(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨Z3574,Z6997,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3824,(R Z7403 u80 80),(R u65 Z62 65)⟩,⟨(R Z996 u52 52),(R (R (R Z4867 u12 12) u76 76) u127 127),(R Z996 u52 52),(R Z996 u52 52)⟩,⟨Z1871,(R (R Z5550 u93 93) u127 127),Z1871,Z1871⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6432 u104 104),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4172 u84 84),Z7637,(R u7 Z317 7)⟩,⟨Z1203,(R Z5035 u127 127),Z1203,Z1203⟩,⟨(R u121 Z2121 121),(R Z5760 u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3034 57),Z6700,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z512,(R Z4671 u127 127),Z512,Z512⟩,⟨Z1392,(R (R Z5189 u84 84) u127 127),Z1392,Z1392⟩,⟨(R Z2290 u76 76),Z6006,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3427,Z6878,Z3427,Z3427⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z4792 u12 12) u76 76),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R Z5372 u127 127),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R u121 Z2548 121),Z6212,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3611,(R Z7078 u80 80),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3868,Z7497,(R Z163 u12 12)⟩,⟨(R Z1075 u93 93),(R (R Z4885 u12 12) u76 76),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z1920,(R Z5616 u127 127),Z1920,Z1920⟩,⟨(R u120 Z2854 120),Z6484,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u7 Z338 7),Z4247,(R Z7723 u104 104),(R u7 Z338 7)⟩,⟨(R u121 Z1265 121),(R Z5079 u84 84),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2177,(R Z5806 u127 127),Z2177,Z2177⟩,⟨(R u126 Z3204 126),Z6744,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z615,(R (R Z4738 u12 12) u76 76),Z615,Z615⟩,⟨Z1421,(R Z5221 u127 127),Z1421,Z1421⟩,⟨Z2347,Z6048,Z2347,Z2347⟩,⟨Z3498,Z6900,Z3498,Z3498⟩⟩,⟨⟨Z864,(R (R Z4809 u12 12) u76 76),Z864,Z864⟩,⟨Z1729,Z5408,Z1729,Z1729⟩,⟨Z2613,Z6260,Z2613,Z2613⟩,⟨Z3675,Z7112,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3733,Z7212,(R u1 Z11 1)⟩,⟨Z919,(R (R Z4833 u12 12) u76 76),Z919,Z919⟩,⟨Z1763,Z5476,Z1763,Z1763⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6354,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩⟩,⟨⟨Z267,(R (R Z4031 u12 12) u76 76),Z7543,Z267⟩,⟨(R Z1126 u94 94),Z4929,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1981 7),Z5673,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2951 121),Z6568,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4419 u93 93) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1339 u94 94),(R (R Z5126 u84 84) u127 127),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u99 Z2232 99),Z5858,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3326,Z6806,Z3326,Z3326⟩⟩,⟨⟨Z683,(R (R (R Z4759 u12 12) u76 76) u84 84),Z683,Z683⟩,⟨Z1560,Z5296,Z1560,Z1560⟩,⟨Z2449,(R Z6110 u80 80),Z2449,Z2449⟩,⟨Z3545,Z6963,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3783,Z7312,(R u65 Z33 65)⟩,⟨(R Z969 u67 67),(R (R Z4853 u12 12) u76 76),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R (R Z1839 u35 35) u52 52),(R Z5517 u93 93),(R (R Z1839 u35 35) u52 52),(R (R Z1839 u35 35) u52 52)⟩,⟨Z2758,Z6398,Z2758,Z2758⟩⟩,⟨⟨Z297,(R Z4120 u127 127),Z7593,Z297⟩,⟨(R u71 Z1163 71),Z4984,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2053 u56 56),Z5727,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6654 u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z483,Z4540,Z483,Z483⟩,⟨Z1376,(R Z5165 u84 84),Z1376,Z1376⟩,⟨(R Z2268 u12 12),Z5976,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3384,Z6838,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4778 u12 12) u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1611,Z5345,Z1611,Z1611⟩,⟨(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128),Z6172,(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128),(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128)⟩,⟨Z3581,Z7049,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3835,(R Z7413 u80 80),(R u65 Z66 65)⟩,⟨Z1032,(R (R Z4871 u12 12) u76 76),Z1032,Z1032⟩,⟨Z1885,(R Z5562 u93 93),Z1885,Z1885⟩,⟨(R u126 Z2816 126),Z6448,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4189,Z7654,(R u71 Z322 71)⟩,⟨Z1210,(R Z5053 u127 127),Z1210,Z1210⟩,⟨(R u121 Z2128 121),Z5772,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3058 121),(R Z6716 u80 80),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z518 u12 12),Z4687,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1396,Z5195,Z1396,Z1396⟩,⟨(R Z2294 u76 76),Z6014,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3443,(R Z6886 u80 80),Z3443,Z3443⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4797 u12 12) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1692 65),(R Z5381 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2560,Z6224,Z2560,Z2560⟩,⟨Z3633,Z7086,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R (R Z3976 u12 12) u76 76),Z7506,(R (R Z189 u67 67) u76 76)⟩,⟨Z1082,(R (R Z4890 u12 12) u76 76),Z1082,Z1082⟩,⟨Z1924,Z5628,Z1924,Z1924⟩,⟨Z2863,Z6512,Z2863,Z2863⟩⟩,⟨⟨(R u7 Z342 7),Z4292,Z7742,(R u7 Z342 7)⟩,⟨(R u121 Z1277 121),(R (R Z5088 u84 84) u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2187 u110 110),Z5819,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u64 Z3221 64),(R Z6764 u80 80),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z623,(R (R Z4742 u12 12) u76 76),Z623,Z623⟩,⟨(R (R Z1441 u76 76) u84 84),(R (R Z5234 u93 93) u127 127),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2407,Z6062,Z2407,Z2407⟩,⟨Z3505,Z6922,Z3505,Z3505⟩⟩,⟨⟨Z879,(R (R (R Z4814 u12 12) u76 76) u93 93),Z879,Z879⟩,⟨Z1740,(R Z5418 u93 93),Z1740,Z1740⟩,⟨(R u116 (R u99 Z2642 99) 116),Z6292,(R u116 (R u99 Z2642 99) 116),(R u116 (R u99 Z2642 99) 116)⟩,⟨Z3690,Z7128,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3739,(R Z7252 u104 104),(R u1 Z16 1)⟩,⟨Z935,(R (R Z4838 u12 12) u76 76),Z935,Z935⟩,⟨(R u99 Z1805 99),Z5484,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6362,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩⟩,⟨⟨Z271,(R (R (R Z4047 u12 12) u76 76) u127 127),Z7561,Z271⟩,⟨(R u7 Z1132 7),Z4946,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1993 7),(R Z5679 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2955 121),Z6586,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4463,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1347,(R Z5131 u84 84),Z1347,Z1347⟩,⟨Z2242,(R Z5868 u127 127),Z2242,Z2242⟩,⟨Z3352,Z6812,Z3352,Z3352⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R (R Z4763 u12 12) u76 76) u84 84),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1577,(R Z5306 u127 127),Z1577,Z1577⟩,⟨(R Z2453 u127 127),Z6124,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3550,Z6976,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3792,Z7337,(R u1 Z37 1)⟩,⟨Z975,(R (R (R Z4858 u12 12) u76 76) u127 127),Z975,Z975⟩,⟨(R u99 Z1848 99),(R Z5530 u93 93),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2767,Z6408,Z2767,Z2767⟩⟩,⟨⟨(R u7 Z305 7),(R Z4128 u84 84),Z7599,(R u7 Z305 7)⟩,⟨(R u71 Z1171 71),Z5008,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2083,Z5734,Z2083,Z2083⟩,⟨(R u57 Z3020 57),Z6664,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z487 u76 76),Z4583,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1384,(R (R Z5171 u84 84) u127 127),Z1384,Z1384⟩,⟨Z2273,Z5986,Z2273,Z2273⟩,⟨Z3390,(R Z6843 u104 104),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4783 u12 12) u76 76) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u64 Z1616 64),(R Z5351 u127 127),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u57 Z2515 57),Z6182,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3593,Z7058,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3841,(R (R Z7448 u80 80) u104 104),(R u65 Z70 65)⟩,⟨Z1047,(R (R Z4876 u12 12) u76 76),Z1047,Z1047⟩,⟨Z1895,(R (R Z5583 u93 93) u127 127),Z1895,Z1895⟩,⟨Z2837,Z6460,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z330 71),(R Z4200 u93 93),Z7688,(R u71 Z330 71)⟩,⟨(R u120 Z1223 120),(R Z5061 u84 84),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2151,(R Z5785 u127 127),Z2151,Z2151⟩,⟨(R (R Z3095 u52 52) u58 58),Z6732,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R Z4720 u127 127),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1403,Z5200,Z1403,Z1403⟩,⟨(R (R Z2318 u46 46) u61 61),Z6030,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3449,Z6890,Z3449,Z3449⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4801 u12 12) u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5391,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6236 u80 80),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3653,Z7092,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z3988 u12 12) u76 76),Z7512,(R (R Z193 u76 76) u84 84)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z4896 u12 12) u76 76),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1937,Z5636,Z1937,Z1937⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6524,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4313 u93 93),Z7747,(R u71 Z363 71)⟩,⟨Z1302,(R Z5095 u84 84),Z1302,Z1302⟩,⟨(R Z2210 u35 35),Z5826,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R u64 (R u62 Z3268 62) 64),(R Z6782 u80 80),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨Z632,(R (R Z4746 u12 12) u76 76),Z632,Z632⟩,⟨(R (R Z1446 u76 76) u84 84),Z5259,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨Z2417,Z6078,Z2417,Z2417⟩,⟨Z3517,(R Z6933 u80 80),Z3517,Z3517⟩⟩,⟨⟨Z899,(R (R (R Z4820 u12 12) u76 76) u93 93),Z899,Z899⟩,⟨Z1749,(R Z5427 u93 93),Z1749,Z1749⟩,⟨(R u116 (R u99 Z2647 99) 116),(R Z6304 u80 80),(R u116 (R u99 Z2647 99) 116),(R u116 (R u99 Z2647 99) 116)⟩,⟨Z3696,Z7141,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,(R Z7293 u80 80),(R u65 Z21 65)⟩,⟨Z942,(R (R Z4843 u12 12) u76 76),Z942,Z942⟩,⟨(R u99 (R Z1815 u67 67) 99),(R Z5493 u127 127),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨Z2719,Z6370,Z2719,Z2719⟩⟩,⟨⟨Z289,Z4060,Z7578,Z289⟩,⟨(R u7 Z1141 7),Z4958,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2019 71),Z5689,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2959 121),Z6600,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z459,Z4477,Z459,Z459⟩,⟨Z1363,(R Z5142 u84 84),Z1363,Z1363⟩,⟨Z2247,Z5960,Z2247,Z2247⟩,⟨Z3359,Z6818,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4768 u12 12) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1585,Z5316,Z1585,Z1585⟩,⟨(R u64 Z2462 64),Z6136,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3568,Z6988,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3806,Z7392,(R u1 Z41 1)⟩,⟨Z982,(R (R Z4862 u12 12) u76 76),Z982,Z982⟩,⟨(R u116 Z1858 116),(R (R Z5541 u93 93) u127 127),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u126 (R u120 Z2800 120) 126),Z6418,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨(R u7 Z311 7),(R Z4148 u84 84),(R Z7624 u104 104),(R u7 Z311 7)⟩,⟨Z1182,(R Z5020 u127 127),Z1182,Z1182⟩,⟨(R u121 Z2112 121),(R Z5752 u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3030 57),(R Z6686 u104 104),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z491,Z4636,Z491,Z491⟩,⟨Z1388,(R Z5176 u84 84),Z1388,Z1388⟩,⟨Z2280,Z5994,Z2280,Z2280⟩,⟨Z3417,Z6848,Z3417,Z3417⟩⟩,⟨⟨Z774,(R (R Z4788 u12 12) u76 76),Z774,Z774⟩,⟨(R (R Z1654 u94 94) u128 128),Z5363,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u121 Z2541 121),Z6194,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3606,(R Z7069 u80 80),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3861,Z7489,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1070 u93 93),(R (R Z4881 u12 12) u76 76),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1903,Z5601,Z1903,Z1903⟩,⟨(R Z2848 u56 56),(R Z6474 u104 104),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z334,Z4224,Z7693,Z334⟩,⟨Z1235,(R Z5069 u84 84),Z1235,Z1235⟩,⟨(R (R Z2162 u46 46) u58 58),Z5796,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R Z3120 u128 128),Z6737,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R Z545 u67 67),(R (R Z4734 u12 12) u76 76),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1412,(R Z5207 u127 127),Z1412,Z1412⟩,⟨Z2336,Z6040,Z2336,Z2336⟩,⟨Z3471,Z6895,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4805 u12 12) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1712,Z5397,Z1712,Z1712⟩,⟨(R u116 Z2598 116),Z6248,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3666,Z7101,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z3999 u12 12) u76 76),Z7522,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1106,(R (R (R Z4903 u12 12) u76 76) u127 127),Z1106,Z1106⟩,⟨Z1960,(R Z5646 u127 127),Z1960,Z1960⟩,⟨(R u57 Z2940 57),Z6538,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4340,(R Z7760 u104 104),(R u1 Z389 1)⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z5107 u84 84) u93 93),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u99 Z2220 99),(R Z5837 u127 127),(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨Z3317,Z6793,Z3317,Z3317⟩⟩,⟨⟨(R Z650 u93 93),(R (R (R Z4751 u12 12) u76 76) u84 84),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5266,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2427,Z6086,Z2427,Z2427⟩,⟨Z3524,(R Z6938 u80 80),Z3524,Z3524⟩⟩,⟨⟨Z910,(R (R (R (R Z4825 u12 12) u76 76) u93 93) u127 127),Z910,Z910⟩,⟨Z1755,Z5439,Z1755,Z1755⟩,⟨Z2652,(R Z6316 u80 80),Z2652,Z2652⟩,⟨Z3712,(R Z7158 u104 104),Z3712,Z3712⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3725,Z7179,(R u1 Z6 1)⟩,⟨Z915,(R (R Z4830 u12 12) u76 76),Z915,Z915⟩,⟨Z1760,Z5455,Z1760,Z1760⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z6348 u80 80),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4023 u12 12) u76 76),Z7540,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1118,(R (R Z4920 u84 84) u127 127),Z1118,Z1118⟩,⟨(R Z1975 u110 110),(R Z5662 u127 127),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6554,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4399 u93 93),Z7814,(R u65 Z415 65)⟩,⟨(R Z1336 u94 94),(R Z5120 u84 84),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u99 Z2226 99),(R Z5849 u127 127),(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3322,Z6800,Z3322,Z3322⟩⟩,⟨⟨Z657,(R (R (R Z4756 u12 12) u76 76) u84 84),Z657,Z657⟩,⟨Z1555,Z5288,Z1555,Z1555⟩,⟨Z2434,Z6104,Z2434,Z2434⟩,⟨Z3531,Z6953,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3778,(R Z7303 u80 80),(R u65 Z30 65)⟩,⟨(R (R Z966 u67 67) u84 84),(R (R Z4849 u12 12) u76 76),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1831,(R Z5513 u93 93),Z1831,Z1831⟩,⟨(R (R Z2744 u54 54) u61 61),Z6386,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z294,Z4100,Z7589,Z294⟩,⟨(R u7 Z1149 7),(R Z4972 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2035,Z5710,Z2035,Z2035⟩,⟨(R u121 Z2964 121),Z6618,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z472,Z4531,Z472,Z472⟩,⟨Z1373,(R Z5157 u84 84),Z1373,Z1373⟩,⟨Z2256,(R Z5970 u80 80),Z2256,Z2256⟩,⟨Z3378,Z6833,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4774 u12 12) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1604 u127 127),(R Z5327 u93 93),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R (R Z2503 u80 80) u110 110) u128 128),Z6154,(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R (R Z2503 u80 80) u110 110) u128 128)⟩,⟨Z3575,Z7012,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3825,(R Z7405 u80 80),(R u65 Z63 65)⟩,⟨Z1023,(R (R Z4868 u12 12) u76 76),Z1023,Z1023⟩,⟨Z1876,(R Z5551 u93 93),Z1876,Z1876⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6434,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4176 u84 84),Z7639,(R u71 Z318 71)⟩,⟨(R Z1205 u56 56),Z5040,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u121 Z2123 121),Z5766,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3046 121),Z6708,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4672 u127 127),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1393,(R (R Z5192 u84 84) u127 127),Z1393,Z1393⟩,⟨(R Z2291 u76 76),Z6008,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3428,Z6880,Z3428,Z3428⟩⟩,⟨⟨(R Z784 u12 12),(R (R Z4793 u12 12) u76 76),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1659,Z5373,Z1659,Z1659⟩,⟨(R u121 Z2550 121),(R Z6214 u104 104),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3613,Z7082,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z164,Z3875,Z7501,Z164⟩,⟨Z1076,(R (R Z4887 u12 12) u76 76),Z1076,Z1076⟩,⟨Z1921,Z5618,Z1921,Z1921⟩,⟨(R u120 Z2855 120),Z6490,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4252 u127 127),Z7733,(R u7 Z339 7)⟩,⟨(R u121 Z1270 121),(R Z5080 u84 84),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2183 u110 110),(R Z5810 u127 127),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z6745,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨Z618,(R (R Z4739 u12 12) u76 76),Z618,Z618⟩,⟨Z1424,(R Z5222 u93 93),Z1424,Z1424⟩,⟨Z2401,Z6052,Z2401,Z2401⟩,⟨Z3500,Z6918,Z3500,Z3500⟩⟩,⟨⟨Z866,(R (R Z4811 u12 12) u76 76),Z866,Z866⟩,⟨Z1734,(R Z5411 u127 127),Z1734,Z1734⟩,⟨(R (R Z2634 u35 35) u52 52),Z6272,(R (R Z2634 u35 35) u52 52),(R (R Z2634 u35 35) u52 52)⟩,⟨Z3677,Z7122,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3735,Z7217,(R u1 Z12 1)⟩,⟨Z922,(R (R Z4834 u12 12) u76 76),Z922,Z922⟩,⟨Z1764,Z5479,Z1764,Z1764⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6356,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩⟩,⟨⟨Z268,(R (R Z4035 u12 12) u76 76),Z7545,Z268⟩,⟨(R Z1127 u94 94),Z4931,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1986 7),Z5674,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2952 121),Z6572,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4420 u93 93) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1340 u94 94),(R Z5127 u84 84),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u99 Z2233 99),(R Z5862 u127 127),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3328,Z6807,Z3328,Z3328⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R (R Z4760 u12 12) u76 76) u84 84),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1564,(R Z5297 u127 127),Z1564,Z1564⟩,⟨(R Z2450 u127 127),(R Z6112 u80 80),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3546,Z6965,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3784,Z7316,(R (R u65 Z34 65) u67 67)⟩,⟨Z971,(R (R Z4854 u12 12) u76 76),Z971,Z971⟩,⟨(R (R Z1842 u35 35) u52 52),(R Z5519 u93 93),(R (R Z1842 u35 35) u52 52),(R (R Z1842 u35 35) u52 52)⟩,⟨Z2761,Z6400,Z2761,Z2761⟩⟩,⟨⟨Z298,(R Z4123 u84 84),Z7594,Z298⟩,⟨(R u71 Z1165 71),Z5000,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2054 u56 56),Z5730,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6656 u104 104),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z484,Z4547,Z484,Z484⟩,⟨Z1378,(R Z5167 u84 84),Z1378,Z1378⟩,⟨Z2269,Z5978,Z2269,Z2269⟩,⟨Z3385,Z6839,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4779 u12 12) u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1612,Z5346,Z1612,Z1612⟩,⟨Z2507,(R Z6176 u80 80),Z2507,Z2507⟩,⟨Z3585,Z7054,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3837,(R Z7417 u80 80),(R u65 Z67 65)⟩,⟨Z1038,(R (R Z4872 u12 12) u76 76),Z1038,Z1038⟩,⟨Z1888,(R (R Z5565 u93 93) u127 127),Z1888,Z1888⟩,⟨(R u126 Z2818 126),Z6452,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z324 71),Z4191,Z7659,(R u71 Z324 71)⟩,⟨(R u120 Z1212 120),(R Z5056 u127 127),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2136,(R Z5773 u127 127),Z2136,Z2136⟩,⟨(R u121 Z3059 121),Z6717,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z519,(R Z4691 u127 127),Z519,Z519⟩,⟨Z1398,Z5196,Z1398,Z1398⟩,⟨Z2295,Z6016,Z2295,Z2295⟩,⟨Z3445,Z6887,Z3445,Z3445⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4798 u12 12) u76 76) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1694 65),Z5382,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6230,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3635,Z7087,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R (R Z3979 u12 12) u76 76) u84 84),(R Z7507 u104 104),(R (R Z190 u67 67) u84 84)⟩,⟨Z1088,(R (R Z4892 u12 12) u76 76),Z1088,Z1088⟩,⟨Z1925,(R Z5631 u127 127),Z1925,Z1925⟩,⟨Z2864,(R Z6514 u104 104),Z2864,Z2864⟩⟩,⟨⟨(R u7 Z343 7),Z4299,(R Z7743 u104 104),(R u7 Z343 7)⟩,⟨(R Z1282 u93 93),(R Z5089 u84 84),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R Z2188 u110 110),Z5821,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3231,Z6769,Z3231,Z3231⟩⟩,⟨⟨Z625,(R (R Z4743 u12 12) u76 76),Z625,Z625⟩,⟨(R Z1442 u84 84),Z5245,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2411,Z6064,Z2411,Z2411⟩,⟨Z3509,Z6923,Z3509,Z3509⟩⟩,⟨⟨Z882,(R (R (R Z4816 u12 12) u76 76) u93 93),Z882,Z882⟩,⟨Z1743,(R Z5420 u93 93),Z1743,Z1743⟩,⟨(R u116 Z2643 116),(R Z6294 u80 80),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3691,Z7129,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3741,Z7268,(R u1 Z17 1)⟩,⟨Z938,(R (R Z4839 u12 12) u76 76),Z938,Z938⟩,⟨(R u99 Z1808 99),Z5486,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R u116 Z2706 116),Z6364,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨Z273,(R (R (R Z4048 u12 12) u76 76) u127 127),Z7567,Z273⟩,⟨(R u7 Z1135 7),(R Z4951 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1997 7),Z5683,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2956 121),Z6588,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4464,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1349,(R Z5132 u84 84),Z1349,Z1349⟩,⟨Z2243,(R Z5871 u127 127),Z2243,Z2243⟩,⟨Z3353,(R Z6813 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z4764 u12 12) u76 76) u84 84),(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨Z1578,(R Z5309 u127 127),Z1578,Z1578⟩,⟨Z2454,Z6130,Z2454,Z2454⟩,⟨Z3563,Z6978,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3801,Z7354,(R u1 Z38 1)⟩,⟨Z976,(R (R Z4859 u12 12) u76 76),Z976,Z976⟩,⟨(R u116 (R u99 Z1852 99) 116),(R Z5532 u93 93),(R u116 (R u99 Z1852 99) 116),(R u116 (R u99 Z1852 99) 116)⟩,⟨Z2769,Z6410,Z2769,Z2769⟩⟩,⟨⟨(R u7 Z306 7),(R Z4131 u84 84),(R Z7607 u104 104),(R u7 Z306 7)⟩,⟨(R u71 Z1172 71),(R Z5011 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2086 57),Z5736,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3021 57),Z6672,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z488 u76 76),Z4607,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1385,(R Z5172 u84 84),Z1385,Z1385⟩,⟨Z2274,Z5988,Z2274,Z2274⟩,⟨Z3412,Z6844,Z3412,Z3412⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4784 u12 12) u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1623,Z5354,Z1623,Z1623⟩,⟨(R u57 Z2518 57),Z6184,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3594,Z7059,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3854,(R (R Z7463 u80 80) u104 104),(R u65 Z71 65)⟩,⟨Z1049,(R (R Z4877 u12 12) u76 76),Z1049,Z1049⟩,⟨Z1897,(R (R Z5586 u93 93) u127 127),Z1897,Z1897⟩,⟨Z2839,Z6462,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z331 71),Z4203,Z7689,(R u71 Z331 71)⟩,⟨(R u120 Z1224 120),(R Z5065 u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5788 u127 127),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u116 Z3105 116),(R Z6733 u80 80),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R Z4731 u127 127),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨Z1405,Z5201,Z1405,Z1405⟩,⟨(R (R Z2319 u46 46) u61 61),Z6032,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3456,Z6891,Z3456,Z3456⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4802 u12 12) u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5392,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6238,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3658,Z7096,Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z194,(R (R Z3992 u12 12) u76 76),Z7513,Z194⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z4897 u12 12) u76 76) u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5637 u127 127),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u120 (R u116 Z2917 116) 120),Z6532,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4316 u93 93),(R Z7754 u104 104),(R u71 Z366 71)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5096 u84 84),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R Z2213 u35 35),(R Z5827 u127 127),(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z6785 u80 80),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4747 u12 12) u76 76),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1461,Z5262,Z1461,Z1461⟩,⟨Z2423,Z6080,Z2423,Z2423⟩,⟨Z3519,(R Z6934 u80 80),Z3519,Z3519⟩⟩,⟨⟨Z907,(R (R (R Z4821 u12 12) u76 76) u93 93),Z907,Z907⟩,⟨Z1750,(R (R Z5430 u93 93) u127 127),Z1750,Z1750⟩,⟨(R u116 Z2648 116),(R Z6308 u80 80),(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3707,Z7146,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3757,(R Z7294 u80 80),(R u65 Z22 65)⟩,⟨Z943,(R (R Z4844 u12 12) u76 76),Z943,Z943⟩,⟨(R u99 (R Z1816 u67 67) 99),(R Z5498 u127 127),(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨Z2735,Z6378,Z2735,Z2735⟩⟩,⟨⟨Z290,Z4064,Z7582,Z290⟩,⟨(R u7 Z1143 7),Z4962,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z5691,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u121 Z2960 121),Z6606,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z461 u12 12),Z4485,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1366,(R Z5146 u84 84),Z1366,Z1366⟩,⟨Z2248,Z5962,Z2248,Z2248⟩,⟨Z3372,Z6819,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4770 u12 12) u76 76) u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1600 u93 93),Z5321,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2463,Z6138,Z2463,Z2463⟩,⟨Z3569,Z6993,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3809,(R Z7398 u80 80),(R u1 Z42 1)⟩,⟨Z984,(R (R Z4863 u12 12) u76 76),Z984,Z984⟩,⟨Z1859,(R Z5542 u93 93),Z1859,Z1859⟩,⟨(R u126 Z2803 126),Z6426,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4160 u84 84),Z7627,(R u7 Z314 7)⟩,⟨Z1184,Z5021,Z1184,Z1184⟩,⟨(R u121 Z2115 121),Z5754,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3031 57),(R Z6688 u104 104),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z492 u76 76),Z4643,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1389,(R (R Z5177 u84 84) u127 127),Z1389,Z1389⟩,⟨Z2282,Z5996,Z2282,Z2282⟩,⟨Z3422,Z6852,Z3422,Z3422⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4789 u12 12) u76 76),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),Z5364,(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R u121 Z2542 121),Z6196,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3608,(R Z7070 u80 80),Z3608,Z3608⟩⟩⟩,⟨⟨⟨Z141,Z3862,Z7490,Z141⟩,⟨Z1072,(R (R (R Z4882 u12 12) u76 76) u127 127),Z1072,Z1072⟩,⟨Z1905,(R Z5607 u127 127),Z1905,Z1905⟩,⟨(R Z2849 u56 56),(R Z6476 u104 104),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u7 Z335 7),Z4227,Z7696,(R u7 Z335 7)⟩,⟨(R u57 Z1239 57),(R (R Z5072 u84 84) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2164,Z5800,Z2164,Z2164⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6738,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z599,(R (R Z4735 u12 12) u76 76),Z599,Z599⟩,⟨(R Z1415 u12 12),(R Z5208 u93 93),(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨(R Z2342 u110 110),(R Z6042 u80 80),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3472,(R Z6896 u104 104),Z3472,Z3472⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4806 u12 12) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1723,Z5401,Z1723,Z1723⟩,⟨(R u116 Z2599 116),Z6252,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3668,(R Z7102 u104 104),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4009 u12 12) u76 76),Z7523,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1108,(R Z4904 u84 84),Z1108,Z1108⟩,⟨Z1969,Z5648,Z1969,Z1969⟩,⟨(R u57 Z2941 57),Z6546,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4356,Z7765,(R u1 Z392 1)⟩,⟨Z1316,(R (R Z5108 u84 84) u93 93),Z1316,Z1316⟩,⟨Z2222,Z5841,Z2222,Z2222⟩,⟨Z3318,Z6794,Z3318,Z3318⟩⟩,⟨⟨(R Z651 u93 93),(R (R (R Z4752 u12 12) u76 76) u84 84),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5267 u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2428,Z6090,Z2428,Z2428⟩,⟨Z3525,(R Z6942 u80 80),Z3525,Z3525⟩⟩,⟨⟨(R Z911 u84 84),(R (R Z4826 u12 12) u76 76),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1756,Z5441,Z1756,Z1756⟩,⟨(R u99 Z2655 99),(R Z6318 u80 80),(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3713,Z7159,Z3713,Z3713⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43097 ok43097)
