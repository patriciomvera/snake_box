import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s24033 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 4295327751) (lf 155653) (lf 155653)) (node (lf 55528894341157) (lf 1080992560946429996) (lf 55528894341157) (lf 55528894341157)) (node (lf 13893198023) (lf 1103478675661520916) (lf 13893198023) (lf 13893198023)) (lf 140203773452495)) (node (node (lf 221195) (lf 1144037459715145824) (lf 221195) (lf 221195)) (node (lf 16040452263) (lf 1026940568519524404) (lf 16040452263) (lf 16040452263)) (node (lf 48934106587159) (lf 101164197281800) (lf 48934106587159) (lf 48934106587159)) (lf 206716307161176)) (node (node (lf 12013707411) (lf 119852807585832) (lf 12013707411) (lf 12013707411)) (node (lf 434205) (lf 1008923970718318656) (lf 434205) (lf 434205)) (node (lf 69825364451415) (lf 10067050518) (lf 69825364451415) (lf 69825364451415)) (lf 3359011)) (node (node (lf 1946329101) (lf 1053942375476805676) (lf 1946329101) (lf 1946329101)) (node (lf 8486430125394151096454) (lf 1117024657037197388) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1099008066820260036) (lf 12752191550) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3391845))) (node (node (node (lf 1597575) (lf 9060220980) (lf 1597575) (lf 1597575)) (node (lf 100617059360931) (lf 116553870213172) (lf 100617059360931) (lf 100617059360931)) (node (lf 123709085573321) (lf 1103496268921569316) (lf 123709085573321) (lf 123709085573321)) (lf 132507124990160)) (node (node (lf 85771571798154) (lf 85765396987932) (lf 85771571798154) (lf 85771571798154)) (node (lf 131953275027600) (lf 1053968763756265524) (lf 131953275027600) (lf 131953275027600)) (node (lf 1108007568553951382) (lf 9127526408) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1720444884563509310)) (node (node (lf 117108525670533) (lf 109955995140136) (lf 117108525670533) (lf 117108525670533)) (node (lf 35738356162593) (lf 1053967664244621376) (lf 35738356162593) (lf 35738356162593)) (node (lf 140202699579599) (lf 130852622024736) (lf 140202699579599) (lf 140202699579599)) (lf 3473717)) (node (node (lf 6375858207) (lf 981894675969933356) (lf 6375858207) (lf 6375858207)) (node (lf 114912455614661) (lf 9371981933915436531796) (lf 114912455614661) (lf 114912455614661)) (node (lf 1071983720075411622) (lf 111063425695806) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3285391))) (node (node (node (lf 2483200005) (lf 963870384875814966) (lf 2483200005) (lf 2483200005)) (node (lf 10994466657705893576714) (lf 1053952271081603124) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5704933443) (lf 16443293766) (lf 5704933443) (lf 5704933443)) (lf 2023651)) (node (node (lf 1695903) (lf 1116978477548339228) (lf 1695903) (lf 1695903)) (node (lf 1499191) (lf 1053942375476887606) (lf 1499191) (lf 1499191)) (node (lf 12691900407449987481672) (lf 104463000387596) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 3211529)) (node (node (lf 10805764245) (lf 1026938369496236072) (lf 10805764245) (lf 10805764245)) (node (lf 46734412161093) (lf 9371900862525073948744) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585320401054597152) (lf 130852890460196) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3457353)) (node (node (lf 10625756967207516225564) (lf 981901273039798316) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 99740291233317385788735498) (lf 9150666042126304673878) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1071986469458690218) (lf 114362497499206) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3506553))) (node (node (node (lf 319495) (lf 1144024265575612488) (lf 319495) (lf 319495)) (node (lf 4228259887) (lf 1008922871206674484) (lf 4228259887) (lf 4228259887)) (node (lf 48933972369429) (lf 8191029983444245594120) (lf 48933972369429) (lf 48933972369429)) (lf 8523800663)) (node (node (lf 11879456909) (lf 8265096193911231774748) (lf 11879456909) (lf 11879456909)) (node (lf 9076653869361651826838) (lf 117653516156992) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 999920078253801626) (lf 999880487445659668) (lf 999920078253801626) (lf 999920078253801626)) (lf 3195157)) (node (node (lf 1269787) (lf 117653515960364) (lf 1269787) (lf 1269787)) (node (lf 1026930679425286276) (lf 9372026963314640552008) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15369789603) (lf 107763548586026) (lf 15369789603) (lf 15369789603)) (lf 3424599)) (node (node (lf 6644097059) (lf 1053962166686400556) (lf 6644097059) (lf 6644097059)) (node (lf 1495239061920055308) (lf 9372063010803357253738) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 69826438291535) (lf 85770967187484)))) (node (node (node (node (lf 548875) (lf 109960491499564) (lf 548875) (lf 548875)) (node (lf 15302172834) (lf 1144046255204073516) (lf 15302172834) (lf 15302172834)) (node (lf 16040714439) (lf 16442884116) (lf 16040714439) (lf 16040714439)) (lf 8855513644349823500462)) (node (node (lf 1269899) (lf 1144040758250029158) (lf 1269899) (lf 1269899)) (node (lf 35737416622121) (lf 1117012562409111604) (lf 35737416622121) (lf 35737416622121)) (node (lf 52232641470487) (lf 7674728314962298044424) (lf 52232641470487) (lf 52232641470487)) (lf 16712122612)) (node (node (lf 12013756563) (lf 139646432804904) (lf 12013756563) (lf 12013756563)) (node (lf 11732417495893667069982) (lf 1080981565829988416) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 140202833862875) (lf 999883785980543002) (lf 140202833862875) (lf 140202833862875)) (lf 3227943)) (node (node (lf 990879889489084556) (lf 117653516058668) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1646665) (lf 8855401042256591503444) (lf 1646665) (lf 1646665)) (node (lf 1099008066820014244) (lf 936857586492899398) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3539301))) (node (node (node (lf 1335443) (lf 116557292929076) (lf 1335443) (lf 1335443)) (node (lf 1035923583015338118) (lf 125351036977204) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 123709085524113) (lf 16443064362) (lf 123709085524113) (lf 123709085524113)) (lf 132506990543024)) (node (node (lf 1187979) (lf 1026906483658686492) (lf 1187979) (lf 1187979)) (node (lf 3691405347) (lf 1080992560946430004) (lf 3691405347) (lf 3691405347)) (node (lf 53332287348821) (lf 81373255860236) (lf 53332287348821) (lf 53332287348821)) (lf 140204243271870)) (node (node (lf 10256777031044682629126) (lf 119852807749672) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 5033746499) (lf 1080990361923141696) (lf 5033746499) (lf 5033746499)) (node (lf 9371954918371161194654) (lf 828759099465662500) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3522871)) (node (node (lf 14966595743) (lf 1117002666804314156) (lf 14966595743) (lf 14966595743)) (node (lf 114362699792580) (lf 9372026969911710318676) (lf 114362699792580) (lf 114362699792580)) (node (lf 1925227) (lf 891820484265033796) (lf 1925227) (lf 1925227)) (lf 3482023))) (node (node (node (lf 10000343173) (lf 9060319296) (lf 10000343173) (lf 10000343173)) (node (lf 26941055131685) (lf 116553870311476) (lf 26941055131685) (lf 26941055131685)) (node (lf 14430150867) (lf 134705073340504) (lf 14430150867) (lf 14430150867)) (lf 1859763)) (node (node (lf 1140957193) (lf 963856087936139292) (lf 1140957193) (lf 1140957193)) (node (lf 11437512780695877238806) (lf 9371909859828724056118) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1558297154224275482) (lf 828747003763834900) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3326217)) (node (node (lf 12416458903) (lf 1026943867054456872) (lf 12416458903) (lf 12416458903)) (node (lf 55531042021381) (lf 9150548940839411433544) (lf 55531042021381) (lf 55531042021381)) (node (lf 123709958095056) (lf 12349390886) (lf 123709958095056) (lf 123709958095056)) (lf 3440973)) (node (node (lf 123705863954589) (lf 1080980466318344236) (lf 123705863954589) (lf 123705863954589)) (node (lf 981897982089117834) (lf 9150612004428334268512) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175177963) (lf 130855172161606) (lf 16175177963) (lf 16175177963)) (lf 3359103))) (node (node (node (lf 1368199) (lf 1008922873824018516) (lf 1368199) (lf 1368199)) (node (lf 7449468971) (lf 1080980466318344244) (lf 7449468971) (lf 7449468971)) (node (lf 1531272257522515988) (lf 7305631303900850290696) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 7986667575)) (node (node (lf 14026940553) (lf 9150593952646429409308) (lf 14026940553) (lf 14026940553)) (node (lf 12819259547) (lf 128649974612032) (lf 12819259547) (lf 12819259547)) (node (lf 14832853205) (lf 6493992586751244533782) (lf 14832853205) (lf 14832853205)) (lf 3211543)) (node (node (lf 10537361555) (lf 126450682724396) (lf 10537361555) (lf 10537361555)) (node (lf 1630279) (lf 1117009263874179148) (lf 1630279) (lf 1630279)) (node (lf 15772442819) (lf 101166881636400) (lf 15772442819) (lf 15772442819)) (lf 3391835)) (node (node (lf 12013838499) (lf 1026943867054456876) (lf 12013838499) (lf 12013838499)) (node (lf 6376005711) (lf 1103464381204840456) (lf 6376005711) (lf 6376005711)) (lf 132507192090831) (lf 1116978478555529244)))) (node (node (node (node (lf 1106053) (lf 119855827861548) (lf 1106053) (lf 1106053)) (node (lf 15302172804) (lf 963870381587218484) (lf 15302172804) (lf 15302172804)) (node (lf 62127843418185) (lf 1103472079396962336) (lf 62127843418185) (lf 62127843418185)) (lf 1974385)) (node (node (lf 42334217805837) (lf 85764860084252) (lf 42334217805837) (lf 42334217805837)) (node (lf 62126769446957) (lf 1053965465221333044) (lf 62126769446957) (lf 62126769446957)) (node (lf 103367511432038389123694614) (lf 891787498916200456) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 2007277)) (node (node (lf 46732801187861) (lf 117653515960360) (lf 46732801187861) (lf 46732801187861)) (node (lf 17114325175) (lf 1026940568519524416) (lf 17114325175) (lf 17114325175)) (node (lf 123710025162911) (lf 96767761055776) (lf 123710025162911) (lf 123710025162911)) (lf 3457321)) (node (node (lf 2214846487) (lf 126450682822700) (lf 2214846487) (lf 2214846487)) (node (lf 48933703852103) (lf 8412724220483030745172) (lf 48933703852103) (lf 48933703852103)) (node (lf 13208400242012121219110) (lf 13557497930) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3457383))) (node (node (node (lf 1089541) (lf 123154362794036) (lf 1089541) (lf 1089541)) (node (lf 26940786663461) (lf 136347495432244) (lf 26940786663461) (lf 26940786663461)) (node (lf 1008921229322158224) (lf 134702926594110) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 811091)) (node (node (lf 1695889) (lf 85766202359836) (lf 1695889) (lf 1695889)) (node (lf 12282388643) (lf 1144046255204073524) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769431) (lf 90169349013516) (lf 66526963769431) (lf 66526963769431)) (lf 3195139)) (node (node (lf 14429642899) (lf 131948912050216) (lf 14429642899) (lf 14429642899)) (node (lf 15235326147) (lf 1117024657037197376) (lf 15235326147) (lf 15235326147)) (node (lf 1843297) (lf 96768029491236) (lf 1843297) (lf 1843297)) (lf 3547567)) (node (node (lf 12819095703) (lf 119852807847980) (lf 12819095703) (lf 12819095703)) (node (lf 114362699792520) (lf 8412724221582542372950) (lf 114362699792520) (lf 114362699792520)) (node (lf 1630361895557480490) (lf 114362363281476) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3424627))) (node (node (node (lf 11074117765) (lf 123154362794048) (lf 11074117765) (lf 11074117765)) (node (lf 24741897609229) (lf 125351037075508) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698602707) (lf 630578720528236552) (lf 14698602707) (lf 14698602707)) (lf 2007269)) (node (node (lf 2214731785) (lf 1053928081825726492) (lf 2214731785) (lf 2214731785)) (node (lf 135802102669463) (lf 9150666024534118629430) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610379350171) (lf 7305793440084505690132) (lf 122610379350171) (lf 122610379350171)) (lf 3260685)) (node (node (lf 12416360585) (lf 1144039658134208552) (lf 12416360585) (lf 12416360585)) (node (lf 125907571876035) (lf 9150593976835685220424) (lf 125907571876035) (lf 125907571876035)) (node (lf 123709823778976) (lf 936839987864404006) (lf 123709823778976) (lf 123709823778976)) (lf 3342673)) (node (node (lf 123705863938193) (lf 1008923970718318636) (lf 123705863938193) (lf 123705863938193)) (node (lf 8634058124478159274122) (lf 9372063005305799114848) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1957999) (lf 999913472794493008) (lf 1957999) (lf 1957999)) (lf 3473791))) (node (node (node (lf 9740205138888510980100) (lf 1008923973335646294) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11879702699) (lf 1008923970718318644) (lf 11879702699) (lf 11879702699)) (node (lf 121510330671253) (lf 6493992579054663139336) (lf 121510330671253) (lf 121510330671253)) (lf 16712130743)) (node (node (lf 1204243) (lf 8634112140179386712092) (lf 1204243) (lf 1204243)) (node (lf 12752142490) (lf 981901273039798336) (lf 12752142490) (lf 12752142490)) (node (lf 14832803997) (lf 96767089967126) (lf 14832803997) (lf 14832803997)) (lf 3326231)) (node (node (lf 14698111123) (lf 139646432870444) (lf 14698111123) (lf 14698111123)) (node (lf 98531217821735768159698950) (lf 1117010363385823308) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 195719848542276) (lf 891809489148756016) (lf 195719848542276) (lf 195719848542276)) (lf 3318163)) (node (node (lf 15235080355) (lf 1117015860944044076) (lf 15235080355) (lf 15235080355)) (node (lf 7449731147) (lf 1103489669972656136) (lf 7449731147) (lf 7449731147)) (lf 132507192058031) (lf 117656804573224)))) (node (node (node (node (lf 1597573) (lf 136348770959404) (lf 1597573) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 1080963973643681844) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 62128917192721) (lf 16442982432) (lf 62128917192721) (lf 62128917192721)) (lf 202317723467824)) (node (node (lf 81000834017453136398098442) (lf 1008892084880736284) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11879694480) (lf 1035953265466703924) (lf 11879694480) (lf 11879694480)) (node (lf 135804653068487) (lf 936823495189987336) (lf 135804653068487) (lf 135804653068487)) (lf 2089087)) (node (node (lf 117108525670547) (lf 136347495333928) (lf 117108525670547) (lf 117108525670547)) (node (lf 140200551833759) (lf 1144034160575987776) (lf 140200551833759) (lf 140200551833759)) (node (lf 140202699612375) (lf 114359947362336) (lf 140202699612375) (lf 140202699612375)) (lf 3309873)) (node (node (lf 4228112411) (lf 139646432968748) (lf 4228112411) (lf 4228112411)) (node (lf 44535120437257) (lf 8486529211176512684116) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407143297191) (lf 1507416) (lf 131407143297191) (lf 131407143297191)) (lf 3441003))) (node (node (node (lf 4630585349) (lf 136348770959412) (lf 4630585349) (lf 4630585349)) (node (lf 1333091880732508196) (lf 963880277192015924) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1080987069898621072) (lf 1103490773510832196) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 2023669)) (node (node (lf 1302663) (lf 1008892084880834588) (lf 1302663) (lf 1302663)) (node (lf 3557187621) (lf 963870381587300406) (lf 3557187621) (lf 3557187621)) (node (lf 66526426865737) (lf 882806691430170636) (lf 66526426865737) (lf 66526426865737)) (lf 3514795)) (node (node (lf 100615985488019) (lf 963886874261880872) (lf 100615985488019) (lf 100615985488019)) (node (lf 14161633475) (lf 8265096218100487585864) (lf 14161633475) (lf 14161633475)) (node (lf 53332287299617) (lf 108862657576996) (lf 53332287299617) (lf 53332287299617)) (lf 3211591)) (node (node (lf 1318945) (lf 131948912148524) (lf 1318945) (lf 1318945)) (node (lf 58829979639883) (lf 8855464093750886432854) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407411962027) (lf 130855037943876) (lf 131407411962027) (lf 131407411962027)) (lf 3408249))) (node (node (node (lf 13221798021) (lf 131950455947328) (lf 13221798021) (lf 13221798021)) (node (lf 3020201997) (lf 136347495530548) (lf 3020201997) (lf 3020201997)) (node (lf 14698569875) (lf 666607517547266056) (lf 14698569875) (lf 14698569875)) (lf 8121147495)) (node (node (lf 5436088337) (lf 8265042150715703230492) (lf 5436088337) (lf 5436088337)) (node (lf 7010591510958326464662) (lf 1008916274136809536) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610245001371) (lf 8191246162823429537812) (lf 122610245001371) (lf 122610245001371)) (lf 3244303)) (node (node (lf 101165808402580) (lf 4295393324) (lf 101165808402580) (lf 101165808402580)) (node (lf 125907571875973) (lf 8855473093253559795784) (lf 125907571875973) (lf 125907571875973)) (node (lf 7181492323) (lf 122056931524646) (lf 7181492323) (lf 7181492323)) (lf 3473749)) (node (node (lf 2617548835) (lf 1144031961552699436) (lf 2617548835) (lf 2617548835)) (node (lf 44535388872717) (lf 9150639029324633423974) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826572574823) (lf 130855843250256) (lf 69826572574823) (lf 69826572574823)) (lf 85770966990876))) (node (node (node (lf 13490069641) (lf 1117012563415990362) (lf 13490069641) (lf 13490069641)) (node (lf 11745452199) (lf 1080981565829988404) (lf 11745452199) (lf 11745452199)) (node (lf 9003002017000365523092) (lf 96766150443016) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16577781975)) (node (node (lf 1812127763) (lf 4295327784) (lf 1812127763) (lf 1812127763)) (node (lf 532533) (lf 1080980466318344256) (lf 532533) (lf 532533)) (node (lf 69825498701915) (lf 104463671476246) (lf 69825498701915) (lf 69825498701915)) (lf 3211553)) (node (node (lf 18143888236557) (lf 954863182198259756) (lf 18143888236557) (lf 18143888236557)) (node (lf 127007486189767) (lf 1117018059967332428) (lf 127007486189767) (lf 127007486189767)) (node (lf 195719848296484) (lf 11811881008) (lf 195719848296484) (lf 195719848296484)) (lf 3440993)) (node (node (lf 55528357404707) (lf 1144039658134208556) (lf 55528357404707) (lf 55528357404707)) (node (lf 14027448523) (lf 16442785800) (lf 14027448523) (lf 14027448523)) (lf 131407411994831) (lf 9060122668))))) (node (node (node (node (node (lf 286725) (lf 9060220972) (lf 286725) (lf 286725)) (node (lf 55528357404677) (lf 1117021358502264876) (lf 55528357404677) (lf 55528357404677)) (node (lf 14966972619) (lf 134702523645972) (lf 14966972619) (lf 14966972619)) (lf 140203773452463)) (node (node (lf 352267) (lf 1117018060974129252) (lf 352267) (lf 352267)) (node (lf 16040583343) (lf 1035947767908483124) (lf 16040583343) (lf 16040583343)) (node (lf 52232775721031) (lf 12349145096) (lf 52232775721031) (lf 52232775721031)) (lf 25233924214)) (node (node (lf 14161191059) (lf 123151745122344) (lf 14161191059) (lf 14161191059)) (node (lf 368669) (lf 1026938369496236096) (lf 368669) (lf 368669)) (node (lf 105784551419033653416149022) (lf 122055857782806) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3195173)) (node (node (lf 88521223397525) (lf 109955995140140) (lf 88521223397525) (lf 88521223397525)) (node (lf 8486466154191170060422) (lf 1144046255204073548) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1099008066820260004) (lf 909834889216999492) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3424613))) (node (node (node (lf 1204363) (lf 4295393291) (lf 1204363) (lf 1204363)) (node (lf 127005875298467) (lf 117653516058676) (lf 127005875298467) (lf 127005875298467)) (node (lf 132505178595529) (lf 134701180977188) (lf 132505178595529) (lf 132505178595529)) (lf 132507124990128)) (node (node (lf 85771370446980) (lf 85766202294300) (lf 85771370446980) (lf 85771370446980)) (node (lf 16107577488) (lf 1080990361923141684) (lf 16107577488) (lf 16107577488)) (node (lf 1108003719927611542) (lf 122054918258696) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 140204310257855)) (node (node (lf 954848892909928580) (lf 5100797992) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4362477601) (lf 1117018059967332416) (lf 4362477601) (lf 4362477601)) (node (lf 140202699579551) (lf 747687704002871332) (lf 140202699579551) (lf 140202699579551)) (lf 3359031)) (node (node (lf 10805829787) (lf 1008916274136809516) (lf 10805829787) (lf 10805829787)) (node (lf 110514274869385) (lf 8855491114249139077204) (lf 110514274869385) (lf 110514274869385)) (node (lf 1108012517094375590) (lf 12751405118) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3375473))) (node (node (node (lf 4630683653) (lf 1116992772206690358) (lf 4630683653) (lf 4630683653)) (node (lf 15772016811) (lf 1080973869248479284) (lf 15772016811) (lf 15772016811)) (node (lf 5704933395) (lf 134704133767248) (lf 5704933395) (lf 5704933395)) (lf 2023635)) (node (node (lf 1695919) (lf 1144000075715215388) (lf 1695919) (lf 1695919)) (node (lf 34638307581975) (lf 1080963973643763766) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794139) (lf 122055186694156) (lf 1794139) (lf 1794139)) (lf 3227913)) (node (node (lf 10134659209) (lf 1080981565829988392) (lf 10134659209) (lf 10134659209)) (node (lf 55530505183301) (lf 8265105225299742343240) (lf 55530505183301) (lf 55530505183301)) (node (lf 123710025212113) (lf 96768163708966) (lf 123710025212113) (lf 123710025212113)) (lf 3162443)) (node (node (lf 10625756967207516225552) (lf 1008922871206674476) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 120410416439491) (lf 8412724223781565628506) (lf 120410416439491) (lf 120410416439491)) (node (lf 1071986469458493610) (lf 999907975236354118) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3187075))) (node (node (node (lf 581639) (lf 136348502523980) (lf 581639) (lf 581639)) (node (lf 7449485359) (lf 1026937269984591924) (lf 7449485359) (lf 7449485359)) (node (lf 46734814781461) (lf 82472499068936) (lf 46734814781461) (lf 46734814781461)) (lf 8523800631)) (node (node (lf 14026940557) (lf 9150539909450900865052) (lf 14026940557) (lf 14026940557)) (node (lf 9076653868811560468630) (lf 119852807848000) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 990912328639266970) (lf 9932832788) (lf 990912328639266970) (lf 990912328639266970)) (lf 3227925)) (node (node (lf 10404098780955983101962) (lf 119852807651372) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 8412670170696942895236) (lf 9372062992111659581512) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15772475619) (lf 891813893100847152) (lf 15772475619) (lf 15772475619)) (lf 3178841)) (node (node (lf 87650737709102135901454371) (lf 1080983764853276716) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1695823) (lf 9372063014101892137072) (lf 1695823) (lf 1695823)) (lf 110621361574202983892762670) (lf 963856091224653852)))) (node (node (node (node (lf 286739) (lf 9060319276) (lf 286739) (lf 286739)) (node (lf 125355399856260) (lf 1144050653250650156) (lf 125355399856260) (lf 125355399856260)) (node (lf 16040845519) (lf 1103469879702585366) (lf 16040845519) (lf 16040845519)) (lf 9372026984762365821102)) (node (node (lf 1400971) (lf 1144040758518464614) (lf 1400971) (lf 1400971)) (node (lf 62126769446959) (lf 1144034160575987764) (lf 62126769446959) (lf 62126769446959)) (node (lf 47834326425623) (lf 882780299661443080) (lf 47834326425623) (lf 47834326425623)) (lf 136905708437688)) (node (node (lf 14161240211) (lf 100059182432296) (lf 14161240211) (lf 14161240211)) (node (lf 11732696719070564040734) (lf 1117010363385823296) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 123710025195679) (lf 6493992592248802672672) (lf 123710025195679) (lf 123710025195679)) (lf 3260711)) (node (node (lf 990878240020267148) (lf 119852807749676) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 44535120453701) (lf 9150548947436481200212) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892455) (lf 108863999901766) (lf 1892455) (lf 1892455)) (lf 3359079))) (node (node (node (lf 1597587) (lf 116557561364532) (lf 1597587) (lf 1597587)) (node (lf 1035927981061849222) (lf 126450682822708) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 132505178546321) (lf 1103490772168654896) (lf 132505178546321) (lf 132505178546321)) (lf 974947)) (node (node (lf 1187975) (lf 1035913683047645212) (lf 1187975) (lf 1187975)) (node (lf 3691405331) (lf 1117021358502264884) (lf 3691405331) (lf 3691405331)) (node (lf 48934106603593) (lf 828747003226963980) (lf 48934106603593) (lf 48934106603593)) (lf 140204243140798)) (node (node (lf 10256777044238822162438) (lf 123151745286184) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 13356277955) (lf 1117019159478976576) (lf 13356277955) (lf 13356277955)) (node (lf 9371954918371161129118) (lf 7674638258362913259556) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3162431)) (node (node (lf 10671579287) (lf 1144024264971190316) (lf 10671579287) (lf 10671579287)) (node (lf 936859236700815496) (lf 9372062998708729348180) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 61030076604459) (lf 108864805060676) (lf 61030076604459) (lf 61030076604459)) (lf 3506545))) (node (node (node (lf 11074084997) (lf 116557292929088) (lf 11074084997) (lf 11074084997)) (node (lf 3288703019) (lf 117653516156980) (lf 3288703019) (lf 3288703019)) (node (lf 14698586323) (lf 2007128) (lf 14698586323) (lf 14698586323)) (lf 1728691)) (node (node (lf 2214731789) (lf 981870486714056732) (lf 2214731789) (lf 2214731789)) (node (lf 101717107957927) (lf 8634103147273783115830) (lf 101717107957927) (lf 101717107957927)) (node (lf 1558297154224209946) (lf 828750302298767380) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3178765)) (node (node (lf 12416376969) (lf 1117015860944044072) (lf 12416376969) (lf 12416376969)) (node (lf 97926090784102505085681668) (lf 9371909869724328706120) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123709958095008) (lf 891803991590617126) (lf 123709958095008) (lf 123709958095008)) (lf 3457357)) (node (node (lf 15100813471) (lf 1117009263874179116) (lf 15100813471) (lf 15100813471)) (node (lf 1053955576127045770) (lf 9371972933313251541088) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15906726117) (lf 936859779073704010) (lf 15906726117) (lf 15906726117)) (lf 3383707))) (node (node (node (lf 1630343) (lf 1117009264881107028) (lf 1630343) (lf 1630343)) (node (lf 4228243495) (lf 1117009263874179124) (lf 4228243495) (lf 4228243495)) (node (lf 1531270608053633044) (lf 7674566185375712411656) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 17114800375)) (node (node (lf 11879587985) (lf 9371954881531346681884) (lf 11879587985) (lf 11879587985)) (node (lf 12819194011) (lf 136347495530560) (lf 12819194011) (lf 12819194011)) (node (lf 14832853149) (lf 8191093041535610290198) (lf 14832853149) (lf 14832853149)) (lf 3227927)) (node (node (lf 14698127515) (lf 128649974415404) (lf 14698127515) (lf 14698127515)) (node (lf 56630687899719) (lf 981902372551442508) (lf 56630687899719) (lf 56630687899719)) (node (lf 15772442787) (lf 12349472816) (lf 15772442787) (lf 15772442787)) (lf 3440987)) (node (node (lf 15235063971) (lf 1035951066443415596) (lf 15235063971) (lf 15235063971)) (node (lf 7449747535) (lf 1103469878763061256) (lf 7449747535) (lf 7449747535)) (lf 132507192090799) (lf 1144000076319801372)))) (node (node (node (node (lf 1138821) (lf 125353654517804) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 1008906378532012084) (lf 1368103) (lf 1368103)) (node (lf 62128917192781) (lf 1103496268653133856) (lf 62128917192781) (lf 62128917192781)) (lf 62129856716849)) (node (node (lf 80999653353768227677749252) (lf 85765396955164) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 62126769446953) (lf 1080987063388209204) (lf 62126769446953) (lf 62126769446953)) (node (lf 122609976631495) (lf 8191246156226359771144) (lf 122609976631495) (lf 122609976631495)) (lf 2007261)) (node (node (lf 10182836931262867980292) (lf 123151745187880) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 17114325167) (lf 1053962166686400576) (lf 17114325167) (lf 17114325167)) (node (lf 140202833862863) (lf 891813892027105312) (lf 140202833862863) (lf 140202833862863)) (lf 3522857)) (node (node (lf 4228128799) (lf 128649974513708) (lf 4228128799) (lf 4228128799)) (node (lf 44535120453641) (lf 8855446078252865290324) (lf 44535120453641) (lf 44535120453641)) (node (lf 13208400238163494748198) (lf 114361558040656) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3539303))) (node (node (node (lf 872488965) (lf 125353386082356) (lf 872488965) (lf 872488965)) (node (lf 22542605918217) (lf 139646432968756) (lf 22542605918217) (lf 22542605918217)) (node (lf 1080978823360086160) (lf 16443179096) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 811059)) (node (node (lf 1302667) (lf 85767007666204) (lf 1302667) (lf 1302667)) (node (lf 12282388627) (lf 1144050653250650164) (lf 12282388627) (lf 12282388627)) (node (lf 66526426882121) (lf 93467883945996) (lf 66526426882121) (lf 66526426882121)) (lf 3260675)) (node (node (lf 12282224791) (lf 136347495432232) (lf 12282224791) (lf 12282224791)) (node (lf 13624729795) (lf 1144046255204073536) (lf 13624729795) (lf 13624729795)) (node (lf 53332690018385) (lf 12349374500) (lf 53332690018385) (lf 53332690018385)) (lf 3195205)) (node (node (lf 14966579351) (lf 123151745384492) (lf 14966579351) (lf 14966579351)) (node (lf 114362699776136) (lf 8855446079352376918102) (lf 114362699776136) (lf 114362699776136)) (node (lf 13355938164155175485482) (lf 999906875724726340) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3506547))) (node (node (node (lf 13221601413) (lf 125353386082368) (lf 13221601413) (lf 13221601413)) (node (lf 3020251149) (lf 126450682921012) (lf 3020251149) (lf 3020251149)) (node (lf 14430134467) (lf 7231790284410349322248) (lf 14430134467) (lf 14430134467)) (lf 2007253)) (node (node (lf 3288473609) (lf 1080949679992602652) (lf 3288473609) (lf 3288473609)) (node (lf 105015642841255) (lf 109956263641152) (lf 105015642841255) (lf 105015642841255)) (node (lf 121510733373595) (lf 882786896731209748) (lf 121510733373595) (lf 121510733373595)) (lf 3326221)) (node (node (lf 12416458889) (lf 1117024657037197352) (lf 12416458889) (lf 12416458889)) (node (lf 125908377182403) (lf 9371954905720602493000) (lf 125908377182403) (lf 125908377182403)) (node (lf 1859683) (lf 114360350015526) (lf 1859683) (lf 1859683)) (lf 3375445)) (node (node (lf 15100813457) (lf 1053959967663112236) (lf 15100813457) (lf 15100813457)) (node (lf 44535388921925) (lf 8855473108646722584676) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856929895) (lf 13959364688) (lf 62129856929895) (lf 62129856929895)) (lf 3506559))) (node (node (node (lf 79791760605864921497911300) (lf 1035945571099918422) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11879702695) (lf 1026938369496236084) (lf 11879702695) (lf 11879702695)) (node (lf 1098999269653364932) (lf 738665111585325064) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 17114783975)) (node (node (lf 1543675923) (lf 9150638988642703196188) (lf 1543675923) (lf 1543675923)) (node (lf 12752076954) (lf 1008922871206674496) (lf 12752076954) (lf 12752076954)) (node (lf 1008927827197329564) (lf 891813891356016662) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3195163)) (node (node (lf 8043492070650799079562) (lf 100059853537324) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 118210990497987) (lf 1080983764853276748) (lf 118210990497987) (lf 118210990497987)) (node (lf 195719848542244) (lf 108863462883376) (lf 195719848542244) (lf 195719848542244)) (lf 3342687)) (node (node (lf 12013887651) (lf 1144037459110920236) (lf 12013887651) (lf 12013887651)) (node (lf 6375989319) (lf 1103490769484300296) (lf 6375989319) (lf 6375989319)) (lf 140203907735759) (lf 136348502523944)))) (node (node (node (node (lf 1138823) (lf 139647037456428) (lf 1138823) (lf 1138823)) (node (lf 88859811120682653817520134) (lf 1144014369366392884) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 101553310987325458780586000) (lf 134702523777060) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 132507192107217)) (node (node (lf 86321394720901) (lf 1026906483658653724) (lf 86321394720901) (lf 86321394720901)) (node (lf 16107577518) (lf 1053967664244621364) (lf 16107577518) (lf 16107577518)) (node (lf 122609976533143) (lf 8191291192222633558024) (lf 122609976533143) (lf 122609976533143)) (lf 69826438225983)) (node (node (lf 10537312389) (lf 139646432870440) (lf 10537312389) (lf 10537312389)) (node (lf 1144019320927797406) (lf 1026943867054456896) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 122610245099679) (lf 999887084515426336) (lf 122610245099679) (lf 122610245099679)) (lf 3309875)) (node (node (lf 6375596059) (lf 109956263641132) (lf 6375596059) (lf 6375596059)) (node (lf 48933166948361) (lf 9150611997831264501844) (lf 48933166948361) (lf 48933166948361)) (node (lf 135805189808295) (lf 14899675230) (lf 135805189808295) (lf 135805189808295)) (lf 3457387))) (node (node (node (lf 1409392645) (lf 139647037456436) (lf 1409392645) (lf 1409392645)) (node (lf 1333088032240467976) (lf 981894675969933364) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1728595) (lf 134703328460868) (lf 1728595) (lf 1728595)) (lf 2007267)) (node (node (lf 1433735) (lf 1026906483658752028) (lf 1433735) (lf 1433735)) (node (lf 3557187605) (lf 981884780365217846) (lf 3557187605) (lf 3557187605)) (node (lf 66526963769417) (lf 909828289194442764) (lf 66526963769417) (lf 66526963769417)) (lf 3547567)) (node (node (lf 118209782145171) (lf 1008922871206674472) (lf 118209782145171) (lf 118209782145171)) (node (lf 15235375299) (lf 8412670170690432434248) (lf 15235375299) (lf 15235375299)) (node (lf 1585320401457315920) (lf 999889283538681892) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3227975)) (node (node (lf 53330676293661) (lf 136347495530540) (lf 53330676293661) (lf 53330676293661)) (node (lf 58829979607107) (lf 9150611998930776129622) (lf 58829979607107) (lf 58829979607107)) (node (lf 131407411765419) (lf 111063962566726) (lf 131407411765419) (lf 131407411765419)) (lf 3424633))) (node (node (node (lf 1105927) (lf 136348502523968) (lf 1105927) (lf 1105927)) (node (lf 1433647) (lf 139646433067060) (lf 1433647) (lf 1433647)) (node (lf 8043744303020015894674) (lf 81372987424776) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8121147479)) (node (node (lf 5436219409) (lf 9150485866255372320796) (lf 5436219409) (lf 5436219409)) (node (lf 9076653869361651925158) (lf 1026930672914726976) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 120410684874907) (lf 108861583835156) (lf 120410684874907) (lf 120410684874907)) (lf 3260687)) (node (node (lf 101165137297544) (lf 109955995041836) (lf 101165137297544) (lf 101165137297544)) (node (lf 125908377182341) (lf 9371981927318366765128) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504023779) (lf 130853024677926) (lf 15504023779) (lf 15504023779)) (lf 3490133)) (node (node (lf 3422855203) (lf 1008926169741606956) (lf 3422855203) (lf 3422855203)) (node (lf 1495239061920104516) (lf 9150666050922397696102) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 62129856897103) (lf 14898937944) (lf 62129856897103) (lf 62129856897103)) (lf 85765396856839))) (node (node (node (lf 900799099506311300) (lf 1144034161180262490) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12819226795) (lf 1117010363385823284) (lf 12819226795) (lf 12819226795)) (node (lf 1098999269653250196) (lf 882806691161735176) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 16577781943)) (node (node (lf 3422773267) (lf 109955994976296) (lf 3422773267) (lf 3422773267)) (node (lf 532525) (lf 1117009263874179136) (lf 532525) (lf 532525)) (node (lf 69825498701911) (lf 108861718052886) (lf 69825498701911) (lf 69825498701911)) (lf 3244321)) (node (node (lf 15944730714125) (lf 981884780365135916) (lf 15944730714125) (lf 15944730714125)) (node (lf 127008023060679) (lf 1080990361923141708) (lf 127008023060679) (lf 127008023060679)) (node (lf 130307497681093) (lf 122057602613296) (lf 130307497681093) (lf 130307497681093)) (lf 3490145)) (node (node (lf 29140078370853) (lf 1053968763756265516) (lf 29140078370853) (lf 29140078370853)) (node (lf 14027448519) (lf 1103472078054785036) (lf 14027448519) (lf 14027448519)) (lf 131407411994799) (lf 3490021387))))) (node (node (node (node (node (lf 548869) (lf 4295327755) (lf 548869) (lf 548869)) (node (lf 88253503491431971867082756) (lf 1144042956669141036) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 16040714443) (lf 1103489670777962516) (lf 16040714443) (lf 16040714443)) (lf 9372026984762366017742)) (node (node (lf 614411) (lf 1117018061242564708) (lf 614411) (lf 614411)) (node (lf 8781505959783715651750) (lf 1053962166686400564) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232775720983) (lf 104462731952136) (lf 52232775720983) (lf 52232775720983)) (lf 206716307161176)) (node (node (lf 10403111059) (lf 126450682658856) (lf 10403111059) (lf 10403111059)) (node (lf 1564735) (lf 1035945568885194816) (lf 1564735) (lf 1564735)) (node (lf 123710025195735) (lf 828750302701420570) (lf 123710025195735) (lf 123710025195735)) (lf 3162407)) (node (node (lf 720662262378037388) (lf 5100797996) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8486466157489772093574) (lf 8265105231896812109908) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1099004218327990436) (lf 936856486981271620) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3457381))) (node (node (node (lf 1335435) (lf 9328656436) (lf 1335435) (lf 1335435)) (node (lf 127005875364007) (lf 119852807749684) (lf 127005875364007) (lf 127005875364007)) (node (lf 132506252353743) (lf 16443015204) (lf 132506252353743) (lf 132506252353743)) (lf 1085498367919390896)) (node (node (lf 253969) (lf 85767007600668) (lf 253969) (lf 253969)) (node (lf 1466419) (lf 1117019159478976564) (lf 1466419) (lf 1466419)) (node (lf 1108007568553853078) (lf 130851011411976) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 140203773386943)) (node (node (lf 1237015) (lf 116553870213160) (lf 1237015) (lf 1237015)) (node (lf 4765294659) (lf 1144039658134208576) (lf 4765294659) (lf 4765294659)) (node (lf 9371954918371161194702) (lf 91270471270436) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3408183)) (node (node (lf 10805829783) (lf 1053952271081603116) (lf 10805829783) (lf 10805829783)) (node (lf 114912455614601) (lf 9371999948313946046548) (lf 114912455614601) (lf 114912455614601)) (node (lf 1108016365720617126) (lf 122058542137406) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3408241))) (node (node (node (lf 4630814725) (lf 1144014369970962486) (lf 4630814725) (lf 4630814725)) (node (lf 15771984035) (lf 1117002666804314164) (lf 15771984035) (lf 15771984035)) (node (lf 6107619411) (lf 1103503968455868496) (lf 6107619411) (lf 6107619411)) (lf 2023603)) (node (node (lf 7600842271574581133446) (lf 8412535038512355262492) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11437512784544503578662) (lf 1116992771199598646) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232909840411) (lf 130851279847436) (lf 52232909840411) (lf 52232909840411)) (lf 3260681)) (node (node (lf 12416376981) (lf 1117010363385823272) (lf 12416376981) (lf 12416376981)) (node (lf 55531042054213) (lf 8412679177889687191624) (lf 55531042054213) (lf 55531042054213)) (node (lf 123710025113761) (lf 891813892429758502) (lf 123710025113761) (lf 123710025113761)) (lf 3195211)) (node (node (lf 10625756967207516209168) (lf 1035944469373550636) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 129206509461699) (lf 9371972930014716657754) (lf 129206509461699) (lf 129206509461699)) (node (lf 1062978719843958954) (lf 13288276038) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3219847))) (node (node (node (lf 1122439) (lf 136348770959436) (lf 1122439) (lf 1122439)) (node (lf 3154468903) (lf 1035944469373550644) (lf 3154468903) (lf 3154468903)) (node (lf 48933972254741) (lf 693629115311538184) (lf 48933972254741) (lf 48933972254741)) (lf 7986798679)) (node (node (lf 10805715081) (lf 8265105201110486532124) (lf 10805715081) (lf 10805715081)) (node (lf 16711622839) (lf 123151745384512) (lf 16711622839) (lf 16711622839)) (node (lf 999919527894007962) (lf 122055723565076) (lf 999919527894007962) (lf 999919527894007962)) (lf 3277077)) (node (node (lf 10671595675) (lf 123151745187884) (lf 10671595675) (lf 10671595675)) (node (lf 1026937276495052932) (lf 963886874261880908) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15504007363) (lf 909828291610361904) (lf 15504007363) (lf 15504007363)) (lf 3277145)) (node (node (lf 11208532131) (lf 1117012562409111596) (lf 11208532131) (lf 11208532131)) (node (lf 5436465227) (lf 1103458883646619656) (lf 5436465227) (lf 5436465227)) (lf 132507192090855) (lf 1008892084880637959)))) (node (node (node (node (lf 548883) (lf 9328754732) (lf 548883) (lf 548883)) (node (lf 125355399856260) (lf 100059853537332) (lf 125355399856260) (lf 125355399856260)) (node (lf 1712209) (lf 1103472078725873686) (lf 1712209) (lf 1712209)) (lf 9372026984762097385646)) (node (node (lf 1663115) (lf 1117021359777448042) (lf 1663115) (lf 1663115)) (node (lf 35737416605737) (lf 1026943867054456884) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232641372183) (lf 107761266884616) (lf 52232641372183) (lf 52232641372183)) (lf 136905708437688)) (node (node (lf 7748434236364146507923) (lf 4295393320) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819292335) (lf 1144031961552699456) (lf 12819292335) (lf 12819292335)) (node (lf 123710025162959) (lf 738678305724858400) (lf 123710025162959) (lf 123710025162959)) (lf 3309863)) (node (node (lf 990879889489035404) (lf 123151745286188) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 48933166964805) (lf 9371909876321398472788) (lf 48933166964805) (lf 48933166964805)) (node (lf 61029808136231) (lf 13289062470) (lf 61029808136231) (lf 61029808136231)) (lf 3408231))) (node (node (node (lf 1597603) (lf 117656804573236) (lf 1597603) (lf 1597603)) (node (lf 1035927981531652230) (lf 128649974513716) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 132506252353681) (lf 134701986283568) (lf 132506252353681) (lf 132506252353681)) (lf 974931)) (node (node (lf 1302673) (lf 1053928081825562652) (lf 1302673) (lf 1302673)) (node (lf 11289650596080848748562) (lf 1144042956669141044) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 66526426882133) (lf 828750301761896460) (lf 66526426882133) (lf 66526426882133)) (lf 140203706269886)) (node (node (lf 10256777044239291965446) (lf 125351036977192) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 13624713411) (lf 1080992560946430016) (lf 13624713411) (lf 13624713411)) (node (lf 9371954918370892693662) (lf 792723700276658212) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3309887)) (node (node (lf 12819095707) (lf 116553870311468) (lf 12819095707) (lf 12819095707)) (node (lf 936859236700815496) (lf 8412697199984778100822) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1630363545429098570) (lf 111063828348996) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3359091))) (node (node (node (lf 13221568645) (lf 117656804573248) (lf 13221568645) (lf 13221568645)) (node (lf 26941055131661) (lf 119852807847988) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295916739) (lf 16443490398) (lf 14295916739) (lf 14295916739)) (lf 1108019663920054450)) (node (node (lf 3288473613) (lf 1008892084880932892) (lf 3288473613) (lf 3288473613)) (node (lf 105015777091751) (lf 8855464076158700388406) (lf 105015777091751) (lf 105015777091751)) (node (lf 1558295504352788506) (lf 738671708655091732) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3195149)) (node (node (lf 10805747849) (lf 1080989262411497512) (lf 10805747849) (lf 10805747849)) (node (lf 97926681079912863791333380) (lf 8412724213885960978504) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1013431976714698912) (lf 108862791794726) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3490125)) (node (node (lf 10805813393) (lf 1144030862041055276) (lf 10805813393) (lf 10805813393)) (node (lf 1053962173398212746) (lf 9371981940512506298464) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16175177957) (lf 8191291228506517274698) (lf 16175177957) (lf 16175177957)) (lf 3408255))) (node (node (node (lf 1122313) (lf 1144030862645379156) (lf 1122313) (lf 1122313)) (node (lf 7449468967) (lf 1144030862041055284) (lf 7449468967) (lf 7449468967)) (node (lf 1531272257522401300) (lf 720650713075810312) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 16712130791)) (node (node (lf 14027071633) (lf 8486529180390187106332) (lf 14027071633) (lf 14027071633)) (node (lf 12013887643) (lf 139646433067072) (lf 12013887643) (lf 12013887643)) (node (lf 15101305045) (lf 828753600967917590) (lf 15101305045) (lf 15101305045)) (lf 3277079)) (node (node (lf 120407194820755) (lf 131948911951916) (lf 120407194820755) (lf 120407194820755)) (node (lf 98530627489893313900199942) (lf 1008923970718318668) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1876069) (lf 7305793455477668479024) (lf 1876069) (lf 1876069)) (lf 3473755)) (node (node (lf 11476983971) (lf 1053965465221333036) (lf 11476983971) (lf 11476983971)) (node (lf 5302214727) (lf 1103472077786349576) (lf 5302214727) (lf 5302214727)) (lf 140203907735783) (lf 9328492584)))) (node (node (node (node (lf 1204357) (lf 126453166161964) (lf 1204357) (lf 1204357)) (node (lf 56628540153895) (lf 1026920777309929524) (lf 56628540153895) (lf 56628540153895)) (node (lf 53331750395921) (lf 134700912541728) (lf 53331750395921) (lf 53331750395921)) (lf 202317723713616)) (node (node (lf 81000833945388945089052676) (lf 85766202261532) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 91880723694654925561987088) (lf 1117015860944044084) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 122609976631447) (lf 108860778528776) (lf 122609976631447) (lf 122609976631447)) (lf 1941725)) (node (node (lf 10182981046450943836164) (lf 126450682724392) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 17114325151) (lf 1080983764853276736) (lf 17114325151) (lf 17114325151)) (node (lf 140202833862815) (lf 12349341728) (lf 140202833862815) (lf 140202833862815)) (lf 3309867)) (node (node (lf 6375612447) (lf 131948912050220) (lf 6375612447) (lf 6375612447)) (node (lf 48933166964745) (lf 9150593983432754987092) (lf 48933166964745) (lf 48933166964745)) (node (lf 127008828350631) (lf 13960151120) (lf 127008828350631) (lf 127008828350631)) (lf 3359083))) (node (node (node (lf 1409359877) (lf 126452897726516) (lf 1409359877) (lf 1409359877)) (node (lf 26940786663433) (lf 109956263641140) (lf 26940786663433) (lf 26940786663433)) (node (lf 1080987069898670224) (lf 2007224) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 679987)) (node (node (lf 1433739) (lf 954848888547082268) (lf 1433739) (lf 1433739)) (node (lf 1466531) (lf 100060658925622) (lf 1466531) (lf 1466531)) (node (lf 53332287332425) (lf 828759097855049740) (lf 53332287332425) (lf 53332287332425)) (lf 3318163)) (node (node (lf 14429708439) (lf 139646432968744) (lf 14429708439) (lf 14429708439)) (node (lf 14161600707) (lf 981894675969966152) (lf 14161600707) (lf 14161600707)) (node (lf 53332690018337) (lf 855774095059959844) (lf 53332690018337) (lf 53332690018337)) (lf 3342661)) (node (node (lf 14966841503) (lf 126450682921004) (lf 14966841503) (lf 14966841503)) (node (lf 1663051) (lf 9150593984532266614870) (lf 1663051) (lf 1663051)) (node (lf 131407546245323) (lf 13154058308) (lf 131407546245323) (lf 131407546245323)) (lf 3252619))) (node (node (node (lf 11074183301) (lf 126452897726528) (lf 11074183301) (lf 11074183301)) (node (lf 3288703013) (lf 128649974612020) (lf 3288703013) (lf 3288703013)) (node (lf 14430134419) (lf 7305577260705321746440) (lf 14430134419) (lf 14430134419)) (lf 2023543)) (node (node (lf 5435957257) (lf 1116978477548437532) (lf 5435957257) (lf 5435957257)) (node (lf 100617327796375) (lf 954873077803057216) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610245066955) (lf 7674737328758622568468) (lf 122610245066955) (lf 122610245066955)) (lf 3162383)) (node (node (lf 828750302433935496) (lf 1144046255204073512) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 125908377215173) (lf 9150611991234194735176) (lf 125908377215173) (lf 125908377215173)) (node (lf 6913040483) (lf 999890383050309670) (lf 6913040483) (lf 6913040483)) (lf 3391829)) (node (node (lf 1008894837821505680) (lf 1080981565829988396) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 44535388921869) (lf 9371981942711529554020) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826572574827) (lf 122059750096976) (lf 69826572574827) (lf 69826572574827)) (lf 9060220939))) (node (node (node (lf 9731907717) (lf 1117010364392734806) (lf 9731907717) (lf 9731907717)) (node (lf 12819243183) (lf 1035945568885194804) (lf 12819243183) (lf 12819243183)) (node (lf 1098999269653364884) (lf 90169080578056) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 17114783959)) (node (node (lf 1812111379) (lf 3490021416) (lf 1812111379) (lf 1812111379)) (node (lf 11946770586) (lf 1026937269984591936) (lf 11946770586) (lf 11946770586)) (node (lf 1826911) (lf 101165136805910) (lf 1826911) (lf 1826911)) (lf 3293467)) (node (node (lf 1286173) (lf 900819985864507436) (lf 1286173) (lf 1286173)) (node (lf 127007083520195) (lf 1117015860944044108) (lf 127007083520195) (lf 127007083520195)) (node (lf 1603336999258325028) (lf 936845485422542896) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3375457)) (node (node (lf 15235113123) (lf 1053967664244621356) (lf 15235113123) (lf 15235113123)) (node (lf 7449731143) (lf 1103496267042521096) (lf 7449731143) (lf 7449731143)) (lf 140203907735727) (lf 139647037456424)))) (node (node (node (node (lf 1204359) (lf 139647305891884) (lf 1204359) (lf 1204359)) (node (lf 88859811120685952419553286) (lf 109955995140148) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 101553901350691461298487312) (lf 1103489671851704356) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 132507191877809)) (node (node (lf 702640716170477700) (lf 1116978477548240924) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 131953275027600) (lf 1117018059967332404) (lf 131953275027600) (lf 131953275027600)) (node (lf 1108007568553951430) (lf 114358336749576) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1720444884563640414)) (node (node (lf 14295474325) (lf 963870381587218472) (lf 14295474325) (lf 14295474325)) (node (lf 4362592305) (lf 1117015860944044096) (lf 4362592305) (lf 4362592305)) (node (lf 140202699612367) (lf 10738139168) (lf 140202699612367) (lf 140202699612367)) (lf 3375413)) (node (node (lf 4228112407) (lf 954873077803057196) (lf 4228112407) (lf 4228112407)) (node (lf 48933703852041) (lf 8634112170965712289876) (lf 48933703852041) (lf 48933703852041)) (node (lf 1108016365720846534) (lf 15973417070) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3506539))) (node (node (node (lf 2483134469) (lf 100059853537287) (lf 2483134469) (lf 2483134469)) (node (lf 1333091880732508168) (lf 1008916274136809524) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 5839167571) (lf 16443277380) (lf 5839167571) (lf 5839167571)) (lf 2007251)) (node (node (lf 1695879) (lf 1035913683047710748) (lf 1695879) (lf 1695879)) (node (lf 3557072917) (lf 1008906378532094006) (lf 3557072917) (lf 3557072917)) (node (lf 12691792317210438565960) (lf 936849886958714892) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3383707)) (node (node (lf 118209782210711) (lf 1117009263874179112) (lf 118209782210711) (lf 118209782210711)) (node (lf 1613893) (lf 8855392028460266979400) (lf 1613893) (lf 1613893)) (node (lf 1585320401457315872) (lf 11006574628) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3260743)) (node (node (lf 10625612834976808796176) (lf 139646433067052) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 99739700883462732043010058) (lf 9371972927815693402198) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 129207851638955) (lf 936857580050448454) (lf 129207851638955) (lf 129207851638955)) (lf 3449251))) (node (node (node (lf 73735) (lf 139647037456448) (lf 73735) (lf 73735)) (node (lf 3288719403) (lf 963886874261880884) (lf 3288719403) (lf 3288719403)) (node (lf 1744981) (lf 7305586267904576503816) (lf 1744981) (lf 1744981)) (lf 8121147447)) (node (node (lf 9731940489) (lf 1053928081825824796) (lf 9731940489) (lf 9731940489)) (node (lf 9076653869361651925142) (lf 1117002666804314176) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 999920078253867210) (lf 8191264177221939052564) (lf 999920078253867210) (lf 999920078253867210)) (lf 3293455)) (node (node (lf 101165808402568) (lf 5100699692) (lf 101165808402568) (lf 101165808402568)) (node (lf 1026937276696404162) (lf 8855491107652069310536) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15772459235) (lf 96768432144426) (lf 15772459235) (lf 15772459235)) (lf 3359063)) (node (node (lf 2886000675) (lf 1026940568519524396) (lf 2886000675) (lf 2886000675)) (node (lf 1495239061920104460) (lf 9372063008604333998182) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 62129856897071) (lf 15972810840) (lf 62129856897071) (lf 62129856897071)) (lf 85770967089180))) (node (node (node (lf 1138699) (lf 1026943867054456839) (lf 1138699) (lf 1138699)) (node (lf 16040452267) (lf 1144031961552699444) (lf 16040452267) (lf 16040452267)) (node (lf 1761367) (lf 891813890416492552) (lf 1761367) (lf 1761367)) (lf 16577650871)) (node (node (lf 10134659219) (lf 116553870049320) (lf 10134659219) (lf 10134659219)) (node (lf 532509) (lf 1144030862041055296) (lf 532509) (lf 532509)) (node (lf 53332690001951) (lf 936831191771381782) (lf 53332690001951) (lf 53332690001951)) (lf 3277089)) (node (node (lf 18143888187405) (lf 1008906378532012076) (lf 18143888187405) (lf 18143888187405)) (node (lf 127008023109831) (lf 1144040757645852748) (lf 127008023109831) (lf 127008023109831)) (node (lf 125909316706469) (lf 130853695766576) (lf 125909316706469) (lf 125909316706469)) (lf 3514795)) (node (node (lf 55528357437477) (lf 1080990361923141676) (lf 55528357437477) (lf 55528357437477)) (node (lf 14966989007) (lf 16442818572) (lf 14966989007) (lf 14966989007)) (lf 140203773485263) (lf 9328558124))))) (node (node (node (node (node (lf 155659) (lf 9328656428) (lf 155659) (lf 155659)) (node (lf 11074289796) (lf 1117024657037197356) (lf 11074289796) (lf 11074289796)) (node (lf 14966972615) (lf 134700107235348) (lf 14966972615) (lf 14966972615)) (lf 9372026984762366017710)) (node (node (lf 1155211) (lf 1117019160485757030) (lf 1155211) (lf 1155211)) (node (lf 1450033) (lf 1080983764853276724) (lf 1450033) (lf 1450033)) (node (lf 48934106488855) (lf 7305793433487435923464) (lf 48934106488855) (lf 48934106488855)) (lf 25233924184)) (node (node (lf 14161207443) (lf 136347495268392) (lf 14161207443) (lf 14161207443)) (node (lf 69823350956087) (lf 1053959967663112256) (lf 69823350956087) (lf 69823350956087)) (node (lf 123710025195727) (lf 12349292570) (lf 123710025195727) (lf 123710025195727)) (lf 3211559)) (node (node (lf 990879889489084564) (lf 116553870213164) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8486466157489704943750) (lf 8412679184486756958292) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9003074083391570215076) (lf 13154844740) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3506533))) (node (node (node (lf 1597579) (lf 109960223064116) (lf 1597579) (lf 1597579)) (node (lf 819750800901554310) (lf 123151745286196) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 132506252353737) (lf 16443031590) (lf 132506252353737) (lf 132506252353737)) (lf 132507124760752)) (node (node (lf 81605370723245044590002182) (lf 963856087935975452) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3691421747) (lf 1144040757645852724) (lf 3691421747) (lf 3691421747)) (node (lf 9076798001593970114710) (lf 828743704692031500) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 140204243271902)) (node (node (lf 10256632915856606773254) (lf 117653516058664) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 5033730115) (lf 1053968763756265536) (lf 5033730115) (lf 5033730115)) (node (lf 8265145767599913156766) (lf 93469494558756) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3424567)) (node (node (lf 12819112095) (lf 1080973869248479276) (lf 12819112095) (lf 12819112095)) (node (lf 114912455598217) (lf 9150666041026793046100) (lf 114912455598217) (lf 114912455598217)) (node (lf 9076870067985174806694) (lf 7674737355146901635140) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3457393))) (node (node (node (lf 9463472261) (lf 109960223064128) (lf 9463472261) (lf 9463472261)) (node (lf 1053937981793255562) (lf 1144024264971190324) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 5839151123) (lf 16443375696) (lf 5839151123) (lf 5839151123)) (lf 1859795)) (node (node (lf 1187857) (lf 954848888547180572) (lf 1187857) (lf 1187857)) (node (lf 11437512784544503578646) (lf 1144014369366474806) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1558297154224275530) (lf 8191029990041315360788) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3293449)) (node (node (lf 10805764233) (lf 1144031961552699432) (lf 10805764233) (lf 10805764233)) (node (lf 55531042086981) (lf 8855401035659521736776) (lf 55531042086981) (lf 55531042086981)) (node (lf 123709890896033) (lf 101166210547750) (lf 123709890896033) (lf 123709890896033)) (lf 3391821)) (node (node (lf 10805829789) (lf 1053958868151468076) (lf 10805829789) (lf 10805829789)) (node (lf 129207314768067) (lf 8486529217773582450784) (lf 129207314768067) (lf 129207314768067)) (node (lf 1071985919098699946) (lf 122059079008326) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3416479))) (node (node (node (lf 1237127) (lf 963886877550231636) (lf 1237127) (lf 1237127)) (node (lf 4228243499) (lf 1053958868151468084) (lf 4228243499) (lf 4228243499)) (node (lf 1531272257522516036) (lf 84671522357256) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 7986798647)) (node (node (lf 11879456905) (lf 9150548916650155622428) (lf 11879456905) (lf 11879456905)) (node (lf 16644513974) (lf 125351037075520) (lf 16644513974) (lf 16644513974)) (node (lf 15101305051) (lf 130851816718356) (lf 15101305051) (lf 15101305051)) (lf 3162391)) (node (node (lf 120407194837147) (lf 125351036878892) (lf 120407194837147) (lf 120407194837147)) (node (lf 1026937276696404100) (lf 1008922871206674508) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 15504007331) (lf 936849889374634032) (lf 15504007331) (lf 15504007331)) (lf 3359067)) (node (node (lf 11476967587) (lf 1144034160575987756) (lf 11476967587) (lf 11476967587)) (node (lf 5436465223) (lf 1103463281693196296) (lf 5436465223) (lf 5436465223)) (lf 140203907735787) (lf 1008892087498440732)))) (node (node (node (node (lf 77978150488493595035746308) (lf 116557561364524) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125355399856260) (lf 954863182198259764) (lf 125355399856260) (lf 125355399856260)) (node (lf 53331750395977) (lf 16442900502) (lf 53331750395977) (lf 53331750395977)) (lf 9372022478413690945710)) (node (node (lf 1155085) (lf 1144050653854679160) (lf 1155085) (lf 1155085)) (node (lf 62125695672361) (lf 1035951066443415604) (lf 62125695672361) (lf 62125695672361)) (node (lf 103367511432038939215151126) (lf 7674737322161552801800) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16712106168)) (node (node (lf 1220629) (lf 109955995041832) (lf 1220629) (lf 1220629)) (node (lf 12819292319) (lf 1008926169741606976) (lf 12819292319) (lf 12819292319)) (node (lf 140202833862871) (lf 91270202834976) (lf 140202833862871) (lf 140202833862871)) (lf 3408169)) (node (node (lf 1302559) (lf 125351036977196) (lf 1302559) (lf 1302559)) (node (lf 40136939708425) (lf 9150566961834990714964) (lf 40136939708425) (lf 40136939708425)) (node (lf 13208400242012121219142) (lf 936859785516154954) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3424615))) (node (node (node (lf 7158066364012550996100) (lf 119855827861556) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 131948912050228) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1080987069898670280) (lf 16443113520) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 974899)) (node (node (lf 1433745) (lf 1116978477548273692) (lf 1433745) (lf 1433745)) (node (lf 1499315) (lf 1117024657037197364) (lf 1499315) (lf 1499315)) (node (lf 53332287348809) (lf 6493992581253686394892) (lf 53332287348809) (lf 53332287348809)) (lf 1148553160883421374)) (node (node (lf 84023517546408279781031942) (lf 126450682822696) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 14161584323) (lf 1117021358502264896) (lf 14161584323) (lf 14161584323)) (node (lf 9371950412022486253726) (lf 8191147092427720228900) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3350935)) (node (node (lf 14966579355) (lf 117653516156972) (lf 14966579355) (lf 14966579355)) (node (lf 110514207752328) (lf 9150566962934502342742) (lf 110514207752328) (lf 110514207752328)) (node (lf 1630363545429098538) (lf 936856480538820676) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3391859))) (node (node (node (lf 10000375941) (lf 119855827861568) (lf 10000375941) (lf 10000375941)) (node (lf 3020251173) (lf 123151745384500) (lf 3020251173) (lf 3020251173)) (node (lf 14295916691) (lf 16443621486) (lf 14295916691) (lf 14295916691)) (lf 2040053)) (node (node (lf 5435957261) (lf 1026906483658850332) (lf 5435957261) (lf 5435957261)) (node (lf 101717107859607) (lf 9371972910223507357750) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610379350219) (lf 12349243412) (lf 122610379350219) (lf 122610379350219)) (lf 3244301)) (node (node (lf 12416458901) (lf 1117018059967332392) (lf 12416458901) (lf 12416458901)) (node (lf 117111478853827) (lf 8855446071655795523656) (lf 117111478853827) (lf 117111478853827)) (node (lf 123709957996704) (lf 111061815083046) (lf 123709957996704) (lf 123709957996704)) (lf 3211601)) (node (node (lf 15100813469) (lf 981902372551442476) (lf 15100813469) (lf 15100813469)) (node (lf 1053962173196812426) (lf 9150666047623862812768) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 131957302051044) (lf 130855440597066) (lf 131957302051044) (lf 131957302051044)) (lf 3441023))) (node (node (node (lf 9740061023700435124228) (lf 981902375571374166) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7449600047) (lf 981902372551442484) (lf 7449600047) (lf 7449600047)) (node (lf 117112149942421) (lf 87970057289736) (lf 117112149942421) (lf 117112149942421)) (lf 16712130775)) (node (node (lf 14027202705) (lf 8634103132980131954716) (lf 14027202705) (lf 14027202705)) (node (lf 12752142506) (lf 963886874261880896) (lf 12752142506) (lf 12752142506)) (node (lf 15101304989) (lf 747680007421476886) (lf 15101304989) (lf 15101304989)) (lf 3293463)) (node (node (lf 14698143899) (lf 136347495333932) (lf 14698143899) (lf 14698143899)) (node (lf 98531217785703672605851654) (lf 1026938369496236108) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 55531981545509) (lf 882802289893998640) (lf 55531981545509) (lf 55531981545509)) (lf 3490139)) (node (node (lf 12013854883) (lf 1080987063388209196) (lf 12013854883) (lf 12013854883)) (node (lf 6375989323) (lf 134702523547656) (lf 6375989323) (lf 6375989323)) (lf 132507192058063) (lf 9060220968)))) (node (node (node (node (lf 1335429) (lf 128652189450284) (lf 1335429) (lf 1335429)) (node (lf 88858040197222780681601030) (lf 1053942375476805684) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 62128917192777) (lf 1103503965234642976) (lf 62128917192777) (lf 62128917192777)) (lf 202317723713584)) (node (node (lf 81000834017446539126980612) (lf 963856087935942684) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 91882494649641645491159056) (lf 1144037459110920244) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 118211661586583) (lf 111059801817096) (lf 118211661586583) (lf 118211661586583)) (lf 16376496348)) (node (node (lf 14295408787) (lf 131948911951912) (lf 14295408787) (lf 14295408787)) (node (lf 140200551833775) (lf 1117012562409111616) (lf 140200551833775) (lf 140200551833775)) (node (lf 122610245099727) (lf 108862389141536) (lf 122610245099727) (lf 122610245099727)) (lf 3244337)) (node (node (lf 2080595991) (lf 136347495432236) (lf 2080595991) (lf 2080595991)) (node (lf 48933703852101) (lf 9371954912317672259668) (lf 48933703852101) (lf 48933703852101)) (node (lf 135805726941383) (lf 122058139484248) (lf 135805726941383) (lf 135805726941383)) (lf 3391851))) (node (node (node (lf 2483101701) (lf 136348502523956) (lf 2483101701) (lf 2483101701)) (node (lf 26940786647049) (lf 954873077803057204) (lf 26940786647049) (lf 26940786647049)) (node (lf 8855446076609906933904) (lf 16443228222) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 1666396739890462770)) (node (node (lf 1695883) (lf 963856087936040988) (lf 1695883) (lf 1695883)) (node (lf 1466515) (lf 954863182198341686) (lf 1466515) (lf 1466515)) (node (lf 66526963769429) (lf 96766418878476) (lf 66526963769429) (lf 66526963769429)) (lf 3482023)) (node (node (lf 14429905047) (lf 136347495530536) (lf 14429905047) (lf 14429905047)) (node (lf 15235342531) (lf 7896161336625625464904) (lf 15235342531) (lf 15235342531)) (node (lf 53332689952801) (lf 8191246171619522560036) (lf 53332689952801) (lf 53332689952801)) (lf 3162439)) (node (node (lf 8191210140627843104918) (lf 128649974612012) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 58829979623499) (lf 9371954913417183887446) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407411962059) (lf 122058944790596) (lf 131407411962059) (lf 131407411962059)) (lf 3375481))) (node (node (node (lf 13221666949) (lf 128651921014848) (lf 13221666949) (lf 13221666949)) (node (lf 26941055082509) (lf 131948912148532) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698569923) (lf 7674512142180183867400) (lf 14698569923) (lf 14698569923)) (lf 8523817079)) (node (node (lf 3288604689) (lf 1144000075715313692) (lf 3288604689) (lf 3288604689)) (node (lf 105015642742935) (lf 963880277192015936) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245066907) (lf 891794095985967124) (lf 122610245066907) (lf 122610245066907)) (lf 3211535)) (node (node (lf 87970997764232) (lf 100059182432300) (lf 87970997764232) (lf 87970997764232)) (node (lf 117111478853765) (lf 8634112164368642523208) (lf 117111478853765) (lf 117111478853765)) (node (lf 7181475939) (lf 11140792358) (lf 7181475939) (lf 7181475939)) (lf 3424597)) (node (node (lf 1335331) (lf 1117010363385823276) (lf 1335331) (lf 1335331)) (node (lf 42336231399437) (lf 9372026978707803340900) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856929839) (lf 8781650092559614853200) (lf 62129856929839) (lf 62129856929839)) (lf 136348502523915))) (node (node (node (lf 13490004101) (lf 1144031962157006934) (lf 13490004101) (lf 13490004101)) (node (lf 16040468655) (lf 1053959967663112244) (lf 16040468655) (lf 16040468655)) (node (lf 1098995421161226388) (lf 91268592222216) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 17114783927)) (node (node (lf 3422724115) (lf 100059182366760) (lf 3422724115) (lf 3422724115)) (node (lf 104465551409306) (lf 1053958868151468096) (lf 104465551409306) (lf 104465551409306)) (node (lf 53332690034775) (lf 12349259798) (lf 53332690034775) (lf 53332690034775)) (lf 3178785)) (node (node (lf 18143888236565) (lf 100060658843692) (lf 18143888236565) (lf 18143888236565)) (node (lf 118211393167559) (lf 1035953265466703948) (lf 118211393167559) (lf 118211393167559)) (node (lf 1603336999258325028) (lf 999895880608448560) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3408225)) (node (node (lf 1351717) (lf 1117018059967332396) (lf 1351717) (lf 1351717)) (node (lf 7449862223) (lf 134699301928968) (lf 7449862223) (lf 7449862223)) (lf 140203773485287) (lf 3490021383)))) (node (node (node (node (lf 1335431) (lf 4295393287) (lf 1335431) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 5100798004) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 101553901350691461298454544) (lf 1103490771363348516) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 132507057660081)) (node (node (lf 79174300680324) (lf 1144000075715117084) (lf 79174300680324) (lf 79174300680324)) (node (lf 131953275027600) (lf 1144039658134208564) (lf 131953275027600) (lf 131953275027600)) (node (lf 999917328870719638) (lf 999873890375893000) (lf 999917328870719638) (lf 999917328870719638)) (lf 1720444884563640382)) (node (node (lf 14295408773) (lf 1026920777309929512) (lf 14295408773) (lf 14295408773)) (node (lf 4362592289) (lf 1144037459110920256) (lf 4362592289) (lf 4362592289)) (node (lf 140202699612319) (lf 122056528871456) (lf 140202699612319) (lf 140202699612319)) (lf 3391797)) (node (node (lf 6375596055) (lf 963880277192015916) (lf 6375596055) (lf 6375596055)) (node (lf 12101460473106039095364) (lf 8855473099850629562452) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1108016365720846502) (lf 108864402407486) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3162479))) (node (node (node (lf 4630618117) (lf 100064618348598) (lf 4630618117) (lf 4630618117)) (node (lf 1400875) (lf 1026930672914726964) (lf 1400875) (lf 1400875)) (node (lf 6107603027) (lf 134703462678598) (lf 6107603027) (lf 6107603027)) (lf 2007219)) (node (node (lf 1433759) (lf 1053928081825628188) (lf 1433759) (lf 1433759)) (node (lf 1387137825643986964) (lf 1035927976698970166) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12691900403601495457864) (lf 12349177868) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 3178761)) (node (node (lf 7896026205551422750854) (lf 1008923970718318632) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 55531042021443) (lf 9150539933640156676168) (lf 55531042021443) (lf 55531042021443)) (node (lf 1585320401457250336) (lf 122056797306916) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3342663)) (node (node (lf 10625756950164884652048) (lf 963886874261880876) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 99740291179273090748661770) (lf 9371981935014948159574) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1071986469458690250) (lf 8191291226307494019142) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3473785))) (node (node (node (lf 188423) (lf 1117002667811340360) (lf 188423) (lf 188423)) (node (lf 3288719399) (lf 981901273039798324) (lf 3288719399) (lf 3288719399)) (node (lf 48933972369477) (lf 675614716802023432) (lf 48933972369477) (lf 48933972369477)) (lf 8523800679)) (node (node (lf 10805715085) (lf 7896161312436369653788) (lf 10805715085) (lf 10805715085)) (node (lf 9076626847213796245654) (lf 116553870311488) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 999920078253867162) (lf 936830092259754004) (lf 999920078253867162) (lf 999920078253867162)) (lf 3178773)) (node (node (lf 101165808386184) (lf 116553870114860) (lf 101165808386184) (lf 101165808386184)) (node (lf 954873085387358340) (lf 9371999941716876279880) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15369789635) (lf 12349423658) (lf 15369789635) (lf 15369789635)) (lf 3408215)) (node (node (lf 3422871587) (lf 1035947767908483116) (lf 3422871587) (lf 3422871587)) (node (lf 1495237412451287052) (lf 9150666053121420951658) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 69826438324327) (lf 819740903148535836))) (node (node (node (lf 106507) (lf 1117015861950873696) (lf 106507) (lf 106507)) (node (lf 12819226791) (lf 1008926169741606964) (lf 12819226791) (lf 12819226791)) (node (lf 48934106587207) (lf 936849886690279432) (lf 48934106587207) (lf 48934106587207)) (lf 2039929)) (node (node (lf 10403094675) (lf 117653515894824) (lf 10403094675) (lf 10403094675)) (node (lf 434221) (lf 981902372551442496) (lf 434221) (lf 434221)) (node (lf 69825498701903) (lf 999881586957287446) (lf 69825498701903) (lf 69825498701903)) (lf 3326241)) (node (node (lf 2214830101) (lf 1026920777309929516) (lf 2214830101) (lf 2214830101)) (node (lf 7896134315035445444742) (lf 1117021358502264908) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 130307497435301) (lf 999903583229689918) (lf 130307497435301) (lf 130307497435301)) (lf 3375461)) (node (node (lf 55528894308389) (lf 1144040757645852716) (lf 55528894308389) (lf 55528894308389)) (node (lf 16040730831) (lf 1103472078591655956) (lf 16040730831) (lf 16040730831)) (lf 140203773485231) (lf 100064618266668))))))
set_option maxRecDepth 524288 in
private def p24033 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1df43a647858f521e6a3b9c7a90f211d2e3d4874a8e831ea43a047718f521e12359c7cb0d65078e3e581e28ecb1f2c3ca47518f961e2a397c72f0ee51cd639787508e671cbc39a42ad8ee20ab238dc7a10ec91bf63d086fc8e071f1439947018f8a1c0a31bc7b30c6d1ace3d68636855b1c6c15641e38e02078a007c6b3001d01be068805d00dd39d60308e749dd703e4743c05f1d0d39462788e509d5701a47554e37811638da71ac08b1c691a36327868c9bff01ac6ff43c9811a0f22051c0870145027e043809e8b0719442c1422780d2089a1e5c08d07950f3e04683ce845f01a4117422b80d208aa114c069045108b6034822c848f022c12344758ca611d21c0c06b070104fe033813e813b021c04e40a1810e02822c0c6510b01162632885888b0b19442c245878ca2161a23dc65308f511de329847688e7194c23944798ca611e203dc06500f51a2e327868a9bdb02246f64173811205ca1c1c06b07050e16035838486ff01ac1bf4ee98cda1a2270dc3331c353b9e0258e0e9bd301a46f44ee585063a7a75dc6fb037901be75d806e9dc715a40174e9181a63a42770c5c90c513ae60cc806105863ae21c3c06b070d3b7e295852d1dbb11442714edb8bce1ab2396c7710e593b6607f802e9daf07fc6fe4ed586f6128a769c27d0c1d1b6e032804b00f5029e36d80a69da303bc1fd80c49d9f03bc766c3fd01891b963d086e49d970c840de4ec9884e18a2763c0c501c203ac0c64ec58e6e1afa73ac2651ce93a3639c87458f8a1d12740c08b04e203121e6c08d07991c66053871902510f4604683d0852b01a413980c4840b081417c82949cfb0ff429740038586000a3d7c0b105410c2e34d830a8dab1b54053470d8f8e1ebc31b46ef80ba08cc01b806e852f034411a825f0005002e19082968007017437787710e1a085c00580031cf91bbe02e86c70dde3a32358c00f014e3a0435847158ee21c5239fc72f0e7d3b0e0288ec183ce081a36bc6d7014d3afe13b86209d7b038414c4ebb9d2a06f2361c05d0192024c03886c30d9d3ae607c81269d6f111427b84c89d6b13dc5e54e7180d239c2759c43f08cd090604182409d6308e438887be9d5f1d4439786d29d5b195c27c87289d5709cc11347118f521c4235cc6b90eb539c61398e709d5310e429e4ea78cae1a0a752c7cd0ed31f1c3b44ea38a7a10e434247bb8f7a1eea36ec6dd014d1d563e387549d43198427d86a08f931f2c3e48e5c9d3f0ffc0624e9d881614aa74dc1e5040d3a664b88e9785f22662384c7b50e113a5637d86c38f6a1b0a748c061046a3a42749c05f014e1c640974e91806a01ba366c7c50d993a3e2b98e798c6e39e43bf46d98db2029a39dc7b50e753a360378001024d3a2e0468e8987f20312375c7b50dd51c6637587b50db11ad635a87188dcf1f0c3734e73814e39cc35f4e7b84fe01a416682268e0b39ec3824e87832e049a742c27f05bd3a0e3e187048de71f1437947378f861cda740c7c50dad39fe06b81bd014e39cc37b470b815a0a62376c6ed0f421c2a73ec12700de1b9c73dc7c30d7d1b8637c87c50dc139e63e587ac9cef16b43cbc7cd04231f1c3cb42098412005c1084e7583ba085a739c7c30da939c60f282268f4f1f4430b86b78d6e1e9a737c6570d7a1a7a736c0191cd700b41034e05809a3812734c4070a5d37d632b8df49ccf17b435447298976105c71946bb8d761ca20f8c1ef03e21932677c21519dd39962348e638eb61a1435cc6b90f811af635e87c89cc304dc16f4e5f8cb21a0272ec6570d41396e3dc871f8f8e1c7a35ec6bd0f6e1a1272cc6570d09395e0f5802e9cab198c35047238f961c8a728c1cd1ca1394e0dc8e51823a061a727c44509913936329844909e2047423a4e4b931e392617c89669c8f19bc3444e45854e085416247b18f6218da3abc7bd0ead390e33586a8841701541054e418ea61d9e3e587669c7f1d9c3e587b69c7b03ac14c46898c9e1a2271dc6370ed61ef43d8475d8f961d7271cc2f105e60ad41234e3783ea09f41234e3584f2091a3d1c69d0c2a1f243e587a29c671a0429d84398f761ef43bc442f885e02c421c4e318ca2160434a84729c5f12ac716c43d08cd38ae0f481e705e938a617882f50116079c13d82469c170ccc7054e27811a100419983d08e571f0c3954e2587223252711c06b070219e41bf4e218e7a387e3d086ec9c3b02dc05e802e83d707a40f5864c893f19e424f806b08020e0270dc06b08020dfa70cc06b0d1219b433783869c2f1884314827719c3102c0624cd98c82191c2504cc799c2331c2438cd88d1b19b43464e1587ca1072709c4f90a7d384605580b903a91a3e327868e9c1f0194073807a9c1b09dc3064e0b811a10041e444a5894a190c24f4e098a8e1a5a703c5430d2d3806046832d1c0114a61fd806b07420cac1c045258a5203042924e0580ca03a41d3807a9c0701941fd83a5070138061fc83c89bff0fec1d2837e9bfb1a0c2b98dfb8f721e063e387809bf30edc2664df7884210a40624df58d061a7c6f9c7b71be31f2c3e44def8c8618f4172868a9bdb042c0b94bb39bda2e4c2568bb29bdb12c425b8b889bd71974342444f889a113c0174de983da09e41174de789ee379622284c69bc7378c25884b315b1378e56b84bb160137865858b1d095e2b726efc2150471) (q (ReplayFast.packedGroup 6 0x40fe3dc87810ae140f62f6903b8ce61a9a81cc449206f19f432647bd875e1ef41d950358c660afa819c3452063155c2b84e5b868615c2317c62f0ee215cc31586330d06396c15f462f8e421efc15f862f0d0540be27c902f0c6218b42d687970d3940be27c82a3204d013e34a8189030e013c04f502d8ab61602815c5550ae20f6c814c74d0f0d3e0e2c1858100b23e0a813c4f9098d40962e985590b59408e1a88359005d408610a8d48a03f357c65f824d1ad540763ae848e9ccf19cc733501b8822185280cc08d011213ac27050178892143c33a84a09e2317247885015868e18de31b8ccb8eb6119a664c5d10d3d329e6658cc902f2329a804c4e72011404e2e886a8a02319746fe500f810e0224278811d03153b5633c8ed4a01b13b47b7500b8aae15ca804c08d011214242705007876e131a802c08d011213a422584e2a007004c800c025040d3ffe3e9877b0a7d3ff6009802504193c46046808b1e213fee3e08dea9ff3143c2a54ff789f2132276ec08d01123b727fac087011213bc0e781889fe71ae42344ff1816a02a414e4fef8bce18927f6c66f0d153fae13c81ed04513fa6029809e9fcf19340fa82f48dbb020c12e86dc9fcb079411443c18a5a02b421a437187da0ca41b88e8d0781021604283ef0da93f8e29a853919353f8632f869e9fbf03ac7eec1a701893f6e07581a901893f6620483849faf32fc01d8cce8f931f243db4fd58af23f4e6fd86829f8f019c7e34fd188a23d822bbc5570aed3f3e7df80c501120bd27e6c6171f971adc3df4acb8aaa15645654ea59d4a13227e4c3c90b8d3f1e03584a49f8b065c07c81629f8709d414c4fc18a8a10c26f0c0431bc13efe045827b01891c6602f87189f7b01640174fbb8aca3ee633d864c9f6f030c0588229002e01ea7dac1ab020a04fa7d9c40707093e262008f889f6309cc14e4faf8b5e3eb6182823f05dd0a8e3b787d30eda1e142ea85ad0c561a7214dc2a3015e0a6a7d5c2af05dd3ea6023809e9f4f102c7064fa58aaa15ca7d1c43d095211a27d0c7510efd3e6e21e8f9a9d1f15547474f9f89523e7627d8ea10a7a1dec3e94f9b89523a842348f998eae1f3a7cbc4ef0a953e5627684729f27114426f4f9184f60c6a7c7c50707953e3622584729f17172434b4f8986660e027c3c6430d113e163be879886cf1734314435d86ba00641b34f83865a0d7a7c0c4e9089611d27bfc7550f0215c431884669efb10f43aa84669ef7112c23c4f798ca21a5a7bbc67d05b93dd622484769ee70d5423d4f71884e1542197c6470b06160402c832f06bd3dbe22484749edb19f409b82dc9ed715742df4f698eee14ea7b3c67d026e1282718c3551c613d963dc86849ec713ac7b0c16b09bd3d7e2b0855f005d3d7622584dc9eb7190c26e4f598c721a5a7abc5f50be603140e4842d0a993d562fa80c4839307440e480c49ea7047423a4f51850618222dac6090b6a1a5a7a7c55d0b053d363a5876c9e97079c1234f49810a01fc7a14f47810a020c79b4f458f761e627a1c41307b93d0635182f09e7f3adc79ec76b1e771eec3424f3987fa10b40624f378aae16c2266c43f09993cd600a8206812706f477e80929e1303b478447398d9a1ce2766c1a901da3b32799c6e70d9535c60be80928e5b158c2df43098dba1cb41844d6f89de06326b6cd6f1ae20e6c6b64d6f871e0e546b744d789ae37b2798c0931dfa06fa037c321032601ba797c19d0586049a796c45109ce141426e4f2b8656126c77b4efb8b963bea794c03700e53b8e2b58ee29e4f021c0c54f2589e21a5a791c50f0a910cde19b83350c993c86198835e9e3f0fec1c04f1d889211ca78dc5f30d4d3c6613a8e3c8ddf076437782178e0a085a78bc0670362031278ac6750a1e1aaa789c55d0b013c462f385c29e1f09dc14c4f0d8c3e1a5a134c2690db13c2e07584310866187c7044f098a8a0752783c31b1e0b0abc17a4f0384ea06d47674ce1836a3382780c5e901893bfe07e813e9dcb06c40338ee49dfb1b3437c4ef588163bd2670c28319c13bee2ae85c49df317242e24ef7880e0dfa77ac6a51bc53bce1ec80949de30fec1bf4eef8a7206fa376c6ed043d003e70f800e9ddb0fec2184ed18afe1a5a73ac32b06bd389601683609c33193c34b4de3850618326f0c46502291f2e71582068dcb1b9400747c786560e1a0cdc70903351f163828e748f87102419583808f7b0fec1c347b58cea1a9a3d9c6a505060c6a3d8c767098d1eb6071809e8f530cac1b1433186620cbc326419b83360fa436c47a18cea143c35342e18ef614ea16cc2d90c8a0b8224fc49f0941002e130800a8d8701fc361479f8c9e38623cdcde31bc11e560358ed0852f064414b4791873a3892039c05d00e501c602e807082c702040b1421780c2085a04bc07f012d0dbe031836e812701fc04943bf810a0efa1b6c06306d90dc603183708437018410d421f80c2087a10cc06104310876030821c825f017c097412980be04a2095c05f025504b602f812c824f017c09343bd810a0ef204ac07f0129026603f80988f1f104c1ed43c1810a0f023c5c7bd0f611e0e3de878e8ec31ef43b047278f7a1c9a3bec7bd0f051d1e3e387468dc71ed437146d58f861b523a1c7c30f3d1cc63e187428e271cc4389477b8efa1dea3b7c77d0edd1d6e3be875a8e9b) (ReplayFast.packedGroup 6 0x30ae7e586148e430b0c14b45a584ae025a238c06b00ce191c32084a686c70d8c1c48021003a004423884ef09da0d7c39081230b491fc632d86848e430074008812300d601943908c5507363342390c395071a314a238d0a108e11696035806518b2335c1c78cd288e311c427a806b18fe315c2d2814f190e1c822d2c14f0a9d0d8e23884f506c6169463f8c570fe230ac62e8549029e316a62ecc2b09ea3f1c032839109061524438814f18d530ae035806509ea3f1c0338c8f1922317429984850a9221c23f8c7f100d6338a3f8c4f51f8e01a403383950726354467e87f11ae9169603385a518560e54680847106c61694615839518d213d47e387f11af131a60348d56985701ac0348d4d00d6019c67d83630b4a0e240358c691ada30ac6454c698b4a08d42388c6f214213d47e38c6900d62f9c66b4c6f8b4a01ac1b1847109ea3f1c034806718de362c67a8d471ad21fc624682350fe131be035847109ea3f1c0348067072a33cc6a28d6318d312143f845a580ca320c2d2847109ea3f1c63d909b029e31bc035806700ca31a263dc4710b4a13d45f3c14f0a9516961c4806b00ca2f9a1b1c38900d601941b18c570b4a2f9e62a8be718b20e346458c528b4b0d8c62b83890b4a0e3c1ca90a51916334a62bc06b18ae31ec66b839d19a931ee1ca839319bd315e035806518ae3152635c53518d531a662e8c69090a14d44384c6f80ca120c438853518dd0d8e1c480bd015601ac033806506c631fc64c8c7d19022fbc1c68f0d18f6322421b4c9980d6428a644cc891c12057263fc06b18fe32641ca83931b2532666c5839d1b110d8e1b18470990f01942a1909b0722327262fc3010fc52fde6d5839b1b890d8e1c4806b18be0d8c5fb8c3f98da30fc1cd8c3898db0e3c1ca8db498bf13d41c4806b0d2e053c2a5907b20e6425c3908c5f0a870e542a14c5fa16e316e27a8fc700ce01946368c9918be14dc24688708e43338c27a8fc700d6019c0328c6919223f8c62e848510e1150e1c98dd288e30e2462d8721190e369c1c9838f072a36a42388db30a8636ba6d4cc871b4e316c3908389071e0e547038dbd1b51381e1b18c3a9b7b0e541c783890d2e32246da4da9872a0e4c84f8d929b4f316c3908c87071201ac7038da907360e746d390b91b1136a603583891b1636f41cc90b91b51381e0358dc5190e0e6c39090850a860e240358dab1882322e34b8c89817a02ac84b84328ddf08cc3774c878e42316c1c4806b00ca381c63f8c891922323c1cb90b9190d322663f80650712322464c838b2172322a644cc7f00ca0e241c8838d2172322285dc7c91d4d42e6238909f829e1542238c021002211c41af4c7f80d6019463e8c81072231fa703c721213e426c85b838906c602ac05e8433212e381a85bc06b00ca42d685a8c9497ef01ac0328bf717e60e345f850b5871a3232859c191038542a62fb86a886c7008400886530ca20d8a84fc065194541ce05d80ab054120c60b590688fcf19dc83947218fce1c84841887f00ca21a425c8ca10e42420c43f8869097220c41c4802100220d7c1c78db490631c84841887f0fce21a425c909e8fcf1c8462d811d0fce0c044184ce39b820e746e24c5b8b4a316c1ca8ce283c315140ab41df83c2077c35950998d021acc3db4c5798b20e4462b47218a6242643908c5a800f1cf439d8e1f0db2001c09447218a621c8266dc2150fe51c8684190a919b508ee3908711047542c62ad8582a15f191c32084a298f331e463b50ad8fd206ec42d400384d6000a855ce83043142a625d84b510d6047441b90a786021fa284cd099214e0e24035907b1b81429e1ca8cdb871202f405590990862374a2d2c06b19b516862d286410b41429601080110ca619441b18c04a14736641ca8d8ca1430e2483d46b98d0e1ae4717506f8cf241ba84ec6570d39426684e839d2132427e0358dc4a13b103c841909d0976218a84ed09900ca01ac648509b80ca328284cc06507220e4c6505097804200442e68360a0eb19cc83a509586520ef2849c4e90d2d316e0328c5aa123019c0328c628e0719ac34546c18b9a16021a6c34d0e061b02847c5550ae11ce639c8094a1170a9c845508d904207fc4295083a10641f4344507f817a02e403580670a5a41fc295508b8aaa3e943338e78a11301ac0338449094541f605e80b90cde41f2841cddb2106019c6815083a106121c84250878cd61a22842c06b1b8d3186035806700ca327c63084871925420e033806b094a420642682f9105941fe22884a2a0fb19ac296507b817a02ac218485190a20be441850798d3a0b8617087d298f308c463c507789d605ac0c3507580d601a42f685a49a2301a40328d1118dd41ce0348067062241c615782e2a0df01ac034906d8ab6168a6b1c06b00ca31f411a8d62a0d7005c11345bd8b7616f42ce5069855e0bc2833c4eb03194196192838d06d9418e0ec826d043141862788472a0bf38741c0505d88120e0282dc5630b8d344668882351a1d41662fc85630b39415e13c81ed1c6a172414e5055865a0f22829c6770d5141460f8822686170684137830aa09f065c07c812ea09b0cec326504b815602a41968057005d412626c8e0a843f099410f504781ba01ea822c5491f8e37da821c4050b6e0cec1e55017a01a3fe40a09016a08301a411480250189))) (q (ReplayFast.packedGroup 6 0x234227847308ea0cb408c802ea22f2354460511581820c6a76cc08d08e611d41968ed8975b13ec5d65113865a11ca42fc08510bd211e04288469c772c5c5958b1d16162b1421f8e3a9ed31da47b44b2385f22c8a888c2a7057d0f4601083d0a21f114c0175103887e440a886c1370949442e17c8b18a2130be458b50f185f22c4a557caaf21e22a52883c663060e1a7a882c1c70189440e34287b90eaa1da423484cd021e05840c551018c561a021e8c0bd07a143fe33c849c98d70cec63550fd84fa1ab287dc1f503ce160a870ca5f21c2299a87cc8bd05fa28aa87bd0e3213f427c3e750f588aa00ba5a7c4b709722d3a879c33d205938ee6f382a70ab238ea635c32d0b0118d631a846891ab0c0417c88d4918331ac46050e1a1c229b2878ca891ed62aca877c7bb0d0d43b63dc86869e8b3d1481250d9881a1852850d0d9214143ae182816105e143a62ad902ea1cf0a9417850e584221e9430a50e38cbe176434e50e194d23dac5304ba383fe3e925cecb9d1745437e337849ca1bb03bc15050db861e0b72817c66d0b392cb659685d9164d2346468902e973b17645ce50d986020be446b4b598baa177c5ac4b9f8baa177c5cf4b37896212ec59b5027887e409a71fc43f204e195c71f50d788aa193286ac66b1e35390621f8e410999434e5428a9115562ab421f84b7204e390672084669f0b155c7c285709eb33d6478d50d19efe1ee2867c64505e143363b38774a1970b9c0aa50c98032083271fce3f0d05431e25b846ca18b07fc3174c919922057221cc54108721a1a7c2cf850b61430e2e98ba08f931f2434250c18ab2177c2d950bf8ab21aca85ec4fb0a7942e60f3858696bb3964340865b14f92d5e5ab8b5ca16f137c31e8696a14b175473746bd8d7a3a82851cdf31bd5428646182fd1465427e3dd8ea6a13717647f0509186020be44664827810a209a7a2cf451cbd351e6a3879891b712d425b88da96ab12d425b8b54a10b0d147ea507b945241ce17e88baa08f40fc18088c785f2231a81fc8b520730bf4510502f917e3ec617e8a2c8fc31f847d84fd18cd61aaa5a4c4b5096e12a45a44c179fa214cc29c8c168fc30c0417c87e091a30be418088d0a05709f43054fe3896e12a453d4fdf834607527e8cc150a6e31227e0c4b5096e29127d8c7dd05fa2082798c0cb1e613e5e1a1902a9f2703440df43c187fa0f02636c0eb03a9169601e85a497ef31b45fb4f6b8baa40ba7b0c65320713d3e0e78f969de7033c7794f3d84ea3f7a6b8c03b1ae1002e06b800a8d8700cc3614dbd89d636f26b4c4e91ad11c560d787148a0706bc2814c5b8076316a785c0e71f613c261838e548f6706d43d94eff89d63f42778c1a91e113a6e2e68f4e9d23172c7b54e37808e411a26bc1af09ad16e62dc8e36814717246d480a30162028404f8db300320f3a051c5c91b520f341e58db30032028a6d4cda91c12027a734c3cd0796112c19684789c6b0f341e583391ec1382600b80191c0f091c06183ca9b8f1a5435386ad0c860bac26f4dbd82d613826d9c6951b5f05ac26f8dab8c960bd26d4c0af0162091c6d3c02d0795364e205827d0189362608e847899fb104c29d4805900a33f26bac6870f761d22402c2f905fe20126b6c7bb0d0535a60b58c509ac71a542a44d51855e0b6a6a3c77d0ae5351679e8de68f571d343d54cfd90460bec3fd4cf38c5616c2671c1fd1f49337e139822c99af07941154cd587923bea669c55d0b96160a668c6191f961a1a64cc04b1d35324677f815e81c7038c0504c8f880a09f42dd86089917102c0da86a50a55087e0ee821e991319d422885190939321e28c8f92990301540914c7f9b2236742d58d5e98f70d1c2bb4c6f860231ae181896e98d313b423a4c658cca196c3308bdc98af2d5c5ad85d316bd2d5e2ec85d516ad1e4633d855b0b39150e2a18c9d0f2232822a1c54319c531562498e6898a3112c26f489b8c9a0cc4438c567005d151e32b854690d30cac778472f83da38d238ac40309b214aa303c6070e2a22840ff88a88e2b07ec0fe88ba8c0f224444d82011125181630280c30c0d1ac62ec869f0f9e1c9c3c182c50c661642040c08101f2065c35846f18cb2155481f8682813b027443484b110cd027625b84ad10e102160338085013a42441ca8d008dbb18f431c84a68a8f1af434e450389b205ca1c7c2070b0d090612087150db9024e065809286c7116c326409d810a321c1b1810f00ce01940ab838f013a31b4042438f8a06151c1c48085013a0e541c78e071915140e04290a1190d02760428c8706c60274042848718ae42842a281cf1f8e213417e87e2813b0d8c087806700ca055c0428c87010a02ac1b1809d071202f4218409d81e602e40558065003a004429885451f8e327c0cf83f3091a315437881cf0e5e1f8c28184c302e631940bd809d18a13176321864b05c531560cf848d0251021662e8c5500d631ac6b98c6f18ba0d8c62a8c6901a6043c1c480bd015601ac034805b19c631ec6a68dbb04be3a4435f8fc1010a371a63dc021002238047c0835e810b067c0424c6f98aa01ac5fb4c6b98d601ac1c480bd1e16338a001c19d000531ae0358c4098d3019c0358cfa98bb0d8c62bc10f18ad316e0be80cb0129316633e82e298af0194033815698ab01940358c9498a701ac03486790b45) (q (ReplayFast.packedGroup 6 0x173419683f9076a22fc1e7833b079a1014713902f065a0fe41da913907520bfc3cc48bf8752277a2d9c181116617341da85b31bae3eac45f8a9b21a60d1c52a45b3830222cc1e68405079e030c58780c10d2200b4123833b0672389c2d9912b06360bbc32282270b4d290654d8a9114aa2a847cb8a40a18345044b550b98ac242e245fc8bf05fe27b27d5c9e105fe2a126ebcaad11e70bfc50248bf9c7e0bfc501479993e626ac4ff8f9713791d9621f85590bbe197c23688bf0f321f343c588f30d3d0f7e4ef8dd707be1dfc8189033068e28d21efc7670eca0f7a6ebca8d14a22a0451f8a9909f2103c2ef8dd693bf2a5c54f8a5b154e3e5c52348f187f20f32477c2f9224116ce1da8dc70b6644248b688f08b670ed46e385b311de0bfc32b89eb117e1ee475348bf8ab210fc3b482110e1a133445f90c08b6738fc25b82ff0cae262c4ef85590bbe1a143dc87b7042237c42d991070d3e08fc4bd83051f55371e58f8a27204e13e471f876f154a1f4c8b54a279b8e289a8b6d02709f21dbc3e9916b05f22caa8b5c5df0cbe1a723a4cf3b0e920f6a84cc2a72131458e1a38f7ea29f10fc2ab8657204e13e43b5876d0ede1e2c3c287d3054a3cdc7d68e5ca2730bfc4fc512185fe265a821c2f905fe262a81fc2fb12dd371e17d8964963f289417d8962961f2a0c547c2f905fe2662541c97105f628ca479c305054a0bba478c2f9163923be17c8b0e91bb0be458f48c78ece409a45fc23f117d230e31c863b0b3922ce0c088b2917f058415282f4916722a41e6425382e6094a1efc46d1506409c5474253a2420bca0c0c18104a60f7c6d9904687bf0f7c0c0916d04a6231c18083df830245b481f82538302173434a8691076a094c81e90431b6622cc1ef830111de2374479913911e10f7e1ef88be9167060412986950d22410c8a788b305fe230a6d9c6951b6638d42028dc69187230c17c8996918740f446182f9130a44e44c848c38b9a0be44c748b38d2a1a44821903d0b9a0ed41c788b305f628c2459d16b11660bec12c88b11e6e08fc6d948b39166230c6d987b9047e458a8b5c2fb14510e3e1c7896ea08719ac7e890d50d4e0f2c821833909be0ba43264e07847e3cda129c18122da234412982ff04a606048b68e070602094a8a4c1ff1211094e0c0916d0b9a0ed48b8916b22ea0d1c12c8f3704a6093c8a44259868e0962755c0171d5545d618188b2a2e70bec50f5171830245b445082fd12b145be27d869ca2db1a540f98db2a2d70c0c45d51698aaa19646fe5167854e199c3595165896e2a3a8b1c2111e6d3afe75f8628a2c31924714515f8cf60b7a8aec4db0c99456e4cb915985fe28c28abca03228f0bfc555514585fe263a8a0c2fb145943ee3978d50a09b11447b3503984fa0bba7c2c45109391d3633586a6830306048a790390e9a3e12451c2ff114540e63a68a5391420bec458474d89d63d6471a43df94aa25ac54d8aa1068e02442aa874d07bd230e52988b58cb21a0a1c7c96712ba44e44b44181871e36bc0c088c3118e22d27d8c9c705fe299a461c181060240e20c0c38f1b5e06044618f8585fe381e17c88a2918744a404683b51186228445f8f850ca231ac1e580c307f2101470388bd0bbe11b43c287d11fc20c1471c84d30d2d3e161da88bf116622ec1a385571f0a39de2b88253228d36be2758dae830306041808fb09ce30ce48264e07a162168431387911ce106061808180999312b425b8bb083030604637cc6b115b0f2c454c405228911b62ac85df0b5906061c79129076a060445684d305e60bd41828649055e11b42ab830318de25c44ab8663115217442ef902f12d122b60c08e1918dd1df6077829883030e3c1da877d09ce134c179830508da155c8a08347060625c44b286570e9a12dc1ed8181081a1f3466486208efb0e3c1da86970c7e0bbc2368557060a45041a3830312e2195c3a683db081a1df4454ce770d3d1df62e886208e9b1d243be857088db0c0c4b343c385fa43ea0f9ce071c1236a4397808d1c6a05ac0c480c301820f0c70e84df031638e40f986430282053c16f831a871f11b43a6838f2246231a452c2f90f3b0bfc4c3438f9c0e0e3c7048da9047e44a41da8a4914ce22d453184eb1c6a05ac0c485571e6e0f0c1fc818b0f320d940a6877d1cb60eac51b474d860240e4236ce07071e08fc1da846d224622b48918f8511523cdc3cc82ff0efa22943038c7a84b31e643ce877d0e9a31ec12c83de915b22fc17f88ac91530bfc454446d9c0e0e3c2365155880a0312236c23f076a0c047d8830312ce11b44ae515385fe264a8a8c2fb12d5453e17e830121f70c0c4ac4e07805200ac703438f9c1243ec016833b065a0e3a87dc3cb21f6387272fca31144e28a450f8a2b096e0d1c8688e5ea29b0fe42a448b985f222e28a5c65b1619452663d9147a0520f7a8a2c3f90c41450e17c8aeaa2830bf450f513f89ce1a5a7cbc40f1f2d44f61fc83ca83031d1c3aa8180964f1bc4593513b94aa2a8489cc3470de144de18891358cee1aaa899cbc909522eea898c6450d1144be1a38e2c9f0b22cc45d846d868e3e120c0c46d03020f7a896c6790b3944ae1578fbaa2530ccc20083caa24f192c1785125875201341d8512389d642de0b590b6a24305cc783511f895a239288ec33b0b01446e0dd8d1aa233) (ReplayFast.packedGroup 6 0x43ea6bac2b5056e00ba615c0891e4d2dce0e6818d01ba055a59ac6850cba196c55c4ac39586197459a4ac395762ad455c8ac31582104c5054b6b823a13c40c588cd1ca2005c04f4b3585fe351480891771315282e1db880a940b09c412349e784fa1aa24ecc2af062219dc7ac82e28dc30bbc2dc864c822b045437081be934f192c321831105b90f0e1e1844b09e205ac2718d69080640148898e4d0a5923ce19683ca91a3175484e43c387863934292481b8ca20ad42b0864c901b0edc7b543c3878643a4406917122160d5447982ff1036282c40e89ab11a212bc4ec48f386aa0bfc40d8a05141626f440e89ab076e2344207880b13b120364799171067a0d54406911905fe28244f389bd08260edc6ba83da901b12c425d8e4d1695202e27b8f691bcd0f0e8b890e90786351488c904306aa13e417f91091ed617541db89bb101a202c4cd88d1082e26bc33084af20f10f0e8b8835521d2362488c842f0786269c59a82ff13c626842ea8413097630aa59acb7316d62cd42ea8417185730ac72c49a78cae13e417f8fe1076e3dac6e6840f134d3f864dc872913350f0e1e190f09f5f15642ef8faf1fc145de1db8984a21326e450383b71dd24422170c4fb09620b8484e4b6b896239345b55175881e37328b8c4f1115145b61db8252a0bf173470c48d186b60d541a984f10ca211244688f6f0232417c337802f056a193282fc5610ab6417a8b0c1611bf1454e2c091610b11450617f898ca277140484e51399f9a3a9a895c5d90c2944862d1859f08120dfa88cc4f11ef317347bc4d89811a362420187150a56444e05f81b51c71437e2ad90dea21313e47b5825313f936266b484f1079e0ce41968d88a20713ec25885468547111428082a3098d43ae280869ca1d30bfc17c898ca1bf43a42d184050502182a85cc671055e0bbc39790b8a0c3043c0dc81869d5b0abc18882f09b5f0abc18882ee8123104c04883dc964f13ac0f98dae934b0cb41e748d18892437a1e1c2ff1402281475689a481472c9c1e7832d06720f0c051906111a1351617c91529153047423d43c387860f346a28695115123b618088ec9a8b0f0c05183cf0672444a5d6c4f917590f0e051844b09d20f0c894911307960fe4202833b1a8a3e043478151076142e61728d5091ab0c1c75048c1840207fc48143d184e6188a1e1c3c3164e0f4405183cf005a006446a90b91181235659383cf065a0ce4051906111a9435681f8a30a1a719ec2b3864c91ab0f0c46a446d840207fc48343c3964e028c23683cf065a0ce483083c29eb31cbc1774e5f8c8e190c7ac48cd85ea0bc413d824688db2c9c1e880a306020f341e7802d003211b472f8f1b0cea195485c88cca0231a143dc82ff0ed226344c58de7131123361da82f9119a232c45188c888db2c9c1e78019005a0c041e880a3202211b485cc4f12231404659383cf05f24042817c40f0a7540460c091449fa70bfc4c148d785fe2642236c55705f211b446b4f97855e3d827acc2230b4d397e276914c976314045d84e3b89662ec26bfc1fd1235358e6fd86809a8b13a422584731f02332e196805706c131be2ab820120212ebe2e6902c965f19e4326494983f62522593c0a31ad20e3c0518d69078511b632b846c96430abc18682ee88db3b5c44a43dfa1d639720c0c5cd18d5028e05181811f610cee2e68620830306041e680c308da435406083cf06720cec550831b080a389c817802d01460ed412382ef0c8a0f7c4528a5f14da299452e850104a52a8632782af0ce2193254dd0b9048d295617f89ca916b11144df446d814611b445a879c91e30a6431348b585f211b217bc2af05ed22ce7e99030914712c46a2446d8146060423688f1208e13bc2a4446d814629ac0c08a5f076a2984236903d14ca156445a87b90ed208446f385ad14ba17443da446d814629840c08a5f14da13e41da825308da29923cbc2fb12bd11b60c080a314be29b427c8e27079a0f3c06180c1080a0cec236867b0b3911b65368a21141e0c6c18382e71afd094e236879722d5028e4518253030222cc0514a5385f24302051c0a304a640f45298b2f16422ba41a38b2694a7094c81e80a305f22a6c89d8aaa94831e1c81849dd868a40cc3c3cccb0f0d028e0c080a311e2094c4ee83cc93eb05cc17a49ed887a2eba4eec9ed1ac627741c749ed9ac60f0c4eec4ef1eb1028e45180a2916743541e648a38b9a31ba3b2c38f0785153610081ff11f10f7e19c849c87870f0c529438f85f20c0445140a384a644dc81e8181076a0f341e780c301823c6c86a802d0056191432a8675071e22cc34a80a3048e0bd40b0817307be1d942a684b7095a1e6617f89d08ecb0be471d454d85fe15343dc8681137644241a38e408a9b1da42668a5487bf0f7c664913287bf0bfc4fb910313b90e3e72f82fb071d094e0c088b30d2a0f7c1e683f90a9a030c1e7802d048e00ac06082528b670be44c24253839e094a1efc8b303020f341e785cd065a0cec20283f91c4e0ed42d9902f07be1d943cc89f505fe27b44fd8f97075226924fac2ff136d1e6617f89f48ecb0ea452043df830222cc1e7833b079a101471385b3205e030c01682470b9a0cb41fc83b50f320f7c821876505fe0be44c84a5585f2262a1efc3a907bd277e51588bf85f625a23ccc3cf06760f342028e27205e)))) (q (q (ReplayFast.packedGroup 6 0xbcc178808b0c960ad415b8e3909c602ec05780c3225238248118435009e417c0a683aa899b2cdc2e686c11c7e0d641a8864b056a0adc70e83cb09c50f761518093098e13d487483dd151e195c17c82ff13061ca44ca44c782d613ac59384e087bb05ac59b84eb0b9a3e0c19784e28127276c58f89db21aa276c0498aab144e0a8c8608aa3087e12dc88483b716ba131c3b5876d0ed21d5c3a5877708d23acc808810f067a104c7a283dd0a82277c04781b9205a1a540c644c7876e2d7425b843f099a379c263816109ea40447a289df0f36437a5aec4b70b9a2d743b5876d0ed21d5c3c287771d660cf436085530c8216b42e886210d4e103427a853a96bb173421f84cd098e058427a91531c7e40f419e82a51d66277c3a98659217d2ace2ad8974955b0aac15486e58dca044a555c9db0546289c8608aa3096e2aac3248a83118e0cf43608aac918f3acc8848753076e231a555c2a313b62a8c5558aada0222036541880d22112aae2e68e3f02c22ab43b587571d662a0c884833d076e2ebc6e34a7f9c7e454c15a82b72045276e4ed88ee949f0a041134a4586f60ec2509c13713b1276e4ed9042940b079c50249db81262d7487484b705fe0be45da89db13ca284c3b58f3b0cba25ca509c2f905fe12dc21f8d45076e37e46f384c702c225cc4c484f5054e197434287b90e1a1e6c2ac899093cb0be417f898493b70be417f843f1d5a36bc0b0823f1a8a26141db8df90ed61db479d878519e526062ad858492eb0dec896479b966e0dec33c85a3093a1cbc6d545b98b9a42c224ac5cd0b11024e04982a3152212542dc879b14b229145358a89155610fc559479b81260a8c24a85b915221e6c58f910921f610fc1a089751d660edc3ad8ffb142d1e6e04982a3154516e65488a4f147a284c54a8a610b7229fa049c49502ea2d743cd82ff0126279450189bb135210fc1db84b512eb0d0420789da81270be417f84b712ea26c44bd89a10cba0d0420786850f721f043a387550ef60f84863853b0a8200ec0ca809292eb12dc17c82ff130a25d432e86850f721d547598341130525d621f897513022ace1a0840f076e276e23383db0e961d623cdc2ff13e226cc4d1897d13b612e42dcc3410cba398c75944958b720a8c548865115663ab44ec8daf02c2059424a913709ea3d345138b1f087e1e6c3bb853b1ca240427a6ca49146e297c533917514c12ace15185b915220abc7fb8a2721c229645598a4515122aac1db8341081e409c7a683daa1c32c7c877876b1506430488483b7204d433659b8e29119a161c00b869520bd2ab65ca84cd14b60edc5564ff7854629245368a3714be299c53083b709f2103c8708ff7219916e62dc88eea0bf061c0c580df013d316609b8c589fef05842e68e3e9f83104c7dcc5d50c292a6e54d82471b97005c016835e8b73372c756816116ba0bfc17c90e91a8a26144c1898b096e0edc1a08e40892b19dc18882af226e414c2f985b90a4e12543264e3f966e38a42c14dcd8ca2156c7dc4dcb96ba2ed654782ff05f243a46a2898513160edc71f4b95887e3fda5aec2a311492d4628c8efe969323bc86a4b43914a2a8a52aca5514d52d065cb84bb16812cfe14791388d63198c3584b378c9215844664a87950e2bca557c659154d2a8e4af8a9385f62882548ca91148a2a5425a8a6a95232a447e084bb146d2a4651e84b914c12a1e25d8ad494ef02cc8894749880614b200dc08900363da21e1c74916922cdc1e145379ba6347429b8dda903700a422d881a941735d4177474994ee282c3a44a77970a2e542598b38941712b425c8b429017022401288cc8e932d442558bb487872e2c2578b3e854739343a4908722e20d54278874920be10bc5ae83c30a4a0a8c5518a8b1ca213c408e8aa908ea058421d879b0eee14fc0dc818d1fd203745b9815f05ca3ed23a4ce4d22e20d542788b5d155e3de41a983cf07860cf43a48a872212202c7288a7715562a245058a7a94ef202c728842f14ee28448b64a7789e204746e68dd11b9629dc1db8b1e8e9329fc5388a4f15222a545498a3d076e196c25984110e912d76278844b1ad205ac271840311e52abe1e1917106aa0d4c1e791191c9a2abc217852505462a2c54390f11ca214ec3bc87bb16b93946209841714692aa6278811d1ca23fa40c54a87950e12ec2578a7a950f2914521c4b11471202e53c8a57150e2aa452183b7081e202a8bac3b7081e43328b9c2fb12ad45b634087b921821da486f8b1f1bce442e1db9109a2e62572508c65d0cb6284287dc95b05f62872866c53b219a132a86fc961150b0bec5114a77950a13dc53b4aa395162a8c878866d1c4e437a878ca57150e2aa452183b722e92a2e8788a8b09ee29f2551ca7914ae2a1c5548ab1154613dc8b650f189f613e453742a394fe29c45278a91152e2a4c1db82a2a0f3243417d88f4a02325b417d8a2e9fc309c4070829c9ed713c423d4aaf95562a2452c83b7155d1e6e3b4879b05f628b450f8df914491e6e4b5895d1bf2258a1e1c4f1078645c43cd844b1ad205ac28e88f309c51e6e1e190870f353da617882f3011635d2561c08901160bca3cdc2f909e20f0c8b88355023a39343cd90e911de3de456183110cee37343554f2782d223326e6c2af1d5a36240b2818d0a4e02c47f44d89862219dc4ec82ef0292) (q (ReplayFast.packedGroup 6 0xaaa1dcc4b712c625ac21f83b91252255a1dcc5570cba37ac3dc870d054a0bc41778161047e0ee23d2c4b706220aa417c82ab9326262c4b98557087e0952154c4b712c625ac3fd87f712ae10fc2ab865d1bd61ee43aa870d1d6611a415482ab067e0d24372424f9686094c03787a505f60bfc5a884b7217e10fc33a8a2d049e24a67568daf02c208fc1dc90ec849f28b45a884b7217e10fc33a8a0d0cba155c3408ae30f72093c386901907711e9617d82ff1686094c1888a0d0cba28b425b8ae303fa24323c4c2fb217d094e129878905f6094c8ac478991de25ba2ebc5ed207a188c78186208b6323bc54442598aae2c5c57583b7068e096473b85b08497092c3d287810422402c127902688330bec3ce43bb92521a1a1dcc76904221324813825d89ea1744357424184ba090212ac65d2131020678e876a80df3e7c03782f9168601bc0408255096e0ee475681610d0e1ee43b490df1d6e2c7a1dcd1511422095417d896312c2228c1db8e5c84ab0be425b816b1d5a0bec4ab89611bd610f43dc875508ce0d1c884408180de094c477903e80df377c5a18dc7096e024c0378c7b1bf60202101c7b9166902065168a111446289445183b7143d01be25b817501020abc188867713b236246a882cf028a052c104829b03f215346918c731a1a333469a8d2d006a08d403741f992b228b4511890d0cb607f45714081896e020417f89891326196c3c482bd15c5020625b8959103e28b45178a111446289421e84f711462b8c34083b90776093c10181f904aa1ee43df87b70ed2084435b875d0992409c30c848f0bae10640404ddf9686371c0b58ead096e377c6fdc2ff1312264c4b9865b087a155c84c4ddf945a288c21e8e392211371e129915a98f70c4433b8ead226e1aa40b285f30a4d2b8e34089299bf6402a3c4c4b70d0a1ee43aa8fa308d210fc6e347138f121c4c6ef47b18f621dfa3c3cae315fe24a41a3843d0f0e31ea7acc3050d413a961bd85a09aa30abc7ac8d508d43198422285011d4a1a82793c0291e4d3e7e8748a2684a7094c8748f9e9f5b0be45794f9f84a6289a78ec2a70cd21e2a74ccd6d05fe35fa6b6d14912e12a3e254912e8f0b3e7c8308f9a84a73d148438f1d1c8e1e145478e9909f20be417d90c1076e094c7748968951f39743c2ca8f09f238fc3b68d6d13251db617f90c121be155c1db8661088a379c3b5876d0ede1e2c3c287d3054a16c47d68ea0a03305848734f1da0323cea6a3c4f11e39092e2ab8617049609546a39026a18f0bfc519501185f240427fdcffb145d42fe17f8a249d330bec74c4a8f951e28ca813c5570b5d2c9659282fb13f14066843864f02d613ac80c866f1dba3bfc228851b0a2e138c7f3912907960abc00c874b20be02bc0a0c09f03120504251501989d605ac3a486430c96233417a80170e5e417c0f98a770a5a2a6c05882e5013e0b7c0a081889fcf3f9c46641f389d605ac0f984e08e9313ac0b58f6309c629dc3a44fff92e23e6c4b04ffb85fe26527fbc2150b213e46290837709493d3620185269e8b024c7244adb947e0be456d4dab9b563d12724ce49228a28a27a2cfd314393cfe17c89629b570be46d54e419a8a28b2703c3b7068e3acc720875902c21e1470382f49e77410c58f4797914a1e5a735cd452181398e17c8b1e8f3b1e745104e4985f6392272ec2f9221138fe4c282ff143d24a64c581fd125138e61a38a4099a3270417d8af0903700b440d4b958b02016410344c78f5a3b340c442b7816214b2049c2b70126421c26382b695d3196c79f4093856e421c0494a8385263342463c9b705f62ba2345c0c10869024e049868b2181024e049868b163d2036148828f12510a8e4f182fb1629024e049868b144d024e049868b1505024e049868b05462a8c898880d0952391c86f480d89f2231c5ca833d0f9a45ac40689df175e404271ac4530c9938be1478cd09c13175489c4b95887e1d543b4846708d22e5419e810f02c243326e3caff05f6273a6d5c2fb12b536a606586cd1ae11a2e15b90870d152aae82f805303151a2e15b8da9098f05ac2638a770d1644c454d468b82d60adc27584c7055e19c44668e3f002e2aac345905e9b5343a415b82ff05f22a3c6a2898b09f226146b6c3b704a63ba44c84cf3a0461602643c5d5220d2ed6735835e96bb1cbc59bc2cd05dd1a2e0a7868a964f2a6c05681a7009d2a6e17a8f9105e129fe148861691a30d642c24729862242e21eec291051e24aa15bc2b721aa0a8c049816b0e520adc59b84eb153623446438aa3096e0f7427a90112212104c29d90df0eee10f43aa846908ce043c19e905f031601442c243dd82d613ac26f901909c2192c71a8db307ba02f453f48d19536024c0b58729056e13ac32884c709ea1a5c55581b915064304884901108263ffc4684aab94ee06240278087015e02c471c8f071b523b7a54dc2b7144d276e2ea86630d391e6e32b88d11ada1f3a15bc2b711dd1d2e18d8e388e5313ac7bc44cd88060f2a1eec2f505e209ec54d42b7812605ac27582a3056e321c7bc90e9114a12dc17c82ff130a26544c484130cb61a1479d87b90ef21d542a090611f450bce1a08e2e856f024c0b584eb0546194426384f507ba133434b90e9056e0c1445284b7151e397417c82ff0fa626144ca877b19f90ade275816b099a) (ReplayFast.packedGroup 6 0x76c3b3424b847e094c12582ab12b1092e11f82530496381c17f9108849728946378aba83f33ec412980f7047e0204405806f083207e44e0423f8e5201bc40584ef0cee1f9c89b851d039e19a20fcc557135a25e41db8deb0f721e043b482111cb63cdc4ce823f04f60bd43b6916083b7143c33a887081ef1e243c380f70102076c52982fb05f225c4852831d0e95076e0fc879d087e39040ed89591332195c72c8ae3057a3fca0edc24b218d03de3c3808107761e5c529880b00de0be40ba82fb0aae1fdc3fd8963087e29043ab8349067e09ec4b0865b0d022b8c3dc87550e1a11a40ed80f70dc90eee04087870776390448088c7918e262a480c2ff144a231e7038e3e8777288457b898704020eea3c3c08102d6094c17883050f0e1e268088ffa8f0f1e243c38a528f1339043c3d0a5161d07e658c8b13162a17547378e59060a1ee40fc82ee8edf10fc21e8afe8e9717547e68e58810302048988b488a170abc325806f09de05ac7b184e30a1602343a580af039e013a3b5c50f1e9d1d5e4ee895a8b6314247b144c78f9e441a13dc4ef0a1e1ca43c4904483eb173c34b40938a0a3bfa040c0811c8e2d22040c093010229540f985b103ea381c8ab41f593760bec57541f380de13bc0b588cd002e0bc417a827b003e202c0f981cf098e1542040c1f502c205ac0408fab1f62375c3ab8b0705f6274a3abc43f0a0213243b587571d660d1c463408183ea05ac3c380810ede381c72e8ae08edf2bbc17d89be8103155c0fa8161088a240428080811c0e13243b58e5d0ede24a633886888edf2ad478e8a1e810302047ac90b881031404222808109921dbc3e98f0905f625e2040c081144124064948e0715da0bec4de478799a2398c3c341f580de13bc70c82f1119a0bd459381f51bde2a82477c16514ed22d617f8a38914b02c42974729862a059417846699e721542040cadf15ee2adc5778df90aae020228ec3130bea1aa212cc1cf0aa1024e129851d0cd619a439482530cd6451c04982fb04b119a633585b08a3b147434486690e53272c5018e07137519a6344914711de14743448a6b1c0e296228ec2530b62094c394851d05fe27844bd89c1139e26c42ab82a70cd210f480a48a383921542438c4ef1eae1a9a3c4c31321fa0bba3b6c43f11691d2621f8445171514761298b1e85530c4c4f382ee84a701bc27785091b7a36cc85b414189622e1a037cf451f3e01bc6a2806f218103ee32b8ed711f901be28e8e4d01f614740a08253055e01bc154874920863a5c27c876d096e22923b6c2f9055627623a4c2ff055303ec28e814104a60abc0ba87490552257a3a4c0fb0a3a050403782530f122c3c17d8a212216453a0a0ce4d0281147628e82530aae03ec157874920860bfc35084b107bd1d263a4851d04a603ec157876d12c6258425889008edb147412980fb055e228c3c447498e921474129855701f60abc82182ff162e1a823a4c06f0a3a094c07d82af02ea2a8c58782a90f121db4884451d81f60504325816b0e923d8c28e84eb09c604742788e688f9319e432685658aca21c23c2c37b09ea443237ac4ad176d145e0b582f08997140415640fb9f3e094c07d86f5096212dc26582ff13a639344e344cb84a61bd425b80fb0a2e155c3c286571dae0bfc2658e4d11f9132e27c8699097612c42618b170a4a267c8b8811d067a2aa41a789af079e05841db84cb057a33723c2c2530dea12c407d896b05fe39341ef46f58dea351407d46f581f6094c37a85570cae3b5c3b0c2f905fe23e237ac96b1c9a03ec28b82530aae0bfc3508b0f1d5a05842bb83de8d430f7c222825505f225ca1efc2f91311092e2ea824a855b1ee43db87691be20f7c26441f9847e084481340fb84a603ec25884b703f22584726895e83f3094c07d81f91c9a12c486f41f984a603ec25b8a9281f7430407d8e4d0f09075e32b87c881f7145c1298ae901f63ab40fc81610aee258207dc2c10aae130c5458b0f0cae437c516844502ea1a8475081610f9a1f3c466870d0ec2075c07d848f055a1bd47e241f985f607e2574c51704a61e144518900945b0c141788a1182c215da480c4f112c2255c27b8deb0aee1f040b0877b1ca614f2451ca1105f6288c88588a28f0b145c5518e0722111d9e4e0897b139e1af621e82548a2f1af479d816b08a23bfc27588cd09c6145c6d346bd84a61e1457486570d7a1d9c51689e10aae240235ecae90f0a410c129816b05e20c1417f86bd162f12c425b89be8d7b195c17c86bd13112ba6574878492033b5c4804a2d85fe1e165168784951340743db478595122c7c34c825302d613ac17883050f0a25844af84b11f3a41847ff478582d60bc418284eb05f6437c3c28a20942705ac5098efe95d325ac3b39042951325ac516cb1f0ecf05ac3b34a138a362a6a3b3c2f10ca6112c6b487490d463f9a2bbc4b115d1132e2bb83b70efe1d9c26549d9930e25e48518f0892d7094c037896b1bae12dc4ec8d6d0775276625b82ff1afe0eea4b5c06f12532bf43d2c2fb13991e2e15386630f150ee61bd83a8828313ac0b5806f0c96191415787491ec6138c76e85170a361d2c05783cb225200640a0905e849f114c7dd409385f62bea037c06f0126392c049806f05f60bfc514406f9f3e01bc5a881751686094c12787a50cea0ee417c84b71426))) (q (q (ReplayFast.packedGroup 6 0x1f740eb83051ec60bc4508882e888f03cc223848e90e7214432a86850f821dec6a58b1d10821ee43aa86431aa21f744398bab105121ce33f806700ca3e8c439853c9aa30be46a5c84110a219543218d4b10962eac3f04d4b8cfe1a143dc875500ce01947d18c7b10e7043c43948418c8a02f405c806b00ce21048408675094a14ac50987e090e706e48654841817a02e433e867710e614b442048738cfa19dc43b484180d601a46aa8dc319de21cc33d88411a6a075a3f5c11d0fd535162e885a09a6b01a40338d55058633fa691c30503ad1fae18087ea98bf3d8c62f4d1d823a317a677c58d0a8d2a260eb82c315121fc2437c33d081a0eaa3fbc8510fee13ec27c886e8feb33bc3fa4d0d80d601a427d848d090a22243fa82151a95337608e90a699a30d543604ccd911e13ec43a4833908213ec4224827867a209c1aa86f1106531ee25b8ea2894f19d4035806708a214642534c738c2e16be7e586828b2313a426e43ef8bce3a42120ce591efa1ee20eec5d90cb240942ac85af225644e41f7859103ba036c1204c6f8b9a31961aa902c90ff11f404e886b095221fa5e8c59910152a4e2e48a92975713c47a945a5819a16925cac0cb1ae12e3e2748f8c800f017c0034b83832226f25b5c25300dd2d8e33586a705063f42560c7810af1180e33986030d5108fe11f8ac08baf17342eb8e6696a3015c1af4b4181da3a7a59ac5f31ea92c9e13b8fda963b06ec29e4b19815e02c43054b13817e03043054aff811202342714afb97ee3282576c13b05bd24c6454893095d704dc7b3864b1eed2ba632186450219006e044808b016602d4783801a81bb037404f4add8abe0d4c2c04ad98cf6168a56bc02f02d23da255dc67d1c6911be632846e956f34f465082331aad2abe2f582710c49060e0c184ad09722b5a554cd33197e09446af4aa380f6055a550c11d1f012a5e2e6850a952717942e04a878cf2435a53bc08901160bd24dfc08d137d29560da82f094a722a450b4a4d87fa14b2520c0a9016a0a62516c5a101ee386a50bc451206d27b676f84e093b3030c4ec427184e209dc2e049ad935a3de24f3c2f922e523be2ae8583138223ba385c0bf0e1527864638f0e935b13ac277806f1d3626b4760855d0b9a27024eec5cd0b052766058829893a700fc77949cf8c9207a45ca49cd80523cd24e3cc9f1aaa08d46bb49c180b216024dfc32d005d26f60798128935b15742e685c10b8a17a40c083c886730ce41e448a5815a22924d4d07f1f8d267e13f822892f70a0c3074979880e0e023ffc2e305cd0a5e68e8ca11af2340414b8d568e931d244f68b8e82cf059c26f461b8ffe18a20e3c165061e071c30d496b8cf622a4326492192420be4487496385be041c32649318cfa435a480c9a3096e2672477c55d0b8a3b042c148a9856222a246ec0530f5912d64d489f1096a272a463c0af0162183a45acddd1b461a6c6ed48a9856600ba451c3fd08612206631848d192921ee17c8a7c9023328c6818d1f1af60a5c6ac480b850208a23ffc43107fe188a3fdc8dd152d1fde440887b09ee21da3cec86d095221da3cbc2e71b311e1e6418d6b046a35223b3c67d08aa0acc32643219af636941908d1e8eaf13c4227802f023211d2340c91905f224ca334c6810cd22d023a5c6a105f22a42394c13302ad1b960e381b68d4719f473046a18d422b7457d84b516391a8654384b9096e2b62340cb63175612d45e84669897212dc5a9461b826606da2d8cb61081e2e0a080c101020619320e6c1cd2209142e328825288df19645df44198d063a9c55743bb839e43642a7431d85f224c2174d09f21390aae17c8aee854b0be4526425389de1a5a125c407076107e60f981f9097212b445a41f985f6060a0f9c1f3097212b44cf41f3937e12cc4ce418395aa12cc57740f78cf2167a040c08100de13bc07b864b1ea503de07b808100de07cc0fc824b0306094a125c0811c9a092a07bc06f010203dc0f9427b85f23f4a0c1c65300de13bc80684490cfa04840c18472849701bc0e7824a84ab155c72d41839fce0cc40c18f7106c1094e0e7806f09de152c2a888ef084a14ba0fcc06f089605ac466802d03f1092e03784ef023a2dac23d818d1f6a2dcc7f441f989de35a47c784e283eb02bc056831a81ef13bc329869701ee07d43218f5283eb0bbc405806f09de147435586a9048e144c30d801f114503de03784ef01ee192c1748aa908e503de18a831300de13bc3298697101607d40fc847501ee060c2a585511ee2425c79c40f7862a0c4c03784ef119a3f9c00f86a301ee15220fcc1f500de13bc80b8311062a3c9c09f846f039e055c5b98fa9031907d603784ef115107ce03784ef0102194c0fa41c98a92154428981c881f70cac1c140f7884a10b47e740819cd62d0c2ab80f7055e0a9404080fb03e60be42ab81f322120d1c17d896312ae10fc32e863683e707cc17f82aa83e728945068a1f087e197480a40fb80de13bc31f86970c9616c428540f79cd603dc07d81f303f2092c79f8e0705f22572125c2fb03f303dc07d81f3118e03dc07d81f3120103ee2ab80f701021e7417d89cd01f6257a0edc275063503de07b808103f2076c735423f85f2285a0edc23f0e52094c405806f0aae092c13d843f1c0e0bec88482550d421ffc0ed427b8aae01bc17d89631022) (ReplayFast.packedGroup 6 0x2c9a52ac1af14a9314633985f70b3d2c762288338953b272463c8c749393272411a82331a61272669282371a8523f647e829313912a4e2248a898cfa1d3609b84a2822b1d347818e4281bb03cc0c88114808f011c06e4a1387ae09444db4a1180a21eb23d8c4491ecd0ede21f8557068e15c41db87b0911f40cc25c8d6290f3015c2394717888a401a383d15d05e91c062b18a9282ef223c43c8176840b1c1c38487010e2e08124dec4f108f125fe2ec865f0f4524662f2872c911f05f40bb434d80720c9c1eb834d1113032403948878c0a182420586aa870b0fec1c248858a9203b42a548839a9e36ec2c68dce90ff006403d4177995a05dc655487982f6341243bc94f12320804483487383f607f454e45af8b5e1862436c86d142a07ec4bf486d83fe07f44ab4839910a2064100883890d7032c0be8c5b1dfa0712434c2830c15218e63a83951a71218607c812890bf15742e582711d9d211620190549087130c0b9426b84d61b521b7c3a110d10ca619483ed06dd21060198070907702b40608432906f0fe44794835802a20d23efc059005e0d4c3ef483580560d82399c7330da520be025820690530364777427983da09e4113482788020ccc1c3482181de0e9403d47a78bb2426c14987a68fef09dc3d78e0c8feb0fdc1f5853a83af172c0eb47f380be0184164400f85921f7402f800e8fd7139c28484de8fd30a0411645078a0e453426e415d826e05723efc059041d1f7616282c9033a04a23ecc6750d4e146420183c88faf192c32284a08ee71dcc3e8458f88aa128a2acc599075d07762ea86570ab23a9c6fa82e9167e1ee43df81a104221dcc35b858f00c607723e9d0e50b591e7602c89be848312b412047758b1a3632379c7810eaa15e415e846a8ddf3b341fd849c8ddb090c03746e9834602240768e888d87067c24289bc8a8f0fcc832453f811609e4062453d87da0ca41b644158a6a06547c94105820a140a0efc5bb2055075e2ae85c08373179c31141638bce1702093c4e918a1007600e80bd017214b4428806b00d2019c0b181b90cae075c72c87b71be2420427d8ea11b86355467f8cc71a6a09ac2458cef01e6067409381df0dd9075e0dc8851096242020dcc85102c6021400e80bd017214b4033806503ae105427d84a921063184435883710be055c7c081b910f214f418285470a7e1ddc3b48eb702c21b0c89384768d8714fc3bb8747067a218c1f082ff06021b0a2a3c837095221ac035806700ca004400f840d07560d5444187f3041a07fc69b848719d514f603580651d421f4c3bd8e13081a0ec220ac26f0829075e0b1801d017a02e4296826f03ae1056344887483af2144035806900ce019402d84fb0cc2420c6308dc31aaa33fc66387d7006a122c07981570372075c4358f8110f214f43bb87750ed237c40ef8de71d6e3a84194800f1d71075e245866109f614f43bb87750eaa37c40ef8e2d1d420c940078f2e82c70074137806700ca055c0dc81630d12223a0b1c08510c221dc428806b00ca12c43f887b90f821d543bd853d0fee3e042a3886c803b058c41d87eb02c621dc087885100ce019400e80110f3a21b40918fa30eb61d543e0877703ae05740dc87f50a79075e43b80bd017214b405d87f1111e420c17287f706363d8c0b5912682c7043c05e80b90a5a21440348011003e058c84084fb18c2420c43f8d551b2e053c68d80d103ae34d413586ef040e34ea0ebc4fb03ae3e6c435416382c634744164163882a1fdc05e80b90a5a1f640b1908319b9058e3ec83010cc2214425880691aaa019c67f806b1b86122c54480b9003a04740b98d09032e03e477586e90de6058a3ecd08310a220dc25887d9023a1f723ecc85102ea1fa220ac851017a02e4296844b0fb2420c20a87df106e12c45d587dd0fd3384488d88208fbf420c225826f10a21f7c1808bab0fd11f7e330806b00d2019c2588dc31aaa33fc2458a89060201a4225806717561f7c1578d2305c5105622584148fb3112c05e80b90a5a214427d841598be20b2137c4150cde19ac84187f70c8641f47b18e1110a21054841826f0a6a19fc18480bb01560a6468882fd0fb110563f0885104de105425b8643013a209c726884a813b2eac04e482790a209bc20a84b70cf20be441a8829104e45c220ac309082a0bf43f4441584de191432180bd0172210420a882f10ea14ac33e8a12908309bc321867510ea10565d5887e84df09bc184841521060be441b48338c8a190c0b58f411ec51056137830910a202ec05c84f5082a20bc33586710cde0c6c4198877060e368a417cfc710e9105620a826f10a211f466686770ce6221c32182e71086214427b887909ea01ac4178f63215a3844689482f80d2019c2468cdb19d91fd603580671b16123467a441590a213ec33586710cda211427d888900d2019c68687f48613214442d90830cd619bc42e84fb109909be184826f09ea190c20a84f510a201ac033884f09ee1294426430985f20c222a3ce2d10de1502184c26f09ea21443218309107619d441684f7105e10567b187e0861313d4428806b00ce13ec252882c84df214432a80bd0172016c34287c10ef6210423e8873058219ec33b852d14221f5442a885d03ae151c13785e1109214ec29e841503260c22508c67705f2195434287c10ef62c7432286431076)) (q (ReplayFast.packedGroup 6 0x3ef2636c0b100f5307e835807a981b3aac03d4bef89b2389a5e8cd0b0a7234aa5e4cb1b096e2bd20bbc177194d2ee62aa85929707261c4c684b7132d2dbe4548f7682cf13ac0b34b459846303460f8a7717fd2cbe6ff80191041107e1f385390722107a585c019070129ee2898f1a94ef121c01a4a6780ae048a51dc1a302ad289632786531476289425484b114d5289651d864f144a353a51dc6510c9e28ec6a784ad179207fc4a54a3b8ca2193c32984a9096214fa518c64f05ce2fba512c4ad1529283e620838d189520ae327882a825b3ccc09649ed806a312a4f4c35d18791c6638c8007001a0db24b2cd331a9208cc641494985ea06b417741cb8396152a4a0c9cf04111eae29587ab018924b6486854d1259244e2e482710bd6188a472ca550a5d1dc652a852c8eb3119c3ac87710ae123660738845809a01ea3dacf8306b9133e26788448e971ed42e6855b0bda19cc3a5859c8f6b156c2f686730f6a1672465c449165d23261d08580917713bc0e78f7090eb02340458ef88a83104c2a047ff887a12b423447e389da3dca3dac0a9175e173431083a11dd91eae05b80b3011a02244f6474b816e009c2f687a10c42109c1bf4579811a022c82d42f78116022418882f68a53022c0448f0488c3192453b423b84760afa21bc5d5167d0f866b1903085db022c0468efa85570bb4326412b8a321ed204ec6930aa1023e1a39030808307945e84035808200d461a4041811e193c31e8b850fc6027443a403588c21eac0478041021e18e431e8035025633b42518377086d04ae047865302560aac047812b0c9e0f840478d1c8257193c32988c914b902161bb84a2806b01040a980850f56193c5fc8c0f185e00d407980d30255118604786530c9e1d2a21bc69318da03ac6158436825701c435f86e711b204aa21bc6390c7e193c79e82950ffd02163d5808f008218ec31c864f0ca61a4431e8389010a0f0c67684a30942101c61a815317f20e741cd8c47187a03b468884370a52239431182950b3d086e0ec82330435023e020808f0082073c2308653208d14fe5cd81ff127911862bc86390c7a128428284f50a1e14fc02081cf08c2044431f864f05f2445c8508941119515e629f8041039e15e229fc64f0a7e20ae1738c348a7f1eac02081cf1a36074c0e586390c7a244c250850f0a0a18e431e84a109ea18fc32786530a7e28845188a33144a11844a0453f8c9e445c31c863d094213d425184070c7e194c415846514da42ec18282e30a7e0bba415c6390c7a128427a84a3080e194431f8653117620ac5318a6d018a195c85d88b3060a299c12182ee917718e431e84a109ea128c3288461097225241bd82fd21f21bc445d49498c7e291c51d8941855a3a9a489c041039e236e51182fd116d1eae020808f829230d2020c10f0c9e01040af815711b6119404787ab05ce1a4c2a886510c76193c09b82cf14e629ec25c8a391a6a1bc456c8a748f57023c46d810f0082055c32787ab026e23267f18a709183244c54681fd12c91eae087804102be193c173408f821e01040af864f011e0b9a3ccc8c1129227a2047c10f0082055c09b808f0af30be4464408f821e01040ab813711b6193c04783e1896e0be4585408f821e01040ab813711b6119415e8693031a023c3cc86930aa21034328864f0af225045dd8b6f160612e45a28f7117720a4c30c87ab07c115e63498551081a15e417c8ae08af30f84814857891b7043c020815702be193c46d8a0f05ce194c09b82aa941f194c52e8137141d236e087804102be193c46cc2c105cd20b6068807080831a4c31c863d0082119460c8c35187a052c7028c0f0aa2311c5c181910a721bac37d882902ea236441683a30945236632786531522044446d88e909722362020cc19008235446aa8d6d829630d26aacd4f0a72355431c863d094612846b68c4701d2228a6b6c3a5188d3556328865312722e1c0ff8a5c9aa330943b1c6510411037639b876280831a4c2988551008230640748d510db638dc03d8c1b17f600c40a580cb02fa037460640418a62010460c8d511c6e30d45fe814b019605f406e8c0e9aa30e2425e8c350ec6052c3738b83181d353e3288653172224ec0ff8a609a973b1429e4d3b87f210ca66ec2bd22d12ce666e8ced03a22ce269cc6390c7a146c09e84a09a6f39e42b84b398d2633ac062421984be086246ccb3902222362622cc17182614d429c8c449a6b0e8461e4d238aaa459a39cc0cf0a7a0f5439c4d1d8f3229c268dcb850fc5344e0da854a9a0b148478d46ef99da2e1431c863d0dde03125aacb9b16aa2f225a6c4b91a092cee5a68b551675344605480b70861343634886211d7e2e1431c863d1c2e0314684c4090939341625d8b9099ff01343d44cf58ca2194c3d44cef81821a441fe8e1699db18e431e81a9034a1282675c50d208933765c286930a9615442888df699b718fc53b4b858c7218f4033806b09452c9e5938620968310ac3144aff8d263b1a472c5f11681219e0e985508a4f2bfc293482d8ca62394538811117091f8e32988670fc6044441648c98ca62bbc5118111119133362b185c0998f199c7fb41158b9a0cec08a8622995b1fa466f86229957352467b82c31b0131e63298f2498eb04040174c619efe3d9262fc0171c49316e2088618926324c40174b278816) (ReplayFast.packedGroup 6 0xdfc2248361022e07c401789bf0116021c2bc824918fe205a1b0c35f1ede1a548588360883b01341d1807b06560e8c0268cf500ca02a405888a907020dfc11185951261025e04b841c867313542018338941328241468b329b5b19f425190af0c9624c2503c28d0526281a564c65b1591364e1f283d50836025e75780969ac313b423d4931957624c26aac11f08ed2bc62228af09a3f193422cc4591a3d348676a845321e9347e22b802e8e730dd46aa802e807700ec0be873892a71aa4297493f95f20be45344933895a12dc49f412f832e04ba483c953120e0a44499429f865a075c1e5412f890e04ba075c0eb053d343e6908d170b1a343a68cc6ab0a9610542a44bc1885a18925d3cbb3179e2f042548ba699b3336407b4d058116364a2bac55503fe15d25d8cbb1179516b61e985ac99cb37ac6f991068b5736e46b085ab1b59284e6c88cbf1abe361c6998c7f1425330e6828cd88a6f12e425b89a28a67330c68c85330a6d02be057807a98eb01940248c74998714d429b486b99ca376c6db8d1f1986375429c83d910d5390622884a098c336743ba8d4897b329f42568a6c914f0c0445342598d2a0962597cbd9165d14f66308e8d0a7938e62aa8e5a9c6b19dc28486aa8b4f0c5c3014337866e169a718c27121b9389e20986189b4f414c4058c589a170b9c0ac4123880a0f22015c02b0032048a682c979215d33ce03583b1108d2dbe05a88a90cfa3a145b743f187e23a4a065c0cb012d146e32482b319e507562288fdf03aa146c26f4cb3826242ba5edc645094504ae2f3812a9593197432b8ac8823f045c08f802e882b03b45ed40d980721052003c0d9000d107e06c841e98f719848b748cb8ca6232a283c4e70a0d02062b6808098c30fb484a4c51885232ca606c5991a152d060738c0c9113158c6284841819221022a3c0331111077e20281de82c7120c2a340278b92058a00dc027003511be33f846e955f13a47ae49638b963c4a48cc6751a0921862e489188fe30acc4b1401b8026006a3ddc5c9155d11be32b846e8ef30ac48694591889239342c881728eef13646d3475d80aa395a2b2c19710c1046609081190ac909fe13f822c8e4f0d1c25b8c60887312ec81787770ef21e043dd91011cb50c8e1918438891f434434342c58e4e0b12223c5cd1681044e75487f0808710f432d84b70d0a31ec3dc87b70f821d543ae877b0ffe38b424784470a76010c0c8811301b21b8c75d4d9787661f1c1d84d2b855e0bbc7f58c5897c3156c836859d05022f82663c1cf09de15425f1c34f08e52f86205860a97bf0dec33c844909392f762aa8cc697b70ffc6934885910a10cc2a44bd997b22f6c2ef8bde97b317542ec8bd8965f2f745f185d317c1081611881d904ae033401e8204904319e42514719874a0fec074806504e620845978719181a004c33c8f3d1d9a365c25044e189c21a5469544e189c2137432186470d5e0bac2e34e258b8a16fc13e860c964f2c9c3144e1784fe0bba6b1c16b119921fe16e82df04fe21fa645c5550ae12e161578f6c8a33146482647838b96358a399c783198d0da61b484a2869700fc1a58733012928fe25887f08e9b13c40c6424f9c8e0b9a0b4ca3f0d4a06d40c4816b081614bc0b48b85049e019c03590af18a5093e352840b1dea3e2c4bd4169850606d43528a3f031205ac645840b011205a477a897b1e7202747c541698d4a28fc0da818901121ecc0b58169031a102c297874d055e1a441278691023600bc2b2896b0446124c56c474d836a1a9451f818902d61ecc205852f05d6385c2b1874d0b8938660c881be8e9b19f419c90490e99385e14181b50d4a28fc0c4816b1916102c044886904a63ce404e4a3f89d613bc6454a358c920acc15890230d81180633985130c021a9a19bc33706fd12f651f83f3946a0d1c51b40df81be028206ec3f30a6a120c1b680dd0979384e33986aa9c230fe41e444158736105474a882c83170154028818a8207040c887450d8a1a153c1fd84a49c1b3b4c4bd82ee9c0f03fc0b94dfb880a41526f7cf5f0b09377e20986148ae71e0438f90350ae5375e2e48e9b00b23c4a6e7cd5b1a8208cc6524dc78bce1aa22dec5c912321c0470585bc9b7b1a0c1498eb09b7704cc15790da9b6717ac7804571868e15c2468c55b11a132de1bd906c9967074c2a74cb18a1e44da4f8ca0713e2104c4dd424d811a01a414091548493093465b8cb1049232ca6d3c1af1e99365e321864b05b92c2e0348b0a9b170d5423b86470d81362632086431c61132e22284ca9aff3eb45304d7b8b9609148118f129aaf355c1618d009aef0b1c2428e5484830cf41204d71836a14b26aec6490c820b6a4d4c26f1351349e1418fdc813f0384028809e849b09346ae82511a61093612b824d1a4d329e302860d080a1712057c0af044d2c2e0f28ca68e0b12c425b8aee84370cac1bf4037843600dc382487f83e208a238cc07b1f6e2c2a004c0e910fd001e1f381910722121c00380090e31001e1c88191090e001a6b1c55d0b0d34460778d109aab04240858d4f8b2a166c326412f825e388429e4d2b8d4e19042df4d1b8cf6088c2cf4d1184ee3a7a003c00706d904fe0d8813e9a170a04204860890ff0e9443f8e028e0b1c140394ced80ca039c06246d98326098436a42678106099c36c4ca78662))))) (q (q (q (ReplayFast.packedGroup 6 0x16e2738f8a804313a47bd401f8d12190c634401d89860f22008c011003a0bec3fc401d85f20046008801d017602ac03480650fde0a843c34011908e008442a805b20ea217405c8011003e0834637906f175e212c120884c80b70074034806512ca1fba010c01d004201ac0348c608043019c00e806900b60c1416c8021107d016e2e8805b107e1f9c05c8df510b9016e00e8069004340843f7401d804209bc344801d10ba1f9c1734021908e008414a885880431fbc0108611017602ac150805b10b602f442681bd01222144258806900ca271a048c1bd017a213402d885b0176184405582a1004201a40328091109612b44e34091803a21740de805b10b602f4426865b0d061efc35b84ed0a92103430a85d10d4e190c04841bd80b6216c05e884d0cb61a0c3dc8755003a217442381bd0a12213c0f0884b061235843f1833d10a642347ea4309908e016c42d80bd109a196c34187b90eaa06f400e885d0a12213c0f0884b023a1f820f0c4450cb601ac0338065095a3994716810f067a07841d541bd80b602f4010885110b6213432d86830f821dec2588cfd109102f602d885b0042007442e884700d6019433a84a7109e3f1c28788512112212c25b86870f721f043aa877b1d6621bc29d4021804202e642d805b803a421c42e40218042215400e885d0ce613d4035806900ce01942d0906d0b461744429855308e2213432d88811bfa31cc11b87ee804313d400e885d0cb21a0c3dc8755017217442e9885700b621443d086a7109a190c0de85d1003a217435386ad0c861e8442680bd00422124048884b225e214c0eb8e9105d61fac1e441bd895a212c048c4ed17ce31a202dc4f500b612c47e3884c80b702e42e988570bba0fdc2e8865909ea01ac03384a5109a13dc27e884f0d061f043bd87b90e8e007442e87d500b621242a084130b5e035c36a86f7037a13841da8091100502e632c86830f7e1adc27a80b910a2377c42440b980d6211c03384a5109a196434187bf0d6e1ee43aa80650c2a10341d58549067a13b442584ad1c59007619080b90d32007434c806b00ce3f1c85784f520fe0d7c18440b9864202e41b0884c817302e41be806b00ce34042468dc486fb02e4190837d10b6195c34287b71be201ac03490e30d3a351442a437d8c221a6405e80bb1dd2215430685d91bb902e61908361109a02e43f0436180d6019c7e390af09ea0d7c723885a86bf314c87b885481733d3c330847d0d3202f405c84f50a5e0d7c42d83211dd221542ec84ef039e154420687a286bf12b4550884a8643216434c8321109a26a414a88468643216434c847d108e007414ac42700ca33ca117c44b1bd9089e1da8de683e31a24320858483db174c2d68614833f15840f28582829b0c446e34117962e274425689c2812f12dc4af407f83da01fc0a6819f01d2025c024807a812f07b403f814d033e03a41be859b0b32045c64c81f1028e1c6411380250026021c05a8096844f07b403f814d03e20df40cf822f01d2019411382251fba2baa113c1ed00fe05340cf80e900f6005c0f88147045e1f5c13c8e17044d08be0cf80e90a8a228a0f8c1ed00fe05340cf80e906fa166403d801303e2126c09a82950c461a542a58eec833f166c2cc862716820194073837d04e601ec0098dbb0189053603f8dff06fe030c058859911e103363cc88c0815f1a443104097930201940a3814d1eea025c045808d0af2092440b88131012203c1a285aa812f00bc06284550352128203fcf0b015e08941608e3703da1664032809705ae08bc072814d034e01ec00980c507c60fec2038d9d1ad632fc6678d9919ee03346cd826300fe03cc0cf84851d2508be057822303da16542cd8321186a08ba190c0af012e0b5c0f8c1ed02b103360668cbd01b632d2066c0cd019e359a04bcc9906be0dfc058807b009200c420383e31bfe045c71b81f10b3207b419085331b0e34cc6ce8d6b197e365406d861304ae025a1afc1ed170a02ba16eccbf02fa3452117c04918ea02a403d41f183da02bc0a3859b055e0b72057cb41045e38dc64c8279022e07b41bf824903e202bc0248d6b199e361c7ba8d9908ca23f44c341f19932045c0f6822f06fe20ac2cc8e3704f216542cd81f108a2382c7e48a12845f030c0588c1e83db07b477482e683db08bc0f680171cf60d7c32582ee86bf08bc0f6801700ea0d7c2cc86950e5e0d84396435f85ca39ec71b815302a2045c1af409787b2025a1b0c401163a386a1afc63d0d2e16642cd86a9031a11ec32582f109ae0d841af441d979e2d3c5c943618a96428477688b50a664244548435f8a96415c7768321864221aa117c22f0b36353c34482cb05cd08be0f680171cf618fc1778e3702a60544349818d0c7e1a440f680171cf600540a585990e5e0bc43968503093e386a0f6c14b02a605442cd859900ca01ec05480ad016203a41bf81ed005211540578e7b094222a40868d4f013a414c0b8852a83db054403d80b106fe11f407480ad0152054c032802f03de07b46a789ed181107b60f681ef06fe16542cc845109263f242a7806f1bda0bd208bcc99009a0e8c195811700f602c40a8838106c20dfa08bc3a30656107408b8de901f625e41c08f8901860304117802903de372c2c882f4822f0e8c20e8b41009a32640328c6d06560d7c2cd859919ea) (q (ReplayFast.packedGroup 6 0x1bc32e86830f721d5449289ed09de073c33f89c7021e1ffc57549ed9686061e27781cf023a3dcc0c38f6b1f6a0d6c5b98aa2924b01bc27781cf0cba1a0c3dc87810ed22bbc49289ed030e3ed433f8d0a93db197434187b90eaa1e0408789ed0ffe40c41a38ae0924b01bc32e86830f721e043b48aef15ea197434187b90f02402c3aa892514412bbe27781cf175604747c0843b030e3dac0b0833d20622c446fc8ae695d7288c17f898891730bf445c48df93ce237c5064ad78ab6232a561c28d13a92a36147898894af29a41208a5693870854515497392e629722a6c54d125a07f44ac492583fe0af449287ff124d203e20b89b28a47148c4074973a2c6292a19ac383066a11ca401c55b1005214633c885086fb19d41be426f896e09ba426d005109923be2b38d1a81d709d4075474b8e9616b22dbc0b10b6d1e763308d76840b097c10246ef81161e7236cc0d70db100de119803681db03b437745378b9623ba25ac537096916de05b85b68b570bb42d5459595861652447c255111e2922480c0811c91237e17f89728a6f240429b84bb1385228e45184b70962237a53cc33114a7015c1b2441d8cfe107218ac31514aa384a51acaf115dd277e58384ad15ed235e0e784ef138d1d863b090789103220446b89de945b29cc17c8b0294270d845d54a0b96360be454649ed96061ffc57a49d18baa31ea4e7c5d519c9268638f8a4f156510a64d0842906ee3e441d881470a1e153a4e3cd0b1f6a061a4dfc673037910a621084291341182e559871f0502182a4d4c4b7095a29c24d0cf151ea21e82214c42906f63c5428787a11dca12924b2c965161125ae2ea8bd492cb0be453c460b87fe182a45ac47517c6047a438cbad10e11bd645a84b70de90506664814091f310fc8034893974212dc5e64891a2ca29922f8c8f911220bfc44941b1836a06c425245a18be2168238fc679196d18d631a871e91f30c0c17e88f8927718841b785a0910b22148364939939a39b4103845b03d522f60e6818c8657156c836832b2241192632485611b4d17d618b85f520a522ae1578d628e3f25a4181806f117918d617f830100de22aa15fc6850f721d5438f8635057d245e62c876716150c7618e8916926742c434a898119a615442a583a117c10a7605f80ad053924c613990dc919b1a6408588cc90b724cc42d490f844a182a20ec4bb083923f625b84ad16d923ee1aa917091e317a482a43d18452202c1e848e18cf617c4112859e91830e8c64c906c916b2e5c2588b8c8e0b1c1458084ad15e522a6080815a9147447c47040658b9a1944032489b8c92273c2c148878ac2047a401c55f19850c6633b83191005221664c83ae91030be44ef487987fa1882426cf81109a2e3a438cbb1178521be05680b10a550ade05682b690d7014c0c6447786ae0ecc024847690cf108c21580c490bf17242f2862090bb3df43e6414182822e4242dc939096224ea42cc31701890c3e186830f0189215e348862890ab246c17c893489af213c26b48538756188208cc4f10c8e046423a48518c8e124c2ce484f90f211d2409c6950c45028e05184dc8fc30d3c01741cb8c02169c0e5404389f6010a34ec1d30d391f5e09d87e086fb143c3eb41cb83960df440941bd89ce06f2426c34f023d072627781c90a9614541be484b89de07240e5837c9093088c56c475788a61d5a423c4f91ad22682396c279145917e62fc905908021cb2034c65309e201a20e5c5150395044e2588112907f179c310482b910e1aa2409c867018920461b084748faf1f5c353480f8a420312404c809101e0f541e98cb8901f360c1ec8cba901332f46c783d71b09200e28a86aa8fdf1fbc48747f9823a13c40e7818d0aa223747b547ef840223ea3f3ca4314790cde323864b066d072627781c881c3038405047e380de1d92389c1fd19c60a343894011802234123f0c0111b591f7e0088d1e8e73004439c4459802211623ebc0111a311f560088d548f930044690475d80221d7208fc011023d1eae0088b6e8a37004428d41198022046220ac01108291e8e0088b268f3b00446bd4799802237ba3acc0111469040e00881028eaf00443e44727802236ca38cc0111d151ba6008879c8d630044688469d8022349a34cc01112d518b60088f5e8c5700443d545dd80222ce22ebc01115fd16de0088cee8b5b00442eb4115802204522d5c01110bd166e00887de8b2b0044505459180221ba22bcc0111669154e0088ad6839b00440e645458022294a299c0110ead13f600888a889e700446ba44e180223da226bc0111db1129e008889a893f0044811447180223a0222ac0111f7d113e0088f3887ef004467043ab80223c0a062c01101890df60088df6805f004401743618022113a1afc3d31c650c860b58eac86131e842878f2307fe2212089c4f70225072600881c8838b004433b86ab063221c2013c5e70a1206e40e28edb0c86009c17587ea857318c42b8429585721c32137c3470e4e18ac31687588483458c7b2420d83fe422a0c4c0e10311078633990a8838b139c28486470c8213742db81b88383004477141bd802214248048d190373142435340bd868e2b5205dc5c9037102e6284854a815717dc81d40a58c962f6a048cda5102235641618d0280d7085435840699f1601ba033c1c5014a0702032c4f30d2d) (ReplayFast.packedGroup 6 0xf6e6c48688873f022439c4371985622f219bc2b10a35038e3c080e2857307fc56042559c7212ec817840f0686095427c84fb07b60dc41cf40e3868e0ae204bc0cd03fa07fc04b40e181d2186a050c0e101c602843138ee1118d0c2615789a71b99096625c86b8809f013c6698aee848f1fe43f141eda00a112c34c41039c9a1d92027c76514e2006c33d8cd3009e11bc00d8337009f006c2dc8cd314e21d94027867b00de0c846d783090b4e091a027c01b19a629c43b2867b0b72156c32882af00de14a46e684ef039e07b42c382590a96040c02783fd08ad040e41d81cf09de04dc282850d0866315458c8b731cbe040a0f6c1ed1e4111be157806f0a520aa4425433799a629c43b2867b0fc616e40e78932848f206c123404f8cf61944157806f115605ac6e681cf0446013c0588b19066d0c2628783091ece1a54197421189fa1a8a00dccd300361f8a029c13b10fd006e00d8a7119a6273c415401b8eca006c0e78e4d154204747b5835b0f5a1d3200dccd300a61d94538801b08de1a0c1578211161d006e0e7801b026e14346958305061e3144198c4f521762c3a0f9c0cf1b2507b608d886a80a7334c4e7805308de1a0c3df86b703da29c4157833083db07b40c187ff14fe07ca029ca7100a61aba081c11b02050cc6587868704231edc6f887b9042239ac7d7888080a71d9453882af0cfa13bc32883311e422d4402981cf0319273e54b8764916722cc2a8482b8cee0abc1889053207220aa3eac4490fa923c62ae85cb0b8a23c40eb4803862234aa3ffc69f09721ffa357cafb0b090ce62df83390d5d1f9e1ad83530fcd1ec622487b1152604dc4bc880306a6273a0afc04702bd2be657c84b109762d2a57ccaf916a514b62968a4d0816189257dc13710052be62598bb68a670914299450b8b96142a538ccd300891e3e3df86b70f721d1c3c74a438bce075a51eca3d0976290a51eca71096628f257bc1af01891e3e3c78ddf076a174474849459fd62cda483c4b91d651a2e056868a8fdb251448343178116021c1248a9d0fd90a1618b828481bf037c0718550911f223c6424a0799da055a4a2ca071662281c4a249978bfe17f4062494b8b923fba4a2c28f132d23a64748b74927b44cc5cd485b90b6252c4a284a912791e8e77887a291d312a45b848e789ce14242a448e391d2238c25488e68b870a3c639424b8496365a010c357004115a62e085c30ad20f221b1c33106c52bce39385c083db07b425684b9168d2bc658684ad15f92b962058e2495c710fc5c3497595f212b458445e58bca158c4ba4aad85de252418d47c39f121f0c2df4a87881614ba534c4ab11c504360b6810c88af20ec29743c782d613ac22b83c709c522b606191148d3f22b45cf8b9c858b198c34f82c50f9d298e59d8b4d16a922b65d490c317490d064568b9b06820d145bc48ad86860d145b444e589be139434a88ac94c33ad45e2496b8ba625aa52fce111c160ea252bc435075113162628c96916f22dc57d4a398ac61d5e5438757005d21864308a3907360e5c64e4a39991a0e746d849db83523a724e7c4730d2a161a430cdb51ba60e64650472d8bca21843968700935317342b08586852f368c6ab8296911f318c1618c768fff223c3ff49739b2a361c1ec8cbe924b329c2e048d78b82170c04681c0917316647ec488f98ae223a45bcbf7216922ce1fe854a914b37746bc86131ba5223e5ac8b608fff2d5c5af441d969e107459e41c58a1e07123f3c62d09fa3d823d6cfe90f5a22942a747db862238d208cc1191f2d180e572834715e514162828f2d08a2180a022c8df008a39aa05cc4e701711bce2088a8285730ae437947178826377c2a08cfd0c321fd413181951cfd0eee2568240817b12e412040458eca01143f180bd039e13bc7fc865d161e1e241dd8682817b1d943f180450cba073c2778ff90a9613d405e86830f6e37c47848b0e817b22ec4d68e4d0cba38fc05e8e4887771edc6f887bf0d6e0eea301d12921fd0eee2ea83bb13b502f64598343017912f62ea87bf05d21adc1ddc4f50775061e0c384b9096629720c3ca39095a28da022caf10f2e01144928603030e12f417e9047095a22da25ec65d0d061edc6f887b90ed212f425690de830f061c3b2460387c2180c3f388fb1171180e25d84b314e10cfe5b384b116c907b65c484b3167901164928aef03da0be40228a73095a298a022c65d0d061ee43c08557008a12b42b88a4a808b19742ab8dfd1166011434187b904223d1c3db8df10ed20cfc25eca5d096628dc1f081cf09de22ec5348c8717b2152c27a850914921c5c52f43e1935229742588a6083db2bbc49281ed05f21f6a0f6caf115de07b4556865d0d061ee43aa8a6314e619fc3ff810f11ad07b65788aad15de197449286830f7219fc4b984bd11ae043c45d865d07c2155c52b8ff5139e1a0c3df86b70f7208443aa87ff149229b40f6884b0c06299225ec65d0d061ee43c083e1111e12f2556caef124a01bc57887dba0f6197434187b90422155c1f08ae31e8e011419fc65d0d061ee43aa87b705fa411c3ed88b7087a0cfc3ff8aad0d652bd608e876495e30be44924aef8fc62a8e3fc87648f2f19fc3cb48b985fa22e425888b6946b175480d46038626180a4f6c70b1482276471e8ced19211dbe3b78a34938f13a47bc49258eca))) (q (q (ReplayFast.packedGroup 6 0xe8c857804f1c8e022c043881902962aa2014c04b200200a401d80e7088d00ee01484e5009618b436083a700763c3c1b3403b80521734272804b007618b436083a70c4100ee01485cd0c42381423086c08053012c80080290afe15f41d1807909ca326438f8e47093e079c21485c100760a6c210910d050a148a01dc1e70b820e2403c83a7074607a401d8c99084231648868305066100ee2e08fe909262cbc01d81531b3900ee5978c99007605446ce403b965e1eb423e803b110626948339116892736bc2104429993200a41a884e5093e079c0f483a30e3e012c72384290a6e37ec1d18c89080a378c2ca442988423164270910c88430a6c02282e707531fb46b5402999321c7c0258963084200a43028675040e07a41d482a90c110ea620483ff07511086012882e8053258c64c871f1c8e00a41d280791932108421a83fd094a052c63086348843012c10381e9074a01e464c842108520c3c62c4429808a0b9c1bbcc610f5900a63288e470096326438f807912c61394316858100520ea41bb8373085219f427944298d2a012c01784930a92079c0f481eb08a210a44a480c4885302fc025802f00de05cc71540298cea10a435382070a42124c52b4023804600a43eb403b9a1e16ac6e48ce7007633122d5cd531bb216346e045458eea3672279c04505361fb442c44e5805220ba270c40b0d4a25ea236c4f30c99034602e839b01a239cc23644df89e60bd2084c3330802386c71181090a0639040b94109866610047118f891c3602340148015021604242508a3917dd0d2e3618e2102c500364e986cf0dc6033c2328de1001a0d2a269c49b1c35133e2618e00899b035c765448d86ce3b9c4ee446d807220b2144c3e10ef1070e37b828903850db639b86e706da003409443d9872a121c6a5884086970f641a544558d7e21020cfc19f149d0f466048696862b082442642e18622404a008c4550022254a168c6610baa43aa134ce011a76317c1ae883520963e020f9c93714b207ec4dd41b789de1d920d2c54f034a09dc71e41ab9b2a3f5c6c881f3197d06962a486951d91020e041826882f3130c292417782f232fa0b3cd95197e35ac0b38d3282db212c4b7416784ae27c20adc209184a04ce43b813310e611b44b74133929e21cc4fb4101876a17447488e6a81fb120c2468d0080b702342e6805b18d603f41e783c90162030435140fd89a617340808583020203f2086c8a311c504062e68c6b0c8e157426684e481fb173463582e10d81016e2e6865107f216ac4b1905500b617342d5896319a60fe482a84cf0aba02343da8101026619ec0ad86e9021a03f407f891310ce06dc0a783d105b104e64748b68821b190c2ae87590b9a0434433827102cd043609c810c82cf190c215816715d2137c09c87271025059e215855d12c6334c02c85cd02da3b04579415b820217342d583f912c641543da8cd3099e10ac7f481330c860164328808d065a15742a28cd1074e103418a802903ca079c0eb8af30ba218740b38a6702b628ec2e685ab12c61ed41fc90550202433c099415b8ce20b440d581a502ee1e1c0ad413392c6334c02c8651011a15743ac842b0b9a19343ef81e503ce31740998af2820317342d589630f6a0e841fc9055099e231c7c285cd0b56258c19681011f6a258c66982e180b213820adc89d113e2264170889682031ed42e685ab12c6231c34484cf07f24154215855d19a20e9c4b18cd302020b9c0ad410180b20cb42ae808d0b9a1944080802f0eba299c0f384db0dca2bca463c5cd0b56258c1fc9055219e134e2698f788f6b17342d583f912c641542ae89c70f6916ae89e88372239147e4898866899f258c2678f78862b173418a8edb0bce100c4b186210c46415428f85aa862b06041e584cd080a1ab2118c2310d82157c2ae913d075908c6894855d0d81086618a8b12840b07641028231043115362a6892d145207ec4c748c1918240b240dc8c7048d1fbe40d87ee918f194c2788f8a90e3231c4388bbc8847108c35148fda0ba3c7c31048b790c23c7c45b41bd9eb606f224cc2f91589124e24c849303d5231e4388a60917b223447f89270522250a446c88d151a2c223d7c0c30f5d22be73883c886770cec4f08366911b0a4c561406380ba018c63e480f901e103c20889ee901f203c4dc47ab811631fc446413b86b20d4409d849e85673fac4cf82ee80a71944323855f0cfa13f4029802e827704ec15987ab04510ace33e82b2915713b42a842238e3e088c1bd8651077244943eb849e910f33ac062487f8b9a33446c58add110d21ae03790a090bb157449248598c0a2cbc6be484d853634c2351c5c90d45212e4e58111115d206e0ff81fd12b51ffe149828d12d90ace1598aec824304841ab89bc8043048401047f9868a2922332c85d18f518de21e86650c6d1eb659582f915491de654a8fe314d50cfe47e833e8e9b195c8a5454d8ada153239cc34506862b7a396c0bf0182183a35cc5630e591abe57285be8d471c9c3104627805a43222d3c7c10ef61efc35b87b90e8e3d2438b45538b0e154a28dc51b16f9161e12285948a372f341378ba08a270d14483450d86ae11ea282c5e70f410eee32d83ba86330c6433b89970d4e414c289885888d70d1c235446f8ca6112c3bc884c829b19dc0a64259868a096222bc4ed0a95) (ReplayFast.packedGroup 6 0x101c3cf41f98ae218c423541cb80c209aa0e4c54301f62182092c2a70cce1c8c3a891670592164c21d812506d105565778154830721ec586415582aa12b47d880450fc6055425684b3208e073c0c181c904ce24fc45d8ad505f2061a0e4c7a515e1060e29482af1b5619dc15481c882ab39ac3f18765039e13bc2a584f502aa07e417c818303962bc20fcc18714fa072e45d879b12c905563f1876509de073c2a584f50aa239ac0fc8a2d008a3fd401381550396297453783b71495072e02287e305f2072c0c141f983f20a1413d81f911b60a160fc84ad208d07e60fc87e3139e0a147358bd904ce1e22142c1f90fc6273c14f828505f225d214fc2f913bd0a1613382f915e107e60fc87e31fea1f8c27789cf008a072e0e5882a84ff0be4382427b85fe229a12fcadb0976097a133c4bd1d4d097e71d8ada849b0a3c149899284930f74481423f85f2289a11ec2ff144d08c6254866484570a4c704422783261332011c0150045088e46090b08443187c14d421d8ace2122108c5c9107d081e045853283e7190c19c41ed8ca607b20f7c2cb1289074e4428980837b15541a38d3680ab082402a41b986a240b20d3ca0912a9068e1478291126902e61498c5a8147176489c4027937e02e43ed81a3004e069c0d190090be61a72013c0270a12139c05181b8834f068c013850909ce1aac051c6430145068e0de90090a12139c0d38fd10d561ab478a86430ba213743f583b51f6a068c0e98997049a239c0f7840d008a1eb46558045047e2b4456587d283df3f4417341a783a6402428484e7034e10542a441a7834e0c4c0dc86432012141c06241bd8a12139c0de850903de06e435686430fd60c4c2c888e683df273c32884e7080a16d42848b630bfe07ae0228b4883d3089c2df41e786aa258a0ddcbdd1f42423a0d8c55b2162065c49c41999b4233e46428cc11b3e0f646d141979382160a0bbcd0702ee34520b3ca871cfa18920afc77d0c41055628a85f5089d02d605a80b70c1d04ee7368ec119a904c66b98d4d19f6345c6cf872119290466436890b11ee080448f40f99d3225444fc81fb153d03de06681bb0a9903ae34b80978c7e0bba02accad1a49014614d820900a21e2402a82ff00fb34c4031c291051e243202ac0510f122d24104829b0ec20154698829312b226341c7806309622e0c726888c80c72564180898d10021a1c2d3898480ab2a8c5a481b71c9201443b0916900aa18bc17c838f021e22045a181cf20ee35bc4c5843f012e03ac03e806281d70b9c0af409780a22d24104827b097234f203ec2af100e072c4cc8ea709960ab43c2888c80c7014418a4055841201443b089590ffe2132028c7890a9a0144149876080a301542a687891c922d2403180510ec207f43fe807d150616bc32c865d0cae25a44368e990eca0464658809680fb103414d8b490f12392402a80630ec207f43fe805100fa03340db837d1d323a9c89c8e090bb21efc2e88e6b11021c442b180f7042608f40368a451af20e743f7407d9c921d840fe878900c6104c4ae406385f2153202ac54d05f21d845a4865b05361e242d7840d18e617444528e4903fa2d2425884ad019a2a8c4af4051922207f44b04047808e018c6a482c100520e24641805501d632fc0b38d5e808f00a4031804700fa19f432880511cda081c27e81eb05be125c1d888dd075d03ae02a80291906018c38f804700fa3524160856d0712079c761813b197e258c6c38547140a0d3435f8d6b1b223a0c12f821d046244a4647854480ab04dc03180290f0e011c03e867d05be0b643ac82b1040e03ac02a815480fb018c6a482c1005211f4044808b00fa021c0468cbf1906357c6c88d070192099409b813119ee36740cb80f907e1059e3e2854682630bb405b80b500c61c7c17b860e80c7011c014847d071207940b3858b06f626841608063026202240458087011a32fc6418d5f1b22363468380c906520fb439e873b1c3e413c67b82d71b02066413341318ca2059c2ad804703ca2684014876706f6127c4b18baf075a04c4184860a82cf011c66b8fe51fd62c82098c67d05aa193424b83ae808f011c3288e47009e334c2e68b6b222d011e723804f0d02011c8588e47009e014c669869502620df403791168263334c02380290c162912042c69920a1011e14d8cd31c8e013c0238b2f0cea17440148a9d0d5209fc16683a8808f334c014829b153a00ec3f48c0d05021824205910c807735f465282371a8100a67238029009e00ec0238053810e022c7f882491031011e014804f1c8e014c09883a302a6052c0a890af0b061a540238084826300a40278e470b121a54023805302a60544042c18d222d014e014807700a616242c183a3196618b2029c0770052013c6698e47008e014c2c287990c8e19042af8131010a163c1e583a5101207cc69940539c8e00a402980770076334c1a882110841014e014804700ee00ec0278cd31c8e19447858053074e0e8c1a8857b02ce19e489682230502414422883cf0455059e014807700a60e8c1d3803b1e16334c39780470d2a01e40278e4703d207bc1428f6d044206c44438166850b013c11687e901860a7c115c7ed1a52359465a8d6707aa07ca0f4c13b0455014e2c289810ac2014c115403b805212544ee83a306b242bc01d81310c5900ee014849513ba)) (q (ReplayFast.packedGroup 6 0x1e444778225010a44a403383a10d1a2604360893114221cbc80f8c7f140502161ba855b0b3e19442e582ed1d22065c04284591c15019e6ca83750ab6167c89480e50746019a072cd911b0e1cbc1e98c7f0d1a2dfa033c55b0b3e194434683b306b21eac042849f020e22a2023c067008e366206ec2c101e2041c0858cf71d0e341a065c55b043a194433d85cb05da17e40cb81b9066e1f7c1e48536808f156c56c8047009e32641128d8d043a0e24328867b058205541d783b10b960bb41a88359066e021424f87df01e2041c0858e1119ee341c0978d9080cf011c03385d10ab6194433d83790b321fc46cc81550b960bb44b188890bf6079c0cb8337094e0d8c8af82db0a6e135478b830518a201d66fa86f480cf156c027867b0b3e1e444778c9900ce366432881550766172c1768e9106b20cdc3ef8e0a80cf0e846cc896302a9017e0d381a313320a4c48440498cf62b64487859c807f08942d04031915a35c200ac3f306861fe2006c9cf0fc5001e21387a10a1e0692002c0351805000671b8cbf001a02b405880c701d2039c0728d951ad6001c03a8031028600544028d1519ee064402f8d990a7232fc61a800102ea05dc7038109098636441f283d5000a1be43a786d721660a2c70a40058e8a1b341de8005019500060c88f311c32000401f86fb1b0e1bac10d847d025100c60068075000e039468a80e701d238dc667803105ba056465f8ccf172a1b4437e8d951b3214e441481951b363cac2698d87072e06aa003cd8d001a03a46ca83e701ca34540738d6b018e38dc03a8d990a720e444908049028633dc243800703220db40e140499a2a14e46b58cbf199e00c416e8b950da21b4c37e873500ce0a4c20f40319ad632fc00ac257203e3b04699400d80f621140248d87199e00346cd80151b1a36641928465071a0d2c06e8cf7028e345200ac76502ea003403d80490db600c400c80131c6e03d41c0837f00fe36646998cbf0b1635241028d6b1b36005468a8159032a14d409a8f3108e22aa200ac1cd028e09dc66c400d80f6012466788451b0e1b6c6998019002a004c00b8e3702c600343b281731b1a3bdc24d89791fda1f5467b81591b32162c4c0807f01e607340e78d491bc2096c5488a6303b21b7c0ff90aa82e71b6c422807b00921d946678d871a663664232838d1ed6248451b81fb1339058e6678d87197e05d416e817b028e06a46838d9919ee05cc28184c309a236441eb81631b1a0e34243853c82c73bdc79681d4801b101c1fe8d8d001a365207ac07b0092333c4228d871c6e05d40b18d07030a03d40a381cf1b323dac67b8de10dbe1b9c2b2847d0d1e0f0a0b1c175018601ec4228d870db634cc0098e37197e072c6c6800d1b2a04841fc8d9b1b220f5c0b186cf0b4a0a646b541638e76058c6cc400d908a361c03d8049199e38dc65f838b001a36620e5c80507c6361c65f84010812101c1fd8d911b3a366c6ca8973064e033c4e986cb0e561cc41df8c7f05d636040d0830b03960b0413c8d48836b19ac88b410d86020432090c3fd15ed02ae0da862a804304ac3b28113004202ac4c6897d1346197434187bf0d6e206c4f7880f0c320a4c12440ab824204ac089802111be197405584391b5502ae27a8765008a02ac10388471355081e34187b90f7e1f043c087470e821dec12a8b0e815736ac1a186f101562202090c12b0eca044c4d9812109ea35a44d884f71c9a26ba090c76502560114010899b12ee26cc089865d097613c43298e331f16203a089c23d004204ac33f86a10226261c1378ad30e72123a089c0210cfe1a84301848f1afd00860908021040e04ac4c283bb130d0086090812b131a1d942788207024201140958021131615dc08981611ca5081e103812102562622090c9e7047e1d9411e804502420aa410382a505f2292a152c76502c20aa4022823d004215dc15242a985521d94022823d004213c4329812b02423e2c1584121a01e04841228a1306ae45c2090c2f5055a192c09042b1947e1efc35b84b102c215dc4f184130646389a156c2f5056a284a010d00f00410aa632e823d040e04ac15489d5082616bc44688fe85531d9427886531f16011211ec2f90479081e095825d0cfe15b4022820705521d9409589b313d61bc419e83471a8e35fa154c8810eca1bc4137833d1a8e2d0a12ec5b312b9081e2f28050804300841e3816b040e137a11ecf9f168609bc884412b85fe1d9411e812b0d0e1f043bd87bf0d6e0c0c17d87e31046207c884826f1442194c2788f8b0e2e1e22114c61504ba14ea095c765047a12dc0958e4d168504ae11e84b11509048e2e081230b89019628c82f7053e08a4154812b0b5a1ec403780648553194402c857d0ece1f9c5da412b923204ac82a83ee845312542fa82f70b5a08a42e6831112823162114c2291fca26a214fc2f7050b0a1414f898110050a7e188829f0ab6192214fc29f026e02a433b9071002e202c354429f853e0dcc2298a88853f19443b384fd005e079462c42858cee19441a8835909fa0c44142857d122d0a16843804f1691074e1ac835109fa19441bd855b043a1d5a054c67d0ca20dec0e9871f0ab62acc011835106b2087401480471c3a127c52282cb059a0b3c05480b3142e129421a8e671d3909ee433894a84d711ec02688108077373c66f803a84cf) (ReplayFast.packedGroup 6 0x7a2079cae7160613dc1af8de681e3258c02240e58ea60af423440d58cd62d22065c66b169219d4335827f0511029e19f813880b715740cb80a6806324a47238ee9001a032c4e785cd0062016c29b833b149a02fc39680d0819724a44e787e30196375c2e6870b001a076c669889b1d820bba065c00d0b9a188c774862907fe226c70685cd0c4618a41ff800d1252391c77480d501ca273c77d8cd312c638044e68e052246016c20a813f0d12055c0fa80cb1b12320206aced30b7614da05dc0bb0a4e0352074c6230d52214c35340dd81ba2432072c2ed0169038658282f914e903764e18a0c81ab02ec06285790c4609d435440538326098411386fd00a503460af862281973f0c30d40bb8be621e478d400d80860032054c5cd0b06273c77380e10919010e1f781810bce1f6402140a79d82334a021c14d05da179c08a82e7148616b46f483ef104e0ddc0a6855d0cfe173417380bb04e227b201bc04305fe00da042ce6d139a116a01bc03715461f8c01b85cb18f21d9201bc0370086008c3dc875505f226144c3898905e6260a01bc0850ab633440f3804f006e19ec1578b5d1b9a38a42cf88fb043208ba042c55b009e010c33d82af1b9a39b44e6845b010a38a40b5838e810b194429b86ef0e0d010e0218085014e256417e88fb1141029e021808505f60c0c47d88b0810b02143c480a705f6288c50e8a1f09661044717890c814f02143c4895d12b225844ad84b308222a0c47a4085810a156c02189cf0b9a3e7c51e8add032e07b454585251bb50216042874b0f11021633d8085144e28f472880230f821dec3df86b7062208a2042c67f0c22021433d80a902aa25744ac88f50de6256a021c043014e02ce2fb85cb0ab60abc18881f31b99029e05387e28087029c51380230f6e37c43df86b70086172c2e68e6b0f1221ac4e88fc11495010e01180a707c2289c3dc87550166010c3c48baf067a156c0cb86510cf61edc6f880cb1d42440c18285d10f2223bc2cf8e75073e41a2065c65100461ee43aa8a5d08ce10ec157864c80871f043bd87b71be21efc35b87b90eaa010c52580cb1f8239aa021cea1217a13ec67e831f1492010c0bf8fa28197292c879878e814f273c05380cb01a2061c3c4830500461ee43aa80d51cd6429453e8a6d14b60bcc52340d58ab6194433d85cb12c6065c19582d31e4103464e780a701960c142ad867b00461ee43aa8037059a41b42cf83790ba221a46fa85cb0165032e0538b0f019620c43b240cb939e1e2401187b71be21ee43b48b1f21be140489d82d102023792059ca7d17b229b48798e2c814f008c0538311226a13d473580270f721da45a18b1f11f24422053c601004e19ec05381e0815307843008027014f17dc3288e9111120b4c4574023814e1a0c32d802321bd029e01186830cb6029617f83de8047040c0114077897635fa01fc1d32059008e0118ea7161d008e65880230d0e19fc03b803f05fe021201fc03f096901de01186870cfe107401fc29f00a1008e01f86830cb63a9c011887b0e99008e01f802300ca01dc052842d084a14a40628511038e1d92052c023014a06dc2a840a5839e1d9203bc2af061a089462c40658d061964753841905fe27fa01fc0230d0e32c404f4023804600fc343814d02a900fe343802302aa1a0c32c865b0caa3a9c57c86f5177e11bc2de40238d0e008c25d8f9e8047019401180770d061964753803f00ca008c0548daa807f2d6c445887e804701dc34386830cb23a9c01f84bb014a008c4ff812b17a9029656d812b135500fe5e5812b13e5008e224865317be0dec76a821d007e008c09e80a5016e401429540a58892219c23b87e1077101de34386830cb21954753867f0cd2224c09b80a906f63b5410e910d014a18f422888511d3a276c05987c900ee1ca453c83ae80cb0194081823f0d0e1a0c32c84bb1b56029c17c8890814f17b4733903d06f63a9442882d71041019608180650d0e19fc5e4812b1705027e0aa8f11063210b4108408580a2018c0428a27013e1efc35b8e272211027e5138687147e12ec17d882514460a1450e408585f6018c04286830cb632c451140858cee1efc35b82e10c2d019e40280d080c3201436c400f900a003a029c805014d012640286d6808f201436a4005800a30ca01bc55b0ca2011c01b821d00c201244ee868d130223441a88053093e13f4466404980c2156c01b8ad91b1a019c02383890b163264641808507fe01244798d9106521cfc364809f010e210465f409f806e36341c4858b00ce02141ff8061008e01244798d9106521cf470f835906a2156c10e8651093e037434c40498ab62b64360804912621c0c1d440858ab600dc56c8c99076101860658037900a019c2ad86510cf6162c160837506f616646a48061006e172c1768cd303ce23240cb82230d323b046ca8c83036214dc6af80d509aa136c132821f1b36066c683403781ca162c1d18c830712019c2cc8d490582011c8948d91010a365406a80371a660d546cc868d06f6156c07489cf11c2216c7a587871abe027c10f8cbf1d061152074c68d05360ea2072c68d008e019c8948d91010a36542ad86c11b0e0f4c49b89bb17020a3c14d8d6a810b16641c4855b0ada0e941d0868d190626043608d87142232fc1a683d70f0e219414e86b080cf011c2ad867b0b3e)))) (q (q (ReplayFast.packedGroup 6 0x2143d7405b818202c4211403d82aa312a002c0050e16193c17386510ca6082460d81330a9a046400881db01f20c1c61840058e1618fc002827504e63162002c2c1000a11f4328863d13b21df475e82091c7a0a645208ced018e04dc04e8ed51b56016c5f28bed17d62fa45fa803d019a03dc0c8840f025a025202dc77d1c7a18f400281371daa36ac02d8c13073a305202dc63d000a3b546d5865104121df4329805b18420e641ae8c1c80b718f40028ed51b5638f43be809d1482276432886390c9e194c09980f700ee181c2eb811b1886128c1cc87a9187500ae32886531b56311c5fc839913d10026328864f02b500163278b49000a1e2400280090056194c00880650f7e1adc3dc863b0d2209c4492805b1fc22ff423e80630a623fac61385a9050e185c30c8067010e25a448a81fd1aa1021e06783eb04da0bfc18080e301321b3c36586d30e121d0c39a85e30836195c84281ff20c5019e3298a6505fe2712031c6530256271401080230f721d543c0812b0ca6004428d8657136a090401a81f880b70014015865300220a1c3288bd300ca1efc35b805b178e389c5bb405b99b600240158651153218ec348827111da19443298b990bba36ac25c8c4a805700ac31d865300220014004869104e2249466d865100b6077c62780631fd6309c136858d18823e24199808701de1c6469a8e0301da063c6258bf91832019c2ed85e117ad021e329801103be313c2c68c4104da1944043809f042a194405785d9129902be3288950813f2b3c2ec8acc810f311c1c4833305823f845fe80cf0ec630940438bf919da0e8c69c8a5e810f076411982171e51018e20084030dba31042c68c271bd20b3c61a405b8ca60044002863b0d22002431c863d0d5e389468485be805718ec3298011000a002434882710c7218f40158c4f0c1a3e9c684402b800a194c008802b0f720192015c7810f12194c00886510bb203e47d24009800a194c0088605189e0a1c0048e6b0ca60044328802b12d62f4a015c65300221a7c02280230f721e040478b7d1c122dea004c6530022194473585df0ba62f5c558804500461ee43c08ba306390016328863b0ca60014045808710ea3ff402d8c2518522ff40088251016a205c40e88150bbe313a002c02b01ce1a4c348870b000a0024676847104ea03aa004c0c30b6e021436e40058056050c385802b01ce018c23e86390c7e193c31e8d0d001212741d58c5905ce0012042c795081202ba02dc6510c9e3ff441c8c24805700ac03186510c9e08241738a311a92306c1198760805718fc0318c591e3209d43be8ebd0ca204dc32986910c7a03447b38a8900b605a401588fd14a60eca031c06304e6039c14c406384e608b40f7863f02ba3c647b6405b8e16276471e8a41140d004600887648087172c02d40118022018c33f8051008a010c2e5855d0ca2258c6698197113614dc4e68ec111ae1c1c2fe905480c7004402280430bce3c442e480e8802300440a68062802319fc02880631b5e004437683211d5a0abc18880430ca21574155804f01663f9462c808480ef12e403b40638fc600463b2876b002201143b2850b1686018c04f83bb13ca03ca04fc0a521bd018e3b28011008a142c72440118022009c01187b90ed232c418891371d5a13d40b08063013e032c2648e4f087e2e22065ccb106223ab489b84f5004e008c3dc876902c2018c04f80110545027e02186a90ba2058401187bf0d6e1ee43b4802705f6185c3b784c91019018e79d876d099100463b2804300c629ec2778027008a14142f38dc70b921a9c2b4851505d600440e881891781018e17b89cf0eca071404f814d1201010e02180630c72035c06a80cb168619d4079ce4922120eec86f40cb81962d0c02180270cee19cc33a865501e603d42568f3b01c210fc72482f915722b8415381bc81eb03cc0658b430cee19cc33a865501ea39241008241091e26bc4bb856f0d7903d615f8e4919ba2202079c063008618e406bc5cb04a61d92065c04300c6032c2e5863904a606d2065c66b0cee12645a18043004e19ac33a87490ce61eb432a82a7228606f459140638cd619dc0f54049939e1e22021cb430cee035408980cb0caa010c34287bf0d6e01240318a2714522944713829112cd018e06a86770226012450580cb01aa19dc08980490caa1a143dc87690eaa19d40318eb305f203ca031c0d50cee044c024830100861954065868500c63cec06b88331189035e3db8723054e1fcc17c85a680c70be457340498caa032c06a80430d0a19dc33a80f5144e011488487c10ef633f42a0819508261efc35b87b90eaa1d1c6ef8e270ba21fd413180d706463a4440f8a23076a01247d18f4300c636a207ac0d50caa032c02186850f6e1c8c3dc87550cee011433a80f508d2044417c82ff0576261408087f30b4e2632080c2f9107a169c55e40f5809e07dc21e82bf08c6347417c878f15c1010e33b80d502260114065867501ea041c080843d0212010c4b241098cea10f451641078cee01143c48043150228a441990728203032c06a8677022603d417c86770cea080c3aa8469022204045888833119d040633b804500862c5441988d281eb19dc02280f500861e2207ac43f0cee011433a86550d0a1ee43aa876908ce282c07980f50b921e2207ac6750c820be43c48a730bce) (q (ReplayFast.packedGroup 6 0x197472e80bd168500863b28047154236ac7248b43097200840238027009a1d94120809304b22b82026c6570cba2b1a023cdab1c923cec0208011168612e4289875b0f8239646f58ac6808339245518020807b05ac79d40398cfe0b9c0004035800611b2002c5cb033e0012015cea11f322a3a00ccbab0c96393427881cf1e9e22cc47240138006094a005c55d0b963bec091832d078a006409d878280130abc18782ef05e2090c0b280c4800f0d146d5400584f23332001c003186a054c3498151000e154400480050d22189462586930c9e194c6278c2f188e0f44309803508fa2e9a003c00b000e312c00186930d220e946208c0f14ee0f42005cd6d0005001e00180071c0a30d400181511b56312c34986510c9e194c3488c3d07a2004c1a040079b56312c0058007187a0e5c623400b9b56312c6208391188d00263b1800b0056002400186510c9e194c62580390746309461e84650a7e29aa01cc00b0012043c61a80030ca2193c0a58133168900ae3b180031c6e000c61a8151029600ac6d580090d26193c329818d007200f40208c1117f6308c0be8a690069010600486510c9e04ca01ec00517fe300412b8ca8807336ac00186510c72193c329863d13ee272c0b68345180e3014255804d0f52128c4eb402b986a054c0014009986a000c0a98cdb0012002c087802b007230d400180790296102c31c863f07ee0b8c1408a55018900e60018c350296193c685402b801636ac6258013896600d2005cc350056011a004cc350012002c32980030ca218e4327863d029605442508c07007a016c31783e08017002c0018693021e063471b83890016043c0ba80090ca600442e880050ca200e40098041185a30546248c4301b606541f48c171afe06fc37b86ff0e6a106c1a3887d17960184737403980060e94029400b986a000c005802b00720e940238053989a312c62084830069011e349869107a100e661a802b0016002432980110ba200140098039008230b460a8c491886036c1f48c171afe289c08887e511d6014c73740418ca611946228d7e807300ac32980030c72193c31e8c07188a289c0a584a10219004e3298c4b188a35fc009807b180900ae0a880028027194c6bf807b144e000c32886390c9e18f41d1849d00b6431442d400b8012194c6d5807718950026349854a800f000c328865319fd000e001802b0012019c00286930d2218a431185b71d9210ac00540038c7e0bc400180090026136420181af0056019c00286910eee059c213894b0799000e004801309b2100c04480030056019c31d86390c7a128c08280070e2a109c2ee87bb0799001e00480130c72000c31e84a3020a06bc044802b00ce0014003851d04f601ba009c013011200ac0048067000a1a443148623085609f409040138c7e000c31d86390026168c00486910b8a01d427082ee8027019c00286910c46019c0158085084e10ac00483fd0d2618fc140800b0026022c03240138d26002404283fd00ce00ac213842b0016025a001cbf90056021469a8005185e00e43498009080e019c01580850856109c00286910c46002c1c480d30082000c039400b8d4a0a0c05540038d8e011c042800300ce0014348802b0c460a041d0855908560024203904100da0022001cc27000a194400180250026083c18b40038d6a019c30880d30c7e18e417180050d22188c015842708560024031800b0006302c0d487a30e4e01ba031c64f05ce30c202bc38900e1011e033800510ae002424d81b30056019c00286930c721a4431e842b084e02ec296402b80ae312c5fc8067005601fa004c0090ca2194c1ae800900c5010611a8237184e0104612400980ce021431e8639008e12746258427075e002401e8c2480eb001403386910c45011e0428067010e011c69a83050c7218f425080050d22188c2e884270ca2193c3298c4b189a303c02d80a7090a0d1c5c5801100e9011e61b80851a6a019c0428bf9010e31340d086390d5618f425084270712017400286510c9e194c01c8c4b181e30bc242805b014e034c130834700e22e346bf86bf09fe011a043cc4d00ce02145fc8c35084e021c61a81491831021e69a8c4b0d26194c348853501b235fc5138111028a0f42042c06700ff001442b407b895a00d2036c63f14a9019609082f080af312c6d586510ca6015c5f9838d06ba2fc202bcdab0ca2194c1cd839506ba30e2015c3fb0d261a446d58065043600ac23e8057006a0f42033c6510c9e0142031cdab17f20194625402b8ca2194c1d087a88013016432886530c4e0d92002c009000a019c01588b919b6018a015c02b0012001431d863900da44845fc80191c1d01b60338cdb001200147ec80639882018c38586b080cf00ac0048dab000a019c5fc80e711b201ec61e80190706283a033c02b001218ec31c859f11862fe4073807b003201fa015c0670012001431d8639005603bc1c283fb086618742cf82730ef900ae004806d0055019e0048dab0ca2194c1ae8c3e80cb0e6c61e40639b5619443298c47071627a2004ccdb0011016e0a0893c807b194432786530512216c51281ff02822eea004c009000a018c01e870b0c761a4413880c500b60a82031c06301ce03bc1d840638ca218ec327869100ca09c438580630f2a33b4028800510be365a032c005007a0022031c70b0186) (ReplayFast.packedGroup 6 0x2b4092400d812a028c127800c800b02543c4809702060a6c005801d016a005c00c801f01be026c0a7814502a2029c22b8005081a13d4018897f01c2009c6b98d79090e33c200ec01d15ea01da00ec095012e040c00b8045003d005e7cf8765012e45c408e8aab012a022408185311756000c0058179089a191c08e8097014601bc0b2801d002e09ac0458049085e026c27c80a100a10076456831b05d60a0c00e85c6804f009c482892f05220c72016c09708e9009670d8fb300d9005e0168025002e015a03ac09d08e9011e2e7804680e700b400b858680a3023c0288c9300ea327a028c05100e6370a05cc00b10a9023602f808c814f026c0534031880e025c08183870f8e113423940018062000200fc01f000102d61ed8000816707c400040b18d120002057c671000102b63378000815719b400040a985f2248a053c14f0a9e0004723824a81470b9400040998002391c575405f9c8e000202bc55300dd014e4948000809301243fd842f0206014c0bc805680931fec08180490305014e02981031ba2015c27b818280a7014c2d84045829e011202bc0a7214100ce06080b101860ff404c4009800200e40018473069e040c7748267104e01e2002c20901f2040c22e805f0536028c6578ce918e2032401980570d8a1c6c0048005090a14c45e883c11a5d029e0018baa8147082407c805f053634b2050c097020603ec19a408b811622d204fcdc91bba018c652409d9f0e000204dcee90001026638c8078812f13c43b240958d1e0002049c00107b600c4217408f9b7e37440318c9a811b0004344866d0021011600090870aa220ec02240438112010a045c44d06c2047c2864079800601e2043cd130089021621e86610d65020621e81bc8087023402140458a9622cc022407f81fe210a03dcca3098a319a03cc03900d901de001803908e900261c48008800b0e240024075872236aa039c3931b55018e1ca8daa80a7105c6d54051873a36aa027c36b1b5501262578daa808b130c297404389c63cea020c16f1e7500fe0b88f3a807313a479d40199542006201bc6671c8900a600580a080472bac4a38307123900861a18daa802307246d5400d8f7a0112005d087000300045a44009800212fa002c0010981000e2258f3a8003000c014876500020044278804d0cfe23ec028400380521d94000801109e2013433f800d00a2010c6d74001800600a40008077009e002c4e686ee800701dc02780730ec900060018021055e00a433f80010ec21d94031820900a2172400980050c8215ac15980091aba3164171825f02962ada004c00900060084014867f00a2172418680d08013001432086470006008415785d100720c1401b40058eca00a400180210cfe01442e4801300461ee43b48529055e0004031803f002e0acc02085d10bd617a401b8009060a026c28b82f118b2058408d837109e20012020c003005219fc02885c9008100fe01480030cfe01442e4803f0083170412180d0807f1d940148003004219fc02885c90026082429482af00c617442f48009006e0c1428b855310de010443882e901f234fa01bc0631bea2c92001c765000200a42e5855d135a000c021885d03ae065c1418594804f009c4fe82931321009e146828f165100060008076800b3cec43884c91c9e2b8a000c0290ac60bb42e58001006e19ec01f800511960cbc0134005855e0002001ce6d009d00063b080031b5600a400280530b96158c33f82e70f2e00043c38c831c620e746ca4003809200a42b185cb032e06e48588ec10006048a024c0290b9631940088053216201245648563032e1d8476081d70ba21e5c5d985c3022d014e01485cb0ac616e438081971d8101264d081e50e3d00a63f1802900ea2c3a022c8b71b5500a603b89cf0ec2012403c8029167e17440228053156600da029c437167e0bec596402980f2012403b89cf009e07dc3b080290cae01144c980531b7a028c10989fb0e3e00da014c079009201dc75387bf0d6e1d8411581dd1f7210340228991006e00a4522407980923a9c3df86b70ec236ac03c807b045628d44c2407b9b563a9c3df86b70ec226dc05c899280f310dc7354049809201de0318e4880eb1d94123801080e713ac0b5807183161f2a036c4dd1e75019e0938f3a80c715b433f876500da13bc03380630089019e3b2806700222c3c32b8b4300461ee43c08071010239ac2ab9031011e402c884845f052901c6036876509de15b433f806280db019c5a1812b1f3e09bc12e40678eca15b433f881b00a101962558daa80c7013402840619b56218c69e405b92e2246c50d8a330e262a9a029c24d1401000e001913e809b000c7c5404780062daa020c003157500e600186e0806b000c786402780061932006c0390019006e0018696801b008402282ed001a011c217801b004e0d4c2be857f008236ac2a187c3009a17e410d844900690136711859708023a42023c00309da008400d8ed1004d0106010835b004f03c4010401b809e0082006c04500420034027801b00b22ed200dc96300410036010800d135a17344e7889b0036156c35c85b9175e065c80189cd0b363b040f280a915ae0cac49d85970bde23cc01380ad056e2abc4fa40279b5610c42a1401b8042006c02280030b9a15744b181971d82424c4784021808239246d5802111be))) (q (q (ReplayFast.packedGroup 5 0x4400d801f004e02c4057810300620074455809d1f2a0dbc276854b00c2008404f87e90f662a74098829700c6318c447848712390086009800b0041006e276801d1156088400d4021801203e2008c09d0022009c016401180220084217808c804301a43b240118022027408180970162002c239884f08ea02bc322834f0042365c05b80c1115a015c03f8a9a8043027404b8473069e02c40578475109e002c0088021016e0304456805700fe002c05880af0182191454d4021812e0084011804d0042004404b809d020602c40578473004601a401280bf099e002c0bc807b0c8a2ab471480350e5e27242f8402581621914057800b1535008e0588645015e002c3458a9a8043027404b8473069e02c40578475109e002c05a8011011203fc01780210d16009402388428043025c04e884f08e60d3c23a80ff011200bc08180b100620044267836f001605e4320864500d200a442180bf035a06640108949012e0274239810306de11d405880af0062002c00e872f1e9600d454e8091026203f40114021848a3be2008c09d020600e4021802100ce01e401f8041104e00441d78357069e02c400584d7076244f40e080af0066147c012c43503ea01ca008c02100f200e40088025013a11cc0498cca804b027423c8093106e0134134401182060042010c103004200cc008810304950086081800b0ee21914058401380020012004c09b1102000e02988df0012000c2ec8a2f0bbe39ac0008a290b920b042c5890d01ba256400082c10b1607f402a400985f6000c2ef85d9060e39ac3b28789000217240098c791c924424513895f0056017c4b0400385f2013c2c680490aaa0a9c160865f0b16000c34d82c300121c343af8491008900260048b43087a0112004c43b02062bac0048445007200940288cfa80070be402480210e4a1f3432f82a70aaa000c5a180990aaa0a9c32f843d0f3a02140728e8e80073954163810315d612242808d37000600e419e84728043197c15380490aaa1c343c082f9009e0854847805f00120084054404f85f2012415382c100da013c5a18007008b01145754007800e15540328636809f01240368555054e197c2c5810315d6013c2c9878d0f261c3435d843b088a0b2401c8481004a3712036c2ff00921554153865f00be0024691877f00ea2d0c058864300d901d6645898480db025c239833d1a6d00265758445087a2d0c03b8009006201b46e2848119f501b6245847f1a010146018807680930bfc2ec82f9131e00044ca401d812e007403a4045849e0252018c1450129009e0a88094803b053c04a4019854e198c5d18555042a02043bf801795d6) (ReplayFast.packedGroup 4 0x26009800b0012026c029805a8013014c00280090022026c00a88df03762202008c09b00be00440298009003622ec3b2401b803e22fc513801f05f625844ab801b11a9007e0058a33003e008404d8a2a80430014514890d1686000c0298a0d17ba1e343c08c8b143d007e486800d8002003200ec6110025006e3b98bdc80271d840098209001b026c00d80110f12007400682ff05f201ac4c8400d803e007400680110f12014c001909b0f4e1f4455e86b71bbe2ad200ec053003a237a00fc01b00a60be455f401d8036004418382ff132200145a180530026335c006801b0022002c00182151ab618143fb89631a86450402f833d046222f2006c05f0026002c006876509de073c03880870079003600980b10156003200dc013016202ac00d8305001b39b40068ec10b29003602580590019006e00887890162014c055801d05f61d8400d8968803b2434515801b8f4e01ac5064019858a1f3c319873280271e2400987610022014c46f83070f4e026c44040138ec2004400d856d0536004c00282ff00a6237c5a189850032026c4c8401b8ec20044029800b1c921d94669806f1cd6331c04d85d501663814302803a8027153403e89588023002c58740058136004400e84ed00263dc400240138022004c00f809d1f2a006c62f820a8037)) (q (ReplayFast.packedGroup 3 0x400180b90aaa083410a843d000e15d43bf82f9002d001e106843d0882110c10a81ff0cce0a9c2aa834908c6444411d85730e3a017438787250f1a08e401b87dd0592003c5ee8bb901a61bac0ce81e307ea020a001c0010006001c0ff820d17ba002c23185730f19001e00385550002004c02f8009087a0292004c05f0006199c15383010e1a002444a87cd15d622ec63d892a800f0004003805f0149002e15c878d17b9001e00082a7000d0026001878b098d00063b0801300160024000809b1531002e0058009003e00540008a9f0022014c50a4015803a002c00f8ab10022014c50c4011800608541838019220d) (ReplayFast.packedGroup 0 0x4d88810ec200040068e48800300145a1805311be))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24033 : (runProg 6 (evenMask 217) (s24033,get4 s24033 0) p24033).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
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
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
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
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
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
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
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
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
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
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h52 h64 h76 h84 h86 h90 h93 h96 h102 h108 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s24033 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4201 u86 86) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z882,(R Z5307 u86 86),Z882,Z882⟩,⟨(R u71 Z2016 71),Z6126,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2868⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4670,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1174 71),(R Z5391 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2193,(R (R Z6844 u28 28) u108 108),Z2193,Z2193⟩,(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨(R u65 Z421 65),(R (R Z5065 u84 84) u86 86),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5618 u96 96),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2413,(R (R (R Z7288 u52 52) u108 108) u116 116),Z2413,Z2413⟩,Z3477⟩,⟨⟨(R u30 Z669 30),(R Z5218 u86 86),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1814,(R Z5750 u102 102),Z1814,Z1814⟩,⟨(R Z2607 u116 116),(R (R (R Z7739 u28 28) u52 52) u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4262 u90 90) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z954,(R (R Z5342 u90 90) u96 96),Z954,Z954⟩,⟨Z2061,Z6382,Z2061,Z2061⟩,(R (R Z2925 u116 116) u128 128)⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R Z4921 u86 86) u90 90),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R (R Z1233 u84 84) u96 96),(R Z5408 u90 90),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R Z2238 u108 108),(R (R (R Z6879 u52 52) u108 108) u116 116),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z484,(R (R Z5115 u84 84) u96 96),Z484,Z484⟩,⟨Z1614,(R Z5639 u96 96),Z1614,Z1614⟩,⟨Z2444,(R (R Z7488 u52 52) u116 116),Z2444,Z2444⟩,Z3568⟩,⟨⟨(R u7 Z725 7),(R Z5250 u86 86),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1845,Z5782,Z1845,Z1845⟩,⟨(R Z2662 u116 116),(R (R Z7785 u52 52) u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4334,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1044 u29 29),(R Z5359 u90 90),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u57 Z2091 57),(R (R Z6646 u52 52) u116 116),(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z331 71),(R Z4950 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1341,(R Z5439 u96 96),Z1341,Z1341⟩,⟨(R Z2268 u12 12),(R (R Z7007 u52 52) u116 116),(R Z2268 u12 12),(R Z2268 u12 12)⟩,Z3352⟩,⟨⟨(R u76 Z573 76),(R Z5159 u84 84),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1723,Z5671,Z1723,Z1723⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z7566 u52 52) u116 116),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3656⟩,⟨⟨(R Z781 u12 12),(R Z5269 u86 86),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1897,Z5814,Z1897,Z1897⟩,⟨(R Z2767 u125 125),(R (R Z7825 u52 52) u116 116),(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4510,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5375 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2140,Z6761,Z2140,Z2140⟩,(R u57 Z3030 57)⟩,⟨⟨(R u71 Z363 71),Z5014,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1392,(R (R Z5599 u96 96) u102 102),Z1392,Z1392⟩,⟨(R Z2345 u125 125),(R Z7167 u108 108),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3413⟩,⟨⟨Z599,(R (R Z5199 u86 86) u90 90),Z599,Z599⟩,⟨(R Z1761 u102 102),Z5706,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u121 Z2542 121),(R (R Z7665 u52 52) u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3719⟩,⟨⟨(R u1 Z827 1),(R Z5288 u86 86),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5871,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z2842,(R Z4070 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4208 u86 86),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R Z5311 u86 86),(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨(R u71 Z2022 71),(R (R Z6162 u52 52) u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2874⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4706,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1187,(R Z5395 u90 90),Z1187,Z1187⟩,⟨Z2202,Z6858,Z2202,Z2202⟩,(R (R (R Z3118 u108 108) u116 116) u128 128)⟩,⟨⟨(R u65 Z430 65),(R (R Z5072 u84 84) u86 86),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1574 u29 29),(R Z5622 u96 96),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2430,(R Z7392 u108 108),Z2430,Z2430⟩,Z3501⟩,⟨⟨(R Z702 u94 94),(R (R Z5238 u86 86) u96 96),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1818,Z5758,Z1818,Z1818⟩,⟨(R Z2612 u116 116),(R Z7749 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4274 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z966 u84 84),(R (R Z5346 u90 90) u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2074,(R (R Z6486 u52 52) u116 116),Z2074,Z2074⟩,(R (R Z2930 u116 116) u128 128)⟩,⟨⟨(R u71 Z318 71),(R Z4931 u86 86),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1250 57),(R Z5412 u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2243,(R (R Z6899 u52 52) u116 116),Z2243,Z2243⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R Z515 u12 12),(R (R Z5119 u84 84) u96 96),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u1 Z1672 1),(R Z5644 u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2450,(R Z7512 u28 28),Z2450,Z2450⟩,Z3579⟩,⟨⟨(R u71 Z740 71),(R Z5256 u86 86),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1865 u108 108) u116 116),Z5787,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨Z2719,(R Z7799 u108 108),Z2719,Z2719⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4426 u96 96) u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1077,(R (R Z5363 u90 90) u102 102),Z1077,Z1077⟩,⟨(R u121 Z2112 121),(R Z6690 u108 108),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z335 7),(R Z4982 u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1365 u28 28),Z5480,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7058 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3359⟩,⟨⟨(R u76 Z578 76),(R Z5172 u84 84),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1732,Z5678,Z1732,Z1732⟩,⟨(R (R Z2501 u108 108) u128 128),(R (R (R Z7595 u28 28) u52 52) u116 116),(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,Z3674⟩,⟨⟨Z788,(R Z5274 u86 86),Z788,Z788⟩,⟨(R Z1919 u102 102),Z5841,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u126 Z2800 126),(R (R Z7832 u52 52) u116 116),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3880⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4562,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5379 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6786,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z367 71),Z5040,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u93 Z1485 93),(R (R Z5604 u96 96) u102 102),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u126 Z2380 126),Z7204,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3424⟩,⟨⟨(R u93 Z631 93),(R (R Z5203 u86 86) u90 90),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1765,(R Z5715 u102 102),Z1765,Z1765⟩,⟨(R u121 Z2550 121),(R (R Z7693 u28 28) u108 108),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3735⟩,⟨⟨(R u65 Z845 65),(R Z5292 u86 86),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1986 7),Z5962,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2854,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4222 u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R Z916 u84 84) u86 86) u90 90),(R Z5318 u90 90),(R (R (R Z916 u84 84) u86 86) u90 90),(R (R (R Z916 u84 84) u86 86) u90 90)⟩,⟨Z2042,Z6294,Z2042,Z2042⟩,Z2878⟩,⟨⟨Z267,(R (R Z4904 u84 84) u86 86),Z267,Z267⟩,⟨Z1197,(R Z5399 u90 90),Z1197,Z1197⟩,⟨Z2215,(R Z6865 u108 108),Z2215,Z2215⟩,(R u126 Z3204 126)⟩,⟨⟨Z459,(R (R Z5079 u84 84) u90 90),Z459,Z459⟩,⟨(R u93 Z1592 93),(R Z5626 u96 96),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2434,(R (R Z7442 u52 52) u116 116),Z2434,Z2434⟩,Z3512⟩,⟨⟨(R u7 Z710 7),(R (R Z5242 u86 86) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1823,Z5768,Z1823,Z1823⟩,⟨(R Z2635 u52 52),(R (R (R Z7757 u28 28) u52 52) u116 116),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3789⟩⟩,⟨⟨⟨Z35,(R Z4286 u90 90),Z35,Z35⟩,⟨Z971,(R (R Z5350 u90 90) u96 96),Z971,Z971⟩,⟨(R Z2078 u102 102),(R Z6534 u28 28),(R Z2078 u102 102),(R Z2078 u102 102)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z322 71),(R (R Z4939 u90 90) u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1276 121),(R Z5416 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2248,(R (R Z6957 u52 52) u116 116),Z2248,Z2248⟩,Z3319⟩,⟨⟨(R u76 Z523 76),(R (R Z5124 u84 84) u96 96),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u65 Z1695 65),(R Z5650 u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2454,(R (R Z7520 u52 52) u116 116),Z2454,Z2454⟩,Z3620⟩,⟨⟨(R u71 Z748 71),(R (R Z5260 u86 86) u102 102),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1869 u108 108) u116 116),Z5796,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z7810 u52 52) u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4442 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1082,(R (R Z5367 u90 90) u102 102),Z1082,Z1082⟩,⟨(R u121 Z2121 121),(R Z6727 u108 108),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u7 Z339 7),(R Z4987 u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1377,Z5506,Z1377,Z1377⟩,⟨Z2325,Z7145,Z2325,Z2325⟩,Z3376⟩,⟨⟨(R u76 Z586 76),(R Z5182 u84 84),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1741,Z5691,Z1741,Z1741⟩,⟨(R (R Z2506 u108 108) u128 128),(R Z7623 u108 108),(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩,Z3696⟩,⟨⟨Z799,(R Z5278 u86 86),Z799,Z799⟩,⟨Z1923,Z5852,Z1923,Z1923⟩,⟨Z2825,(R Z7843 u108 108),Z2825,Z2825⟩,Z3884⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4594,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u71 Z1158 71),(R Z5383 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2180,Z6795,Z2180,Z2180⟩,(R u121 Z3048 121)⟩,⟨⟨Z387,Z5047,Z387,Z387⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5609 u96 96),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R u126 Z2393 126),(R (R Z7246 u52 52) u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3430⟩,⟨⟨(R u93 Z644 93),(R (R Z5207 u86 86) u90 90),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1791,(R Z5723 u102 102),Z1791,Z1791⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7714 u108 108),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3756⟩,⟨⟨(R u65 Z853 65),(R Z5296 u86 86),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1993 7),Z5998,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2858,(R Z4154 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4248 u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z940,(R Z5324 u90 90),Z940,Z940⟩,⟨Z2050,(R (R Z6342 u52 52) u116 116),Z2050,Z2050⟩,(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨⟨Z271,(R Z4914 u84 84),Z271,Z271⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),(R Z5403 u90 90),(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,⟨Z2232,(R Z6874 u108 108),Z2232,Z2232⟩,Z3211⟩,⟨⟨Z473,(R (R Z5086 u84 84) u90 90),Z473,Z473⟩,⟨Z1598,(R Z5631 u96 96),Z1598,Z1598⟩,⟨Z2439,(R (R Z7481 u52 52) u116 116),Z2439,Z2439⟩,Z3550⟩,⟨⟨(R u7 Z719 7),(R (R Z5246 u86 86) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1831,Z5774,Z1831,Z1831⟩,⟨Z2658,(R (R (R (R Z7764 u28 28) u52 52) u108 108) u116 116),Z2658,Z2658⟩,Z3805⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4308 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5354 u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R Z2082 u102 102),Z6602,(R Z2082 u102 102),(R Z2082 u102 102)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u71 Z327 71),(R Z4945 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u30 Z1293 30),(R Z5434 u96 96),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2256,(R Z6993 u28 28),Z2256,Z2256⟩,Z3337⟩,⟨⟨Z531,(R Z5148 u84 84),Z531,Z531⟩,⟨(R u65 Z1703 65),Z5665,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2472,(R (R Z7550 u52 52) u116 116),Z2472,Z2472⟩,Z3644⟩,⟨⟨Z758,(R (R Z5265 u86 86) u102 102),Z758,Z758⟩,⟨Z1885,Z5804,Z1885,Z1885⟩,⟨Z2758,(R (R Z7817 u52 52) u116 116),Z2758,Z2758⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4458 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u30 Z1093 30),(R (R Z5371 u90 90) u102 102),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u121 Z2128 121),(R Z6744 u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z343 7),Z4995,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1388,(R Z5591 u96 96),Z1388,Z1388⟩,⟨Z2336,Z7155,Z2336,Z2336⟩,Z3385⟩,⟨⟨(R (R u76 Z595 76) u108 108),(R (R (R Z5195 u86 86) u90 90) u96 96),(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨Z1754,Z5699,Z1754,Z1754⟩,⟨(R u57 Z2518 57),(R (R Z7630 u52 52) u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3712⟩,⟨⟨(R u1 Z814 1),(R Z5284 u86 86),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1937,Z5864,Z1937,Z1937⟩,⟨Z2830,(R (R Z7848 u52 52) u116 116),Z2830,Z2830⟩,(R Z4050 u84 84)⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4642,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u71 Z1167 71),(R Z5387 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2187,(R (R Z6837 u52 52) u116 116),Z2187,Z2187⟩,(R u121 Z3058 121)⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5060 u84 84) u86 86) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5614 u96 96),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2404,(R (R Z7263 u52 52) u116 116),Z2404,Z2404⟩,Z3470⟩,⟨⟨Z654,(R Z5212 u86 86),Z654,Z654⟩,⟨Z1797,(R Z5741 u102 102),Z1797,Z1797⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z7728 u52 52) u108 108) u116 116),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3760⟩,⟨⟨Z871,(R Z5302 u86 86),Z871,Z871⟩,⟨(R u71 Z2007 71),(R (R Z6022 u52 52) u116 116),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2863,(R (R Z4190 u86 86) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4202 u86 86) u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z883,(R Z5308 u86 86),Z883,Z883⟩,⟨(R u71 Z2018 71),(R Z6130 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2869⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4686,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1175 71),(R Z5392 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2194,(R (R (R Z6846 u28 28) u52 52) u116 116),Z2194,Z2194⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u65 Z422 65),(R (R Z5066 u84 84) u86 86),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5619 u96 96),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2423,(R (R Z7290 u52 52) u116 116),Z2423,Z2423⟩,Z3489⟩,⟨⟨Z679,(R (R Z5235 u86 86) u96 96),Z679,Z679⟩,⟨Z1815,(R Z5751 u102 102),Z1815,Z1815⟩,⟨(R Z2608 u116 116),(R Z7742 u28 28),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4263 u90 90) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z958,(R (R Z5343 u90 90) u96 96),Z958,Z958⟩,⟨Z2062,(R Z6386 u108 108),Z2062,Z2062⟩,(R (R Z2926 u116 116) u128 128)⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R Z4924 u86 86) u96 96),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u96 96),(R Z5409 u90 90),(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R (R Z1234 u84 84) u86 86) u96 96)⟩,⟨(R Z2239 u108 108),(R (R Z6881 u52 52) u116 116),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3256⟩,⟨⟨(R Z491 u90 90),(R (R (R Z5116 u84 84) u96 96) u102 102),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u30 Z1620 30),(R Z5641 u96 96),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2446,(R Z7497 u108 108),Z2446,Z2446⟩,Z3572⟩,⟨⟨(R u71 Z733 71),(R Z5251 u86 86),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1848,Z5783,Z1848,Z1848⟩,⟨(R Z2663 u116 116),(R (R (R Z7792 u52 52) u108 108) u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4362,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1064 93),(R Z5360 u90 90),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u57 Z2093 57),(R Z6674 u108 108),(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z332 71),(R Z4951 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1358,(R Z5440 u96 96),Z1358,Z1358⟩,⟨Z2295,(R (R Z7034 u52 52) u116 116),Z2295,Z2295⟩,Z3353⟩,⟨⟨(R u76 Z574 76),(R Z5162 u84 84),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1724,Z5673,Z1724,Z1724⟩,⟨Z2482,(R (R Z7586 u52 52) u116 116),Z2482,Z2482⟩,Z3661⟩,⟨⟨(R Z783 u12 12),(R Z5270 u86 86),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1908,Z5817,Z1908,Z1908⟩,⟨(R Z2769 u125 125),(R Z7827 u108 108),(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4546 u102 102),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5376 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2145,(R (R Z6762 u52 52) u116 116),Z2145,Z2145⟩,(R u57 Z3031 57)⟩,⟨⟨(R u71 Z364 71),Z5019,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1393,(R (R Z5600 u96 96) u102 102),Z1393,Z1393⟩,⟨(R Z2346 u125 125),(R (R (R Z7168 u52 52) u108 108) u116 116),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3415⟩,⟨⟨(R Z620 u29 29),(R (R Z5200 u86 86) u90 90),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1762,Z5707,Z1762,Z1762⟩,⟨(R u121 Z2544 121),(R Z7690 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3725⟩,⟨⟨Z833,(R Z5289 u86 86),Z833,Z833⟩,⟨Z1977,Z5872,Z1977,Z1977⟩,Z2851,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4210 u86 86) u102 102),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z913 u84 84) u86 86),(R Z5312 u86 86),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u71 Z2023 71),Z6174,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z2875⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4708,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1191,(R Z5396 u90 90),Z1191,Z1191⟩,⟨Z2204,(R Z6859 u108 108),Z2204,Z2204⟩,(R (R Z3120 u108 108) u128 128)⟩,⟨⟨(R u65 Z431 65),(R (R Z5073 u84 84) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1579 u29 29),(R Z5623 u96 96),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2431,Z7400,Z2431,Z2431⟩,Z3503⟩,⟨⟨(R Z703 u94 94),(R (R Z5239 u86 86) u96 96),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1819,Z5759,Z1819,Z1819⟩,⟨Z2613,(R (R Z7750 u28 28) u108 108),Z2613,Z2613⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4276 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z967 u84 84),(R (R Z5347 u90 90) u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2075,Z6506,Z2075,Z2075⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z319 71),(R Z4932 u86 86),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1251 57),(R Z5413 u90 90),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2244,(R Z6922 u28 28),Z2244,Z2244⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R Z517 u12 12),(R (R Z5120 u84 84) u96 96),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u65 Z1689 65),(R Z5645 u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2451,Z7517,Z2451,Z2451⟩,Z3606⟩,⟨⟨(R u71 Z742 71),(R Z5257 u86 86),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1866 u108 108),Z5788,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2735,(R (R Z7801 u52 52) u116 116),Z2735,Z2735⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4430 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u30 Z1078 30),(R (R Z5364 u90 90) u102 102),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u121 Z2115 121),(R (R (R Z6694 u52 52) u108 108) u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z336 7),(R Z4983 u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1369,Z5495,Z1369,Z1369⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7072 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3372⟩,⟨⟨(R u76 Z580 76),(R Z5176 u84 84),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1734,Z5679,Z1734,Z1734⟩,⟨(R (R Z2503 u108 108) u128 128),(R Z7614 u108 108),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,Z3675⟩,⟨⟨(R u76 Z791 76),(R Z5275 u86 86),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R Z1920 u102 102),Z5842,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u126 Z2803 126),(R Z7833 u108 108),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4582,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1146 7),(R Z5380 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6788,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u121 Z3045 121)⟩,⟨⟨(R u71 Z368 71),Z5041,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u93 Z1487 93),(R (R Z5606 u96 96) u102 102),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u126 Z2384 126),Z7212,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3425⟩,⟨⟨(R u93 Z635 93),(R (R Z5204 u86 86) u90 90),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1773,(R Z5717 u102 102),Z1773,Z1773⟩,⟨(R u121 Z2551 121),(R (R (R Z7695 u28 28) u52 52) u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3737⟩,⟨⟨(R u65 Z847 65),(R Z5293 u86 86),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1987 7),Z5970,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2855,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4232 u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z917,(R Z5320 u90 90),Z917,Z917⟩,⟨Z2044,Z6330,Z2044,Z2044⟩,Z2888⟩,⟨⟨Z268,(R (R Z4905 u84 84) u90 90),Z268,Z268⟩,⟨Z1200,(R Z5400 u90 90),Z1200,Z1200⟩,⟨Z2226,Z6866,Z2226,Z2226⟩,(R u126 Z3205 126)⟩,⟨⟨(R Z461 u12 12),(R (R Z5081 u84 84) u90 90),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u93 Z1594 93),(R Z5628 u96 96),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2435,(R Z7446 u28 28),Z2435,Z2435⟩,Z3515⟩,⟨⟨(R u7 Z713 7),(R (R Z5243 u86 86) u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1825,Z5771,Z1825,Z1825⟩,⟨(R Z2637 u52 52),(R (R Z7759 u28 28) u108 108),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3792⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4290 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z973,(R (R Z5351 u90 90) u96 96),Z973,Z973⟩,⟨(R Z2079 u102 102),(R (R Z6554 u28 28) u108 108),(R Z2079 u102 102),(R Z2079 u102 102)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z324 71),(R (R Z4941 u90 90) u102 102),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1277 121),(R Z5417 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2250,(R (R Z6980 u52 52) u116 116),Z2250,Z2250⟩,Z3323⟩,⟨⟨(R u76 Z525 76),(R (R Z5125 u84 84) u96 96),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u65 Z1698 65),(R Z5651 u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2459,(R (R (R Z7529 u28 28) u52 52) u116 116),Z2459,Z2459⟩,Z3633⟩,⟨⟨(R u71 Z749 71),(R (R Z5261 u86 86) u102 102),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1870 u108 108) u116 116),Z5799,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R Z2745 u61 61),(R Z7812 u108 108),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4446 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u30 Z1084 30),(R (R Z5368 u90 90) u102 102),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u121 Z2123 121),Z6740,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u7 Z340 7),(R Z4988 u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1378,(R (R Z5587 u96 96) u102 102),Z1378,Z1378⟩,⟨Z2330,(R Z7148 u108 108),Z2330,Z2330⟩,Z3380⟩,⟨⟨(R u76 Z589 76),(R Z5190 u84 84),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1746,Z5692,Z1746,Z1746⟩,⟨Z2507,(R (R Z7625 u52 52) u116 116),Z2507,Z2507⟩,Z3707⟩,⟨⟨(R u76 Z802 76),(R Z5281 u86 86),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1925,Z5854,Z1925,Z1925⟩,⟨Z2826,(R (R (R Z7844 u52 52) u108 108) u116 116),Z2826,Z2826⟩,Z3885⟩⟩,⟨⟨⟨Z164,Z4602,Z164,Z164⟩,⟨(R u71 Z1161 71),(R Z5384 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2183 u108 108),(R Z6802 u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u121 Z3055 121)⟩,⟨⟨(R u1 Z389 1),Z5052,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5610 u96 96),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R Z2396 u102 102),(R Z7250 u28 28),(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3443⟩,⟨⟨Z647,(R (R Z5209 u86 86) u96 96),Z647,Z647⟩,⟨Z1793,(R Z5729 u102 102),Z1793,Z1793⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z7716 u52 52) u116 116),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3757⟩,⟨⟨(R u65 Z854 65),(R Z5297 u86 86),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1995 7),Z6002,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2859,(R Z4182 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4250 u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z941,(R Z5326 u90 90),Z941,Z941⟩,⟨Z2052,(R Z6362 u28 28),Z2052,Z2052⟩,Z2907⟩,⟨⟨Z284,(R Z4915 u84 84),Z284,Z284⟩,⟨(R (R (R Z1230 u84 84) u86 86) u96 96),(R Z5404 u90 90),(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R (R Z1230 u84 84) u86 86) u96 96)⟩,⟨Z2233,Z6875,Z2233,Z2233⟩,Z3231⟩,⟨⟨(R u76 Z477 76),(R (R Z5087 u84 84) u90 90),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1604 u96 96),(R Z5632 u96 96),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2440,(R Z7483 u108 108),Z2440,Z2440⟩,Z3560⟩,⟨⟨(R u7 Z720 7),(R (R Z5247 u86 86) u102 102),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1833,Z5777,Z1833,Z1833⟩,⟨Z2659,(R (R (R Z7766 u28 28) u52 52) u116 116),Z2659,Z2659⟩,Z3806⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4310 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5355 u90 90),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z2083,(R Z6614 u108 108),Z2083,Z2083⟩,(R u121 Z2951 121)⟩,⟨⟨(R u71 Z328 71),(R Z4946 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u30 Z1294 30),(R Z5435 u96 96),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2259,(R Z6995 u28 28),Z2259,Z2259⟩,Z3339⟩,⟨⟨Z535,(R Z5150 u84 84),Z535,Z535⟩,⟨(R u65 Z1704 65),Z5666,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7561 u108 108),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3645⟩,⟨⟨Z774,(R (R Z5266 u86 86) u102 102),Z774,Z774⟩,⟨Z1888,Z5805,Z1888,Z1888⟩,⟨Z2761,(R (R Z7821 u52 52) u116 116),Z2761,Z2761⟩,Z3860⟩⟩,⟨⟨⟨Z88,(R Z4462 u96 96),Z88,Z88⟩,⟨Z1129,(R (R Z5372 u90 90) u102 102),Z1129,Z1129⟩,⟨Z2131,(R (R Z6746 u52 52) u116 116),Z2131,Z2131⟩,(R u57 Z3021 57)⟩,⟨⟨(R u7 Z344 7),Z5000,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1389,(R Z5592 u96 96),Z1389,Z1389⟩,⟨Z2339,(R (R Z7156 u52 52) u116 116),Z2339,Z2339⟩,Z3386⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R (R Z5196 u86 86) u90 90),(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨Z1758,Z5701,Z1758,Z1758⟩,⟨(R u121 Z2535 121),(R (R Z7632 u52 52) u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3713⟩,⟨⟨(R u1 Z819 1),(R Z5285 u86 86),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5866,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2831,(R (R (R Z7849 u52 52) u108 108) u116 116),Z2831,Z2831⟩,(R Z4057 u90 90)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4646,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1169 71),(R Z5388 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2188 u108 108),(R Z6840 u28 28),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u1 Z404 1),(R (R Z5061 u84 84) u86 86),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5615 u96 96),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2407,(R (R Z7276 u52 52) u116 116),Z2407,Z2407⟩,Z3471⟩,⟨⟨Z657,(R Z5214 u86 86),Z657,Z657⟩,⟨Z1799,(R Z5744 u102 102),Z1799,Z1799⟩,⟨Z2592,(R (R Z7730 u52 52) u116 116),Z2592,Z2592⟩,Z3762⟩,⟨⟨Z875,(R Z5303 u86 86),Z875,Z875⟩,⟨(R u71 Z2010 71),Z6046,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z2864,(R (R Z4191 u86 86) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4203 u86 86) u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z885,(R Z5309 u86 86),Z885,Z885⟩,⟨(R u71 Z2019 71),Z6138,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2872⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4688,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1177,(R Z5393 u90 90),Z1177,Z1177⟩,⟨Z2196,(R (R Z6854 u52 52) u116 116),Z2196,Z2196⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u65 Z424 65),(R (R Z5068 u84 84) u86 86),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1553,(R Z5620 u96 96),Z1553,Z1553⟩,⟨Z2428,(R Z7297 u28 28),Z2428,Z2428⟩,Z3498⟩,⟨⟨(R Z699 u94 94),(R (R (R Z5236 u86 86) u96 96) u102 102),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1816,Z5754,Z1816,Z1816⟩,⟨(R Z2610 u116 116),(R Z7743 u28 28),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4264 u90 90) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z961,(R (R Z5344 u90 90) u96 96),Z961,Z961⟩,⟨Z2064,(R (R Z6394 u52 52) u116 116),Z2064,Z2064⟩,(R Z2928 u128 128)⟩,⟨⟨(R u7 Z304 7),(R (R Z4926 u86 86) u102 102),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1235,(R Z5410 u90 90),Z1235,Z1235⟩,⟨(R Z2240 u108 108),(R (R Z6883 u52 52) u116 116),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3257⟩,⟨⟨Z493,(R (R Z5117 u84 84) u96 96),Z493,Z493⟩,⟨(R u1 Z1663 1),(R Z5642 u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2448,(R (R Z7499 u52 52) u116 116),Z2448,Z2448⟩,Z3574⟩,⟨⟨(R u71 Z736 71),(R Z5254 u86 86),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1851,Z5785,Z1851,Z1851⟩,⟨(R Z2664 u116 116),(R (R Z7794 u52 52) u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4366,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1067 93),(R Z5361 u90 90),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u57 Z2095 57),Z6678,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z333 71),Z4960,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1363 u28 28),(R Z5441 u96 96),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2310,(R (R Z7036 u52 52) u116 116),Z2310,Z2310⟩,Z3355⟩,⟨⟨(R u76 Z575 76),(R Z5163 u84 84),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1726,Z5674,Z1726,Z1726⟩,⟨Z2489,(R Z7590 u28 28),Z2489,Z2489⟩,Z3663⟩,⟨⟨(R Z784 u12 12),(R Z5272 u86 86),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1909,Z5827,Z1909,Z1909⟩,⟨(R Z2770 u125 125),(R (R (R Z7828 u52 52) u108 108) u116 116),(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4548 u102 102),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5377 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2151,(R Z6775 u108 108),Z2151,Z2151⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z365 71),Z5022,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u76 Z1430 76),(R (R Z5601 u96 96) u102 102),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2347 u125 125),(R (R Z7170 u52 52) u116 116),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3417⟩,⟨⟨(R u93 Z628 93),(R (R Z5201 u86 86) u90 90),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R Z1763 u102 102),(R Z5708 u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u121 Z2547 121),(R Z7691 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3729⟩,⟨⟨(R u65 Z840 65),(R Z5290 u86 86),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1981 7),Z5954,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2852,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4212 u86 86) u102 102),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5314 u90 90) u96 96),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2030,Z6178,Z2030,Z2030⟩,Z2876⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4716,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1193,(R Z5397 u90 90),Z1193,Z1193⟩,⟨Z2207,(R (R Z6861 u52 52) u116 116),Z2207,Z2207⟩,(R (R Z3121 u108 108) u116 116)⟩,⟨⟨Z436,(R (R (R Z5075 u84 84) u90 90) u96 96),Z436,Z436⟩,⟨(R u93 Z1590 93),(R Z5624 u96 96),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2432,(R Z7407 u108 108),Z2432,Z2432⟩,Z3505⟩,⟨⟨(R Z704 u94 94),(R (R Z5240 u86 86) u96 96),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1820,Z5760,Z1820,Z1820⟩,⟨Z2632,(R (R (R Z7752 u28 28) u52 52) u116 116),Z2632,Z2632⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4278 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z968 u84 84),(R (R Z5348 u90 90) u96 96),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2076,(R Z6518 u108 108),Z2076,Z2076⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z320 71),(R Z4933 u86 86),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1256 u29 29),(R Z5414 u90 90),(R Z1256 u29 29),(R Z1256 u29 29)⟩,⟨Z2245,(R Z6936 u28 28),Z2245,Z2245⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R Z518 u12 12),(R (R Z5121 u84 84) u96 96),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u65 Z1692 65),(R Z5647 u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2452,(R Z7518 u108 108),Z2452,Z2452⟩,Z3611⟩,⟨⟨(R u71 Z745 71),(R (R Z5258 u86 86) u102 102),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1867 u116 116),Z5790,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z7806 u52 52) u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4434 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1079,(R (R Z5365 u90 90) u102 102),Z1079,Z1079⟩,⟨(R u121 Z2117 121),(R (R Z6702 u52 52) u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u7 Z337 7),(R Z4984 u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1372,Z5496,Z1372,Z1372⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7091 u108 108),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3373⟩,⟨⟨(R u76 Z583 76),(R Z5180 u84 84),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1735,Z5687,Z1735,Z1735⟩,⟨(R Z2504 u128 128),(R (R Z7616 u52 52) u116 116),(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3677⟩,⟨⟨(R u76 Z795 76),(R Z5276 u86 86),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1921 u102 102),Z5846,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u126 Z2809 126),Z7834,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3882⟩⟩,⟨⟨⟨Z141,Z4586,Z141,Z141⟩,⟨(R u7 Z1148 7),(R Z5381 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6789 u108 108),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 Z369 71),Z5042,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u93 Z1490 93),(R (R Z5607 u96 96) u102 102),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u126 Z2386 126),(R Z7217 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3427⟩,⟨⟨Z638,(R (R Z5205 u86 86) u90 90),Z638,Z638⟩,⟨Z1787,(R Z5718 u102 102),Z1787,Z1787⟩,⟨Z2560,Z7705,Z2560,Z2560⟩,Z3738⟩,⟨⟨(R u65 Z849 65),(R Z5294 u86 86),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1990 7),Z5974,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2856,(R (R Z4124 u84 84) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4236 u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z926,(R Z5321 u90 90),Z926,Z926⟩,⟨Z2045,(R Z6334 u108 108),Z2045,Z2045⟩,(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨⟨Z269,(R (R Z4908 u84 84) u96 96),Z269,Z269⟩,⟨Z1203,(R Z5401 u90 90),Z1203,Z1203⟩,⟨Z2228,(R (R Z6867 u52 52) u116 116),Z2228,Z2228⟩,(R u126 Z3207 126)⟩,⟨⟨(R Z462 u12 12),(R (R Z5083 u84 84) u90 90),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u93 Z1595 93),(R Z5629 u96 96),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2437,(R (R (R Z7451 u28 28) u52 52) u116 116),Z2437,Z2437⟩,Z3524⟩,⟨⟨(R u7 Z714 7),(R (R Z5244 u86 86) u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1827,Z5772,Z1827,Z1827⟩,⟨Z2655,(R (R (R Z7761 u28 28) u52 52) u116 116),Z2655,Z2655⟩,Z3801⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4294 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z976,(R (R Z5352 u90 90) u102 102),Z976,Z976⟩,⟨(R Z2080 u102 102),(R (R (R Z6562 u28 28) u52 52) u116 116),(R Z2080 u102 102),(R Z2080 u102 102)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z325 71),(R Z4942 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5432 u96 96) u102 102),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2253,(R Z6982 u28 28),Z2253,Z2253⟩,Z3326⟩,⟨⟨(R u76 Z526 76),(R (R Z5126 u84 84) u96 96),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u65 Z1700 65),(R Z5655 u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2461,(R Z7535 u108 108),Z2461,Z2461⟩,Z3641⟩,⟨⟨(R u71 Z751 71),(R (R Z5263 u86 86) u102 102),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1871,Z5800,Z1871,Z1871⟩,⟨Z2748,(R (R (R Z7813 u52 52) u108 108) u116 116),Z2748,Z2748⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4450 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u30 Z1087 30),(R (R Z5369 u90 90) u102 102),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u121 Z2125 121),Z6741,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3018⟩,⟨⟨(R u7 Z341 7),(R Z4989 u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1381,(R Z5588 u96 96),Z1381,Z1381⟩,⟨Z2332,Z7153,Z2332,Z2332⟩,Z3382⟩,⟨⟨(R u76 Z593 76),(R Z5191 u84 84),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1752,Z5696,Z1752,Z1752⟩,⟨(R u57 Z2509 57),(R Z7627 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3708⟩,⟨⟨(R Z808 u96 96),(R Z5282 u86 86),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1928,Z5856,Z1928,Z1928⟩,⟨Z2827,(R (R Z7846 u52 52) u116 116),Z2827,Z2827⟩,(R Z3923 u96 96)⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4614,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u71 Z1163 71),(R Z5385 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2185 u108 108),(R (R Z6804 u52 52) u116 116),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u121 Z3056 121)⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5057 u84 84) u86 86) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5611 u96 96),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2401,(R (R Z7253 u28 28) u108 108),Z2401,Z2401⟩,Z3447⟩,⟨⟨Z652,(R Z5210 u86 86),Z652,Z652⟩,⟨Z1794,(R Z5736 u102 102),Z1794,Z1794⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z7723 u108 108),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3758⟩,⟨⟨(R u65 Z856 65),(R Z5299 u86 86),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1996 7),Z6010,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2860,(R Z4186 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4252 u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z942,(R (R Z5340 u90 90) u96 96),Z942,Z942⟩,⟨Z2054,Z6370,Z2054,Z2054⟩,Z2914⟩,⟨⟨(R Z295 u102 102),(R Z4919 u84 84),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R Z1231 u84 84) u86 86),(R Z5406 u90 90),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨(R Z2236 u108 108),(R (R Z6876 u52 52) u116 116),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u76 Z479 76),(R Z5093 u84 84),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u30 Z1608 30),(R Z5636 u96 96),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2441,(R (R (R Z7484 u52 52) u108 108) u116 116),Z2441,Z2441⟩,Z3563⟩,⟨⟨(R u7 Z722 7),(R Z5248 u86 86),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1836,Z5779,Z1836,Z1836⟩,⟨(R Z2660 u116 116),(R (R (R Z7768 u28 28) u52 52) u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3808⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4317 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z5356 u90 90),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u57 Z2086 57),(R (R Z6622 u52 52) u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u71 Z329 71),(R Z4947 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u30 Z1305 30),(R Z5436 u96 96),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R Z2264 u12 12),(R Z6996 u28 28),(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3341⟩,⟨⟨Z538,(R Z5155 u84 84),Z538,Z538⟩,⟨Z1712,Z5669,Z1712,Z1712⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R (R Z7562 u52 52) u108 108) u116 116),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3647⟩,⟨⟨(R Z779 u12 12),(R (R Z5267 u86 86) u102 102),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1893,Z5806,Z1893,Z1893⟩,⟨Z2764,(R Z7823 u108 108),Z2764,Z2764⟩,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4466 u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5373 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2136,Z6757,Z2136,Z2136⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z361 71),(R Z5008 u102 102),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1390,(R Z5596 u96 96),Z1390,Z1390⟩,⟨(R Z2342 u125 125),Z7160,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3388⟩,⟨⟨(R (R u76 Z597 76) u108 108),(R (R (R Z5197 u86 86) u90 90) u102 102),(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨(R Z1759 u102 102),Z5702,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u121 Z2538 121),(R (R Z7641 u52 52) u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3716⟩,⟨⟨(R u1 Z823 1),(R Z5286 u86 86),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5868,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2832,(R (R (R Z7851 u52 52) u108 108) u116 116),Z2832,Z2832⟩,(R Z4058 u90 90)⟩⟩,⟨⟨⟨Z194,Z4649,Z194,Z194⟩,⟨(R u71 Z1171 71),(R Z5389 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2189,(R Z6841 u28 28),Z2189,Z2189⟩,(R u121 Z3060 121)⟩,⟨⟨(R u65 Z415 65),(R (R Z5063 u84 84) u86 86),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5616 u96 96),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2408,(R Z7283 u108 108),Z2408,Z2408⟩,Z3472⟩,⟨⟨Z663,(R Z5215 u86 86),Z663,Z663⟩,⟨Z1808,(R Z5746 u102 102),Z1808,Z1808⟩,⟨Z2596,(R (R Z7732 u52 52) u116 116),Z2596,Z2596⟩,Z3763⟩,⟨⟨Z877,(R Z5304 u86 86),Z877,Z877⟩,⟨(R u71 Z2012 71),(R (R Z6094 u52 52) u116 116),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2865,(R (R Z4192 u86 86) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4204 u86 86) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R Z5310 u86 86),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨(R u71 Z2021 71),(R Z6154 u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z2873⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4702,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1182,(R Z5394 u90 90),Z1182,Z1182⟩,⟨Z2198,Z6856,Z2198,Z2198⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u65 Z428 65),(R (R Z5071 u84 84) u86 86),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1560,(R Z5621 u96 96),Z1560,Z1560⟩,⟨Z2429,(R (R (R Z7360 u28 28) u52 52) u116 116),Z2429,Z2429⟩,Z3500⟩,⟨⟨(R Z701 u94 94),(R (R Z5237 u86 86) u96 96),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1817,Z5755,Z1817,Z1817⟩,⟨Z2611,(R (R (R Z7746 u28 28) u52 52) u116 116),Z2611,Z2611⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4266 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z964 u84 84),(R (R Z5345 u90 90) u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2073,(R (R Z6442 u52 52) u116 116),Z2073,Z2073⟩,(R (R Z2929 u116 116) u128 128)⟩,⟨⟨(R u7 Z317 7),(R Z4928 u86 86),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1239 57),(R Z5411 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2241,(R Z6891 u28 28),Z2241,Z2241⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R Z514 u12 12),(R (R Z5118 u84 84) u96 96),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u1 Z1666 1),(R Z5643 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2449,(R (R Z7510 u52 52) u116 116),Z2449,Z2449⟩,Z3575⟩,⟨⟨(R u71 Z739 71),(R Z5255 u86 86),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1857,Z5786,Z1857,Z1857⟩,⟨Z2665,Z7798,Z2665,Z2665⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4422 u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1072 u86 86),(R Z5362 u90 90),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u57 Z2099 57),(R (R Z6682 u52 52) u116 116),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u121 Z2961 121)⟩,⟨⟨Z334,(R Z4981 u96 96),Z334,Z334⟩,⟨(R Z1364 u28 28),(R Z5442 u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7050,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3357⟩,⟨⟨(R u76 Z577 76),(R Z5164 u84 84),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1729,Z5677,Z1729,Z1729⟩,⟨Z2495,(R (R Z7593 u28 28) u108 108),Z2495,Z2495⟩,Z3672⟩,⟨⟨(R u76 Z785 76),(R Z5273 u86 86),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1914,Z5838,Z1914,Z1914⟩,⟨(R Z2771 u125 125),(R (R Z7830 u52 52) u116 116),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4554,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5378 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z6777 u52 52) u116 116),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z366 71),Z5027,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R Z5602 u96 96) u102 102),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R u126 Z2377 126),(R (R Z7172 u52 52) u116 116),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3422⟩,⟨⟨Z629,(R (R Z5202 u86 86) u90 90),Z629,Z629⟩,⟨(R Z1764 u102 102),(R Z5710 u102 102),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u121 Z2548 121),(R Z7692 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3733⟩,⟨⟨(R u65 Z843 65),(R Z5291 u86 86),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1984 7),Z5958,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2853,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4216 u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z915 u86 86) u90 90),(R Z5317 u90 90),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z2041,(R (R Z6226 u52 52) u116 116),Z2041,Z2041⟩,Z2877⟩,⟨⟨Z247,Z4730,Z247,Z247⟩,⟨Z1195,(R Z5398 u90 90),Z1195,Z1195⟩,⟨Z2212,Z6864,Z2212,Z2212⟩,(R (R (R Z3123 u108 108) u116 116) u128 128)⟩,⟨⟨Z440,(R (R Z5076 u84 84) u90 90),Z440,Z440⟩,⟨(R u93 Z1591 93),(R Z5625 u96 96),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2433,(R (R Z7421 u52 52) u116 116),Z2433,Z2433⟩,Z3509⟩,⟨⟨Z705,(R (R Z5241 u86 86) u96 96),Z705,Z705⟩,⟨Z1822,Z5766,Z1822,Z1822⟩,⟨(R Z2634 u52 52),(R Z7754 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4282 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z969,(R (R Z5349 u90 90) u96 96),Z969,Z969⟩,⟨(R Z2077 u102 102),(R (R Z6526 u52 52) u116 116),(R Z2077 u102 102),(R Z2077 u102 102)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z321 71),(R Z4935 u86 86),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5415 u90 90),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2247,Z6948,Z2247,Z2247⟩,(R Z3263 u125 125)⟩,⟨⟨Z519,(R (R Z5122 u84 84) u96 96),Z519,Z519⟩,⟨(R u65 Z1694 65),(R Z5648 u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2453,Z7519,Z2453,Z2453⟩,Z3613⟩,⟨⟨(R u71 Z746 71),(R (R Z5259 u86 86) u102 102),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1868 u108 108) u116 116),Z5794,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7808 u108 108),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4438 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u30 Z1081 30),(R (R Z5366 u90 90) u102 102),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u121 Z2119 121),(R (R Z6710 u52 52) u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u7 Z338 7),(R Z4985 u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1375,Z5498,Z1375,Z1375⟩,⟨Z2323,(R (R (R Z7135 u28 28) u52 52) u116 116),Z2323,Z2323⟩,Z3375⟩,⟨⟨(R u76 Z584 76),(R Z5181 u84 84),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1740,Z5690,Z1740,Z1740⟩,⟨(R (R Z2505 u108 108) u128 128),(R (R Z7621 u52 52) u116 116),(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,Z3690⟩,⟨⟨(R u76 Z797 76),(R Z5277 u86 86),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1922 u102 102),Z5850,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2821 u86 86) u102 102),(R (R Z7842 u52 52) u116 116),(R (R Z2821 u86 86) u102 102),(R (R Z2821 u86 86) u102 102)⟩,Z3883⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4590,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u7 Z1149 7),(R Z5382 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2171,(R (R Z6791 u52 52) u116 116),Z2171,Z2171⟩,(R u121 Z3047 121)⟩,⟨⟨(R u71 Z370 71),Z5043,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5608 u96 96),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R u126 Z2390 126),(R Z7223 u108 108),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3428⟩,⟨⟨(R u93 Z641 93),(R (R Z5206 u86 86) u90 90),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1788,(R Z5719 u102 102),Z1788,Z1788⟩,⟨Z2570,(R Z7708 u108 108),Z2570,Z2570⟩,Z3739⟩,⟨⟨(R u65 Z851 65),(R Z5295 u86 86),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1992 7),(R Z5990 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2857,(R (R Z4138 u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4240 u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z938,(R Z5323 u90 90),Z938,Z938⟩,⟨Z2047,Z6338,Z2047,Z2047⟩,(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨⟨Z270,(R Z4912 u84 84),Z270,Z270⟩,⟨Z1207,(R Z5402 u90 90),Z1207,Z1207⟩,⟨Z2230,(R (R Z6872 u52 52) u116 116),Z2230,Z2230⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨(R u76 Z470 76),(R (R Z5085 u84 84) u90 90),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1597,(R Z5630 u96 96),Z1597,Z1597⟩,⟨Z2438,(R (R Z7472 u52 52) u116 116),Z2438,Z2438⟩,Z3547⟩,⟨⟨(R u7 Z716 7),(R (R Z5245 u86 86) u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1829,Z5773,Z1829,Z1829⟩,⟨Z2656,(R (R Z7763 u28 28) u108 108),Z2656,Z2656⟩,Z3803⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4306 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z982,(R Z5353 u90 90),Z982,Z982⟩,⟨Z2081,(R (R Z6594 u52 52) u116 116),Z2081,Z2081⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u71 Z326 71),(R Z4943 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5433 u96 96),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2254,(R (R Z6990 u52 52) u116 116),Z2254,Z2254⟩,Z3335⟩,⟨⟨(R u76 Z529 76),(R (R Z5146 u84 84) u102 102),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u65 Z1701 65),Z5663,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2463,Z7549,Z2463,Z2463⟩,Z3642⟩,⟨⟨Z754,(R (R Z5264 u86 86) u102 102),Z754,Z754⟩,⟨Z1879,Z5801,Z1879,Z1879⟩,⟨Z2757,(R (R Z7815 u52 52) u116 116),Z2757,Z2757⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4454 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1088,(R (R Z5370 u90 90) u102 102),Z1088,Z1088⟩,⟨(R u121 Z2126 121),Z6743,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u7 Z342 7),(R Z4990 u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1384,(R Z5589 u96 96),Z1384,Z1384⟩,⟨Z2334,(R Z7154 u108 108),Z2334,Z2334⟩,Z3384⟩,⟨⟨(R (R u76 Z594 76) u108 108),(R (R Z5193 u86 86) u90 90),(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨Z1753,Z5698,Z1753,Z1753⟩,⟨(R u57 Z2512 57),(R (R (R Z7628 u52 52) u108 108) u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3710⟩,⟨⟨Z811,(R Z5283 u86 86),Z811,Z811⟩,⟨Z1931,Z5861,Z1931,Z1931⟩,⟨Z2829,Z7847,Z2829,Z2829⟩,Z3967⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4618,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u71 Z1165 71),(R Z5386 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2186 u108 108),(R (R Z6816 u52 52) u116 116),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u121 Z3057 121)⟩,⟨⟨(R u1 Z395 1),(R (R Z5058 u84 84) u86 86),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5613 u96 96),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2402,(R (R (R Z7255 u28 28) u52 52) u116 116),Z2402,Z2402⟩,Z3469⟩,⟨⟨Z653,(R (R Z5211 u86 86) u102 102),Z653,Z653⟩,⟨Z1796,(R Z5738 u102 102),Z1796,Z1796⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7727 u108 108),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3759⟩,⟨⟨Z864,(R Z5301 u86 86),Z864,Z864⟩,⟨(R u7 Z1997 7),(R Z6014 u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2862,(R (R Z4189 u86 86) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4261 u90 90) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z943,(R (R (R Z5341 u90 90) u96 96) u102 102),Z943,Z943⟩,⟨Z2055,Z6374,Z2055,Z2055⟩,Z2920⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z4920 u84 84),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R (R Z1232 u86 86) u96 96),(R Z5407 u90 90),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨(R Z2237 u108 108),(R Z6878 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u76 Z481 76),(R Z5096 u84 84),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u30 Z1609 30),(R Z5637 u96 96),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2443,(R (R Z7486 u52 52) u116 116),Z2443,Z2443⟩,Z3564⟩,⟨⟨(R u7 Z723 7),(R Z5249 u86 86),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1839 u52 52),Z5780,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R Z2661 u116 116),(R (R Z7780 u52 52) u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4318 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1023,(R Z5357 u90 90),Z1023,Z1023⟩,⟨(R u57 Z2089 57),(R Z6638 u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u71 Z330 71),(R Z4948 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5438 u96 96),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2266 u12 12),(R (R (R Z6999 u28 28) u52 52) u116 116),(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z3351⟩,⟨⟨Z545,(R Z5158 u84 84),Z545,Z545⟩,⟨Z1720,Z5670,Z1720,Z1720⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z7564 u52 52) u116 116),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3651⟩,⟨⟨(R Z780 u12 12),(R Z5268 u86 86),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1894,Z5810,Z1894,Z1894⟩,⟨(R Z2766 u125 125),Z7824,(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4506,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5374 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2138,(R Z6760 u108 108),Z2138,Z2138⟩,(R u57 Z3029 57)⟩,⟨⟨(R u71 Z362 71),Z5012,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1391,(R (R Z5598 u96 96) u102 102),Z1391,Z1391⟩,⟨(R Z2344 u125 125),(R Z7163 u108 108),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3412⟩,⟨⟨(R (R u76 Z598 76) u108 108),(R (R Z5198 u86 86) u90 90),(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨(R Z1760 u102 102),Z5704,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u121 Z2541 121),(R (R (R Z7650 u28 28) u52 52) u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3718⟩,⟨⟨(R u1 Z825 1),(R Z5287 u86 86),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5869,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z2836,Z4062⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4666,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1172 71),(R Z5390 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2191,(R Z6843 u28 28),Z2191,Z2191⟩,Z3071⟩,⟨⟨(R u65 Z418 65),(R (R Z5064 u84 84) u86 86),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5617 u96 96),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2409,(R Z7287 u108 108),Z2409,Z2409⟩,Z3475⟩,⟨⟨(R u30 Z664 30),(R Z5216 u86 86),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1813,(R Z5748 u102 102),Z1813,Z1813⟩,⟨Z2605,(R Z7738 u28 28),Z2605,Z2605⟩,Z3775⟩,⟨⟨Z879,(R Z5306 u86 86),Z879,Z879⟩,⟨(R u71 Z2013 71),Z6114,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z2866,(R Z4194 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24033 ok24033)
