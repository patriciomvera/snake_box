import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s32573 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3416479) (lf 999913472794493008) (lf 57349)) (node (lf 11476967587) (lf 119859653607488) (lf 11476967587) (lf 11476967587)) (node (lf 6778560579) (lf 1080987068757049408) (lf 6778560579) (lf 6778560579)) (node (lf 16175177957) (lf 1130514568553513002) (lf 16175177957) (lf 16175177957))) (node (node (lf 10268778629) (lf 900819990092513334) (lf 10268778629) (lf 10268778629)) (node (lf 58827026571307) (lf 8412679162496524402732) (lf 58827026571307) (lf 58827026571307)) (node (lf 129207314800843) (lf 15301853284) (lf 129207314800843) (lf 129207314800843)) (node (lf 1859763) (lf 7231790284410349322248) (lf 1859763) (lf 1859763))) (node (node (lf 1812111379) (lf 1026938369496236043) (lf 1812111379) (lf 1812111379)) (node (lf 91882494649641645491191824) (lf 1035927976698921014) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 48934106488855) (lf 1130494775062216712) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227913) (lf 6124994653782087483412) (lf 3227913) (lf 3227913))) (node (node (lf 10330573011789929414664) (lf 864774699795087384) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 136902151184567) (lf 1035937872303685690) (lf 136902151184567) (lf 136902151184567)) (node (lf 15772475619) (lf 134700241453078) (lf 15772475619) (lf 15772475619)) (node (lf 3277119) (lf 765702102512386084) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1335429) (lf 819738704125280280) (lf 1335429) (lf 1335429)) (node (lf 10773348927598900822020) (lf 1053959971018719318) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 98530627489893313900199942) (lf 117661166649416) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 69826438324303) (lf 134703329247300) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 9887652990688889487364) (lf 125351036928011) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 26941055131685) (lf 7084369478396991160372) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731143) (lf 125359359737956) (lf 7449731143) (lf 7449731143)) (node (lf 16712130775) (lf 828752500516749320) (lf 16712130775) (lf 16712130775))) (node (node (lf 86321931657363) (lf 126452293746699) (lf 86321931657363) (lf 86321931657363)) (node (lf 16174686353) (lf 109963377180726) (lf 16174686353) (lf 16174686353)) (node (lf 8120901719) (lf 1103512759717183496) (lf 8120901719) (lf 8120901719)) (node (lf 3162391) (lf 101165002588180) (lf 3162391) (lf 3162391))) (node (node (lf 10404224882845061103626) (lf 8486466127796380549144) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1414162721943142426) (lf 117656200593466) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 56631493189671) (lf 1130534358689366042) (lf 56631493189671) (lf 56631493189671)) (node (lf 3211601) (lf 1071957877524906022) (lf 3211601) (lf 3211601)))) (node (node (node (lf 4630585349) (lf 1116976279532273688) (lf 4630585349) (lf 4630585349)) (node (lf 1368103) (lf 7084369473998944649260) (lf 1368103) (lf 1368103)) (node (lf 8486466154191170060422) (lf 1117015866312949832) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1974385) (lf 1103496271069052996) (lf 1974385) (lf 1974385))) (node (node (lf 1433745) (lf 1053947873035026443) (lf 1433745) (lf 1433745)) (node (lf 8707709976289488486564) (lf 981890283963154484) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12396716465226540187664) (lf 1080992568462671978) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2056381) (lf 936849886690279432) (lf 2056381) (lf 2056381))) (node (node (lf 47832447000599) (lf 774702702684110872) (lf 47832447000599) (lf 47832447000599)) (node (lf 819754100241744018) (lf 963870384271835190) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1126020317460381850) (lf 1130485979774369812) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3162407) (lf 999900282413105174) (lf 3162407) (lf 3162407))) (node (node (lf 103364630315148) (lf 1035911485635477528) (lf 103364630315148) (lf 103364630315148)) (node (lf 8523309111) (lf 1053968763756265530) (lf 8523309111) (lf 8523309111)) (node (lf 16712081639) (lf 138003608223776) (lf 16712081639) (lf 16712081639)) (node (lf 3391845) (lf 891813893100847152) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1105927) (lf 94561892663307) (lf 1105927) (lf 1105927)) (node (lf 11879637129) (lf 94566456180780) (lf 11879637129) (lf 11879637129)) (node (lf 13490512069) (lf 1835226) (lf 13490512069) (lf 13490512069)) (node (lf 811059) (lf 1130534361910591562) (lf 811059) (lf 811059))) (node (node (lf 5435957261) (lf 1785995) (lf 5435957261) (lf 5435957261)) (node (lf 11879702699) (lf 131953475846196) (lf 11879702699) (lf 11879702699)) (node (lf 5839151171) (lf 9150666053121420951658) (lf 5839151171) (lf 5839151171)) (node (lf 17248821441) (lf 6272586616372495335436) (lf 17248821441) (lf 17248821441))) (node (node (lf 7895918115861830975622) (lf 963853888912834584) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3691307031) (lf 9150639002936354357302) (lf 3691307031) (lf 3691307031)) (node (lf 141302345490641) (lf 1130534358286712852) (lf 141302345490641) (lf 141302345490641)) (node (lf 3178801) (lf 101166210138144) (lf 3178801) (lf 3178801))) (node (node (lf 35736342700049) (lf 100066027585590) (lf 35736342700049) (lf 35736342700049)) (node (lf 5033730115) (lf 126456722931776) (lf 5033730115) (lf 5033730115)) (node (lf 1630363545429098538) (lf 1130500274633703462) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3408241) (lf 108863999901766) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 548869) (lf 3441023) (lf 548869) (lf 548869)) (node (lf 12013887651) (lf 109961632792648) (lf 12013887651) (lf 12013887651)) (node (lf 125907571875973) (lf 8634103152771341254720) (lf 125907571875973) (lf 125907571875973)) (node (lf 1957999) (lf 1130525563669954602) (lf 1957999) (lf 1957999))) (node (node (lf 13490069641) (lf 123157517230134) (lf 13490069641) (lf 13490069641)) (node (lf 90068884478223274941366282) (lf 1080987067414872108) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1053962173398212746) (lf 131957099724906) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 2007269) (lf 6124994647185017716744) (lf 2007269) (lf 2007269))) (node (node (lf 10134659219) (lf 14630838398) (lf 10134659219) (lf 10134659219)) (node (lf 132503030849709) (lf 100064014319670) (lf 132503030849709) (lf 132503030849709)) (node (lf 103367511405016791359471638) (lf 134702523547656) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3178765) (lf 891794094777696276) (lf 3178765) (lf 3178765))) (node (node (lf 101715094462613) (lf 9150485864056349065240) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953526453) (lf 1785914) (lf 12953526453) (lf 12953526453)) (node (lf 15772442787) (lf 137999044313114) (lf 15772442787) (lf 15772442787)) (node (lf 3522881) (lf 882795692824231972) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597575) (lf 864774695634010123) (lf 1597575) (lf 1597575)) (node (lf 99517413499043) (lf 14631010430) (lf 99517413499043) (lf 99517413499043)) (node (lf 98531217821735768159698950) (lf 126457259802696) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 132507192090855) (lf 138002266783818) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 95118293082253) (lf 128652189450298) (lf 95118293082253) (lf 95118293082253)) (node (lf 1351106279510458404) (lf 8412535051706494795828) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14966989007) (lf 125358956331108) (lf 14966989007) (lf 14966989007)) (node (lf 16577650871) (lf 7231871349203642138632) (lf 16577650871) (lf 16577650871))) (node (node (lf 99516339658901) (lf 128651921178730) (lf 99516339658901) (lf 99516339658901)) (node (lf 3691421747) (lf 117659958689846) (lf 3691421747) (lf 3691421747)) (node (lf 66526426882073) (lf 1130488178260787212) (lf 66526426882073) (lf 66526426882073)) (node (lf 3490073) (lf 6272586621870053474326) (lf 3490073) (lf 3490073))) (node (node (lf 8043492070650799079562) (lf 963853891597418520) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12685058221) (lf 128657491050554) (lf 12685058221) (lf 12685058221)) (node (lf 13208400238163494748198) (lf 138000118136864) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3391829) (lf 7674737338654227218470) (lf 3391829) (lf 3391829)))) (node (node (node (lf 2483200005) (lf 100066028216374) (lf 2483200005) (lf 2483200005)) (node (lf 10847144907794593103878) (lf 8486322023603420708908) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535120453701) (lf 8855473093253559795784) (lf 44535120453701) (lf 44535120453701)) (node (lf 202317723467824) (lf 1103512763743715396) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1695883) (lf 105561572507659) (lf 1695883) (lf 1695883)) (node (lf 8707709976289488437388) (lf 8855301945472603127860) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 132506252353743) (lf 8634112179761805312100) (lf 132506252353743) (lf 132506252353743)) (node (lf 2007277) (lf 7305793433487435923464) (lf 2007277) (lf 2007277))) (node (node (lf 84023517438318590189256710) (lf 7896017195049270280216) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 169328347856916) (lf 1080983769551077430) (lf 169328347856916) (lf 169328347856916)) (node (lf 12913288357382309134366) (lf 1103472078591655956) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3309863) (lf 891795195497594902) (lf 3309863) (lf 3309863))) (node (node (lf 270367) (lf 819749700650844204) (lf 270367) (lf 270367)) (node (lf 11732696719620319854622) (lf 1117021358502264890) (lf 11732696719620319854622) (lf 11732696719620319854622)) (node (lf 1974501) (lf 1103478676735262756) (lf 1974501) (lf 1974501)) (node (lf 3539301) (lf 882802289893998640) (lf 3539301) (lf 3539301)))) (node (node (node (lf 581639) (lf 1035922481624170540) (lf 581639) (lf 581639)) (node (lf 1368201) (lf 8633941012189639344172) (lf 1368201) (lf 1368201)) (node (lf 13490512009) (lf 16107913328) (lf 13490512009) (lf 13490512009)) (node (lf 2056437) (lf 1130534362313244752) (lf 2056437) (lf 2056437))) (node (node (lf 3288604689) (lf 15436144742) (lf 3288604689) (lf 3288604689)) (node (lf 16040452267) (lf 1026940573888315444) (lf 16040452267) (lf 16040452267)) (node (lf 14698569923) (lf 1103458883646619656) (lf 14698569923) (lf 14698569923)) (node (lf 3195139) (lf 738667310608580620) (lf 3195139) (lf 3195139))) (node (node (lf 1253401) (lf 1080947480969297944) (lf 1253401) (lf 1253401)) (node (lf 828762948696850582) (lf 900825483422728250) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 140752589668560) (lf 1130493676490096662) (lf 140752589668560) (lf 140752589668560)) (node (lf 3309873) (lf 891809487940616224) (lf 3309873) (lf 3309873))) (node (node (lf 1297071879269629968) (lf 119858982518838) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 13624713411) (lf 12885934144) (lf 13624713411) (lf 13624713411)) (node (lf 130307900334283) (lf 1130512369261789222) (lf 130307900334283) (lf 130307900334283)) (node (lf 3359091) (lf 999913478834339920) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 548875) (lf 1105931) (lf 548875) (lf 548875)) (node (lf 29140078338083) (lf 15436316774) (lf 29140078338083) (lf 29140078338083)) (node (lf 1026930679425286276) (lf 8634112159970596012096) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129856929839) (lf 1103489672657010736) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 221195) (lf 105557411708939) (lf 221195) (lf 221195)) (node (lf 129204227498147) (lf 1026915281496997932) (lf 129204227498147) (lf 129204227498147)) (node (lf 5436465227) (lf 119861129756758) (lf 5436465227) (lf 5436465227)) (node (lf 8121147495) (lf 7305586267904576503816) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403111059) (lf 136354475335800) (lf 10403111059) (lf 10403111059)) (node (lf 12953460909) (lf 981890284097372214) (lf 12953460909) (lf 12953460909)) (node (lf 122609976533143) (lf 1130512367248523272) (lf 122609976533143) (lf 122609976533143)) (node (lf 3293453) (lf 7305649324896429572116) (lf 3293453) (lf 3293453))) (node (node (lf 101165338640532) (lf 125354526933016) (lf 101165338640532) (lf 101165338640532)) (node (lf 136901614280857) (lf 15704342586) (lf 136901614280857) (lf 136901614280857)) (node (lf 195719848542244) (lf 1130500273828397082) (lf 195719848542244) (lf 195719848542244)) (node (lf 3227975) (lf 828755801064947750) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1335443) (lf 963853892201398296) (lf 1335443) (lf 1335443)) (node (lf 15369347237) (lf 131951865348208) (lf 15369347237) (lf 15369347237)) (node (lf 127007486189767) (lf 13422805064) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407411994831) (lf 16845832280) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 774698310208405636) (lf 900825483422728199) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97318390292621) (lf 864790088797077556) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714443) (lf 1080992568060018794) (lf 16040714443) (lf 16040714443)) (node (lf 25233924214) (lf 7453250292487068925960) (lf 25233924214) (lf 25233924214))) (node (node (lf 702645114753925252) (lf 963856092365504536) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 3959873587) (lf 126456051843126) (lf 3959873587) (lf 3959873587)) (node (lf 66526426767385) (lf 1130500272888872972) (lf 66526426767385) (lf 66526426767385)) (node (lf 3211553) (lf 738672808166719510) (lf 3211553) (lf 3211553))) (node (node (lf 86322065875085) (lf 1035951069798907928) (lf 86322065875085) (lf 86322065875085)) (node (lf 8523358267) (lf 128657893703738) (lf 8523358267) (lf 8523358267)) (node (lf 16040911015) (lf 16845832224) (lf 16040911015) (lf 16040911015)) (node (lf 3277145) (lf 999890383050309670) (lf 3277145) (lf 3277145)))) (node (node (node (lf 11074084997) (lf 117658214293590) (lf 11074084997) (lf 11074084997)) (node (lf 12282290339) (lf 864785690750566444) (lf 12282290339) (lf 12282290339)) (node (lf 44535120453641) (lf 1080973870188331080) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175177937) (lf 134703462678598) (lf 16175177937) (lf 16175177937))) (node (node (lf 1433759) (lf 123158724673543) (lf 1433759) (lf 1433759)) (node (lf 401455) (lf 8486403092794760036404) (lf 401455) (lf 401455)) (node (lf 1080987069898670280) (lf 9150639028225121796196) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 8523800687) (lf 7674737322161552801800) (lf 8523800687) (lf 8523800687))) (node (node (lf 100615582834835) (lf 100065759117336) (lf 100615582834835) (lf 100615582834835)) (node (lf 103915996881045) (lf 1080987068085960758) (lf 103915996881045) (lf 103915996881045)) (node (lf 123710025195679) (lf 1103478675661520916) (lf 123710025195679) (lf 123710025195679)) (node (lf 3244331) (lf 828753601236353050) (lf 3244331) (lf 3244331))) (node (node (lf 6375596059) (lf 963869286773473332) (lf 6375596059) (lf 6375596059)) (node (lf 106115490054320) (lf 109964048269376) (lf 106115490054320) (lf 106115490054320)) (node (lf 2040049) (lf 1130511269615927332) (lf 2040049) (lf 2040049)) (node (lf 3457383) (lf 936845485422542896) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1630343) (lf 94566456066059) (lf 1630343) (lf 1630343)) (node (lf 1515685) (lf 8486403088396713525292) (lf 1515685) (lf 1515685)) (node (lf 14027399305) (lf 15436873830) (lf 14027399305) (lf 14027399305)) (node (lf 2056439) (lf 1130534363252768862) (lf 2056439) (lf 2056439))) (node (node (lf 11879456909) (lf 16107233392) (lf 11879456909) (lf 11879456909)) (node (lf 35737416622125) (lf 1080962875072053300) (lf 35737416622125) (lf 35737416622125)) (node (lf 729157) (lf 1103464381204840456) (lf 729157) (lf 729157)) (node (lf 3318163) (lf 828759097855049740) (lf 3318163) (lf 3318163))) (node (node (lf 18143619768329) (lf 7896071238244798824472) (lf 18143619768329) (lf 18143619768329)) (node (lf 1107986675685179542) (lf 123158187737146) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 7181475939) (lf 1130500273559961622) (lf 7181475939) (lf 7181475939)) (node (lf 3473717) (lf 12348751904) (lf 3473717) (lf 3473717))) (node (node (lf 2617548835) (lf 1080963976596946998) (lf 2617548835) (lf 2617548835)) (node (lf 14161600707) (lf 8855401031261475225664) (lf 14161600707) (lf 14161600707)) (node (lf 9224444023324234498250) (lf 137999850078246) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3408249) (lf 1071978769453793374) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 77978150488493595035746308) (lf 85772108652568) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528894275589) (lf 1278078) (lf 55528894275589) (lf 55528894275589)) (node (lf 47834058006599) (lf 9150639008433912496192) (lf 47834058006599) (lf 47834058006599)) (node (lf 69826572574767) (lf 134701986283568) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1269899) (lf 475147) (lf 1269899) (lf 1269899)) (node (lf 1053937981860438154) (lf 8855491092258906521644) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 5302214727) (lf 8855464093750886432854) (lf 5302214727) (lf 5302214727)) (node (lf 8523800663) (lf 882780298318970888) (lf 8523800663) (lf 8523800663))) (node (node (lf 7748434236364146507923) (lf 1053968765702455398) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132504104607917) (lf 8633941017687197483062) (lf 132504104607917) (lf 132504104607917)) (node (lf 1108003719927611542) (lf 1130517864806744072) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3244303) (lf 828755799856988180) (lf 3244303) (lf 3244303))) (node (node (lf 1269787) (lf 136349643374616) (lf 1269787) (lf 1269787)) (node (lf 16711622809) (lf 119861129429050) (lf 16711622809) (lf 16711622809)) (node (lf 15369543845) (lf 1130514567479771162) (lf 15369543845) (lf 15369543845)) (node (lf 3408201) (lf 909828290939273254) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1089541) (lf 1026904284635267083) (lf 1089541) (lf 1089541)) (node (lf 99517413499013) (lf 8486313016404165951532) (lf 99517413499013) (lf 99517413499013)) (node (lf 127008023044291) (lf 9150548940839411433544) (lf 127008023044291) (lf 127008023044291)) (node (lf 8855513644349823500462) (lf 138004682702958) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 81605370723245044590002182) (lf 963875879145439243) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318390243469) (lf 98964502691892) (lf 97318390243469) (lf 97318390243469)) (node (lf 8781650092566125297862) (lf 125359358984292) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2056427) (lf 792708307113869320) (lf 2056427) (lf 2056427))) (node (node (lf 810733705035423876) (lf 1053928084913078296) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 12148170915) (lf 8412679167994082541622) (lf 12148170915) (lf 12148170915)) (node (lf 122610245001371) (lf 1130517865075179532) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178789) (lf 792716003695263766) (lf 3178789) (lf 3178789))) (node (node (lf 86321998758028) (lf 8486529178191163850776) (lf 86321998758028) (lf 86321998758028)) (node (lf 8523358255) (lf 1053967664244621370) (lf 8523358255) (lf 8523358255)) (node (lf 9076870067985174806694) (lf 138002265882656) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3277151) (lf 101166478983210) (lf 3277151) (lf 3277151)))) (node (node (node (lf 13221601413) (lf 131951865421936) (lf 13221601413) (lf 13221601413)) (node (lf 12416508069) (lf 119858310627372) (lf 12416508069) (lf 12416508069)) (node (lf 48933166948361) (lf 128657222615126) (lf 48933166948361) (lf 48933166948361)) (node (lf 9445818464107209818288) (lf 1130517869235929162) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1187857) (lf 1080973870792310856) (lf 1187857) (lf 1187857)) (node (lf 7449468971) (lf 15033860148) (lf 7449468971) (lf 7449468971)) (node (lf 8855446076609906933904) (lf 9150639029324633423974) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 17249018081) (lf 936823495189987336) (lf 17249018081) (lf 17249018081))) (node (node (lf 118209782161559) (lf 9150404799263056248856) (lf 118209782161559) (lf 118209782161559)) (node (lf 9002857884217955877012) (lf 1026920779055136822) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610245099679) (lf 1130512368053829652) (lf 122610245099679) (lf 122610245099679)) (node (lf 3391789) (lf 101165405241370) (lf 3391789) (lf 3391789))) (node (node (lf 10671579287) (lf 1053941279321047092) (lf 10671579287) (lf 10671579287)) (node (lf 140750441873584) (lf 117660629778496) (lf 140750441873584) (lf 140750441873584)) (node (lf 1925227) (lf 1130525563267301412) (lf 1925227) (lf 1925227)) (node (lf 3457387) (lf 936856486981271620) (lf 3457387) (lf 3457387)))) (node (node (node (lf 9740205138888510980100) (lf 1116991672963498036) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1450121) (lf 15033794604) (lf 1450121) (lf 1450121)) (node (lf 12175328513094792527882) (lf 1835134) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2056419) (lf 630578720528236552) (lf 2056419) (lf 2056419))) (node (node (lf 14027202705) (lf 16644137080) (lf 14027202705) (lf 14027202705)) (node (lf 62125695672337) (lf 963870381587251254) (lf 62125695672337) (lf 62125695672337)) (node (lf 1531272257321074708) (lf 137997836353544) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 3514795) (lf 101164465717260) (lf 3514795) (lf 3514795))) (node (node (lf 48930482233365) (lf 8486367048604578218008) (lf 48930482233365) (lf 48930482233365)) (node (lf 101717107974297) (lf 1080969471201902650) (lf 101717107974297) (lf 101717107974297)) (node (lf 7181459523) (lf 1130511268676403222) (lf 7181459523) (lf 7181459523)) (node (lf 3391803) (lf 108857557303328) (lf 3391803) (lf 3391803))) (node (node (lf 3422871587) (lf 125354795368506) (lf 3422871587) (lf 3422871587)) (node (lf 8338874188302428700867) (lf 1035947773948379200) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9224444022773874507946) (lf 134702523826218) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3506553) (lf 999906875724726340) (lf 3506553) (lf 3506553)))))) (node (node (node (node (node (lf 90117) (lf 3359103) (lf 90117) (lf 90117)) (node (lf 12013838499) (lf 1080969474155085888) (lf 12013838499) (lf 12013838499)) (node (lf 6778593349) (lf 1117015865776078912) (lf 6778593349) (lf 6778593349)) (node (lf 16175177901) (lf 1130517867088445482) (lf 16175177901) (lf 16175177901))) (node (node (lf 13490004101) (lf 12214255623) (lf 13490004101) (lf 13490004101)) (node (lf 58827831877675) (lf 1026940573351444524) (lf 58827831877675) (lf 58827831877675)) (node (lf 129207314768067) (lf 128658296356966) (lf 129207314768067) (lf 129207314768067)) (node (lf 1728691) (lf 7305577260705321746440) (lf 1728691) (lf 1728691))) (node (node (lf 1812127763) (lf 1035945568885194763) (lf 1812127763) (lf 1812127763)) (node (lf 11216124835161333678096) (lf 1053942375476838454) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 52232641372183) (lf 1130496974085505032) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260681) (lf 828744804740546580) (lf 3260681) (lf 3260681))) (node (node (lf 10330573015638421454856) (lf 109961363914776) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 12416639129) (lf 1053952271081603130) (lf 12416639129) (lf 12416639129)) (node (lf 15504007363) (lf 137998776336406) (lf 15504007363) (lf 15504007363)) (node (lf 3309887) (lf 792723700276658212) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1597573) (lf 83571943882776) (lf 1597573) (lf 1597573)) (node (lf 11611185315) (lf 1080981568782991446) (lf 11611185315) (lf 11611185315)) (node (lf 98531217785703672605851654) (lf 14631370824) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 69826438291535) (lf 134703463465030) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1206973497100812292) (lf 126452897726522) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 26941055131661) (lf 7379517383576880857140) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449862223) (lf 128657894621290) (lf 7449862223) (lf 7449862223)) (node (lf 16712130743) (lf 7305649318299359805448) (lf 16712130743) (lf 16712130743))) (node (node (lf 99516071190675) (lf 1080992560946429963) (lf 99516071190675) (lf 99516071190675)) (node (lf 132504104607889) (lf 8486403093894271664182) (lf 132504104607889) (lf 132504104607889)) (node (lf 5973401625) (lf 1130534357481406472) (lf 5973401625) (lf 5973401625)) (node (lf 3227927) (lf 7305793440084505690132) (lf 3227927) (lf 3227927))) (node (node (lf 120407194837147) (lf 8634040080386325397528) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953559221) (lf 15034171450) (lf 12953559221) (lf 12953559221)) (node (lf 61029808136231) (lf 137999715434528) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244369) (lf 7305793449980110340134) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1409392645) (lf 83571944439832) (lf 1409392645) (lf 1409392645)) (node (lf 56628540137507) (lf 7379517379178834346028) (lf 56628540137507) (lf 56628540137507)) (node (lf 8486466157489772093574) (lf 123158725115976) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 62129856716849) (lf 134703328460868) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1695889) (lf 1080969472745799744) (lf 1695889) (lf 1695889)) (node (lf 8707655931444491223180) (lf 1008911881727377460) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1513271052884099088) (lf 128657893867626) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 2105589) (lf 101164197281800) (lf 2105589) (lf 2105589))) (node (node (lf 47832446984211) (lf 7379472332187444281368) (lf 47832446984211) (lf 47832446984211)) (node (lf 1482805) (lf 123159933534262) (lf 1482805) (lf 1482805)) (node (lf 1826911) (lf 1130488178797658132) (lf 1826911) (lf 1826911)) (node (lf 3211559) (lf 7305793441184017317910) (lf 3211559) (lf 3211559))) (node (node (lf 1302559) (lf 9150666008041444212760) (lf 1302559) (lf 1302559)) (node (lf 8523309103) (lf 1080990361923141690) (lf 8523309103) (lf 8523309103)) (node (lf 1974503) (lf 138004682096672) (lf 1974503) (lf 1974503)) (node (lf 3424613) (lf 936849889374634032) (lf 3424613) (lf 3424613)))) (node (node (node (lf 73735) (lf 864785690750451723) (lf 73735) (lf 73735)) (node (lf 1450151) (lf 105564659515436) (lf 1450151) (lf 1450151)) (node (lf 110514274869385) (lf 15302606948) (lf 110514274869385) (lf 110514274869385)) (node (lf 679987) (lf 134704133767248) (lf 679987) (lf 679987))) (node (node (lf 2214731785) (lf 1835143) (lf 2214731785) (lf 2214731785)) (node (lf 11879702695) (lf 12080627764) (lf 11879702695) (lf 11879702695)) (node (lf 14698602707) (lf 1080992561886003306) (lf 14698602707) (lf 14698602707)) (node (lf 1157561459784024256) (lf 101164465258508) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 7896026202252887867526) (lf 119856968450072) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11437512780695877238806) (lf 1053942376819408950) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 140752589668560) (lf 1130488178931875862) (lf 140752589668560) (lf 140752589668560)) (node (lf 3211569) (lf 891803990382395424) (lf 3211569) (lf 3211569))) (node (node (lf 10625612834976808763408) (lf 864791194482769974) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 5570601027) (lf 128655746220096) (lf 5570601027) (lf 5570601027)) (node (lf 1630363545428901930) (lf 134702523793446) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3441009) (lf 999907981276201030) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 548871) (lf 3473791) (lf 548871) (lf 548871)) (node (lf 15235113123) (lf 1786012) (lf 15235113123) (lf 15235113123)) (node (lf 125357748953282) (lf 8855464081656258527296) (lf 125357748953282) (lf 125357748953282)) (node (lf 62129856929895) (lf 1130534359763107882) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 13490135177) (lf 1035927978913873974) (lf 13490135177) (lf 13490135177)) (node (lf 90068884532267570048622602) (lf 1117015864433901612) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1053962173196812426) (lf 15704506474) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 2007221) (lf 6493929528659879837704) (lf 2007221) (lf 2007221))) (node (node (lf 10403094675) (lf 14630871166) (lf 10403094675) (lf 10403094675)) (node (lf 12953460911) (lf 7379562420672666271798) (lf 12953460911) (lf 12953460911)) (node (lf 122609976631495) (lf 138001058430984) (lf 122609976631495) (lf 122609976631495)) (node (lf 3195149) (lf 6125057704176870785044) (lf 3195149) (lf 3195149))) (node (node (lf 101715094462601) (lf 900803496814116888) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115288703129) (lf 1835066) (lf 106115288703129) (lf 106115288703129)) (node (lf 8634112179769926238370) (lf 1130493676758532122) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3547567) (lf 7674737337554715590692) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1204363) (lf 900803497418096664) (lf 1204363) (lf 1204363)) (node (lf 125906229436579) (lf 1053967667600113764) (lf 125906229436579) (lf 125906229436579)) (node (lf 113812943986883) (lf 128656283091016) (lf 113812943986883) (lf 113812943986883)) (node (lf 132507192090831) (lf 134704134553680) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 95118293049477) (lf 131950724382778) (lf 95118293049477) (lf 95118293049477)) (node (lf 1351106279510458380) (lf 8633895980591412068404) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 16040730831) (lf 1053968771272491110) (lf 16040730831) (lf 16040730831)) (node (lf 1117028512710705334) (lf 7305658325498614562824) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 99516071190661) (lf 128652189614186) (lf 99516071190661) (lf 99516071190661)) (node (lf 3959857203) (lf 14631223350) (lf 3959857203) (lf 3959857203)) (node (lf 8120901705) (lf 137998104789004) (lf 8120901705) (lf 8120901705)) (node (lf 3195163) (lf 101165136347158) (lf 3195163) (lf 3195163))) (node (node (lf 981871590655615114) (lf 123159933288472) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 12685058205) (lf 131956025983034) (lf 12685058205) (lf 12685058205)) (node (lf 15504007367) (lf 134701985955872) (lf 15504007367) (lf 15504007367)) (node (lf 3490133) (lf 891803991590617126) (lf 3490133) (lf 3490133)))) (node (node (node (lf 4630814725) (lf 10469457931) (lf 4630814725) (lf 4630814725)) (node (lf 10847144912192639614982) (lf 8633895976193365557292) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 48933166964805) (lf 1035937873914544200) (lf 48933166964805) (lf 48933166964805)) (node (lf 16175194321) (lf 1130534361507938372) (lf 16175194321) (lf 16175194321))) (node (node (lf 1302663) (lf 13422878792) (lf 1302663) (lf 1302663)) (node (lf 1433647) (lf 864790092957876276) (lf 1433647) (lf 1433647)) (node (lf 132506252353737) (lf 8855473108646722584676) (lf 132506252353737) (lf 132506252353737)) (node (lf 2007229) (lf 7674728314962298044424) (lf 2007229) (lf 2007229))) (node (node (lf 84023517546404981246148614) (lf 8486313005409049673752) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 169328347742228) (lf 119858982273078) (lf 169328347742228) (lf 169328347742228)) (node (lf 12913288357382309134366) (lf 1130493676355878932) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3326247) (lf 8191246163922941165590) (lf 3326247) (lf 3326247))) (node (node (lf 6375612447) (lf 11544002604) (lf 6375612447) (lf 6375612447)) (node (lf 1581121) (lf 128651317035066) (lf 1581121) (lf 1581121)) (node (lf 2040037) (lf 1130500274499485732) (lf 2040037) (lf 2040037)) (node (lf 3359079) (lf 7674737344151785357360) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1122439) (lf 1053936880133685292) (lf 1122439) (lf 1122439)) (node (lf 11879620745) (lf 864785694911365164) (lf 11879620745) (lf 11879620745)) (node (lf 14027399365) (lf 16644784248) (lf 14027399365) (lf 14027399365)) (node (lf 2007267) (lf 138003608223832) (lf 2007267) (lf 2007267))) (node (node (lf 5436088337) (lf 15435874315) (lf 5436088337) (lf 5436088337)) (node (lf 16040452263) (lf 1080983769416859700) (lf 16040452263) (lf 16040452263)) (node (lf 14698569875) (lf 1130480481410842632) (lf 14698569875) (lf 14698569875)) (node (lf 3227907) (lf 828753600296828940) (lf 3227907) (lf 3227907))) (node (node (lf 18143619768341) (lf 83571339903000) (lf 18143619768341) (lf 18143619768341)) (node (lf 1107986675685277862) (lf 12885426234) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 17181712592) (lf 1130494776001740822) (lf 17181712592) (lf 17181712592)) (node (lf 3375413) (lf 96762929217568) (lf 3375413) (lf 3375413))) (node (node (lf 10625612834976808763408) (lf 1026920781068402742) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 14161584323) (lf 8412679173491640680512) (lf 14161584323) (lf 14161584323)) (node (lf 131407411962059) (lf 1130514568285077542) (lf 131407411962059) (lf 131407411962059)) (node (lf 3391859) (lf 1071971072872398928) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 286739) (lf 117656804573195) (lf 286739) (lf 286739)) (node (lf 55528894275619) (lf 15704752234) (lf 55528894275619) (lf 55528894275619)) (node (lf 125357547602052) (lf 8855473088855513284672) (lf 125357547602052) (lf 125357547602052)) (node (lf 69826572574823) (lf 1130512369932877872) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 352267) (lf 109960223064122) (lf 352267) (lf 352267)) (node (lf 129204361715875) (lf 8634112148975479734316) (lf 129204361715875) (lf 129204361715875)) (node (lf 5436465223) (lf 1026943874704900182) (lf 5436465223) (lf 5436465223)) (node (lf 8121147479) (lf 7674521149379438624776) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013723795) (lf 1035953267681312868) (lf 12013723795) (lf 12013723795)) (node (lf 11879686289) (lf 1008911881861595190) (lf 11879686289) (lf 11879686289)) (node (lf 1108007568553951430) (lf 1103492968507588616) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3326221) (lf 738671708655091732) (lf 3326221) (lf 3326221))) (node (node (lf 828746454143238280) (lf 126454038577176) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953526425) (lf 16107044922) (lf 12953526425) (lf 12953526425)) (node (lf 1603336999258325028) (lf 138001058578458) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3260743) (lf 828759099599880230) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597587) (lf 119856969080856) (lf 1597587) (lf 1597587)) (node (lf 12148056197) (lf 810742494819418156) (lf 12148056197) (lf 12148056197)) (node (lf 127008023060679) (lf 1008923977697640520) (lf 127008023060679) (lf 127008023060679)) (node (lf 131407411994799) (lf 134705074077790) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 253969) (lf 900825483422728203) (lf 253969) (lf 253969)) (node (lf 130304007577771) (lf 12080070708) (lf 130304007577771) (lf 130304007577771)) (node (lf 14966972615) (lf 128657491214442) (lf 14966972615) (lf 14966972615)) (node (lf 206716307161176) (lf 7231916385199915925512) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 810733705035423890) (lf 123155772538904) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 3691405347) (lf 128655075131446) (lf 3691405347) (lf 3691405347)) (node (lf 12691900403601495359512) (lf 134702523580428) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3244321) (lf 828753600967917590) (lf 3244321) (lf 3244321))) (node (node (lf 103914386186389) (lf 1053965468308422680) (lf 103914386186389) (lf 103914386186389)) (node (lf 4362526767) (lf 131956428636218) (lf 4362526767) (lf 4362526767)) (node (lf 16577781959) (lf 134703328296992) (lf 16577781959) (lf 16577781959)) (node (lf 3342681) (lf 1071947978161979430) (lf 3342681) (lf 3342681)))) (node (node (node (lf 13221568645) (lf 15033663627) (lf 13221568645) (lf 13221568645)) (node (lf 12282355879) (lf 900814488306401324) (lf 12282355879) (lf 12282355879)) (node (lf 48933166964745) (lf 14631485526) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175177905) (lf 138001997561926) (lf 16175177905) (lf 16175177905))) (node (node (lf 1695903) (lf 123158725189704) (lf 1695903) (lf 1695903)) (node (lf 7449485359) (lf 900818889976905780) (lf 7449485359) (lf 7449485359)) (node (lf 1008921229322158224) (lf 1053967665586847844) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8523735135) (lf 891787498916200456) (lf 8523735135) (lf 8523735135))) (node (node (lf 118207768879251) (lf 7896026202248525037592) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002857885867424759972) (lf 123157517156406) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123710025162959) (lf 1130500273425743892) (lf 123710025162959) (lf 123710025162959)) (node (lf 3260715) (lf 7305676349792728727578) (lf 3260715) (lf 3260715))) (node (node (lf 253975) (lf 119858848301108) (lf 253975) (lf 253975)) (node (lf 1153027620096901296) (lf 7896107289032050409536) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1974473) (lf 1130512369127571492) (lf 1974473) (lf 1974473)) (node (lf 3359083) (lf 999895880608448560) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1122313) (lf 900818890580885556) (lf 1122313) (lf 1122313)) (node (lf 1351817) (lf 8855337969871575646252) (lf 1351817) (lf 1351817)) (node (lf 936859236700815496) (lf 15705309290) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2023651) (lf 630578716770140168) (lf 2023651) (lf 2023651))) (node (node (lf 14026940557) (lf 16107044875) (lf 14026940557) (lf 14026940557)) (node (lf 62125695688749) (lf 864791188308705334) (lf 62125695688749) (lf 62125695688749)) (node (lf 729109) (lf 1130485978969063432) (lf 729109) (lf 729109)) (node (lf 3326211) (lf 7453277316283856453644) (lf 3326211) (lf 3326211))) (node (node (lf 48930482233367) (lf 981890282084106264) (lf 48930482233367) (lf 48930482233367)) (node (lf 1107986125593821334) (lf 1026926274868150330) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6778806339) (lf 134702523662358) (lf 6778806339) (lf 6778806339)) (node (lf 3522869) (lf 130854232637472) (lf 3522869) (lf 3522869))) (node (node (lf 2885984291) (lf 109961632350266) (lf 2885984291) (lf 2885984291)) (node (lf 15235342531) (lf 9150548936441364922432) (lf 15235342531) (lf 15235342531)) (node (lf 9224444023324234498218) (lf 1130525563401519142) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3424633) (lf 7674737355146901635140) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1106053) (lf 774702707851493400) (lf 1106053) (lf 1106053)) (node (lf 10773132750418740527108) (lf 119861130002518) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 56630151028807) (lf 1053947874377547840) (lf 56630151028807) (lf 56630151028807)) (node (lf 69826438324327) (lf 138000521166896) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1400971) (lf 117653516009483) (lf 1400971) (lf 1400971)) (node (lf 1053936882281627786) (lf 1053936879261270060) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 6375989323) (lf 1026938371241181270) (lf 6375989323) (lf 6375989323)) (node (lf 8523800631) (lf 891787497707929608) (lf 8523800631) (lf 8523800631))) (node (node (lf 1220629) (lf 1053968765970890854) (lf 1220629) (lf 1220629)) (node (lf 132503030833297) (lf 8855301946572114755638) (lf 132503030833297) (lf 132503030833297)) (node (lf 1108007568553853078) (lf 134699301928968) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3260687) (lf 7453250299084138692628) (lf 3260687) (lf 3260687))) (node (node (lf 10404224882845061103626) (lf 10201579544) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 9150449853405433594008) (lf 123159664312378) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 9003074083391570215076) (lf 1130517866014703642) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3162443) (lf 936849888703545382) (lf 3162443) (lf 3162443)))) (node (node (node (lf 872488965) (lf 1035911486239457304) (lf 872488965) (lf 872488965)) (node (lf 125906229502117) (lf 8855247897879028072492) (lf 125906229502117) (lf 125906229502117)) (node (lf 127008023109831) (lf 963880279876485192) (lf 127008023109831) (lf 127008023109831)) (node (lf 1080995317913600174) (lf 1103490773510832196) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1187979) (lf 123158187737095) (lf 1187979) (lf 1187979)) (node (lf 130304007577741) (lf 7379562419573154644020) (lf 130304007577741) (lf 130304007577741)) (node (lf 1712209) (lf 1053968771675144294) (lf 1712209) (lf 1712209)) (node (lf 2056411) (lf 882806691161735176) (lf 2056411) (lf 2056411))) (node (node (lf 1237015) (lf 1080949682677350424) (lf 1237015) (lf 1237015)) (node (lf 12148170899) (lf 8486466144289054965814) (lf 12148170899) (lf 12148170899)) (node (lf 1126021967331868874) (lf 134699570364428) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3195173) (lf 891813891356016662) (lf 3195173) (lf 3195173))) (node (node (lf 103364630364308) (lf 8855464059666025971736) (lf 103364630364308) (lf 103364630364308)) (node (lf 8523358239) (lf 1080989262411497530) (lf 8523358239) (lf 8523358239)) (node (lf 16175128805) (lf 138002668584992) (lf 16175128805) (lf 16175128805)) (node (lf 3318163) (lf 7453367404769078444074) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074183301) (lf 136349911933048) (lf 11074183301) (lf 11074183301)) (node (lf 11208532105) (lf 1035922479140782124) (lf 11208532105) (lf 11208532105)) (node (lf 48933703852041) (lf 131955757547606) (lf 48933703852041) (lf 48933703852041)) (node (lf 974947) (lf 134703731114058) (lf 974947) (lf 974947))) (node (node (lf 1140957193) (lf 1117002667811340360) (lf 1140957193) (lf 1140957193)) (node (lf 385063) (lf 125356405981236) (lf 385063) (lf 385063)) (node (lf 1080987069898621072) (lf 1053968765098475622) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 17249018049) (lf 8191291192222633558024) (lf 17249018049) (lf 17249018049))) (node (node (lf 118209782145171) (lf 819738703521300504) (lf 118209782145171) (lf 118209782145171)) (node (lf 9002857885867424645268) (lf 8855473083357955145782) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1008928926708908190) (lf 1130514567077117972) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3440941) (lf 891797394520850458) (lf 3440941) (lf 3440941))) (node (node (lf 14966579355) (lf 1080962877085319220) (lf 14966579355) (lf 14966579355)) (node (lf 1153027620096901296) (lf 14631305280) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 61030076604459) (lf 1130534359360454692) (lf 61030076604459) (lf 61030076604459)) (node (lf 3285391) (lf 107764488273988) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9740205143286557491204) (lf 98964502642699) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1515657) (lf 125355869110316) (lf 1515657) (lf 1515657)) (node (lf 1486246156383641610) (lf 126459138850916) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 2056403) (lf 6051198663690790535176) (lf 2056403) (lf 2056403))) (node (node (lf 936845489248239752) (lf 1106046) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 62126769446929) (lf 119858981716022) (lf 62126769446929) (lf 62126769446929)) (node (lf 1761367) (lf 1103472077786349576) (lf 1761367) (lf 1761367)) (node (lf 3383707) (lf 891789697939456012) (lf 3383707) (lf 3383707))) (node (node (lf 48929945329673) (lf 8633941001194523066392) (lf 48929945329673) (lf 48929945329673)) (node (lf 136901614297269) (lf 1116998268757737530) (lf 136901614297269) (lf 136901614297269)) (node (lf 15772459235) (lf 1130512368188047382) (lf 15772459235) (lf 15772459235)) (node (lf 3440955) (lf 114355115524128) (lf 3440955) (lf 3440955))) (node (node (lf 3422904355) (lf 128653330300986) (lf 3422904355) (lf 3422904355)) (node (lf 1613893) (lf 1080983770222166080) (lf 1613893) (lf 1613893)) (node (lf 16175177963) (lf 138001058709546) (lf 16175177963) (lf 16175177963)) (node (lf 3539321) (lf 1071964470836396100) (lf 3539321) (lf 3539321)))))) (node (node (node (node (node (lf 155653) (lf 3383707) (lf 155653) (lf 155653)) (node (lf 15235063971) (lf 13423050824) (lf 15235063971) (lf 15235063971)) (node (lf 6778560517) (lf 123158188245056) (lf 6778560517) (lf 6778560517)) (node (lf 15906676909) (lf 134701583630378) (lf 15906676909) (lf 15906676909))) (node (node (lf 10268844169) (lf 12214919222) (lf 10268844169) (lf 10268844169)) (node (lf 58827831894059) (lf 1080983768879988780) (lf 58827831894059) (lf 58827831894059)) (node (lf 981897982089117834) (lf 131956831289446) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 9224480056518695862450) (lf 666607517547266056) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3422773267) (lf 15034171531) (lf 3422773267) (lf 3422773267)) (node (lf 11879702701) (lf 1080963973643714614) (lf 11879702701) (lf 11879702701)) (node (lf 103367511432038939215151174) (lf 1103478674856214536) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3293449) (lf 828747003763834900) (lf 3293449) (lf 3293449))) (node (node (lf 10330573015638421438472) (lf 7896107267041817853976) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 16711622839) (lf 109959619084346) (lf 16711622839) (lf 16711622839)) (node (lf 15504007331) (lf 1130525562327777302) (lf 15504007331) (lf 15504007331)) (node (lf 3350935) (lf 936849888569327652) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204359) (lf 83566776221707) (lf 1204359) (lf 1204359)) (node (lf 12148056227) (lf 117658214187094) (lf 12148056227) (lf 12148056227)) (node (lf 98531217821732469624815622) (lf 15034024008) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 69826438291503) (lf 138001998348358) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 9887652990688889487364) (lf 128649974464519) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 24741897609229) (lf 100067638165556) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448523) (lf 15034171518) (lf 14027448523) (lf 14027448523)) (node (lf 16577781975) (lf 738665111585325064) (lf 16577781975) (lf 16577781975))) (node (node (lf 99516339626131) (lf 1080992562758418538) (lf 99516339626131) (lf 99516339626131)) (node (lf 8855301943827497320592) (lf 8855337975369133785142) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 66526426882121) (lf 1130484879725854732) (lf 66526426882121) (lf 66526426882121)) (node (lf 3277079) (lf 882786896731209748) (lf 3277079) (lf 3277079))) (node (node (lf 120407060603027) (lf 8855401009271242670104) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953559213) (lf 125358956118074) (lf 12953559213) (lf 12953559213)) (node (lf 13208400242012121219142) (lf 134701314785312) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3260753) (lf 7674728331454972461094) (lf 3260753) (lf 3260753)))) (node (node (node (lf 2483134469) (lf 98966516588596) (lf 2483134469) (lf 2483134469)) (node (lf 56628540203047) (lf 100067101294636) (lf 56628540203047) (lf 56628540203047)) (node (lf 8486466157489704943750) (lf 9150611991234194735176) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 202317723713616) (lf 138001863344196) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1302667) (lf 1116998269764829248) (lf 1302667) (lf 1302667)) (node (lf 8707709976289488486540) (lf 8412580087702768582708) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12396716465226540187664) (lf 131956428750960) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2105581) (lf 999900281473581064) (lf 2105581) (lf 2105581))) (node (node (lf 47832447049751) (lf 8412490000317058220056) (lf 47832447049751) (lf 47832447049751)) (node (lf 29140480991253) (lf 1026940574022533174) (lf 29140480991253) (lf 29140480991253)) (node (lf 1576312102153994270) (lf 134700106776596) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3227943) (lf 882787996242837526) (lf 3227943) (lf 3227943))) (node (node (lf 2214846491) (lf 1116976278928293912) (lf 2214846491) (lf 2214846491)) (node (lf 11732417493144888000542) (lf 126452293746746) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 2040039) (lf 1130494776941264932) (lf 2040039) (lf 2040039)) (node (lf 3457381) (lf 101166881636400) (lf 3457381) (lf 3457381)))) (node (node (node (lf 188423) (lf 11543085067) (lf 188423) (lf 188423)) (node (lf 12416508041) (lf 981890283426283564) (lf 12416508041) (lf 12416508041)) (node (lf 14027399367) (lf 15436824678) (lf 14027399367) (lf 14027399367)) (node (lf 1666396739890462770) (lf 138002668650576) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 3288473609) (lf 15301927012) (lf 3288473609) (lf 3288473609)) (node (lf 16040468655) (lf 1008923976355463220) (lf 16040468655) (lf 16040468655)) (node (lf 14430134467) (lf 1117021358905032810) (lf 14430134467) (lf 14430134467)) (node (lf 3162371) (lf 909804095509102604) (lf 3162371) (lf 3162371))) (node (node (lf 7896026205551489900678) (lf 1026904284635545624) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 101717107859607) (lf 1080963974583681078) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101313232) (lf 134700240994326) (lf 15101313232) (lf 15101313232)) (node (lf 3244337) (lf 91265370996768) (lf 3244337) (lf 3244337))) (node (node (lf 1297054836638023696) (lf 12215091254) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 5033746499) (lf 131954281152576) (lf 5033746499) (lf 5033746499)) (node (lf 1630361895557480490) (lf 138001058676774) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3457393) (lf 936859785516154954) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 155659) (lf 83571943604235) (lf 155659) (lf 155659)) (node (lf 8338730055520019054755) (lf 1835164) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 109964384813188) (lf 9150611986836148224064) (lf 109964384813188) (lf 109964384813188)) (node (lf 69826572574827) (lf 134702523875376) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 7379382255801213173892) (lf 1080963973643681803) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 90068884532267569981440010) (lf 8634103141776224976940) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8634058124478159274122) (lf 16107159664) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2023543) (lf 828744803935240200) (lf 2023543) (lf 2023543))) (node (node (lf 12013707411) (lf 125359359058020) (lf 12013707411) (lf 12013707411)) (node (lf 16174686383) (lf 105565330604086) (lf 16174686383) (lf 16174686383)) (node (lf 122609976631447) (lf 1103489669972656136) (lf 122609976631447) (lf 122609976631447)) (node (lf 3244301) (lf 6493992585651732906004) (lf 3244301) (lf 3244301))) (node (node (lf 828746454143238280) (lf 117657945423896) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 136902151184565) (lf 15301640250) (lf 136902151184565) (lf 136902151184565)) (node (lf 1876069) (lf 1130494776270176282) (lf 1876069) (lf 1876069)) (node (lf 3162439) (lf 891802892078989348) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1335435) (lf 10200743943) (lf 1335435) (lf 1335435)) (node (lf 12148121765) (lf 125354795581540) (lf 12148121765) (lf 12148121765)) (node (lf 118210990497987) (lf 131954818023496) (lf 118210990497987) (lf 118210990497987)) (node (lf 132507192090799) (lf 138002669437008) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 6346382602072256233604) (lf 136348770959418) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1351104630041640972) (lf 8855256909476329340980) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 13893198023) (lf 1080990369036763238) (lf 13893198023) (lf 13893198023)) (node (lf 2039929) (lf 7674593206973476683784) (lf 2039929) (lf 2039929))) (node (node (lf 99516339626117) (lf 774704908015599640) (lf 99516339626117) (lf 99516339626117)) (node (lf 3557187619) (lf 15033876534) (lf 3557187619) (lf 3557187619)) (node (lf 5973286937) (lf 1130494775330652172) (lf 5973286937) (lf 5973286937)) (node (lf 3244315) (lf 891795194289324054) (lf 3244315) (lf 3244315))) (node (node (lf 981870491076804746) (lf 119856969007128) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 12684992669) (lf 14630764602) (lf 12684992669) (lf 12684992669)) (node (lf 16577847527) (lf 138000520839200) (lf 16577847527) (lf 16577847527)) (node (lf 3359063) (lf 8191246172719034187814) (lf 3359063) (lf 3359063)))) (node (node (node (lf 9463472261) (lf 105563585773579) (lf 9463472261) (lf 9463472261)) (node (lf 10847144912193109417990) (lf 8855256905078282829868) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 40136939708425) (lf 8855491107652069310536) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175194289) (lf 1130514570432561222) (lf 16175194289) (lf 16175194289))) (node (node (lf 1433735) (lf 13422362635) (lf 1433735) (lf 1433735)) (node (lf 3288719403) (lf 109963242962996) (lf 3288719403) (lf 3288719403)) (node (lf 123709085524113) (lf 1035953267077333092) (lf 123709085524113) (lf 123709085524113)) (node (lf 1941693) (lf 882780299661443080) (lf 1941693) (lf 1941693))) (node (node (lf 84023517546408279848181766) (lf 819738698957897752) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 101716973740181) (lf 1026943872557416502) (lf 101716973740181) (lf 101716973740181)) (node (lf 123710025195735) (lf 1130494775867523092) (lf 123710025195735) (lf 123710025195735)) (node (lf 3162411) (lf 936831191771381782) (lf 3162411) (lf 3162411))) (node (node (lf 2080595991) (lf 900818891990171700) (lf 2080595991) (lf 2080595991)) (node (lf 4362477601) (lf 131949851967546) (lf 4362477601) (lf 4362477601)) (node (lf 1876169) (lf 134702523777060) (lf 1876169) (lf 1876169)) (node (lf 3408231) (lf 891809489148756016) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1237127) (lf 1080958477897957420) (lf 1237127) (lf 1237127)) (node (lf 1450149) (lf 7896107278036934131756) (lf 1450149) (lf 1450149)) (node (lf 114912455598217) (lf 1785982) (lf 114912455598217) (lf 114912455598217)) (node (lf 2007251) (lf 134706147213400) (lf 2007251) (lf 2007251))) (node (node (lf 5436219409) (lf 15704342539) (lf 5436219409) (lf 5436219409)) (node (lf 1071953480082866342) (lf 1026919679543509044) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 680005) (lf 1103463281693196296) (lf 680005) (lf 680005)) (node (lf 3252619) (lf 7453250294686092181516) (lf 3252619) (lf 3252619))) (node (node (lf 13745439023113) (lf 7379562404179991855128) (lf 13745439023113) (lf 13745439023113)) (node (lf 1107986675685277846) (lf 963875879145439290) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1859683) (lf 1130496975025029142) (lf 1859683) (lf 1859683)) (node (lf 3391797) (lf 108863999754272) (lf 3391797) (lf 3391797))) (node (node (lf 1297071879269580816) (lf 1035927980323160118) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 15235326147) (lf 8486466149786613104704) (lf 15235326147) (lf 15235326147)) (node (lf 131407411962027) (lf 1130517866820010022) (lf 131407411962027) (lf 131407411962027)) (node (lf 3252619) (lf 122058139484248) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 548883) (lf 15033491467) (lf 548883) (lf 548883)) (node (lf 29140078338053) (lf 16107405424) (lf 29140078338053) (lf 29140078338053)) (node (lf 125357748953220) (lf 1035933475868033088) (lf 125357748953220) (lf 125357748953220)) (node (lf 62129856897071) (lf 1130514568956166192) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 614411) (lf 109955995090955) (lf 614411) (lf 614411)) (node (lf 783720904639398026) (lf 8855473077860397006892) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6376005711) (lf 1117015867252473942) (lf 6376005711) (lf 6376005711)) (node (lf 8121147447) (lf 675614716802023432) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161207443) (lf 1080989262411497483) (lf 14161207443) (lf 14161207443)) (node (lf 16174686381) (lf 8412580088802280210486) (lf 16174686381) (lf 16174686381)) (node (lf 999917328870719638) (lf 1130514566271811592) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3162383) (lf 828753600833699860) (lf 3162383) (lf 3162383))) (node (node (lf 101165338640520) (lf 128653061865496) (lf 101165338640520) (lf 101165338640520)) (node (lf 16711688377) (lf 16643981370) (lf 16711688377) (lf 16711688377)) (node (lf 195719848296484) (lf 1130511268944838682) (lf 195719848296484) (lf 195719848296484)) (node (lf 3293511) (lf 882806693175001126) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597603) (lf 123155503964184) (lf 1597603) (lf 1597603)) (node (lf 15369412773) (lf 7084360466799689891884) (lf 15369412773) (lf 15369412773)) (node (lf 118211393151171) (lf 8412679177889687191624) (lf 118211393151171) (lf 118211393151171)) (node (lf 1080995317913796814) (lf 138003608961118) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 253963) (lf 12886007872) (lf 253963) (lf 253963)) (node (lf 95119232770189) (lf 1026919677798334516) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714439) (lf 131956026097776) (lf 16040714439) (lf 16040714439)) (node (lf 25233924184) (lf 7305703361494888349704) (lf 25233924184) (lf 25233924184))) (node (node (lf 810731505810817156) (lf 1026906487148806168) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3691405331) (lf 131953610063926) (lf 3691405331) (lf 3691405331)) (node (lf 122610245066955) (lf 1103489670241091596) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277089) (lf 747680007421476886) (lf 3277089) (lf 3277089))) (node (node (lf 103914386186381) (lf 1117015863091724312) (lf 103914386186381) (lf 103914386186381)) (node (lf 4362526751) (lf 15033417786) (lf 4362526751) (lf 4362526751)) (node (lf 15503777959) (lf 138001863180320) (lf 15503777959) (lf 15503777959)) (node (lf 3162463) (lf 792726998811541546) (lf 3162463) (lf 3162463)))) (node (node (node (lf 10000375941) (lf 125354795655268) (lf 10000375941) (lf 10000375941)) (node (lf 15503646887) (lf 11543199788) (lf 15503646887) (lf 15503646887)) (node (lf 48933703852101) (lf 125358687682646) (lf 48933703852101) (lf 48933703852101)) (node (lf 17248952529) (lf 1130525565549002822) (lf 17248952529) (lf 17248952529))) (node (node (lf 1695919) (lf 1035937874518523976) (lf 1695919) (lf 1695919)) (node (lf 3154468903) (lf 117659824472116) (lf 3154468903) (lf 3154468903)) (node (lf 1080978823360086160) (lf 1080989263351119972) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 1720444884563640414) (lf 8191246156226359771144) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 100615985504407) (lf 8412535036313332006936) (lf 100615985504407) (lf 100615985504407)) (node (lf 9002857885867424759956) (lf 8634103147273783115830) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123710025162911) (lf 134702523645972) (lf 123710025162911) (lf 123710025162911)) (node (lf 3309867) (lf 7453250302382673575962) (lf 3309867) (lf 3309867))) (node (node (lf 6375596055) (lf 1026919681556774964) (lf 6375596055) (lf 6375596055)) (node (lf 140750441906360) (lf 1008916280579260480) (lf 140750441906360) (lf 140750441906360)) (node (lf 2040009) (lf 1130514568150859812) (lf 2040009) (lf 2040009)) (node (lf 3391851) (lf 1071953475720118320) (lf 3391851) (lf 3391851)))) (node (node (node (lf 9739988966106397196292) (lf 12080701492) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12416589961) (lf 900814491930394668) (lf 12416589961) (lf 12416589961)) (node (lf 1663051) (lf 16107962480) (lf 1663051) (lf 1663051)) (node (lf 2023635) (lf 7231754255613330292744) (lf 2023635) (lf 2023635))) (node (node (lf 11879456905) (lf 16644104312) (lf 11879456905) (lf 11879456905)) (node (lf 62126769446959) (lf 900819985864540214) (lf 62126769446959) (lf 62126769446959)) (node (lf 5973254165) (lf 1130488177992351752) (lf 5973254165) (lf 5973254165)) (node (lf 3350935) (lf 792710506137124876) (lf 3350935) (lf 3350935))) (node (node (lf 48929945346057) (lf 1008911879848329240) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115288719541) (lf 1035933474257109050) (lf 106115288719541) (lf 106115288719541)) (node (lf 6778806307) (lf 138001058545686) (lf 6778806307) (lf 6778806307)) (node (lf 3359031) (lf 891820483057057824) (lf 3359031) (lf 3359031))) (node (node (lf 3422855203) (lf 1278010) (lf 3422855203) (lf 3422855203)) (node (lf 14161633475) (lf 963875881829974080) (lf 14161633475) (lf 14161633475)) (node (lf 9224444023324234301610) (lf 1130534359494672422) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3449251) (lf 891820484265033796) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1138821) (lf 774702701744422923) (lf 1138821) (lf 1138821)) (node (lf 10773348927599370608674) (lf 123159664885846) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 56630687899719) (lf 1080969472141819968) (lf 56630687899719) (lf 56630687899719)) (node (lf 61030076833871) (lf 1130525564072607792) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1663115) (lf 14630838330) (lf 1663115) (lf 1663115)) (node (lf 1053937981793255562) (lf 1080958477025542188) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 7449731147) (lf 9150621006130030886998) (lf 7449731147) (lf 7449731147)) (node (lf 7986798679) (lf 936823494652723208) (lf 7986798679) (lf 7986798679))) (node (node (lf 29138736029715) (lf 1080990363466727526) (lf 29138736029715) (lf 29138736029715)) (node (lf 12953460881) (lf 9150449851752004452406) (lf 12953460881) (lf 12953460881)) (node (lf 9076798001593970114710) (lf 137997836812296) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293455) (lf 882806691967041556) (lf 3293455) (lf 3293455))) (node (node (lf 1270031589404983306) (lf 1008923974476415000) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 3959840811) (lf 1026938369496236090) (lf 3959840811) (lf 3959840811)) (node (lf 1892455) (lf 137999044771866) (lf 1892455) (lf 1892455)) (node (lf 3195211) (lf 101166210547750) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1409359877) (lf 1080947482513244184) (lf 1409359877) (lf 1409359877)) (node (lf 125906229436549) (lf 810742499382820908) (lf 125906229436549) (lf 125906229436549)) (node (lf 7896134315035445444742) (lf 119860190232648) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1080995317645164718) (lf 1103492972534120516) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1187975) (lf 1026926274868150283) (lf 1187975) (lf 1187975)) (node (lf 130303739076749) (lf 105565196386356) (lf 130303739076749) (lf 130303739076749)) (node (lf 62127843434569) (lf 1080990369439416422) (lf 62127843434569) (lf 62127843434569)) (node (lf 2105595) (lf 891813890416492552) (lf 2105595) (lf 2105595))) (node (node (lf 47830433718291) (lf 1116978479696379928) (lf 47830433718291) (lf 47830433718291)) (node (lf 12282388643) (lf 8855401025763917086774) (lf 12282388643) (lf 12282388643)) (node (lf 1126021967331868826) (lf 1130525561656688652) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3227941) (lf 936849887629803542) (lf 3227941) (lf 3227941))) (node (node (lf 103364630364300) (lf 1026904286380720152) (lf 103364630364300) (lf 103364630364300)) (node (lf 3959873583) (lf 1117018059967332410) (lf 3959873583) (lf 3959873583)) (node (lf 16711999717) (lf 16442392608) (lf 16711999717) (lf 16711999717)) (node (lf 3514795) (lf 882798991359115306) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221666949) (lf 10470014987) (lf 13221666949) (lf 13221666949)) (node (lf 1368229) (lf 1053936877918699564) (lf 1368229) (lf 1368229)) (node (lf 12101460473106039095364) (lf 136353804124246) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 974899) (lf 138002265997386) (lf 974899) (lf 974899))) (node (node (lf 2214731789) (lf 109960223506504) (lf 2214731789) (lf 2214731789)) (node (lf 7449468967) (lf 126455917625396) (lf 7449468967) (lf 7449468967)) (node (lf 1728595) (lf 9150666050922397696102) (lf 1728595) (lf 1728595)) (node (lf 17248952545) (lf 999873890375893000) (lf 17248952545) (lf 17248952545))) (node (node (lf 118209782210711) (lf 864774695634288664) (lf 118209782210711) (lf 118209782210711)) (node (lf 1499191) (lf 1035927978309894198) (lf 1499191) (lf 1499191)) (node (lf 1008928926440472734) (lf 134700107235348) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3457325) (lf 101166075904032) (lf 3457325) (lf 3457325))) (node (node (lf 14966579351) (lf 1116991674104348724) (lf 14966579351) (lf 14966579351)) (node (lf 1597507) (lf 15033958464) (lf 1597507) (lf 1597507)) (node (lf 58830516477995) (lf 1130496976098770982) (lf 58830516477995) (lf 58830516477995)) (node (lf 3342703) (lf 1071964475802632260) (lf 3342703) (lf 3342703)))) (node (node (node (lf 9740205143287027277830) (lf 864791188308672519) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 828759099600830600) (lf 11543756844) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 12175328513094792527882) (lf 128658162139236) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2056371) (lf 6124985639985762959368) (lf 2056371) (lf 2056371))) (node (node (lf 1204243) (lf 123159664713814) (lf 1204243) (lf 1204243)) (node (lf 11215908654132681342992) (lf 123157516599350) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232775721031) (lf 1130493675550572552) (lf 52232775721031) (lf 52232775721031)) (node (lf 3178761) (lf 936825694213242892) (lf 3178761) (lf 3178761))) (node (node (lf 48930482233353) (lf 8855301930079440338968) (lf 48930482233353) (lf 48930482233353)) (node (lf 12953526455) (lf 105561572507706) (lf 12953526455) (lf 12953526455)) (node (lf 15369789635) (lf 1130514567211335702) (lf 15369789635) (lf 15369789635)) (node (lf 3473723) (lf 130849266401312) (lf 3473723) (lf 3473723))) (node (node (lf 6644129827) (lf 131951865233466) (lf 6644129827) (lf 6644129827)) (node (lf 4899512387) (lf 119859653361728) (lf 4899512387) (lf 4899512387)) (node (lf 15906726117) (lf 1130511270018580522) (lf 15906726117) (lf 15906726117)) (node (lf 3187075) (lf 936857580050448454) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 286725) (lf 3408255) (lf 286725) (lf 286725)) (node (lf 11476983971) (lf 119860190478408) (lf 11476983971) (lf 11476983971)) (node (lf 125907571876035) (lf 8486529200181396406336) (lf 125907571876035) (lf 125907571876035)) (node (lf 1080994218402152620) (lf 138000118513706) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 110511187435657) (lf 12214255627) (lf 110511187435657) (lf 110511187435657)) (node (lf 90067113590792198824411146) (lf 1053965469650599980) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1053955576127045770) (lf 15436071014) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 2040053) (lf 675614713043927048) (lf 2040053) (lf 2040053))) (node (node (lf 5570256915) (lf 126458468032614) (lf 5570256915) (lf 5570256915)) (node (lf 106114751783085) (lf 1116992771199549494) (lf 106114751783085) (lf 106114751783085)) (node (lf 103367511432038939215151126) (lf 1130500272620437512) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3326217) (lf 101165002129428) (lf 3326217) (lf 3326217))) (node (node (lf 84122774184073) (lf 1008916277894905880) (lf 84122774184073) (lf 84122774184073)) (node (lf 136901614297241) (lf 14362001466) (lf 136901614297241) (lf 136901614297241)) (node (lf 15772442819) (lf 1130534358420930582) (lf 15772442819) (lf 15772442819)) (node (lf 3440961) (lf 101166076330020) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1335431) (lf 864774695634010119) (lf 1335431) (lf 1335431)) (node (lf 15369281699) (lf 15034171548) (lf 15369281699) (lf 15369281699)) (node (lf 98531217821735768226848774) (lf 125357748158536) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 110620845065368920025317422) (lf 134703731900490) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1206988890464952330) (lf 128649974464523) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 26941055082509) (lf 7896026217641687826484) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448519) (lf 1053967671760863332) (lf 14027448519) (lf 14027448519)) (node (lf 16577781943) (lf 828753600028393480) (lf 16577781943) (lf 16577781943))) (node (node (lf 86321931657349) (lf 1117021359777448042) (lf 86321931657349) (lf 86321931657349)) (node (lf 1466419) (lf 900819989488533558) (lf 1466419) (lf 1466419)) (node (lf 48934106505241) (lf 1130485979237498892) (lf 48934106505241) (lf 48934106505241)) (node (lf 3293463) (lf 891794095985967124) (lf 3293463) (lf 3293463))) (node (node (lf 711654513434574986) (lf 9150548914451132366872) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 12953559197) (lf 126458467762234) (lf 12953559197) (lf 12953559197)) (node (lf 13208400242012121219110) (lf 137999849668640) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3342673) (lf 882796792335859750) (lf 3342673) (lf 3342673)))) (node (node (node (lf 4630618117) (lf 98966516621364) (lf 4630618117) (lf 4630618117)) (node (lf 10846928735012479320070) (lf 7896026213243641315372) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1646665) (lf 8634112164368642523208) (lf 1646665) (lf 1646665)) (node (lf 202317723713584) (lf 1130525565414785092) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1433739) (lf 105562176995392) (lf 1433739) (lf 1433739)) (node (lf 8707709974640019669132) (lf 8633941016587685855284) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123709085573321) (lf 136354475262072) (lf 123709085573321) (lf 123709085573321)) (node (lf 2105533) (lf 1071957875511640072) (lf 2105533) (lf 2105533))) (node (node (lf 84022336846697872777953286) (lf 98966247473176) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 169328347856932) (lf 1053962171786805302) (lf 169328347856932) (lf 169328347856932)) (node (lf 1576329145188204574) (lf 137998641659924) (lf 1576329145188204574) (lf 1576329145188204574)) (node (lf 3260711) (lf 7674737329858134196246) (lf 3260711) (lf 3260711))) (node (node (lf 2214846487) (lf 810742501396086828) (lf 2214846487) (lf 2214846487)) (node (lf 11732696719620588290078) (lf 1080992560946430010) (lf 11732696719620588290078) (lf 11732696719620588290078)) (node (lf 1892553) (lf 1130496975964553252) (lf 1892553) (lf 1892553)) (node (lf 3506533) (lf 7305793455477668479024) (lf 3506533) (lf 3506533)))) (node (node (node (lf 319495) (lf 1035922481355735084) (lf 319495) (lf 319495)) (node (lf 1515687) (lf 8486367059599694495788) (lf 1515687) (lf 1515687)) (node (lf 114912455614601) (lf 15705260138) (lf 114912455614601) (lf 114912455614601)) (node (lf 2023669) (lf 1130525566220091472) (lf 2023669) (lf 2023669))) (node (node (lf 5435957257) (lf 15301640203) (lf 5435957257) (lf 5435957257)) (node (lf 11745452199) (lf 963869284760207412) (lf 11745452199) (lf 11745452199)) (node (lf 14430134419) (lf 1117024657439916144) (lf 14430134419) (lf 14430134419)) (node (lf 3187075) (lf 76971719786508) (lf 3187075) (lf 3187075))) (node (node (lf 7896026205551422750854) (lf 1053925882802421784) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 100617327796375) (lf 1116992771602710582) (lf 100617327796375) (lf 100617327796375)) (node (lf 17181712606) (lf 137998775877654) (lf 17181712606) (lf 17181712606)) (node (lf 3260721) (lf 909820588183601184) (lf 3260721) (lf 3260721))) (node (node (lf 1297071879269629976) (lf 963870386285101110) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 13356277955) (lf 136352327729216) (lf 13356277955) (lf 13356277955)) (node (lf 131407546245347) (lf 1103489671985922086) (lf 131407546245347) (lf 131407546245347)) (node (lf 3482023) (lf 114361558040656) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 286731) (lf 105562176487435) (lf 286731) (lf 286731)) (node (lf 1351717) (lf 15302099044) (lf 1351717) (lf 1351717)) (node (lf 1026930679425286276) (lf 1026926276613275712) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129856929871) (lf 138001058758704) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 106507) (lf 105557411708935) (lf 106507) (lf 106507)) (node (lf 129204361732267) (lf 9150611975841031946284) (lf 129204361732267) (lf 129204361732267)) (node (lf 1695823) (lf 16644030584) (lf 1695823) (lf 1695823)) (node (lf 8523817079) (lf 7231799291609604079624) (lf 8523817079) (lf 8523817079))) (node (node (lf 14161191059) (lf 126458870685798) (lf 14161191059) (lf 14161191059)) (node (lf 132504104607919) (lf 7896071254737473241142) (lf 132504104607919) (lf 132504104607919)) (node (lf 118211661586583) (lf 1103490769484300296) (lf 118211661586583) (lf 118211661586583)) (node (lf 3260685) (lf 828752501322055700) (lf 3260685) (lf 3260685))) (node (node (lf 84122707067016) (lf 15033630744) (lf 84122707067016) (lf 84122707067016)) (node (lf 12416622745) (lf 15435874362) (lf 12416622745) (lf 12416622745)) (node (lf 195719848542276) (lf 1130496975293464602) (lf 195719848542276) (lf 195719848542276)) (node (lf 3211591) (lf 936838888352776228) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597579) (lf 10201653272) (lf 1597579) (lf 1597579)) (node (lf 11611185285) (lf 128653330464874) (lf 11611185285) (lf 11611185285)) (node (lf 118211393167559) (lf 136352864600136) (lf 118211393167559) (lf 118211393167559)) (node (lf 132507192058031) (lf 16443179096) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 702640716170477700) (lf 8456192011) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 97318390292645) (lf 819754096684089396) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966972619) (lf 126458467958886) (lf 14966972619) (lf 14966972619)) (node (lf 206716307161176) (lf 747672310840082440) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 6641530511650192507012) (lf 900805697582202904) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3557187603) (lf 125356540198966) (lf 3557187603) (lf 3557187603)) (node (lf 8120901657) (lf 1130496974353940492) (lf 8120901657) (lf 8120901657)) (node (lf 3178785) (lf 828752501456273430) (lf 3178785) (lf 3178785))) (node (node (lf 981871590588432522) (lf 1026943870544150552) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 4362559543) (lf 125359358771258) (lf 4362559543) (lf 4362559543)) (node (lf 16040911047) (lf 16443179040) (lf 16040911047) (lf 16040911047)) (node (lf 3424599) (lf 936839987864404006) (lf 3424599) (lf 3424599)))) (node (node (node (lf 10000343173) (lf 1278091) (lf 10000343173) (lf 10000343173)) (node (lf 88859811120685952352403462) (lf 819749698637578284) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933703852103) (lf 1053952272424058952) (lf 48933703852103) (lf 48933703852103)) (node (lf 132507191877809) (lf 1130517868967493702) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1695879) (lf 963880280480464968) (lf 1695879) (lf 1695879)) (node (lf 3288719399) (lf 7896107282434980642868) (lf 3288719399) (lf 3288719399)) (node (lf 132506252353681) (lf 8855491123045232099428) (lf 132506252353681) (lf 132506252353681)) (node (lf 1153058959936815292) (lf 8781532959386884407304) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 84023517546408279781031942) (lf 7084369463003828371480) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 99517816152213) (lf 1053965470321688630) (lf 99517816152213) (lf 99517816152213)) (node (lf 123710025195727) (lf 1130496974890811412) (lf 123710025195727) (lf 123710025195727)) (node (lf 3195179) (lf 1071939182068957206) (lf 3195179) (lf 3195179))) (node (node (lf 253979) (lf 12080873524) (lf 253979) (lf 253979)) (node (lf 175926222913568) (lf 136347898544186) (lf 175926222913568) (lf 175926222913568)) (node (lf 16712081609) (lf 1103489671851704356) (lf 16712081609) (lf 16712081609)) (node (lf 3424615) (lf 8191246178216592326704) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1368199) (lf 1116987274916986924) (lf 1368199) (lf 1368199)) (node (lf 12416491657) (lf 1008916279237083180) (lf 12416491657) (lf 12416491657)) (node (lf 13490495625) (lf 15302656100) (lf 13490495625) (lf 13490495625)) (node (lf 2007219) (lf 138004682096728) (lf 2007219) (lf 2007219))) (node (node (lf 9731940489) (lf 15704612970) (lf 9731940489) (lf 9731940489)) (node (lf 1450033) (lf 1035926878798266420) (lf 1450033) (lf 1450033)) (node (lf 679957) (lf 1130484879457419272) (lf 679957) (lf 679957)) (node (lf 3293443) (lf 765688908372852748) (lf 3293443) (lf 3293443))) (node (node (lf 48929945346069) (lf 105563317338136) (lf 48929945346069) (lf 48929945346069)) (node (lf 9076626847213796245654) (lf 119859652853818) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6913040483) (lf 1103478675795738646) (lf 6913040483) (lf 6913040483)) (node (lf 3424565) (lf 114361557975072) (lf 3424565) (lf 3424565))) (node (node (lf 1335331) (lf 1053942378832674870) (lf 1335331) (lf 1335331)) (node (lf 13624729795) (lf 8634040102376557953088) (lf 13624729795) (lf 13624729795)) (node (lf 131407411765419) (lf 134701315194918) (lf 131407411765419) (lf 131407411765419)) (node (lf 3375481) (lf 130854232637528) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 548899) (lf 85772108619800) (lf 548899) (lf 548899)) (node (lf 55528894341157) (lf 16644276344) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630279) (lf 8855491103254022799424) (lf 1630279) (lf 1630279)) (node (lf 69826572574799) (lf 1130517867491098672) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1155211) (lf 475143) (lf 1155211) (lf 1155211)) (node (lf 8633859947400709554314) (lf 1035922480751755308) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449747535) (lf 123159664640086) (lf 7449747535) (lf 7449747535)) (node (lf 8523800679) (lf 101164196823048) (lf 8523800679) (lf 8523800679))) (node (node (lf 14161240211) (lf 1117018061242564708) (lf 14161240211) (lf 14161240211)) (node (lf 106114751766673) (lf 8486367065097252634678) (lf 106114751766673) (lf 106114751766673)) (node (lf 1108007568553951382) (lf 1103496267042521096) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3211535) (lf 747678907909849108) (lf 3211535) (lf 3211535))) (node (node (lf 101165338624136) (lf 131951596797976) (lf 101165338624136) (lf 101165338624136)) (node (lf 136902151184537) (lf 1032250) (lf 136902151184537) (lf 136902151184537)) (node (lf 15369789637) (lf 1130512368456482842) (lf 15369789637) (lf 15369789637)) (node (lf 3342663) (lf 891813892429758502) (lf 3342663) (lf 3342663)))) (node (node (node (lf 7158066364012550996100) (lf 1026904286984699928) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15369281669) (lf 7379508371979579588652) (lf 15369281669) (lf 15369281669)) (node (lf 127007486173379) (lf 8855401035659521736776) (lf 127007486173379) (lf 127007486173379)) (node (lf 1080995317913796782) (lf 134706147819630) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 647199) (lf 12885426187) (lf 647199) (lf 647199)) (node (lf 130303739125901) (lf 1080962874132086836) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040845519) (lf 1080989269927788644) (lf 16040845519) (lf 16040845519)) (node (lf 1153058410315284664) (lf 7674638242969750470664) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 810733704834072708) (lf 1035913686403563544) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12282405043) (lf 12214845494) (lf 12282405043) (lf 12282405043)) (node (lf 122610245066907) (lf 1130512367516958732) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326241) (lf 828759098526138390) (lf 3326241) (lf 3326241))) (node (node (lf 103914386137229) (lf 123155503890456) (lf 103914386137229) (lf 103914386137229)) (node (lf 8523358263) (lf 1035953265466703930) (lf 8523358263) (lf 8523358263)) (node (lf 131407143297191) (lf 138001997414432) (lf 131407143297191) (lf 131407143297191)) (node (lf 3244383) (lf 936849888971980842) (lf 3244383) (lf 3244383)))) (node (node (node (lf 11074117765) (lf 126454307283046) (lf 11074117765) (lf 11074117765)) (node (lf 8486322024707295297670) (lf 963864884029112364) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120437257) (lf 126458199326806) (lf 44535120437257) (lf 44535120437257)) (node (lf 16174948529) (lf 1130534361642156102) (lf 16174948529) (lf 16174948529))) (node (node (lf 7600842271574581133446) (lf 1053952273028038728) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 385067) (lf 14631206964) (lf 385067) (lf 385067)) (node (lf 1080987069898670224) (lf 1117018060370149476) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 17249018097) (lf 909801897425715208) (lf 17249018097) (lf 17249018097))) (node (node (lf 118208171548823) (lf 8855256894083166552088) (lf 118208171548823) (lf 118208171548823)) (node (lf 9002839869819446395028) (lf 8855464076158700388406) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610245099727) (lf 138001058529300) (lf 122610245099727) (lf 122610245099727)) (node (lf 3375405) (lf 765696604954247194) (lf 3375405) (lf 3375405))) (node (node (lf 778271) (lf 1035926880811532340) (lf 778271) (lf 778271)) (node (lf 140750441906352) (lf 900825487046672448) (lf 140750441906352) (lf 140750441906352)) (node (lf 1117024664420122824) (lf 134701180977188) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3441003) (lf 891820490707484740) (lf 3441003) (lf 3441003)))) (node (node (node (lf 79791760533807327459983364) (lf 12080021515) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1515697) (lf 117659287601196) (lf 1515697) (lf 1515697)) (node (lf 1486230763019452426) (lf 16644833400) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 2023603) (lf 7305541231908302716936) (lf 2023603) (lf 2023603))) (node (node (lf 14026940553) (lf 16643981323) (lf 14026940553) (lf 14026940553)) (node (lf 62126769446957) (lf 12214288438) (lf 62126769446957) (lf 62126769446957)) (node (lf 565269) (lf 134699301470216) (lf 565269) (lf 565269)) (node (lf 3482023) (lf 936849886958714892) (lf 3482023) (lf 3482023))) (node (node (lf 18143619751945) (lf 8412580072309605793816) (lf 18143619751945) (lf 18143619751945)) (node (lf 12416639157) (lf 1053947873035026490) (lf 12416639157) (lf 12416639157)) (node (lf 7181492323) (lf 1103489670912180246) (lf 7181492323) (lf 7181492323)) (node (lf 3359035) (lf 107758045659168) (lf 3359035) (lf 3359035))) (node (node (lf 2886000675) (lf 14631010362) (lf 2886000675) (lf 2886000675)) (node (lf 15235375299) (lf 123159933616192) (lf 15235375299) (lf 15235375299)) (node (lf 9224435015574619766954) (lf 1130500274902138922) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3473785) (lf 936856480538820676) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1204357) (lf 810731504870522904) (lf 1204357) (lf 1204357)) (node (lf 10773348923200854310916) (lf 1026938373254447190) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 56630687948871) (lf 1116998269160849472) (lf 56630687948871) (lf 56630687948871)) (node (lf 61030076833839) (lf 1130534360165761072) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1155085) (lf 14630871098) (lf 1155085) (lf 1155085)) (node (lf 1417261) (lf 819754092120686644) (lf 1417261) (lf 1417261)) (node (lf 6375989319) (lf 1035945570495938646) (lf 6375989319) (lf 6375989319)) (node (lf 16712130791) (lf 74772696530952) (lf 16712130791) (lf 16712130791))) (node (node (lf 3556974613) (lf 126452897923174) (lf 3556974613) (lf 3556974613)) (node (lf 16174817457) (lf 864791192469504054) (lf 16174817457) (lf 16174817457)) (node (lf 5973401673) (lf 1130525561388253192) (lf 5973401673) (lf 5973401673)) (node (lf 3326223) (lf 936849887495585812) (lf 3326223) (lf 3326223))) (node (node (lf 1270046982769172490) (lf 8412679151501408124952) (lf 1270046982769172490) (lf 1270046982769172490)) (node (lf 3959775259) (lf 1035945568885194810) (lf 3959775259) (lf 3959775259)) (node (lf 61029808365607) (lf 1130525562596212762) (lf 61029808365607) (lf 61029808365607)) (node (lf 3178833) (lf 999900283486847014) (lf 3178833) (lf 3178833)))) (node (node (node (lf 2483101701) (lf 1080947480969019403) (lf 2483101701) (lf 2483101701)) (node (lf 8412526040113556504708) (lf 819749694074175532) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486430125394151096454) (lf 1080987069293920328) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1076488969238724782) (lf 1130514570298343492) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1302673) (lf 1035933474257108999) (lf 1302673) (lf 1302673)) (node (lf 6936768500368374268044) (lf 7896071253637961613364) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1513254010252492816) (lf 126458870612070) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 2056429) (lf 909828288926007304) (lf 2056429) (lf 2056429))) (node (node (lf 47830836387863) (lf 85772108546072) (lf 47830836387863) (lf 47830836387863)) (node (lf 12282388627) (lf 9150548930943806783542) (lf 12282388627) (lf 12282388627)) (node (lf 1126021967331803290) (lf 1130534357749841932) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3309861) (lf 101165136805910) (lf 3309861) (lf 3309861))) (node (node (lf 846763051944411276) (lf 9150620972045170425880) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 3959873567) (lf 125352782102586) (lf 3959873567) (lf 3959873567)) (node (lf 1892581) (lf 16845045792) (lf 1892581) (lf 1892581)) (node (lf 3375461) (lf 909820589123387434) (lf 3375461) (lf 3375461)))) (node (node (node (lf 13221798021) (lf 94561892663303) (lf 13221798021) (lf 13221798021)) (node (lf 12416589991) (lf 1080958476085575724) (lf 12416589991) (lf 12416589991)) (node (lf 114912455614661) (lf 14362329174) (lf 114912455614661) (lf 114912455614661)) (node (lf 811091) (lf 1130525565817438282) (lf 811091) (lf 811091))) (node (node (lf 3288473613) (lf 14362001419) (lf 3288473613) (lf 3288473613)) (node (lf 909359) (lf 128654940913716) (lf 909359) (lf 909359)) (node (lf 712787) (lf 1117019159881777254) (lf 712787) (lf 712787)) (node (lf 17248952513) (lf 1071931485487562760) (lf 17248952513) (lf 17248952513))) (node (node (lf 6715326495144419672198) (lf 10201022488) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 30239992635415) (lf 8855491097756464660534) (lf 30239992635415) (lf 30239992635415)) (node (lf 1004422578034032798) (lf 1130525562193559572) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3522861) (lf 891802890870751264) (lf 3522861) (lf 3522861))) (node (node (lf 35736342749209) (lf 98966516514868) (lf 35736342749209) (lf 35736342749209)) (node (lf 4765294659) (lf 125357211287616) (lf 4765294659) (lf 4765294659)) (node (lf 1630363545429098570) (lf 1103478676869480486) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3375473) (lf 936857586492899398) (lf 3375473) (lf 3375473)))) (node (node (node (lf 9731907717) (lf 864791188308672523) (lf 9731907717) (lf 9731907717)) (node (lf 1400875) (lf 1008923975818592300) (lf 1400875) (lf 1400875)) (node (lf 120410416439491) (lf 136354743648356) (lf 120410416439491) (lf 120410416439491)) (node (lf 1859795) (lf 828743704423596040) (lf 1859795) (lf 1859795))) (node (node (lf 1543675923) (lf 123159664312331) (lf 1543675923) (lf 1543675923)) (node (lf 11216124826914795126800) (lf 1026920777309962294) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 52232775720983) (lf 1103473177297993736) (lf 52232775720983) (lf 52232775720983)) (node (lf 3211529) (lf 6051207677487115059220) (lf 3211529) (lf 3211529))) (node (node (lf 10330573015638421454868) (lf 9150449835259330035736) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 106115288719513) (lf 13422362682) (lf 106115288719513) (lf 106115288719513)) (node (lf 15369789603) (lf 1130517865746268182) (lf 15369789603) (lf 15369789603)) (node (lf 3244351) (lf 828753601907441700) (lf 3244351) (lf 3244351))) (node (node (lf 11208532131) (lf 12886179904) (lf 11208532131) (lf 11208532131)) (node (lf 55530236715075) (lf 1026943873228505152) (lf 55530236715075) (lf 55530236715075)) (node (lf 15906726061) (lf 1130512369530224682) (lf 15906726061) (lf 15906726061)) (node (lf 3219847) (lf 999907975236354118) (lf 3219847) (lf 3219847)))))))
set_option maxRecDepth 524288 in
private def p32573 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x457c3348777100a1fbc14f86c10cfa19c435e86b918320ec45b09167013241d41b68b1907a60c2c14c8dfa9833457c8ae907522cd2d8635c8b6106fa0e1460d8aab18312d8635c8b6316320e545b08aab8d1e1ac2334c67d0ce21ae48af83a106620cac8b3907522ba0ec4334916304b2455c1b98b188cd319f433886b90cd2455c821836d155519a636086690cfa1ae45638b1906ee0d4a8b3c29f0d72363c04d829b0532008410080c105c2362c6c882a7016234a28afd15f22ce45ae1388d92a2d3098c1b551679b160a846c8916184ee364a8afc6b922be0f041d78c1b22ca1b0435e9160a2cb1b0435e83d4a2bf41d48ae83b122bd458e83a86c10cfa19c435e86b922c5457e83a86c10cfa19c435e86b922be458e1b683d51631457e83a86c10d7a1ae48af8b1922c309dc1eb515f8cfa19c48ad515d8cfa19c435c8b6306da456e1338372a2b315bc80b507583b241d20d6c0990d76042c0d881aca2af0df41c48aaaa2ab05c40b68d46a2a7192c31d51519b1e176c6cc514f8b5e18fa8a2c6b92289453625580d6a2970b341678ddca293448c726512b893e126c895514781a6451631f85c30c7542e685c80670e361d1c05c8623049d450e14480b9212e1d3a8a0c7fd0e9944fe0b88074a27b1aec35c8e01208a37fa89dc06720ee09342d18dfea2731fb43a251379ada353c681913582da051a899c73322631fb4380511b80ce446a897c5db1bd544b635d86b9093a1284895cdeb208a37a2894c065017242fc0a751278d7613ec281855f1be544962298e5ca2471aec890c6b92205304e35c8c111826184c60d511fa0a61ac288ec27b19f1446e01e8074a0ab415435851199bd6168c72651178ffe1c2a838d07105fd445635d86b91b1a36642d190451b2d441e04b9106a227393c86a8e66a10b199484287bea223184c3058cb2a21f015c056510d8512442e3a187ff0e9d42f685e8744a213025c02b910781e602c286ac4b321a944163068caea20702742445101838a02e405190ff8e2a1ff438450fd88a6381a87dc6b9178a18345e046e780761bc403c82490dfa005c373878d08452a5e2528488952b2a5c3068a94a1bf129486f50f981d2039467c50f7893a128472650b78f2e1bd605c86f50e3d1bc63a087490dce1bc437e8795216d43d638c80b8a1e71aec701864319591bb605c87150e321b9c37686fd0f2242de85b8078a1e31fb43c850ef856a0a62876c7490f761e52875c06700d237a2874c24921cf07bc14e50e583ee0922871c4a921a6019c35d90df1c2a157c86a84fb21c3384c2d183e50851437e04b90dd8d761ae424450db81c636b286cc3e50a0610a286ac6bb21a9435e018829ca1ab14442af50d38d761ae424e84a121a338548228e12a0eb026483a50cfa08a3952866c723028d432e6cb90451b31432603a8005028d0c0618080b8a18f028417e870b218b1ffc3b150c3813a129406b50c1a17e02e285dd0bb0171305e3f6872298271ae460e8c170c36304a85fc723217b1fb438c50bb8e3642e681d814686031c7418087698de21da285bc009084542d62ed8d7ca16702440498d8ea163025c05850af8ffa1c82856c065007e038c0b890ab80ea41b605c906d0df942a61338dfa9ba3374467e844d1ba5429e35c82070539429622f840ea147410417e40af812e02ba843d0870e8142863fe8740a13f1ffc395509d8592426e100829ca1331ff43c650978ffe1c5a84ac72f03c9424e05c9091a0da1cba0d5c6bb013206aa847c6e70dfa01d2846c24721171c943ed8746a113051c03a8721210f1ff437e5085900a1fa2841c37d07b5420639381f7048e41fe3788748a0fb12942b447d590021f5283dc74901721bc438e50758d7641d283cc09920e941de0fb8246a0eb04440d7507385fa41c605c906f8ec241b63fe8714a0d71aec35c80ed05fa1d843738715017212442499064a0d309b41ed50678d761ae424f849b20cb395c8228e608fcb202c32386f78dee1f92831c2352085418635d905f813206ba401c4b30ac51bee37d8802a0bb05641b7505b8d221aba82cc32b20af1acc82ac34920a71fc43b6c8010ed9413e345904e8f5b1eb437dc6fb0fde1aca828c69d083a1412827c33706a90e0635186870db60e0435b504d8d1e1aca102c205006d1dd640287748e530ca41a446f98df21ca23b7c8050f590c8e3fa876e861f0c8c18780d6a09700c4019858aa0930bec0f083ce89b71b543228803100a1f7a268c4d10186136a823c01f00661032812c3ef2049411604e84ad07de1232821c68b07120e8c1a950418e8240fe3fe8760a07b0e94367503b8fb61c922d5c43f0b5616cc34250398192033c01b42058406081434245158d4a145403884ad087d40de03884ad087940d6339867f0a2d1ed63fe87b4a067042409850318d722f2a817c4bf205b1e34815c7fd0f3d40a60918229006d409e172863ca04b027425684848a37146c33a8514a0471584367501d813a0fa480e5021894e01c422f83e7087d407e03580f708da023280ec4a5090908ae11e822b006d406e1d386cea033081c14a50178d62164480ac7f10f8320043e050138d0619d41c1825506dd4046341867503b20db2263c4c7099a035a807c7ef201b2014401500b8d2614a435950098d2a1aca803c60f0c2202e2802c20705ce095a801c2f70551) (ReplayFast.packedGroup 6 0x36148b780e3231635b404982d701721c643f6879107920d746bc8d7d0bb643246c34d7981a6034406580c500c61aec35c9045091a35ec01a83dd07d2095c6bc859d0f03113421143c9a0ea076c6c2918b112235ac8b78d6d05ae359c07181c300c6024c05c871b0fb61e048648d870da60f241e68d7504be35c2864c0d301a21ae4849c5b10c7d22460ed90750386034403188912192359c6c280e305b6462c849918d01721c643f6874521bb034406286b920ee091c8738d6ca12741d486482db1ace038c448867d0ce209041b981990162018c36086bd07ae35c41e6887f2125432603990c921ba467607190f91b59437644881db20ea070c06980c500c60b6c844915d02e2351c6e081ad1a56023c8cc87490f7643728ccc0d1018a1ae483b824721ce36a2844c0630e4e1eec3a482470026001c84450c99122076c0e180d1018a018c35c82db233a46646e081710e4e1eec3a49077048e439c704472780c61c1439390c8a33b0b6c44881c301a2018c07180db1a5606b48c08d471b5205b407f90772116051a8ccc2db1122070c06980d100c61ae48cc87db0e361d1c123824d001e167405c863f2337128c83350bda17a09328ccc735112241d433e867104820dcc06980d10d761ae45a591970da62c448c7831f0c76370a8cbc6bb16960ec457d51959b7241146db51938fb61e028c7c1c302e2078a448c3611121424605c909103d522460cc80b120ea018c36086bd1ace038c16d918f07ae46241e6909311220f044645093a0ea359c1e681db1b0a462c0e180d1017241cc38a829f0ffa24a43b08d6d06060a0c320909316f9463e83a81db1b0a462c16d8d6701c6070c0688063231a02e438a87fd0e12463c693803b014546466bf88a71b0d423e8478714a31f41d40ed8d8523160b6c6b380e30386018c068918d01721c543fe86fd035a350401e817700e94636049808f1ada4604693518b8d761ae424d849f1afa41146bd518986c235c284bc0190172425c37447558f761d5284dc6b91b9637dc04d909aa30f461c6d042af84020aba8c3c39f1c1546161708ddca3071e143cb5181812e1ae41588298a2ff1ae4247912d1bea45f6172917b8c9a18ea8bcd0ff017145de38b80b8a05702e4262902b0e2945d60718da6a2e7040407f8d8d20ea35aa8b8c39f1bed45be04d89d88f0f1e1c1e742af8d72026c157829aa2bb05b48ae516da266078a460ca4b1181352e03180db22d9349601d803d1a9634948868d52a2db028403b9169a2621c328b3c103028d0a1e0498286958f1ae45bb892b158d4596170829c93b31ae44ec50dd8e3a02e424d90dd1b711de64008778a2c7018c07181c703c6051c8afcc170e6545760bb8d66a2b71e9c887c7850e25443604b80f10572443a3c3c7a90f0d1bd637a87a693b3081c173829c9273276408f8938a14f1eec3775093a0ea1ae406981db0c7640fe6c286d31b0d36fe84981e89b071f6c38d4a4b9496359c0be8cf2949705d40b98cf89183360c6df81711a39229e327863a8fe7119426a47a98fea1fca3bbc71d017119a640087a88c470cac1a440b1816219a431190750d821af43bb88c122b61b0433e86710d7e0dcc1b68253214e09641be82c121051dde8ad86c10cfa19c435f83cb21061ddc1b9836d04a6429c525477787961ae43bb46238d72188c88683cb0eef229c3bb90308e9b1d3481f82fca21b1af436086690c4623061eb88a98d724572311c62301a219a46c882d1016219f433886b906ba094c6c6836b06e6019c1be88a905d236846c481c9079a03a44608c1b20e61b4c2508d9f21aa365a841c6b914ba2a6c1d88a689153019c6c790b303ee443483b46238cd202c445486231b1922a68ad86c10d7a1ae485388a922be297454d83b1210629a28afc6c10d7e457a454c6c10d7e22a48afc2c104b2364a8aec8a716ed22a635c88a914b9188e33486c10d7a09041eb8622a2b71b0435f86b90136025c162886a8c47188c6c4515780ce1ae483b824721ce363a311cd8d00ce19a46c882d101621ae40e483cd01d22ddc4608c1b05fa41cc1e08765091e1fb43a2824d228a188c6d04a4b84b20b02334c0b10cd219f43388a4b0622229c13b916896c309dc1b54a4b8cd219f433886b915360ec41e08a6914960df48b448a78d722d841d788a696c31ae45b18b1987622c62454ca9b0782292a453c3c1183519a633e86710d7240c452e831116ee458483a827706da1dda058c0b10cd24584818867d0ce21ae483a827706da2c0c8b288a5876e2dda058c669206219f433886b9016241d445288a9114e2dda454c6c10d7a0f5a453c3b722b62c0a452d07520621b0433e86710d7a1ae41e9836d16ee1dde1db8b028163364c6c886690d7222a414f8b6101821ddc6c582a1054e363c694829b004202c23bbc6691b222d8435c88a9053e09641378cf501ca1ddc6c680d51b220b4435c88a7114a40c46c782ed03ee0a343a8874f0fda1ffc3a2876320ee43941db859d18330c0c320863496c31ae433488a9053e0a646c782a104e2362a495c32b068d24a604c86b916c11dde100829a8cd30a7c36086bd0d72457c334835d07820ebc495892918361ddc6c7829b053200c410380d105c236341e983610726057c6b147778d7224ac14f90750eee2d8614d82990062034483047779ada0d848548ddc8cd3)) (q (ReplayFast.packedGroup 6 0xf1c146862122f6361a693c14303ba358c0488d6701c6034406286b90532460414f87271a4d433604882db0386034c06880c50d761ae486e87490e821d143dd87fd0fda1c743b0877f01720f141cf8d6d053a0a6401a829f091a0bf46be8d71093a12448c850ab8d761ae424e84a1232907fe0ff90cd2155457606986b901a245ea8a5c2dd00c6039405c87150e321ff43f687610e8a0c0c12486410c1616746095041859e034c06886b90c7e18ec2ce864104924104181513f853a36a2895c43f088e01e2886c8010fd71fac33250cd828636241b082db0276070c03180731182459c39287db0e8e4662855c1ff1b4d423e35d919717370ebc1db8bac96231aec5888bfd07822dba140c063173507fe0e1828103fe05c407182db211107fe14081fe877b0e7c1e2428186c2423c69681431b1a0a040b880e30386034406286b903c6066c39a83bd073e1f6c6ee87670532460414f82fd1bc1423e0a18d8d01220a040b880e30386034406286b903c6066c39a839f0fb6377438783c985320a7c393419b820602440cd428185020d841e4472d81c61c2e031807c87930a040b880e30286070c6c6809102060ebc0cdc19b0e561ffc39881e4850305c407181430386018c1e482811b1a02448b387210e4a1ff43ed86fd0e361c2c05c872d1b8a2e6e01f80748e5b038c05f80c500c601d401c803b1a5a44340568de1056a452a393c03b01411c2e1e6917f1bc10a060b880e30286070c71282811b221c9c6c582af0e16363a393c17101c6050c0e180d301a2018c35c81f121121c9c16e87bb1b421d245cd428183863894140817101c6018c8b387210ffa1bf43968d31007601d2712c17101c60b3c844472d80c605c40e191670e4a1f6c3a387210ffa1bf407180d301a21ae4396908900ea0b74003803f11222e6e12588ff8b3a18fa448ce0b055e376a396c1710386038c385c2d521110f260ff86c1028606f4140c06302e2070c14091670e421ff437e87250fb61d1c0b880e30386034c06880630d72422403a82cf05aa0b74003803f2136092c8c0859d0c7e382a140c17101c6050c0e180d121120b3c16a8d912302363a0ffc14302e2070c0318d8d0122040c8b387230fda1cb40ce41438386034c06880c50d7619f433886b920ea076c44883c9028607fc1b98df31b4e46846ee8929053a0a7c01a848d1bd602548cb8171225645d40f191630e6a45cc3ed8d4d0e1e06b40508d2c83ff0f240ed907501a6034406286bb0d7245bc0ff84251ba20a02212c6bb0ce21af435c867b0126023c04a8d2f1c0244f482290df0a0614742b488fe850307fc8b781430792076c83a81c300c60a046d480e302e21c2c05c8719084a1fb400290cc8e1745bc06980d10ce21af435c867b05be0b447058df70c7e18ec32785b70ad214746ff8503192e0f0c5cd4425879245bc6d4817101c6351a140c3c920ea070c0318425050245740b88db10e160b5c01d80b90e2a1ff438480a105464632140c42502860f240e18063050200140a382d72181109603980e321f2036c2128dac850301cc140919d05ae070c6a5c06321550a060e180630502109489f4d4780c6423a385cd2b035a351a212c1990162034c06886b901c6039c6dd8d2b21be38946dc4281833202c40e1806301b6109414090aa884b036c0e1806301421c2c3ff871705ae02e20ffd16f0792076c0e180631b823824071809305ae07fc05c87150ffa1cbc8c783cd1c6a097c70e41ffa2de076c7048093079237040b880d301a2031435d86b9234a397c822848d1caa0fa424984a11c8e399c7388041089a437c31d8d3d0c9e352c1518e1c82870f2444881db0386034c06880cb018a018c35d86b906ba07fc6f98dc122de038c0b88e091c6a024c16b82591bb200fc0f990ad00ea1bf43fe878d0dca469472f9045091a395401a83dd07d2095c00c8e470b3a050c2268424a34b034c06886b90932127472a8e71234716dc31f43b38bb6397a0ffc3c91122070c06980d1018a018c35d86b903fe45d46d3817121b244ac8d08ddd12520a7414f8035091a37ac04a83b30ffe1c2c0508d2d230237841e682d120e50ece38b873101720ecc0f151a1912244ac86c83c91b4e05c48ba81c300c6024c89fc2d7215544ae01d803d1a5a06b46a650d98d761ae489541ff81a6034406286bb0d7207fc6e8c49b0946127c833863f0b6e122472641ff9ba200fc0ff878d0ffa1bf48b783c900c643646d480e3227d467e16f8e0aa1b307fc3c887ed0e32070c031807301260b5c86c80b901c643e48c6c25f1b5938962ed88a71b8537460ff87910fda1c640e18063231a09647128da301260b5c6e8518d83fe1e443f6871922de070c6fd809321b3018c16b8db11ba3038c05c4d79879a0c0a0ffc3c903fe35e412e80d3018a018c03986bb0d723754822848d1ba60f741f485031ba21082712d16f1bf609646e34d79a2de42a404983c903860b5c85682671b6107fe8b783c9033202c40e1809503fe176c6d482df1bf609648568dc683ff0d741e480631af207fc2ce90d9231616dc6e982591c49462e6ed82591c7107fe06980d101961ae412b863f03fe376a6bcc09522de0f240e180d301a21ae48c5863f012a45bc031859d21b216dc6db8d791bfd462e6e18e0b1af30b5c85643c99122066405881db20ea070c0318d6b1ace) (ReplayFast.packedGroup 6 0x11f26d1c6bb0da628a26bac2d7233d35a605c87150ffa1bf40318bc98082113403c4bb98d761ae43d187a70fda1e143c8871f084602e41ee83e505ae123470048a9a2621e8a376c6b923451b461cf80150341066e0cd81ff04ce383a0cdc1ff2192066a0fec0630dd9066e0fe81ff22de0b440cd81432166070c03186c10d7a1ae46e190ab01721c646c48da907ae1fb41cf8b7d16ee1e442ed88a883fb066c6e18063028607fc0cd916f05a242cc0e181fd1b52176c85580b90e321fb43c888a90da23622454d0ab01a6031403186bb0d72186c6dc9045091a36dc1ee83e9084611346da46d1873e066c0ff916f0d821afc6d882591b460b041508a6083fb42cc0588da903860e7c81886d103fa1d3c3ff8717215602e2145d0451cbd07f635c828d051607f40f982f7178e17442e48bc9202e2ee2380c5032251066e1e6819b03fe034c35c80d10c761af436083d70e0222a48b782d102861aec6b4918716dd35a60a181ff22de42cc0e1806320e6304e35c860f0c2e306a454c2f701a61ae4068863b03fe45bc0a18d6916ee22a48c38255182535a617b80d30d72034431d81ff22de35a45be860d1c160a848c54d6983fe45bc14190a88e031af4360819b07ae1aec1e68bfa833707fc8b786c10d7a1afc6d384a307ae0b440cd825d05810c0687b8e57093239820cdc641028607fc8b790b30386018c0cd817d1c0e0c041508d7483371904380819a86030f346e89083060229ac3108da08e03018c01f80750e021fb43b28d78833707fc8b78143038638d40ee906f1ad2362c6e3839f033541be12e81fea0831c5405c4d7583fe35d40ee8e359bb2096471a4d7582e235a412c8d749ba30f341cf8a509b4f07fc06980d1018a1aec35c8dd10c82050c0ff916f2166070c03182d120dd128e86481ff8286070c06980d100c61ae40ff84a30c76190489590411b1a369c6f990d90122038c05c87150ffa1d8489f8d791bc144fe8ae84a2a083034435c84a303fe0314031913f1b82038c8ae8e1d079a41040f781f7053a382289fd12b01a6034435c84a30c7e16740a181c3018a018c35d913f1b12038c865918d053a00d40f7848d0e3a02546cc518da166363c8bac1f70e39432e35d86b90936127c865513fa256034c06886b9094618fc2ce863b0386018c35d809122ea44fc8c6871d0936127c8ca518d81ca039c6d6864f1b7544fe06880c50d7207bc0fb913ea2eb038c048912b01a61ae406884a30c7619040e1806322ba46348ba906f81720f348378302a31b034c06886b90c7e031424d849f231a0f3482081ef03ee0a7489e518d8b5e384a8bac14309464634048912b0386018c37a9174a31b45746c8517581a61ae406884a30c76190431f915d0b5e192c7098e1722e71144262514b873e2e8a895c2db01a61ae406884a30c76031416b82d11bba378486ec3150531128e251906785be0b6c6fa44a3a1ba07fc0a181c301a2031403186b9094636846e18e7120ce024405c87150ffa1bf48958e0b053a08046ed828102fa39ba895c1431b4202440e1806320ce232605c87170ffe1cac3c0c39f033d128e86e81ff02861aec35c84a31be6367c4648e09073e1e0424e84a1219f433c72f4781919238240fb81431b3e02440e180d3018a018c35d86b901721c5c38c87ff0fda1d3c3c8828d0bb6397c822848d1caa0f741f485a30f02391a464c1431b3e02440e180d301a2032c06280630d761ae414e803503de08042468dd91cbe00fc24e871d017216742d187151caa1ff489544a3a1ba1b0435d86bd22e60f5c8ba88c90946369c6f0909b8da6452a251c4a30d7a1b041eb80d1018a1aec35c81ef03e20a7484d86d322ff36a48a5c3cd17f9128e25181c300c6024405c87190fda1d1435e86c107ae091c1ae86d3211e1aec5fe48c98d7a1b041eb84a30286070c06880c50d7236346c48d911b1e1b4c1e6829d119207bc8a551758d7a1b048b983d70946050c0e1809322c636346c48d9103ee0f348a55173894643740a181c301a6031403186bb0d7245cc0588d8d22ea42cc6c791510172176c822848d0e3244546cb83dd07d21fb46ca87910f0145d60a181c301a6034406580c500c61ae414e9181006a07bc694808f007602e438e87150b3a168c3fe8d9722571bf48955173894643740e18063012202e438d87db0f721b4c0e18546a2cf1aec3698caea2c71aec369839f1759433635d86b9219943760a180d10d761ae407180e501b6039c6c48dc31b5a34ac6dd918121be36a4866cdb9200f0e7c693c5db17511c7683d82488e2300540ce43c78d7245ea0ffc1ff03ba359c1e38d75079a09dc6b843c783fe07746b587110286358c04882db1ace038c33e867106e6070c06980d100c61aec35c83c70492167438e863f1ae2361c2d18d7b208a35f424e80b90e2a1c5c3fe87ff0e121d3c6938d6d073e176c146471d8e22050c6b180911ace038c0e180630d821af417783d7115241046c3861d22951c4606880c50d7207bc0fb829d1ad90f1e03181ff03ba050c6b18d6b1ace038c866809105b619f433883730386034c06886c10d7a1ae43a487410f761ff438e8761078e46241eb830311521904803863b1b0d0f1e0ee81ff1ace038c0a18d63012235ac16d81c300c61d243dd871d01721d143f6877f0ea21c4406980d10d72349c6b681f7073e))) (q (q (ReplayFast.packedGroup 6 0x18c35d86b9234107fe0e784930122018c0ff91f501720b6c6f9872789fa37c20ffc4b1039e035406484510926024403186b923ee02e416b82db03fe37741f2918105321084696829f0f2e443c39351f780c61c5c38c87ff0fda1cac3c891ef084147d625880d509261ae438b87190ffe1fb4395879123de46548f9c59d0c9a18da8f8c1cf012203f40ce51ef839e024400a83e503420e7c0ff51ed8e5e07aa8f5c0b9217e0522165c6b9059618ec3258ded059e385a816c2eb09261ae431d863f0c82167481651e58942105c35d81430abe13ec03191e507ba0f948f49119224a109a8f4c6bb0d72479e04e848ca3cb128435d81430abe13ec03184210852114c2d18df0a05b109c81684c4a3c71c643f687910e2a1ff43cf84511bb2168c6f091e18c8613128efd0fb178546c68ef809100c646c470a864320e1477e16982dd1bc143ce6fb8ddd0b4643ca8eecb91172e186c5c751db86c2176c58151d9895212cc7274d2b9b5246046954d399a72460470151a98d72125c8d490649c8b114c2268e44a3af115c25f46ed85d61bb28eac1cf00c6105c24c84930602449472c91911b723974172817d1c2a0f348e9d16d00f9474635c91a8a39f1aec0a191c50abe13ec03191c7020605240ba8e6ea39b0b8c1e351cba22635fa8e4c0631c69471e72b90d51b0d128e0e780910945471625984b71cad470e031800900f145d688c9174a383050c03186bb0d7246fc2af84fb084210a4229859d0c7e39ba8dfc4a9096e39a28dec451097d46ee04e91b6a373027435d86b9236f12bc24450fda2de0f9487e84a904c6380c6fb864322e543f60a180630d76157c27d90fd084146d60a180630d7637a486a84b31ad6157c08184fb029205d46f851b380c6462470d8d7102ea05326e9c09b0e321fb43a287150ffa1d8437e82df0286018c35c8e1323660a7c14d803103de08041238dd306ba0d841408d7b02d2057a8d9c2df05fa0f346db51b18122018c05c87190fda1e440a186bb07ca46c46e280d50abe13ec8d984209b8b026c38a87fd0dfa018c35c829d0402371401f80792367114c6f851b187ca026c03180b90e321fb43c881430d761ae42d1842909f6157c06a829d03de1c728d7c6bb0d7a12cc2ad80d701f215aa8d6c06305b146ae16f8091039e018c05c87190fda1e440a186bb1c0237748d68dff21aa12cc8d58d6ca35b050c03186bb07ca168c2148dd909f6380c254855ea357157c081836121df13ec8944d3f87ca34fc6edc4531cdd34fe04d814300c61aec35c842100f213ec01d803f0abe34fc6ed80d521dd224638c87ed0e8a1c543fe86fd1c16026c4ec8df520ce050c03186b911220b840f88281053a091c0b4802700620d741b0815f1b0d407635c84b7203a46a61759092a03b050c25b81cf1c8e45f480e91a521aa453c6ee8e071ada469e0ba8361211146968d18e4d1bfe12446e38e4ea34712642498e011b8e39628bec2d105b6378280ec143096e073c04880630d7202e438c87ed0f221d1480e917d1bfe43a417488fea2fb1aec25b855f09f6073c04890d5229e37742518d6ca29f1ae4174914ea1d3018c35c8de91bfe026c17490e8a03b1aec0a184b70abe13ec03186b903fe0f9421484210b3a114c31f82e91c0d07fe7008dc703fd391e25b8a978d7245f2251c10306c244a216cc5a30e3907f616c8091039e0e7c0fe42d981b6039c25141fd9ce20b6472386b90d76411472a84a1013a407470e81fd23462a5c73351a38d7a1afc35c84bb0c8619645e6861b178d407635c86bb208a391c7388e5509420b6403180b90e2a1ff437e87190fda1e443a282631ce20b6472a84a10286018c33c86711be616e40fb85a3049e228c211842706ba0d8400484fb1b0a01dc0b481649c8f1ae435d90451caa11342288e47203a399a8c0c2e12301467e04e86bb0d72467c8ca518b813a1aec35c84a501f2462c2464e3984ee38e28d0c421233f0f742454bc980c6395c5e48e4aa33b168c0fe51998962448a6ecc49100c60f946ec51978d7218fc2ce849101ce024403182d701721c5c38c87ff0fda1cac3c887450da2465472a86ed21ca37ca8cac0631bb31144211419b80c61ae44ec829d1be6080416d819b1bb113063cf84c0a32312ac8a2513f8d72026c14e80270d821afc35c809b05320a7406b8201227d463e2108077231b13ec0b48160a31700a406b513f81e60b22895c09b0d720ba414e80350d7612c42464e358b3a1c720ffc0630d72380472c809b13b20ba407381fe9b8f12ac35c82e922a507fe14e84511bd6080416d8dd5033702e401f8e3482871ae406880d30286066c07280db01ce07fc6c88d291b36437c4538dc68c9f1ae431d86ed1c26193c72750cd9ce2140c6c34dbb8cf619c420b851d0d7635b47048e0b0a061b4c64844a39a7a437c73341ff8336038c06d8d2b01ce36ec86f81ff22de36a425190cd1b8543de6c38103073e068286cc6d11b4d0ece36983b28e3f1c7c05c50c99b0e12746be50a9a2de37fc376906ea1070b5c8b78dff0dda35d2837d13d093a382a832c6bb0d72419281fd0b30d7641bc5d681a1020640fa837d187073e35b470486d30a06152a818c0b91c6b1c543fe86fd00f1383e228816d00ed37460b68148833707fc131819a9ad3018c6b44dc783fe45bc0a18db5816245446d04da78bb6) (ReplayFast.packedGroup 6 0x66c8b788a71aea024403180b90e2e1ffc39587150ffa1bf46b484511bb60e7c729c1a1000a01e26edd16f1c1212bc448c7190fda1e4438a87fd0f3e45bc44890fd1c0135a6453809100c602e425d84170a8612e406486bb0d72292c1cf8bad1ad21b4c72583e90915292e38d87db0f7210c444848a7833645bc0488063096a073c4538dff120f0e7c16b80b90e2e1ffc395819e914f0244031890701720b5c0cd916f114e37ea483c4510962066c17186b911831c5439087fd0b3a1e7c31b86410989229e12f819a8e431c643f687910e2e1ffc39591ef232911f685e80b887930b5483b428b8d720b94453419b82861aec33e86710d72073c0cd848f05162a5c1e483b3208a43541b990c9211e11f48968361169618845a3447d80e6473c73787211496370c3fe91ec87671aec24786b907650f2635d848f0d72105c1d9d10306010a2e24786bb0d720ecc8cd8e710942127414591f08767123c54b419b839e066c048806307660f2454b906701721c643f687910e4611f48f291b50766066c1e481cf0122018c0a18a9720ce02e438c87ed0f221c8c23e91e50e2a1ff439786bb0abe13ec039867d0ce2128c48390d506e6359c460908f03d5241e6db8e530f2f05f40f2447d8d76050c2af84fb00c6473c6ed879687931aec33c86710d72032406a84a9096612dc25791bf23b237b472c85b90b4632ac5d38caf0bb60ec430691ab17f232b418c82988767066c0a186bb07922a5c1d98df31bda37d436980f9175a242448580d7073e46121d9c1cf0122018c0cd83c9152e419c05c871b0fb61ee435d86b9120e105c8228e6508fa0e7c5d483b3175911f6038814321ce399c70480f908f9439e0e784309ccb073c048806301721c5c3ff879d0e5622448328d2d8da211da483c1430d7619e433886b90b7247c469685a3120e32ac5d38caf073e1b4c3068e09234232b2696c7170ffe1cac0e78091221d0f260e7819b0122018c35d86b901920354732906701721c543fe870921ce34b42538e671cd21b4c5d6839f1c060f2469c50e7839e024403180b90e361f6c3dc86790ce2105c2dc90e71be637d4393c7270a95439e0e7809100c602e438c87ed0e8a035406486bb0d72452c2d18ba7195e0e7c1e086d31c12439c127514b839e024403180b90e2e1ffc395910f8f022242732c0d5039e066c0488063096212ac25a8e591bda393c1f282db01721c643f6879121ba108c2298e64a1bb1ae48f94e358f1e07fe3ff879c8337066c2478493092e124454b90648337066c25d81430d761af40ff856b0ab511f604d82e101ad11ee03184510f2d07fe0e7819b0122018c25984b720ce02e438a87fd0f3e07fc8de8de883ff02440e7806301721c5c3ff879d0e2a1ff438484af0966035406486b903fe11448e28e4d08f611dc2ed800908f907fe04881cf00c602e438b87ff0f3a1c543fe86fd0ce212dc33c84b30b7212bc06781ff1c9a470c23b41ff8122073c03180b90e321fb43c887170ffe1cac38a87fd0dfa050c35d81ff073e06845d380fd002a001408185a3084201dc8c68d8683ff02440e7806301724674448419b83fe066c69bc6bb0d72125424890ce8337073c0cd81ff0122050c0318a9720ce02e438d87db0f7247c486e86b90d76411404881cf00c602e438b87ff0f3a34dc22d8e35221e0e7c5d6914b1cdd38d622380710122073c03183dd002e38d421f4d378d721aec82287170ffe1e740488d3723ea0e7c5d68d252297369c8a551f58d721aec822910f8e361f6c3dc87170ffe1e740e78091221e22428f8c6bb0cf219c435c8e551cae16e43698caf175a32cc484860b073e32d46ff91a185c20c6a388c06301721c543fe86fd00f2001c38e431b8d72026c14c831b01ad066e24781ff0122018c35d86b9039e1c4483380b90e2e1c6c3ff87db0f3a1ee46969045207e066c887514b8da6397a887c43108ee397a0cdc1ff00c61c442478091039e419c05c903f1a5a1c6c3ed87b9221e066c22d84470e321fb43a280cf07ba005c8a584fb08821674124514b839e123c2a58e6aa07f1c5c3ff872b039e024444886d1207d443e0e7848f21bb37cc6fa84318da6151a0cdc6b90d76411438b87ff0f3a34dc81f819b0da632cc61e8431195e182c2e98cb48337073c24780d5019202440cd503f8e2e1ffc3ce848f012211dc832419b8336397c6d38e088a971b4c2a54d378e2a1ff437e91c29a5b035406486bb0cf219c435c8e551cae16e43698bad196632bc1cf860b1bfe437465a4711839e123c06a80c901221ae425884b51c9a37a416d80b90e2a1c5c3fe87ff0e121cac3ce847700121b4423ecdff23020a6469b829f014907fe0ff8a9720ce124c0488063039e02e454b87190fda1e4438b87ff0f3a1cac38a87fd0f3e073c35d86b91a4a440c2288493082e02443889195223211f430584c49a4b12ec35e85690d76452c448471181221c423cbc4170842109c1ee83e523d2446473041ff88a2124c20b84bb05de024403181cf03fe419c25c80b90e2a1c5c3fe87ff0dfa1cac3cb84fb1a4a34b26f8c0330915349606781990286018c360867d0ce247c40b3816106d605a40c48077037600fc6924d2d8122073c03180b90e361f6c3dc87170ffe1cac06a80c903321ae481f90cd03360a7428181ef235a35aa3cbc7190fda1e4406484510926)) (q (ReplayFast.packedGroup 6 0x1fae35d86430da632d231fc6790ce2395c2dc8e54820f12ec0cd86bd0d7e041432c84890122018c7098e1f1bb6073c16f809b13b202e46f087190fda1c8c08386ed0c7e3872376c1430d76157c28884fb236518fe0e7809100c60b7c2eec0b90e361f6c3dc8430820f066c04d89d91bc20b7c0e7809100c61aec35c80d509660a7470e81ef0da61c74659860b19690416244809100c61774082916f23a20b4425884b5039e39346ff80b90e2e1ffc395879d1a5904160e784890bba182404880630d761ae416880b90e2e1ffc395863f073e2ea45d681a10026041c08286ed174e15dc34b87cd8b4a44343e646ed8b5e47246f4463f8122018c24485dd05a202e438c87ed0e8a1bb431f8dff1a4e01c42d7844708ae10fc1f38dfc8c7f1ae4174914f0c7e167487446ed8122018c35c80c901aa12d40e78de905b602e438a87190ffa1fb43b087450dda167431b864120e20c0c14f908f05320d7483b8dfe8ddb37a403190e521d11776304819b0122018c35d86b91c26073c82284b5229e38543768df722e237848be81f717522eb48e480b90bba2e9c38b86970ffe169439587cd0342200408381050fd51c868828caa8913073c390848922de35d4048806301721c5c3ff872b0e2a1ff43cf86fd033612ec35e86bf0cb2376c2288e0723c2382a244c19b0e421224048806320ce394c0e780b89ca7105c33886790b72419c25d86bd0d7e196422881430d761c5438c87fd0fda1bf43c8874508f613ec2af8da71caa43340368e529cab190c69f4e5389f6050c0318df5219a01e403e800702d2091c1ae81649b4f105c33886790b721aec6f08e1f1c3a23fe36985a3195d1c8624491d1039e114404880630e420b5c05c87150e2e1ff43ff86fd0e56381a460c09100c6066c16b80b90e321fb43c887170ffe1cac38a87fd0dfa09fc0a186bb22e222740d080fd002a0014081842100ee46346b84721833645f4460848908a2024403186b90172349c89582e911fe1c82693c09100c602e438c87ed0e8a1c5c3ff872b0e2a1ff43b086fd0d72377438880790b3a001400386350342091c32083af060523060cd8df722560ba44604489839e066c693916f091235d4228809100c602e438a87170e321ff43ff87ed0dfa1cac3c88da71c0f0e7c04880631ca5376e35d86b922e2387c5d48bad0c1a2eaa6d3c4bb0d7a1afc32c86bb0d7237dc7058643196a32c4369861b1c1237642578e008913073c2444a4b9c3a140c6b8448989620354228809100c61ae452584b1096e349c8b784510336024403184891c11349e0e78d269a7f1aec35c8cb51962186c6564d278336349c8338d3f04fe024403180b9082e19c433c85b909761af435f865908a2376c6d38df31bea12bc1cf91e32232477a6edc27f20ce369c8b18df49b4f024403180b90e2e1ffc39587150ffa1bf40cc871100f2168c0029187034134fe0cd86b901aa032425d8d271b4e0a6414e829f006a105c048806301721c5438c87fd0fda1bf43c88ddb097246c469f8e609bb71aec35c848a9b4f105c33886790b721af435f865921e6382a693c1cf09620354460c4510336024403186b922fa2302525c2d71183230405c44899bee0b4405c91f7078f13f4703419b82860bbc0cd806f22de0b8c1e3848f0912292c854864f2336050c35d8bb9073e0ecc44f91ae9497122424782e3082e1264483918b05160c02483d1231cb112262478493092e124483286ed22910f1e0e783c70912066c171916f00de0bbc048814300c61b44327908301721c643f687231a4e292c35d890694971aec7058e030da603e448580d68da3476436887811122458c5dc48918da239a42538e568f03380c2538dfe8da312ac25a8e4e878f12240cd82e322de02440318781078e35d405c87170e321ffc3f6879d0f22292c36881fd2246224489283e51b4e4702525c09100c6066c8b782e309121e041e38d75017201bc0a186bb1496241e1cf8bad113e1b4c06b80f91cd11e06244819b22de02440318781120a35d405c87170ffe1e742448905033645bc0488ddb03fa12a425791bf1b4e3962482c4b70956399a3c0c489033645bc03189051aea024403180b90e2e1ffc39587811495241604884ab120e380a244c1cf0911229e28c855e8913229c0cd82e30122018c244908301721c643f68723120a4744693c2e322de01bc0a186bb0d722ee42af91cf224634941cf8ba9113e176c8d78e4c9a4b13ec0318dff0a2235b4703810302ea05225dcc6bb0d7239547048e71208a0e7c6938e5e920b024403188a703360b8c244908301722ee445391cd03351226453819b22de02440318451120a12246ba80b90da31c643f687910e2e1ffc3ce872b033645bc048814300c61aec0fe855f09f6448c21086d1112107f60488e711c1207f46d38e5e8913066c171916f091211440a180630d76157c27d902c89131aec35c8e09232e0e7c2448e5e920b066c8b7809100c624146ba80b917731c6c3ed87b90a8610c4692490583360b8c45386b90c7e167431d864122de150c22884bb0122018c35e85691209122644f8488920b1aec26289051771369e1f28da69ad31aec5d148a7839e066c8b788a71aea024403180b90e361f6c3dc8d690d761ae481f84311cca0e7c5d48bad0bb6186c5d385b51caa12bc7264e659c1212cc6ff4d69839e) (q (ReplayFast.packedGroup 6 0x1aec165839f113a0ecc0cd81430d821af46f98b1115f61e741b083d31b0a0e4c4b1815f021239ac0bd8d5e96230e7c35d867d0ce20dac1be8b6f079a370252cc2cb073e1aec5d185430d7a159a327c10507660b2c0cf849f0932066c1cf864f23724752327c27f0d821aec35f8e5f21be0b1469e82a314b10416165819f091e04140a186bb0cfa19c435c91d1073e37b43278e4f208a396424d91cb22260d841b98afa8c9f067c0828499093e39648dc8e668767067c247810503360ecc175864f2332126470a43b38336067c0a186c10cfa19c435e83b31c26041c24d8e1d21aa0f5c464c3730f3b423c58843b3833e066c24c849f1c2a46e470e42cb833e066c0a186c10cfa19c435e82cb23360d9431f84a1093a41bc04d89d90da20ecc1eb90ab21aa1c9e1b983cd16211b4635d86b9219d18fe36086bb0cfa19c435e8e0b013627641eb8dc31cde0f340be8b1112e612261c1836a86cb434c70f42cb833e07f4165913d08ea126c80e8e088597127c8d191b91c1107f6247912b229e46920cfc19f039e0244031848905a223220cfc19f020a073c0488063091207f48b782d101721c6c3ed87b90e321fb43918e031bf60b2c3688dff06ca152e03784650b6a110a1b2ce0b09f634942a58bb885970b2c0fe819f039e12240cd82d102861b0435e83650863423c1eb8b1086cb45bc04886bb06ba0d946dd8d6d0abe040c87742cb83fa45bc0828e03039e0244031848905a202e438b87ff0f3a129470083e508ed067e08281cf0122018c24481fd05a202e438b87ff0e56067c175916f0d72380c255909283fb073c244809100c60b2c83380b90e2a1c5c38c87fd0ffe1fb437e87610e561d140fe8431020a09fc36890670d761ae41cf8ba9224618fc390d12f1be918fe0e78091073e068400280fd0d7622745d6814300c641dc872807506ba32b40b4815f21ed10c60fe81cf0122018c165906701721c6c3ed87b90e321fb4391863f1bea46d42188df28c7f07f408281cf0122018c165906701721c543fe87610912066c35d86b90e4e2f2404d863f0e42033406a859d1832374c6568cb30c1632d483885d3053e10fc01a829a995b1aec35c861b0c26394c5d44c198122018c05c87150ffa1bf472b8ddb204201e472584591cdd2f260fe82cb0912066c36086bb0d7a382c89e847523562ee436983d722fd1c9e35d86bd0d7e1ae470186591cd21c842ce91111a7d1c8604d80b90e2a1ff43b086b908fa1c741ae81ef211e0a6c14f82fc8c7f026c24486b90c7d07f60e7809100c60b2c83380b90e2e1ffc39581fd033f0e7c048819e86070a6c14f907083fb0b2c0e7809100c6419c05c871b0fb61ee438c87ed0f2207f46fa8ddd060647943938df2860703546e241fd833604141658c190ce219e420b85b9039e0244031906701721c643f687450e2a1ff43b0848902861ae40fe8cad013644fc06087210c8241c4181829f211e0a6c1ae81ef048d1c863388679082e16e435d86b91792168c3908d3e9793066c0828c19082e024403180b90e2a1ff437e8bc91a4f11ac26a4cad882e1aec705913b0b462e9c1e08cae83fb066c08282cb183219c433c84170b72073c048806320ce02e438b87ff0f3a122435c80c901aa12a40fe863f853a18fc14c41fd9c1607f42d19166983319c433c84170b721aec35e86bf0d7237b432c8e690b461c8465648c180c602e438c87ed0e8a1c543fe87610d7241dc8e483b718310b2e0e782cb05ae024403188c88ddb192c31a42cb891204140cd86b90dda12ac6e382cb039e349c223864b0c76030426a46ed8912041435c8ded1c060b6c04d82e9053a0a640e7863f83de0a7c6fe4489820a066c70b809100c6073c31f8e1f05be02e438b87190e361ffc3f687db0e561e7439187b90912384c08386ed22de43646fb46ed894e387c0e78de10dda10c470e44898336073c04880630c7e387c16f80b90e321fb43c88105118245bc24448c19c3e385c6d384a923c918fe0cd81051c2e1ae4255863f05d6454a31fc1050336385c25581cf0122018c8be80b90e2e1ffc395863f1c26453c8b8819e8c7f066c0e781051c2e371c244cdf71182114c70d410582861aec33e86710d7204142478493092e124469b9065235218fc82290d51bd6122480e463f8926124469b91b91c9912261b98d7d073e0d8457d41078d761ae486841058976066c35e86bf020a196424480910286018c35d81070c7e381c8b78d75039e02e438c87ed0e4634b432187eb17562ee41cf8d250abd34b60828e0722de35d404880630912073c05c87170ffe1e743958d2c9c0f073c08290670122018c05c87150ffa1d8408384bb03361af435f86590d76381c3218cb51756394e1d883029c0f0414833809100c602e438a87fd0dfa376c03c845b1cdd376e048806301721c5c3ff872b000a067231fc107020a18fc8b78d75039e024403180b90e361f6c3dc87170ffe1e74395916f0976066c35e86bf020a19642448ddb09662ee42188d2c9bb71aec72b8dff0c860e7c5d5463f839e041408390670912041425d819b0d7a1afc32c863f0966035406486b91bb60a7414c81ef053e37f46fa87eb1be537f6048806301721c643f6874520e6091c1ae908e9bb7024403180b90e2e1ffc3ce872b0976066c35e86bf020a19642448bb90fd634b68328d2d1c15) (ReplayFast.packedGroup 6 0x1eec3a49165020a018c8728d8e8e030b7c35d814308f6157c27d84170786419c338867b0e0241d428c4701882e0c0408280631b4236346cc86e70b460f9415784291b161e540f887bb0e92092223dc671078619e420b85b920ce0b7c082814300c61aec35c889d08f611d404e848d00660f741f490611b2a36846cf9115089a1284369842312421e443f687190172036c0cd90df1a5111ee33883c30cf2105c2dc906705be041405881430cfa19ec180847b0f0241d40d583730a3a0b842ee8093120a176c88c8e5f1afa1b4c38049058d7602640a181af01fa41d4082889d1b0e43346fa8361225222460718dc28f0319c433c84170b7204140a18d9b1b4236346cf86e701f21b4c2d1809b05c2247c06b447b8786105c1808105113a419c16f80b10286018c35d867d0ce2039c3c0809920ea06bc0d5837301fa042c17085dd120a024c05c87190fda1e44391847b1732140c85a478181ce105c18081051b4236346cc85a3033d06ae36086bb03551b9e0828db485bf098c08282df113e227406a80c9078602c40a186bb0d72419c3738891179241d40d7803101fa042c14e87810bb63064822918b1c9d3066483819b094e39325e4cd9b094e365a44fc0d50192041405881430d761ae425491bf095e366c72c81af0bb600c414e8e028dcf19c41e18679082e16e416f80d5020a050c33d86e7231639a46cd8ded1cce168c83a86d31afe1474380c503193d1b9e082889d0786419c06a80c90162050c35d867d0ce21ae43809075035e0dcc01880fd02160a7448380e30bba370c2ed8db88bbb19c433c84170b72382437385dc8e03123c06a80c9020a02c435c8da11b1a36648a8809523020a7469481ef01b646b216fc263020a0b7c44f889d0786419c380489f81aa033c06481050162050c8e291af095e227c2ed8e4c8e03039c24780d50192050c03186bb0d721c0483a81af006203f4085829d120e11d4822913d1bd235ec6ac809306c205b485d4907891e04140588063120e024c05c87190fda1c8c5cc85db1bd635f457d8d5a9733018c6c38d6115f637d2483c48f01aa03240318073120e37746b6809506c202e485f91368e03039c24780d50192041405880630d761ae46cb8da1208a45446cc82af23020a6404a8d8b1a520a7c05c803f21fe029216fc3c305be098c25cc0d50d72032435d8143035e00c414e810b01fa41d408280b10cfa19c41b984b9095e1c045b7c1d31b0e35f4390c5db1ad91c066ba80e7091e041405880630e021b9c04980b90e321fb4391872100c6168c6c38d6115f70d8489a4701882e19c433c85b901ce123c06a80c900c6067c7308deb120e35f46ad81f701261c0225cc4170d72032435d8143035e00cc25d848b09712416082889d082e19c433c85b91aea018c7388e091be636146af80930b4607dc380c36102da42e45ae46e79c16168c6ee45dd9c1637746b686d306c22d7216fc0e7091e041405880631b420b7c373916f21664544257889d0bba367a373c1051b420b7c22880e7091e02c46c685a30dce4544257864e8dcf041403191810dce34a2327c1051b4236342d184170ce219e42dc82df01ce12ec2478063113a12e46cf86d3124202e438c87ed0f22467a1e1ca970516066c08281430d7619c433d80c9091e12c425b84b5113a2bec3278d9b120a396483a81af012a35fc28e80fd0a0632445cc83c30e012bee08284b7113a12d424780c90516066c1728063113e024c16b80b90e2a1ff437e8b6e8c9f041425b889d096a12c424780c90516066c17281430d7619c433d864f120e366472f809305ae41d40d78d7d0a3a03f42818c9117321c061e091288c9f1c048b78105096e227424780cf01920a2c0cd82e50286018c35d864f20ea06bc01880fd02162bec2ce8dd9033e1e4c16b87db1c1235b46a78725174f140c6e84afb8cfa19c412b825f06d9193e380916f020a12dc44e848f0516066c1728d8f05ae193a380c105096e2274258848f01920a2c0cd82e502861aec57d8deb120e366472f82db01261c0257dc105096e227424780c905ca050c35d86b9174e06bc018829d15f62ee616b82db1bb92bee145819b05ca1ae457d4ba7820a12dc44e848f0516066c17286b91b1a0b6c57dd1f3033d06ae04c81ab035e00940858afb01ad2dbe082814300c61aec6cb9075035e35ec0858d59162300f40b680748e0341d40d78d7d01fa0d843804afb81e2070252cc42112c7426437e428b89560a2a44fc10502861aec35c8d97113e37fa483c10502861aec35c8d991c02227e86b81ae913b074c0eb8d8520ea367a327c09508a2018c35c819f098302e42ce87150c6e1ff432084c0833f018c04a90b71bb1041608280e501c636b41318143020a036435d8963073e227c44e80e7033e039406d864f14b2035c33e8671120d296635d8bad0d722ea433c8671094e16e45d3861b1c71258e08280e521b6041406d80e31a55241e1858b610f39193e35d86b91c2e39a469c839f22c62ea473385db1cb212bc483419f833e12ac14581050597039486d419f820a066e07380e51c2e09dc7164105833e066c36086bb0d7a1ae4165810506ca0e7c5d48bad0c420f5c6e183b3879a2dba082c10507660bac8c843b38c9e0ecc165819b02861b0435d867d0ce21af41cf896307ae1e745b78373079a43546db496394b2))))) (q (q (q (ReplayFast.packedGroup 6 0x1c543a080b921ca124c2ce86ed1b3500e608280b100fa00e48b786e720ea2dbc03e803922de1b9c35d8099028606bc0858147059641d408280b105be35d40a5806300e61b0435e819b20ca35f46ad8e01007a05b40498d47017218841eb90ab079a063c4c0419b80fa00e48b786e70d7602640a181af0216051c1659075020a02c416f8d7500c601cc36086bd012a17740cd80b9093a35840b683d71b86063c1e6897283370414058916f0bba018c38a87fd0dfa066c2ed8b111a9d066e38a87fd0dfa018c5888d608073052c03e814720ce00e483a819f028e01f40a5906700721aec04c8143035e042c16590750da201f48338147029600e483a867d0ce20dcc0cd827f06060d9424e863e860724a404a86bb0132050c0d7810b01fa0b2c83a806301721c643f6872306060254031829f211e41ca181c0631ae2354c57d8de083371aec04c8143035e042c07e907511220c2201cc105028636843738d911b32365c6c68095093a00e40e9889d21aa358a01cc0e50136041405880630d7202e438a87190e361ff43f687db0dfa1d143dc80391ac60d8423e82470c1607bc181403981ca04140a190d51b3e1b4c01c81091a86446c0bd8d9c807301c404d810500c6066c14080751b1600e40208201006e0f9c6ca419b820a050c86a8d9f00e205a40b084fb0a91052e03e8147020a02c40a5916f0dce41d416582df16de1b9c35d8099028606bc08590751aea105c18080630862066c7008d7d1ab6024c01e816d01721c543fe86fd224a01da0cdc6bb028641d420b86710cf6229c6ba8063012a02e438a87fd0e5e1bf408280b120ea177435d8099028606bc08584a90336176c8aa8dc30e030f340f144318dce1aec04c8143035e042c07e9075082e0c0408280b100c610c404a80b90e321fb439185dd0e02176c8668dd11ac11c060318d4f174e38222eec7211b0d10c60318e011afa356c72f809302da140c8f542df9c2a37dc2ed8e1e8297105c03e8147020a419c0a5907505be22741e184b9113d0b7e0a3807d20ce052c35d8099028606bc08580fd006219c483a82cb082e19ec38088a700fa419c0a3814b013241d416586bb028606bc01880fd02161c0420b830100c6230405c87190fda1c8c218807d028e419c0a5907511821aec04c8143035e03f433e867106e60b2c20b830105be1774494829f0f01230633d8671082e147433c85b9012a39846be8e5f2232140c4814781882e19c433c85b900c6241483990710b4643ec1d7847c8bbb38548c48d711496025489442df8296026483a82cb0d76050c0d7803101fa042c38084170602018c16f85dd0f02024c8ba47018d72035414e89068297105c18081051b4236646c6814b039236220a5c5a3012a04146c880e500c61c740f8916b1b1501f60a591d100f9067e0e981c91acd01f60a5814700fa1c0483a819e8f1b0d840a7419f8cfa19c41b98147033d13066bd84c11ab11c068be810502861aec6c88d991b2e363407287010abe14446b18d9d0e4b074c8d34701820a365c8a78d8f03ee02c404a8d9101ca018c35d86b9113a367c86591c9118218d4320907105062eb203ec14b23a2052c20b807d20ea0f0c0a382cb0d7602640a181af021645f48a282e905be1b466f58d7d1ab613061b0816d21110f0e08281430d7619c433d88a711390b7e1f28499012a45f435d8099028606bc08580fd20ea018c05c87150e2e1c643fe87ff0fda1bf437487230e8a0b7c1e184319ad635348938dd087871aec04c8143035e042c07e907500c607dc00c803d1a820d8483b42df8d7602640a181af021641d46a78d6d0786377203ec14b020a36648e883e50932051c0828d9101ca0b7c6ce86bb0286157c27d810500c6114c210878d0ffa1bf403e817d1b110b7e0828d8d228a0ba46c781f70932025416880e500c61ae444e80b90e3a1c542ce87fd0c6a1e7c320864b22e6366a0a5c14701aa032435d8143029606bc0189075019e0b7c2d8843088f70b5c1688df6886319f4338825704ce0db20cdc19b00c6353c6b68e03007a383a1e1c16d22350b7e0a3814b20ea06ae33e867106e6067e36086bd0861052e08284b7113a12ac0cd84b5091e035403186b91b2236646cd8d9705a202540cf84510981051e1e181430d761ae416f814722de0b8c0d591030dcd051e16f810502861aec35c847b028e0274822848d1b2e00cc0d7414788f60f0c83382df020a02c40a180630d7619f43388701013241d40d781ab06e6009401980fd02160b840a3855f09f60c2436885db1bd639346be8d5b03ee0d840b68e5d02961c943ed8747049e13d42ce8e3f08c210fa368d0751c0235b40e988908613018c6c38e0b1bea074c1b090811731051e17086bb0132050c0d7810b01fa41d408280b100c622743c08891227a1b446f58d7d1ab607dc369836102da2c240a382830e4a293c3ed83090e8e2d94305824e91231aec04c8143035e042c07e9075020a02c40318095093a176c6ee8d4f1ada05b41b081470e4a1f6c38d80b901c636a23c0c105113a1aec04c8143035e042c07e907500c6382c7388b990126466c39287db0e36224405c4701820a050c35c8d970dce01c404d82e105320c4c06b447b8786419c16f81050286018c35d86b908f6157c27d870108ea0274246803500660f748308da11b1a445425084290f2a) (ReplayFast.packedGroup 6 0xa2c68c8105092202e438c87ed0e8a041c12781ef03ee0a74681410785ca4372009c0390026041c67a82651b2504660a88118820f004c08386bd0d820f5c134916f0601041e00980390342041c0098261035506be2198518835745bc01c86bb0d72348c8038d02820f004c17186b9020e12dc8bd41a184c23452083c013020e09840d04107802645bc14582610072041c68140138026364c01c827b19e9062e029901e829f0ec459b4027854e037c8394013829e004c01381dd0355009e35e86c100260f5c0138039035e341c6f08dad06ca387c70e80670315053e35e86c100260f5c013917d039e02440a78deb1c2a39846dc8067079a03a40f487350fb61c6c3b380b9182635e20a7c013004e0c240a781af03fa36c401c911c83fb45f40e78091079a03a40fe8df5225a07a439a87db0e3602e403290eb21aa35aa0fec0e9079a073c048806703fa12746df41fd80ce03a41e681cf01221aec0fe855f09f607a439987350fda1f6c391871b017212648e381030f1907f6033809b0d7203548df8299053e41aa0d7c6bd0d82004c1eb8027060600e435d8d2319f2426c68f414f8d7a1b041eb917d039e024401c86bb1a0e37846d683651c3e019c0c58e1d035e07f42ad855f09f615ac16c831b21aa35c48c48103211a053a18dc6710cf6384c28c85a321c643b412442d981361ae40f781f105360ad46e5424980ce09220fec0671b5a026c35c80d5095212cc14e8e171c2607bc07582d8835f019c0e780910d7634c406e80b90e321fb43c881af01aa157c27d84a31ae2435487041af81361b0435f86b9213a0a620c5d17d039e024435d867d0ce21b4c0d7879d17fa0dcc0c589ad03c2151c05c8d830f71009e00986b906120ba48a386bf0d821ae404d82e905320a7410082c9004e0a7c13f917d039e024401c81fd063612dc06b80ef0766341a18dc6bd0d820f5c8be81cf01220c6c18183b38072340467c90f900ce0f34839431b80721aec35e8d0701de035c255856917ee2e8c1d88ca4861b1c6c05c43098d7a1b0400983d706020c0e13d81ae860300e435d8d031a0e33e41cf83b2835f1b0433e86710d7a0dac0cfc3d30f3901f602680ef2161004e35c8013018a03440e1807d1b32363404a806705b645746da8da1055e460414c849d1b1634a414f8045014a03746c4407d80fa00e468a82751c5101f60cf906700fa0abc8c08279012200e46808d2319f233f46758067093a011406e910080fb19f433881af06e6067c03e41af833e004c0ee8279034300e43608d231a3e458c6819181037a368a0cfd15d002501f613c80391a060e7c03e4013a2c202440cf80130d72026c170829d004e0a6414f9181055e073c0d782df04f200e40d08d1485bf03e425380d6834300e4691849d1a02019c0d041af80261ae404d82e1053a009c157918105320a7c0cf8091039e09e418090eb034206bc165c0f90952035a0d7c6710cf216e401c86bb1a02348c68888ff1a3d067e00986b901360b8414e80390cfa19c433d82cb096e12d40cf8d9f1b2e33d46c681af06e6358c28e83610a062ca20cfc013059612d40cf42cb8d72026c170829d004e0c6c31d419f8122067c14586b90026026c1708299053e0a748c082af04fe43ac72391a5034206bc338867d06e61aec5c48c6d07822caa0d7c031004e19f4338867b04ea0dac2898166834300e46808d1919fa33ac16d804501c202968bc80a48027004c0cf81cf1b69067e0e78e471139050e35d86710cf6229a03ec0390d72340467991db1a45004e03e8013028636d20cdc0330825052e18580d6828f0c3406b414384f200e435d86b91a2a401c691401385162ee40a18d9b1b1203ac0098a9682872a5c145807d096e041e1cf86bd0ad235a2082c03919f203ac68c407d8072340c13a8dfa802712d487584b7091e42cc05c807d020a004c1ae879c8027123c25a90eb01721c643f6874501920b9400991571b19004e33e867100260dac3ce4013891e12d487580b90e321fb43a287170ffe1cac01c839f002609d41238d008027004c0d041058d7a1b0413b83d480fb1c6c3ed87b9091e37fc70483c70a8900e60a381050d761ae401c809d00fa01bc8b7847b2332041c8db889c820f1ae435d9045013a04140a181070336365a083c6b90d7602740a1814b020e066e6f881ae820f04140a180630d7636446b190b31b42039425080b90e321fb43c8810723d20f741f48d95089a108427d85030abe367a0a5c1050286018c83a8d912166368407284a101721c5438c87fd0fda1bf43c8810723d200cc1ee83e91b2a0104226918e820f04146d08d910d7a1afc25284af1b3619643f58d9e80fb1ae435d8039208a04140a1806300fa02cc05b889d095e157c8f483c309f60f741f490751b2a365c722804114b201e203ec14722fa1ae435d8039208a027423a8105028601f40838d971bd2039483a81af0216130203ec147007245f403e86b90d76411404e81430cfa19c433d814b20ea06bc1b98033091a12e425284af1afe37b47348e670a3a0d8436985031681052e8be807d08ea04140318da11b22363488a84a101ca052c8f483e91b2a113438886f1001e09220a5c105094a12bc3278d9a80fb1ae435d9045020a050c03184b1225647a401983e920c236546c88d971b1a42cc6c78041089a039403c86fd0ffa)) (q (ReplayFast.packedGroup 6 0xc6a5d6c4ad175932d60e390c1029932ce19b83ab06a90dee351837b07650aee15d80f1216132b625b9026994b15bc2c84c198bb61efa1c8c391182704a41aa4bfd845a0d4a5fbc4e3088504e608581a6826704e400f8132979317ec3674bb9896e18f25d6c3ef07b12e9e2c78ba38da21f5a20ac6d70d9d102e205802308292e6602c83e908192dbe310834696231a041e84afb811e024c1554a9784760d62532c38b06b52966354836c94970e8c11a835a93b31b842b149218dba1b3a483c08b032d132e36e84cb0ad524161d186ce92070cdc1ab48ff87460d523abc5dd0ead23263bd83230c452306354815906d9229e2bd83bc913f1b7c18f83da913b1fc435948918afe15f401b45e3812a024c2f142ab85ee0aaa402c32b07410a5e10082969003025404987f48fff1ea43eb47fd86220f4a3fac5710bc91fb60798059015d1fae21187e992c601e23f3c58107791f763ed8fcd08b23f1a3edc44d08a63f222abc55709c610c23ecc1d90222069a3c0c0a10f0207923e9c3cd03920a2a3e8c4e30a9a10c23aec3e70a221d723b5c5fd0ed51f3e02c90b08f9700fc03c426f8b1209ba3e2c3f307e21a123e1c3ab06a5126e29f849a8f7b0fb420647bb857642c23dcc2791d7d073e8c981ce8f6707c41409087048d1ec619b83528f5f125433247ab8076115c3d3c07722d2028a3cec1dd02bd1e6e32b84d68f23036c01d80748f1b04c409c810d06a51e2e31e863b0f131604220478587be10823c1c10902cd1e0688b87308eff0fb420847738966144418d476b8af611023b0c5fb08811d7e89981e48ebb12cc184473b89be1cea32ac4a70611194632a86510d9d1d6627f81e522be05223a7c66521291d3628785aa8e9301e484383c88e8b44c403c4741896a1cfe1f383d88e7b1a2c343839a8e77128c3b543e387c6163a39ac5ff05810b0e084815e857f0b0c36682be8e570f9c23084108e4f1e7c25f47238062044c1aa823e8e4344c403a471d87ce104238cc0f309a90b162ff82c4855f024c15081f3055d0fb61f683eb0d0907460e8866486e30b3c06f8045054e1c621b4c3690cee0dc238dd0ed0845029603380a484eb018c13a42af859a0aba38cc08f218d009e04780268e2f019c38e447d80ce11f22d5c0710b551c5602781348de301a43784711838e42b228ac5150a2d1bce09590288ddf039c8eb46ed892a1312212c54308490b7e03882de8dd7071c71246e98926465203cc06300f101d6031807480f7018c03d407780c601da123c067048d0a260498288833b02440ce442380d2108a050c08f014111e604a8478884301a4210442980d210a2213c069084d092e033824a849b019c126414980ca05220a6c065029911de04a84768147023c05140a7811e029a146c09305191b9e3fa87ce8dcb1fd43d746d18fea1f0a35fc8010eb1123e3f6848e8d6f1fb439e46658ffa410216bc7fd05ad193e3fe879a8c7f1e2c3c446218f161dca2fcc78b0ebd17de3de87aa8beb1f9c3ec45f38fce1f422f8c7e70f89128e40284a28bbb20143e945db900a1f2a2cdc7850fb9152e3c287b28a831e143d3453f8f761cfa29ec7db0f7114ee3ed87b089831f6c39a439f8ffe0e7a25cc7ff0e75128e3f4866480331bcc00c449b8dde0062247c6eb00310e7e374801885af1b9400c428b81c6018c14541cf873e073c16b83c48793019c1e4448d894e152a242c09d09090d5e345835686b31a2c1ac4487813a121a245c09d091511ee35c85f284af01bc12b429d81360a7214ac09b05290a5e04d82968533026c14c44458136406214dc09b0535110e35d853c88831ae42fb443f8d7614fa21ec6bb0a8110c635d853a87b301c421f415f80da057a0b2c06d02c9059e0368166811b01ac04640ad812e02b20b1c06d02c50586036816087a31a242cd43c78d7217d21e1c6b90bf10ef635c85f086ab1a2c1aa435b8d160d6a1a9c68b06a50ece34386b6835302640d441a78132069a1b2c07108810c6e0388442861301c421e430387de40da180c06f20090b6601c8d1c855f1d34144428ba2da01d213ac45b23a509be2c3803684cb1f9c3ae425f80aa02ba127c0e5223507f616880e9079a0bf20f7d0c50e9d06b603884448357156c2ae84e30a8106863dd8782833f0b6c03381cf077a41dc3a287ed0efd02c61ec86c707a1029683b82832145004e00980a5016219f4338907506da1af4360819e8173023c06f82a7008a0282058c013014a02e401c8d1504ca37ac1378dd503e245f483a8d7d00ca0d8412387410ffa1d8433e867106e638540cc80b10d821af41eb8db901d20f3457982fd05060a7c4948e00817309ec05c41078032429c3a440b9a0ea026401c86c10cfa19c435e8d0705a20f5c67c80b913b21c9a05cc09520ea00e468390f919e633e403281d3079a041c67780ff02d602e40ed8d1f0936424205cc03920ea33cc03280950d76078c39987350fda1f6c391871b029202e427d848f0936157c68f41078072340c68386c10d761afc0d68ceb058a0a8c53240a58072029412f82611a150416019801f08da1042052c013014a09d436086bd07aa004c83a867d0ce22322052c199016241d404c80391a02345467c8cf300ce0b6c04a81c906c20414691849d0bb6340c49482af23020a7c67e8ceb01ba01140524105812a019c01c86b905ca) (ReplayFast.packedGroup 6 0x166c05e8447019e13542b080cb00e201ac006809f0286399c73b844b1ce900362cd80bd088e033c26a807100de01ac014801b001a3aac2258e531d5100362cd80bd088e033c26a8e890019189e25c8762813f02f4740400d80e201ac32b864b001a027c76485a31d9d027e038806b0896189c75a400d80e201ac32b864b001a3acc2258eb4801b027c047807100da01ac03082cf1a86189c7648e8f1d323b3c2808173038e128467c800d002a10a2313c06b013e350c038806d0896011c7488e9b02e6071c3c082a704e23a8a2cdc0bd088e033c26a86410ac2032c038806f00da01ac03080291da6346c74a8eaf1d3e071c7338e79011e03747628ecd07be195c3258eb91c723b7c16784a122ee1c7c0ff859b0c4e176424384771dad3b1605e84471d03033c26a80290036394a733c0bd003602bc8838d898c061b3a0a1c07100d6346c687844b1a19032e06780cb00e201b40a14911a23e1ca2487c02900361a24208490d888e033c05e807100d63b7476a844f1db6159c36e84d48ab73b142ad8911088e033c05e806f00d614ac7338eaf1d123b3422484031db2243426c8d890b7638e44874e678ab624442958ec5088e00a400d840d089a114422380cf017a01bc7fb8fa71cce3a0426c4ec58ab6244422380cf017a01c40358e890a563b4c7fa845708063ff448685c909b13afe3f8876d0e513916038806f1f5639147d44e839f1a116c7c548338a9a20ca73ec06b00e239f474184471e4e11647428f229d03168c2e1890e9cfb111c73e844d08a600a400d840d1e4939f60358e7d08963a04744c4471d0b00a400d840c9cfb01ac7424e7389461fba738c1730a0220c2006c79321e240ec87a800d029139be33f86730a3108860f882cf007e038c0b886eb00ea0d7c37e86ff0692428425c82211c9a0922735c2771fa139a60368f4d02e23dea733cff71b123fea732c76d069539862268fd89c17111c7054e5f80e201b4796816d1e1139766e386b49cb31a3c36a4cb586c20b6c65a4dfb83e237ea300c029003618042074e5787ca11da72ac0cb004a417a729c5c90821393e3b683469c9b15bc2c74d7b9af61ad23f5c2170b29005e7148ebc800f005c00387ea9c97137c8284e47874a0c641ed4e2988a2115c7eb4e1f8dfa426421048d38c0a1b3a2adce291c3e234c2ad807100d63b742288ffe91a717544694e2980e201b42ea855b0a3638a2722c07100de01ac227845b1d5538a6469851f11f9387e70f83991c5138fe5b78ca49c7301c40358edf0b463b4a716c06d06c23d32714ce1f019e02f4038806f00da01ac2ea827704e217142e884d91c523b647a68faf1ffa3e3c7bd8fd102e2234c167880d1076106c3884e299c5220d20bdc06f00da01ac7168e8902f63c02716c06f00d605d40b78e7c9c5314b44694e1f80d6156c762855b1c3d389634b861309b5387e03680710a363fb47f18f4108a614042ea88ce8ab7033c065807100da15742ad86a109c6146270ec06d1c2638740ba817d1e553876709806d1c373cfc0b88f709c27384c036806b1c2f3b0c0b98e8c9c2b05ac7464e1380d63a5a707ce0f02e205dc7814e0f9e0e05b47954e0b819e02f42694e079fc6168c7f84e038eda0d226e5cdcb102d37fe302823b16232c441a94dfd80de01b419b836e9b13033c05e8d889bf70b3c38b46f18de209226fbc3df089610826fac1f11be70b741244745897e1d143d1404d809a03bc0464df1896a0f626f6c581078537ae1f484848a6f14dc82f4de980ca07543bb4de189ca37761fb86849bb7158c68584c68bd712c42f583f7090d37564ea811f1269374e014801b0996103a6e8c06d00d6063a6e5c11f1089371e3f887c10b1d37162b8857718f5370e35486849b831b8481e43858d460e141d94dbf880636ee2b8858e9b731aa428b4db786f232ca6dac4e308622eb428e4db18cba1ac26d6c6a90a252e9e3068571174e177a204c60b0aee177a203c407081200da0cdc01f03351e2604e809b0f1136a617786469b4f3a9c7ca844d1f2d1b4636887e29b4715c42c88b6f96de1f226cfc0970136181411d82c69b3b025c04d83111b3708b415f4d95845a0d6a6c9c3b30192031c04e809b0ce61a7c6be4d9187460d4a6c5c09d013210fa6c4c64b09b1361e6b8884e9b0b022c0ca4d838c021b3a6bfc217125535f622083c30bf618f26bdc7f10eda188a6bcc52f023e415a6bac5f10ee106fe04b8099037d06be35281ae9ae30e9c6ac48478fe21db449548199032047c4234d678752359a6b5c3991aa535a62b885909acf08b416349058d1624126b1c09d01323586271843c9abf0e9c0de4d5b874e0f526acc097013206f26a9c6a10765353e1d287fc8413082410586849a9b024c1668776815f441c1d680ae85af019c0f882d69a8f0b6c0eb90f49a87037c0748e729a8307c410d4d3f82560d6a158c0f1056242c269ecfdb08ae3f9a69ccf1f08ae3c7269bc4b5063534c632b8d2d894e1352695c201052934a6028808c9a4b1654691d0150d61347e21680369a1701b46854d1d8ae2164a68cc7ff0bc134563238d118dee1fda2a5c5330a961c1a685c0710a35341e01d80a29a07116c22b8f449a0316dc12b4cfd873e1bfa67cc06523d533d606180c10c7507be16682fd03de0a1a679c2cd03e60a841444cef83b204440b34ceb8966))) (q (q (ReplayFast.packedGroup 6 0x1ece3248d110d691e660bb803d0fa51e0e0b28783032d1d8e15081fc8de312c417485ef0c71001e00386f08eab016c09b47218a42137c28446998d3a1a4c34c8cde8e2314dc625860b189d14de309860d188d045e08b85368df7422c0a6463783e20b6c1234635809e04240c381308c03076c09c45858b0a00da066c68f019917062d78df0883303dc238808c85af0ea46ff424f875a1b746c442218c6a035431b41a989721d0a0b7c05308de02320a2c6910ade371c35841439ce61ac204fc5a31be50036006809f00da050c229844d1d123d120a1c06d00d6111c74a844b1d0a3a3a066c6fb0da9032e3a1824680eb14e40d44039850e1d546a6400d801a046c6e880cd013e032c2288453007201bc7d7800d02da05bc800856b013e114422987b30ec500e6066800d019605b404f811b00da01ac0c7816f05ae00e4419883080730034065816d013e01ac08d806d031e2034226845300de018420c80391f4e1e647bb87db01c6071c40a4039813e106420e800d019605b4035811b00da063c406844708a611341108039028601bc030860100ea3b9c7b280db04ee3dac12782cf0dfa42843328145049901d601e81c701c601d216bc447013e114c2268e851ff105be2a185031a1620c2066c447019e02f4269800d019605b404f845108a6050c41a806f1f5e0e0c71688888197027c16b844b089e01ac0658e891d95032e00682d7013e05bc280811b088e01c4036806b031e20c428d80cb106a1534066890f0c02395408d81b9102d03362258447019e0334037806b1d5214ac42085c11076168c3888ece8b83033c05e85c109a90b5e006811b00da01ac16b818f105d0b5e035800d02d63a7a0a1c06b05ae027c74481431d85180630080cf017a006c26984d5015e248216bce89013e11342298fda81ff0bdc1e7409f80e21c847b6809f04ee3da204fc00d00e21c847b6809f00e201b479680ff0236397c0378f63049e1bf401e84471d0a3dd41fe82711ebe204416b4815849e0b3c83647ad8d261eb428247218392027c006817701c600f440a87210e65205604f800d02ee038c0f2409f80e201ac006809f1da5204e04981f7073d1d7e06e80a2813f111c014801b00e201ac27a809e8e23192c31e407582e21d7c03a46f58fee1ad2261c6f50985166e0f882468ab7184c2d241d582863af422c8fd68287114c2258eba801b00342a18d0b00de01b4035855b0b36050c0ea8711093e205475c8ed91d2a3abc07682cf0a06204c1388de91d4a41fc0f888c386c2091a40ac7110a86342c27e88148e2301c403585431a1601b476988c31d2107560a185431a1601c403681d50e22116c7a388c389fe20562b288fc8e2301c4722854300da3ff47e68f49092a0b3c1388e830aca3de440a871083ab150c685806f00da114c2288faf1e9a3f44734849f00c207542818813101f0394167866519f21bf400280748b37382c00685430b361b742b347dd8d8e159a392c6e10acd156e00685431a1601c4036806b04ee156c75e8e8d1d8606547388e968ab7150c685807100da01ac2ad8fe11e7613fc0ba81951061156e2a18d0b00da01ac2298f3f0a06065470d8830828701c40a1855b08a615862288fe68ab73f840f5c45b1fbd003673e855b001a07ac22884530e4a158413b8fe68ac3111c22684530442158401c80cd017a01b4035802500361e6430086cf04ee065432b87dd064a0e9c1d1812e8fbb009400d83a9075a04ba3ccc2771fb51c96006855b0ac215ac00681eb08a61134037806d1d8a3ddc7a28fa70dd61f6a22ec217069635d42ca4221921e390a0f5c55b001a15842b5800d00da01c43928f491ef205c40718fe104423fd4020807500da01c47a48f79038e05c40718703098207ac13b83cd1f99088603680710e4a3d240068f7900de3eac7f084bb07f609c422e8f8d0f321f043b6827704423f32300c0cf017a180426a4725801a11642ad859b0fba1c94038806f00da3dd47a186eb1f451f7632b80710fba1c962e48dd28b3702f422380cf09a91586038859b0ec61c94407856104ee3f3a407c07104ee3f2c22d8fcc8ec7114422987630ac239ac7f347639fda09dc7e9459b8dba111c06780bd00de166c22884530ec61ecc26a90008f6701b42b08f7b1e9a1bae1b086ea8ec73ec42b08fae8b3701c403787250b363eb42b08e448e4b3f847f1845b0ac23f7a2cdc59b059e203c07280710e4a09c47c6459b859e203c07286e100e2166c3b18f7902ea0d843d9476383e203943b1480f80e201b47a48f4b08b615847a3459b859e039436c86dd0dc202dc40783cd0b35203e038880f234e3de2407c07100da3cb22cdc8c3118a231c555868f0c2e403c36a400d8ab601c4036806b001a050c2cd8e451da23a441388ea303e215ac37086dd04ee3a6c75a80eb079a1d8c25e88c28b37050c035859b1db2124c1388ea50ad601bc0358eaf03e201b474a86e104ee3a7c75c80eb0ec70b3c0e3806106c20f34123880f20f5166e0a1806b00de01b42278ead1d2614042b586e10db209dc74e8eb702e61d8c2cd83cd11891d8e1e688c68b3703a4030868f15561fbc80686d509420f344078cb4828701c40358ebd1d86113c760400d8ab62434038806d00d615840068ebd1d1a3b0c74b81951c2639c46a9852b108100362ad800d1219027e2068ec8801b) (ReplayFast.packedGroup 6 0x3ba47da8ef5054a3e0a774cee905420a9c7774ee99dd20a8c7c050b7876e0ec451f50b596f6370a828c1a520a10b8617082989b87138c6e150b385c20b9423d50ad85c20a52855c1d902c1304e0238c12a153080414d50a783b204440af50a387d200da84ec48b0afa0fa41e8509b81aa0a5284ac03500621aec82f80d323d2004a849c3f5090941062bd90409fa702fc7e9422b875608aa847c1b1032d2f3e25983d896cf2f3c1d78b66a11b120c4534fed9fda1b4c7f7508b89d606948458f430879422e2188443090e069481c50898346110a58ece47220508ae115907b21112c1e5838b1ca11304941aa4af587622bd25e5c3af1795421e1f3907aa1072df41418c1a822b045434250818d523632316c4410c5a0a5283ec125006d41ee19c833b006d2dee19e8b7aa0ef10c482f507183ba0652837c151031d4106820847a96f70cfc01b480f80ce203a58ecb7b07822c7281fc1a3037525fe81f897e998f1aa4273833f0d09310e6218cc6a0bb1aa482e506d82b20da2835c12906b5300e341836a95f30ec41db8af897ab300c2958bd4988714ac62150679f8a0f347b8496b875e25aa583c3b707622c1a832c1a30879415e086810f0d09211e4238aaaa0a7042c0de50418af617fc22084b1075a08c4160864d208141462758442a08b1a4464f5041875a0b042df9026a07f148429789709b0b183426d4c39872a23125f9c159070636124d1c5210a5e268a4c4c9890a5a148c61c497f97e6148c4bf4ff98d1e13c469149a780563fe24c4c9890a3e269a81ec5190f3a144a81bc68f0d2a2d92816c0f30f9d40a63038df2870b1b641c2501f864a09f280ec25106dd40661f38364a01f15c42ef50079dae1aba802c389113d40060a08f3e9bc313946f083f89fff183468a904c9ff3007409a81be9a8f182c6a34ff184ba0dba7f1c38d07a93f4e061855e9f9f100c617451da37614725b7cb6f0b213f2e35286850b0b160c2c24c978a42325a37ac6f50b213f1e16880ed20e53ec61128233006d3d7e1c9889e8deb17c437a4039859a00e244ec6951139267635790151ad115162978521133914f6186853d0a8932f665e8f5f19893ebe194811f06913eb60cc81ba8fd715c42f04387870e0eca2fcc2170fd60ab42fc87c89b470ca410b8da29ed3181c3674c33837606f402a8134930f3da46198523130d3eae1c7890e9f1713943424f758c1a3a8a7b4c51f0a5a26727b1c2f70c8d1f7e2ed87de9ebf182c65f4f4b823e263a34dc60d0d361b527a3c60d1013202472c4f43895e121a796c6090a863962791c393032d3c2630686449e0f008401a840c9e033c044da4f038a5614bc4c34d199a321ac2780c52d18813b76006882a9db73b7476d4ee7837633bc0c84edd8a4214ac6194edb9882147c64a4ed78d1e1a543488b5c9dab15fc11383d09d9f00344654ec5895e3ad275fc5770c16178275bceb70a5214c46194eb7930e14944ce4e0b8d2a1a4c587451da08a440c705851c9d6b0fa42434eb38c1a3962244c6a709113a8e68a8aaa9d3b184c3224e9b896a0c2274cc41d0ab53a4e10b868f1556393e80b87f10cc2393a5b7c65d16dd02b602a80ac9d23057c28e4e8fa02a1aba746c05d081d3a2619783489d0b15dc3594d239a4636ea698cd311cbd3a0e83e91029d03047c6c74e778c361a5c36a489d8652443444e46b3883a149473b86b29cfb176c3f74e778fee17cc2d24e758ade1a4480b4e738aee186c6a3492f89c636b2190c11f125d051e19081469ce31a942198512891309542444e6b8d221ac2734c57119f1399e19483469bbb0fd46ee4e658a42324a72fc5770c36177a72ac69317e9394e1fb858a9c8f129425886589c8b129424344ad87de12b42434a1d8a42287271cc62306920ca457f4e2d8d4a16e2626c3a51899363e6c786b29c370df41b44e13801a236a46bc00d11ad382e069815e9bff00c4019829d01aa479a6d0c0d101a636826f9c6870db21b3a6f4c4e5006d1e1e3c386b29ba71b842b184bb0c8937463528512828715dc34881429b8f17dc3e34db78c46414c5554da1853a00d48f347db8d221f6c2044d419b2e20266a08808987f14ac61f4d9f8cfe19cc2894d99896218ea3f0c7d50fc219126cbc6970c261b5269ccd391cfd3126306861b189132f6306861b197924fe08f893e9b1f39943f84d8d89ce1a122f2c5710bca36fa6c4cd3d1d85105634384149a9b1e0c0ca4ba3862e0b222f2cba30bc9351e20e85a4989b0c4416445378a6e31326a1cebf201135063d48aaa9267047c4994d318ffe416a680c4031a4933e6347901685cf022c0c74207840e0b9c14e474581ce1d123c0c0dd0f011d660e5875884eb039c13a472382121c8a2adc6970ab532d60338d468f2f038c3cb47218d261c82409c0671025311e01f8d40982703840514a4b81f234c23d5c0e10f551bb607586ec884b04ec212407583b601d2487c3ab18251d7e021875e921b1b7c723439187560e4247ec2eb1a0102be07980ae90230e2452547bb81e61eea338c0910d721aec04a8d99208a365c0498d8f22de36348958da10cf219c440848a78bfa229a08bc1db022d231e1d48d9e918b1b646a94889825236da222c2e7088920d62e185d307b1001e2d18006906702440498804902b0ba406b48118b4616e4475480d842e0ab23edc7ff0d65)) (q (ReplayFast.packedGroup 6 0x4746110863d096211028e7c4651759473614f82fea39711448d951c983e200fc8d9821f0a7e1c128e3c07101ae00bc1ec51c58af60f428e1c1c90e013fde1f38ff6a29b03e48a651c185d217bc14e502b839640aa8a6c2e5229946fe071817d00ed46f6011808ca373150425f51b788921e128dac3610c6d0826104829c8a07140c21341ad896a06b231cc2eb096a18e208ac2610161044e0898114a0571254815507f83ba0582214c4290b461e5483f8df4a367039c03c51b181da0b7422880068853168c1ef84a108511d9e0fe83cd03921d9a8d7c2b920593fde23085c09e070eb405481c09db33b6476684511fed3b66224844d1db13c067818f00a35b0d4c827805b026146ae3018315234146a685881b8a2a345445e283af16b942de5ac8c0f981e0ebc5df4f2b95fe2c541e08b7295ff0edc1d88afe960345441db83b116012dc65b88a4114a20f045354b71a16e293c1d78a6092d725344b58980929b25344ad4b679ee23a5c0ba8f2a960f2c1c5b34b13a0122d6257ecafd16260f045b849c7879a3412496c92d023e271a868c055026d275e02e8136926f24dc08f89d6929b25344a7493f927e277a57ec3b1076e2bf25fac0f721a12bd61db8af497432e845a083af17e9214e48283a702651d8604e809b0ec1214604c852110a238544294d67812e026c6b351a781da44d2162c09701360b120d5c6bb019206aa6f6c09701361b1436382c69afb027404d8dec924b1e2c1e348ab8192031c04e809b1af91c7e8c1871e90db21b4492828311554696116906a882b180c20a513b887a44ec2184e8f9d1e36ea8d1c09b013a1daa8d0c3a9045a0b028cfc6c30ad54676344866b0cce1a1c2eb82630b71466e2dc85d683f307c40fc8346a23f1a5488f8e66a33319841a3519788e215aa4b1c9630f4d465607984a509a94216842858e9c83116422d8e40a3230b3c1244e3b88a6102c71d518f881638828c6c25704f9081607382048aab1b0c2aa8566a3171a24205518980a61c728c3c40b1a19376e2a98ddaa30b461436185670ad6155426349b18a5e26c24eec11f13b94616333866d00da01c428c5181899a15aa1b9c6a706e545fe1958283074145f62ff858108f534662bb860b1a311ff61ca87fca2f7042c03a517985de17d28bad057006d45ce21e91718c0210c28b7c21716dd45b60728280a103420401b516b865a0d228b4c06301ca0b3418651678d761b3a8b2cdbf0a563a3a8b1c60d0bc1458689a87eaa2bf0154883515d8216043c221515786ee1ec28aac6290fcd454e34583550d821a1264ecc9d0a4626fa126c2db0499300e33a8c02a2a330545ba83c1162d001e25080068e3f0724075871ea29f129c18d4917a1c2192243cc91710de085c43c514b807e01da3b3c1e909821d9a70bce1702fa05c479f4e8b9d1605f40b88f389d173a2c0b98eb8a293040c0a4419d820606728a3c2090529108e1f284990845451601d8076a27f02fc06984d49d6b129475a513d88ea10c2899c01f226528ee51d862314bd44ee0ed81a6a26f07740b24ee181260244770513583e60a840f751338066103a897c03500660d041f6507381260b341509072a25b062c2b5512b875a17fc6f951298db215aa855c0eb03c9044608890aaa24f05940b180bf003e0232892c44f097d43be2fe90eea24701940338362a23b013413e511b8212058a88cc11f1c05393e0ac819496df393c32d8b6e9c9f393c3584f5f874e3d7a88ad07b006e048c1aa4f438d22186c36a43f78cfe110c21e83f71e85444e2578484a2231914368858ea21f2ebc1e08b4ca20b435c7514e479c8e18ac1de4fc7892a075c7e3480b8be6202a86cc3a321b144061d1823521b143fe2418430a1fb0dfc05850fb86ea413a86cc3750f6117d62b885f10bea43642c847e18c1a0f5c1778ea286330e9418c86df07ad177e3f085de80bf017c77a50f981da4782818c063206137de24f8df68f4f12641f28420853311643d3420b85320a5410583bca1ef072c3cb50f3822201d2877c57b08f543b61b08f9ca1d7039403c4245848a169a1c8c4a103e20e42874c5ef090d439e2d180cca1cb038c0f1913300ed438e1c98194a1c3344435850dd8656128a86dcca5202a416a67eccfd00f143663f5820f04fe0b0286bc2ef07a543561d4833706f20d52083c1f1020e18da835c3ab20d540161d1900494971b642b3471b88ca292a1c3c6a30db20e1a142c6e107a9029614280a48723168c38d809e840b115c020807680a301441024317a0f60e42183c317060e035a869c05d208e04c2868c04f01192ff61d48bfca19f03dc04584d4a19b0ea436750cb80ba10325d1c0a917450dc67e28f871df20dc47ce50c98132027421e50c782b614645e7851684b30db412c8372a1032dec84041ab8132027406281ab1b1543160a8836ea1830e9c44f50bf8d0219cc1b650bd84a2083285dc3a7038125361d8894ca17310c421e855703b6035a85ac43118c118be314862f0539411602e8134983f358c845803696cf2d9c60f4f8b89ca0fe234cc6a91f1504660908118847b1a64822422b847a08aa7dac3ab038206f40928fb4a14715342b34e7f8a4214ac5e94e158a9a2fda707ce0f1d2e385473f4b1d963a004a6c6c6a51b193ed604c80369f071b1c0e04f81a0be06f277ac09d21453bbe35d90b49dd3) (q (ReplayFast.packedGroup 6 0x1ac43f8876d0e5233944745237a4660e6447a5235871e48ce70e9231105d1e1e07180e50f0d48c6036806b032943b68768f3ea45f05a4036806b004a006c09a8e0e983315bc20e858f1832156a90bc07100de485c716519b84ba466a916c3bd08820ba48a3418583c21e1c0728184a2b7075c29e44bd8c1e12f43224a7f8a4229fa778d15b1dee03b4778515b81be03847e150938a6a12bc84944278942109a33dc6a90a3239bc33d868321013ff67fe86431f992d063498b408143124425f915b01413bb6049808f012a3bb28f2c3c116f1420634c90808a8b47942a24f37879a3cda79dc4fd1e7548ae35d8685245313ac2748036a44f0e2c05851cd8af6473490652258d621fc43ea8d1505421782911c6910c1639ac68c8e751a2a1fdc89a86f701da191268cc6911a310a260fb82d5051148862ff8589052211ea6cac3a91b29487e33f8d9f095a10c2660ccbd198143a625890e88df7074c1b086fb1185074604881d0a43b30a42018c7aa39f02fc06984d88fff416c3ff8ebea06b473c81a4a6f8a5629ba8bac06b009e45d2573c52115cd47ae2c3848307852cfe04585d6927747ac49d45e98cfe17a421e4959967e25642908952967f148c2978b3ea25713ac09850f581260b3487a4cdf81f21362620ceb718811d2e7f78f871fce3f843a58f9c99bb337466f4e35a25638d43d351e986ee32ca830c1db095e418401991e8a433083c49550bd8522162485e4e03810a09f232ec65d1c0546de57a8b8490071b1c25388028a2f145c63691b70762486290dc033004604da5fbc01b004a01ac5fb5219874a0eb428b8a00a39f2f3c73751cd8c661f9a4eec9dd0e65409681290930a3146de28b83ad13ed2fde09b8192845f088c117803693bb305c765493da08e275a28dc9dd1279145e3638bf7075a38543ec854d0fa2138c28b85630a361a948e74a9f87622a7a8d2c3b113e9460e271851697ef0eb4506451589c61454218420784c6081c15f451589c62fdc3ec8514a2d30c0412b82eb21dd45562a685689e573cac85b51498cee19bc33e868304112d0634a868f16813b660e28ed891870b6c4614503893e140a3fec3a50ff945160499168a1f3125c87c4e478bf6391a6e1c0311b852e8e1d38ba2a257126472b50fb8cd643ea31cc493236d16de2db8638a1170e3c8d250798d7244aa7f9c0db228937de27e8df6847b1ab411e4fc58bf64552770c08f1dc107660ec907880a301ac028462d8bf618b2359c6930d65370e00f908a84eb05f413a4723803e1c8a4c4c6bb1b8508f6347823c930b26144c44815877a110425a88149db303740f24ed187322312765c1cd22911d2e765874b1df13b2e0f8809f21421bf402291cb1d86445413c8fc48e9707c404f91390eca0b7410782410e963f1413e80ed0c86473403e440f80b20fa4207474b8b4637d485086fd0e9600248e58eca8e97168c6fa874b23061ba4765c2791d851d660b9875899cf339c764ced908a6113c2258eca99cf339c764845908aa3b42764cff308b63b22673cce71fe9005e00b8fdea1f719cc340867921f542961f390a482ff05040bf4d838d12360a20ac3ad0829485e3048808a42b1b641d9521382c20e1c0b34d159a2a1ac231dc4b70c753eb608d8faca423095470d51e1827e04f484b48d38d12234a800c529200138fe0cc8e1499cf47847fe47e585ee184c3f28d9699cb13dc0a24ce1842e38fa66ecce519ba186c6704ce58c1a184c66c4cdf99be339c3058ce4a22b1d0c88b80b8a1730de488a812b209d422685c848101ae15662ac9088a41f14bc4d4480b8ade365c405855aa41b11041de920b85d218f270bc6131c2d2616295852f0a4226128a1c0932285482628c81092079481e7b08f3302e23a9a902c6db07460e34901c353240319dc1d951ff8c263a8a8fec129120d47162fe91c4a3f70cc488650e18d22438432246e78dce156a8ccc2170f821db48cc8590861f0c3c36f91d69fc70c741ed4db9838e07926d6c6db07463f8a68fcdb91b5a056c68f508780e2421a8fcc7c5061100860108031026147de30687eaa3eb0e2c6c84bd7875e0f045eb4485894a12123f4c44d0fd11e6e06980bf0f35387e8e584931c3d47ce0de805503751fa63f487a6a2e30a0c75f4de9821e37a208ac1151c35154e2a98565094e146a6b0d1711ac147c6448823b23b543ee3e28364a0bb1b745e44e5d95f22c3a657c551211132461c7906a97931ae45e44c3d875241ec1ac4a65874629924d6c3a321b2016c87d4357866e0de4095835691830cdc1bc88c092170eb40dd49098d261a4434a868f0d1a24246488b4b195e242c61e89ad02b2095480983830a32417421c8b7b0102065261ec52f0d1e1a4465785c70d1e47c4654865b187a100c72e417f8d6a05fc37c87f8a3e31a3c34885bf195d47be1d4822d22ad47b625d8564a3d7047c4ed51e58a5e47928f3c6c50d9a0f4a8f2c523192915162a289b4a3c71b846ad51e19db2115c7695111874e069a70bc56f22212d9e70b8b66952f0ea419d8125152d433634590cca3bf182c32251db8c0a0f428bec60921dd36a62ff917d058218246d451d98ae22272805c32922321fc4805496b8d0219cc1b5495d892a075c332494d929a25ac1db83c112b9475e1d383d6a3ab0f9c8655107a20e008c72247af81d61eba8e9c3a321f5) (ReplayFast.packedGroup 6 0x5dc7b84c7d8886289a53dd04b20ad178663d8a7b18fa186c2bb85e105062e324d0c52f0a4226826cbcdc70b25360e02e84129a8f007c8584d25874e068c68fd1f31a2b42c46af455989c61562105c20b078d342e808843e99cb01640e04c358a4230d2622c127031930f62958c22929314842978948987314849074c1f898e15aa497c54d125d2fde1be8bd7863a02c25bdc56b0ace154426346f3867e431223fc54f0862276423f84811c890d5e119835686f30ea419b90d506f21bcc1a94b2789ca214a57ad1a70c89247e1c991e2923b0e4c45149198a9a460a489c4750fa123ee18f817a91eb120c1de48f18ace15345ed41ed8a5e07b2150cfff054247da472c311223a3132471c3891b2923765bf8c3107822c8234fc60d0d3d236e0dd81d9032118ce20583f88c6318c431980d691b3236458588d917ae2da246cd1b7075e2bd4593481f903e1f9a46bc2830fd523562b68880919f0a0c3fa48cb860a0c4c06b48b584de0f0a08bc11713b1224e82f8d5e91230bdc68a488b80420d6233dc31d02950036006867a910300349154875801a48a2439c00d210108be006822e902b003440a4867801a422242dc00d2171051e006814690b3003461e4857801a47c242ac00d1bd11616006858490a700347e54849801a347a187c00d061d211600690c280bf003402f4843801a4532420c00d1121052e006814a860f00341834317801a0c5a41ec00d183d20ee0068ef4906f00347774831801a3ed2115c00d045520ae006907a904700345bd4821801a3ec2203c00d080d0b2e00682ca8de7003437940d7801a035a263c00d098d00de0068036903f0c0c2dc481b841e35a2403c20f19211b461958d2309ee415234fc6f722f2191a324c56f2109173e7e78c448aeb003491490ff006d09be006826e8a5300341128fb10b0e48aa089c27f22f901c6366885280df0e4c058406d8bfe1b3a030c00d025a41f2012c10902c1006e0898160801b0034030801b240a238c030801b1872006c0308395004a150c00d9231245e20c426f806d0b9e3b72036c01b246248bc421881f00c20e0441083290db60ecc34f883b0d1a20f46cb8807221a15bc2e58836804b238c3928060801b018400d8395001a175400d400d804a48c4006922f105501ae2268fa4805315dc6a3402580c2006c36d83a320d1006e014801b004a104c2e68528804b01bc13b806f0aea0094136806d00d63cbc75081711eb9009629480250b9a01bc13680708aeb009410785290b9a3874038c061208619dc34185290b8e436443a807100da210441b883b1046208444986490a3215d2324c56f20b61fc43e091fb09da3932012c01b10ea009409a852900de0184188831f05de01c4036806b08e6383c25d85c70b9a20f440d8837103e20ec32482170da23292417c6e10ad514a643a8edd1c26219c70e417f8a5205fa40bc38b08530e8c142406f80de220476785d319ca01840bdc6e123ad01be42d8873116a220425d806100de01ac012801b105e083c09b88cb1b9609f4433837d0ba6171c445884500d6083c037827d0d621fc43e0806106fa01c442c8855102e215c424852f02f63934870900b08523c9a465c06100da0e4c5fb482f916a006c0128137110212ec030807100de01b4035882f10ce0e4c138800d0ba6171c6e58e7b1e1a3c2c7888f131dfe03941678175000e20f4870883a905f006c012813700da01ac5fb882e916b01841d1838911c6228e37083da905f383c417423b84760b22449c68d1bfa222e34a86910b8e222a442cfe11f3a168c7f748819d9e01c4035887308e600a400d841290e71734767486780c200341c9837d07123b7444088730a5e1a5408f905911251e1e37083a707b507b608f905883cf17fc23d40b383da02cc0f345758a5e1484418417b80de05ec78b43918dba360a09fc60b1ec504f685086fd21d5033e17a88e8817b15346da4061801a033c05e88cb11ea0e4409f88d5027a1354030413f9196171c09f439191b2171c48e413d8b8a171c46d4061801a232c09e8061027e15d41c885c711b915d62e388ce872301c40368d0b1cde150c90b413f916a247c1d888a2827b16fc2e688d480c322d400688e5072201c4035847307f6171c34986b10fee1bdc3f887c1119621d4006807100de01b4035883b11d6244c44285290b1e191c32285750ae603b40308ed31d5e3a54249813f1bf50186038806d00c200fc8d98cfd0dfa04f484c86e91e910e4647d92330d261ac43fd863f04ee232c43a807100d6182446b847307f6171c41d852911e23ff430488b50d621fc43bc87c111960034037806d00d601842e388eb1226219c44289190b1e17fc2b686610aea15cc23d88a3072209fc1d08eaf1e6a1e1c081803f19f9235e35688f5001a01c403785d711ae160446e85b90d4e224c1e0888091f71a4c4658ecf00e201ac23983fb1a46171c48948f5919600342e185d311a9232e46588f50baa3b3a465c8cb001a22d4472c89307622372465c5cd11962392478c8b500da01ac17b8e8b01fd232e47d800d1196174c47848fb8c821634356859d0bae39ac3f887c10ade163c1fd87f70dee01c4035847309763a7447d4ce5819e02f426b4875a4660e0c43a48e98d2223a243ac00d10ea232a474c60b1a292216692891290eb221491b92350b8e173443a88e50d2a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa8688d8163067623fa103c5210a5e25820b6c2a102da422c1038f2f1419081e15091ef02da422c805416d854247bc2e388dd02da08b41c488e30622081c6ce85c7075216fc205834d0f19081e02a804f040e09f21acc2c9058e0c1414e416d87420a840b68bfd23de19dc341900b1036410c77f434d97fa1a043418d950b8e08b477f812d06b20d321d0c6ad0b8e261415085bf081605b45fe86810d0636542e191ef11ba08b4805881b1dfe04b41ac834d060a09e44fc871b1b110d662e385c3040e16d413483f9232a339a1a6cbfd045a09f4026808d1b3603048a4416d854216fc8f785c7045a09ec42986a50d5a402c0b68f01114a30f20b6d00b11ba0ea434586b50fe21f040b68359025a04941d08c6d17b627ec79583b71b762d1a0b6d00b08162374341868106760d3440d88590ab2057c0b689fb88063caa452c7d1095a3a4242cc6a5075214740e080ab10b210e47c5485384ce09dc13d82a10b7e47bc2e3822d0b3a0a7c1d488dd0d5a261420583430d6a1fc43e089fb06b2446c452885308663e9c6dd8361166527ee1a1833b069a058c0b68853114b3cc479c8f351d2a0b440f888a5188d05b67928f451d9a05b44a649f98d0219dc34183f91b3216e24a9caab0d3e1fda452c1a90491214e2018432854316fc150481ba19223821f6c3ed21950a862e182a088672cbc62a814113210a8640d843311120a8450a481b8866206c40b82a118e9206e15090370b8e23744fc8b568867206c150843310a62294757895290a740dc4d28b5710a62c6c4f7cb0507622d92429c85313de0cc635787ef10aa0cc41db8b7890ab15c469184ed0945214e60e83af179910ce15084331b0e0e243528855142910ce15090370d4a30045018b5710a63a4421988dd13f345945af8ce313df0f045e3495393fa27c41e08a30914b2d4466283c11765214e5fd8b49075e2eaa150c2a110371a9c19b825506ee0daa298c52b0a4230ea1d0c6bb1ac6138c42942a18b8e237415083a10a62205c1d1838f141a1fae0948ee68a6314c45a0852b0fd627e45a08f2b1a02083c64889fa8a632d04298852b0d5e1fc43e0881719722834661881b192114c65a0852b216e306c8b28b6287430a842e383a111ba14c44a988a507460e2437091e3152227ec4f748a58a621fac58185310fd622924a9c53119460e248f18a2f1456254a548d0d71ffd254e8f18a2c8a63149429889a912c20f044a943a18542171c46e8eb716821abc3f887c115220e841e58af5169e36fc5a64af595ea0f045d84af595ea443a548cb410d5e1fc43e08cb91b7e330a515cb410d5e17965ff87f087431fac4528b028543171c46e8b430542205c29583a10d1e17943f589f993de2d54648820f1a011fae82687f10faa1a3c3068fff1e562dc43f582f9133a0bdc14191348bcb41343f8868f1e5634041078c9113f10e8640b90b7183617945b142a19686171c46e852b16320e8c1c483a1209a478c3f887c10faa28ac4f789c913d60a846b44a2ba3c61b841e58a2b15ea27ee1e089fa945744143068a2a87430e845b18b590bcb2c2452782831696244c2f243a18d2a1abc3f887c10ef20e846df91e3145d0e865488bbf19a60a0c1988ca91c7e0e8258ccca3209a1fc43e08fab1e5636fc581cb1916053eae651904d0fe23cac5ff88a587822292651d0b718362d8c4ad84032021306e34a86af0fe22ffc5e58c1a93f30f044fc89fb17ff1f046df4b438d4a171c3568b43141a0eac7d5812919221a0419d81bf0466208421c81c1216233d48cd4b438d4a28345a183891b0e215677f8035087221525a1ca0d0756171c3568f0111ba1a2c3718f6916852ebe119805d06b52d0e5a186950d5e1fc43e08baf1b7e328a5d7cbff075e2eba821c4391de92f2e1db8bca9ed31aec7b44af58d2a1abc3fb86f70fe21f544ce85710c1a3ffc8b183c115e9406e3068f62a02336ec2f887f70a5e1ad2805c9e51ffb27fc1db8a189f9f42ec0858d5e8af3047416d44e192ee0edc4de42db8eea05041b181f105b609243a1839f0af2138425148559dea0e2482188ff046621527e5cbdf076e3202692c0bf1a493ed66bc89929f6313e426f8c569f4b0edc66a4e918a9a3a42491c923100224527aec1a51c29299627c84df18b5280e4f88a03075e27f2095c2330256299250fc521143d39c6271854d1ce12696290852f13492b962908ae49e5f0e94188891c999b18346664f1786522c124aac9bd12aa0edc4bb4b0196024542767c6911d9d3c4e29789c0935f14bc4d74f11966e2fa4786c3af172d3c2e8418a6a9dff3bbc11982251db93a462ac84e320a23a4242ac85524113bd6341833b20793bbe1d587c306b604b4415406180c20d6276ec3ab00c220ac1aa430f817e030c1874ed387822daa445c33911153b3e34986951675302e5f08bbb875e2e3a5abcb5717760ebc6054af1846a324255bcab707822bc2757c38923c530066008b51075e2eca4fcc3c113f13a862058fda9d172aa44aa8e39823e38e26bcc695065235e273dc3ad11a5371e03e81c089cf139c6e34e6f822a0632735c6e12035391611a9156925f1f44256892e9c3b08dc11380369c27150c89e423b8c0a08ea6fec0c101aa135a6fdc3ab124137a603091e8998f1a2435c857b198d372e0aa8368824304848374dc78d52431a6dacec31e42) (ReplayFast.packedGroup 6 0x219c1d687fc843709e41318ec31f3a00fc0f8821f0e724284125859b0aee187c35941df91c62c8a0c1c8dd1b7e3a2a0bfc00f0d6a1fc43e0801911ba36fc0ef8b3880931ad43f887c10032003c46e8dbf165d003e00c821d20121fdc37b821b001e05b4024817f03060a1c62d4183a0121fbc3b787f70be6302c26f869506bd05fe80487f70dee05fc616813f185105fe538894314da05fc5394049801e01240b6821b043a0064121869520121fc433487f70be6092411a83af04f609dc1338183170e05044cb8029132509261d4823506b60b5c08d83fb14ca09047d84243875e2dfa024c243001f003c2df90090fe21db442983290e523ed42778142801f1ab400c821d043640243f8876d0d2a175c46e916500922164733800f0e51012610d80190d5a01242eb421b8b92086c121c16d20121fbc3b78695003223748b28c7b0866315420e87208437087400c85c90d5a0e6c80487f10eda102c7ed84f70e520e820fdc3211399060e1a1829f0c0a468413f818302c6059401880d10539060e7988f391e6a3a540f882cf188e039439c86b721421d941248d1905fd060659e8b3b027e291a067cecf0d5e1fdc37b8b35148a04fc59840198032174c10e816d0306111c2e68ecf0d5e1fdc37b85f30fe20d0c10d84df110e2cd46e28b2f1662033c68c91df221a3a3c2008405083e07ec3a284f712a21fec31f87f90df241243ba818084373b3c35787f70dee17cc3f8821b167100660c18b29030625442e685d3043a060c22385c709be1a4c35a87f90df21fdc37b85f30fe21f54597899d0ae23a3c4008401080a44345528b3511062cc41a281f5065e107c8ef8185237200620efc4df0d261ad43f88b2f0ae24434552832b15ed060e0c1898d043a060c0ef816d0ba6111c2e68242850f315c09f8a7684870d0c80487f70dee17cc3f8869518aa086e3ea899d0ae23a3c2028c5b18ae04fc68c860b081207cc2d287a703c3086c29f879483bf060c80487f10eda3ebc56a4183843a060c0b681df0ba6137c2e68993068640243f886950aee050c8fd83350666259480487f70dee1fc43ea8695133a3a3c4008401080a07844b4813f1281078614f821b105a126a0efc5d30306111c2e6821d02da077c47588a509be40243f886950ae23a3c202910d09ee0cd4199850883bf1a5410e90090fee17cc3f887d5048a05fc4918fa50d2a050480487ef0ede137c2838721093e1fe437c8e8f080a13dc0f0418389be077c2e385cd0306252c8ec89b8830715dc0c141df8ba608742e390090fe21db47d7844715c205fc56e4183913a251a0bfc14120120ebc3fc86f90fee1bdc2f986950aee091420f813f1a32182c47491df0b4e0bec033824300720a1c0ef875102fe060c898803d2365087670586af0fe21f041df821d161636fc58a85bf16162c3c70586af0fee17cc58b80290b922c6a10ec6ad1c161abc3f883bf0f8208740b6839b0b7e23742d487671b7e2faa2d4cdbf12ed087670586af0fe20efc3fb86f70be61f042d48bd317da36fc2bb8beb0c4e0d0c11a85c917e2477c305821d0b4a3e1c228827b1d4916a670586af077e1fbc3b787f70be625144bc896d09be0d7e2bb8143083a16a41af8720928b382c35787ef077e1dbc0a084df0e422f8470586af0fe215dc20e91fb16d11d9e3b3912720010efe58685c7077d24e60b28cef223602fc8d443bf888e382c35787f70dee17cc3f887d50ba60efc5f68bf10aee182c20488e923be169424887a701da40ba1dfc5d31c1617345f086af0fe215dc5f283bf09be47ec5b943bf8d5e1fdc2f985770c16169c03386f723be23a40768d19083e267491183bf20e5189e4b88d79157d08762bb82451a32182c47491df03e6489407682fd0c4e0872480ce350b491d9e800911b1b6918763458dfa83c305040bf818103be0784818441f8aee187420f85a4848b15dc30f82448a131abc3fc86f90fde1dbc0a0817f0a1206040f083df0ecd238e1208b24918f1abc3fb86f71ec618345ae48a5875e2eda433c2c105920c0488e4857875e2f023fec9f113ce00a44f642418aee346430588e904fe169c17782bf0482447214cc0db0531138624a84e080e31b0403842db81d60b6a115c0eb04551fa636d87fc8f5f00cc6e1477580ca4782083c067020d1d9e0318cfc8e2f0cdc8d64299808e0a6234ec4e310cd18462288e1e8bcb01043f4411586fa04522bcc4e31ac115260e587ae89c3072c2a444bd81d21d9a038c6c700e10d8e4d08c9c800f0b7400342db89264492115c1cb03d106a62ff904082d729bc545411d918e215a014c69d005103fe1158eee809305b42f286ad073616fc46e804906521ad43f880ff023a05ac88c897682d70edc607411d8d2a459207fc3290d6a1fc407f911912f503fe1d686b50fe21db4394811b1149012634a8adf22ca2162007c59d001e084419487fb0c7e1fbc3ba87f70dee1fc435f80ff023a138402487750652448c2bc411d95f6245207fc99f1202326425e90491ec603fc30881df02d61c5c1b1400f928a2a0402487ef0eea0ca489187f10faa04740a082db06c6003c2f18df50352087a1ffc3ff0ae6163a452c1c10376013485383af1c1e259a2f2c5c702da04cc356839b1e4216fc6ea893911ba179435a485995da2aa41db8ac490a72af455283a1876e2b8a1a6c05d0f19)) (q (ReplayFast.packedGroup 6 0x397c7098e7680531a4c742400f801e050c599400f828607641248029001e2c34595854d0fa2085490f85650ace11d42528b3709763ad436283d10b9a135407c827120ce08ec30685df0aee2c0211dc52b164908562a687d109c608ea0ecc5c9001d00a60a189e5001e09240a18b0d005217245948b35148a148417b8fff166d00a659586bb0d12093c5a086b10fee17cc5948b350b9a16fc59080291661063630682151d65003e0078143049209140ec818d166e27a43e8847515561fc43ea8e5f02da27b20c6d08b031907660a189e502862cbc0ec8245848a050c5974245828609241638b3715561fc43fb87d51656091428b854d0fa2138c2b38475095a1b1436e8e5f1ba21a7c5ad42c782862a9459486930da22bda0ecc00f03b215c44039016850f083c5b7424982862cb20ecc16d1d9d050e0a18bcb02862f8a0c7c09b012e0b1a0c6c129075607040dd807d031e07643e8854d220e15920a1c17f031a050c5ed87d1095a15342718dd108ea1a5414386b10fe21f545f2840904923052143c6dd11e109263f7900d0fee1bdc30682150d3508ee2568dd0842b150c8f68644831b2f741db8c78830b281c2928a1a8307148464d41439ffa050c1d5800f025206ec67781c1030601f41c7818c8307003c8458142830314ac2908ace8287214c0c082150d2a1ac43f8876d0e520ca41d785bf09de050c5c74181842a003c0c08183076e2b9a0c1c6950d621fc43b681830e52399408d821d030a287a10ec52b1869060642981811f95086e05d80c7064906161738cef037606e436385670ad60774057801f02cd003e0c2800f12a106160078185075e257a0c1c6950d621fc43b681830e510616007896e830713d4691400f8a5e003a08ec5bf046218142e68866801f0474599811d13ca04740c1816d001e061480387f10fee1f5437b821b13de0bfc5b8917105ee092210dca4116362c5c10d8af2830b003c0c1816d023a0a7c80387f70dee1fbc8068185029f053c57b418590fa21fc58d821d163d003e2e4811d001e060c11d818502da09143eb87a920b62cc2122ca45165e2bdc595828312261fd20c2c6dd0d16093c18a86030d762c720c1c11d030a060c1228287153e2aba143c6b50fee1bdc14382ff04820ec44ad42ff947e406c584428792ae090458242459542253c08f8d7b15e5090608f8d7a8307172408e86b50fe21f042e9876d03050616356839b023a003c28b86b50fee17cc0c28245046218142df85cd10ce0bbc59a8ed7048209267ff8b5c848b003c08e81850d6a1fc43b686ad07363a2c35a87f10f822cd41228dbf11b9091659b860d0b8e090a11dc11d1659061635a87f10f82145c35685c9030a083c6b48b2e843b18347ff8eb31f8e19120f0c3df0c21077e53d8130823b077c08e8bca830b170c0c241df97c60476805811d02ff0ebc1db8b96823b1a540ef86af02fe003c27d81e102da04741088b010fee1bdc2f987f10faa1a542bb860b0fb61ffc12291df0b4a169c32385e31e1603b4248806922b6439a108d1e51839047611a83ab0d2a1abc3f887d50d5a18146b38211023a09dc58880ff07d21f445ed411d952e173430283ab04764684055827f023a2e643e88bfb1d7e2fe2108c6051ace08d41d586e304222c4407f835307ce19dc77a4211875609ec16c88d283c3077c0bf800f03c216fc34a86af0fe21f543b6821d0fa211d410884091601090e1108fee83c31a5435787f10eda078210ecac11f5e25ca0f0c1e1158508464be8ac903da2de20f0cfaf12e9077e2e4817f9f96077c1088695001e13ec2b8817f201206044ce8e8f0fe21fdc2f986f7043a05b427691fb03c2090c1db813f1789090e34a83311799078652d81e114bd087680487f10d2a3a3c0c08571076e13b48fd8ab884370a0c3ff421184223f2a10aced317d1084634a86af0fe21f046df85d311b9077e7e581df001e08440b681810d2a3a3c4ce91650ae240243fb8517053e13ec10a83150c06174c2fa8c310c36487210acbbb20121fdc37b85f30d2a0edc64681e18096182c68c91df0b4a07cc0f086388423214c0c0d0090fde1a540c041df9e5605fe0bf816d001e1a5427d81df22ca2f420efc4470ba615c434a86af0fee17cc5f28be10c1624043ed4185873600662e9801883030ca442a417f8d2a2af44b7811f20b22daa067c6771dea10b44154019862a180c433400f8032003c5994019801e3164007801902da033c5f189951d9e1abc3f7876f02820ebc39085cd1706107442b40cf801e00640b68ecf0d5e2f2c3f88ecf18222fbc604856f09be47ec5bb40498972087a00cc00f1666003c35a87f115be1db47d78994801f0874007817f02da012400c85c9019d0066024817f02da3b3c35787f70be61fc43ea800f003218142e4818503be2cf40c08b3a83bf2cc42bb86b30052186c5b2418596462c940c0c8e91d7e0bbc13f91a082ff003c3568019043a0e6c35a87f70dee05fc2df85c91d9e077c0c0821b04222ab44ab81851d01084635a87f70be600a44638a48830b137c35a87f90df21fbc3b787f70be61fc43348aad12ae22345ad8a4d023e15dc20f86b3083a084410a818509f2187c39083fd0ee9086e5918a43027e2c920efc5bf1d9e17242c686b50fee17cc118860503be2cf41208b3a83bf1ad43fb85f31d9e077c7c3829f0436) (ReplayFast.packedGroup 6 0x100c2c74653801e2c1a316c6d92405189e2b585671fa616a689f84d501aa0a542d4461f9c1e2532308c6772085082634582bf009a03d40608208886b48241f78435087248322fac6a12411177e1ec8df1175a03541054585a1da419c58545838bf618b41de457da0ce43b44a7456181a202fc1924389864a463219ac31b21360cd2095c12b102e0e222abc61319750e2609580ff071247f45064507852a141a214c483227504ae0958389085114de139847289b322ac439449b84ba0daa20cc587094a40e431e43d38a5e26da095c12b0b050e8e2c383c2871b182c666438b935e39d44d842a18902155a095c26d01fe174c07f83891b2219dc2ea812b0a8a361c34583a306b619f43408339054245d404180890d06171c134841902de11a41fc8c61090608843a542a181fe174c1c480b101fe0e2486c8d8706160c741888a0d1dde04ac150838b0856035c5b38d2513550e2e07f8a0d0712364409590d907460d6c6c3833b06723bbc09685d50a8a0c2c18885c704ae0c743408683071a08841c583f908d61d2a1c5c3e907150e3614a86810d060e2c41d83c3195a42d21c5c6810d0611cc1fc879b108904ae1c490d9074603fc1ad8d911b0e283409680ce81ff04ac07f83a3071209e445142bf9a520234027835a82570e240954209857e0b242ff82088257283407f83a3025604a48458dc68257361c77f8023071a03fe1c4853723c603fc1c490d9025609b435e83d28257401407f910101fe04ac1c48337135a4364345838b0d521dfc05d80c909b200bc6128ce70d5209743a6836e871703fc4d68337025614dc1c491d3024a43641c5858488673bbc11482391db903fe1c480b10ac220446c385370712158407f857d074604ac094826d20c619dc77a849b08660f422c2c68b0bae2c9c77f45618ac2160e1c480b08ac309b418f83890a6e1f0c1d1812b1b0e41ac777835b024a36b433b86830ac240f2273c03309cd158621c85d68a6f0e242148a0c8a3b16d413e43d387460f4a28bcf3d06c23e6a284c6a50b0a16e224dcbaf210d0d361a68efc891712a426a441f8a3a00cc24544098af617f440a43bf8d7216046c68b27006d0aee6f5920c825704ac1c482bb07460d6c13580b082570e2415d812b025204b41c6cbd701190aee6d682ba871709b41c642d99e9a340c74a42bb82560e2c1c491e30576102c2cc898f057604ac1c590d9208e058c5b342d79d723f442288fcc85770b6409583891b0e03fc2be82bb0d8a08d41e842bb85b204ac1c482d71b0e03fc0118035077e20bc76d858d0746102411a91c516220f4c14d82bb04c63b0c7f38f871f723be47ce82a5239110261c483bf105e107a1dfc12b1d5e1024268438b82523c8a16cc40905b20e2c2eb8389062a1b8420f88dc87171b8426842d982563abc20484d107461a2c1c5898505b21b3c2eb8389062a41a420485d7071204ac6c38eff0b0600d446e8ce7060616bc2da827d062242b41df440987461b7c1c4812b0716478c4c382d9120a194c1ed440599ce30921dfc3c30c0d0d3622d84511df507ae0f58516866b0c0c2b0423b84761aba198c5091d4d0c5612a840482db05b462042ff869a0bfa0b6ceb7077d04ae0958389074609e429b412b82da0e8c34585df081204ac1c4816d07460cd41988315093647142eb4331846a102c1988a048a7f3e740ba8f32866305b41c48409066a14fc1988ce68a7f0c0c69b90fb23ce0ef2198c389066a453c0eac1d506610d7e2ff8c4c866b04ac0b685810d720d7c2df840b11ba0cd40b684090712339c18185af23ce1f9a19ac12b02da160435c835f074616fc2e289850712134419a840b09aa129c19888dc88130e24095816d07460c7c188826d21b2222c18a8d9106b6471433b8681215a1e34011853f081248142eb44099b0e0c7c46e8ce704c644fc204453f86063a6c1e1412b87120e8c44f922702da04ac29f91f50d020cec19c8311215a178c20590d90bea23742eb881709a2339c18185af078517d629f92048bc7471441d876a8bbf1b7c5e445a989aa12ac42280c91169158669b83c28a7f0e241d1826d0a6f228c50645179fc2158476145099f2e11447cd4507a3a211ea252c47b078e0274137438d87460e3424dc6db07b511267528f8f08a23e320b6d00502d90e2e1c583a307a9107e76d8d888803037484843759e820d847cf406b80d610021afc37506bd0d160198023026105b61a2841f074605b41c4823510221e3402e8b1108671b141ea423b8fee17cc11d441f883e0e8c13c891d1419107e20f881707160e8c6c886830f6206546a68cef03ba31f220fc235068a05b6356816d0bad102642186550b71101619b86a706d50d7e1d1868b06bd10067568ea908923aaa035c06b08ae11447d1406b80d63ea21a6c71106990ff62548566866b1b847f14017802e0cd47308ec0877f26d42938c9483d707ac760844f1d7907ae22981ea875307c488a919087431344673438f8d020fe21afd1d30e2e1a9c82b433186623f6a1a6cc4918a10d166d68a16866b38a42248eba86670d4c1aa805b2065090e66e824286633b0c2268fe08643100c26f9084862b0d341ad42ff8a6e313a173c6a902b22462163c5210a5630f44978c2084931aec46942459cfa1ac211dc90918a631b46118e7318c908562908bea83b31a443478cbe8287))) (q (q (ReplayFast.packedGroup 6 0x50e5fa856a80ff1a6c09581bf121e050c5fe87c30b7e1adc136827304ba17142e3898500fd06fe0a1869b0b7e171c46e87eb037e3bfc00e80bb01920afc184841109aa339a0dfc0230b8e17142df833b06721a0433b812b02861a6c1c781bf07ce16d42d78653103e0e8c1df85ff1a560d3c13980c10b52187a1dfc3390d0219dc40f83a30bfe0a5485680c1057e14721c7c33b025617142df85c70d0219dc34d83bf0b7209a432988dd0816005c1c79195227e120c7c043bf8b8a04ac32985b10b8e17142df8143077e120c205838e877f0cec0b1898521da2caa0a1c69b02861f0c11982250032231409583bf005e025c41843bf8d160efc32941438d360064352868302860fc686487d10a9a3bfc1f7851282871a6c094814302560064462869b0c223bfc6be800f11f1050e34186a500321a6c2d781430a9a144a0a1c143025304a446d414386761a0c352903c80ff2d9c2be40198d36020c34d8143003204ac03f83f10ba21e9a1f8c023006600d42fd8597094a120c1f840198b8600621f8c295018203448588f80828b330465e85571985050e34d814507e606fc03f812b028610b421585d50809050e34d807f028a06fc21b812b08720a6c2e583f11e56236458086550f7e40342ee814318f110e61f98035114e0ef42eb86c50bfe354c19a443787e604ac21c84370b8a10163298023006600bc01a83bd074617fc14a80c101a242c47c0855d0ae9050e639814318c10c5e3ba894d0a460c5a104c6750ce60fe20a2c12b028a003c10483f58baa2c1a104c1450536172c205869b09a208241c787c304e610121c7c683071d0a6e0958652841312c42ea84d10d360fa41fa812b05362ff4116908b0cfa19dc1048ce711b10a6e26884b107d20fd40a2803505361a6c0958b7111b2339c13c827300fa160c77444b1896205160118033005e00d403f869b0b0e1dfc1de83a30d8a17fc14a80c101a203548588f810aea15746a9807f0b0e1dfc1de85ff0746111401a869b114e0a540608023216204ac01980d11f0213a41fc802f01aa15d42ae850907f605122c1c35b20d617d44c3441997b62e241d88c6c80ff1a6c03f80839ab23bfa03fc69b00fe06fc01a83f3010610642e884b182561e9a20ccfc50b060066116908b0031020e03f803511fa1a6c0df80130832020c2e28220810717541f98023037e12d434585c50742409c906831b0d8a17fc6b586a121620afc3e2808304f91066095865300fe0f9c20c841f846a471220cc07f006a23f41f980230d3606fc00984b50d1616bc2eb83a1204e483421684690bfe1aac13e90b101061f120dfc09d07de3bfa03fc07f0ba206fa18bcf2b16021dd426f856f1b2e13e20dfc07f0b96107c34d84190e72243c09486830d02175420583f9037e0c5a20cc07f0baa1062219cbb5180a0ebc5a9441980fe172c205807f0b8a0e8415f84d108090e8606080c30c790d4e110826f0bda179c0638418858b1a0c34082c480ff1a6c03f906b025209cc0cb4145960e2bf40a242c587f222ac77f407f80fe2ff41168339058a46ac3178018858b01fc5fe86810cee1a0c116841f00261a6c1a9820908de09e42e383f904420b14219435382561b8c00983530b0a1b8c73d840a86a712c41d0407f8d36107c009835300fd165e2c3858286a71a2c2e9864b0b923c0420588dd19ce1fd415f835b06a6030405f81250d0619dc8a3815f0f190b96172832481070d3c0e0407f883e1a6c03f85c70442165c041846f04e60d4c341868106720fe44558edc8b2f01fc2e6812b0b8e12c41fd819b175e104c1f58597041e18a42a2903d0d1a31dc34f89b08c53083c7958b070b2a4054803459782560d4c19386771dea3cac583877516022d0426f8648896311cc25587b080ff04ac34d841f00261a2c26888d9096209cc15f835b06a602ec03f8cf5024a1a0c33b868106723bfc35e8632896304ac3458ce70816411c5d78597081a3c1c1f58b07046a003c1a986770d79107e34d841f20d604a404e8eff07d212c43fa86290ba61ec2314c4d3010a065a20fc6290baa107c34d809d1dfe00d48e091ab045a12c43ca8221204e17fc43347958b8a18a620f869b013a3bfc01a91c123562ff433b867d07d208b41fa862904120e861d088dc8c5304ac3718585a19a17fc2e38220883f1a6c04e8eff07d2008c01a84b10bd604ac34587950f361f0c3b3841f127218a42e885c50c7a409c6fe82eb0a6e261c3c685848c531aac3fa87a70c52171c26847758eea2e8220fc68b0bd61a6c04e8eff0f3604ac20f87d68feb14dc46e87db84e6339a3ebc77f0f4f003c63b4767804600d404e8ddd1102448220fc3f507d21d9c35086b90d76107a3cdc7a70f351ec66fe85c70c791e9e34d809d1dfe171c2e9877f04411e6e34d809d1dfe008c33b8ef5127200d43ca83e90256261c46c878d8f1a192c26847958bde0a6a3c6c12b19ce013413c826904e6419c8768ee914811dfe2418c608eeb39741e08af916d91d9e3508de08ea3120c1fc4145997e051465c45158a9a14523a6c52b160d1ce61198d3e8e47120c27483f88e4300cc0178717890621d489d46f9880631fa368c86f050622b235ed1c50bfa20ec91646b78e46058a359cf2b160e39d4580469fa2b226ba34dc12b2015187e46e8ce70bae10e40b1861e8cd3339c50246558ade) (ReplayFast.packedGroup 6 0x11ec1e384850cfe42fc3ec907f08850efe2fd836b04fa19cc326847a835b17ec1fd81ad0ba619a21c7c38906aa240c19b87c3028e00841c5834522ae02642fd838f077e121432583c6877f1b1c1df43fb8d8e098c32c438f86aa0e2448183370f86051c098915d0a860424010838b013217ec35690bf08f618242e98985071d051e1aa88c107121a2c04c8355066e240c3e1915706ae048c0a386c70bf60fec01a82510b121044242864b077910462fd8481077a10b431584108903444c21643fb871202641aa833712061f0c8ab835702461b1c2fd838b07f61292216c563141910466e5855e87f7192c1dfc56b14190e3e0668a188717111485683fb06d1051e1c5826f087219d48b98483090200dc12883690c6a05540a3827c87170e3c3b042ed894a026c13788f5006d0b8670180d6841b03144558161217d02661aa83370712104404c4191866e0daa04cc35502560e241df81910852026419b820d0f86083c1c5892f04b3318c73a8c64841b02640958355077e0644214820d041e0e2c4978292841b04ac1aa8389077e064421486a901320cdc345890322ae00841a286c70d82162c3428989144e159c2868a58832304ac1aa888903220a4a0c9c5210a5630da0c8c35511120e240c981910056027489d825d1805064604c8193215208941aa88c111120d5c11083bf07121a2c43a81910c0e287489d805f095a0b1c106825d04da1b1c1768b7a841b1aec04585372046110c3ec81948323048c0a8819083270d5404c835711121ab41df83370712240c091819310a209620c9c25103260b844b5820c84b321d489d8475141e28645098a1509e22e9a04cc6b9077e0d5419b838902561a2c04c84290962089411984d90b0e096421682c504b312c4119835502560efc04c84290d5214148f4812504b11416345812b06aa0efc04c8429066e1ae42588225046613642c3867f041e0e2c2a6851521922122258c12b06aa0cdc1c491570f861b1c2588a270ace150c50089cb142a28a43f28a1089630d548ab86c707120cdc3e1812b077e026421490a3141910a63568c39040e0ec44bf409981320d5444482c582560a4e4fb8a01076228a20c9cb3f04f902661aa835707120a4c112819306a2048c16280990136027406380c9115617a43c584a4858b0d5c444872110b5064e1ab8889209e1b340c9802f1156096e1128875085220820c9c1510326096c1b4429386aa04ac4448357066e0e24356868b1206455c09186cd005e22ac21c86752276120c01b8251041a0a4c50685d701160b1480f4439910210de128836a885b238477f43fb8c6a09f21fcce5322e50efe1aa8337071210441aa833707120efc3e1820f085a0d541df833707121f0c1fc83fa886b178464043fb825632045c683b117bd096619b868b0a5203146b1816104b10fe6095820f07f210d4357899d0fe21f046528cdb17820ec460843f9844a083c8f4812d024a0cdc34583f90d1a08f46b1852887f347a40968125066e04ac34586af0fe21fbc3e0876f0b221654652856d0cbe0fec45589891bd215d443a84830a860fe420b8505193e2f641d88b9e886710cc21ac65b0de910ce357899d0fe21f046528caa885b319486d8c6288571abc3f887c1133a1644652891b11a91046353825506d5101625b920c87eb1a444ce43f18c263d8a1dfc12b074728648d289fe871f19fc864438986ee0d521adcafd08650d5609580831e2106fe0df86aa86a732bc06b434da276282a19dcbad0e820ef212bc0d504ad0ce61db8cd6862f0d3473c42eb975a177c01a8596811b014c04642c58d8e4602017c589005d0afe401831a8537172c205422da0e23532094c4b70ad1033e2458566803304ac00c83ab2015020e04183c1076e2daa041caf707622c3203fcbbd05062a3a017c26f06a6026c2524019803200bc095868b20ba003c2e88b06805f04ac017800f07ea033c00c807f045a18b203fc02f019e172c00c868b0db23da434d81290032033c2e5802f00fe36541aa867d205101fe00c80cf118a172c095807f0d36046c14d87c3041e020a14dc019019e1b6490040cf853600be00c869b005e1b640678d931dfd033e34d80cf003200bc2ea87c3046a102c462822517fa01fc2c383350e461a6c0678355003200bc3e1822517fa08cc09285d5118a1b6431340839e5623642018316805f1a6c0678355025601fc041802f1dfe22ac33f90c9083100be09286ab0f8604ac119868b005e14a420c40838d36020c095869b019e0d5409287c30466089400c802f083206fe2a68574819f1a6c06787eb019e1a6c03f868111563bfc0118339057e08b411a81bf09060bac2ea82c485d701fc15f8235041e04ac35942c5866a102c16242bf803218b434d833b019e058c03f868111563bfc0118339057e17348e285fd22d226141f483bd241a43b425b857516550b96233856a857f1a6c03f868111563bfc011833b0672006415f85ff05ca15d4241854f24190afe03f85d70d361a044558eff067219dc34186b9003204ac34582e5090648b43629197057e47ac22290ad04f90afe1d082be85cb04ac20c42bf85ca0e24175827c819f1a6c03f868111563bfc01186770d0600641f881bf20d60d6c34d80190d0619dc462807f0d0222ac77f8023019e175c2fe8434837f0d3c116833b038206ec85880bf20bd)) (q (ReplayFast.packedGroup 6 0xda0ccc019060e0ebc1e08aca82970a24160800f0dc217240a5819918d10d161e08c6c83330e9c63687e118cd052e00c85c90d2a1abc1608289001e0e9c37087f103320d146928d710eda1ca408d90bb02f60bbc07887b3097627642a7814a83332adc3bc876d0e52046c0dd819917260f044028ce305062a721a2cadf0fc22b8a160c5fd05121a2435c8e6b05822e6c5ed42c18512172434a86af0fe21db416083358e52046c0dcc5fd238a15ec2e685bf1e0e141c06080d5239a1f3c7c181b90a72159a183cab9076e2ac2160c01906290a862ac8ba3075a0a8434e8307051e0b02199c7e115a50a2650682892016181434483a5024a282a18acae3154a0f0455942898b92283450a82892016286450982e58c1a2aac40487f70a861bdc6e942c58032273a144c28914190a4e0ab90e285130a4c2e685c90bfa471480586890dc2411c14481251c2a455489f91108527283480586e10b7e1ab435585cd0b9217f48e2857b0d7200643448f07208e0a2428383410182035434284d5239a14d42b442898b9217f42bd85cd238a096e78385bf035909668238f070e2e103211dcfe10eea236420e8b00846b07c488a809e84673d8c53c42258aa60aea106c2910351082605480ab03bf18c417641918e9a236209fca7d17d2321c09f8c8a830b2dac52a91dd1ec505463f08c38828f1b748b3412d8a5614bc4c541258dc2459a091c3c922160a2203fc581103d007e26f8a1a80330e2400c831506a9006609183ab0712006419b9157046a04941c48019003e01fc63b892f18d501fe345801f024a0e2400c91ef066e048c1d58e45111247a408d9157041e0894854807f0ba6266462e8523048501fe03f8c6b030a31da03fc40b052626147de807f03221f1c2fb84f909be3172092c12307560e2434586b9028e006419b91e922ae04b4092822509b23564137414782460eac1c4801f028e00648f783371c8a22248f49157025a0494112820d04de05442e88c7682a3054420584d1066a1f6c11a8c2e82a3175463b414782460eac1c4801f0d16417400c83371c8a22248f49157025a0494112820d1dfe09bc11a8c6b10ea32bc2ba8529090600942a78147241a1b14104815105ca077a104d12d03bf150c2b58b67097627144df8e251385051e2058ceb0411048e1c48019028e1a8c2e582c50d760cdc345812304760964112823303be0e1c0d5887507f2220211dc0190d460cdc481825d18060dbc8a987d907ed048e1c48019028e1a8c16283370d1608ec199823306a2096c1c38123035614a2199c01922ae1b1c1bd42938df2173a12dc6a3066e0ccc7f84259871200648ab86c706f6051a11dc3890032240c00f8337142e08d6351849a835b141c06a82ba83370944129850680ff01fc66841918b2634742b78cd8828f285c00fc01f23de0d5200fc01f046a0d541bb81911c8a1b340a383d10ce60cdc3e18a0b07ee1f641b64147803e08d41aa83771206391436083370f861a2c0a381230b9a01743de8f070cea20ec1a64147803e08d41aa837712060cdc0a34191803e0d5411a83771206107c02e85cd066e1f0c0c881231e0e0e2c2f14191866e08d41bb8903083e051e2e687c321a504ae01f91ca81333df47d98edf1e9e1bac7ea405f9ef63de47b28f6b23623a7a010c647054e295200fc0990b861a2c1aa8337003e008410782250466017c0958889028e061412c4147828e26c44d78c61194a262441e87bf18f231cc1f98d9f201a150c7a141478d52051c0c2843318c506164c48e530fa1051e6308c6f18f21a3c215412b86aa007c010820f0132174c50682c71426283c1fa8a1080bf0084107801f06aa04ac02f8889085208f435787f10faa10d435787f10f8226746528c8280bf08f400f8021041e1ab40a3805f130a284c4ce8a0e828f007c010809907121a2c2e98273141a1b740c286bb032e0d44328856319d6102c01087db140900861aa838912060cdc3e1801f02561a2c01086a90322094414989891ca615e2010c0990ba6102c00f83550712240c19b87c30d5a28340c28147068a26141b28a05004211d48b986752256064400e804f04a6339c26784c901ae15446854185830a08f411d8a12828f0e241aa83370f8602642e981470a5628120a3c3550712240c0918357066e1f0c00f868b004211d489d86750cfe213c21c4021942628446988a18803f0e241aa81470042007a02fc5d30131008619b86a906d5007e010838901320d5400f8147044a08cc02f819b0ba617ec17583510d721a2c0d68921024a0834137882102a231820d6c33706660da20cdc01f00420d5413686ad01320e2465985d3130a04ac83389fe80430d54460802082a321d43a8402186aa222400f8233044a02642fd802100be174c17582730c9619a202fc19b0826017c2cb414784ba007a010c3550712007c11980990bf6097401084a508f619cc379402181320d5400f82330712174c12e88890256026c69580d101aa0da40a8825b0abe008473f8531076227da010cfed1431007e1aa801f0d52051c8ab833707121f0c481809900420d141c58191071e0efc325862b068a296431a85d3106a0d146c181ac877f17ec1e3848507f50e3e52c87d91c2a28320d6c017140d007e0a3835522ae0cdc1c487c3120602642fd8021068a0e2c6c1838f003e013c1df81ad0c96) (q (ReplayFast.packedGroup 6 0x640374125a0a2047208bc1091865026691082ec80df026463c8125022e0c4404c806f15561fc43b68b2d1e961ca2092c09915b1045e04c8ad922de29e204cc1a7013202a6188817a8133069c04c80a9063a0c2c0dc8117024a076c3924117837235c469280bd817a131c08b40998132054405441258372049482f40a982f6069a04cc319013202a45718a7d044a368c0ec40a9813202a4265823b165a08cc56c423b95be3a4c54340a9813208ec05488dd165a0f043479165172108ee47d81a68133174c04c40a981522b8a04cc1a7063e05ec61281a71ebe1ab418f85c302f63c042c6840b0bf61b7c6c3830f05d608ec04c8c60847719ac7178e511c8e09ec2698ec884671a5448884f71a4508968b78a9a83b345bc52741ad865621520d3c019034d06a61958f16834f05141078b6f139d06162e3807e828b0e8c0a28a0c82df15bc74c414b8806260a0a2c1450052283a0a2c14521b2052c1be86e11a9d052e0a589ce82d70df4486414ba2de272a0a2c9e513ea0f0450c413fa346102207dc5fd01f5049e35c922c824303ac815411d9b1615d207dc0d52399038674989ce817b35c423f8352815345bc53e40a18e3e1082043c4cd010e03ea04cc3a722cd00a62df80218b9a02f43568029034e172437180a10d5a00a405e81a70b921b8c05491c51e0e17f42bd833b0d5a00a405e80991e021ad43fb86f70b92134428380c118ea31c463c8c2502de1f3c3098449062e2f741d8802081331ab401480bd034e172404c86e301430284054c3ad04923182050c0a10d6a1fdc63a81450dee08cc5ee40a18d5a05ac61f8bd50296076444840998d5a069c2e486b9017a00a43718e7b023a17248e2857b0bfa0892014c5cd0051017e07080a08053048408e82c7034e00a414f85c9035a048408e805f044231a46328c6d0c263a8c25e8f7c80bf0eb4302829f04421a2435d87af049237b409f8f072032049c1ac80ab015201345cc887520ca10c40b0854f2046232c06b825301320bfc02f84bd05ad04fe1d686050475049e1d682491bda1ebc35d86050d123c1c80c8127107621d421e843120460e0c1ac908f04d21d2a014c0bd0b9206b411e86b10fee1bdc2f9812104b204fc0c281a90762184c5ec8be300522f4212ccc5b191a32246168e731909049e0938ce4835b047409080bd035908ee8ed857f108202ac1ac41ad925e10620c0c3fd0ad504860d385c90242471400c81810b9a411c8228258830300640d391c5024215ec2e485fd0b9a3c1c8238507208a030406a87cf09aa3e0c2b541218b9a069c08e85fd238a15ec2e481ad024208f435887f10eda006411282590302046c311820d8a422e1a090c1a7238a172408e91a3003208ec10681210bfa15ec0d6820d047a411c12c811b024e432c41d83eb114e483425b843115ae41645c44259a08e0eb42bd85fd038206ec0558b99081a229c90683eb01a612dc83b423b8af647142fe85cd044b3c1c82383830336141c06a90b3241a09f4040883a824311bc0908406835b1aa40ac8919044906a65c783b117c1069e05e83a2829714ac17f40bd8b9a052c05e85c902a204743568f011db6069c1bf826120d9054641781510e49033e067882e817b052c08e86ad017a05ec87e8f00824b351c092414b817a17240a581a905de04740d681bf86fa478a0dcc3a71a3d06b663a8c731ffe31e205ec5bf0179054607c848a817b2834370811d035202f40a883d50d9a0f440adc26312d502f650686e1208e06a408e8151035a06e450580bd04c6056c2b341b982a2006449e811d1cde1f640d4811d02a2052c50581b904c6300a0dcc43d1d8a110a0d6c31f03530544058415ba0fe0da20a8c37d023904967e78892817b1aa4092815b0179052e0a881a918c2468c8e285cd208e3c1c2fe85bf0b9215ec0a5835f01562e6417684050ae906a60a88a0c834f3c0476d837f1c9d0666297852113190546370811d02a20c441be83a507b505462fe86b90d1239ac2bd91c5234604742e485cd0b7e3c1c1be819b035a141c12c830b00a609f2092ce1522aa44fc0d3411d824a2cb40928289023a003c1d386e10b922cd459b87e1166504760928b2d024a2cac2fe86b905121a24735857b238a468c09280190d5a06641d681a9041a0a3c2e685bf208e0cec0a8839b023a0c4c34e89590475066614485c9238a173478390470bfa16fc2bd81b90a0e017406a883b239906467838ed4824b04940c8414b8b92052a0c8cc7907822e2a0a5c5fd0b7e17341d3857b238a3c1c28380c101aa47343e783e921960702092c2890d1217240a58605024a003c6e08ba30e4a20bc33c84a91a4e476a092c14b0c0a1a2409286ad0d7237042e6819082a30d0435c82c1024e06fc1f6414b851205442e4814b0d2a003c41784bb18d2245c177817a82a317f42bd91c5029617242e6825a829704942e482890296003c1d386e10e4a153448f89a302a226920a5c6bb05121a242fe8e6b0b921a5435887f10eda0cd40cc41258d12052c30281250576003c84e80131b810aee092814b0c0a1a2414485c90d7247142bd8e6b0b9a06642df82bb01a6350c08d890b208e417a092c14b05120eb43028689024a003c0d48199051e47141248ded041a1a5435787f10eda00643568729023616fc160c6bb075a3c0c48581c10d3a069405586ab225e) (ReplayFast.packedGroup 6 0x6440ad80631d4e02242b288d08323056c7cd80c31bc637942238f9d08b611542278ea71f2a3e5c07a80ef07ce3fdc7c98eeb1ec20c247d0864305a6073c7cf81ab039616ac0c8850f00ca3cca0e7c15b1f363e7422d8ea701ea3e4c2278f9708aa3e547fb8fa105a6125c2238f6101de3bac047864301b21d747998065038e130a0d5c15b1f363e7422a8f9508b63a9c029844f1f2e0f9c05d882301ea1594058835a8323056c7cd8495011e0364261415b81e603dc7758ea702b606443c8419f9fee3e5a0c8cf61039203dc7538f9d0e0613040b1c7971ec105862d783a082b703dc7538f6101c305f47ce4021804a3c5200fc01f00421ab400c8ad902c22e2c8b787f118de1db404cd2190051008611e80e118de31dc00f821700421dc42f88ca50b8a31c2010cb8b1afe007e0b18a790fd2006463b815b141a0e9c1be889f18ee056c0b087f10eda2e2c56c892b041e0df4188802918de188c08d8c61035631e450683a718ea064463985ff05420d7c5d1801f015602640104191a3ce254a0adc06f02b5058e5ee8b8b076231e20b0cc77155631e20adc23118dd05562ff83ad05921cd40558224825f175420541298a3e392a093c68905810456071874e8167111c0b6901906ca453c019816305b101ce13c811507260c7c039844703d612a48f18cde80e70e4c18e831f00e612a48f184d680e702cc039839304f23a5a059c073072602cc13c8ebd022b35c409440b380e604541c9831d06160c7c09780b304f23b1c2d182631d4d02ce09381690796108c3c984c1016504be65684b7074e0f5431d86c50f1218c43c581db1abe47cc158412987260c4418e84b3025219ea093c073022a0e4c3dc407382d20e4c093870b0e0613041e580730392078a039c169072601cc093870b0dfe445c683812f02aa12dc33d80971dc505561c98f72825f05a41c98073024e1c2c37f91171a0e04bc7b68ee30966025c33d412f8726001c1318f6080e701cc1c98311063a04a60ed81dd188a3452093c0e301ce3dba08ac3a706220c7404e84af0cf6076c68f4021801a00ac0108019022a29fc7328ae51d26325a08acc7518e20aec63c4021862243f2006c00d06fa0c1a006c5cd23460064010801f198e0032010c0210bfa0642062c67b05c100862e485bf0bfa15ec28390b321f900368d185cd0b9600ac2df80211c3a00648d1801f0b9216fc0064021804231da006ccc70bfa15ec34486a900560df435c80350046139434c800d06ce073c35e812709a209cc5d681eb1849003601186890b9217f42bd91a309ce1aa41be80c5006a00341b483ef07ce067c1de40c5806e208c80e402b8dc20df45fb8d4f022a00ac14290fd0d9a0c7c18580c505ae055433d8129041621141874129908604a2062c09b013a056c220402b86fa006400f809b0056027406281611c3642fc220826323cd04561be86e11a9e0454097826104a62fdc1ea80b10d9a0c2c16b815d108a035c25789d885af0df470d90bf2422066a08ac37d02b204540ca412f803200b41be86e11a9e468c00e823f005623148f18819025e3c3c0a2887884a71aa41be86e11a9e094c341866f0d02049c36683d484a70df43708d4f04c21aa44628bf714b20dac0ae825504a611143b582d70bad0c6616f911e846308c401442df841e00a215ec6b115561a446254251859e166a121c06f001d08f600c8ad8840f0f642d985ab0a1647e207dc201003208fa057c76b01f634aa02bc057015e442415e902283b316bc69b419f8b6e09748e2416d86360d9406191bc80e3262c4e0841d135100c602690530e29007e01885cd06fa01c40188c030b96067c0b685c90b7e08f44c291e31f3a1abc09987ef03b224dc49f893b062e35047f785431a6e0da47f081110b42110c00f89d321ba27da0b6c37d00e200c42e583cb02da081c026827904e60dc2103c37d0062172c0cf816d0b9216fc761802109a2166469e8c24839f08c4472419f86fa00c42e580e1130a478c099851b1e4103862e58c7680e300c42e68255006201c42e5898504aa094c128837d0b92090c2bd85fd060e141a038c25d004100c61be80710062478c0994031839e01c418c837d0dc217541e591e306d2353c08882df0062067c28d8dd5127e0384496419f86ba3c54782819f1e3100c6370837d1a9e0da48568031050a41fc3ee41d99e42081c61c8db7129101c6038827905bd01c60e785d5088e0df418c81d900e204cc1b481178222045a0ecc5451d860f2c790803d1ee236d40ec90e48633098c16fc37d01610b2e16f85b8839f073c370838106fa02c418f830b0ad6159c16581dd2422175a126cf97093e3e7a0ecc1c7038a3cfc0888f58839f0e040b6837d039e09842eb41cf86fa09547ce86a703b216741e5835d242202c41268111062242b43a38f59039e3ee218bc93b127e184c49b41f780ce07da16ac6d1124d07de0fb82d522850c3e2578568860f0c4405842eb8a86361216bcddb01ad0b1e351921485831ae42fe8e6a8577413468886130c8e0bbc87e42898c26334a0a8c5ff09060544092427d997a26ca130c31f0161088e19e822284b739343e385f709f109662c39034849305540ca4223844642f211dc68f1ca908ce37387e2844b0a44092406d8d7201b204cc5ff075a40fc4858631034a02620ecc33d086d054620283bc80df))))) (q (q (q (ReplayFast.packedGroup 6 0x113c24980dd81ba03860018f3281bb071c6dc8501002a1cba06cc46323a900160238f9508da00148ea8f96800b011c7ca803b1e66004400f80c108da3d846dc8733182e1cbc0e380650002478c7ce808f1bca14040a48ecb000a3d443c081b3053e432c20583e907223e6426a849901aa12ac33283251f420b4c7c94047808e030606e8f60817f3d4400884591fe61c0c26080bb9db23d82023cf61008e0044051870f017313040e481e4816f00643aa407b9d4e004403d4015a13242bc21080150291029e000825e814303ac0088ff30dfe445c68340038212013c0c380028113097c7754087869e1d5202fc54b237d014e00c89d680a313ec27f830909663e7a01dc1870315009622989631fe500460088f608037116c7ce4011810e004478a81791f3900460708ea702d2042400c8714801700640994003803204d2000c00100163baa000c0031f3e3d840ad8f9b092a064406c808f097e1e843cf87a5222e130411580a30002011401d85491efe3a9c1358f9305e2029a001c0031f2a3d840e4815b1f36036400880f501de3e4c7758c130e1e13041e681e88023000c7ca8f61039206440ad8f9b1d4e014c02087ab21ca3bac07883cd1f2500260818f3280073e7400480251d4e3d840e4815b1f3642ac39b85410022000c1f382db1f2d00460048f610392009475380ef1dd603d47c980110f01000e0778eeb000619dc34180bb1bc6379402280431efe3c54086805080133d8400480030d0219dc05f8de31bca05a40b9801b1e6500960128f6080a7002400186810cee02fc6f18de502d2006c90340118006030414f82a705463dfc7c88203052900260ad8f9b09f6014c7ca805f00123a9c10286fd0e06426426086391f2e14447ce8f3303a6058a004c05f00a63e5406c80ef00223bac7b08f970a223ccc004870f098236e202fc05f1ec200447cb8511010f3e740b98f328023014c7ca80ef1dd6011c0ad8f9b09f618e43c791170021017e27d80531f2a056c7cd8ea700be3e5c02081e080bf144429f405382b63e6c02984970926067c7d04059803204da029cf61004a3a9c07a805301623e740128ea701ea3e4c1e682d10392002c775808f09f6000c0c8815b1f3602fc05d805902d205e40b98f151e6614441618f97104601a41ee80a080b3023c20088bb1162021c41340258392002c775819100763e74010d1bf0e0613043cb400b82b63e6c07780f11d4e3e4c7b083cd039209d47ce40039f3a000c7538f6102fa0644396800b1dd63e740018ea71ec205f40788f9301b21c0c26091c280173d840018ea700763e740c891bf0dfe445c005400982b6304c7cd400381de3bac0ad8f9b00423e540048f971f3a3d8407a8f930006064406c8c130e1e1c4c2608541097e43e405b8fa1215605cc23481d90a223cca010c0091f2e000c0618de31bca0f9c23182068013056c7cd84931ec203bc7758f9d032202fc16d87a30f4243c488b875f1e2a0044004842109f614047998187004900460778eeb0017036405140039f3e002c7cb80031dd63d84047806902b63e6c24a819101b200442a48726802300440ad8f9b092a06ac75380f51f260b347c8805f0f4207fc88b80211cae3e62010c0b91efe08048e040119f4200447c980f51d4e3d84034819102b63e6c05f805901f61bb43d1879f226202243da8ff30c4a13840b4920702ee13ec01040fb80223e4c7b081cb01ea3a9c0ad8f9b092a185430c80890f6e151a044c191017e43c489884270a063fcc27d8f3302d205dc01040599d4e00ec7b0808f02b63e6c0c885490dfa0222008c08f00d2056c7cd819105a6190c0908f608007002c7cb80691f3e06440ad8f9b01e23e4c7b080031f3202540088fa105a6190c090401181de3a9c0ad8f9b1f3e064402c80111f29016624a80410e8900467cc83e51ec2072c0788f9300d2056c7cd8495032203640088f9121ea43c421084fd1f39004602c8f9901de3a9c0ad8f9b002204ac15a859901f504ae753812b1efd00460ad8f9b092a064406c86fd0e0e42642a08dd9098a167432083a080073d840e580f11f2601a40ad8f9b092a064406c80030dfa1c1c89890990a8243d400890f91f220f748748fa080073d840e580f11f2601a40ad8f9b092a064406c80c31bc6000c26290f90c823e840e78f9121ea05848788010839f17ac87486f10b5a1d9a0b0cf6101de3a9c0c88009011100460c8815b1f3603c47c990f91f42125406c84c50c8203bc75386e90b3a0e82001cf6101de3a9c034815b1f3612540c880d90f461e7c87881610a92000c0e8801102d2481c7a8842109f604420b0c0f11f26030c16982cd1f423e442f78487006a4702005cf9f02c2002a0d5c1ab0e06130487b8f9c83573d8401d8191011105860ad8f9b092a064402f87a322620b447c980f101ea3bac7b08ea7007602268df8f9c80bf06440ad8f9b01b212fa005c15b1f363e7c24a800b1dd603bc0788f9300be3a9c7b0815b1f36064406c80e10007018c3d1879f22621524001807680bf06440ad8f9b01b2131487c864102c23e82005cf61011e056c7cd8f9f092a064406081ab09f6073c327854900c600040058ea701ea3e4c0448f9900be11e414f82a7054617647bf82971f2102260318ea701120c0a0e7c19102b63e6c06c872683573e7c0e5808f02b63e6c24a80d90a7a) (ReplayFast.packedGroup 6 0x172c4ed89cd13aa03662018c18807b030426f801f23c602fc36d83b30cee046c47f868d0b8a354c194811f0ba217542e580cf126a0c5c01e856f0f99033e36d85d50ba2065c04280ce8183007c8f1811b0db6354c060811f1262065c058c2790161030600f91e30db60ecc33b811b11fe354c4e840bf81760e044f240bba3c6007a05cc5cb155101561d38054816f0064570403b807602dc2908c591ff2315201dc03b016f148462f403b8052083c0cc803b15e2172455587f10eda02e405b8ae112562e4a05ccadf09e60d2a05bc01f15561fbc80687f70dee063201dc0b7007630ac2928a20807702dc01d85710a62013c67c403b816e007c298821d0d1e17240c9803b001e1b8441784bb05d6159a01dc531043a17240c986ad130a3dd417790fd007502de05b85cd141d02de0a28a131432083c73440ad9ad22b7a036c3ad00d9029e2ed85a4800b072400240a1894e1fca044c58104b1021e19f8118808b1164022407b8bfe082203bc03f1a9500be2c0802e80ab0e5c02a405d984e01745904075807e04f4128405d8b96007c617805d141230bc02e8029041e211c4f9405d8b9208c402e85bf0b9230b403a82bc80bb08c461683a70dc2049c1be805d0b7e0bfc88240758fe21db404c8b8516d2294c17b91ff0b7e2e0202fc2df108d01766168b8514ea313c2df82831a32312a02dc4a9219d016635887f10fee1afc37b8057a006044c7b140558db60f52029c52d1375014628d81a71ba9013e1078144808f184c0b787df0c8900f60fd8937083a24c201dce7f0a620ec4106402583ae0f12010c02b15bd006e34882450b4d005636b8d52802300f401040019f3a00042798f1480171664235840a80131444181400581d21c02000c001000a00547ca80251f2e002c799810900223e6c31a8ea700ae002477584950922025c02a80ad21a23e7c7cc81310a220fbc1bc822c802300440058f33002a3e547ce80050c6a3a9c22c8052802300947cb84a700163ccc00a8f951f3a001400887030a76006c03a830909f618d475384590a6600140058f33004a3e5c184850f0212378c6f285ab010e051200dc02508ca3e5a005c0151f2a001400880010076042c7a8801b00163a9c020807b0e06130412f8f611db23baa005c03b000a002c04580251f2e00040028033008e022200dc10f021a00cc0128f97002a3e547ce8de31bca111c22a801a807700547ca8f9d000a00ec22c804e807700140288f510076013e0278ea680773d8400a8f951f3a0014008800100760112029c0050022014a028c0511f3e3e7427f813b002a3e5400280111ec2013c75381950082017c098805b028901460028600809f013c02c4045808246fa01dc70309823b6404440259f3a00547ca80050022000412f8eeb004a3ccc31a82991d4d009601d8f990932009201dc001000a097c77584171f3a004401d8f330a0200941268f61008a45ec7a8404593ba3b6201dcf9d002a3e542258005002218d47538ff30dfa42646fb8f9f21e602fa012c0051f3a00547ca844b002214043c28793207614ec76585331ea2051408580b6802b3e74002801100a23e5c00a8f9b0fda3bac02e8f99007601dc7538ff3004a1c0c27e850109823e7c79981dd1ec23b6409c8f50807701447cb8005002a3e6c3f68eeb1f3a00442298ea7007609cc13c8f331ec23dfc7c981c7008a0a9c3c0405d802a3e6c1f4846b219500560288f971f3a001400880010926113c02e87a30f3e44c412f8eeb1fe63a9c0018f331ec214040e3801480bb01447cb8f9d089e124c03b805d1d4d01de03a80050016022c8654075800a006490d405d81ce12fa029cff3014e3baa028c051000a014a02bc0111f3a116c7f987070a821c0c26080db000a12fc24a84911f3e3e6403a80bb1ea10146002800101120f9c230804782123ccc0858f51039a03f47ce801100a2052460b87330175006e7cd84a70b550026008820511521bba002c01100363e540048f9b000a3bac7b081b11ea2071407581e50e6644c41028ea70e62427c0ce80e08013006c7ca80051dd63d840d88f51038a06dc00880011bc637940048ea70082038c0f28733226201dc2238da70ca234b2004c0051dd6015400f80011bc6379400484a708ce42c412784d480133e5c00d8f9507be3e7403480051dd63d840d88f51038a02440db8055003e00046f18de52162093c02387bb05720ac48118f7f1f223e7c02581f31bee1e3c1cf80030011011e00880011f2603a40f2873321e237dc7cf84a908e2135200dc0051dd63d840d88f51038a015400f80011bc6379400d902d0182093c0238ea704f211b401d8f9d1f26135479980e90952040c3ac8f9e808f3e5c00880e303ca1ccc2609131008e3dfc8a584531f39011e8168de31bca46bc15a80571f263e441269144803700147758f6103623d440e280111f3603ac0f287332262006c0238ea706621cb2023cf9b00363e5c2498f61002203ac7ce844f01b9006e0028eeb00aa007c1f3801b1d4e118c2b28bcf0b7e1c7200dc0051dd63d840d88f51038a00447cd80eb03ca1ccc898872d00363e6a002c0051d4e3d840238f9b00360282023cf61000a3a9c0238f9500ba3e7406d8011000203047cb84531fe602e438140c188be129c26a90210b764292002cf61000a3e6c0238f9501823e7400880d91f2e)) (q (ReplayFast.packedGroup 6 0x7c081858d06320172081c019139a006456f85c9185a040c37083a70665040e00c8231146e2b7c2e48c2d15760bdc47485bf15a1033e00f88dd0056033c61840df860620542c090fa81b700ac00f40cf96fe0ec45e840bf81be0a9c17e40af846e00a2051c5a30001013e027892a80ab0154570408f9cce24ac57b4043892a075c02183c480d7184c2b7835d004a006c6a091ff1cea1fdc12885f30dee44e42ad8e9d092603b406d400583920b4400284c1019d015e12a848902220dca012caab004a1ac43498c5e804b1ac43488aab004a015c65f4025955601ac35a8aab0d5a310c01283d280d731b435a8aab05ce39c409640578d621a4435a8aab1e260b9c6364043834202fa012c159202606ba00bc20f011e1d6c3f18057234645bc320829f004a09fc15482ad05e60be405184bb0086387400b80ae808700341078cc704761ac43f8876d068e0d2c330832d008601aa051c00d046e089c2fe820f011e1f8c32286090b7e028c1768bda8147023c3f18cc704761ac43f8876d12562dd474e8b7c80d70034663823b0d621fdc2f9835d0c86028c38687092272091c2d385bf182a22fc07a8808804b083c047875b0fc6015c00691a322de0d74877876b0c12191c32282f305f212ec00b8e1d198e08ec35887f10eda0d1c1a5832d004a0ab402180a30e1a44e4123859900d50096107808f0eb61f8c02b916f0ed643bc30486450976005c32382f3004901ae2e6805d0b8209cc12e806a802f0d741f783e90b9a09c4139801700b9009600691a30bb2083c1ae8e1d198e08ec35887f10eda24ac1a3832d051a1d4c8c98b7d004a2022047c3230f52023a065c0d901950046008811480ef004403b40fb80221d3a07ac01112b903c6008810681df004484b40e1802240c206ec011101d036e0088cb481b300441cf40cf80220c32060c01122ed02fe00887768173004424740b5802211f2049c0931c5d02ce3118fad100902562018acc812713cc6aa40918b5e175a02ac1a900a9023e6d88346802300640478011155621ec35a88af09e602ca047c7f100321de443b8833113100be16f8e66802300bc008885c805f004405c884d00220ec4425401191ee004400f40138bfe069401781a3006a077c0a84011816a024404a80930db202fc83c83ad002610546f9808f056e033c7aa81b11e363d9c0608fbf0ad6111c0088eb108da13d47dd40cfa0f21b6406d9079002612b41d68df3056e024404987af149614e42a8854d24263ca47a9809301223d5c28088de811f41e40478ee11dda036477686d901b5023e0478095019e0eb483c80131be60acc779829f097a3b92067c3ad019e06f206dd1bb1d05033e83c80cf01b314e452540cf9b4237fc82f40138ce2425435d80cf053a004c06a9102819f19c483a8095012635b4700842520c2382205fc6d9012a023c04980bf0ce224a46978e0121be41842b440bf8172006405f40c18db244a40c08718817f175443b80bf1be6033c2e485fd0b7a030447540cf811e024c473886501b62332060c08f0126219445b88f311da0aac3ab8ebe817f023c04980bf1da2036406088951136147c06785bd1142036e20185f88183292c2a1808f012620cc3bd877d0dca099440680c1117222f445981290b7a23aa060c08f012620cc3be82650556023c04988330efa099440680c081b3218c43083b110e1033e44a889b0122023c47582bf083a3bec0da8f5a818317442e58914817f21dc05f811f0166226205fc08f012620a440e882510661df4132880d055620e42e4883e8173008c47b40b3919220ca058cf011c5d016e04d809d018e03244924055868e2b82029cfc1079a3db2023cd551aae1b3a011c395004500f66ba8e4c8047174400c8023070200f405c805b00460e0401e8aaf01821b6c6a98aa7003e1754551841d008e0154405403d804600f40298946807b0e0436d8d530b8a00f406085d5016602c40118acc8167008c36d8d5315a902c60b48141083a149c0598f4922363c9a02dc0b70047008c2e88053803e016c05840238046174436d85d50b9602fc1a1803d1aa6033c4c391e302663c74616840300a5033e36d8343007a3c846ad8132817f174405f80230686030401e86db0b8a354c2ea85cb2032309c64c841d2266033c7938cb723c6275a067c6db1aa6147c64c40bf8b1a04ba011c0230baa0a6a058c6db1aa60e0411680be80470e040118b370b96008c01e86db1aa60e042ea80cf016230846a78a4708061172058c3810046175406780b11641033e5a691e313d502c606c80c0804717542e286db1aa602c401180cf03aa453c69b8d891d8e11647ee40cf803e478c502402381620e0436d85c5076619cc06085cb06520d0c01e868d1aa6033c000859f0046308439d8728804700f436d85c51aa60e040ea8365229e0c6c01980231a72034c6a68134819f184c3048301019e0754613871103ce338453a40cf86ca0c6c01a825680b720bc02d80be8183007c2e291e3142102fe36d8566807b007c01e811b019d00f601e86db076619dc08d88ff0b8a02ec49b40558a8612ec4ec403d807a030408f8055003e478c05f83290db60ecc34685d50b962824516856f0641015636d8d53144a01544d440c1803e00f436d83b30cee046c47f91e313bd00f601e80c1003e478c36d83b30cee046c47f85d10baa) (ReplayFast.packedGroup 6 0x7600880070d861a1c780814301250046003827b1c5d003e13d80068013001c13d8009003d002e0038689231100268cf800708e212ac00380f709aa192c7158e2f00160024711400b800e3fdc2348e2108aa0172004c44f0ba60172003c0090ba6001a004c01d000e010400485c30ee5002600e80070022002c02e800908b21a2400f8007001e102c6bb801d1b66071c022864b1c920b4c0ba80e50966199c27d854d204a38f424e80dd00ee379c12e8dce801f003c36186c90cb23fdc7204009805a33c4005805d003a001c34486870816343422586f91a1e1dcc00485111f8a00ea016c02d0016017400e80070d12199c34386c9231634342258d0f0c96011c675848d00a301fc01d86f8808f003c6828007005a002c09d864b1a420b4c032801d0952199c00f854d19ee40940748173038e344c24e80fa805b002c02e8007001e1b0c36486591a2e113c22a8d0f1fee3432005cd1b0d12011c0078e1900ba115c0058e628023170c675400b803a002c2598063000e199c0168dbd0c9614447368d8105a605c40e3801f0a9a409472d849d002100b62e1914e800f001c08a400b80ba1a240168050800f002c2e3800700831a2402e80411a360146728844d008f102c721404180ba1a240168d0f0896461a016c05d0d12116471d4007800e1a24232805d005a33ec6eb84591b9e0f9c746810a805b002c344846500ba16d4253859d005a135420580f3008201160078d0508b23842020c04108b233fc1d48ce88083379c1d48d34805b003c00585b50b3a38646f783a91a7603cc050400b8016007600f86c30acd002e0058007003a1a2434385d7088e11940168051001e011c02280411a1a33dc6878cfb138e01a41ef8d0904ce33fc0f880730eca44e405c8637236a03f41ae8cf103121e72039c2d103fa02fc14f915f19d1010602084f11b9d010634486870bae111c07280790dfa428400786cb0d860f5c0208daf04ce369403a91b506ba35940c4873c80a3375c68d8e511b7a039416881c900f2038438284a109321da47368e5b0ec61bc4702404789e6346c3cc8dbc808b00746a28ced1aba01060e483cd02fa0a2a016c00f0d961b0c1eb80071c22341470c8dab1b92011437e90a11c1a099c6ef8637236a0d746b7873d09e606246a8401d808e34340258cfa80171a24343846b0bad001e138800700163882003cd09003a0974000800708ca017422c8e2e800f003c70680e51c6e1a2433586670d0e466c7118447000d0076007825d003a199c3378e0d1a12000471180e500820b3c22683df00ba43ac2e386fd0dfe38bc84c8df71c660dac01686f11bf21d24409836101fa35cc0ee815f02d21f4c6d7402d9c5e34242268041001e38340728e270932179407084fb038614043c18d72803b1a2434384650121003e058800f0d12102c13b8e21001e017400e871b04ee115c715401d84ee388c13b800f00ba1144715800f003a00b2023c041007e373a016c657233a44fc421401d8cda206a007c6cb0d92003c00e826d031d007613b800f01361b24335809d0882025c00e802d05de1a24343868b047e37e46998dcd0ba6171c16a82a510da21a4474886a801f003c02380c500e609dc02840c58116011a039c30b04ee098c03980c5020d01ce023808b04ee003c028c01f0d86159c1168249183d011e028844704ee098c13c826d1b5e00046848dcd01c607c43e586fd2142003c36586c30d92039c0238073019d039e00786cb023606ec08880cf918635ca058c27704f23422028c68b02661b2c36186c900a209dc02340518d121a1c345805080e71b2c3458116801f098c13c800f061601cc2e3805d01620324069843b019e09dc08140b1801e02c46c3867a816301cc2e3805d04f2048400780b102d20e4c08c91cf01ce38aa058c0730b8e155434382770161042e2798d48801f01cc2e180730cd6003c10d856104c6042c421871b1c59039e136859d1a1200046e680e708a20a0471186fd0b5e42846fa8e36821701cc2e3805d04f209dc7158d0908b638ba007c27700e6042c18983050252003c097812d025504be344868706723032096c5c700e504ae344812a801f1a24364800f0f123cac00f91850257017420584031c4104a634486c90252003c3c48f2b034e1a7459541298d0e2c1a085c10b02ba01cc337825506e5042e333866f02160b8c5b0410b821604862e18072821701cc12a85c7021604568cf801e821703e406780c909a9033e335866710860b2a039c07304ee098c06781078cce19bc343836b160d033e3438689021609b403980cf04c609dc2eb8115018b19ac333866f0d92041a039c6870d12042c13b85d70d961a2c1858073012604cc00f89a7230901ce09086870d12042c185827904c609dc13685d70cce19b41498d87018a10bc289807302890486085826d04ee0c2c18886890d0e175c3458dcd10f2045208cc6cb050904568c2801e821f043c30d860b19a9044e664838d1995043e1448cce821709e4085410d8006024a085c2770d12342432b85d31c56017422b918e820f42cc1b5800e8207342471584511c45033e36586c9031e086a02ec01f11ba0e1402e409581da029202ecc2f019e006402e8c27048600943f887c102062b7c04a8dba820730bc067805d1862309c1218c2b004a1a3c3f7885506562dfa02ecc2f019e))) (q (q (ReplayFast.packedGroup 6 0x3cb421f40398b02014402b402b80062e5a009c0250fe21f040108003002600ac2c784ed003616443f787f70dee1f5414f8b970d1e128c0fa8b911726225c01c8b6a805715c45c840138006006c009814501522e2a009c0250fe21f0404d8003041e35a45c84003803600ac35c85ff0006011400f40038056008401287f10eda006c0208a1918da000c4cd852f04820192001c3ad000617fc02d888915c6188c08d8f0303763e0c11180ab00250106010802b003617fc02d80250fde40343fb86f70fe21de43b68007076227fc5f283ad00d62f843538581009e36a4020827f0522396430487e70906017c0598abc80bf0cdc030404f841e24ac55e8337045208e402f40418a86006c1d680250fee1bdc6d48155051e013a015c021008201e401580250fe21a3c3f787d510aa0ec45f2839d23ed01e664580250fe21f043b68dbb09ee188c032c01915c5010602080250fe21f0400d80651915010601080250fe21db43e0801b00f20104107892b015a006c11489ad066e00943f887c1041e16442b68c8911de01ac64186a700be001a03cc0250fe21f0400d80659ad2083c020c0410289013e00d85ff04aa1a9c01287f70dee0bbc18986470d3a18240c240418152007a010c019008200841438ae2804300943f880210082083c3e08d69003e013c14383b11565013e3b6801b158e018c4ff4041800e006c0a283ad0c06019400f402b97222f8c1d88c8a804305ac00dc01b00f201bc0208021003e00641be80250fe21db401590c115be013c52e40218032010403c806f004a1fc400f91990041010600f801b00f20c7c037837d004a1fc43e08d69041e1e1c0a2401b80f201fc03780250fe21db43e08019003601046dd84f71475010603f8079003601bc54c802b1511006e03f809d00362a6c0488a5c803701e403f806f004a1fdc37b809d0036024c32287f10f822a542e38dbf00b9006e03c807f00de00943f887c1079616342ce8ca500360102049c09d012a01e4037807f004a1fc43b687c1014a188c0498091812a01e403780250fe21db4495821900fe188c04e837d0ef21f043f7835d0b1a1a3c04880b50142010205ac68f004a1fc43ea87ef0ae218347a390dd201e150c26e8475016310c400340a5813a01e4037807f004a1fc43ea87c10796298452e8d6923ee469c7ba40a184aa00040918805020203c204ec0790137036c037409580f201bc1be801900fe28f40358a3904aa0004519809501b62b7a04ac06f004a1fdc37b87f10faa0d741e58f0923ee02547ba407f80f201bc01287f10faa1f0400f919900fe026c00c837d00562b7c0568dbb0c1a183c3058aef04aa000455c8df5119e1d0c1f081ff08ed026e03c806f004a1fc48cc80b680ff01e403780250fe2466405b8079003201bc01287f70dee191c32280ed0fe2466400f87d50f820f2c0158adf015a235c8b0407980fe45bc03c407f94c601e403f8a7c812315cc1f190dc80ff01fc5b88b6f0426086401287fb0c7e1fc43b687c10d1e0ec452f885f00d6296c04883cf1d46245c1dd83b90c2e03ac04d409180fe2dc401287f10eda1fbc8068b6f0762084c52f885f00d6296c12a868f04321f041ae82fb05ea024436a83bb0c2e02d42e3800100ba0e0c1ff895f01de047c744409b81f6171c08f805d06920ffc19780ee812301fc5b880250fe21db45b783b114be0bd417d806b14b6095442f821304321fdc37b87c106ba0eec369864501ea12543cf80b5018200041c1895f023e0d2419780d907fe12fa01ccf751e8e3c248fb82fb03ae125401c407f834e024403f8a5481272a6c27b8dba80ff01fc01287ef0136024400c809314d6294451a8a690d1e06b2048c091233201e204dc01f0d7217ec30e8091006e46645318a5501270ec453e407f8b1a01fa048c58d0fe2009403fc00b0996007a03cc019006f2af455983b115c5004e0d28013006d01de6b881a3017901d628f805c80e7339c239805c80db16fc62b4003800601b2032c003028d018e001824e80bf000c440405180062622023c003106d01160018dc08077000c342401b8aee00943fb86f706ba346430591df11d207cc00d80ed007501065498a99151a01ac54d403b814a07ba016d11f166d007608f865d1b1d002e005817f029d002e005801181062fa2007c01915b5002e02e800b001e01bc4c8852b00de00443f8876d1c7100468268b12801f003c48f801e801f002c0378145041e447c4f5400b81fe01bc55480ff15da0f0455a4007800e008c20c40078832001c0058c6f001e0c440bd8a0a801f001c0058ba500322ba46358c6d14160e9c5418ca1001e002c003801100562d12008c00700160d145d2400f801e329a005cc6b141601bc1be80ba800f282c0038127003d001e0058c6b141608c42c6801918da0e9c2e48aeb150a32c4003800f95561fc43bc8db71f5a45fa005c01f18d631b45058019074e1b843f08adf00be2ea2004c40300b9001e5d585c91749000e003800f0006001c005808b0022002433386870cda09ec23485c704d238dc711851901460d8a007c00704f6024a005c00f00ba0044344800b1c46112c8c7400b800e00b47158009003a017400886890cce1a1c364800b1c4209cc134803b00a2453a01dcdcd000e09a400081f102d213ec08686fb1ae500b602e8011089e1154711800b1c41) (ReplayFast.packedGroup 6 0x3c022803f000200448a780351fc201d464c8009009d00fe25d803f003d013e2058fd6809b011400f400d801a1342025c0071a99000e00182108093000c4aa400d858e0032023d21300190116462800c80871b64006404180062f6201dc003117d00ce0018be08063000c5ef402b800625da014c0031301009e0018978803b000c603401780062c5a00ac3b30019002e0018c14800f0e640064001801a175400685c51fce0004760801d1fb20a6c0064001802e09a400082731f0a001c1ae800b06360d94069803302ce145a005c00d002e2eb40188d53002a1b1404280810b96009c39580291fb23fac00583bd00b609bc0a98088800f003400b80310ba20214040802700523fac16e859b0e8e40ec01580d3007640647ec85cb04f2002c7e18007222a3bda01dc00d004e00a47f582dd0b361d1c81d802b01a603240f88067175a3f9401885cb1ad61c743628fd907c2012c00580cb102a03f4137402b806200ec18d91c709f6055c0e1814d1e7900a625a863c800f025c0188085175a001c87d80df07860adc03e4007812e021406b84b3000d009e0068bad0062031c06880d506360f6439f85cb1ad60fcc7ec86c5102a08847f5800b8012002a00bc00d1fce3f7c00b8fd9004e172c2078fe51fce008476082791f863dbc24c806900760012013c00d1fce008476085d104f23bc477b8fc300d209cc7c2802b04d2000416781f1075244542cd809f00523fac11085d9004e0ba47db81f7076a0aba013c001059e2ee47f481d7004e0f347b74031801a3f9c00880311fbe008400b8ec11fb2013404682791dee1744134827307423f0c0008f85046a3faa018c00d0022010400c80431d8201340b68d530d8e00c47c14043801a00445d68fe7007600747ec873f20323fdc06180d3118a00547f5840b027e09f2020c0190076251c01f813312663c7a01fd129001900ee7b7803f00763b0201fc0191ede05a47f3817302f23cf478f81090e2900ee0be8fe6807300341c2801e806f175400640358b960032017c001110a381c27f8f3a8047014c00b906680231714006400f8ba2003600680038006007a006c00f00220ec40064003804600bc0bd8002805f008c13b91e3000500b60a58990800f001c058402b9dee3f0c1538f848053106c02e4025889e0172010c45300b9007622c805c803714b402e401788960172009c41d00b9001e27180068007000c50b401180062f9a007c003191d00360018b948017043c0894003800608c40054003801a000c4c880031902003c34781ed007500360058231003e003401287f10eda003c008892b00750046015800d00220e0c01287f10eda004c1ae800b053e003c00186ad1c62018c2eb859d04aa00040fc824b0e8612e410f804b1d41004e0b4800b053e003c00184470116241c7b88ec302361cb41a5916b0dfe00fc02440118016000c295852100ba2fcc6498183015208541d88b9c801b00340018f2a801b002c797801e8017007c005803700220034093802113c90046016800b001e2aac3f8876d005e001c008802d15561fc43b6800b006e02bc00780130a8600e400e80170052083c00d401d806a00cc08e4017806e002c2e4802d0af602bc8d1800f008e2f640148c5b002e0ec452b4013802200b455587f10eda002c01b857b015e468c2e4800f1012182484680291c3a083c423834b023e004c00e89f1008e288a00ec8090c1200a4107908d0d1e350400e89c900b2278a00ec57b015e468c023806c802713ac7ae81a50eea021c4af4011805a002c01b800f003a004400985bf000e00e42a18d410052005c53383b114b5004e00e802d15561fc43b680370d1e002c0078029041e004c014820f00b22c32008c01d005a00dc347800b008200a44e4801113c50106007800b006e00a400b89ca803b002c2e48a15005a002c020800b05be002c2df84df0a4200b455587f1006e17f42bd85c9001e211c00e80070072150c06687ad12d22f0c0cd83830145010655587f10eda172400c8029041e015201bc02d15561fc43b6800b001e00dc014820f011d00de016800b0b92010401b8b9105ca2e4a020c35d005a002c2e48037008229545c98aab0fee1bdc1f882f71eea16fc5e0404195561fdc37b8a51111e2ddc5bc8f751e8e3c2417982f9008500de0168aab0fe21db401b800a80430084005402d80160104014820f005a003a020cb97001600943f8876d006f026400740218632003a005c02100063cac015801f02f600ac00f80210016000c18e830b037201dc63140218056007c0df8037004200ee0018b8c80430ec4010403780062f7a015c003141d003e162801915c6001c00f802b0032003c57080370a86350400c802b0b7e2b7201bc01915c200e401b8ade807302bc0928227005100de00c8f7505de05ec01b402b8032000c56d400f80061724007402180063202002c0e90009006e733892b13c1004e733892b147d004610780588007000c03780110006004c7868b368027000c03780828007004c010801b0bfe016c00180250fe21db40158b9300d62e3c4fa83ad00721a0c1938337067a0cfc5598349003e001c08d8caf00f6070201cc9f5000e1ae45c9806b171e1604353803b00360eb42ff805b004a1fbc80684eb09d200e40209093008a182491091f310e9011600d8ea305de08bc0aa40418fce)) (q (ReplayFast.packedGroup 4 0xe400280130036005400b801d001239343e4862112b613cc394401d806a00144de4017806e006c01a8039000a01240018697001215bc7268e170f7e00940534015800a265a009c0390629000e01c80030c26003c59a4003876e184c0078002801b13bc276803d0691000613d8000801709dc000400784e20002002c007000300dc01f8001001e0034026801f007e0004007913f008600543468021008200fc0008011229e013c01a80130f06011c0b28279020a05a403a80170016007401d80230012136c7e48f771fea128400240178042010403a803f000200448a780508027009c0098269007e000407b80210022003c00b802309aa12a41ba4027802609a401f800101ee00840208011229e003c26a84ab095200ba011c5430045004e0108041009e00fc01a80111a9a2d9c013802b0052004c2b7861304661912010c021001e00fc000804509a1008601f8001004203dc0078054804300fc000800f004208b40258023239d008602b9067009e008489b89870047010c2b34021a0ce00fc0008011229e014c0108023006a2d9c03880590a023cdc743405998ae385c4cf4057807e000400780f900ab134426a80430301013e027801e80a3004c7f0404f801e004402780351996011462b807500123a82027c045001e013c0098c5a809f) (q (ReplayFast.packedGroup 2 0xcc000c015000e002c000800f006e167400b8003001200d4002840b005a3f247668f891ff645b411086fd0bb245046798fbd241612ac25a80728013005c00a8013023e00dc01a803900122bfc01840098012003200bc015006e00d40098c810012005c08f800d84b6198c0064017800a266a00ac00f006e) (ReplayFast.packedGroup 0 0xc8011007200045988003076e000464340038022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32573 : (runProg 6 (evenMask 217) (s32573,get4 s32573 0) p32573).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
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
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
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
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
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
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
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
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h31 h42 h46 h64 h80 h84 h93 h102 h106 h108 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u95 := (R u31 Z1553 31)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u45 := (R u62 (R u46 (R u42 Z2354 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2360 42) 46) 62)
  have u38 := (R u62 (R u46 (R u42 Z2365 42) 46) 62)
  have u14 := (R u62 (R u46 (R u42 Z2367 42) 46) 62)
  have good : Claims4 f s32573 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3875,(R Z7843 u108 108),(R u1 Z3 1)⟩,⟨(R u65 Z843 65),(R (R Z4983 u14 14) u45 45),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u42 Z1720 42),(R Z5635 u48 48),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R u126 Z2809 126),Z6472,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u84 Z181 84),Z4322,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1027,Z5279,Z1027,Z1027⟩,⟨Z1911,(R (R (R Z5742 u38 38) u102 102) u127 127),Z1911,Z1911⟩,⟨(R u121 Z2962 121),Z6740,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4599,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1206,(R Z5426 u93 93),Z1206,Z1206⟩,⟨Z2198,Z5980,Z2198,Z2198⟩,⟨Z3353,Z7040,Z3353,Z3353⟩⟩,⟨⟨(R Z570 u28 28),(R Z4837 u127 127),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1427,(R Z5527 u93 93),Z1427,Z1427⟩,⟨(R u121 Z2544 121),(R Z6218 u108 108),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3610,(R Z7508 u108 108),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3990,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z888 u20 20),(R Z5025 u14 14),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1787,(R (R Z5654 u38 38) u102 102),Z1787,Z1787⟩,⟨Z2839,(R Z6538 u28 28),Z2839,Z2839⟩⟩,⟨⟨(R Z268 u14 14),(R Z4399 u93 93),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1077,Z5314,Z1077,Z1077⟩,⟨(R u7 Z1996 7),(R (R Z5817 u45 45) u48 48),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3047 121),(R Z6796 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z467,(R Z4707 u127 127),Z467,Z467⟩,⟨(R u84 Z1227 84),(R (R Z5443 u38 38) u102 102),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u42 Z2245 42),Z6026,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3422,(R (R Z7133 u28 28) u108 108),Z3422,Z3422⟩⟩,⟨⟨(R Z625 u45 45),Z4871,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5558 u93 93) u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2629,Z6292,Z2629,Z2629⟩,⟨Z3690,(R Z7596 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4042,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z917,Z5209,Z917,Z917⟩,⟨Z1815,(R Z5691 u48 48),Z1815,Z1815⟩,⟨Z2878,Z6610,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z321 71),Z4455,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1124,(R Z5344 u45 45),Z1124,Z1124⟩,⟨(R Z2053 u38 38),(R Z5847 u48 48),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u126 Z3199 126),(R Z6843 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z503,(R Z4770 u93 93),Z503,Z503⟩,⟨(R Z1282 u93 93),(R Z5480 u127 127),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R Z2346 u110 110),Z6104,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3498,(R Z7254 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R Z4897 u127 127),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨(R u31 Z1566 31),(R Z5577 u93 93),(R u31 Z1566 31),(R u31 Z1566 31)⟩,⟨(R u116 Z2697 116),(R Z6340 u80 80),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3776,(R Z7690 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z88,(R Z4199 u93 93),Z88,Z88⟩,⟨(R u84 Z1002 84),(R (R Z5234 u93 93) u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u116 Z1847 116),(R (R (R (R Z5725 u38 38) u45 45) u48 48) u102 102),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u57 Z2946 57),Z6672,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4524 u38 38) u45 45) u102 102),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1158 71),(R (R Z5370 u38 38) u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2097 57),Z5869,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3306 126),Z6920,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z541,(R Z4817 u93 93),Z541,Z541⟩,⟨(R u31 Z1358 31),Z5504,(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨Z2488,Z6168,Z2488,Z2488⟩,⟨Z3545,(R (R Z7413 u28 28) u80 80),Z3545,Z3545⟩⟩,⟨⟨Z775,(R (R Z4952 u14 14) u93 93),Z775,Z775⟩,⟨(R u1 Z1666 1),(R (R Z5603 u38 38) u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6408,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3827,(R (R Z7750 u28 28) u108 108),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3883,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z854 65),(R (R Z5001 u14 14) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1754,Z5639,Z1754,Z1754⟩,⟨Z2825,Z6484,Z2825,Z2825⟩⟩,⟨⟨(R u84 Z186 84),(R Z4342 u48 48),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1046,(R Z5295 u48 48),Z1046,Z1046⟩,⟨(R Z1921 u102 102),(R (R Z5747 u38 38) u102 102),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6751,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4646 u45 45) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1212,(R (R Z5430 u93 93) u127 127),Z1212,Z1212⟩,⟨Z2213,(R Z5990 u28 28),Z2213,Z2213⟩,⟨Z3372,(R Z7075 u80 80),Z3372,Z3372⟩⟩,⟨⟨Z575,Z4847,Z575,Z575⟩,⟨(R u84 Z1431 84),(R (R (R (R Z5534 u38 38) u45 45) u93 93) u102 102),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u121 Z2551 121),(R Z6236 u80 80),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3619,(R Z7542 u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3999,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z895,(R (R (R Z5035 u14 14) u45 45) u127 127),Z895,Z895⟩,⟨Z1791,(R (R Z5658 u38 38) u102 102),Z1791,Z1791⟩,⟨Z2852,(R Z6548 u28 28),Z2852,Z2852⟩⟩,⟨⟨Z287,(R Z4408 u93 93),Z287,Z287⟩,⟨(R (R Z1098 u30 30) u54 54),Z5321,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2012 71),(R (R Z5827 u45 45) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z3060 121),Z6810,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z478,(R Z4718 u127 127),Z478,Z478⟩,⟨(R u57 Z1239 57),(R (R Z5455 u38 38) u102 102),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2252,Z6040,Z2252,Z2252⟩,⟨Z3437,Z7176,Z3437,Z3437⟩⟩,⟨⟨Z647,(R Z4875 u127 127),Z647,Z647⟩,⟨(R u126 Z1544 126),(R (R Z5562 u45 45) u93 93),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2637 u52 52),(R Z6304 u80 80),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3708,Z7613,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4062 u14 14),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z940 u20 20),Z5217,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1819,Z5699,Z1819,Z1819⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6626,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4467 u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1128,Z5349,Z1128,Z1128⟩,⟨Z2064,Z5853,Z2064,Z2064⟩,⟨(R u126 Z3204 126),Z6856,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z515,Z4790,Z515,Z515⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5485 u45 45),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2426 u48 48),Z6114,(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3505,(R Z7274 u108 108),Z3505,Z3505⟩⟩,⟨⟨(R u31 (R u7 Z713 7) 31),(R Z4922 u14 14),(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨(R u31 Z1578 31),(R Z5582 u93 93),(R u31 Z1578 31),(R u31 Z1578 31)⟩,⟨(R u116 (R u84 Z2705 84) 116),Z6358,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,⟨Z3783,(R Z7708 u108 108),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4236,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5243,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u116 Z1854 116),(R (R (R Z5729 u38 38) u45 45) u102 102),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u121 Z2950 121),Z6688,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4534 u38 38) u102 102),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1171 71),(R Z5391 u45 45),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2126 121),Z5954,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3319,(R Z6955 u108 108),Z3319,Z3319⟩⟩,⟨⟨Z546,(R Z4823 u93 93),Z546,Z546⟩,⟨(R Z1388 u95 95),(R Z5509 u93 93),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R (R Z2504 u80 80) u110 110),Z6180,(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3550,(R Z7437 u80 80),Z3550,Z3550⟩⟩,⟨⟨(R (R Z782 u14 14) u48 48),(R (R Z4958 u14 14) u45 45),(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨(R u65 Z1692 65),(R (R (R Z5607 u38 38) u102 102) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2751,Z6424,Z2751,Z2751⟩,⟨Z3833,(R Z7760 u28 28),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z3931 u38 38) u102 102),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z869,(R (R (R Z5007 u14 14) u38 38) u102 102),Z869,Z869⟩,⟨(R Z1762 u106 106),Z5643,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2829,Z6502,Z2829,Z2829⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4371 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1056,(R Z5302 u127 127),Z1056,Z1056⟩,⟨(R u7 Z1981 7),(R (R Z5795 u45 45) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3020 57),Z6757,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4666 u48 48),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1219 84),(R Z5435 u45 45),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2233,Z6004,Z2233,Z2233⟩,⟨Z3378,Z7088,Z3378,Z3378⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R (R Z4853 u38 38) u102 102),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨Z1436,(R (R (R Z5538 u38 38) u93 93) u102 102),Z1436,Z1436⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6252,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3645,(R Z7568 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4014,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z903 84),(R (R Z5055 u14 14) u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1797,(R (R (R Z5662 u38 38) u102 102) u127 127),Z1797,Z1797⟩,⟨Z2863,(R (R Z6556 u28 28) u108 108),Z2863,Z2863⟩⟩,⟨⟨(R Z296 u102 102),Z4421,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1105,(R Z5327 u93 93),Z1105,Z1105⟩,⟨(R u71 Z2019 71),(R Z5832 u45 45),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6823,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z488 u106 106),(R Z4742 u14 14),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R u57 Z1248 57),(R (R Z5459 u38 38) u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2262,Z6060,Z2262,Z2262⟩,⟨Z3470,(R Z7211 u108 108),Z3470,Z3470⟩⟩,⟨⟨Z683,(R Z4884 u48 48),Z683,Z683⟩,⟨(R u31 Z1557 31),(R (R Z5568 u48 48) u93 93),(R u31 Z1557 31),(R u31 Z1557 31)⟩,⟨(R u116 Z2646 116),(R (R Z6312 u28 28) u80 80),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3729,(R Z7627 u108 108),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4088 u14 14),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z945 84),(R Z5222 u93 93),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1825,(R Z5706 u127 127),Z1825,Z1825⟩,⟨(R u116 Z2916 116),(R Z6638 u108 108),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4485 u48 48),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u31 (R u7 Z1137 7) 31),Z5358,(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨(R Z2077 u102 102),Z5858,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u31 Z3229 31),Z6864,(R u31 Z3229 31),(R u31 Z3229 31)⟩⟩,⟨⟨Z522,(R (R Z4802 u38 38) u102 102),Z522,Z522⟩,⟨Z1331,(R Z5491 u48 48),Z1331,Z1331⟩,⟨Z2431,Z6126,Z2431,Z2431⟩,⟨Z3521,(R Z7322 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z720 7),(R Z4943 u14 14),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1653 u80 80) u95 95),(R (R Z5587 u38 38) u102 102),(R (R Z1653 u80 80) u95 95),(R (R Z1653 u80 80) u95 95)⟩,⟨(R u116 (R u84 Z2710 84) 116),Z6372,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,⟨Z3789,(R Z7723 u108 108),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4251 u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5253,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u116 Z1863 116),(R (R (R Z5733 u38 38) u48 48) u102 102),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u121 Z2954 121),Z6708,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4542 u38 38) u102 102),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1184,(R Z5416 u127 127),Z1184,Z1184⟩,⟨(R u46 (R u42 Z2147 42) 46),Z5962,(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,⟨Z3326,(R Z6982 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z551,Z4829,Z551,Z551⟩,⟨(R Z1392 u95 95),(R (R Z5514 u48 48) u93 93),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u57 Z2512 57),Z6192,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3568,(R (R (R Z7449 u28 28) u80 80) u108 108),Z3568,Z3568⟩⟩,⟨⟨(R u1 Z814 1),(R Z4963 u14 14),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1700 65),Z5622,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2766,(R Z6436 u108 108),Z2766,Z2766⟩,⟨Z3859,(R Z7767 u28 28),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3976 u14 14),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z884,(R (R (R (R Z5011 u14 14) u38 38) u102 102) u127 127),Z884,Z884⟩,⟨Z1770,Z5648,Z1770,Z1770⟩,⟨Z2834,(R Z6518 u108 108),Z2834,Z2834⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4379 u38 38) u93 93) u102 102),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1073 u93 93),Z5307,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u7 Z1990 7),Z5804,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3030 57),(R Z6785 u80 80),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z436,Z4694,Z436,Z436⟩,⟨Z1223,Z5439,Z1223,Z1223⟩,⟨(R Z2239 u108 108),Z6012,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3385,(R Z7108 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z599,(R (R Z4857 u38 38) u102 102),Z599,Z599⟩,⟨(R u84 Z1440 84),(R (R Z5551 u45 45) u93 93),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u116 Z2602 116),Z6272,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3653,(R Z7591 u28 28),Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z35,Z4027,Z35,Z35⟩,⟨Z907,Z5203,Z907,Z907⟩,⟨Z1805,Z5678,Z1805,Z1805⟩,⟨Z2874,(R Z6568 u28 28),Z2874,Z2874⟩⟩,⟨⟨(R u7 Z317 7),Z4435,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1114,(R (R Z5339 u93 93) u127 127),Z1114,Z1114⟩,⟨Z2024,(R (R Z5842 u48 48) u127 127),Z2024,Z2024⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6835 u108 108),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R Z492 u106 106),(R Z4747 u14 14),(R Z492 u106 106),(R Z492 u106 106)⟩,⟨(R u121 Z1270 121),Z5475,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2336,Z6084,Z2336,Z2336⟩,⟨Z3488,(R Z7244 u108 108),Z3488,Z3488⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),Z4889,(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨(R u31 Z1562 31),(R Z5573 u93 93),(R u31 Z1562 31),(R u31 Z1562 31)⟩,⟨Z2665,(R Z6328 u80 80),Z2665,Z2665⟩,⟨Z3754,(R (R Z7648 u28 28) u108 108),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4110 u14 14),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z998 84),(R (R Z5227 u45 45) u93 93),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1833,(R (R Z5721 u38 38) u102 102),Z1833,Z1833⟩,⟨Z2928,Z6656,Z2928,Z2928⟩⟩,⟨⟨Z334,Z4502,Z334,Z334⟩,⟨(R u7 Z1145 7),(R (R (R Z5366 u38 38) u48 48) u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2081,Z5864,Z2081,Z2081⟩,⟨(R u126 Z3302 126),(R Z6874 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z529,Z4811,Z529,Z529⟩,⟨Z1339,(R Z5498 u127 127),Z1339,Z1339⟩,⟨Z2440,Z6144,Z2440,Z2440⟩,⟨Z3528,(R (R Z7358 u28 28) u108 108),Z3528,Z3528⟩⟩,⟨⟨(R u71 Z742 71),(R Z4948 u14 14),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1657 u80 80) u95 95),(R (R Z5599 u38 38) u102 102),(R (R Z1657 u80 80) u95 95),(R (R Z1657 u80 80) u95 95)⟩,⟨Z2719,Z6392,Z2719,Z2719⟩,⟨Z3806,(R Z7743 u28 28),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4308,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R (R Z5261 u38 38) u48 48) u102 102),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R Z1894 u38 38),(R (R (R (R Z5737 u38 38) u48 48) u102 102) u127 127),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u121 Z2958 121),(R Z6727 u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4548 u38 38) u102 102),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1198,(R Z5422 u93 93),Z1198,Z1198⟩,⟨(R (R u42 Z2160 42) u58 58),(R Z5972 u80 80),(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,⟨Z3337,(R (R Z6997 u28 28) u108 108),Z3337,Z3337⟩⟩,⟨⟨Z559,Z4833,Z559,Z559⟩,⟨Z1423,(R Z5518 u93 93),Z1423,Z1423⟩,⟨(R u57 Z2524 57),Z6204,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3591,(R (R Z7470 u80 80) u108 108),Z3591,Z3591⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4973 u14 14) u93 93),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1706,(R Z5627 u45 45),Z1706,Z1706⟩,⟨Z2771,(R Z6454 u28 28),Z2771,Z2771⟩,⟨Z3863,(R Z7812 u108 108),Z3863,Z3863⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3880,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z845 65),(R Z4988 u14 14),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u42 Z1726 42),(R Z5636 u48 48),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u126 Z2813 126),Z6476,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u84 Z183 84),(R (R Z4325 u38 38) u102 102),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1032,(R Z5286 u45 45),Z1032,Z1032⟩,⟨Z1914,(R (R Z5743 u38 38) u102 102),Z1914,Z1914⟩,⟨(R u121 Z2963 121),Z6741,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4603,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1207 u20 20),(R Z5427 u93 93),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2207,Z5984,Z2207,Z2207⟩,⟨Z3355,(R Z7043 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R Z571 u28 28),(R (R Z4838 u38 38) u102 102),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u84 Z1428 84),(R Z5528 u93 93),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u121 Z2547 121),(R Z6220 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3611,(R Z7518 u108 108),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z3994 u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z891 84),(R Z5026 u14 14),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1788,(R (R (R Z5655 u38 38) u45 45) u102 102),Z1788,Z1788⟩,⟨Z2842,(R Z6542 u28 28),Z2842,Z2842⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R Z4402 u93 93),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨Z1079,Z5315,Z1079,Z1079⟩,⟨(R u7 Z1997 7),(R (R Z5819 u45 45) u48 48),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3048 121),Z6799,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z469,Z4711,Z469,Z469⟩,⟨Z1228,Z5449,Z1228,Z1228⟩,⟨(R u42 Z2246 42),Z6028,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3425,Z7145,Z3425,Z3425⟩⟩,⟨⟨Z629,Z4872,Z629,Z629⟩,⟨(R u126 Z1539 126),(R (R (R Z5559 u45 45) u48 48) u93 93),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2632,(R Z6296 u80 80),Z2632,Z2632⟩,⟨Z3691,Z7605,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4046 u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z932,Z5210,Z932,Z932⟩,⟨Z1816,(R (R Z5692 u48 48) u127 127),Z1816,Z1816⟩,⟨Z2888,(R Z6614 u108 108),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z322 71),Z4458,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1125,(R Z5345 u48 48),Z1125,Z1125⟩,⟨(R (R Z2054 u38 38) u48 48),(R (R Z5849 u48 48) u127 127),(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,⟨(R u126 Z3200 126),(R (R Z6844 u28 28) u108 108),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z509,Z4772,Z509,Z509⟩,⟨Z1288,(R (R Z5481 u45 45) u48 48),Z1288,Z1288⟩,⟨Z2401,Z6108,Z2401,Z2401⟩,⟨Z3500,Z7265,Z3500,Z3500⟩⟩,⟨⟨Z705,Z4901,Z705,Z705⟩,⟨(R u31 Z1568 31),(R Z5578 u93 93),(R u31 Z1568 31),(R u31 Z1568 31)⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z6348 u80 80),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨Z3778,(R Z7692 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4203,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z5236 u38 38) u102 102),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1848,(R (R (R Z5726 u38 38) u45 45) u102 102),Z1848,Z1848⟩,⟨(R u57 Z2947 57),(R Z6674 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4526 u38 38) u48 48) u102 102),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1161 71),(R (R (R Z5372 u38 38) u102 102) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2121 121),(R Z5870 u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z3315 u127 127),(R (R Z6936 u28 28) u80 80),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z543,(R (R Z4818 u45 45) u93 93),Z543,Z543⟩,⟨(R Z1365 u28 28),(R Z5505 u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2501 u108 108) u110 110),Z6172,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3546,(R Z7416 u80 80),Z3546,Z3546⟩⟩,⟨⟨(R Z779 u14 14),(R Z4953 u14 14),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u1 Z1668 1),(R (R Z5604 u38 38) u102 102),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6410 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3828,(R Z7751 u28 28),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3884,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z856 65),(R (R (R (R Z5004 u14 14) u38 38) u45 45) u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1759 u102 102) u106 106),Z5640,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2826,Z6492,Z2826,Z2826⟩⟩,⟨⟨(R u84 Z187 84),Z4350,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1047,(R Z5296 u48 48),Z1047,Z1047⟩,⟨(R Z1922 u102 102),(R (R (R Z5749 u38 38) u102 102) u127 127),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6753,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4648 u45 45) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1213 84),Z5431,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2226,(R Z5992 u28 28),Z2226,Z2226⟩,⟨Z3373,Z7082,Z3373,Z3373⟩⟩,⟨⟨Z580,(R Z4848 u127 127),Z580,Z580⟩,⟨Z1432,(R (R (R (R Z5535 u38 38) u48 48) u93 93) u102 102),Z1432,Z1432⟩,⟨Z2556,Z6240,Z2556,Z2556⟩,⟨Z3620,Z7547,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4002,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z899,(R Z5043 u14 14),Z899,Z899⟩,⟨Z1792,(R (R Z5659 u38 38) u102 102),Z1792,Z1792⟩,⟨Z2854,(R Z6550 u28 28),Z2854,Z2854⟩⟩,⟨⟨Z290,(R Z4412 u93 93),Z290,Z290⟩,⟨(R (R Z1100 u30 30) u54 54),Z5323,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2013 71),(R Z5828 u45 45),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z3069 u127 127),Z6811,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z480,(R Z4720 u127 127),Z480,Z480⟩,⟨(R u57 Z1242 57),(R (R (R Z5456 u38 38) u45 45) u102 102),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u42 Z2256 42),(R Z6044 u80 80),(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨Z3443,(R (R Z7192 u28 28) u80 80),Z3443,Z3443⟩⟩,⟨⟨(R Z649 u93 93),(R (R Z4876 u45 45) u48 48),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u126 Z1545 126),(R (R Z5563 u45 45) u93 93),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u116 Z2642 116),(R Z6306 u80 80),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3713,(R Z7614 u108 108),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4067 u14 14) u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z941 u20 20),Z5218,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1820,(R Z5701 u127 127),Z1820,Z1820⟩,⟨(R u116 Z2910 116),Z6628,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4470 u38 38) u102 102),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1129,(R Z5351 u127 127),Z1129,Z1129⟩,⟨Z2073,Z5854,Z2073,Z2073⟩,⟨(R u126 Z3206 126),Z6858,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z517,Z4794,Z517,Z517⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5487 u45 45) u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2427 u45 45),Z6116,(R Z2427 u45 45),(R Z2427 u45 45)⟩,⟨Z3506,Z7275,Z3506,Z3506⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4926 u14 14) u38 38) u102 102),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1606,(R (R Z5583 u93 93) u127 127),Z1606,Z1606⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6360,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨Z3784,Z7713,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4240,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1008 84),(R Z5246 u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u116 Z1856 116),(R (R (R Z5730 u38 38) u45 45) u102 102),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u121 Z2951 121),(R Z6692 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4535 u38 38) u102 102),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1174 71),(R Z5394 u45 45),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2128 121),Z5956,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3321,(R Z6961 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z547,(R (R Z4825 u93 93) u127 127),Z547,Z547⟩,⟨(R Z1389 u95 95),(R (R (R Z5510 u38 38) u93 93) u102 102),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R (R (R Z2506 u80 80) u108 108) u110 110),Z6184,(R (R (R Z2506 u80 80) u108 108) u110 110),(R (R (R Z2506 u80 80) u108 108) u110 110)⟩,⟨Z3563,(R (R Z7440 u80 80) u108 108),Z3563,Z3563⟩⟩,⟨⟨(R Z783 u48 48),(R Z4960 u14 14),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨(R u65 Z1694 65),Z5619,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2757,Z6428,Z2757,Z2757⟩,⟨Z3835,(R Z7762 u28 28),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3939,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z873,(R (R (R Z5008 u14 14) u38 38) u102 102),Z873,Z873⟩,⟨(R (R Z1763 u102 102) u106 106),Z5644,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2830,Z6508,Z2830,Z2830⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4374 u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1062,Z5303,Z1062,Z1062⟩,⟨(R u7 Z1984 7),(R Z5796 u48 48),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3021 57),Z6759,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4674,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1220 84),(R Z5436 u48 48),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2236 u108 108),Z6006,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3380,(R Z7091 u108 108),Z3380,Z3380⟩⟩,⟨⟨(R Z596 u108 108),(R (R Z4854 u38 38) u102 102),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u84 Z1437 84),(R (R (R Z5539 u38 38) u93 93) u102 102),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6256 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3647,(R Z7578 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4018 u45 45),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z904 84),(R Z5194 u93 93),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1799,(R Z5673 u48 48),Z1799,Z1799⟩,⟨Z2864,(R Z6558 u28 28),Z2864,Z2864⟩⟩,⟨⟨(R u7 Z304 7),Z4423,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1106,(R (R (R Z5329 u38 38) u93 93) u102 102),Z1106,Z1106⟩,⟨(R u71 Z2021 71),(R (R Z5834 u45 45) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6831,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z489 u106 106),(R (R Z4744 u14 14) u48 48),(R Z489 u106 106),(R Z489 u106 106)⟩,⟨(R u57 Z1250 57),(R (R Z5460 u38 38) u102 102),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2267 u48 48),(R Z6062 u28 28),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3471,(R Z7217 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z684,(R Z4885 u48 48),Z684,Z684⟩,⟨(R u31 Z1558 31),(R (R Z5569 u48 48) u93 93),(R u31 Z1558 31),(R u31 Z1558 31)⟩,⟨(R u116 Z2647 116),(R Z6318 u80 80),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3732,(R Z7629 u108 108),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4096 u14 14) u48 48),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z948 84),(R Z5223 u93 93),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1827,(R (R (R Z5717 u38 38) u45 45) u102 102),Z1827,Z1827⟩,⟨(R u116 Z2917 116),(R Z6640 u108 108),(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4486 u48 48),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1139 7),(R Z5362 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2078 u102 102),(R Z5859 u127 127),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u31 Z3231 31),(R Z6865 u108 108),(R u31 Z3231 31),(R u31 Z3231 31)⟩⟩,⟨⟨Z523,Z4804,Z523,Z523⟩,⟨Z1336,(R (R Z5493 u48 48) u127 127),Z1336,Z1336⟩,⟨Z2432,Z6128,Z2432,Z2432⟩,⟨Z3522,Z7336,Z3522,Z3522⟩⟩,⟨⟨(R u31 (R u7 Z722 7) 31),(R (R Z4944 u14 14) u45 45),(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨(R Z1654 u95 95),Z5589,(R Z1654 u95 95),(R Z1654 u95 95)⟩,⟨(R u116 (R u84 Z2711 84) 116),Z6376,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,⟨Z3801,(R Z7727 u108 108),Z3801,Z3801⟩⟩⟩,⟨⟨⟨Z141,Z4266,Z141,Z141⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5255,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R Z1866 u108 108),(R (R (R Z5734 u38 38) u48 48) u102 102),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u121 Z2955 121),(R Z6716 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4543 u38 38) u102 102),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1186,(R Z5418 u93 93),Z1186,Z1186⟩,⟨(R u46 (R u42 Z2149 42) 46),Z5964,(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,⟨Z3327,Z6986,Z3327,Z3327⟩⟩,⟨⟨Z553,(R Z4830 u45 45),Z553,Z553⟩,⟨(R Z1393 u95 95),(R Z5515 u93 93),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u57 Z2515 57),(R Z6194 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3570,(R (R Z7452 u28 28) u80 80),Z3570,Z3570⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4967 u14 14) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1701 65),Z5623,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2767,Z6440,Z2767,Z2767⟩,⟨Z3860,Z7798,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3982,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z885 u20 20),(R (R Z5021 u14 14) u45 45),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1771,(R Z5649 u127 127),Z1771,Z1771⟩,⟨Z2836,(R Z6520 u108 108),Z2836,Z2836⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4387 u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1074 u93 93),(R Z5309 u127 127),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u7 Z1992 7),(R Z5806 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3031 57),(R Z6786 u80 80),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z440,Z4696,Z440,Z440⟩,⟨Z1224,Z5440,Z1224,Z1224⟩,⟨(R Z2240 u108 108),(R Z6014 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3386,Z7112,Z3386,Z3386⟩⟩,⟨⟨(R Z620 u14 14),(R (R (R Z4858 u38 38) u102 102) u127 127),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1443,(R (R Z5552 u48 48) u93 93),Z1443,Z1443⟩,⟨Z2611,Z6276,Z2611,Z2611⟩,⟨Z3661,(R Z7592 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4030,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z908,Z5205,Z908,Z908⟩,⟨Z1808,(R Z5679 u127 127),Z1808,Z1808⟩,⟨(R Z2875 u127 127),Z6602,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4441 u48 48),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1118,Z5340,Z1118,Z1118⟩,⟨Z2030,(R Z5843 u48 48),Z2030,Z2030⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6840 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z493,(R Z4748 u14 14),Z493,Z493⟩,⟨(R u121 Z1271 121),Z5476,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2342 u110 110),(R Z6086 u108 108),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3489,(R Z7250 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),Z4891,(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨(R u31 Z1563 31),(R Z5574 u93 93),(R u31 Z1563 31),(R u31 Z1563 31)⟩,⟨(R u116 Z2693 116),(R Z6332 u80 80),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3756,Z7661,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4114 u14 14),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z999 84),(R Z5230 u93 93),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1836,(R (R Z5722 u38 38) u102 102),Z1836,Z1836⟩,⟨(R u57 Z2939 57),(R Z6658 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4506,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u31 (R u7 Z1146 7) 31),(R (R Z5367 u38 38) u102 102),(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨(R Z2082 u102 102),(R Z5865 u127 127),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u126 Z3303 126),Z6875,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z535,(R Z4812 u127 127),Z535,Z535⟩,⟨Z1340,Z5500,Z1340,Z1340⟩,⟨(R Z2451 u127 127),Z6148,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3530,(R Z7379 u108 108),Z3530,Z3530⟩⟩,⟨⟨(R u71 Z746 71),(R Z4949 u14 14),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1658 u80 80),(R (R (R Z5600 u38 38) u45 45) u102 102),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2735,Z6400,Z2735,Z2735⟩,⟨Z3823,(R (R Z7744 u28 28) u108 108),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4311 u127 127),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R Z5262 u38 38) u102 102),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R (R Z1895 u38 38) u45 45),(R (R Z5738 u38 38) u102 102),(R (R Z1895 u38 38) u45 45),(R (R Z1895 u38 38) u45 45)⟩,⟨(R u121 Z2959 121),Z6734,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z386 u80 80),(R (R (R Z4550 u38 38) u102 102) u127 127),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1202,(R (R Z5423 u45 45) u93 93),Z1202,Z1202⟩,⟨Z2189,Z5974,Z2189,Z2189⟩,⟨Z3341,(R Z7018 u108 108),Z3341,Z3341⟩⟩,⟨⟨Z561,Z4834,Z561,Z561⟩,⟨Z1424,(R Z5519 u93 93),Z1424,Z1424⟩,⟨(R u121 Z2538 121),Z6208,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3593,(R (R Z7479 u80 80) u108 108),Z3593,Z3593⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z4975 u14 14) u93 93),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1712,(R Z5629 u45 45),Z1712,Z1712⟩,⟨(R u126 Z2800 126),(R Z6456 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3864,(R Z7814 u108 108),Z3864,Z3864⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3881,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z847 65),(R (R (R Z4991 u14 14) u38 38) u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u42 Z1732 42),(R (R Z5637 u48 48) u127 127),(R u42 Z1732 42),(R u42 Z1732 42)⟩,⟨(R u126 Z2816 126),(R Z6478 u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u84 Z184 84),(R (R Z4326 u38 38) u102 102),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1038,(R Z5289 u45 45),Z1038,Z1038⟩,⟨(R Z1919 u102 102),(R (R Z5744 u38 38) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u121 Z2964 121),(R Z6744 u108 108),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4624 u45 45) u48 48),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u84 Z1209 84),(R Z5428 u93 93),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2210,Z5986,Z2210,Z2210⟩,⟨Z3357,(R Z7058 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R Z572 u28 28),Z4840,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u84 Z1429 84),(R (R Z5531 u93 93) u127 127),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u121 Z2548 121),Z6224,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3613,(R Z7526 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z3995 u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z892 84),(R (R Z5028 u14 14) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1789,(R (R (R Z5656 u38 38) u48 48) u102 102),Z1789,Z1789⟩,⟨Z2843,(R Z6544 u28 28),Z2843,Z2843⟩⟩,⟨⟨(R Z270 u38 38),(R Z4405 u93 93),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1082,(R (R Z5316 u38 38) u102 102),Z1082,Z1082⟩,⟨(R u71 Z2007 71),(R (R (R Z5822 u45 45) u48 48) u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3058 121),(R Z6802 u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z472,Z4712,Z472,Z472⟩,⟨Z1232,Z5451,Z1232,Z1232⟩,⟨Z2250,Z6032,Z2250,Z2250⟩,⟨Z3427,(R Z7148 u108 108),Z3427,Z3427⟩⟩,⟨⟨Z632,Z4873,Z632,Z632⟩,⟨(R u126 Z1541 126),(R (R Z5560 u45 45) u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2634 u52 52),(R Z6298 u80 80),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3692,Z7607,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4058 u14 14),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z935,(R (R Z5211 u38 38) u102 102),Z935,Z935⟩,⟨Z1817,Z5696,Z1817,Z1817⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z6616 u108 108),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),Z4462,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1126,Z5346,Z1126,Z1126⟩,⟨(R Z2055 u48 48),(R (R Z5851 u48 48) u127 127),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u126 Z3201 126),(R Z6845 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z512,Z4778,Z512,Z512⟩,⟨Z1296,(R Z5482 u45 45),Z1296,Z1296⟩,⟨(R (R Z2423 u45 45) u48 48),(R Z6110 u80 80),(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,⟨Z3501,(R Z7268 u108 108),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z707 7),(R Z4903 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u31 Z1574 31),(R (R Z5580 u93 93) u127 127),(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z6352,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨Z3780,(R (R Z7693 u28 28) u108 108),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4211 u38 38) u102 102),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1004 84),(R Z5239 u45 45),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u116 Z1850 116),(R (R (R Z5727 u38 38) u45 45) u102 102),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6676 u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4530 u38 38) u102 102),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1165 71),(R Z5383 u48 48),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2123 121),(R Z5871 u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3317,(R Z6940 u80 80),Z3317,Z3317⟩⟩,⟨⟨Z544,(R Z4820 u93 93),Z544,Z544⟩,⟨Z1375,(R Z5507 u127 127),Z1375,Z1375⟩,⟨(R (R (R Z2502 u80 80) u108 108) u110 110),(R Z6174 u80 80),(R (R (R Z2502 u80 80) u108 108) u110 110),(R (R (R Z2502 u80 80) u108 108) u110 110)⟩,⟨Z3547,(R (R Z7419 u80 80) u108 108),Z3547,Z3547⟩⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R (R (R Z4955 u14 14) u38 38) u102 102),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨(R u1 Z1672 1),(R (R Z5605 u38 38) u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6412 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3829,(R Z7754 u28 28),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3895,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z859,(R (R (R (R Z5005 u14 14) u38 38) u48 48) u102 102),Z859,Z859⟩,⟨(R (R Z1760 u102 102) u106 106),Z5641,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2827,(R Z6494 u28 28),Z2827,Z2827⟩⟩,⟨⟨Z189,Z4359,Z189,Z189⟩,⟨Z1049,Z5299,Z1049,Z1049⟩,⟨Z1923,(R (R (R Z5751 u38 38) u102 102) u127 127),Z1923,Z1923⟩,⟨Z3018,(R Z6754 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z421 65),(R Z4650 u48 48),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1215 84),(R (R Z5432 u38 38) u102 102),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2228,Z5998,Z2228,Z2228⟩,⟨Z3375,Z7084,Z3375,Z3375⟩⟩,⟨⟨(R Z593 u80 80),(R (R Z4850 u38 38) u102 102),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1433,(R (R (R Z5536 u38 38) u93 93) u102 102),Z1433,Z1433⟩,⟨Z2560,Z6244,Z2560,Z2560⟩,⟨Z3642,(R Z7548 u108 108),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4005 u38 38) u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z901 84),(R (R Z5046 u14 14) u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1793,(R (R Z5660 u38 38) u102 102),Z1793,Z1793⟩,⟨Z2855,(R Z6552 u28 28),Z2855,Z2855⟩⟩,⟨⟨Z294,(R Z4416 u93 93),Z294,Z294⟩,⟨(R (R Z1101 u30 30) u54 54),Z5324,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2016 71),(R Z5829 u45 45),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3071,Z6813,Z3071,Z3071⟩⟩,⟨⟨Z483,(R Z4734 u14 14),Z483,Z483⟩,⟨(R u57 Z1244 57),(R (R (R Z5457 u38 38) u48 48) u102 102),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u42 Z2257 42),Z6052,(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨Z3445,(R Z7195 u80 80),Z3445,Z3445⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z4882 u45 45) u127 127),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u126 Z1546 126),(R (R (R Z5565 u45 45) u93 93) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u116 Z2644 116),(R Z6308 u80 80),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3716,Z7615,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4071 u14 14),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z942 u20 20),Z5219,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1822,Z5702,Z1822,Z1822⟩,⟨(R u116 Z2911 116),Z6632,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4471 u38 38) u102 102),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1132 7),(R (R Z5352 u38 38) u102 102),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2074,(R Z5856 u127 127),Z2074,Z2074⟩,⟨(R u126 Z3208 126),(R Z6859 u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z518,(R Z4799 u93 93),Z518,Z518⟩,⟨Z1317,(R Z5488 u48 48),Z1317,Z1317⟩,⟨Z2428,Z6120,Z2428,Z2428⟩,⟨Z3517,(R Z7283 u108 108),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z716 7),(R Z4940 u14 14),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u31 Z1614 31),(R (R Z5585 u93 93) u127 127),(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨(R u116 (R u84 Z2708 84) 116),(R Z6362 u28 28),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,⟨Z3786,(R Z7714 u108 108),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4244,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5249,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1857,(R (R (R (R Z5731 u38 38) u45 45) u102 102) u127 127),Z1857,Z1857⟩,⟨(R u121 Z2952 121),(R Z6698 u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4539 u38 38) u102 102),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1177 u95 95),(R Z5407 u127 127),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u46 (R u42 Z2141 42) 46),Z5958,(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,⟨Z3322,Z6976,Z3322,Z3322⟩⟩,⟨⟨Z548,Z4826,Z548,Z548⟩,⟨(R Z1390 u95 95),(R Z5512 u93 93),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2507,Z6188,Z2507,Z2507⟩,⟨Z3564,(R (R Z7446 u28 28) u80 80),Z3564,Z3564⟩⟩,⟨⟨(R (R Z784 u14 14) u48 48),(R Z4961 u14 14),(R (R Z784 u14 14) u48 48),(R (R Z784 u14 14) u48 48)⟩,⟨(R u65 Z1695 65),Z5620,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2758,Z6432,Z2758,Z2758⟩,⟨Z3854,(R (R Z7763 u28 28) u108 108),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3947 u48 48),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z881,(R (R (R Z5009 u14 14) u38 38) u102 102),Z881,Z881⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z5646 u127 127),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2832,Z6512,Z2832,Z2832⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4375 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1070 u93 93),Z5304,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1986 7),(R Z5800 u48 48),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3022 57),(R Z6760 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4683,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1221 84),Z5437,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2237 u108 108),Z6008,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3382,(R Z7097 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R (R Z4855 u38 38) u102 102),(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨(R u84 Z1438 84),(R (R (R Z5540 u38 38) u93 93) u102 102),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6264,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3649,(R Z7589 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4022 u48 48),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z905 84),Z5195,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1802,Z5674,Z1802,Z1802⟩,⟨(R Z2872 u127 127),(R Z6560 u28 28),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4426 u38 38) u102 102),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1108,(R Z5334 u93 93),Z1108,Z1108⟩,⟨(R u71 Z2022 71),(R (R Z5836 u45 45) u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6832,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4745 u14 14),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u57 Z1251 57),(R (R Z5461 u38 38) u102 102),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2332,Z6070,Z2332,Z2332⟩,⟨Z3472,(R Z7223 u108 108),Z3472,Z3472⟩⟩,⟨⟨Z686,(R Z4887 u48 48),Z686,Z686⟩,⟨(R u31 Z1559 31),(R (R (R Z5571 u48 48) u93 93) u127 127),(R u31 Z1559 31),(R u31 Z1559 31)⟩,⟨(R u116 Z2649 116),(R Z6320 u80 80),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3750,(R Z7639 u108 108),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4098 u14 14),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z952 84),(R (R (R Z5224 u38 38) u93 93) u102 102),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1829,(R (R Z5719 u38 38) u102 102),Z1829,Z1829⟩,⟨(R u116 Z2921 116),Z6644,(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨(R u71 Z332 71),Z4494,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1141 7),(R (R Z5364 u38 38) u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2079 u102 102),(R Z5861 u127 127),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6866,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z525,Z4807,Z525,Z525⟩,⟨Z1337,Z5495,Z1337,Z1337⟩,⟨Z2434,(R Z6130 u28 28),Z2434,Z2434⟩,⟨Z3524,Z7337,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z723 7),(R Z4946 u14 14),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1655 u80 80) u95 95),(R Z5591 u48 48),(R (R Z1655 u80 80) u95 95),(R (R Z1655 u80 80) u95 95)⟩,⟨(R u116 (R u84 Z2712 84) 116),Z6380,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,⟨Z3803,(R Z7729 u108 108),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4270 u38 38) u102 102),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1013 84),(R Z5257 u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1871,(R (R (R Z5735 u38 38) u48 48) u102 102),Z1871,Z1871⟩,⟨(R u121 Z2956 121),Z6723,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4546 u38 38) u102 102),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1191,(R Z5419 u93 93),Z1191,Z1191⟩,⟨(R u42 Z2151 42),Z5968,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z3328,(R Z6988 u108 108),Z3328,Z3328⟩⟩,⟨⟨Z555,(R Z4831 u48 48),Z555,Z555⟩,⟨Z1421,(R Z5516 u93 93),Z1421,Z1421⟩,⟨(R u57 Z2516 57),(R Z6196 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3572,(R Z7461 u80 80),Z3572,Z3572⟩⟩,⟨⟨(R u1 Z819 1),(R (R (R (R Z4968 u14 14) u38 38) u93 93) u102 102),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u65 Z1703 65),(R Z5624 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2769,Z6448,Z2769,Z2769⟩,⟨Z3861,(R Z7799 u108 108),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3983,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z886 u20 20),(R (R Z5022 u14 14) u48 48),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1773,(R Z5651 u127 127),Z1773,Z1773⟩,⟨Z2837,Z6524,Z2837,Z2837⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4390 u45 45) u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1075 u93 93),(R Z5311 u127 127),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u7 Z1993 7),Z5809,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3032 57),(R Z6788 u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z443,Z4698,Z443,Z443⟩,⟨(R u84 Z1225 84),Z5441,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2241,(R Z6016 u108 108),Z2241,Z2241⟩,⟨Z3388,(R Z7129 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R (R Z621 u14 14) u45 45),(R Z4869 u48 48),(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨(R u31 Z1458 31),(R Z5553 u93 93),(R u31 Z1458 31),(R u31 Z1458 31)⟩,⟨Z2613,(R Z6280 u108 108),Z2613,Z2613⟩,⟨Z3663,(R (R Z7593 u28 28) u108 108),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4038,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z910,(R Z5207 u127 127),Z910,Z910⟩,⟨Z1813,(R (R Z5686 u45 45) u127 127),Z1813,Z1813⟩,⟨(R Z2876 u127 127),Z6606,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z319 71),Z4447,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1121,(R (R Z5341 u38 38) u102 102),Z1121,Z1121⟩,⟨Z2036,(R Z5844 u48 48),Z2036,Z2036⟩,⟨(R u126 Z3195 126),(R Z6841 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z497,(R Z4749 u14 14),Z497,Z497⟩,⟨(R u121 Z1276 121),Z5478,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2344 u110 110),Z6092,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3491,(R Z7252 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R Z4893 u127 127),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨(R u31 Z1564 31),(R Z5575 u93 93),(R u31 Z1564 31),(R u31 Z1564 31)⟩,⟨(R u116 Z2694 116),(R (R Z6334 u80 80) u108 108),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3763,(R Z7663 u108 108),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4119 u14 14) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5231 u93 93),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R Z1839 u52 52),(R (R Z5723 u38 38) u102 102),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u57 Z2941 57),(R Z6660 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4510 u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1148 7),(R (R Z5368 u38 38) u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2083,Z5866,Z2083,Z2083⟩,⟨(R u126 Z3304 126),(R Z6878 u108 108),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z538,(R Z4813 u93 93),Z538,Z538⟩,⟨Z1341,(R Z5502 u127 127),Z1341,Z1341⟩,⟨(R Z2452 u127 127),(R Z6154 u108 108),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3531,(R (R Z7401 u28 28) u80 80),Z3531,Z3531⟩⟩,⟨⟨(R u71 Z749 71),(R Z4950 u14 14),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1659,(R (R (R Z5601 u38 38) u48 48) u102 102),Z1659,Z1659⟩,⟨Z2738,Z6404,Z2738,Z2738⟩,⟨Z3825,(R Z7747 u28 28),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4317,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1017 84),(R (R (R Z5267 u38 38) u102 102) u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1897 u45 45),(R (R Z5739 u38 38) u102 102),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u121 Z2960 121),Z6735,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z387,(R Z4594 u48 48),Z387,Z387⟩,⟨(R Z1203 u20 20),(R (R Z5424 u48 48) u93 93),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2194,Z5976,Z2194,Z2194⟩,⟨Z3351,(R Z7027 u108 108),Z3351,Z3351⟩⟩,⟨⟨Z564,Z4835,Z564,Z564⟩,⟨(R u84 Z1425 84),(R (R Z5520 u93 93) u127 127),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u121 Z2541 121),Z6212,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3594,(R (R Z7485 u80 80) u108 108),Z3594,Z3594⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z4976 u14 14) u93 93),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u42 Z1714 42),(R (R Z5631 u45 45) u127 127),(R u42 Z1714 42),(R u42 Z1714 42)⟩,⟨(R u126 Z2803 126),Z6464,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3866,(R Z7823 u108 108),Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3882,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z849 65),(R (R Z4994 u14 14) u45 45),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1741,Z5638,Z1741,Z1741⟩,⟨(R Z2821 u102 102),(R Z6480 u108 108),(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨Z185,(R (R Z4327 u38 38) u102 102),Z185,Z185⟩,⟨Z1044,(R Z5294 u48 48),Z1044,Z1044⟩,⟨(R Z1920 u102 102),(R (R (R Z5746 u38 38) u102 102) u127 127),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6749 u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4630 u45 45),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1210,(R Z5429 u93 93),Z1210,Z1210⟩,⟨Z2212,Z5988,Z2212,Z2212⟩,⟨Z3359,(R (R Z7072 u28 28) u80 80),Z3359,Z3359⟩⟩,⟨⟨Z574,(R Z4842 u48 48),Z574,Z574⟩,⟨Z1430,(R (R (R Z5533 u38 38) u93 93) u102 102),Z1430,Z1430⟩,⟨(R u121 Z2550 121),Z6232,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3616,(R (R Z7527 u28 28) u108 108),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3997,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z894 84),(R (R (R Z5029 u14 14) u45 45) u48 48),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1790,(R (R Z5657 u38 38) u102 102),Z1790,Z1790⟩,⟨Z2848,(R Z6546 u28 28),Z2848,Z2848⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),(R Z4407 u93 93),(R (R Z271 u14 14) u38 38),(R (R Z271 u14 14) u38 38)⟩,⟨Z1088,Z5318,Z1088,Z1088⟩,⟨(R u71 Z2010 71),(R Z5824 u45 45),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z3059 121),(R Z6808 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z477,Z4716,Z477,Z477⟩,⟨Z1235,(R Z5453 u127 127),Z1235,Z1235⟩,⟨Z2251,Z6036,Z2251,Z2251⟩,⟨Z3428,(R Z7154 u108 108),Z3428,Z3428⟩⟩,⟨⟨(R Z646 u93 93),Z4874,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u126 Z1542 126),(R (R Z5561 u45 45) u93 93),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2635 u52 52),(R Z6300 u80 80),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3696,(R Z7608 u108 108),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4060 u14 14),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z938 u20 20),Z5213,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1818,Z5698,Z1818,Z1818⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6620,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4466 u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1127,Z5348,Z1127,Z1127⟩,⟨Z2061,(R (R Z5852 u48 48) u127 127),Z2061,Z2061⟩,⟨(R u126 Z3203 126),(R Z6847 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z514,(R (R Z4788 u38 38) u102 102),Z514,Z514⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5484 u45 45),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2425 u45 45) u48 48),(R Z6112 u80 80),(R (R Z2425 u45 45) u48 48),(R (R Z2425 u45 45) u48 48)⟩,⟨Z3503,Z7273,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z710 7),(R Z4921 u14 14),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u31 Z1577 31),(R Z5581 u93 93),(R u31 Z1577 31),(R u31 Z1577 31)⟩,⟨(R u116 (R u84 Z2702 84) 116),Z6356,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,⟨Z3782,Z7705,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4234,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z5242,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1851,(R (R (R Z5728 u38 38) u45 45) u102 102),Z1851,Z1851⟩,⟨(R u121 Z2949 121),Z6680,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4531 u38 38) u102 102),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1167 71),(R Z5389 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2125 121),(R Z5872 u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3318,(R (R Z6942 u80 80) u108 108),Z3318,Z3318⟩⟩,⟨⟨Z545,(R Z4822 u93 93),Z545,Z545⟩,⟨Z1381,(R Z5508 u127 127),Z1381,Z1381⟩,⟨(R (R (R Z2503 u80 80) u108 108) u110 110),(R Z6176 u80 80),(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R (R Z2503 u80 80) u108 108) u110 110)⟩,⟨Z3548,(R Z7428 u80 80),Z3548,Z3548⟩⟩,⟨⟨(R (R Z781 u14 14) u48 48),(R Z4957 u14 14),(R (R Z781 u14 14) u48 48),(R (R Z781 u14 14) u48 48)⟩,⟨(R u65 Z1689 65),(R (R Z5606 u38 38) u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2746,Z6418,Z2746,Z2746⟩,⟨Z3830,(R (R Z7759 u28 28) u108 108),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3923,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z864,(R (R (R Z5006 u14 14) u38 38) u102 102),Z864,Z864⟩,⟨(R Z1761 u102 102),(R Z5642 u127 127),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2828,(R Z6496 u28 28),Z2828,Z2828⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4369 u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1053,Z5301,Z1053,Z1053⟩,⟨Z1977,(R (R (R Z5752 u38 38) u102 102) u127 127),Z1977,Z1977⟩,⟨(R u57 Z3019 57),Z6756,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4654 u48 48),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1217,Z5434,Z1217,Z1217⟩,⟨Z2230,Z6002,Z2230,Z2230⟩,⟨Z3376,(R Z7085 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R (R (R Z4852 u38 38) u48 48) u102 102),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨(R u84 Z1434 84),(R (R (R Z5537 u38 38) u93 93) u102 102),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6248,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3644,(R Z7557 u108 108),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4006 u38 38) u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z902 84),(R (R Z5053 u14 14) u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1796,(R (R Z5661 u38 38) u102 102),Z1796,Z1796⟩,⟨Z2858,(R (R Z6554 u28 28) u108 108),Z2858,Z2858⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4419 u93 93) u127 127),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1103,(R Z5326 u127 127),Z1103,Z1103⟩,⟨(R u71 Z2018 71),(R (R Z5831 u45 45) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6814 u108 108),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z487,(R Z4739 u14 14),Z487,Z487⟩,⟨(R u57 Z1245 57),(R (R Z5458 u38 38) u102 102),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u42 Z2258 42),Z6056,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3469,(R Z7205 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R Z651 u93 93),(R Z4883 u48 48),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u31 Z1554 31),(R (R Z5566 u48 48) u93 93),(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨(R u116 Z2645 116),(R (R Z6310 u28 28) u80 80),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3719,(R Z7623 u108 108),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4080 u14 14) u38 38) u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z943,(R Z5221 u127 127),Z943,Z943⟩,⟨Z1823,(R Z5704 u127 127),Z1823,Z1823⟩,⟨Z2914,Z6636,Z2914,Z2914⟩⟩,⟨⟨(R u71 Z329 71),Z4478,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1135 7),Z5354,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2076,Z5857,Z2076,Z2076⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6862,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨Z519,Z4800,Z519,Z519⟩,⟨Z1322,(R Z5490 u48 48),Z1322,Z1322⟩,⟨Z2429,Z6124,Z2429,Z2429⟩,⟨Z3519,(R Z7289 u108 108),Z3519,Z3519⟩⟩,⟨⟨(R u31 (R u7 Z719 7) 31),(R (R (R Z4941 u14 14) u38 38) u102 102),(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5586 u93 93) u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2709 116),Z6370,(R u116 Z2709 116),(R u116 Z2709 116)⟩,⟨Z3787,Z7715,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4248,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1010 84),(R Z5251 u48 48),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u116 Z1860 116),(R (R (R Z5732 u38 38) u48 48) u102 102),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u121 Z2953 121),(R Z6700 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4540 u38 38) u102 102),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1182,(R Z5411 u127 127),Z1182,Z1182⟩,⟨(R u46 (R u42 Z2143 42) 46),Z5960,(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,⟨Z3325,(R Z6978 u108 108),Z3325,Z3325⟩⟩,⟨⟨Z550,(R (R Z4827 u38 38) u102 102),Z550,Z550⟩,⟨Z1391,(R (R Z5513 u45 45) u93 93),Z1391,Z1391⟩,⟨(R u57 Z2509 57),Z6190,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3566,(R (R Z7448 u28 28) u80 80),Z3566,Z3566⟩⟩,⟨⟨Z811,(R Z4962 u14 14),Z811,Z811⟩,⟨(R u65 Z1698 65),Z5621,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2761,(R Z6434 u108 108),Z2761,Z2761⟩,⟨Z3858,(R (R Z7765 u28 28) u108 108),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3974 u14 14),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z882,(R (R (R Z5010 u14 14) u38 38) u102 102),Z882,Z882⟩,⟨Z1765,Z5647,Z1765,Z1765⟩,⟨Z2833,Z6516,Z2833,Z2833⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4377 u38 38) u93 93) u102 102),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1072,(R Z5306 u127 127),Z1072,Z1072⟩,⟨(R u7 Z1987 7),(R (R Z5801 u48 48) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3029 57),(R (R Z6783 u28 28) u80 80),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4688,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1222,Z5438,Z1222,Z1222⟩,⟨(R Z2238 u108 108),Z6010,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3384,(R Z7103 u108 108),Z3384,Z3384⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R (R Z4856 u38 38) u102 102),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨Z1439,(R (R (R (R Z5541 u38 38) u93 93) u102 102) u127 127),Z1439,Z1439⟩,⟨(R u116 Z2589 116),Z6268,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3651,(R Z7590 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4026,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z906 84),Z5196,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1803,Z5677,Z1803,Z1803⟩,⟨(R Z2873 u127 127),(R Z6566 u28 28),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4427 u38 38) u102 102),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1112,(R Z5337 u93 93),Z1112,Z1112⟩,⟨(R u71 Z2023 71),(R Z5840 u48 48),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z3120 u108 108),Z6834,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R Z491 u106 106),(R Z4746 u14 14),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R u121 Z1265 121),(R (R (R Z5463 u38 38) u102 102) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2334,Z6076,Z2334,Z2334⟩,⟨Z3475,(R Z7238 u28 28),Z3475,Z3475⟩⟩,⟨⟨Z695,(R (R Z4888 u48 48) u127 127),Z695,Z695⟩,⟨(R u31 Z1560 31),(R Z5572 u93 93),(R u31 Z1560 31),(R u31 Z1560 31)⟩,⟨Z2658,(R Z6324 u80 80),Z2658,Z2658⟩,⟨Z3753,(R Z7647 u28 28),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4102 u14 14),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z969,(R Z5226 u93 93),Z969,Z969⟩,⟨Z1831,(R (R Z5720 u38 38) u102 102),Z1831,Z1831⟩,⟨(R u116 Z2923 116),Z6652,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u71 Z333 71),Z4498,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u31 (R u7 Z1143 7) 31),(R (R (R Z5365 u38 38) u45 45) u102 102),(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨(R Z2080 u102 102),(R Z5862 u127 127),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u126 Z3301 126),(R Z6870 u108 108),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z526,Z4810,Z526,Z526⟩,⟨Z1338,Z5496,Z1338,Z1338⟩,⟨Z2438,(R Z6132 u28 28),Z2438,Z2438⟩,⟨Z3527,(R Z7339 u108 108),Z3527,Z3527⟩⟩,⟨⟨(R u31 (R u7 Z725 7) 31),(R Z4947 u14 14),(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨(R (R Z1656 u80 80) u95 95),(R Z5597 u127 127),(R (R Z1656 u80 80) u95 95),(R (R Z1656 u80 80) u95 95)⟩,⟨(R u116 Z2713 116),(R Z6386 u108 108),(R u116 Z2713 116),(R u116 Z2713 116)⟩,⟨Z3805,(R Z7741 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4271 u38 38) u102 102),Z163,Z163⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R Z5259 u38 38) u102 102),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R (R Z1893 u38 38) u45 45),(R (R (R Z5736 u38 38) u48 48) u102 102),(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,⟨(R u121 Z2957 121),Z6724,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4547 u38 38) u102 102),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1197,(R (R (R Z5420 u38 38) u93 93) u102 102),Z1197,Z1197⟩,⟨(R u46 (R u42 Z2154 42) 46),(R Z5970 u80 80),(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,⟨Z3335,(R Z6996 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z557,Z4832,Z557,Z557⟩,⟨(R u84 Z1422 84),(R Z5517 u93 93),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u57 Z2518 57),Z6202,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3589,(R (R Z7464 u80 80) u108 108),Z3589,Z3589⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4971 u14 14) u45 45) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1704 65),(R (R Z5625 u45 45) u48 48),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2770,Z6452,Z2770,Z2770⟩,⟨Z3862,(R Z7808 u108 108),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3986,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z887 u20 20),(R Z5023 u14 14),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1782,(R Z5652 u127 127),Z1782,Z1782⟩,⟨Z2838,Z6532,Z2838,Z2838⟩⟩,⟨⟨Z247,(R (R Z4392 u45 45) u93 93),Z247,Z247⟩,⟨Z1076,(R Z5313 u93 93),Z1076,Z1076⟩,⟨(R u7 Z1995 7),(R Z5810 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3046 121),(R (R Z6789 u80 80) u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u42 Z456 42),(R Z4706 u127 127),(R u42 Z456 42),(R u42 Z456 42)⟩,⟨(R u84 Z1226 84),(R Z5442 u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u42 Z2244 42),Z6020,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z3390,(R Z7132 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R (R Z623 u14 14) u45 45),Z4870,(R (R Z623 u14 14) u45 45),(R (R Z623 u14 14) u45 45)⟩,⟨(R u31 Z1461 31),(R Z5554 u93 93),(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨Z2626,Z6284,Z2626,Z2626⟩,⟨Z3689,(R Z7594 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4039,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z915,(R Z5208 u93 93),Z915,Z915⟩,⟨Z1814,(R Z5690 u48 48),Z1814,Z1814⟩,⟨(R Z2877 u127 127),Z6608,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u71 Z320 71),Z4449,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1123,Z5343,Z1123,Z1123⟩,⟨(R (R Z2052 u38 38) u48 48),(R (R Z5846 u48 48) u127 127),(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨(R u126 Z3197 126),(R Z6842 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z500,(R (R Z4750 u14 14) u127 127),Z500,Z500⟩,⟨(R u121 Z1277 121),Z5479,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2345 u110 110),Z6100,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3495,(R (R Z7253 u28 28) u108 108),Z3495,Z3495⟩⟩,⟨⟨(R Z703 u110 110),Z4896,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u31 Z1565 31),(R (R Z5576 u93 93) u127 127),(R u31 Z1565 31),(R u31 Z1565 31)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R (R Z6336 u80 80) u108 108),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z3775,(R Z7674 u108 108),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4197 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1001 84),(R Z5232 u93 93),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1845,(R (R (R Z5724 u38 38) u102 102) u127 127),Z1845,Z1845⟩,⟨(R u57 Z2945 57),Z6664,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4519 u38 38) u102 102),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u31 (R u7 Z1149 7) 31),(R (R Z5369 u38 38) u102 102),(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z5868 u127 127),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u126 Z3305 126),(R Z6880 u108 108),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z540,(R (R (R Z4815 u38 38) u93 93) u102 102),Z540,Z540⟩,⟨Z1355,Z5503,Z1355,Z1355⟩,⟨(R Z2453 u127 127),Z6160,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3534,(R Z7404 u80 80),Z3534,Z3534⟩⟩,⟨⟨Z764,(R (R Z4951 u14 14) u127 127),Z764,Z764⟩,⟨(R u1 Z1663 1),(R (R Z5602 u38 38) u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6406,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3826,(R Z7749 u28 28),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4319,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1023,(R Z5278 u48 48),Z1023,Z1023⟩,⟨Z1908,(R (R Z5741 u38 38) u102 102),Z1908,Z1908⟩,⟨(R u121 Z2961 121),(R Z6738 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4595 u48 48),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1205 u20 20),(R Z5425 u93 93),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2196,Z5978,Z2196,Z2196⟩,⟨Z3352,Z7039,Z3352,Z3352⟩⟩,⟨⟨(R Z569 u28 28),Z4836,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1426,(R (R (R Z5521 u38 38) u93 93) u102 102),Z1426,Z1426⟩,⟨(R u121 Z2542 121),Z6216,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3609,(R Z7491 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4980 u14 14) u38 38) u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1715,(R Z5632 u48 48),Z1715,Z1715⟩,⟨(R u126 Z2807 126),Z6468,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3868,(R Z7827 u108 108),Z3868,Z3868⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32573 ok32573)
