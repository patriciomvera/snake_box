import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s20362 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 94565114150956) (lf 57349) (lf 57349)) (node (lf 819754100241744018) (lf 8265123239698251857992) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 7181459523) (lf 1103490772168654896) (lf 7181459523) (lf 7181459523)) (lf 3178833)) (node (node (lf 95118293049477) (lf 1116991671688069172) (lf 95118293049477) (lf 95118293049477)) (node (lf 69823350956087) (lf 1117012562409111636) (lf 69823350956087) (lf 69823350956087)) (node (lf 62129856716849) (lf 6493920523659648335884) (lf 62129856716849) (lf 62129856716849)) (lf 5637619723)) (node (node (lf 103364630315148) (lf 1144014369366638646) (lf 103364630315148) (lf 103364630315148)) (node (lf 4899528773) (lf 1144050653250650218) (lf 4899528773) (lf 4899528773)) (node (lf 2056411) (lf 891820490707484740) (lf 2056411) (lf 2056411)) (lf 981868287690899480)) (node (node (lf 101166882275492) (lf 126450951569466) (lf 101166882275492) (lf 101166882275492)) (node (lf 14430134419) (lf 16443179030) (lf 14430134419) (lf 14430134419)) (lf 3326231) (lf 900805693018800156))) (node (node (node (lf 1597587) (lf 1035922479409578028) (lf 1597587) (lf 1597587)) (node (lf 1499191) (lf 1144024264971468872) (lf 1499191) (lf 1499191)) (node (lf 7449927751) (lf 134706147819630) (lf 7449927751) (lf 7449927751)) (lf 3391845)) (node (node (lf 1812111379) (lf 8855464075059188760628) (lf 1812111379) (lf 1812111379)) (node (lf 4765294659) (lf 1144040757645852756) (lf 4765294659) (lf 4765294659)) (node (lf 1666396739890462770) (lf 882782497342472204) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 702645109854011416)) (node (node (lf 87650737709102135901454371) (lf 9371972910223507357750) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 114912455598217) (lf 138001058430984) (lf 114912455598217) (lf 114912455598217)) (lf 1153061709118619886) (lf 8855401009271242670104)) (node (node (lf 1417261) (lf 1026926274868248640) (lf 1417261) (lf 1417261)) (node (lf 16711868617) (lf 138002265882650) (lf 16711868617) (lf 16711868617)) (lf 3227943) (lf 1008892084881096732))) (node (node (node (lf 11074084997) (lf 9371765743541136310324) (lf 11074084997) (lf 11074084997)) (node (lf 106115288719541) (lf 1026940568519524428) (lf 106115288719541) (lf 106115288719541)) (node (lf 7584145481) (lf 1103512763877933126) (lf 7584145481) (lf 7584145481)) (lf 3424627)) (node (node (lf 99516339626117) (lf 1026920777309962294) (lf 99516339626117) (lf 99516339626117)) (node (lf 46734412161093) (lf 8486511200076538052698) (lf 46734412161093) (lf 46734412161093)) (node (lf 9224480056518695862450) (lf 108863999754262) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 810731500911099928)) (node (node (lf 11611185315) (lf 105560230330426) (lf 11611185315) (lf 11611185315)) (node (lf 44535388921925) (lf 1130493675819008012) (lf 44535388921925) (lf 44535388921925)) (lf 3252619) (lf 810733699934355484)) (node (node (lf 4228259887) (lf 8412724209487914467392) (lf 4228259887) (lf 4228259887)) (node (lf 52232909840411) (lf 1103512761596231716) (lf 52232909840411) (lf 52232909840411)) (lf 3473717) (lf 8855473069064303984668))) (node (node (node (lf 9740205138888510980100) (lf 9371810779537410097204) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16711688377) (lf 126450951569484) (lf 16711688377) (lf 16711688377)) (node (lf 1957999) (lf 882806691161735176) (lf 1957999) (lf 1957999)) (lf 3506559)) (node (node (lf 1253525) (lf 9371846809433940754486) (lf 1253525) (lf 1253525)) (node (lf 1630279) (lf 1035953265735155812) (lf 1630279) (lf 1630279)) (node (lf 16712130791) (lf 882806693175001126) (lf 16712130791) (lf 16712130791)) (lf 83568521330712)) (node (node (lf 10847144912192639614982) (lf 126450682986554) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 53331750395977) (lf 1103472078591655956) (lf 53331750395977) (lf 53331750395977)) (lf 3195149) (lf 8855256896282189807644)) (node (node (lf 12953460909) (lf 1008916274136842312) (lf 12953460909) (lf 12953460909)) (node (lf 69825498701915) (lf 1103478677137915946) (lf 69825498701915) (lf 69825498701915)) (lf 3408193) (lf 1144008871808286764)))) (node (node (node (node (lf 548869) (lf 981879282807242796) (lf 548869) (lf 548869)) (node (lf 169328347856916) (lf 8855446071655795523656) (lf 169328347856916) (lf 169328347856916)) (node (lf 15504007363) (lf 1103496269726875696) (lf 15504007363) (lf 15504007363)) (lf 3391829)) (node (node (lf 11544002701) (lf 1008905279020630068) (lf 11544002701) (lf 11544002701)) (node (lf 11732696719620923932718) (lf 123152416637012) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 132507191877809) (lf 7305577262904345001996) (lf 132507191877809) (lf 132507191877809)) (lf 5637767179)) (node (node (lf 1581209) (lf 8265123229802647207990) (lf 1581209) (lf 1581209)) (node (lf 4899528713) (lf 134699301388296) (lf 4899528713) (lf 4899528713)) (node (lf 2105589) (lf 1071965575314260038) (lf 2105589) (lf 2105589)) (lf 1080947480969445400)) (node (node (lf 101166882259080) (lf 136347495776314) (lf 101166882259080) (lf 101166882259080)) (node (lf 5704933397) (lf 138002265882646) (lf 5704933397) (lf 5704933397)) (lf 3162395) (lf 9150485866255372320796))) (node (node (node (lf 872488965) (lf 1080958476085968940) (lf 872488965) (lf 872488965)) (node (lf 65424633159703) (lf 123151745450060) (lf 65424633159703) (lf 65424633159703)) (node (lf 61029808136231) (lf 138002265882686) (lf 61029808136231) (lf 61029808136231)) (lf 3228009)) (node (node (lf 115460667506835) (lf 9150620987438333214772) (lf 115460667506835) (lf 115460667506835)) (node (lf 6644392003) (lf 1144046255204073556) (lf 6644392003) (lf 6644392003)) (node (lf 2007251) (lf 6493992585651732906004) (lf 2007251) (lf 2007251)) (lf 8412417942723020161048)) (node (node (lf 12013887651) (lf 1080963973644107830) (lf 12013887651) (lf 12013887651)) (node (lf 1663051) (lf 1103490769484300296) (lf 1663051) (lf 1663051)) (lf 17249067249) (lf 9150611964845915668504)) (node (node (lf 26941055082509) (lf 963875879145603136) (lf 26941055082509) (lf 26941055082509)) (node (lf 16711950489) (lf 1130494776941264932) (lf 16711950489) (lf 16711950489)) (lf 3162411) (lf 1080949679992766492))) (node (node (node (lf 13221601413) (lf 981883680853540916) (lf 13221601413) (lf 13221601413)) (node (lf 12953526455) (lf 1144034160575987788) (lf 12953526455) (lf 12953526455)) (node (lf 8121000009) (lf 138002266046538) (lf 8121000009) (lf 8121000009)) (lf 3408249)) (node (node (lf 810733705035423876) (lf 7379562420672666271798) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 46734412128261) (lf 8855473103149164445786) (lf 46734412128261) (lf 46734412128261)) (node (lf 2023543) (lf 936856480001851418) (lf 2023543) (lf 2023543)) (lf 8486313005409049673752)) (node (node (lf 125906229436579) (lf 981894675969933370) (lf 125906229436579) (lf 125906229436579)) (node (lf 5436448781) (lf 1130496974353940492) (lf 5436448781) (lf 5436448781)) (lf 3350935) (lf 8486313007608072929308)) (node (node (lf 7449468971) (lf 8855464081656258527296) (lf 7449468971) (lf 7449468971)) (node (lf 794715) (lf 134702523793446) (lf 794715) (lf 794715)) (lf 3408183) (lf 8412526040109193527340))) (node (node (node (lf 13490004101) (lf 8486403092794760036404) (lf 13490004101) (lf 13490004101)) (node (lf 1414164371814629418) (lf 1117024657037197388) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 69826438324327) (lf 891787497708175368) (lf 69826438324327) (lf 69826438324327)) (lf 85767007469579)) (node (node (lf 1253513) (lf 1026920777310109750) (lf 1253513) (lf 1253513)) (node (lf 98531217821735768226848774) (lf 1080989262411546724) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 17114783959) (lf 101166210596902) (lf 17114783959) (lf 17114783959)) (lf 864774696439644184)) (node (node (lf 15503646887) (lf 1080981565829988410) (lf 15503646887) (lf 15503646887)) (node (lf 132506252353737) (lf 134702523645972) (lf 132506252353737) (lf 132506252353737)) (lf 3162383) (lf 981870486714007580)) (node (node (lf 131954281685164) (lf 1080973869248512072) (lf 131954281685164) (lf 131954281685164)) (node (lf 69825364451407) (lf 1103489672254357546) (lf 69825364451407) (lf 69825364451407)) (lf 3178821) (lf 8412580083304722071596)))) (node (node (node (node (lf 286739) (lf 1116987273641623596) (lf 286739) (lf 286739)) (node (lf 99517816152213) (lf 9150611991234194735176) (lf 99517816152213) (lf 99517816152213)) (node (lf 6778560549) (lf 16443179070) (lf 6778560549) (lf 6778560549)) (lf 3359063)) (node (node (lf 9961593105863934033926) (lf 1080962874132299828) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 175926223028272) (lf 1035953265466703956) (lf 175926223028272) (lf 175926223028272)) (node (lf 9445818464107209818288) (lf 8781316788803793485836) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 126450682986507)) (node (node (lf 15100780697) (lf 8855419040162426601526) (lf 15100780697) (lf 15100780697)) (node (lf 5436416009) (lf 1130493675550572552) (lf 5436416009) (lf 5436416009)) (node (lf 2007229) (lf 1071964470836232254) (lf 2007229) (lf 2007229)) (lf 981868287690965016)) (node (node (lf 90067113590792198824411146) (lf 900825484228100160) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 52232641372183) (lf 137999715434522) (lf 52232641372183) (lf 52232641372183)) (lf 3293467) (lf 1026906483658948636))) (node (node (node (lf 1409392645) (lf 819754092120686644) (lf 1409392645) (lf 1409392645)) (node (lf 11437512780695877238806) (lf 131948912214092) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1071983720075411622) (lf 1103490773510832196) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3441003)) (node (node (lf 46731190542357) (lf 9372026952319524274228) (lf 46731190542357) (lf 46731190542357)) (node (lf 15235326147) (lf 9371927891819419615318) (lf 15235326147) (lf 15235326147)) (node (lf 2023635) (lf 882806691967041556) (lf 2023635) (lf 2023635)) (lf 9150287705672744402968)) (node (node (lf 55528894275619) (lf 900825483422728250) (lf 55528894275619) (lf 55528894275619)) (node (lf 58829979607107) (lf 134699301978120) (lf 58829979607107) (lf 58829979607107)) (lf 17249018081) (lf 9150666008041444212760)) (node (node (lf 97318390243469) (lf 105560230494272) (lf 97318390243469) (lf 97318390243469)) (node (lf 136354475983000) (lf 1130500274499485732) (lf 136354475983000) (lf 136354475983000)) (lf 3178801) (lf 8855401011470265925660))) (node (node (node (lf 73735) (lf 1080962874132086836) (lf 73735) (lf 73735)) (node (lf 16711622839) (lf 1080987063388209228) (lf 16711622839) (lf 16711622839)) (node (lf 1621361844068057160) (lf 1130534362313244752) (lf 1621361844068057160) (lf 1621361844068057160)) (lf 3539321)) (node (node (lf 10256777044238889312262) (lf 8043645207327418089526) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 125907571876035) (lf 9372026973210245202010) (lf 125907571876035) (lf 125907571876035)) (node (lf 8121147447) (lf 828759099465662500) (lf 8121147447) (lf 8121147447)) (lf 819738698957897752)) (node (node (lf 12148056197) (lf 119852807847994) (lf 12148056197) (lf 12148056197)) (node (lf 7449747535) (lf 134699570151436) (lf 7449747535) (lf 7449747535)) (lf 3383707) (lf 819740897981153308)) (node (node (lf 1450033) (lf 8855473088855513284672) (lf 1450033) (lf 1450033)) (node (lf 794709) (lf 1103490771497566246) (lf 794709) (lf 794709)) (lf 3391803) (lf 8043600165833586163756))) (node (node (node (lf 221195) (lf 98961684267060) (lf 221195) (lf 221195)) (node (lf 12953559213) (lf 1035945568885194836) (lf 12953559213) (lf 12953559213)) (node (lf 139654084813030) (lf 882780300064096264) (lf 139654084813030) (lf 139654084813030)) (lf 94563100622859)) (node (node (lf 10404224881745549475850) (lf 1144014369366573110) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 127008023044291) (lf 9372026978707803340900) (lf 127008023044291) (lf 127008023044291)) (node (lf 16577650871) (lf 1071957877793341482) (lf 16577650871) (lf 16577650871)) (lf 9371810764144247308312)) (node (node (lf 11208532105) (lf 119853881704506) (lf 11208532105) (lf 11208532105)) (node (lf 16107962577) (lf 1103490770289606676) (lf 16107962577) (lf 16107962577)) (lf 3293455) (lf 864776895462899740)) (node (node (lf 3959873587) (lf 1008916274136907848) (lf 3959873587) (lf 3959873587)) (node (lf 1843297) (lf 1103496269324222506) (lf 1843297) (lf 1843297)) (lf 3162439) (lf 900814489111822380)))) (node (node (node (node (lf 1204357) (lf 1026915280154820652) (lf 1204357) (lf 1204357)) (node (lf 9002857885867424759956) (lf 9150620998433449492552) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1099004218327990436) (lf 138001998348358) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3244383)) (node (node (lf 3288473609) (lf 9150566944242804670516) (lf 3288473609) (lf 3288473609)) (node (lf 21475369008) (lf 1144039658134208596) (lf 21475369008) (lf 21475369008)) (node (lf 974899) (lf 828759097855049740) (lf 974899) (lf 974899)) (lf 6715317487938654404632)) (node (node (lf 1335331) (lf 9371954895824997842998) (lf 1335331) (lf 1335331)) (node (lf 14027399367) (lf 1130496974085505032) (lf 14027399367) (lf 14027399367)) (node (lf 69826438225983) (lf 936856480941473860) (lf 69826438225983) (lf 69826438225983)) (lf 1080947480969510936)) (node (node (lf 11544125602) (lf 9371846814931498893376) (lf 11544125602) (lf 11544125602)) (node (lf 135254360342726) (lf 16845832218) (lf 135254360342726) (lf 135254360342726)) (lf 3227941) (lf 1116978477548535836))) (node (node (node (lf 4630683653) (lf 7896026217641687826484) (lf 4630683653) (lf 4630683653)) (node (lf 135252279746738) (lf 1035945568885194828) (lf 135252279746738) (lf 135252279746738)) (node (lf 7584145509) (lf 1130514570432561222) (lf 7584145509) (lf 7584145509)) (lf 3342703)) (node (node (lf 99516071190675) (lf 100061195747382) (lf 99516071190675) (lf 99516071190675)) (node (lf 14161633475) (lf 9371972927815693402198) (lf 14161633475) (lf 14161633475)) (node (lf 2056371) (lf 101166075904022) (lf 2056371) (lf 2056371)) (lf 774702704428941336)) (node (node (lf 10773348927599370608674) (lf 981890277923356730) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 14631395522) (lf 134699569823756) (lf 14631395522) (lf 14631395522)) (lf 17248821441) (lf 8486276978811053899804)) (node (node (lf 8707709976289488486540) (lf 9371909865326282195008) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6376087627) (lf 1103489671851704356) (lf 6376087627) (lf 6376087627)) (lf 3326257) (lf 8486511165991677591580))) (node (node (node (lf 1122313) (lf 8412580087702768582708) (lf 1122313) (lf 1122313)) (node (lf 12416622745) (lf 125351439925324) (lf 12416622745) (lf 12416622745)) (node (lf 16175177957) (lf 882780298318921736) (lf 16175177957) (lf 16175177957)) (lf 3359103)) (node (node (lf 153933305790484) (lf 864791191127326774) (lf 153933305790484) (lf 153933305790484)) (node (lf 1026930679425286276) (lf 9371972933313251541088) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7986798679) (lf 1071946878650138660) (lf 7986798679) (lf 7986798679)) (lf 8412535036313332006936)) (node (node (lf 8412526040113556504708) (lf 136347495530554) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 6375989319) (lf 1103496267310956556) (lf 6375989319) (lf 6375989319)) (lf 3260681) (lf 819740899725983772)) (node (node (lf 11215908654132681342992) (lf 9372026958916594040896) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 696349) (lf 1130517866820010022) (lf 696349) (lf 696349)) (lf 3244351) (lf 864785690750566444))) (node (node (node (lf 42334217805837) (lf 1026919677798481972) (lf 42334217805837) (lf 42334217805837)) (node (lf 12684992669) (lf 1008926169741606996) (lf 12684992669) (lf 12684992669)) (node (lf 17047609574) (lf 666609712141336588) (lf 17047609574) (lf 17047609574)) (lf 100060658843659)) (node (node (lf 1286173) (lf 1026920777310175286) (lf 1286173) (lf 1286173)) (node (lf 126458200129735) (lf 9372026979807314968678) (lf 126458200129735) (lf 126458200129735)) (node (lf 17249018103) (lf 108863999754302) (lf 17249018103) (lf 17249018103)) (lf 8855337958876459368472)) (node (node (lf 12416589989) (lf 1035953265466703930) (lf 12416589989) (lf 12416589989)) (node (lf 5839151171) (lf 137999849668630) (lf 5839151171) (lf 5839151171)) (lf 3211543) (lf 8412580074508629049372)) (node (node (lf 12148170915) (lf 1080973869248577608) (lf 12148170915) (lf 12148170915)) (node (lf 6913040483) (lf 134702523875376) (lf 6913040483) (lf 6913040483)) (lf 3293511) (lf 981879282807177260))))) (node (node (node (node (node (lf 90117) (lf 1080958476085723180) (lf 90117) (lf 90117)) (node (lf 1482805) (lf 8486484168583169130568) (lf 1482805) (lf 1482805)) (node (lf 15504023779) (lf 1130512369932877872) (lf 15504023779) (lf 15504023779)) (lf 3211601)) (node (node (lf 94568470126724) (lf 1144013269854945332) (lf 94568470126724) (lf 94568470126724)) (node (lf 34638576148527) (lf 1144034160575987796) (lf 34638576148527) (lf 34638576148527)) (node (lf 7583965233) (lf 828743704692031500) (lf 7583965233) (lf 7583965233)) (lf 7114014727)) (node (node (lf 1286297) (lf 8043744286519220420662) (lf 1286297) (lf 1286297)) (node (lf 40136939708425) (lf 1103458883646619656) (lf 40136939708425) (lf 40136939708425)) (node (lf 2105595) (lf 909834889216999492) (lf 2105595) (lf 2105595)) (lf 1026904284635693080)) (node (node (lf 96768164659336) (lf 1080990361923141690) (lf 96768164659336) (lf 96768164659336)) (node (lf 14698569923) (lf 16844832790) (lf 14698569923) (lf 14698569923)) (lf 3408153) (lf 7896107269240841109532))) (node (node (node (lf 1597603) (lf 8855473077860397006892) (lf 1597603) (lf 1597603)) (node (lf 30239992635415) (lf 9150666034429723279432) (lf 30239992635415) (lf 30239992635415)) (node (lf 7449927719) (lf 138004682702958) (lf 7449927719) (lf 7449927719)) (lf 3457381)) (node (node (lf 1812127763) (lf 9150611980239078457396) (lf 1812127763) (lf 1812127763)) (node (lf 5033730115) (lf 131948912394324) (lf 5033730115) (lf 5033730115)) (node (lf 2023669) (lf 81368021385236) (lf 2023669) (lf 2023669)) (lf 702645110390882328)) (node (node (lf 11208532131) (lf 1035927976967716918) (lf 11208532131) (lf 11208532131)) (node (lf 13490495625) (lf 134699301715976) (lf 13490495625) (lf 13490495625)) (lf 1153061709118619886) (lf 8855446045267516456984)) (node (node (lf 26941055131685) (lf 1035933474257207360) (lf 26941055131685) (lf 26941055131685)) (node (lf 14430052505) (lf 138002668584986) (lf 14430052505) (lf 14430052505)) (lf 3260711) (lf 1026906483659014172))) (node (node (node (lf 13221568645) (lf 864790088797077556) (lf 13221568645) (lf 13221568645)) (node (lf 12416639157) (lf 119853881704524) (lf 12416639157) (lf 12416639157)) (node (lf 8121016393) (lf 1130534361642156102) (lf 8121016393) (lf 8121016393)) (lf 3539315)) (node (node (lf 702645114753925252) (lf 1035927976698921014) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 55530505183301) (lf 9371954915616207143002) (lf 55530505183301) (lf 55530505183301)) (node (lf 2040053) (lf 130854232637462) (lf 2040053) (lf 2040053)) (lf 810731501447970840)) (node (node (lf 12148056227) (lf 1144019866924613690) (lf 12148056227) (lf 12148056227)) (node (lf 44535388921869) (lf 1103473177566429196) (lf 44535388921869) (lf 44535388921869)) (lf 3293443) (lf 810733700471226396)) (node (node (lf 7449485359) (lf 8855446067257749012544) (lf 7449485359) (lf 7449485359)) (node (lf 137453652033738) (lf 1130534359360454692) (lf 137453652033738) (lf 137453652033738)) (lf 3506485) (lf 9372026939125384740892))) (node (node (node (lf 9740205143286557491204) (lf 900818886621462580) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 16711622809) (lf 1080990361923141708) (lf 16711622809) (lf 16711622809)) (node (lf 62129856929895) (lf 891813890416492552) (lf 62129856929895) (lf 62129856929895)) (lf 3539327)) (node (node (lf 10268876937) (lf 100061195894838) (lf 10268876937) (lf 10268876937)) (node (lf 56630687899719) (lf 8855473108646722584676) (lf 56630687899719) (lf 56630687899719)) (node (lf 16712130775) (lf 891813892429758502) (lf 16712130775) (lf 16712130775)) (lf 1026904284635545624)) (node (node (lf 10847144912193109417990) (lf 131948912214074) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 101553310987325458780586000) (lf 1103473178103300116) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3244301) (lf 9371765730346996776988)) (node (node (lf 16174686381) (lf 1026930672914759752) (lf 16174686381) (lf 16174686381)) (node (lf 69825498701911) (lf 1130500274902138922) (lf 69825498701911) (lf 69825498701911)) (lf 3440961) (lf 864785691555921964)))) (node (node (node (node (lf 286727) (lf 1026915279752036396) (lf 286727) (lf 286727)) (node (lf 1387137825643986964) (lf 8486529204579442917448) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15504007331) (lf 138000521216048) (lf 15504007331) (lf 15504007331)) (lf 3473749)) (node (node (lf 385041) (lf 1026919677798547508) (lf 385041) (lf 385041)) (node (lf 11732696719620923899950) (lf 1080987063388209236) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 1153054011731837136) (lf 7453151215494289850380) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 126450682920971)) (node (node (lf 1843353) (lf 8412697182392592056374) (lf 1843353) (lf 1843353)) (node (lf 5436416069) (lf 137997836271624) (lf 5436416069) (lf 5436416069)) (node (lf 2105581) (lf 936859785516154954) (lf 2105581) (lf 2105581)) (lf 1116976278525280280)) (node (node (lf 1400875) (lf 139646433312826) (lf 1400875) (lf 1400875)) (node (lf 5704818709) (lf 138002668584982) (lf 5704818709) (lf 5704818709)) (lf 3195163) (lf 85767544733724))) (node (node (node (lf 1409359877) (lf 1116987273641803820) (lf 1409359877) (lf 1409359877)) (node (lf 11437260579116744491030) (lf 125351037141068) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 131407143297191) (lf 138002668585022) (lf 131407143297191) (lf 131407143297191)) (lf 3309929)) (node (node (lf 1220629) (lf 9371981916323250487348) (lf 1220629) (lf 1220629)) (node (lf 13356277955) (lf 8265123247394833252438) (lf 13356277955) (lf 13356277955)) (node (lf 2007219) (lf 828753600833699860) (lf 2007219) (lf 2007219)) (lf 8486204919017992585240)) (node (node (lf 15235113123) (lf 1144014369366818870) (lf 15235113123) (lf 15235113123)) (node (lf 58829040083011) (lf 1103492968507588616) (lf 58829040083011) (lf 58829040083011)) (lf 17249067233) (lf 9371972893730832941080)) (node (node (lf 97318390292645) (lf 981890277923520576) (lf 97318390292645) (lf 97318390292645)) (node (lf 16711753881) (lf 1103475378200330276) (lf 16711753881) (lf 16711753881)) (lf 3195179) (lf 1116978477548601372))) (node (node (node (lf 11074183301) (lf 1026919677798334516) (lf 11074183301) (lf 11074183301)) (node (lf 106115288719513) (lf 1026943867054456908) (lf 106115288719513) (lf 106115288719513)) (node (lf 8121098313) (lf 1130534361910591562) (lf 8121098313) (lf 8121098313)) (lf 3424633)) (node (node (lf 47832447000599) (lf 864791189114060854) (lf 47832447000599) (lf 47832447000599)) (node (lf 97926681079912863791333380) (lf 9371981937213971415130) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8523817079) (lf 828753601907441700) (lf 8523817079) (lf 8523817079)) (lf 8855247886883911794712)) (node (node (lf 12148121765) (lf 1035937872303685690) (lf 12148121765) (lf 12148121765)) (node (lf 5436465227) (lf 1103478675124649996) (lf 5436465227) (lf 5436465227)) (lf 3449251) (lf 8855247889082935050268)) (node (node (lf 4228243495) (lf 9150611986836148224064) (lf 4228243495) (lf 4228243495)) (node (lf 745557) (lf 138001058676774) (lf 745557) (lf 745557)) (lf 3424567) (lf 819749694074175532))) (node (node (node (lf 13490135177) (lf 8855337974269622157364) (lf 13490135177) (lf 13490135177)) (node (lf 1414164371814629402) (lf 1144046255204073548) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 69826438324303) (lf 7305793433487435923464) (lf 69826438324303) (lf 69826438324303)) (lf 85767544340491)) (node (node (lf 1515673) (lf 1035927976699068470) (lf 1515673) (lf 1515673)) (node (lf 98531217821735768159698950) (lf 1117018059967381604) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 17114783927) (lf 1071957877524906022) (lf 17114783927) (lf 17114783927)) (lf 864774696976515096)) (node (node (lf 126456052375714) (lf 1144031961552699450) (lf 126456052375714) (lf 126456052375714)) (node (lf 131956429430984) (lf 138001058529300) (lf 131956429430984) (lf 131956429430984)) (lf 3211535) (lf 1026906483658801180)) (node (node (lf 1466419) (lf 1117002666804346952) (lf 1466419) (lf 1466419)) (node (lf 69825364418639) (lf 1130511270018580522) (lf 69825364418639) (lf 69825364418639)) (lf 3195205) (lf 864785693569187884)))) (node (node (node (node (lf 548883) (lf 8412697176895033917484) (lf 548883) (lf 548883)) (node (lf 101716973625493) (lf 9371972920119112007752) (lf 101716973625493) (lf 101716973625493)) (node (lf 1603336999258325028) (lf 16845832254) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3408215)) (node (node (lf 1140957193) (lf 1116991671688134708) (lf 1140957193) (lf 1140957193)) (node (lf 175926223028272) (lf 125351439925332) (lf 175926223028272) (lf 175926223028272)) (node (lf 1153054011731607728) (lf 828752500785184780) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 136347495596043)) (node (node (lf 15101075613) (lf 9371927874227233570870) (lf 15101075613) (lf 15101075613)) (node (lf 114912455614661) (lf 1103473177297993736) (lf 114912455614661) (lf 114912455614661)) (node (lf 1941693) (lf 936857579513495614) (lf 1941693) (lf 1941693)) (lf 1026904284635758616)) (node (node (lf 90068884478223274941366282) (lf 8043681241621995257920) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12618104422856248672278) (lf 137999849668634) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3522851) (lf 1035913683047907356))) (node (node (node (lf 2483134469) (lf 7084369478396991160372) (lf 2483134469) (lf 2483134469)) (node (lf 11437512784544503480342) (lf 136347495596108) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1108012517094375590) (lf 1103496271069052996) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3457387)) (node (node (lf 46732801155093) (lf 864791188308705334) (lf 46732801155093) (lf 46732801155093)) (node (lf 13624729795) (lf 8855446079352376918102) (lf 13624729795) (lf 13624729795)) (node (lf 2023603) (lf 891813891221798932) (lf 2023603) (lf 2023603)) (lf 9371648634557661675544)) (node (node (lf 55528894341157) (lf 105558217064506) (lf 55528894341157) (lf 55528894341157)) (node (lf 99739700883462732043010058) (lf 137997836861448) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 17249018049) (lf 9372026936926361485336)) (node (node (lf 6936768500368374268044) (lf 1080969471202066496) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 136353804779672) (lf 134702523777060) (lf 136353804779672) (lf 136353804779672)) (lf 3211569) (lf 8265123215508996046876))) (node (node (node (lf 188423) (lf 1144013269854797876) (lf 188423) (lf 188423)) (node (lf 12953526453) (lf 1117015860944044108) (lf 12953526453) (lf 12953526453)) (node (lf 61030076604459) (lf 138004682096734) (lf 61030076604459) (lf 61030076604459)) (lf 3187075)) (node (node (lf 10256777044238822162438) (lf 8265006136212335362102) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 125907571875973) (lf 8486529217773582450784) (lf 125907571875973) (lf 125907571875973)) (node (lf 8523800679) (lf 101166076117028) (lf 8523800679) (lf 8523800679)) (lf 7084369463003828371480)) (node (node (lf 15369412773) (lf 125351037075514) (lf 15369412773) (lf 15369412773)) (node (lf 5302214727) (lf 137998105034764) (lf 5302214727) (lf 5302214727)) (lf 3178761) (lf 7084369465202851627036)) (node (node (lf 62126769446959) (lf 9371981922920320254016) (lf 62126769446959) (lf 62126769446959)) (node (lf 794701) (lf 1130512369261789222) (lf 794701) (lf 794701)) (lf 3440955) (lf 8412535047308448284716))) (node (node (node (lf 352267) (lf 963869282075770932) (lf 352267) (lf 352267)) (node (lf 12953559197) (lf 117654858416212) (lf 12953559197) (lf 12953559197)) (node (lf 139654084813030) (lf 7674737322161552801800) (lf 139654084813030) (lf 139654084813030)) (lf 98961147199495)) (node (node (lf 10404368996933625331722) (lf 963870381587464246) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 117661167575234) (lf 1080990361923174502) (lf 117661167575234) (lf 117661167575234)) (node (lf 9372063017957162926262) (lf 882798990016888874) (lf 9372063017957162926262) (lf 9372063017957162926262)) (lf 900803493458673688)) (node (node (lf 12416589991) (lf 1144034160575987770) (lf 12416589991) (lf 12416589991)) (node (lf 131956429430984) (lf 1103496267847827476) (lf 131956429430984) (lf 131956429430984)) (lf 3326223) (lf 864776895999770652)) (node (node (lf 3691405347) (lf 1026930672914825288) (lf 3691405347) (lf 3691405347)) (node (lf 1843409) (lf 1130517867088445482) (lf 1843409) (lf 1843409)) (lf 3211591) (lf 9371846803936382615596)))) (node (node (node (node (lf 1335429) (lf 8855464070661142249516) (lf 1335429) (lf 1335429)) (node (lf 9002839869819446395028) (lf 9371981927318366765128) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003074083391570215076) (lf 138002266783818) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3277151)) (node (node (lf 5435957257) (lf 8486511179185817124916) (lf 5435957257) (lf 5435957257)) (node (lf 12953526449) (lf 126450951569492) (lf 12953526449) (lf 12953526449)) (node (lf 811091) (lf 882806691430170636) (lf 811091) (lf 811091)) (lf 702645108646051864)) (node (node (lf 2617548835) (lf 8486529194683838267446) (lf 2617548835) (lf 2617548835)) (node (lf 114912455614601) (lf 1103478674856214536) (lf 114912455614601) (lf 114912455614601)) (lf 1720444884563640414) (lf 1116976278525345816)) (node (node (lf 1409195) (lf 105558754033728) (lf 1409195) (lf 1409195)) (node (lf 15101255881) (lf 16844832794) (lf 15101255881) (lf 15101255881)) (lf 3326245) (lf 1144000075715411996))) (node (node (node (lf 4630814725) (lf 8412535051706494795828) (lf 4630814725) (lf 4630814725)) (node (lf 1107986675685277862) (lf 1080981565829988428) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 8121016421) (lf 1103496271203270726) (lf 8121016421) (lf 8121016421)) (lf 3482023)) (node (node (lf 99516339626131) (lf 963870381587251254) (lf 99516339626131) (lf 99516339626131)) (node (lf 15235375299) (lf 9371981935014948159574) (lf 15235375299) (lf 15235375299)) (node (lf 1859795) (lf 101166210138134) (lf 1859795) (lf 1859795)) (lf 6715425574329711493144)) (node (node (lf 10773348923200854310916) (lf 1008911876090232890) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1663170) (lf 137998104707084) (lf 1663170) (lf 1663170)) (lf 3162371) (lf 6715425576528734748700)) (node (node (lf 8707709976289488437388) (lf 8412697187890150195264) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6376087579) (lf 1103490771363348516) (lf 6376087579) (lf 6376087579)) (lf 3375413) (lf 9150593952646429409308))) (node (node (node (lf 40133852274697) (lf 8486367063997741006900) (lf 40133852274697) (lf 40133852274697)) (node (lf 16711622837) (lf 1080989262411497548) (lf 16711622837) (lf 16711622837)) (node (lf 16175177901) (lf 936823494652674056) (lf 16175177901) (lf 16175177901)) (lf 3383707)) (node (node (lf 1261021641035644936) (lf 9371810780636921724982) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1026930679425286276) (lf 8855473106447699329120) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7986798647) (lf 828755801064947750) (lf 7986798647) (lf 7986798647)) (lf 9371765728147973521432)) (node (node (lf 1368103) (lf 139646433067066) (lf 1368103) (lf 1368103)) (node (lf 7449731143) (lf 137998105296908) (lf 7449731143) (lf 7449731143)) (lf 3293449) (lf 8043600157037493141532)) (node (node (lf 11216124826914795126800) (lf 109956800544840) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 630813) (lf 137999850127398) (lf 630813) (lf 630813)) (lf 3277119) (lf 94563100737580))) (node (node (node (lf 80999653353768227677749252) (lf 1035926877187440692) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 864795044384964764) (lf 1026940568519524436) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1974385) (lf 666609712409772044) (lf 1974385) (lf 1974385)) (lf 100061195714571)) (node (node (lf 15944730714125) (lf 1035927976699134006) (lf 15944730714125) (lf 15944730714125)) (node (lf 126458200121538) (lf 9372063008604333998182) (lf 126458200121538) (lf 126458200121538)) (node (lf 16712130745) (lf 114361557975102) (lf 16712130745) (lf 16712130745)) (lf 9371846792941266337816)) (node (node (lf 11879620745) (lf 125351439925306) (lf 11879620745) (lf 11879620745)) (node (lf 5839151123) (lf 138000118136854) (lf 5839151123) (lf 5839151123)) (lf 3227927) (lf 8486367050803601473564)) (node (node (lf 12148170899) (lf 1117002666804412488) (lf 12148170899) (lf 12148170899)) (node (lf 7181475939) (lf 138001058758704) (lf 7181475939) (lf 7181475939)) (lf 3342663) (lf 1008900880974053420))))) (node (node (node (node (node (lf 155653) (lf 1116987273641558060) (lf 155653) (lf 155653)) (node (lf 29140480991253) (lf 9371927884122838220872) (lf 29140480991253) (lf 29140480991253)) (node (lf 15369789635) (lf 1103492971191943216) (lf 15369789635) (lf 15369789635)) (lf 3244369)) (node (node (lf 10470137988) (lf 963869282075836468) (lf 10470137988) (lf 10470137988)) (node (lf 69823216705591) (lf 1026943867054456916) (lf 69823216705591) (lf 69823216705591)) (node (lf 132507192107185) (lf 666609714825691148) (lf 132507192107185) (lf 132507192107185)) (lf 7114014731)) (node (node (lf 1581213) (lf 8486466144289054965814) (lf 1581213) (lf 1581213)) (node (lf 5436416071) (lf 1130480481410842632) (lf 5436416071) (lf 5436416071)) (node (lf 2056429) (lf 936856486981271620) (lf 2056429) (lf 2056429)) (lf 1035911484024651800)) (node (node (lf 101166211170440) (lf 1144040757645852730) (lf 101166211170440) (lf 101166211170440)) (node (lf 14698569875) (lf 138001863180310) (lf 14698569875) (lf 14698569875)) (lf 3424537) (lf 8265042150715703230492))) (node (node (node (lf 106663500726404) (lf 9150620983040286703660) (lf 106663500726404) (lf 106663500726404)) (node (lf 34638307581975) (lf 117653516222540) (lf 34638307581975) (lf 34638307581975)) (node (lf 6912794663) (lf 138001863180350) (lf 6912794663) (lf 6912794663)) (lf 3539301)) (node (node (lf 12013707411) (lf 9371972909123995729972) (lf 12013707411) (lf 12013707411)) (node (lf 5033746499) (lf 139646433312852) (lf 5033746499) (lf 5033746499)) (node (lf 2056437) (lf 882786895388655636) (lf 2056437) (lf 2056437)) (lf 7895909108658213191704)) (node (node (lf 11476967587) (lf 8855473083357955145782) (lf 11476967587) (lf 11476967587)) (node (lf 14027399305) (lf 137997836599304) (lf 14027399305) (lf 14027399305)) (lf 140754603163894) (lf 8486529178191163850776)) (node (node (lf 26941055131661) (lf 1080969471202000960) (lf 26941055131661) (lf 26941055131661)) (node (lf 16711950537) (lf 16845094938) (lf 16711950537) (lf 16711950537)) (lf 3309863) (lf 1035913683047972892))) (node (node (node (lf 10000375941) (lf 900818886352912436) (lf 10000375941) (lf 10000375941)) (node (lf 101717107974297) (lf 1080983764853276748) (lf 101717107974297) (lf 101717107974297)) (node (lf 8121098341) (lf 1103496271471706186) (lf 8121098341) (lf 8121098341)) (lf 3252619)) (node (node (lf 810733705035423890) (lf 100062672142390) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 55531042054213) (lf 8855464095949909688410) (lf 55531042054213) (lf 55531042054213)) (node (lf 2007269) (lf 107756703432726) (lf 2007269) (lf 2007269)) (lf 7896017195049270280216)) (node (node (lf 15369281699) (lf 109956263641146) (lf 15369281699) (lf 15369281699)) (node (lf 42336231399437) (lf 1130494775330652172) (lf 42336231399437) (lf 42336231399437)) (lf 3318163) (lf 8043591149838238384156)) (node (node (lf 3154468903) (lf 8486529200181396406336) (lf 3154468903) (lf 3154468903)) (node (lf 16779010258) (lf 1130496976098770982) (lf 16779010258) (lf 16779010258)) (lf 3522869) (lf 810742496027377708))) (node (node (node (lf 9740205143287027277830) (lf 900818887158333492) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 9150449853405433594008) (lf 1117019159478976588) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 69826572574827) (lf 936849886690279432) (lf 69826572574827) (lf 69826572574827)) (lf 83567984181259)) (node (node (lf 12416393365) (lf 981884780365316150) (lf 12416393365) (lf 12416393365)) (node (lf 98530627489893313900199942) (lf 9150621013826612281444) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16712130743) (lf 909828290939273254) (lf 16712130743) (lf 16712130743)) (lf 1080947480969297944)) (node (node (lf 88859811120685952352403462) (lf 139646433132602) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 101553901283135817486237712) (lf 1130496974890811412) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3293453) (lf 864776894657544220)) (node (node (lf 132504104607917) (lf 1035937872303718472) (lf 132504104607917) (lf 132504104607917)) (node (lf 52232909938767) (lf 138001058709546) (lf 52232909938767) (lf 52232909938767)) (lf 3522881) (lf 864785692092792876)))) (node (node (node (node (lf 286731) (lf 1035922479140995116) (lf 286731) (lf 286731)) (node (lf 169328347742228) (lf 1026930673317609544) (lf 169328347742228) (lf 169328347742228)) (node (lf 1876069) (lf 1103512762401538096) (lf 1876069) (lf 1876069)) (lf 3490133)) (node (node (lf 647185) (lf 1035926877187506228) (lf 647185) (lf 647185)) (node (lf 11732696719070832541742) (lf 1117015860944044116) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 1153054011731837104) (lf 7674512144379207122956) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 136347495530507)) (node (node (lf 1843393) (lf 8486484158687564480566) (lf 1843393) (lf 1843393)) (node (lf 44535120437257) (lf 137997836304392) (lf 44535120437257) (lf 44535120437257)) (node (lf 2105533) (lf 891820483057057854) (lf 2105533) (lf 2105533)) (lf 1143997876692156440)) (node (node (lf 32438613270563) (lf 1144046255204073530) (lf 32438613270563) (lf 32438613270563)) (node (lf 1531270608053633044) (lf 16845094934) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3244315) (lf 981870486714155036))) (node (node (node (lf 2483101701) (lf 1144008871808679980) (lf 2483101701) (lf 2483101701)) (node (lf 11437512784544503578662) (lf 126450682986572) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1108016365720846534) (lf 16845094974) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3342697)) (node (node (lf 29138736029715) (lf 1144013269855191092) (lf 29138736029715) (lf 29138736029715)) (node (lf 13624713411) (lf 8486484176279750525014) (lf 13624713411) (lf 13624713411)) (node (lf 2056439) (lf 6494019607249497178132) (lf 2056439) (lf 2056439)) (lf 702645111867277336)) (node (node (lf 8338730055520019054755) (lf 9150666024534118629430) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829979623499) (lf 1130514566271811592) (lf 58829979623499) (lf 58829979623499)) (lf 17249067201) (lf 8855473066865280729112)) (node (node (lf 97318390292621) (lf 1026926274868314176) (lf 97318390292621) (lf 97318390292621)) (node (lf 136354475983048) (lf 1130496975964553252) (lf 136354475983048) (lf 136354475983048)) (lf 3244331) (lf 1144000075715477532))) (node (node (node (lf 13221666949) (lf 1035926877187293236) (lf 13221666949) (lf 13221666949)) (node (lf 136902151184567) (lf 1035951066443415628) (lf 136902151184567) (lf 136902151184567)) (node (lf 1621357445350457416) (lf 138002668699728) (lf 1621357445350457416) (lf 1621357445350457416)) (lf 3449251)) (node (node (lf 10256632912558071889926) (lf 864791189650931766) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 97926681115941660810297348) (lf 1080983764853407834) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8121147495) (lf 747687702258040868) (lf 8121147495) (lf 8121147495)) (lf 9150395792063801491480)) (node (node (lf 11611185285) (lf 1080973869248479290) (lf 11611185285) (lf 11611185285)) (node (lf 5436465223) (lf 1130500272888872972) (lf 5436465223) (lf 5436465223)) (lf 3514795) (lf 9150395794262824747036)) (node (node (lf 7449468967) (lf 9371972915721065496640) (lf 7449468967) (lf 7449468967)) (node (lf 745549) (lf 134701314981926) (lf 745549) (lf 745549)) (lf 3522871) (lf 7084369473998944649260))) (node (node (node (lf 109961364447364) (lf 9150485879449511854132) (lf 109961364447364) (lf 109961364447364)) (node (lf 1414162721943142426) (lf 981902372551442516) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 110621361578709332299202606) (lf 7453367386077380771848) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 94561892663303)) (node (node (lf 12416393353) (lf 100062672289846) (lf 12416393353) (lf 12416393353)) (node (lf 127007083520195) (lf 1144039658134257764) (lf 127007083520195) (lf 127007083520195)) (node (lf 16577781975) (lf 882796790993633318) (lf 16577781975) (lf 16577781975)) (lf 8412580072309605793816)) (node (node (lf 11879637157) (lf 1008926169741606970) (lf 11879637157) (lf 11879637157)) (node (lf 15034097864) (lf 134700107022356) (lf 15034097864) (lf 15034097864)) (lf 3244303) (lf 1035913683047759900)) (node (node (lf 3691421747) (lf 1144024264971223112) (lf 3691421747) (lf 3691421747)) (node (lf 12913288357932669026382) (lf 1130512369530224682) (lf 12913288357932669026382) (lf 12913288357932669026382)) (lf 3227973) (lf 9371810775139363586092)))) (node (node (node (node (lf 548899) (lf 8412724198492798189612) (lf 548899) (lf 548899)) (node (lf 103915996881045) (lf 1035937872572366920) (lf 103915996881045) (lf 103915996881045)) (node (lf 1099008066820260036) (lf 134703329247300) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3424599)) (node (node (lf 3288473613) (lf 1144013269855010868) (lf 3288473613) (lf 3288473613)) (node (lf 21475369022) (lf 1080989262411497556) (lf 21475369022) (lf 21475369022)) (node (lf 1153054011597390000) (lf 828753600296828940) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 1117024657037197319)) (node (node (lf 15101075609) (lf 8412724203990356328502) (lf 15101075609) (lf 15101075609)) (node (lf 13490512069) (lf 1130494775062216712) (lf 13490512069) (lf 13490512069)) (node (lf 1153058959936815292) (lf 7674737355146901635140) (lf 1153058959936815292) (lf 1153058959936815292)) (lf 1035911484024717336)) (node (node (lf 90068884532267570048622602) (lf 8412616123096857378880) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 12618104419007622332438) (lf 138000118136858) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3178789) (lf 85769021128732))) (node (node (node (lf 4630618117) (lf 819754093328646196) (lf 4630618117) (lf 4630618117)) (node (lf 101167352135846) (lf 139646433132620) (lf 101167352135846) (lf 101167352135846)) (node (lf 1108016365720617126) (lf 138001863393348) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3285391)) (node (node (lf 46732801187861) (lf 900819985864540214) (lf 46732801187861) (lf 46732801187861)) (node (lf 14161600707) (lf 8486529212276024311894) (lf 14161600707) (lf 14161600707)) (node (lf 2056419) (lf 101165002637332) (lf 2056419) (lf 2056419)) (lf 6641602569237720039448)) (node (node (lf 55528894275589) (lf 105558753935418) (lf 55528894275589) (lf 55528894275589)) (node (lf 99740291233317385855918090) (lf 1103512759717183496) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 17248952545) (lf 6641602571436743295004)) (node (node (lf 8707709976289488486564) (lf 1116998268757901376) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 136354475868312) (lf 138001058660388) (lf 136354475868312) (lf 136354475868312)) (lf 3244337) (lf 9150566931048665137180))) (node (node (node (lf 319495) (lf 864790089602433076) (lf 319495) (lf 319495)) (node (lf 106115288703129) (lf 1144037459110920268) (lf 106115288703129) (lf 106115288703129)) (node (lf 1630363545429098570) (lf 5460866824533992112136) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3219847)) (node (node (lf 1253401) (lf 8412580088802280210486) (lf 1253401) (lf 1253401)) (node (lf 125357748953282) (lf 1026943867457142880) (lf 125357748953282) (lf 125357748953282)) (node (lf 8523800663) (lf 882795691482005540) (lf 8523800663) (lf 8523800663)) (lf 819738700165857304)) (node (node (lf 15369281669) (lf 126450682921018) (lf 15369281669) (lf 15369281669)) (node (lf 6375989323) (lf 1103489670241091596) (lf 6375989323) (lf 6375989323)) (lf 3211529) (lf 7379517370382741323804)) (node (node (lf 62126769446957) (lf 1080969471202246720) (lf 62126769446957) (lf 62126769446957)) (node (lf 794653) (lf 1130514568285077542) (lf 794653) (lf 794653)) (lf 3473723) (lf 819749697295401004))) (node (node (node (lf 614411) (lf 981883680853688372) (lf 614411) (lf 614411)) (node (lf 12685058221) (lf 1080981565829988436) (lf 12685058221) (lf 12685058221)) (node (lf 16108085478) (lf 7674755336560062316552) (lf 16108085478) (lf 16108085478)) (lf 98961147199499)) (node (node (lf 10404369013426366930954) (lf 981884780365381686) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 126457260597442) (lf 1144040757645885542) (lf 126457260597442) (lf 126457260597442)) (node (lf 2039929) (lf 1071950177185021994) (lf 2039929) (lf 2039929)) (lf 900803493995544600)) (node (node (lf 11879637129) (lf 1026943867054456890) (lf 11879637129) (lf 11879637129)) (node (lf 1728595) (lf 137998642167828) (lf 1728595) (lf 1728595)) (lf 3227925) (lf 7896071240443822080028)) (node (node (lf 3959840803) (lf 1035937872303784008) (lf 3959840803) (lf 3959840803)) (node (lf 2105569) (lf 138000118562858) (lf 2105569) (lf 2105569)) (lf 3227975) (lf 94563637755948)))) (node (node (node (node (lf 1597573) (lf 9150611975841031946284) (lf 1597573) (lf 1597573)) (node (lf 9002857884217955877012) (lf 1080973869248757832) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1099008066820014244) (lf 134704134553680) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3318163)) (node (node (lf 5436219409) (lf 8855446060660679245876) (lf 5436219409) (lf 5436219409)) (node (lf 1153027620096901296) (lf 1080990361923141716) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 811059) (lf 909828289194442764) (lf 811059) (lf 811059)) (lf 7084252369413516525592)) (node (node (lf 2885984291) (lf 1026920777712959542) (lf 2885984291) (lf 2885984291)) (node (lf 13490512009) (lf 1130500272620437512) (lf 13490512009) (lf 13490512009)) (lf 1720444884563640382) (lf 1143997876692221976)) (node (node (lf 11544125602) (lf 963875879145537600) (lf 11544125602) (lf 11544125602)) (node (lf 16711950551) (lf 138001863180314) (lf 16711950551) (lf 16711950551)) (lf 3162407) (lf 963856087936303132))) (node (node (node (lf 9463472261) (lf 819754095341912116) (lf 9463472261) (lf 9463472261)) (node (lf 135252279746726) (lf 1144031961552699468) (lf 135252279746726) (lf 135252279746726)) (node (lf 6913040457) (lf 1130517868967493702) (lf 6913040457) (lf 6913040457)) (lf 3359091)) (node (node (lf 99516339658901) (lf 981884780365168694) (lf 99516339658901) (lf 99516339658901)) (node (lf 8338874188302428700867) (lf 9372026971011221946454) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859763) (lf 12348538902) (lf 1859763) (lf 1859763)) (lf 810731499703140376)) (node (node (lf 10773348927598900822020) (lf 1026926274868150330) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1786059) (lf 137998104739852) (lf 1786059) (lf 1786059)) (lf 3187075) (lf 810733698726395932)) (node (node (lf 3288719403) (lf 981890278997311552) (lf 3288719403) (lf 3288719403)) (node (lf 6107521051) (lf 1103496268921569316) (lf 6107521051) (lf 6107521051)) (lf 3391797) (lf 8486529180390187106332))) (node (node (node (lf 9739988966106397196292) (lf 864790091615698996) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 136901614280857) (lf 1117018059967332428) (lf 136901614280857) (lf 136901614280857)) (node (lf 15906676909) (lf 828753600028393480) (lf 15906676909) (lf 15906676909)) (lf 3408255)) (node (node (lf 153933305790472) (lf 900819986133090358) (lf 153933305790472) (lf 153933305790472)) (node (lf 125357547602052) (lf 1080987063388291168) (lf 125357547602052) (lf 125357547602052)) (node (lf 7986667575) (lf 828759099599880230) (lf 7986667575) (lf 7986667575)) (lf 864774695634288664)) (node (node (lf 10846928735012479320070) (lf 119852807913530) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7449862223) (lf 1130534357749841932) (lf 7449862223) (lf 7449862223)) (lf 3326217) (lf 8412535038512355262492)) (node (node (lf 91882494649641645491191824) (lf 963880277192048712) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 53332690034775) (lf 1103512761730449446) (lf 53332690034775) (lf 53332690034775)) (lf 3350935) (lf 981879282807029804))) (node (node (node (lf 81000833945388945089052676) (lf 98963160662068) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 35738356244535) (lf 119853881704532) (lf 35738356244535) (lf 35738356244535)) (node (lf 7584211025) (lf 6051198665889813790732) (lf 7584211025) (lf 7584211025)) (lf 1144014369366392843)) (node (node (lf 10537312397) (lf 100062672355382) (lf 10537312397) (lf 10537312397)) (node (lf 1646665) (lf 1117024657037197418) (lf 1646665) (lf 1646665)) (node (lf 1153058410315284664) (lf 12348801086) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 83568521478168)) (node (node (lf 12416491657) (lf 1080989262411497530) (lf 12416491657) (lf 12416491657)) (node (lf 14698602707) (lf 134701985955862) (lf 14698602707) (lf 14698602707)) (lf 3277079) (lf 9371810766343270563868)) (node (node (lf 12282388643) (lf 1144024264971288648) (lf 12282388643) (lf 12282388643)) (node (lf 6778806307) (lf 138000520953904) (lf 6778806307) (lf 6778806307)) (lf 3162443) (lf 1026915279751970860))))) (node (node (node (node (node (lf 286725) (lf 1144008871808434220) (lf 286725) (lf 286725)) (node (lf 169328347856932) (lf 8486511190180933402696) (lf 169328347856932) (lf 169328347856932)) (node (lf 15369789603) (lf 1130514568956166192) (lf 15369789603) (lf 15369789603)) (lf 3342673)) (node (node (lf 11543879812) (lf 981883680853753908) (lf 11543879812) (lf 11543879812)) (node (lf 69823216672815) (lf 1035951066443415636) (lf 69823216672815) (lf 69823216672815)) (node (lf 141303419363505) (lf 7231790286609372577804) (lf 141303419363505) (lf 141303419363505)) (lf 105558753935371)) (node (node (lf 1843357) (lf 9371909859828724056118) (lf 1843357) (lf 1843357)) (node (lf 44535120453641) (lf 1103463281693196296) (lf 44535120453641) (lf 44535120453641)) (node (lf 2056381) (lf 936857586492899398) (lf 2056381) (lf 2056381)) (lf 83569997873176)) (node (node (lf 101166882275464) (lf 131948912394298) (lf 101166882275464) (lf 101166882275464)) (node (lf 5704933445) (lf 138001997414422) (lf 5704933445) (lf 5704933445)) (lf 3490073) (lf 8855337961075482624028))) (node (node (node (lf 1089541) (lf 9371981911925203976236) (lf 1089541) (lf 1089541)) (node (lf 65425170161687) (lf 119852807913548) (lf 65425170161687) (lf 65425170161687)) (node (lf 61029808365607) (lf 138001997414462) (lf 61029808365607) (lf 61029808365607)) (lf 3178857)) (node (node (lf 14161191059) (lf 8855473082258443518004) (lf 14161191059) (lf 14161191059)) (node (lf 5570650179) (lf 1117024657037197396) (lf 5570650179) (lf 5570650179)) (node (lf 2007267) (lf 6272631656766815633428) (lf 2007267) (lf 2007267)) (lf 8043483061248158040088)) (node (node (lf 11476983971) (lf 9371981917422762115126) (lf 11476983971) (lf 11476983971)) (node (lf 936859236700815496) (lf 1103489669972656136) (lf 936859236700815496) (lf 936859236700815496)) (lf 17249067257) (lf 8855464059666025971736)) (node (node (lf 24741897609229) (lf 1144019866924712000) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101141145) (lf 138004682096666) (lf 15101141145) (lf 15101141145)) (lf 3326247) (lf 85769021194268))) (node (node (node (lf 11074117765) (lf 98961684119604) (lf 11074117765) (lf 11074117765)) (node (lf 136901614297269) (lf 1117012562409111628) (lf 136901614297269) (lf 136901614297269)) (node (lf 7584129097) (lf 1130517869235929162) (lf 7584129097) (lf 7584129097)) (lf 3375481)) (node (node (lf 810731505810817156) (lf 1144014369366425654) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 55531042086981) (lf 9371972930014716657754) (lf 55531042086981) (lf 55531042086981)) (node (lf 2007221) (lf 101166210138138) (lf 2007221) (lf 2007221)) (lf 8412526029114077249560)) (node (node (lf 125905692565667) (lf 109956800512058) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535388872717) (lf 1103475376589717516) (lf 44535388872717) (lf 44535388872717)) (lf 3326211) (lf 8412526031313100505116)) (node (node (lf 4228243499) (lf 1026926275271098432) (lf 4228243499) (lf 4228243499)) (node (lf 16779010250) (lf 1130500274633703462) (lf 16779010250) (lf 16779010250)) (lf 3359031) (lf 810742496564248620))) (node (node (node (lf 10268778629) (lf 8412616116499787612212) (lf 10268778629) (lf 10268778629)) (node (lf 34638576050203) (lf 1144040757645852748) (lf 34638576050203) (lf 34638576050203)) (node (lf 69826572574823) (lf 882780298319216648) (lf 69826572574823) (lf 69826572574823)) (lf 83568521052171)) (node (node (lf 12416393353) (lf 1008906378532192310) (lf 12416393353) (lf 12416393353)) (node (lf 98531217785703672605851654) (lf 9371981942711529554020) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 17114783975) (lf 936849888703545382) (lf 17114783975) (lf 17114783975)) (lf 1143997876692008984)) (node (node (lf 15503515811) (lf 981902372551442490) (lf 15503515811) (lf 15503515811)) (node (lf 101553901350691461298454544) (lf 1103478675661520916) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3326221) (lf 85767544586268)) (node (node (lf 16174817457) (lf 109958276939848) (lf 16174817457) (lf 16174817457)) (node (lf 69825364451415) (lf 138000118300714) (lf 69825364451415) (lf 69825364451415)) (lf 3547567) (lf 8043645201829859950636)))) (node (node (node (node (lf 548875) (lf 1080958476085788716) (lf 548875) (lf 548875)) (node (lf 103915996995749) (lf 8855464086054305038408) (lf 103915996995749) (lf 103915996995749)) (node (lf 6778806309) (lf 1130534360165761072) (lf 6778806309) (lf 6778806309)) (lf 3539285)) (node (node (lf 647215) (lf 98963160727604) (lf 647215) (lf 647215)) (node (lf 1581121) (lf 1144037459110920276) (lf 1581121) (lf 1581121)) (node (lf 1085498367919390896) (lf 666609716973174796) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 117653516222475)) (node (node (lf 12953297049) (lf 981884781439172662) (lf 12953297049) (lf 12953297049)) (node (lf 4899512329) (lf 1103472077786349576) (lf 4899512329) (lf 4899512329)) (node (lf 2007277) (lf 936856480001851454) (lf 2007277) (lf 2007277)) (lf 963853888913047576)) (node (node (lf 58827831877675) (lf 900825483691229248) (lf 58827831877675) (lf 58827831877675)) (node (lf 1761367) (lf 138004682096662) (lf 1761367) (lf 1761367)) (lf 3277083) (lf 1008892084881031196))) (node (node (node (lf 4630585349) (lf 9150666019036560490540) (lf 4630585349) (lf 4630585349)) (node (lf 11437512784544503578646) (lf 7114227788) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1108016365720846502) (lf 138004682096702) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3391851)) (node (node (lf 29139004497941) (lf 9150666023434607001652) (lf 29139004497941) (lf 29139004497941)) (node (lf 14161584323) (lf 981902373625217110) (lf 14161584323) (lf 14161584323)) (node (lf 2023651) (lf 101165002375188) (lf 2023651) (lf 2023651)) (lf 8855139800492854706200)) (node (node (lf 1351717) (lf 9372026953419035902006) (lf 1351717) (lf 1351717)) (node (lf 58829979639883) (lf 1103496267042521096) (lf 58829979639883) (lf 58829979639883)) (lf 17249018097) (lf 1080947480969691160)) (node (node (lf 95119232770189) (lf 1035933474257272896) (lf 95119232770189) (lf 95119232770189)) (node (lf 123159665246360) (lf 1103478676735262756) (lf 123159665246360) (lf 123159665246360)) (lf 3309867) (lf 8412679153700431380508))) (node (node (node (lf 13221798021) (lf 98963160514612) (lf 13221798021) (lf 13221798021)) (node (lf 12416639129) (lf 123152416637004) (lf 12416639129) (lf 12416639129)) (node (lf 1621361844068073544) (lf 1103512764549021776) (lf 1621361844068073544) (lf 1621361844068073544)) (lf 3506553)) (node (node (lf 10256777027746147745798) (lf 7896071254737473241142) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 97926681115943860034904068) (lf 1144034160576118874) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 8121147479) (lf 828755800930730020) (lf 8121147479) (lf 8121147479)) (lf 9371756720948718764056)) (node (node (lf 15369347237) (lf 1144024264971190330) (lf 15369347237) (lf 15369347237)) (node (lf 6376005711) (lf 134702523580428) (lf 6376005711) (lf 6376005711)) (lf 3547567) (lf 9371756723147742019612)) (node (node (lf 7449600047) (lf 1035933474525855808) (lf 7449600047) (lf 7449600047)) (node (lf 745501) (lf 137999849865254) (lf 745501) (lf 745501)) (lf 3359035) (lf 819749695282135084))) (node (node (node (lf 106507) (lf 9371846808334429126708) (lf 106507) (lf 106507)) (node (lf 12953559221) (lf 1026938369496236116) (lf 12953559221) (lf 12953559221)) (node (lf 140203907735783) (lf 7674728314962298044424) (lf 140203907735783) (lf 140203907735783)) (lf 94563100622855)) (node (node (lf 50031738724379) (lf 1080963973643862070) (lf 50031738724379) (lf 50031738724379)) (node (lf 127008023060679) (lf 9150666049822886068324) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577781943) (lf 828759099868315690) (lf 16577781943) (lf 16577781943)) (lf 8855301930079440338968)) (node (node (lf 12416508069) (lf 1035947767908483130) (lf 12416508069) (lf 12416508069)) (node (lf 16107839688) (lf 1103489670777962516) (lf 16107839688) (lf 16107839688)) (lf 3260687) (lf 1144000075715264540)) (node (node (lf 3959857203) (lf 963880277192114248) (lf 3959857203) (lf 3959857203)) (node (lf 12913288357382577635406) (lf 1130514568553513002) (lf 12913288357382577635406) (lf 12913288357382577635406)) (lf 3342661) (lf 900814488574951468)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8486529189186280128556) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 9002857885867424759972) (lf 8855473093253559795784) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1099008066820260004) (lf 134703463465030) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3490135)) (node (node (lf 5435957261) (lf 8855401024664405458996) (lf 5435957261) (lf 5435957261)) (node (lf 175926223028272) (lf 1117018059967332436) (lf 175926223028272) (lf 175926223028272)) (node (lf 974947) (lf 828755799320117260) (lf 974947) (lf 974947)) (lf 6346382606463792283672)) (node (node (lf 123158188490904) (lf 1008906379203444790) (lf 123158188490904) (lf 123158188490904)) (node (lf 110514274869385) (lf 1103475376321282056) (lf 110514274869385) (lf 110514274869385)) (node (lf 2089087) (lf 7674755369545411149892) (lf 2089087) (lf 2089087)) (lf 83569997938712)) (node (node (lf 90068884532267569981440010) (lf 8486403099391829803072) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14430134471) (lf 138000520839194) (lf 14430134471) (lf 14430134471)) (lf 3195173) (lf 1080949679992700956))) (node (node (node (lf 2483200005) (lf 819754093865517108) (lf 2483200005) (lf 2483200005)) (node (lf 1107986675685277862) (lf 981902372551442508) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 9076870067985174806694) (lf 1130534361507938372) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3309935)) (node (node (lf 83418980732527781374738436) (lf 100060658876470) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 15235342531) (lf 8855464093750886432854) (lf 15235342531) (lf 15235342531)) (node (lf 2056403) (lf 1071957876316946452) (lf 2056403) (lf 2056403)) (lf 774702703892070424)) (node (node (lf 10773132750418740527108) (lf 963875879145439290) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 99740291233317385788735498) (lf 1130534357481406472) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 17248952513) (lf 774704903452196892)) (node (node (lf 8707655931444491223180) (lf 1144019866924777536) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1794139) (lf 137999715647524) (lf 1794139) (lf 1794139)) (lf 3309873) (lf 8412724189696705167388))) (node (node (node (lf 581639) (lf 864790090139303988) (lf 581639) (lf 581639)) (node (lf 136902151184565) (lf 1035953265466703948) (lf 136902151184565) (lf 136902151184565)) (node (lf 1630363545429098538) (lf 828743704423596040) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3416479)) (node (node (lf 13745439023113) (lf 8486367065097252634678) (lf 13745439023113) (lf 13745439023113)) (node (lf 109964384813188) (lf 8855464099248444571744) (lf 109964384813188) (lf 109964384813188)) (node (lf 8523800631) (lf 891802890870964260) (lf 8523800631) (lf 8523800631)) (lf 819738700702728216)) (node (node (lf 125906229436549) (lf 131948912148538) (lf 125906229436549) (lf 125906229436549)) (node (lf 7449731147) (lf 1103490769752735756) (lf 7449731147) (lf 7449731147)) (lf 3227913) (lf 819740899189112860)) (node (node (lf 62126769446929) (lf 1144019866924957760) (lf 62126769446929) (lf 62126769446929)) (node (lf 696397) (lf 1103496269055787046) (lf 696397) (lf 696397)) (lf 3522875) (lf 9371765739143089799212))) (node (node (node (lf 1155085) (lf 1008905279020564532) (lf 1155085) (lf 1155085)) (node (lf 12685058205) (lf 1144031961552699476) (lf 12685058205) (lf 12685058205)) (node (lf 17047617775) (lf 936823495592640520) (lf 17047617775) (lf 17047617775)) (lf 98961684070411)) (node (node (lf 10404369013426299748362) (lf 1008906378532257846) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 1035945575462789314) (lf 9150666050922397696102) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 25233924214) (lf 107764488110142) (lf 25233924214) (lf 25233924214)) (lf 8412616101106624823320)) (node (node (lf 12416508041) (lf 1080987063388209210) (lf 12416508041) (lf 12416508041)) (node (lf 5839167571) (lf 16844537878) (lf 5839167571) (lf 5839167571)) (lf 3162391) (lf 8043645193033766928412)) (node (node (lf 12282405043) (lf 109958277005384) (lf 12282405043) (lf 12282405043)) (node (lf 1859683) (lf 1130534359763107882) (lf 1859683) (lf 1859683)) (lf 3260743) (lf 963864884029259820)))) (node (node (node (node (lf 1335443) (lf 9371972904725949218860) (lf 1335443) (lf 1335443)) (node (lf 9002857885867424645268) (lf 1117002666804592712) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1892455) (lf 16845832286) (lf 1892455) (lf 1892455)) (lf 3514795)) (node (node (lf 1543675923) (lf 8486529193584326639668) (lf 1543675923) (lf 1543675923)) (node (lf 1597507) (lf 1117019159478976596) (lf 1597507) (lf 1597507)) (node (lf 679987) (lf 936849886958714892) (lf 679987) (lf 679987)) (lf 7379400274593406222360)) (node (node (lf 2886000675) (lf 8855464076158700388406) (lf 2886000675) (lf 2886000675)) (node (lf 14027399365) (lf 134702523547656) (lf 14027399365) (lf 14027399365)) (lf 1720444884563509310) (lf 8412679151501408124952)) (node (node (lf 1400994) (lf 981890277923455040) (lf 1400994) (lf 1400994)) (node (lf 15101255833) (lf 138001997414426) (lf 15101255833) (lf 15101255833)) (lf 3211559) (lf 981870486714220572))) (node (node (node (lf 10000343173) (lf 8855256909476329340980) (lf 10000343173) (lf 10000343173)) (node (lf 135252212596902) (lf 1008926169741606988) (lf 135252212596902) (lf 135252212596902)) (node (lf 8121098343) (lf 138001997611078) (lf 8121098343) (lf 8121098343)) (lf 3391859)) (node (node (lf 99516071190661) (lf 1008906378532044854) (lf 99516071190661) (lf 99516071190661)) (node (lf 1613893) (lf 8412724223781565628506) (lf 1613893) (lf 1613893)) (node (lf 1728691) (lf 107764488110102) (lf 1728691) (lf 1728691)) (lf 7379508360984463310872)) (node (node (lf 10773348927599370608644) (lf 1035933474257109050) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 14631395522) (lf 1103472078054785036) (lf 14631395522) (lf 14631395522)) (lf 3195139) (lf 7379508363183486566428)) (node (node (lf 3288719399) (lf 9371927879724791709760) (lf 3288719399) (lf 3288719399)) (node (lf 52232909905947) (lf 137999715909668) (lf 52232909905947) (lf 52232909905947)) (lf 3424565) (lf 8855464061865049227292))) (node (node (node (lf 79791760533807327459983364) (lf 8855301945472603127860) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12953526425) (lf 1144039658134208588) (lf 12953526425) (lf 12953526425)) (node (lf 131957302001836) (lf 101164197068808) (lf 131957302001836) (lf 131957302001836)) (lf 3441023)) (node (node (lf 10268876937) (lf 900819986669961270) (lf 10268876937) (lf 10268876937)) (node (lf 125357748953220) (lf 9150666047623862812768) (lf 125357748953220) (lf 125357748953220)) (node (lf 17114800375) (lf 101166210334758) (lf 17114800375) (lf 17114800375)) (lf 83567984459800)) (node (node (lf 10847144907794593103878) (lf 125351037141050) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1712209) (lf 134700106694676) (lf 1712209) (lf 1712209)) (lf 3178765) (lf 8486322014807327686684)) (node (node (lf 11216124835161333678096) (lf 981894675969966152) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 53332690034767) (lf 1130534359494672422) (lf 53332690034767) (lf 53332690034767)) (lf 3375425) (lf 94565114003500))) (node (node (node (lf 81000834017446539126980612) (lf 1080962874132234292) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 69823350956091) (lf 1080983764853276756) (lf 69823350956091) (lf 69823350956091)) (node (lf 7584210993) (lf 6124985642184786214924) (lf 7584210993) (lf 7584210993)) (lf 5100748811)) (node (node (lf 12684861589) (lf 1080963973643927606) (lf 12684861589) (lf 12684861589)) (node (lf 44535120453701) (lf 1144046255204073578) (lf 44535120453701) (lf 44535120453701)) (node (lf 2089211) (lf 130854232637502) (lf 2089211) (lf 2089211)) (lf 963853888912982040)) (node (node (lf 12416589961) (lf 1144039658134208570) (lf 12416589961) (lf 12416589961)) (node (lf 14430134467) (lf 138000520839190) (lf 14430134467) (lf 14430134467)) (lf 3293463) (lf 900805692481929244)) (node (node (lf 12282388627) (lf 8855401035659521736776) (lf 12282388627) (lf 12282388627)) (node (lf 7181492323) (lf 1103489672657010736) (lf 7181492323) (lf 7181492323)) (lf 3195211) (lf 1035922479140929580))))))
set_option maxRecDepth 524288 in
private def p20362 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c060d6819a8abf157c0484aff84ce02446c480f093af2f8c1338bfc939f20f414c4989835606724a0c925050a2be2495c051012601ec02f89178aae158a487c0a30199213e13f82928ba3195c2e845678c0e17742b345658c3a15920d8c1b1010520f632585e2905b0c0c5ce482b8b5e005c30e85429043122423b454d8a9a18322e7cd5d0b9d192e326864a8cc315c404846178c2e187c33046098cae18223f5c1ef04111f560cf8be68d0b0a3c42786851a6916b65cd87d50b5a141c28187eb1726208414e824910551fae5cd850709fe140c093883d121e1f7c416827f0fd6092414e490f8a0e1414487483d9736141c282883d121f06d40b78b98907b13fc4a087de9057140427f810d16ee2e94112892b121e0f8448b482980aa35dc0ae8da9172920865c98b9b097212b45bb823f044a213c46248198b4205723eac5ad107a129425c84b5095a13fc2828b9b0faa078c0f0884f103209fc57f8821046e05b40b4841715ea10e45764821894a12d427f850502f2094420b8dcf1601206641e8b9b0faa078442781e3097212b440c8169105608da40cc4ff08e636e45d347d5973620f425284b9096a12b427f8505105a09fc14287eb0faa079c1248829046e05b40b48417104210e440c4941905a0a143ea484f89fe213c13e828513ad213e27f892b04fe2362415c4b5094a05e42828417105605cc25684ff0fd6271c0f189d50872213c4e7482b83c209840f3882910321114415483d8fbe078c0f08987107a2502427c477085d20f669a84a5096a14145cd8281118a2e640bc8251082e2624222897a8b5b16b441e8d35094a12e425a850517362e640bc8b91082e25ec099884f1a92090c4a0868585022312341cd65040d16b65cc8b971736070441e86850d0634d40d084ff03362e540d18dcb17222c340b780991726047c0cb85ad0b56191432a85a10b6635dc6d38281083e108c0ef8ba708f611ca6cbc4d507c6147a48ec1ef040d22b61aa885d9b4a30a241ecb9b107a06840cd8b94907b06846e888ad04fe374c5c88b99094a12d4282841710ba236448e813310792176124824310ba04cc4e348ad894a12d427f85051256365c5c88dd5048622b26eac507094a12e425a84ff0a0a085c4564d97973206846cb4dd1834213fc142827d13ae37446e9cb991b2f05e45cb81a51b2e2cf26e8c4a5097212d427f850517223524456c8ad0266105c5764dcf888a2bb26e6c2070b8a179c32884f69b9705fc0be8b9703462e426b5c3551b4a2e8241ec24904a620f232cc65b0cb235aa6e4cb9508a62e826e3cd331619371625a84ad09fe370e21984789b7b369461c4dbb86b20d546dd4b419b7a2d045a44dc18a022fbc6a58bec9b7f19142d04dbd835206945d645578c8a155a6ddcbd51a962f4a2d4c053012216a40694db989fe273c2db846713ad36de07c80f29683068c5a040df807e037a494c4ff125624a423389229b6b2f542148c388ac319542b04d739ae6076a6d9c5690121020e02380828a8b15142d0455f8ad2194c2af4db189fe261423289809b5f00f401f81008a930d5c1ad8c388a8317ec04885490ae514f62b68090832702442b4856d0a7a15042a985f5032601826d6c6450be936ae2d2861d0bf136a608c819e9b4f047c0af4da58a020cf26d1c50106ae0d6c6038d4b1805368603981a5012a002a6cfcd4b187d36761ae8bf4800b017400280cc83bb07740484d9b80f607642b086550b6527662d480908b6f13fc4ec89d508d227422d4c57b0a8b19142b641dd8ae207742a285b683270024173400b838614040ec8d750b62002c02980570a7a2dec5c385a91a96064c2298b889b3301c40398b949b2f011c0434d9581fa35c22bbc6530aed163e31a858e824f049c0cf4d93883e0baa6c1cd830b3936466ba8d6f18a5363e32a858a9b1b04940cf4d8b8ca617c26c4c58b0caa15aa6c3c0cd00ba36162bb8d838ca6154a6c0c03d1a7935fe01e80869afb15142d24d7b9a960e6232ec65d0c5f195c3174d798b4a02442a285709aef047c0ae4d7583b235ce04885b10ca615a26b8c045010535be280835906aa35b66218d4b1895356e0a98d488b9b11e424645238a5211bc291454f8a9e1732327cd5b0b9d15362a6864e8aa3154432c4d6b8996147a6aacd550b9d35a60f78d6789ee08246b2c6490b7b195c2de45518aa2191c27b4d63898614bc27e4d61899613da6afc4d70a3d35762a885df0529171e2ef85bf8cb6171a2a5c5bf052a152c2f14d5b8cb616ea6acc1ed0411355e065822e8c83190425045878a9a161a6aac65b0c8d354e2a585cb045d184632d86109aa319342df4d4f8a4e13f26a6c4d7050208b26a5c2b3067d3526263825304de085a6a3cd4714d329a421c844514c929a6534843b14c5351e52e8a5b087e295a4acc95312b211144ab4001800e00040df815f03b635162ce86530b61350e17a84ed05e5037e06f806c9a8318d42be4d3f81d60ed269ec0e91a770c940364d3981d234de191806c9a6b13fc4c54d33965a0f045994d31898e054c20e4339855a0ce2697c31305560bd2696c31b05e934ae190806c86ff0c6c1b9414986fe0e0425f84a9042e055c0a4802484e709cc28a4d29824e0662310c6570c41349e28e8d258c8e348e32d86589a43133c27b4d1f89a213da68ec1f104fa09a268dc12702d5) (ReplayFast.packedGroup 6 0x36245bc800516ee01c402884ff038a009c5c7847908ee107c0af85a50c3a15c404880838132026c5bf84891715009e0018b8d16ee140427f8da517120f042298acf0a322e0a002c119023e067c5bd4003897212b40ee80050106089411f8003004e088c04982250452028c11281cb00a213fc08582670516058c0ae841f0232046c23c819f1aee2eb45fb8b490a3206c408288da851714042d285a10c3a19142bf85d901a60a2c1f183e711a204344844223844a000c0518071039601441148223023605742d285a10c3a19142b8857f0bb2024406983eb051508a660f8c0b053623441ef88b2804f07740028083044a12e4256823f0006072c0288099004e08a462980710396140427f829117ea099c45e88c707d22312148c501033e066c01181a1067e35d41ab8c48845301440e582250132009c0018071021608a428c835d1b4d08a66c88d650342066a013c4ff08f211dc20f847b004e058a001c1cb09fe2e9441485a50b3a168430e86530c8a15c42ad85b10bb20a2c28c8ba708ee11ec0018b970132077a001c4ff08ee01442448ba301360d3c188809100060182111c4ff0216099c6bb82230536234446d80ef07c21d4c08388d284472f944c48bb48217140408588bc81072e6c0ee87d5097212b411f8c2d000a01441f28c13010608a461782910b5e0264111429189fe11dc23c8501096a12b42198d4b18520f0449c89bd03c6066c3f3818f17cd08a65cd80710faa014428081cd06ba08a42d7842302be169430e85710bf20244153809318522d4c1e08b01137a114c5f34229839a014404c80910ad215b432986450b6216840ef815f08f6118c20f8db881072e6c03887d500a2041414d85af013206fc1118c2f06ba35d40d0819b17ce36840d18b5301062eda111c1bf09fe11e423b841f08f6057c013cd4503bd00160028b9b000a30b40ee84b9095a13fc11f83e5004e06fc0e281cd07ba16ba013c3e50452088c3ea80a300a20a440af85a50c3a17e41538c2906aa0f0401342a78a02352c19f8c27053e0e441ac82ea852313fc20f8479084630ba013c07100a215c42a18591012203cc04c80f9004e0a4400b85e1054e0aa4235c6570c7e12821f2c7d5014601c4028850109fe0f940ae85a50c3a15c42bf80d30722309c6a58c2906aa0f04048891301360f8c61583f312110f9627f81bf038a07345fe83dd97ce30bc0cd81e308ed001614781dd00a2141c25c84ad09fe14140e58225047e36a434283dd174a01c41f28c0b0132001406b8b7507d2231c13380ef17ea1d8c0cf819b01fa04940dd43e98a020fa40b185a50c3a15c4048832f08d631246298d4b1b890fa627f83e887cb08940e5805109fe0f7c46383e50c3a16940b183e9883e11a423c8c5287cb028c03880510ab615fc2c8890f01e2035407c8c1f022e05e41f98bbf189a00b4188809b00c10f7e03881cb00a2099c0778bf5033e066c580811903422d6c0ae8093005201ec2b285a487bb1a141128da9039612b427f84b707ba0f7c28c827f07c20f9c5d388bf117611e41cc82ef07e622d41888ba287bf014427f867d07d20e441f28b9f07be02442b686450b4220a21f4c4ff0cfa014428084ad096e241c1cc8d4b17420d541ef80910b5215b4008864510310f7e2808d4b0132024c04d8b97167a2e8c58083f3063237241b98489174d0f766d48501095a13fc25b807101460f04085827f01de1d8c08181070db624641ee83df120e16a41cc809b00b6352c4708319188d042e051807109fe231c1f483e107ce16a445f88bb02160e6c368805b1169077628084b9095a13fc25b8b93047e2f3c5ed81dd12860f045ea8d4b067e2f4c1cc80230722067c5e2826711760a044b549438a0213fc6d4827d050225ca0eecbdb1b762f3c25c84ad047e2e4c03880510a0213fc6f68bdf08ee11ec4a18bc5033e066c01181a1067e2f541e088d103ca2f1c04c81c103b9234628084ff11a226fc142893892872f6c5e78b930a0212b427f84b704ce2d144a1893907820f9c5ea8d7b126d2d165e781c709fe37b45ef847708f62f6c6dd8105168a2f1c5d4c29b17952d165c9807100a202640ee81a1034a068c5a28083175137b65ed8bcf097212b411f8b930a0213fc25b85191bda2f1413388c7128625cc08483c10dce2f540658d4b073225aa6f6cbdb179e14640e78dbb172601c4028850109fe067c0cd802303420cfc5ea83c1137e2f2c14d8bc7013235d26f5c2ab05ad37a62ab85b49bcf0c541794027804e00a40428b528fab046408f87d49bcb0aac179406580a201926f1c0450109378620f84789bbf11e46074ddd9b4a2fba6edc1c7037a2ff26ecc4ff06a60d5c61f8c531baf10ac23c4dd580a200bc187805e9b7714046dd4dd3867a30e26e8c1cf17ed373e0938be502de2eb26c9c5011852352c19f8c2700460a7c1c88d9302d52f0e5e1816f18452e1602885011a960cfc5c38023053e0ab40b58b85083e361e18182e6800b0144002861d0b4a057400880071b0d0016028855b0afe00126e5c35d1add15162a281629b53140427f891304fe22f26d3c091051615bc31a85da9b1b2c0459d4d898a020d541ac8b891a962e1a2d7cbfd044a2dfa0c8c571032218742d74d77976236345f14d659aca2e9a4c4c125131135961338bf69abb0cfc60345ed8c8a17b22fdc5dd0bf5)) (q (ReplayFast.packedGroup 6 0x302a0e4c5011856313413381b18722259a0cbc00b013213fc23b81970912302c6d281b0832f002c04d8501189a0f04111419597c612245f940f580a200b408e882b032d002e001850103ba002c5cf8d4b03b20cc2005c1dd0016000c0938d9900a20a240e483e5012215ac2b786550c6a162c2d585ff0c360aa40ec819501e603d415341958a020aa46a583e1051a065405180f704ce30a42298334851b2e3c1468c2e87c32f9c6e08b7b17ea0f845fb42a9970e2fb4613828d8146099c07b40f581e603d40518267170506565c18b89032a0aa2144c1dd0016000c0938d9900a2140414481c9050e0f9413380910ad619542c5828d1a96150c1f6cb8d07822e221eecc5307820f72146c1731831072614681c70392309c0ec8c2e851b049c5f38bed03b20a321f2c50107da372c61f8dd907c90fb627f847703b2122461f834f18790f762808d6c851314046138c2d1a960f0461442879b820f045fa41dd8006049c6cc805103ba0a1c1448ba7172a0f740e4809087d3114c61442a781462dea144c2a703ba0b8400181270a0212b425b8c2d17ce30bc1448b8307320e44614845307822aba144c003024e36641438051054e07746178be703920244280833f05120ab461243df812215a4329855300c10f760ee850106620cfc14482ad17390a9e0ee8da50662000c0938d99050e014414680910ad619542c582a704ce0f745c680a301e20f3c07b43dd84ce0b8428084ad096e0e6419b8519171e312c1c883c112cd0cde25b84ad05c20e6428084ff12e625ac1e0839117110cc6001812705d716b46e48ba68553114c19b42a79b4a000c0938d99050e01440ee828d012215bc31a861b17ee2e545f78b7b17ea0e4428c83c107dd0a360e38dd0851315a4329855300a200bc1818060850f07741708da505510776005850109fe11dc24481dd06a60d34111c33d188d077611184ff08f2107c001812700a2140418481dd050e0ba41738391053e0a9419f8b88850f366428084ff0bea17dc32286350ada15f404881c7172a2dec0518391067a034c5f7828705060f044b941dd80a2000c0938d9909fe11e420f822306122fd40e380910ae617ec02882e7054a0772111cb9b001613fc23b848908f611e420f8003024e36640288501061230b46158b8301460e4417485f10be617dc32986550c6a18042c5857d06ce033c1f880d5067a304c614829b078236dc08b41938aae1812005c00b17fa000c00585010326368c60781d918060d4c19e8c068327000c093800b17c62e5c13385010326300c6a58c0703b2303c22983de83b313fc6eb4195838e099c009801501ee0cc40cb41938006049c6cc800b17c6071c02880910ada19142fa85010612064c173829f054a35720c9c4ff083e10846ef400b8006049c6cc84ff001611e420f842b032a07040ec82230612064a111c003024e36640e08051012215ac32a858b173e30fc5f68b8704ce028c07b83c11b79076628081d9187e0d546e941d98a020d641a9833d1891064e0288192832b002c00184ff08f210ac20f81271b3201445c182a7184e30b4184839106b21504174400b8006049c6cc8051054e0bac0ca8003024e0a9c1ee800b06ae088a005c003024e0a9c0ca83dd1b32014404885690ca616c4005851917ea307c0b7828d177d002e00181271b320a9c02880910ade18d42ed81950512002c5bd826716ed002e00181271b320a9c02880910ade18d42ed8195051215a432985b10aa60f74283850500162f946e7816f005a06d40ec805d1682035c6ca8b648017000c0938d9904ce16b40c7800a87bb000c0938d9900a22fdc6298d6f012215a432985b117860a360d181d8832b000c09382a71b32014428083dd032a2e9c6b28b8f18a6028c6b780910ad615b432a86450b1617d407b83c11896352c19f8c43053e0ab41c882e5060630da0cac0510006049c15383dd1b3214040ca83e908a6088c048856d0c8a17d41f6828d174a2e846a5833f16ee2e7c14f82ad072220b417243ed8446146423481dd80a214046248d4b067e30fc14f82ad03b9088e280835d04450a3627f82670a0225cc00181271b320144048856b0ada15bc32a86450c6a162c2fa85db051a08841f6854381460f3c07843ed80062e145c443e99b32140425684ff096e2e546ce809116f62fd42b5856d0ade028c28c86550c8a18d42c5857b0c360f845f78dc11a960e441cc80d304fa25aa1f0c51901460f0407983d507d906566cc850109fe16b43428221032a36745bd8bf5014616a428c8391159e0f046e041958a02099c69a851907c206542d586550ad60244111c35b04450f966a58c48832b140c282819503aa12344c343e18a020f7e1de897087bb049c6cc82eb973630bc5f38c2d115a2e0c04880a30ad619542c585ff05d6114c1e080f3066b0f6c19a42eb915a02442b686450bea14046148d931a96088461383910b510aa62a48c4306a6312a153cddb03822f9a148cd99172a047c085422983c6066a111cd9f189107766c38c3483630f0460340278a0213fc5f38bef0a320f04565400588a625c2001c00300a22ddc5bc8b8d00e200146c4802716f606c45c781cd0846042c04c80931b1a2dfa0d8c00316ee2e340138b7b16f2066c6c4800500e2014427f847908ee107c041810b037e078c5bf410b9af2057a013c003171a) (q (ReplayFast.packedGroup 6 0x12b427f850308f211dc11f841f0316000c58a8dc716662c2c02a894302be028c112828a812312e425684ff08f2107c0488bd517de08fc0b28b88812313fc23b8479000a12e425685030a0a08fc04880a9051a00f40c5cd3d092902a620f81c9178a2fd45bd80550782028c11289430516058a048c005015202440ca40a98a0e14140dc84b9095a08fc001850116322f8c5e28bf516f60f0411280a90fa205f45a0409184ce00140e480710a0e140428281b90362062c0d280950fba19b43ef83c1065e2f6c048811f032106c600185011b8e15a4582419584ce140400185070a0a2c7460583c1015205f40da8bb10fba069c6bf8b4c8317141c28281b90a022d345ad83c10fba2d040be80a98a0e12e42568503046e0a742b24089873e0e6c0364027834235fa002c003000a2e6c5d08b0d172601d402a81cb004e0bac5d389891602066c0cf835717222cf40d0801b006602242af80971a7a2e8a044c003161a0d141a18b9d17460c840f1836e804f2e4c0e58055174201d427f833708f22e8c20f834b01122c040cf8b3d0232009a044cba1066e2e8c1a584ff08f2107c6e28b9300062c3425c84b5096e062c04b8b3d007a02a4044418b839601541484005800a0652054c10301fa01b40bd80a905da04b4012408989fe022423b4027812e042a002c00500062cb40bf8c1a800b12e4256823f0362009c17084b5000a062c580819f00460794111842f1a59088e001850109fe2c545858b371b8e2ccc112857283cb0b8425a84ad085e088a002c22904ce00140f2422997ee2f145bd82250af5079628088c5117a114c1ee41b1897212b427f847908ee107c0d88bd5047e2e240f2816582ca31220f2c22917dd059611280a30396015428084ff04ce047c45e88c702ca0f9c1f485a4836313fc23b8229036102260f18088836312e4256823f066e009c170833503ca1594143858b04ce06c20f2c4ff08ee04140f28088866b0fb419a82670362162c11283bc866b14045f98bc516920a1c1a1822511c906c628088c50a8a22f2013c027032b000c2b64027895a371425a8437097213fc0138bd5189636d419a4027897212b411f8dc5032a009c0d8819a866b08fc5c482251186248c493826704fe11945f788d7066a24921decba90ac9009e0138bf48447140c282848b07da088c1de858b044a150423e8bd8877b13fc1de892908d2118c497422397be08942808c5104460f741a188e4877b14044868923065a23aa0d8c1b10b1616320d8c4ad096a10dc28081b117be2f4c5ed83c1084224320d8c4b7095a0e6428083bd121a240c21181b1188516360f0856487db140427f83ed17162cec1a1895114920a14472455f8abe01fa1f4c61d0afe034a002c58b000a15941f4829b1845162e1e083ed044a2f6a2b6c56d164915f63a882810ec915ee28084ff17ea0a1c2b9c519122515b60bf8c128a8b0cb445b428d897212b411f80030a022c545858b251b8e15120cac26709fe0a34229898b0a320652146c4ad096a10dc6218c530782140413383e9051a25ba013cbf7096a12b45f684370ada009a2b8c48106c915be1b484948adb2fdc2148bc48ad7362c2a94569834a1f722b2c94311a115262178aca8a8b099c11288bc8a87140427f84810a322b422a0c50109fe2b44566846915910fbe24a847287d3140427f82670a3225ca1f2c091055215aa002c501187e2fd46298d4b04ce001462443e18a8a024219bc4ff10410cd60f2819a866317cc154c6550bfd0a9e02880910ad2194c2a98061000e042a146c42517bd0a266d8898284472fdc5808b5c83bb0c341b1419780e2065a0ecc38f0b5107260e081cb178d065e05182250b5106565ed8c53096a12b461f843708522602046c051060e0b9a041c501067d002e25a84ad09fe049c6e1400389fe002c04c809b00062e5c5d18da510420cc2001c00b013602640018501010636940ca8197011a07246168c4918a6099c00241c9811a06546d2850109fe07244b8897303b214641f441d989fe065428081c912e6000c00580990136020c0cb8c5103b2259c1f183f312d9076600181271b320654046800b0132026c0418197051a1634322857b171e028c6288c4300a214041c780cf0632016c4a441c98016026c041808d04ce30ac07a8c26811b000c00580990136020c0cb8195024e140427f8be717da2fd45fb8bf30a32023418c8a0505e60aac1878bea811b000c00580990136020c0cb812717ee2f9c5fa851916f6028c5f98bed032a0234028850109fe0e3c1f783190c322814322805b0af6033a0cbc4ff08ee0764601848918790656041800b013636940ca8c4701ea30e20cac083078230fc005809b189a03d618c808b87e60db2041c003024e140425684b705c20e64041808b032a065c133897112ce06c42298da501e906c66298391171d065e25b84ad05c20e642808c2d170630bc1c88da507d22aba0cac4b7095a0b841cc850109fe2f9c5bd8bf517ee0e4428c8ab08117020c00580990006049c0ca81b104ce369407a83c10116302a07acc4b1892146419b408b8006049c00581950362099c0cb80a30106022c6cc82a50782314c22980f502da2efa0d8cc2d078221720cbcda507d906565fa83c11bb9020e25b84ad05c20e64005809b0132000c093850109fe11dc0418195032e072424489d70362) (ReplayFast.packedGroup 6 0x4ae2a78650819b37546c280cc825304a409584c0810b021c13c80848a7b072c29e4137823604da0d6c1ad010d1916269851c8c87010403646418892111450b463f887e110c21d8a0e8bcf196432345c587f6104a24cc3d7148d0ba62f38d1e84670d3418385c505d108ae1158499046518f6014834300f918ee1e083328c73012c0634637814603c202ec05d0ac518d648b807a8c67027c0518c7a8c5b03a4036462b86b6108417340d193b20342314c1f704ee0862311cd510bc5187e0c7846519e918760a5821681930df414840c581920064062461b88ca147224ec2b305e90b7e29785148417082c24e841285ab0b5400e82de8c3310dc103461589e20e62306c4f10471181e1378153043d17fe29a85148bfb07b4140822e855f12ec1908289009e0abc16b45f583ee086a2f8c5d31aa21faa2f7c64909ed17ae20384050049179e41e82948bcb1a2c1eb86908bbb054c10b426d83de09b22edc64b09ed003602a85f91b5a35f429e800d015117661558de68baf0a9418485cb85ce17162b580608b6f0df414545b18092021a2d7c02d00c116b615b82b5098116ae03981c715fd16a613b82168b4b12bc111457b8af605822d0c1f7042d167618e806c8b3313a42cbc52b05c1164e014830d068e017c2c8c91700f91636244836e84cf099c078458b8186032405282168b130a84172458581520054173457b9b560ba22bac1ef04d115ce1a3807c8adb01346f545698722034a2b2c01f02b1157e01e8d3a8a93155c03041b7898e130c13241b3836e144c0d9405d8aae01722a3c54f0785151615582da8a8711cc14a454185620abc260452589d20baa11ec5bf0b750256025823c8067025401981a90a4908f610980c6846b08d4259823c8a7f058c29dcdab05cd14960378d9a8217015408543e180aa0f820eec09b03b9065e0e581968a4701bc495408d869a0232030c05100c10176028805c80c70144031405f80a2017a078c07101e1057602a815c80ff01bc03f40f380e203ca07bc07101ed0b9e02b82e680f701bc03d42e580ae0b92174c05705d1058602a816082c701540b140d380a6034a067c053019d034602980d0866701d4199407d80de01f2290c64d0c81140e326861489fb19342e544b78c9a1612256c6450c5112963228598894319142ba44918ca636ca19bc653066d120632985fc8243179c09044738bce1792229c5e70bad10de2f385c4883b187c306441b8c7618ca20cc63b0c450ef632d83bc882f177431c44158bba18b21f7c5dd0c0d0fb62ee85ee87d3187431b43dd8c3a18aa1abc65506ad0f1e32a85ea878b19542cb43c38c8612821dec63d094104862c98120802f151c00b43578a7e005a19bc53b002d033602980cc866b0124042432f89fe148a196c4c31a9d0c8626284168437131c10d421d898e0872175c4ff0a410b8627f8524852314041e2428d8a020f1a145c50107850a262628414850f131420e4229898a106210cc4c70431087e263821e842f131c10b4223898613f20f2c2b305e507260218d388007000c59241b98a5614520d8c03d0109065607e8de283230fcc08b418b86320dca0afc6530b11024601082dc8017000c5904005800600140058b0d02ee2e62005c0050006002c00281270a0e1414048818b02be05dc0b881b51836099c2808bfb183e0f043ee81a31769057e0c582670122001409380030322057c0b78b2082bf000c58e85070a02141458881b502bd06460018d32831700140938003163205dc5f24091800a05d4048416580460b72048c00302e62c82005cb2502ee304a002c00b174201d40028b9b174a02445d3851902ca2e645d38b9700062c3425284b509fe140c28280e702fa06445c8848d082e2e7423f841115e105965d3851917422e5c2d684ff0a0614142488ba30a8612041968a6a81232e6c0488b9917262e5c5d28d6b00062c340e480e702fa2e440b28095167a00f4036831b1b89059608d818a81232e946b58b9b172601540e48b9700062c3427f85030a0a2e8c04e8b9902fa2e4424a811b0216107c239400b800a0244614800b02c9062e02a84ff1bc2042a005cbcf00e230b41aa83c11826000c59284a5096a1414073817d03160644612841b032a002c0cf831b003601b20cacbb717fa141c280850517ce06d40d18411102506460218d2a83172ff40018b2502fa2edc08d81bf00aa13fc281850518560274085841f07dd059661683c1185e2ff425a84ad0a061414246842f08fe1502048c091000a05946258c490a32312c6038bd5096a12b427f85030a0a06520b2c18b012200140d8816503222f6c25a84ad09fe140c282848d085e11fc21185b7051209fc57c4191896a12b42818505032106c625c84ad18a60f0411f85648317024400284b5095a13fc281850503162f546038c4b189214640cac48d085e11fc2118af88317140c0028507053a024425a84ad0a0a062c0ca8bdb032312342178190832b062c0b284b5095a13fc281850504921234217847f0846250414441918a0213fc1e085190a822b3c2318aca8317000c2528501096a12b42818505166e2f7c629817d07820924246842f082e062c1128b8e831724344888439121505966078c0b078214646078bc70a0212d425684ff084615220afc1a30fb902a602a815e812314140028091033e046400d81c90972)))) (q (q (ReplayFast.packedGroup 6 0x188e311820897bf07a40c14bdb87a628aa5ecc25b06592f5647c8713019629ba5e9c5ad05f52f3e22f8514808b01140634bc79a4e13da2eec25b0bb92f160a9822882af03040ab821c97870c8c0c24a8f88ca2862546c2d30451295652a8a8e94a30f5c528488191020f5c449488987a20f4c438487791120f5c43b4a5394a60f441e98a3294a72a341eb8a52977f0f4c5174ba589da2e925dbc16708652ed6127823a9763100c1144bad89de2e925d4c459118d2e9e22c8286974b0bbc2194101810e04025d1c01b00460b5a51fc043030528a651f8a2893e3276c1e989f0974305541434b9f83da13441164b9d8996134426689269737112c22088a8973311dc2164b9787a621fa5cac15504512e4e156833a95d3132c6b34a15942a0cea416c4ef02d2100c217451d905a147250ec2f30865283650e84450896283250ecae9089228725c8c2811b2d2e3e0578a0e971b1d341ed888085b3013416c4b8b880e051419047bb97161e641e987ba97170f6c1ea8a52942b116450a4a79879a1e2a3d0c8e3079a23d21e4ca7907920f3c3d04a7994f20f543cf4b89879a266a5c3ca83079a28d25c2ca7b079a28aa5c1c3cd146528a65c183cd079228a25c1ca2707a629e25bfc887079a21c23d9c3d90f652dee1e583d714811ece1e583d10f651fe61e587f890eb0f2c43a42db809e0b6a524c3cb07ae29225bcc46909a6146a2f7c1ed08d617ba43ac3d710e928fe1e583d707a228fa52ac3d714a91b3e05886ce96ef0f6c3fa4b7590e20f6c3a14b6587ae1e625aec3d10ff52d6e1eb879496a70f5c1ec8740969b0f5c41a4b4987ae21e25a2c3d710f52d061eb8882967b228c21e88a89677079c14e4b37905a2862580c40309de2c02599c0b30d3d2cb609986838d06347a4e0c1ed1b9918861e889c0841b13dc32486210b7a17141c5820c964b14bc590c4e504a2088a58ec3db14552c661eb8790962b074424746c783da081a15cc2b90d8d0ffe1ff846908a92c461b4848a8f1f1e3c588878b07a61e82588c3d507b628a23c7c3d707a20f643c74b0d8f560f6c5194b0b93360f6c3b94b05945e0f6c3d34b0182d210ca57dc1e315f5283e1408a0e95ff078c24a45438a86198a57dc14f03691a0e0f6868295cb1fac10481ed118110d621a84f6943f11142238a1e959f174c2edc4cb0bb52b36124823485d309f417449718a4e25c2564c28105d12abe010801d018d29ae26185310a29273e4e784f69433135c140851c942f05a4218464f8c9e15d250ac2bb055a0a22507c54b1ab127664ec8aa28357061c0d581849417138421649d988ce2a6a4ebc46508d22a72359c0b501661aca4dfc46508d2229a21ac4350c9126f605a80b30d390b7e26182de88c7118c55045e78bce13da469c8d31a3d262e6928d1e930f32bc65b8519196926062218ad292e7053c14347898f1211143c3497189be0b822a4c09b0a91206604d88188a7b015429e4233813608ca48cc0551231234618488d08c8310ec3204573812e15ca2b7c5350add164e04b85928a4700a429146078502357a136c2530c0d011e023815880e701c4039826c92df19d41eb867692db09841964967897a10ca3c6c3cb0f19255e222843f12f11e361ec83d70f19254626c84cf09aa2bea4a4c94907960f5c38049498e220f3c3514943888e11042258ae49283250450d8463144125062338465142924e621c8447088a286231fca110c7e282a497c03b06161044165425d8a5e097411148db84f214d446d492b824605aa3f3c4290fcd12a625484a3073124a6148833e8aa3154428d45ff8b3e02a2042c36f010a17fa09bc391019d00ce0d4811b037e00cc494828f0ac612946df813702ba080c1108264925306a403d4917861e245a491c30f18612466039811f06ad234618288d0922f0c4468a47d588b21f52487c6090719243608d815c9207063c68e48db88b61452469c6490b7a3562468c30118dd231e2018320886b16f41064431886a12bc21843e586063412068c22503960342199c075054a0f9419948c5854a0cca45fc8ad18c5172e00a80070b9522f622c8288916700bc02f82cb078e1552456c307061a3402126c4e5049a14ca42ec45d0a2920f66f481da905b0a4c2398662905716f4104482984c60cb2410c40308650cb626f832c903315642fb830705ca002402f45c78b8e0a52409c11b0fcf0734054454986c6152430247df807a01b23a3c0a101f603ca069c0a301a5198602986608d8f0aec2604493809a0b72247c48f0a16124a32bc3d712ad106624d80c90831183e159833a8c170aec19d449b89360f341e58a30893729fc1eb8a448833133c53a83d71475104e20984190d5202cc3d14419815e02d438944138d8e1d1c058888a84170b14105838d0936127c20986570411082e305860f083210dc105437d89e20e8c1be47dd89d614b21bec37d051612741cc47d588060a223b2c2d105a60092048c01901211d4614082948d233174670830319c5189627085328c331864312468b8296087a342c46919850cbe273832e8cfb06a464b45338a66088a30fc2850c3d19b622c85148cb716f43f546598166359a32bc4190b81195623683e90cc1194e32485bd1239193626e8d568a5b14b417045d5883617522ebc3530bad153e268854e8c97354c32f412b825608ba2a7c22f09ee) (ReplayFast.packedGroup 6 0x1f6a293c099107a01821bdc209100a098c3fb86b7048e1f142678527086904c612387c5041220143fa82630fee04c43fe8459050e04bc3fc8d208263079c12387c50412201440086b704c61fdc21d87ff1a4219242de81310f9e09240b485fd030104c610488050876091c3e2898b026a04c420782630fee032c12387c503da082440284cf0ce219bc690854f0c8e16fc11881cb0152167c2f7837906f60d5a4c5c2470f8a082434188049003200408487e29003082440287f5048e1f1440087cf0d0604bc4c58ba70ff9262e13187f7041220141d387fb1a4220043e786471a462e44403843b065e1ffa400c2470f8a098c3fb8209100a1fd40358d210c9216f412788010ffa10ec3ff8169030a17f609785fc9003093c61f88bc8feb0824402854d8fea0afc13187f7048e1f142a686b707a20e9c3fd454d86ee02cc1c6854d1a410596027816502b11fe632485bd0bfb24743ed426384c6091c3e28209100a1fbc225880308921ff422187ff065e201c26585dd975204bc3ea89c1080e1f3a28dc34b06c9098e1cd851a8413177412387c504c6094413086b70f9e1f8c0f68209100e0a045f1852781661fd2104c2090fee138c29342098bba091c3e287f504c6094435b87cf016613741048971100d149e29382e0841307b413182610d6e1f8c06582090bf917763fa87f90446138c3fb84e10ffe13943e784c9095e091c3e2837707a21fec1d483a50d6e1fbc06580b3088210f417188030ffa0e5422c82890c260afc48742478bba201412387f98a62146e3fd83ab87a21fd2123c5dd100a16943fe825b065a201c12387cf0446138427187ff0fee10f43f783a507561fec35b87f507c6032c1bb851b08d220022d2c25b02a61fe410b85130a1a169419047f9896612f4111850b064117763fc82470bba1ff422284491006262c3f74d01850223624c5c98b0fc62d7613782530c31262e3e78b5d1316139c403828109da1fdc6808b910ff60da468f848f0ca20744239829696bb1f3c2688b5d1a3e191c69185bf1a0210bc0ad87e70fb53406230846f1432201a5aec7cf0fea0fdc68f86491a021fdc1cd8b5c9a0313441bb846b03e21f6a2eec2470f9e131c0a9840304522ea419082bf10061414289844b0fde0b4c1688c230fea08740558d1f0c9218241c6837506ee130427687f6848f34ac402824709ca088c2868d01100607dc2ee87fd087234943ff4d2b9a4e1fe63fc87fe9a4f090c0fb84ef1a4b05a411b4d1582a6100c10b8513064134061238d6299fb102417884328ff310ec21f87fd1006054c22c83210fea1fe467ac4bb0c160a2a120c26f02a609042d04cef809e30da11ec4d70479192e26b864b1abd15c604e857087bf01441ef4ccf86a60a941724cb78132018265ac1ef15d114ee1ad811b0a75325e27a83b0903307b4624426b83de09aa1dec1ef07791f9e0f8827d045904a6094819e8f670d3440c40bd84ee02f20abc27702ad0f263d983c8828f11740a34033812600ca068c05501a114ee214853b0fcd31be186802f00bd318e0f1814b0311314e01f806c8c3b09d430e4c5185122e2c3b248ed91fa0f5c4764c4d809a0b5a625c1ef189302bc6b346238c4630b25cac1ff03fa100c5fd8765172a2f1a623c50d0929310e11c816f047d2e265c4899f933e0f5c4d54405850e0c8420282d6987f12f4257823887330bd41cc4a15820e2852368c27f0da1101e22c88c7080605a420381551bd5285650a8a2893e327c41e883d713c1101e2778432828f101c0a38320987b01340634abb88f2122a4a8c95115752e261e58b88800b0cf40024c3983460a4a2bac1a30ae92fde22c83208cfb33bc33e8cce94ab2fdc52a4a1588b20abc50a828a8f970a0413f87ca908309f44204c078862301c0f24573806a15ca61bc2ad0049152e04f80ce8107020c00242078a96081a61ac5d108d60efc1354c2f89ae17f2616c27f052930ae1c2833b051508f6363823d0bf904ae265812b1ac1193e0c7864e916b09fc45a4c29864212f42028407043a309e05d8024984707e40fd8024978f07f40ff802491b3132c5e3455189961542278c8d908d2235a1c0c4f1070207fc26040bd817a087a45dc27f050222ea373c27d0dcd307e49a82851199306e27e865e814b029405384c08c9f247413f864e98330a1467e4c13850220d2607c38505212aee2668aba908720cc142884298170e0c19d4c0789da10ba55ec4cb099e2af2601c43b088a229a5fec2ab05ed11561fd8454976f061c321818095ef10f457b48e587960f5c47248f794fe0f34518488f858e23da43ec87d07ae223a5c3c87516fd29b64178133115d147626b82810a39290e52183d714f928de53683d7146d29265248b8697072924541451b89aa0e4c28d451d88ca075428e4a81850227ae2a18a18893312641e58b828933126454048f7858a27aa473c8f707ae239a59dc3d107a6238a205c40b176d185e099820c8727185c1c945e78996179a30cc5371675176e6cb85db0cbd171630c85c497f713bc0b4840905da10ca5fbc3d107a628d25dac4f117692fb65f68a8497eb0f445ed4bf38ace0d8a2f7c4d10bdd2fbe16382c513d1082611e820897db0f5c5254b378502119459b420b8166082a5f5c1ed016608222b2c04b0ac92f9e13086249073135426b883897cb0fec22b4be3852a)) (q (ReplayFast.packedGroup 6 0x111422586330c7e28045558909157e0bbc0b488208c7f13242cb463395822ab41cd8a028bfb17f405880b30e9517f63d480af112117e62d3879f015e221a2d3c0b101661d12285c50b0a260a722cec4b1097e08e22c2c45b06dd04ae14281f1019604aa2bfc18f0fb515ee6b082810ca2236423984610a7b2c54149449d83da08243248d2088db12f42578236882f11740a788c687c31b3c3738281050a1b721efc03f0b390a9e31f86411272288a0ecc049186d00be017830d1275065e0168d6a831706fc1a68305084a0d9c3028dad1b7e16120aecd410ab2018a069ccb7000e0572008c22502b9003620b8011001a0c446464011801a3234008834f191d03461f783628023003464680d10022062c63f80d318aa31ec642807103960a9a068c09b082d004620f80111912065c62a831d002232240c58c7f05ea0be424e801d071e322c036807501aa31e40688c84832f107c0088c8903b20f7c17a849d0556322c6438075032d07660c581d918fd0f7e0088c89062a321c01785f907bd065e01783de8023004463c416185fe1622008c00d191a0d340c58c7f01a6315463d8c8f190a026c1c88196801b105c0c58c7f08da003463c8c8f190a004464480991902058464883190b190046112842506120e442fe80150af50036236818b18fe00446448425061200340ecc1cb190900460c58c7f08da183c64580750632321429e8dbf18f2072c11283e102ba107c00881d905f111b6647835906aa32243078c8a831715fc62a8c7b191e32140b080711922320c0b9816f190231f404c81c1005a062c646846d07be0d641aa8c89191610ac18c849c88db0c3c1848c87191210ac697418b8622062a20bc57f18a90fa6188809b03170d3c1ef416187d2058463f81cd084631e463d8633191e32140388519044a058c1f085a30b4e026c6a08417191a15a423683f3191211ec0c5416182c231e21f4c35d191d05860b083e90bf301c463d43e998aa32140e78c8302e605bc6408c7d191e026423f802d06ba146433083df07d20c24187831108da32246438c8d083e34ba2bfc0d302c305dc64140d398fe05840698c8882c3058463c451b8906146a0b0cc7f084a072464383010542323c1ac82e70bf235f42fb8d4102c20894642416182c200442b440d3990a072c63c8c7b044a034c2bf8d7d121a24aa069c0d3071e0c743168d6d803a0bca6b5cd8300c124ae4958c7c9aaf360c0b14d35805a24ee04d806086cf02742418366925705f464147ed88b6078c69a47e18d460f2c35347d9935a09fc4af45dd8bba261413e89268faf24844e6827d12fd1f363e688d5050a24f23e6c28104fe23023e5c5dd0502355a378c6f10f9a1f6414287ec8de31f2c3eb827d0fc11b9e36786e70de11b6e49581888d9f1b3c36d4735850a24ea35ac6b30e391a5e34b86b50e6e02cc39a46b5815e02c43e346978d721a5c05a86b49acb14a42744d5d885611e42948d5d08560bec011816b08f2357e27582e09abb10ac6ae852908f1357621584e908f1349606b8b809883013c16e4bdd80921314692451b8682146a5e8cbd1084610946204bd197ba10845e8474f81ca2c7a2b3c56706c91b4e18283111651004e00982e48da31aac3d280b30e911b3e36886d28d671acc367874e916b0a0445a49b99202259413e89b692d725ac483827d1371355e13f88c29aa70f641ed8a2c9a9f05a40c345f5848a17d26a2cd1f1aaa3472580c2ef160132a60d381a5195132be0f1848c8ad700a42b5854c8c47035c65741ef83de188a48bc309122d34f625e82289a7705dc21949678966259a69cc4150b4d0806011802104010b7e22d82de9a6f34dc1e783cb0ecd34de3b483d912b906e627f81b89a6b09d40a581b48e1f0ca422a46bb8986131c457870f154d1a6635d86d7016a1a62699c1150759300e284850f0929227e601889f087e2282696c09b01323022695c3db0df9349615682dc98df046c0df80a897c70b546184bdb813631ba3d5c7b507961eaa5c8c4c505a92706021854493170b54593493f93e611144fc4919898a130c415483d887e1c9a3a6c7ab01661d32415ca97154e10e454f480787a628b2401cbdb15091fee26287fb100310fc2228a908ff713143fcca9508762a72387c0b30e611b1636286a5016a1c3a3fbc4ef047d1fd627a83b48fc7053c22e832089d313a4170448b88b2122a28fc5010a290e4e26a83930a3d1f6e14281f104d119c605382908cdf090c2d045ff99f2109466f45fd884a072c29f45dd93a624fc14288d68a9b024c0304503849205a40c043ab89fa140c117849f0729033e05180ce86f7028c079431386263792152c2a506a60b9a123c02900bd07160e282468533010c69b400f807e031a006c00d05ce003c00a810a84c733d41458b930451015602980550461091e48c85fe841302cc4154131841220140988803088a112c21f87fd0fde1ffc2018263045204bc12387cf02d213bc5ca823b049e0dea123c209100a04c440184450ffa10fc3ff8263080608a409782470d061f12131c209100a04c4401844b0a9a1fba098c209100a098c3fb84cf048e1f1409887ef0892110c3fe85dd0ffd04c6104880504c61fdc09887e31a42194423983ab03a20a621d5c3ab0ff60da40988209100a1f8c2b7848f08b211843fe843b0ffe11bc40388d904fe) (q (ReplayFast.packedGroup 6 0x1c0a2a8c46d022615444d6855114220a4c4af4a119532154623685510226284450fc3d713412846693816909de1b8c1498d610c92212c1048a0d83d608fa149c27f05251b8e1eb8a5e8aa311b4089844b08da15444ca83a70dd915462a8872b052609fc3714551889611b41d3875288db2fd45f643e389de0f8c2a8846108d9092e1258972940f13d41e98d46940b0f4454849cf899e2fec0b489cf03a2060c0348bc70fed05366a78185029a07a2149cd610ca211cc46c847f052527ee0fb823a93c305a45d6497382d208d2122c151048924fe1f185509263232454847b787b21eda464c3d90f7922d61e889f8912711144f483d7127d218e1eb88628eab224c4b9469b87b21d522eac69b11921a6c2ea89308d371a6c13e88b511c11e1612f8a008eff1dfc1ed83d513c11dfe3c283d30efd0cc61e0833093c7278c4f9c9f306860d0464d49f39a060d1c64e49e3993e342c1a28d04837b06f466d49db93d20f4c504485390a6281a4ddc06d030916b6021806c840308042d645418a820b724c9c6bf166525ce3c083db13b51afe05a80b10d7d1bce16386f289bf137c2cb494f8522302c146489387b2224a3c1c3d90f051a7e1ec869e8ea727c44a789db020e1d4a4a7c3d907ae041c3bf490789ce14b244cc9f307ae278a0f0c25303c2052c44c48cf88b6233a44cc68b01be0622449c3d70efd1fce4708b2d0fe5223e1eb89e890cf27ec4478a1090a70f4c4f248498182309a417c5351621209625982228fc302cc6b447d784fa30e468e47b583da17123d5c27908ba29aa3bbc9450892254a3b9ca0d15d6287c57e476f90ce222c16088788ed3068c6494633899e18ca260c45b0add0e1628084c107070e141c180248ec70f6c51846238c46317a345c2750d15146e04e830b0a351246038849084e3279451682c514ad09ae138826b0edd1d4e1ed83d70f011d163a28b0c8d9717f435780b50d951d361ed8a348e8b0f645b246bd9952003235ac825105e10e440e4331918a0cc46674629848618a2359c4b3097a10ba353c4eb0b2d16660f182790a26053c2cc89728d3722d44a743c9866e165409d40ef81de032413c83c88cb70f4c3c945f9829e078c5d38599828e0cd4502457d8d661ad43d680af112913a632d85e08777264c22489ba81df0e7c077427184d615f20a6c141029a0092135c7630efa0a143a941ef83de1a6c35e41ef815e02c442340ef819209e413a839d04e213a407786a70f561f8469b84cb09ee19242de87eb04d61f5c1dd85f881df13a4138839d04ea032413c80ef03de16641e588488b330f3c4a1889883df224c4a1884681df03bc05781ef1a6d03be2cc86b1016a1a6c13580ef0e2116661ec871b196a1b82274c0c909d20f642cc83cf150513a6064827904ea13a4353c74507961d0a274c275073a09e406484e90b4f29e43cf44e987e20f2c3da86a70ed20bac2d38d6884e30e74064827904e21d343b9850d07b213a44db474d84e209d413c874d0ee71ddc1e587728e9b0f643758857126a241c4da46cd8f5a0f5c3cd46b18d621d3405880af11251ac638d86b1016a1b32418c28104fe20c2420c84110a52afe4b1843f12c11d8e13f827d0ec52ac644d83d50e9109ae567826a8d372ac43b380b30d352ac605a80af0dc1071e0e581c719b5241e2658c4a8faf09fc2f347cd8f9a1f5a135c27f04d504a625984b9097e04a2319c4d10996241a2b8c1530c6500460e5801081330264032435186a215c2462c353118924661888d3482c30d340b0466189da19821efc0e307bd1fee3fd8918848f024c123454d80521532556c4ed19f9254627a895095570c9406f4a8d84ee30a20ffc1ff04752546265895094b7117457d46db8db6061a32ac3191a960acc06482f286b707341ad45198a32195245fc8bf1a0d288e13e885c8cdb13143364a1789c2231c0b78820927309e416f485d83e2193229fc4c510b9101e20387d4885324e4690435b86b610a429f4a05833e06ca501c3b106d20eca500c2710c31071612782430189047e08f81c493330d341b249439ac224e632884731859194e3298d6088db11b4217492b9996334c1128cb892270c8c16a490d94b60f5c54a448797de27e41618a30890b121c2428514917b12f40ff81fd0eca22f2484c0af01661dca467c52f195d01de03b81a50cf916b62d682f2910f006c00f80c290cf219c3edc863058e2192368c6d10fb602c405a86c88fb71c54057888c8dcf11945f2463b89ce0b822eac27d050a26621aac3550c75115e22b85d504d1020e2638c2301061302206c8bb119d0a9e1538943081a11242218ae2881b250c577840d12862bda05ec25901791b762f582288c8331445c585eb0eca2e82319cd3d1ab513262018a8c848b07dc12280bf04350bae51486410c66132429582ea8c8318cc26584cd1596134448984cf15621904367c2ef142d19062658641158e1124502466188120bc421645a18642144c2d046418996134448984cd105a2b2a319c4cf099a134426584c90c662b0c5588913159619043308ba90faa013c0b48cfd178e310a330c4cb158e132c2678ab108920e6c502464189962b442668acb09a2244c0b484cb099a2b2c2678ab1099211142258ac7140a0bbc410463f84ea052c3374633899e1334319841908de2b042cc8aac8c67133c26684d10992) (ReplayFast.packedGroup 6 0x11c44488aa91546275c121863f101e066c4b1818f19e1053603581fd0a160ee411d814d08860f641cd886b0f0e090c0fb81530b51053654e88a7048607dc0a985a902990ee61dc844b087e142c03581fd04760ef41cd89f4877b01ac0fe823b07ae0e6c4f243b98a1601ac1de81fd0476167422184cd09ee1924323862f1a4618545548aa307fe2de419483b90a6d18561eb839b13d1173638c85b787ae1c222ceca9d15f21cb405984cb1ad2260a29bc5b714fd142e0fe806b0476101c277c43f097714dc285440783fa0bae17583d114a10ef61d1839f03fa01ac11d83bd087e112c42943bd846a110c4ed423b88ee20b2012c155028a0092114c639187a08a211ac3bd153907f6035845903fa08d42b78369117a08ec190c535157508ee2778ba902d205e411d42878eaa110c6a9423580d607f42038459050e14d42e6816d02f208d2143c06b08b207f42038535157601ac22c828709ea101c19082af1a5e185461f824f076507f603581fd08b20e163208021185628a214ec385145107f60358a150efe07fc0358a1508860a7425d406b80d6167429a8d5f03f915d66b0865108e619242e8827f0ca615d442741fd83fa041c2ce41fd83fa1c864ab8237963a1e8a0fec1fd087608dc3908aa10e470f5c53347218e420f5c4a189548e43250c4b0423783fa10ec11b89af07ae268a38fc3d90e1f0f5c3c946cf9aa61e92355c3d90d551ab654886a987ae295a352c9c50886265234ec3d713c916762ce8bed0b3a07f421d850a8cb711244c0459d97ea07f421d85368a7b21ec1eb888c8a6f0f44403450b949a0f5c54344bb8f720f64543429d87aa196a11bc109053a01ac12481e7046e2b342ce8d5d0c2a13d450143bb940a2b4a14ec24905390cee0118198853b01ac0f385370a16123211bc537053a144c62341fd89de01ac0b481fd155a0cec12481e70302353c0208bc7046d0cee035832f0a7a07f425d8169155a0cec1dd83cb0aa3264422489ac86770cec2db453d8a7a05a4367453d83fa12ec0b48aad08c214f446c827f0eee0f5c3ec8449128d14f619d85b7149107fe0ff87f48a07013c51f44bb83fa278425d82ef0c2910d64228449109507f60fe81ff07c713d41d941fd83fa349c28183d396a62dd2102cb41112907f6102806b065e07f41e9841b074e140c29e84cb07c626b43f286eb0266242421a43e387b21de43ba83e30d3914f64db83d90ef9140e08383d2898311cc29e441b83c61302102c503099605a41e983a7020e081420d820d0aa21e7220dc41b0fba15443d7441b8e3e1a9405a8732840b0f4c1d381690a06041c2658205041a15444a18766841b34ac35142059ac219240b4820508360822102c3d906ee358432484cb0d5a1aa41fd873308d6081410646fb94ee0f5c51e450380d60cbc0b48a2d052229220fec24903ce28042818d4f008209240b484ef13f607f40ac46ef90de112445246cf8d661fda357c9fd08922a622e0c72b08921bea2a8cc49083707ac3fb41fd83fa08da1e9cc9703ff093c4b9406b89ea01ac0ff82a7073615440ff843b088a2b6c27a83d314d10ef61e88ada83ff01ac2a8844903fe0e6c3a9424b87b21aba0ffc551088a11240ff8a090aa2112422288b483ff349c2a8844504961544222816900d60bbc4b38bb50d9e11840ff82eb95160f4c51841ff8aa2111403583bd03fe02cc17583d112ed0bae3f583cb0b820f44175841b15ba1c3c2db41ff888a07fa1dec4450fba07fe1e8872280d713d40358551088a10ec54e83d71a8d05361ec87c080d701ac0ff816909de15442228a11029901ae2a8844500d610642248203077a27fc1d387be877b07fc2a8844508320ef4057844507c635a44b143bd877a154422281ff07b21c620ffc16909de01ac2a8844503fe092439086ef022627ec3a5472182261ec2377c72103fe1544222806b02261bba390c1ff00d6154422484f5074e1e24089806a83ff01ac2a88445089207fc4ff83a7088a1c846938897083229d43eec0b30e6713dc21a8d670c92104424f890e83ff0ef40ff46ef8d5e0f8c3d441ff83fe154469384450dcb2244207c3d710fd07fe0358551088a07fc37789b307c70ddc05984cf1a42192430483e283ff11140ff8963128628d455441ff9a42192430485bd0c8e133c222837703fe0f8c05986e487c71ccc21a43bd80d60e9c2a88449112507fe48e840f077901ae2a8843b088a01ac5038ada80d71544224806b0ea505361ec889080d7154403581ff029a111412484ef02d227ec26587bf07c6227454587230fc225da3dfca75112e1c843f08968829b07fc0358d270aa211143df8551088a0532399c411071905360a6894312c507fe0358551088a349c0ff87dd157a22c4399898d0fc22aa2125cb97113907fe2a884451a4e053453a88911366348432489630b7a247409789ce829b05341e8889c829b0f4455989770e46133c3f0406b849613bc0b4824f03fe2fec035814c8f7f26cc1e889c28aa328342a887bf07b22a52506c43f141a15443de84f507b6351a506ca0d08da28d62778596941b112c5068752945b13bc25f823e941b05a4277855108da0e9c69389571116104c54c8a0d15d128460fb82430475255e1ec8b188aa311b4353855108da243421f8ae7022610fc4e2829312ad154648684ef08da165c2a8470387ae))))) (q (q (q (ReplayFast.packedGroup 6 0x16fc6a640ef817e1f540128ba901de2e4c0a9812f02121e843418b7e82132ea422c8b8b0faa013c1c1828a81df02fc3ea8a1508b22e4c157828b0f1902fe3a984490896243419780bf004a03bc3a9844908962bc455b8a95123e0424281891f07a22b5c0f088a1093a04543934109804a03bc05f86330ea6112c2248af109ee19242e8824481df0a74088845b017e0094077810911f21abc537855103c60a0468085db08c204a45424109853a1b8c05f8111053a03bc277842881df03bc1218109004a23e40f0838081df1e140f080ee84870f4408681050f6d044614e8899017e0f8c05f829d04860a4c27a829902220eb214cc40707120ef2149c02511f20f4448a811105a5090e5ae80bf09ea0ecc14e8299004a0a4c1218407939a2bb440f897f06fb063c6a24243804a02fc319829909ee191c2df86490ba20a7414987cd048623642f383bd06ee0f5c23083e7080e0df443e4407973e17bc0ad83f7085e301c258828b14810e261ec876b12861de2149c29312410a6605f84f502120eca093c40711f103be0128ab90d5e1bbc2e0849d124102fe3a9844b089202fc54a83cb01922b1205fc0bf0a5211bc29240bf87120a6407780bf091a052c14e8a1308962bc422d8126891b1d4c14e838905320094225848d123e052c68f86470b7e009448f84cb12fa07c414288d9045a11840ad86b31a920ba44e4448d817e0e2414c80ef08b6052c093c1e30fda06ec3ef8127030504a629a848c817f0a6407783890252052c12c821f042e02fc61184770cc104a614c80ef0712131c0a582590fda04a410b4389871213ac35786ef0b8214b4012823b124114b6012844911c208ee268823a89d70e2414e84eb0a5a0e062658713111620643d18105070114b627584ef09ea04341da44eb804a132c41d86d911f21f84460438989d61abc37786e3004a112451088e107f6134439983890bdd140e56489c889d70a742758ac9053a042450f89ac89d7009447c8429804a101e1eb88e88533009414c8429053a284c2258af1103e2bb4490897f031e2d74203442985320a742148b5d004a13ac1de84ef89de0ba450f44ef959224f2275c8d5086b250c4604429804a13d43a9844b0ee6247c40d897d1a3e35542bf44079a8a27321dec7530892257c174855087732b243104317952a0f4456b429985321abc37786e3004a11243f942d387b21d7214ec4490ea50a663a9829d083e00942248317053220ec5648858853300941c782d3099607b46b38d610c8e16fc32485bd004a1f3446c829901660e065648550862f11240128d610c92174418b887d10760df63e4857f08690c5e01282d303da132c6b3810508250b4e6b086490b7a1b6447c80b315c90a763a9838f0487112406a841f004a358432486470b7a16fc08487cd11b20a4c14c824308690a663418b9f03da2b94409854f0b4635042a542939182235441d85750fa509162258449004a13d43b9891f103615fc4be424385d2216211dc1ed0cb105364c18443129900960a686a7004907fe13c853e80d7166452d4025804a13d403583b0828b1fc4221880c80d70534353806b029a051412781ff048613ac45e823883ff13d401283ac828b0534353814d00d608ec0a28155080613ac26281ff172a0a7211dc14d00d613ac0b48821082e0cbc0128bb104760c5c2968bde84830294061423b880620841558a1c804b00941cd82410476090e27782ea848335940a6423b804a2c040354025829a1a9c01284f5076a0df4514402580d613140a684ff08060e0419784eb02d2105c556802517620b5c29681e90a0507f61ed8a62829b101c0a681fd00d6091421f82930476090c0fb82411a2a26bc55f8aa1085229c211dc23b11190a4e03582930486054c2d08cf50c290a4e2038245087e0ee4455829910b60a4c4264299848a10fc20383b907a2226c1ec81130e91091620381fd00d60914448824303ee34541de424583fa091406a806b0bea090c12081530c7e14dc2898d3103d20a640c44245880e07f403583b9048a0b4c21f888d0ca61c52169c8910ca61c62122c3b900d6101c122843f05a61b2412181f702a616a435542d380d6194c20383b9048a10fc5a2424583fa173403581fd080e0ee432b84430df209140fe806b080e0b4c207824f02a617aa122c06b048a17d620381fd081d09160a982450bea02e436e46f990d6194c37c4657914e1cb4329c24302a609142f5c5f50b4202e42f544078ca6101c21f814d03fa0ee44a8865715362a845388465127e2a1c55f843f18960a4c3d28113135d195e4a887e107ae2552329c653080e10fc1dc8aa1153611940a6843f0e2a112c4fa8a71127e0e9c5434653880e10fc1dc86530cae0f5c1d387048e130f5c51c4657880e0ee42774653887e112c34e450b87b21ec2203c50b03fa0ee42388407040605345548aa313ae29d449f8a8b11b2194c4d9827f12c5194e06a8249022603142fe89868a17101c0a681fd157a1f8432b440783fa0ee4203850b153a1c6422183a713f1167628986408a17142c0fe859d07ae0e9c384459d888607f4447450b83fa0f5c53142738a7209ca1dcc1fd047601aa0a6c06b03fa08ec28583b9029a0e6c2ce4615848607dc0a985a90f191676225843f00d6286c4348241132e0a4c4a5453782a619ba0a6c06b03fa0ee411d814d077b) (ReplayFast.packedGroup 6 0x20429e81e115360e6c38a81ed0bca134434188d309ee00dc32486470b7e015453880ad01961934118811b039602a42cf835708020de423541e187ae08ec3824157820e02e604081fb1ab6054c05c80bb087e0a5c0aa88c70a2608740618293014e098c1748d3681770c8404083a7017502e60a981fb04b2086c10b80b90b3902ee19080ef059a02ec06488f6817703bc1668a7501762a5421d8a9d0e32078469086470b7e055c48383ed13650b3616680ef07960f5c0648a44859b03bc16680bb02260e141be85b6870b03bc012812886fb03bc27a8d1f0c8e16fc1eb8a3b134a288c4ac40bb81de02ec175432181de0baa05dc08107360094077841901760c8427b86470b7e0e14203432182260b320abcaa90256258a05dc2cd010207ec0ab815304ee087405d86dd057e02ac190837d073602021bec02501de106427b86490c8e18242df837d080f23fc38c89b314ea0fb6511896283f712f40fc81fb0eca2f12190c26d1ab615c406083208773032c617438581de0094207812901de08ec2e6437d871a0f5c1bb8a3a86430b44611423787a608dc166843f052d08de11b80810f1e03bc01280bf074e07b426888d30d0613dc09786470b7e0c841be86a317620e6c18a879d019608c40ad88210862139c23b437d81660f5c350432189a20f6440c820c82ab055426442cd81de0442121c78d04860f6c1e78a26802f005c1f682cc855f0abc5ad87a6855f0f641ed8a2e84871e342d341118222090a139c72b0db20a04376423781de08d611a8237088a090a11ac111088a255a0f0c02511fe111447c40ef929e0204077841b145106e61ee844c82631f2c2ee40ef81de04c429481b902a62fdc25782e0837303bc040813108b207842b78529020e079c27f81b883c3078409841b984f619b2098c23501020abc236839b022604c20a2cb7b170904c601281b9028a13dc32485d1064209cc1eb813111d226841be8a588643257c1eb8952828b009421d814507ae258454d88fb135e0df440642af8e4208d421d82978e3e1b3a139c8f91526202c48189ac837313340dc40ef81de116411a808104e60da4190427381de078622c8385010103be11a80ef055e07840898429004a101c21d882715ea274c1be898483c32954077c2af01de02041b48113046a009422e83b91ac22364324865108c21744239848f03a20a5c13981e108760f5c0a243b9846a00946b088d90ca2118426084f081df009411a8b9d08de11740778d6111b2192432385d10b7e12340f083b9084611a43f3897a87730ee4548448d846a10ec25d40ef804a03bc21d88d71286230a237c105055d11b611a84bb087611b222ec0250f9a10ec3e542af855e1e3c21a808106d20094149857b017d10d6086878e88530094490843b124d101e2038920880b079c36d43e3911221da1dec8f107ae240213ec9b907ae23c44d3827d12b508d611a8389820e0e021aecb3b11cd0cbe1ae815102860cba1c0c94f14510d7613b85a9043e0304611432f84ee21246118218846b08d40408025017e1e3c1b4832f052615ec157c6cd05330f643a6429396160f641eb877084e709cc3f2428786ba1462139c9350afe26c211acb5d04e62ea4097823484e7009405f827316ea009405f82870f462cb439b4287804a02fc1ed8131165a28aa139c4d107b20f5c09887910f2a185c3a04235804a02fc11a82730d061d0a139c3db0d0621c211ac3d907ae1a0c3a040bf817e053e47183db0eb102fe1ec83d70ead020605f8081029e0e2434e843f111d053e05f80810896110c53183d7153902063a98081029e08d422c8153151a2fdc25e8156846b02fc22184490d5906e626784d11209053e22180bf050e1c3c3d2414594c223ac3ff89a306fa2552040c753028a02fc01284490896110c0408ae3124a2a74262845d0fc612d411a83d90f8209e413981b913a22b2457c4081828a02fc0a78081142a110c22480bf0d51053e2218449029e17e4548414f8bf2110c22488c8810309e422d844308922a440f1814f037602042024271858209c20a6c86310c905163a98145088602fc29e41458886112c14980bf028a0a64157814d10462bcc1be811313a10abe14c8113142a110c22480bf102e2b844bc837d0d490a6622180bf004a23ec0fec3d711d50516221844b017e05140fe87c0828b02fc14c8443089200941c08a91055e05121c0c8d3070202d415787bc8533110c012829885270a4c4f8438993ea10fc4fc4293817e0a4c1c48443089602fc50a82348713110c2248a9107a2196a149c443017e2ac405f82930886112c0128299046a0abc0a2838189a2234c34184f7016a192432887390eda1dec2e884730fad051605f8a9b135e05141be8960855f11645c581e711a61a0c368812f04be0a760b58180853323ec1ec875e8527110c2248930817b054c05e4245922e2344635830b18e507863f489c70afe24f2077c8d5086a248205fc0bf082e078407787f1004a237c4fb824513220df44a3424593e2044c3aa40ef81de0784225802511fe2a8c12289b3101e0df44b1424581de112c122811305d5091607781e10896090e3b187a883c30784121802507ae263c3f789e711ba0df44a242438486078408989f084871d540f0c1e10896041c07782ea83c3112c077811082530f5c477411187b20f5c3cb41098b76)) (q (ReplayFast.packedGroup 6 0xdc24c40ad8a62098a010c0bb065e008416680ef052e358c2708cff14aa12ec23480ac81df038416040bd84fa275c4ec40218046008405e80ef0206008c01082ab056e2f14166819d055e02f409f410382960c741bc40ef817a008415b82ab178a03bc4f8810305d20c5a081c36b088e10f4531848715b60d8468740ef81c207aa05ec02101760bc41768103075d008601180bd01de04c4010814b03a100860108023017a03bc3b2813101c2244c0a4413181de0ac401b82cd1416294a077c0bb026204e42d4861d059a03bc0a98023033a0abc09fc2eb087212ea077c40904ae10b205ec0bb01de169405e40ef85aa04c416680bb01c204e42d48153027e03ba0f5c10f0ba904fe2048a0b05a104e625f82d2817b02f41da413181c200dc14f8023059a080c15d82ad052e1694505830705fa0eac19281eb0342052c098816b042233fc19e82930272001c09f42938b2a166c6c584150c56114423e8d128423084419e84111a1a14ec67642119a22104466c41318f9a04c421c82ea83d70a5c2d2845f017600742638a290a02147c27c82b903d6084408041eb81c20a5c2d28023033a0ab419482cd0576282c18383a1098e0eac1928a290a02117c28f84f9057207ac1498d7f05fa0abc14e8d111a1a32846878cf319aa11f421081a710450abe1578316853b008c14e829f02ea104466c833d999a335c495835a85271f34126813105260fe41bb84d90a4218c452a83ff01590c1e16682bb052e282c2d282ad01c203be1b589f1021e03bc686830b1a250b4621684ed07590b3623b82971ac6138423c42c1849a29541ae83d105021cd2149c29312d50a5e01b8a528527103414288bb126d09f655484631549087e22184491521086610c821f152d02ee05d878f075209ba136c7f9154d09364dc8c1f04fe0a0445c421f85820b1452e421985860b1451940bb81761e3c1d2826e842f10e439840bb843e02ea077c3050602343a05dc0bb0d16052c2c5801d01de318c3c7826f073a14c413182f70eaa0dbc16840c9852609f414080be817703840648219097e0a4405d82bd1291032606485a5059a1e3c1fa8263073a0be41f98d9505a2085c6b184b10522093419e89e2842f03840a4c1e90db503261d980c902a6052410b858b01de12cc00e8bb1073103263c783b301920fcc6ca82d504d909be01b8744817702ec13e82851a6d09b601b833d052d094e01b87ba84870ebc1da84e31ac5043e098843d0f990386121810f074e0382087c243021e1e3a121c25304de18641378253060e131c121826d0d16086425c8539179d0a5e4f18799079e291a121c3070226090a088c721022210e414b42438776054406180a704850eee1838d49097e044c121c29104850abe5fa82ae87570dc419343858e160f5c38d4307820a1e3a10fc64300da00fc10f40e1886a044c21a810f04a603841da84e30a650af63118cbc855f24544ba8ad5102a187c56c41f9830a07e40b5425d9b0a152a070c0e10226038408783ae8497092c62e425789620af2126c8dd13da25141268c1884ab095421184251a110956671842119d509364f689df07ce2772125cce3060e339a070c26f01c2092c12980df043d038607086430497038412583b304ae1894126840481c3092c070825504de0864259825d1a65092e12582ae86fb008400e80c286f305ac0c2424b806e092a190c02b00520032174c441088e0eea168c8bf05a20f9463242d3897a0af2125c2e907662f9c169896d0496095c12684711282330c190869f0d36032c3c143218dea237c06589ee85a725b41258257049a09bc5f385a50a6612cc10b821902a2030c01082d905ee0c841bc837d05a6111c2208ab485a7032c169437d997e0c046604379888e110439243218642111c5ea42d3888e0b4a190c4710642118c661424b92da09341bc850b049a0de412b824b06fa1d840658be70f8611c434287c086fb09341ec837994ea2aa438c825711fe032c5f3832188e2275c66142e985d20ea43a242e98f76095413785330966038410c42d1915a0bfc63042cd809a0b6401080c281df03bc10f426389c2096c111425996ee1cda11dc8e50f4108de13b878e841b2d2444541cb83961b5a0cdc19b041908d64de89090dd502b605683d707a2293a118c6cb0bfa1c6210ec2990f5907ee1eb870683c31afc4c9873e83a305ac5e141cb87ae1b520cdc3d707b21a820abc3d70d8104b622c8d30825726a41eb899c806700a4019411b89ba0eaa03bc1d100ed034e0df80d281df01342c540bb81760f641e5875a817723d41e787588173075442740ab850a2172054ca7301961c5a040cd3b064d015660d861a806f009401b8055020e02fa02ac02506ba00de02a803701761114401844507ae0f44525405581020e9c05d803700aa13442228081022613dc32385bf015226b4389839b14de288c4af40a9888a253c5bd405581de08d401bc0ab010202a401b83e3082e1e3c0aa8054815b2efc54440ab810202a420b840302a607ec5e288c705a2144c10e80b91092059c0cd812c815302ec21f84bb006f02041d3808102ae08dc01b80a902aa105c02ac68311a604bc0558055118d02a60408157046e00dc1cd8155082e02a444286c3015a22540958846815b139c2cb40a990ea303c32080c700ab144c080403781020e9c0ab80bb087e) (q (ReplayFast.packedGroup 6 0x154c0af8337023203c40c6819919b501f602182d68077034407f803b0ada338201dc381018601f40718c5d0076028a068c07d01c6317467180ff0242339c125834d0146338404d807d07020fc400a8335189a3254156824719ca15741a180d082430fcc1c040ff870201f41d38236814701f41c083f1002a028c5ed819303b9038e071823680fb01f407e8c9480fb01f407f8ce101f20e046638cbb07e631746738029002a0c4405382470686154c672815f06f604261db833880fb03fc03e8ce081ff03fc04b809319ce2aac62e40ff81f20e041f880ff15560f7c06f8ce719c60bf41a6821e81ff03e400a8c5d0b26030e1f98ce6814f091c049859081470d1c6f18c94810707b40848d5880fb038c11c4053854217cc6d683c70c0a24bc665817b19ba02742418202807f00fc41e8728807f10ec10b4015807e32540298c5d002a339c6748cbb00fa0bf418c831f19c607dc6708391045901f600a806f8116339a029c01519ce0354026c32507e6090c1b5403f809a03f4655803f002a339c06a855e809b06c4026401580de00540d8805280df005407e8cab007e03540378ce300ae005407e8cab197608e467082a1007a331c03887df05fa0d340508017007203e46748cdf072205842f985f71b1e0f1c1ab8d410c6e03cc133892f05960ff40fa8569077e048411383c280df005406a8053063a1f7a029c015009b00fc0ca8caa8083071c1f4403f98ba035c65d401581aa2f245e5801519c232ec09e8c5d01ae32ac026803f05560c542ec82d91a860bd41cb84030106029461e403f992a331c6748ce3027a0d7c1258cbb072201f4672801519c2317406b8cab009a028c66f803f0076014c04b806f01aa2f245e58041014e03e407f81050b5612140f481ab19b5029e061837d014e24a209ec0150392338203ec34306610106675825508fa050a01fc01519c207240c34027812e159c03e40158616325400a8c5d068e00d401d802f0a9215542b083d50ae5005664a8027008200fc6658cab08220d1c01a813d094a17b44978015059d04f62b18573023b03ec663402781aa01b4013803b192a05ec6658347023a17b449782a1043504761a380970ac6181410a8572802b0054059813c804f000c64a8cdd198e120c1a3809701aa009c1b2803b869e33a2013c6030ac215cc07c80fb018a32aa00bc0870342009c0bd81ad002e332c66d82c7059204741e4402799ba06042418027035e06f200bc17b035a332c66d803b0822047400b42398646010c4dd817b176d08de00180c4845b0a842b582e4843f0d1c5f9857284370c74671421587aa0d8a0c7c18f08ca09a422b8453092e198c30d420d89c213b41d941e183c21bd43c080af10c907ae0758116829b086c10a8037000605344368b9b167a22bc50a80031719053610f81eb0006053421e820c829b000c0a6421f82de000c1168ba7043d08b61288ba302d5087e29e821f07ae0534220887e843f22442208864843700dc0018880842b000c1d283e2839f073c45141eb800614f2070c1eb01c1084601b892c80ab135c02a822c841f0c8402f4125824a000c0ac420184020bca101c2ff1331009e04e80271ae5004e2bb8d8b07220d64009813683f3032c6624019803e00640ac41f799c60d6467441ef8a622c820f5c00d0d7a06a465641d1858a21c20e7c8af087222a2025c04b02b106764df887c82a70b14161899a82a30f643344143839e0a1a096c0f903dd01e603c8810818300dc060410f8a8e288a060c94f093102ee30983948007043c0a8800303ee02ec272823881770544096810f000618a401b82770cde050c06080bb093105465ec8297027300dc088849882071394081412d82a204b4087826f00061e3c1d483a5027104b6087812c82a309bc1ce878e82970864433413989ca088c29883ae825b0cb4137410f929e043a088c52b05c212c4148410f84b603ba070c6bd194d03261eb8810815b178414a4069953e0f5c53240218e1a0f5c38e4003800604e41d4814a80070444034800302a62fdc25e821a800704b4010827701c2000c1d281168007043c088812d00d202b4070802104ee131c06481d1064606741cd8151041e13cc00141d183d600820cec1f9043504b608780ad0b5a0b545d1815306f1043e0108277015a044408785130a1a1e3c1b48aba821f04440968069015a008413b80e1021e358c27184b304360be4064864303a233dc15e819c83a3074463383091a190746187830118d1067637a86f30ded052610c821f088609c2087c0e1004202b413b8753021e33dc0a4875280d302b40108513042a01a4101819d171607420cec02104ee0674034c021042a02b408880e104ea09dc2838513098e221c09c8203074a15bc417836906f235c40ba846100d20e6c18e84f30482182c064874519f623642ff89f314cd080e0108277110e08540568c5306f107ae13b8252833b01341be82dc82230084088814b04ee0e943c7411180420674056827702a604420cec14b004214340ce88250435067609c814b033a00840568139029609dc1d4888706f1067601f83a900d902b609c80ad0297008413b826e829308642248720827f04fc1428281126504fe45b827f119504e611b802080070da40018bd30a820c9a05dc3830521008605d8107004104c635b83d70d71040e298822281df) (ReplayFast.packedGroup 6 0x131c04240cf83ce0222063cc1d06222c7a044c0cf0112031c0db40cf8036142431d8089182213143e6824d07020e6c3a982d5058a3052044c01b095605a43fb401b80361314261807d054d006e00d83810952022418e801d05e901d625184ab047d006e00d81e7018e130c01b838503c6128c2558075047e06da03ac4c50a22142428784c7030a2c7c00c86391a4a01d2063c39f0701006e0ba817300360e8c3a98b1f061e0c441848c15183a34bc60b401b82e605d428885090986143c2638b1f019e05ac00d801f018e01d45c080d701a300dc1c240cf82e612ac30640cd8196030e5478c1b185d01de1c081110289012e33e80770ed23262023c0470096003205bc70914e1013602680b700ba26d2026c0cf1322030c4d9804d088226ba026c04d019902de06189b3019e112c4c8404d818626cc0678991009a111c4d6404d8006105c3f289b1009a03444db404d9052013406780b7075d034606189b30a2e233442b81ed126a09340c740cf806e00e44da40c38186033601b89b481870e041d2800307520e744d88b250dd626a446680cb10ae07b44c884c3001626b44cd82d502a60f344d585010b8a04cc3f288db018a08d465240b782222e2205ac7d70d8d01ce039810a815f01cc6b940a78fb60b0c0e840a387520e02050c0a1034e06a45f040a1975606945d740778cfa01dc0d38cd08127025410985648117127c1c9407381160094039867907ae19ea039c0730c92347c045407380061744049868100e619da049c5d107ae19d4039867e8117024c0458380812f02cc507408b812e000c1ce83a90a6225bc04586870cce1a3c34080730ba613f45118b210cf5025e1c08113012e0f5c0a840978cd60f6c344408b81160f5c332408b8166022c1eb867e81271a4c1eb868c811717c40394085818a014403a407d87360e0203acb6916d6145201dc69900761d64059873a80e3000c372403f807e000c00a80b304da2004415403f807e1cb4392844500d101be297845b15fd01ae001826480c71b7c1eb86e080bf0bf40a4405d83de0e0202bc3f306e5014e012801500a601a4059803e80a700944154051806e1ac2026c39d0701012600583808083078436882e30d8900f61eb87108017041c29a845907e6125401e817902f6002c336898900d6079c001827a807b0fcc29a848b175211e42cb84af17ed00ee05880af106d00e61d283808063100c14485d9142d008e0ab86c2802f008c00e8158802b227c0e74013802e0bf401d8cab0062317401580390026339403a801506320c546738ce101362f6c1a082a31166157420883ef1996146c66e898919d2010466f40178062317401e8ce1061e005c01d8cab00623174015801502ba01f200bc049002e33a2024c03d19c200c41878c5c802f00ec655803118ba00ac00a80630026339400b803d19c20a8c2a9848106aa331a00bc04919ce00e4179801d007a33840098ce517922f2c1a280171929012601e8ce1006231741868752807b00e4155803d071e0bca01ec039007a03d4673403d997600540188c5d062200ec655802b0136097402f4031807a00e4009803b1956005418e80e903921f7c64a89e3000600c436080b50df900f601c831b07e603a4121837e8073338c65d8039072233a201cc03900263394671803d0af20aa44628ce90782331a01eccbb007632ac00a854a807300ec6558cbb013e004c6728ce306a6005401c8ce7007a33841a28c951b021a440378ce8807b32ec01c805d19cd00e60098ce506860d0464a8ce1066a03e4663803b1956027c0098ce5007215e46c780f3078233a201cc03b1956027c671801500ad005e00b808506d9005e2c280868027005c04582fd01ea338c0098ce1007632ac00a8ce903ee331c65d83910142012409b40178026338400a8ce7002e3174028809b17b6154c0af80cf0072338c1598cbb19d2331c0668cdf069e124414180f7076e0cfa01cccbb019e00540098ce1002e31745ed85530aee015a00bc04d192a004c670803d01d201b417e831d19c60a841a6801700a6033c17380390aee005465d8057826e33a201cc2a1007632ac01c85e90c0224bc1658ccb087205ec101809d19b9005e074804d192a00f4036831d19c60d340098ce10542015c17e803b1956331c03880a1002d013601d8cab0126013408e80308127025c0098ce1002a3174049807d1a8215646ea4097802600ec6558cc701f600c4026809705fa079434840978076004c6558cc701f600c40268c5d002a148c0d080a2809b03a4026406f826e0e44024c5810bf61622009c03b002a012464a806f0186338c02e8ce7012e072462e824b041e154c65d801319d1017618f808a80930ab402482dd0b62051c0ec8c0f067100c66738097007632ac018801501a231740538ce500ba18f2053c0d118ba02dc673803b195600c400a806f0186092c05340d1839202de673803b195600c400a8ce10ae6158c25080cf071602da067c03b1956027c65d40a78692029a061c31503c901f601d8cab002a0e3c2a58cba80df0e3c037831506460c7c6718c5d19ce030c65d406f8c1e01bc067807d18b9033e671803b19560e3c00a87b30b1e331c0848746818700543d98d41019e331a03ec2ad00f9028e01d8cab198e03ec62e802b00a20284038801519c2164c673865519c61a441508523048e)))) (q (q (ReplayFast.packedGroup 6 0x13c03c8009162606fc0ed85b30ac216e41f7807f06a2000459a841f08e901ee26384c502c901e626281a1034a049458b405380a601645978bdd165601140168009162606fc04e801f098a120c0ed85b5188236b41558b29084a0a92029c045098a131c0d0801900a6011409782bf00b22cbc01680090036131426184c7030e120c01b824f0dca2bf457787b51259014e02c8b2f005a131c31c8b070906011e01b86ba803f131417e801f13160164074801f80b20c4400f80c8808b0024067402d80b2006c6048b1b0622006c02c8c09163634b4016802f80ce1d4a016c085005a15542b0801b005e2d9c06b8b7c805f035400d84c5098e2abc06280f9005e2d2c2b9849317fd00be06a84c701e500b600d84c5098e00bc5ff802d00c2019401580d516ce2abc249402d803600bc5ff801f898a031a00ac00900b2006c5978bd718122ef4696819718dd002600480590036131426184c7003e302400a803700f603ec016813303462bbc5f881d51a3609244e5402d8036016400484c50986007c03d816f0a22143c263808d037606d468d824f00a603cc5b9401f801201e403d802d034234a40d084c509860284153801f00ce1314261803f1b2a2d8200fc037098e1314261801502662bbc241801f049e014c04d401f806e130c26284c7002a04cc5778483054e05ac00f80670036131426184c7007e01145b3402d80f601e400d80470012131428884c30a1e131c04c8d1b049e1fec04680530376026c016808f16c1026e00d8b67011f03f40e2402d923215741f7802d0622120c293808f07a20d9a04cc07900360024288850f036a023626284c3006e1ad203dc0790036062203cc079094612ac6214079824600240b54047808e05bc58f4047801200dc26184c500362c6c02c8b2f09062bbc34a84c7002a0274288850f161e03d4536813303762f74595834b164607040574009808e006c004816f17f1011e023801b00122c6c02c8c090622107c5d789190ab60f7407f40478036002458d805918120c443a9809b083e1444261850f08fa30342158c01064e0d34023816f0b962ebc48c802d0aaa175c2b083c5180a2f745a581bb1a52028409d807f00f611141ec8078808f006c5fc8009883e016407b800908fe120c627842b00b230ec1848753064e006c69680fb005a175c5c98c44801303dc20f805901c60bf402381c3013205bc07f801b1a5a107c31384151b16157403085af001203ec5e0808d08562eea04cc0470386107c07b805901c60bf460e81051842189c20a842b1b16157460b893b00120232023c41f01ee016407182fd02ce05a426386e5003634b426280f101f602640c48105095a10542da855d03b624ec2a681a10056011a082c2fd083e03fa04cc2fd003634b4261809901ff00dc2274099895a10542da855d03be026414780d500d503ee5de816f183903c60168cb70a4e156c09981b881c713143a980f10622038a07bc059098a03dc3a980f1131503de20f803705fa016459784830036131428884c30a1e131c2278aef0c4e362c58f816f161e03d4536831503762ca45ee82a5165503d65878411164d028600d80a116962cfc0d18b4681e703f406240d189860fcc69f40cf8036060a063c2fd05a901d65b8842516c5017e0df8d57196d01661f983708037006c03a875300b2017c0678de5018e2c9c2c680f0819f034402f8075098a129c25184c308660a9c24480cf00be01d426284c3054e122402c8753060a03cc597405f80b2017c0ba8173163d017e07a807500360be407a805f00ea1d4c26284c3054e2f440f180690892205a07ac4a7094610bc068c07500b213142618175010f00dc16a814b164d0166262807505aa01643a9808706de0c44064c0f11865021e02f84c303c6021c01b80c8810f017c03a8753098a130c40284490ff9017e03a87530036131425384a3098e068402f801702f60b6c0b68a1d05ee03ea02fc1a100ea006c02f80d101ea03dc179801d01fe021c58140ff80ea006c07b82f3003a0c4c3a9830f010e2d5207bc0f500ea1d4c07b85b101f703ec4918b2881f70c041848b2681ef2d5c1848b0281eb05fc6bf8b4e81a303d406880f382fe3072068c0f500be03440d080750ea603cc5978309187503d602f80d1034201d43a98d7f0da603ce03a801b1ada021a068c075098a2d6406882d516a9034603a808986161d4a02fc0890342034402f40f1861e03a61858b2e818f131403a82d5098605fc0638c14819f1d4c2628c3b06162f8a02fc0750ea6131425384a3098603a40678c31061e2ca40ba843300bd03a603a801b06760bca068c0750ea61314180830501a2038e16a8c3281a301d400d84c307e60eb2067c0751721022603a84c505aa022403a84c50986031e01b814a81132ee40d38be8810b130c068407580ce01d41c4808480eb019c0b984c3053601d40354067874e0e0200dc01b019e019c071816d02e62ecc58f802d018e0224177836e8113038c044817300ce2c7c60b83090ea60e8c0828084818f2c7c20f838f018e30743a9823305de305a071c4a700362e943a98067019e0224071825f073e0dcc06340e38036129c2618ba5076a043404440678112033c00d84a70946130c0ba817f174a10cc033808502260ed2033c753098a0e7c03383730a8a30741858c14810b144428484c30a1e) (q (ReplayFast.packedGroup 6 0xac023857d002200ea02fc06b013a010c02f407980d60e02031c063108201e2034c0990815002e005806880c3002c03040c7801607aa060c00b032101be03780c0806300c406040b1801609ca057c103018102b6005813e814f24e406040a58f560302051c8cf01810286005824c813b0ea4060409b89f6030204cc4e10181025600589a68127002c4e340918016232a047c00b02550136005804c811b002c42a408b80162682043c00b1391021600581168103002c374407f80161bb203dc00b10bd01e6005886080ef002c4ea4075801620ca039c00b0fd100e601c80c080db03041d2803c80c7002c418884280a7028c060401d8702007406084df0531007606083a9003a010e1d280c0803b0174036801d0336002c02e804d171e02fa00ec00b00061354026883700460a0406580630ea20fac2f185df096e13f408d8d2301ba08bc115803f1432014c0f981cd00e5006e6f281e505e6007415a862d0086006a02ec05d018101b61ed8381144a01ae1ce80c080cf0944060404f814e1dba005c38101820ea4005404383ca00660358019009e010c0338c5a809f345c1e08cc88033013c044801880d701ac027808918e101ae63b80431a3101a61f0824d04d61bc405880e080cf31d41e08c7680a3119430d865d08a9002e089839d074a2f9c130800300160314023c05119622ff465980470b5a315a028c04505f232ca005c1130006019c08a805117ce1b44034800b004e104a008c285002101a60898003022a01445f386d100ce002411840678006044c1d283a700a1018e045864a8023004403140658236197a030c00310b5017e1d9853107660834111405b860a1d4a02cc3030ea5014e02d8752809f0c443a9404786121d4a022c3010ea5010e1878752807f0b8c3a9403d888e1d4a002c28d000900de2808004806b01dc54c4033850202b2017c2c30ea500b61c0802b89be04e2014c4dd021d009e21e8752804b0a44002401f981e001200dc28b0009006662c83c118d9005e1228752800f0e04088800680030004100401380020292008c12d0ece02cc39e400f8e061c4a003c3cb000b001c002899e800f0e040898006800b000c5c38005014603ba004c4410ea500160088017001e004c002847b0092002404b8a7a800b003c11d8011000a004c04b8a7f03aa2cdc53e4017870200140998013002203bc1d28753041625743278a7c802b07b41408206800b0e04009800500321f4400a8010800b005c002801983de03ba002c0ef074a0514077800704f2006400282de80331d4c00c801b088e244200dc49b0026004451b80cd148500661ce80ee802f03bc00383810a62005c0ff84b50fc5005e008800f00261f4400ac0971011004e07789711705004601e8700801f0174077400d858a1d4a004c90b00922442003c78d144e0f6c3cf40018012000400d85090a1e0c9424a8323063a001c076800d098a129c25184c3010200fa006c037000e00340008011098e130c007867109310046000800702ee002401b84a70946130c192831d0646020403a8068801b03b40004009806e001c00085110986131c073817d01be01b43ef8043001236bc35840098a1e006c28881bb098a130c5b08b6716de003420881a91039001e1c08001098a002460e80070ea60c2c1828c151382305a003c01b17f2002460e800707e2000426284c309060c741918c17182a062c00981711766104401b8aee80130004192836f000f1314261800706d21d4c16a8c15006e0862000c009002203440048015000100460048001002200561b483808023004426282d50ea60c3c60a401196622c2400480010986004450180d5002a0bf418c831f16522c9c1c883590b1217dc6a0854b0e9e2c1a00ac4c3098a021a008c009098a130c2548319010d002600080078036300a000c01f0ea6019c0138001003e00b400480590986131c0038bd700222dcc062801701f203f45de803316b1004600884c5098600fa008c0590012001c5eb80270002007c3a9802d094e130c20f8ba5002a005c5b980110761005e00d8d2d098a131c062809301f203f40d0801916b1004626184c70056017c110806b02260142003c02d0906006c02c80011a5a007c01680090986009c00b828f0492097c1088007179a07040ef85b50aae1534030802b0049001e0df81df0b6a155c6df854d00c2001c015801116da08945af4011898e031407e8b3900222d42012c4c7168603cc5b14017803600240c180270012131400b8029034200bc0db8093004a1aec5b14029804e002400b805900360004696801f01d6131c0db80250d762d8c06280f901fa2d0c00cc0290c6a153200bc027003601640008d2d003e00b40df801703b616d42ab8dbf00ca034c06a8034802f00b40df80270986131c00f8059098a068400b8019006e2a9c022892d049e025435d8b7307a2062c56f8b71008e113c69c8162808f007c3a9841f07360bea022c4c3004e0884075806a804f006c004818680032c7c000804701ca2c1a000c047160e01140008b2700b22cbc00f84c7018a009c5984035844206da013c0f9069e03f45818347006a009a023c045005e011a022c02d00b2120c597402f803e00ba000c059165e00b4241804500a62c0c02c8b2f098a01ec0a08001068602446778b2a8003014c00f8059165e00b404e80451606) (ReplayFast.packedGroup 5 0xe04035800300ba004c016801f10fa018c102800300ba20e41eb8873079600dc1eb837701960e4c1f583d310fe023433980a50c362cdc43c865f03ae074c0288333023500a61eb8c131105007e00980710072007c0018013005200f44454029803e000c009803d1691007e001801e804f2d3441b401f802600b41028013003e0174013887d005220dc28e87c680530f5c41a851d0f89009e009804d07ae023200fc38100d6004c06a802d000622c4448889700f621441bb827f00ba20fc06583cb03e200a41fb8ca3003e08a2009c05d004e004c02683d70121009e1c0805d008200ec01580270026011401883d70f9d01161eb88b68083010401d802b00260f5c1e58037014a017403688e88083004c02e80be807700ac009805d025100ae03c802700260174015403189d202e2015c02d11fe23cc26a80a111721fac2dd8d230c3623f2013c02d002601741de4013802601340f6838100d6023c012c0cb0412160c06c4013802635642dd85bf005a0e0403580250196288c6178964804b283c53b40139ab2170c20e802d070201ac009838d06ee283c37d4013870201ac6ac85bb1a4610dc0f683870016010c01280270106135c50c815b0786118400983f7085e02da013c38100d600b437d40258b86161c2dd8611019613741ca805901b5000600180008037004c234805d11d9004e009800308d221f2009c013002f00e40134013802e004c2348092803301e404740178026119c2348018802711a4233841f0a2e005c029801b1aa2004a00dc0490e5e2fac05e40138502004a00bc01703da11a40128d4d003625ea012c2810b9e134c00b8427002a0a0423485430c0e25ec14081ed0fae17842358c3506ea009200dc5c909fa16f42e885e30169005e234846708c2005c00c8087014601ca00cc04900ed005e14081ed0b8e108c6a640138bc60a52008c14d0021002e04d8010800b004400980eb0712021402182d5002203ac1c4808500860304035801b00d2000c062802b00ce001400b817702fe05f42188477033e01bc00580190112011468940199a1e016c6864005802203ac3ef8005002d004e00880eb0132100c00184170032010c03e8155018e00c42828513002608a408040138026040200cc02d0092015c2018099070201ac00d8b98802300440578380800b07942ec8019000900460088380803b0f6400e401180be01ac02182f9013a000c083803b002201ac02180470096010467c404b8006027408380c50579011e04e8003020e00ec3688011008617fc3ef80031a3605c40ba804b03661a5a01dc003013a041c062806b0086011a008c003020e0274062806b0086))) (q (ReplayFast.packedGroup 4 0x2c00c401389b607b41bb80cb007e082405d401180ba003c00b81268017006c5404001870200240248039009e0b54035805d005a018c612800b000a004467680011a1a109429e400f809200260298009005a008402e8009003e004c0078023026214740e5402383f61c5a007c00f070200243f184b5014a066a00fc009003d003e009802d0012000c011805d003e0e040358021001e009c37e86d50dfe07b426b8377006611ac1fd8706804f0f5c36b81ed0502135c00a8033026a16f43178d590e2e030c21c805500a21b9c195809f023d007e02683d70101004e2e680098006017400f8027000a004c059802d15522a8401c8008804f007c00980b3009a009c01488ff00560ee403c8a748057004c00f80b30b8e0132014c013003e02cc0268027070201ac06a82950bc6177c27e8d23005223f40548c2e8053013430d8a8f09aa23ca013c01f002602cc01680a0803f007c016802700ba01d40148836804f007c016822100c5007e1c08043070201ac00f8005005a009c0158009115500ae016801f070201ac0028027033a00140048a8100c1009e45888a7112e006c01f80cb00ca191200fc01f00ba20da00fc05d1699004e009805d0006009c1c0806b00060174009802d10fa018c1028839003e2244442861b0cbe13f40558846803f) (q (ReplayFast.packedGroup 3 0x2c099800907ae1ffa004c2d50022005c140800d002630940538008802f002c391401380a6007400487210022000402e8013033600b400080b307ae1d5c507879a802700b410e878b160a053c01781ed15021714230813301460962008c0390702004416a804d001a00b4035808f00ba014c02683d7012a020404880ad03f1004602683d70115002e00b8011005a003c02e80530002004c03e801b0016007c00c400b9572002c047401f816607b4012401380260044016800f00ba014c00dc72b00fe02c400d89ea80270044007801300330134005803480270004008802d001e004c00c80791571006600080110026) (ReplayFast.packedGroup 2 0x390006003c002800b000e000402987148003001c016800b15422a44008800100ba23ec5408461017a028c4068133047a0e04065806b016d001e003805d00a60004008800b002e002439280971235002600581fd002e000400880150002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20362 : (runProg 6 (evenMask 217) (s20362,get4 s20362 0) p20362).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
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
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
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
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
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
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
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
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h64 h79 h80 h84 h93 h102 h106 h108 h116 h117
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u77 := (R u80 (R u79 (R u71 Z733 71) 79) 80)
  have u75 := (R u80 (R u79 (R u71 Z736 71) 79) 80)
  have u95 := (R u80 (R u79 (R u71 Z739 71) 79) 80)
  have u111 := (R u80 (R u79 (R u71 Z740 71) 79) 80)
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s20362 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5264 u102 102) u117 117),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1282 u93 93),Z5680,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u57 Z2524 57),Z6506,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3689⟩,⟨⟨Z290,(R Z5371 u102 102),Z290,Z290⟩,⟨Z1560,(R Z5766 u106 106),Z1560,Z1560⟩,⟨Z2888,Z6890,Z2888,Z2888⟩,(R (R Z4383 u93 93) u106 106)⟩,⟨⟨(R (R Z703 u77 77) u110 110),(R Z5472 u106 106),(R (R Z703 u77 77) u110 110),(R (R Z703 u77 77) u110 110)⟩,⟨(R u52 Z1821 52),(R Z5871 u117 117),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7741 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4851 u102 102)⟩,⟨⟨(R (R u84 Z1018 84) u116 116),(R (R Z5577 u93 93) u117 117),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u121 Z2125 121),(R (R Z6194 u28 28) u75 75),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3430,(R Z4992 u106 106)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5303 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1341,(R Z5704 u117 117),Z1341,Z1341⟩,⟨(R u52 Z2619 52),(R Z6566 u28 28),(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3776⟩,⟨⟨(R u1 Z392 1),Z5405,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u1 Z1663 1),(R Z5782 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7001 u95 95),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4740 u102 102)⟩,⟨⟨Z833,Z5498,Z833,Z833⟩,⟨Z1857,(R Z5992 u28 28),Z1857,Z1857⟩,(R Z3258 u111 111),Z4873⟩,⟨⟨Z1076,(R Z5602 u102 102),Z1076,Z1076⟩,⟨(R u108 Z2276 108),(R Z6272 u77 77),(R u108 Z2276 108),(R u108 Z2276 108)⟩,Z3501,(R Z5014 u106 106)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5326,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1421,(R Z5726 u102 102),Z1421,Z1421⟩,⟨(R u52 Z2672 52),Z6650,(R u52 Z2672 52),(R u52 Z2672 52)⟩,Z3837⟩,⟨⟨Z483,(R Z5425 u93 93),Z483,Z483⟩,⟨Z1723,Z5818,Z1723,Z1723⟩,⟨(R u121 Z2964 121),(R (R Z7250 u28 28) u75 75),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4788 u102 102)⟩,⟨⟨(R u84 Z891 84),(R (R Z5517 u93 93) u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1925,Z6048,Z1925,Z1925⟩,Z3322,(R Z4941 u102 102)⟩,⟨⟨(R u7 Z1137 7),Z5632,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2310,Z6398,Z2310,Z2310⟩,Z3568,Z5048⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5351,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1438 84),(R (R Z5743 u102 102) u117 117),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2825,(R Z6840 u28 28),Z2825,Z2825⟩,Z3885⟩,⟨⟨(R u108 (R u80 Z585 80) 108),Z5453,(R u108 (R u80 Z585 80) 108),(R u108 (R u80 Z585 80) 108)⟩,⟨Z1765,(R Z5853 u117 117),Z1765,Z1765⟩,⟨(R u121 Z3046 121),(R Z7589 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4816 u93 93) u106 106)⟩,⟨⟨(R Z941 u20 20),(R (R Z5546 u93 93) u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2041,Z6114,Z2041,Z2041⟩,Z3373,Z4963⟩,⟨⟨(R u84 Z1219 84),(R Z5656 u102 102),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2404,Z6450,Z2404,Z2404⟩,Z3615,(R Z5234 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z5269 u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5690,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2547 121),Z6514,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3708⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R Z5375 u106 106),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R Z1577 u15 15),(R (R Z5770 u106 106) u117 117),(R Z1577 u15 15),(R Z1577 u15 15)⟩,⟨Z2914,Z6894,Z2914,Z2914⟩,(R (R Z4515 u102 102) u106 106)⟩,⟨⟨(R u80 (R u79 Z790 79) 80),Z5481,(R u80 (R u79 Z790 79) 80),(R u80 (R u79 Z790 79) 80)⟩,⟨(R u52 Z1828 52),(R Z5962 u75 75),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u126 Z3200 126),(R Z7753 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩,(R Z4856 u102 102)⟩,⟨⟨(R (R u84 Z1022 84) u116 116),(R (R Z5582 u93 93) u117 117),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u46 Z2143 46),(R Z6212 u75 75),(R u46 Z2143 46),(R u46 Z2143 46)⟩,Z3441,Z5000⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5307 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1361,(R (R Z5710 u102 102) u106 106),Z1361,Z1361⟩,⟨Z2632,(R Z6580 u95 95),Z2632,Z2632⟩,Z3795⟩,⟨⟨(R (R Z436 u75 75) u77 77),Z5410,(R (R Z436 u75 75) u77 77),(R (R Z436 u75 75) u77 77)⟩,⟨(R u1 Z1678 1),(R Z5787 u106 106),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u121 Z2952 121),Z7084,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4745⟩,⟨⟨(R u65 Z854 65),(R Z5503 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1871,Z6002,Z1871,Z1871⟩,(R u126 Z3292 126),Z4892⟩,⟨⟨Z1088,(R Z5608 u106 106),Z1088,Z1088⟩,⟨(R u108 Z2287 108),Z6352,(R u108 Z2287 108),(R u108 Z2287 108)⟩,Z3517,(R Z5018 u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5332 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1425 84),(R Z5731 u102 102),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u52 Z2680 52),(R Z6664 u111 111),(R u52 Z2680 52),(R u52 Z2680 52)⟩,Z3859⟩,⟨⟨(R Z492 u106 106),Z5431,(R Z492 u106 106),(R Z492 u106 106)⟩,⟨Z1730,Z5829,Z1730,Z1730⟩,⟨Z3018,(R Z7372 u77 77),Z3018,Z3018⟩,Z4794⟩,⟨⟨Z899,(R Z5524 u93 93),Z899,Z899⟩,⟨(R u46 Z1939 46),Z6056,(R u46 Z1939 46),(R u46 Z1939 46)⟩,Z3328,Z4947⟩,⟨⟨(R u7 Z1145 7),Z5640,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z6410 u28 28),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3574,Z5202⟩⟩,⟨⟨⟨(R u84 Z183 84),Z5358,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5750 u102 102),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2836,(R Z6849 u95 95),Z2836,Z2836⟩,(R Z4079 u102 102)⟩,⟨⟨(R u108 (R u80 Z590 80) 108),(R Z5458 u102 102),(R u108 (R u80 Z590 80) 108),(R u108 (R u80 Z590 80) 108)⟩,⟨Z1790,(R Z5857 u117 117),Z1790,Z1790⟩,⟨(R u121 Z3056 121),(R (R Z7594 u28 28) u111 111),(R u121 Z3056 121),(R u121 Z3056 121)⟩,(R Z4827 u102 102)⟩,⟨⟨(R u84 Z952 84),(R Z5556 u93 93),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2073,(R Z6130 u28 28),Z2073,Z2073⟩,Z3382,(R Z4971 u93 93)⟩,⟨⟨(R (R Z1232 u72 72) u87 87),(R Z5660 u102 102),(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨Z2415,Z6462,Z2415,Z2415⟩,Z3632,Z5241⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5275 u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1322,Z5696,Z1322,Z1322⟩,⟨(R u52 Z2576 52),(R (R Z6534 u28 28) u95 95),(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3716⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R Z5379 u106 106),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R (R (R Z1627 u16 16) u28 28) u30 30),(R Z5774 u106 106),(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R (R Z1627 u16 16) u28 28) u30 30)⟩,⟨Z2928,Z6900,Z2928,Z2928⟩,(R Z4571 u106 106)⟩,⟨⟨(R u80 Z797 80),Z5485,(R u80 Z797 80),(R u80 Z797 80)⟩,⟨(R u52 Z1837 52),Z5976,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u126 Z3206 126),(R Z7775 u95 95),(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R Z4860 u106 106)⟩,⟨⟨Z1044,(R Z5588 u106 106),Z1044,Z1044⟩,⟨Z2207,(R Z6240 u77 77),Z2207,Z2207⟩,Z3447,(R Z5006 u102 102)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5313 u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1365 u28 28),(R (R Z5714 u102 102) u106 106),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2662 u116 116),Z6602,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3805⟩,⟨⟨Z453,Z5416,Z453,Z453⟩,⟨(R u65 Z1695 65),Z5795,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2956 121),(R Z7129 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4749⟩,⟨⟨Z873,(R Z5509 u93 93),Z873,Z873⟩,⟨Z1888,(R Z6018 u111 111),Z1888,Z1888⟩,(R u126 Z3302 126),Z4901⟩,⟨⟨Z1114,(R (R Z5613 u106 106) u117 117),Z1114,Z1114⟩,⟨(R u108 (R Z2291 u106 106) 108),Z6360,(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,Z3545,Z5026⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5337 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1429 84),(R Z5735 u102 102),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u52 (R Z2692 u20 20) 52),Z6688,(R u52 (R Z2692 u20 20) 52),(R u52 (R Z2692 u20 20) 52)⟩,Z3864⟩,⟨⟨(R Z518 u15 15),Z5435,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1741,Z5836,Z1741,Z1741⟩,⟨(R u57 Z3022 57),(R Z7512 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4799 u93 93)⟩,⟨⟨(R u84 Z904 84),(R (R Z5534 u93 93) u102 102),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u7 Z1987 7),(R Z6066 u95 95),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3341,(R Z4952 u93 93)⟩,⟨⟨Z1182,Z5644,Z1182,Z1182⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6422,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3591,Z5214⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5363 u102 102) u106 106),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u126 Z1541 126),(R Z5756 u106 106),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2872 u103 103) u117 117),(R Z6860 u111 111),(R (R Z2872 u103 103) u117 117),(R (R Z2872 u103 103) u117 117)⟩,(R Z4211 u102 102)⟩,⟨⟨(R Z620 u15 15),(R Z5463 u102 102),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1805,Z5861,Z1805,Z1805⟩,⟨(R u121 Z3060 121),(R Z7651 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩,Z4837⟩,⟨⟨(R u84 Z999 84),(R (R Z5562 u93 93) u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R (R Z2080 u72 72) u102 102) u103 103),Z6142,(R (R (R Z2080 u72 72) u102 102) u103 103),(R (R (R Z2080 u72 72) u102 102) u103 103)⟩,Z3388,(R Z4980 u102 102)⟩,⟨⟨(R u57 Z1248 57),(R Z5665 u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2454,Z6474,Z2454,Z2454⟩,Z3642,(R Z5248 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5299 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1337,Z5700,Z1337,Z1337⟩,⟨(R Z2610 u116 116),(R Z6544 u28 28),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3753⟩,⟨⟨(R u7 Z340 7),Z5395,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5778 u106 106),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2941 57),(R Z6982 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4736⟩,⟨⟨Z811,Z5493,Z811,Z811⟩,⟨(R u108 Z1849 108),Z5984,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z3231,(R Z7809 u111 111),Z3231,Z3231⟩,(R Z4865 u106 106)⟩,⟨⟨(R (R (R Z1070 u69 69) u87 87) u93 93),Z5597,(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R (R Z1070 u69 69) u87 87) u93 93)⟩,⟨(R (R Z2241 u75 75) u111 111),(R (R Z6256 u28 28) u77 77),(R (R Z2241 u75 75) u111 111),(R (R Z2241 u75 75) u111 111)⟩,Z3491,(R Z5010 u102 102)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5318,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1390 u75 75) u95 95),(R Z5720 u102 102),(R (R Z1390 u75 75) u95 95),(R (R Z1390 u75 75) u95 95)⟩,⟨(R u52 Z2667 52),Z6632,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3825⟩,⟨⟨Z469,(R (R Z5421 u93 93) u106 106),Z469,Z469⟩,⟨(R u65 Z1703 65),Z5806,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2960 121),(R (R Z7205 u28 28) u75 75),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4774 u106 106)⟩,⟨⟨(R Z886 u20 20),(R Z5513 u93 93),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R (R (R Z1919 u69 69) u102 102) u103 103),(R Z6034 u75 75),(R (R (R Z1919 u69 69) u102 102) u103 103),(R (R (R Z1919 u69 69) u102 102) u103 103)⟩,(R u126 Z3306 126),Z4932⟩,⟨⟨Z1126,Z5624,Z1126,Z1126⟩,⟨(R u46 Z2297 46),Z6370,(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3551,Z5037⟩⟩,⟨⟨⟨Z141,Z5346,Z141,Z141⟩,⟨(R u84 Z1434 84),(R (R Z5739 u102 102) u117 117),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u126 Z2809 126),(R Z6771 u77 77),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3880⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),(R Z5439 u117 117),(R (R (R Z569 u16 16) u28 28) u44 44),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨(R Z1761 u102 102),Z5842,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u57 Z3032 57),(R Z7538 u95 95),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4807⟩,⟨⟨Z915,(R (R Z5540 u93 93) u102 102),Z915,Z915⟩,⟨(R u7 Z1995 7),Z6082,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3355,(R Z4956 u106 106)⟩,⟨⟨(R Z1203 u20 20),Z5651,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6432,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3609,(R Z5222 u93 93)⟩⟩,⟨⟨⟨Z267,(R Z5367 u102 102),Z267,Z267⟩,⟨(R u126 Z1546 126),(R Z5761 u106 106),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R (R Z2877 u87 87) u103 103) u117 117),(R Z6884 u75 75),(R (R (R Z2877 u87 87) u103 103) u117 117),(R (R (R Z2877 u87 87) u103 103) u117 117)⟩,(R Z4327 u102 102)⟩,⟨⟨Z652,(R Z5467 u106 106),Z652,Z652⟩,⟨(R (R Z1816 u67 67) u103 103),Z5867,(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨(R u108 Z3103 108),(R (R Z7734 u28 28) u95 95),(R u108 Z3103 108),(R u108 Z3103 108)⟩,Z4846⟩,⟨⟨(R u84 Z1007 84),(R Z5572 u93 93),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u57 Z2097 57),(R Z6184 u75 75),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3424,Z4985⟩,⟨⟨(R u121 Z1270 121),(R Z5669 u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2509 57),(R Z6494 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3649,(R Z5260 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5265 u102 102),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1288,Z5682,Z1288,Z1288⟩,⟨(R u121 Z2535 121),Z6508,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3690⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R Z5372 u102 102),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1564,(R Z5767 u106 106),Z1564,Z1564⟩,⟨(R u52 Z2897 52),(R Z6891 u28 28),(R u52 Z2897 52),(R u52 Z2897 52)⟩,(R (R Z4405 u93 93) u117 117)⟩,⟨⟨(R u80 (R u79 Z785 79) 80),Z5473,(R u80 (R u79 Z785 79) 80),(R u80 (R u79 Z785 79) 80)⟩,⟨Z1822,Z5954,Z1822,Z1822⟩,⟨(R u126 Z3195 126),(R Z7742 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R Z4853 u102 102)⟩,⟨⟨(R (R u84 Z1019 84) u116 116),(R Z5578 u93 93),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u121 Z2126 121),(R (R Z6200 u75 75) u95 95),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3433,Z4993⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5304,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1355,Z5705,Z1355,Z1355⟩,⟨(R u52 Z2620 52),(R Z6568 u28 28),(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3780⟩,⟨⟨(R u1 Z398 1),Z5406,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u1 Z1666 1),(R (R Z5783 u106 106) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2949 121),(R (R Z7044 u75 75) u95 95),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4741 u106 106)⟩,⟨⟨(R u65 Z840 65),(R Z5499 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u108 Z1859 108),(R Z5994 u95 95),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R Z3259 u95 95),Z4886⟩,⟨⟨Z1077,(R Z5603 u102 102),Z1077,Z1077⟩,⟨(R u108 Z2277 108),(R Z6276 u77 77),(R u108 Z2277 108),(R u108 Z2277 108)⟩,Z3503,(R Z5015 u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5327 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1422 84),(R (R Z5728 u102 102) u117 117),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u52 Z2674 52),Z6652,(R u52 Z2674 52),(R u52 Z2674 52)⟩,Z3841⟩,⟨⟨(R Z488 u106 106),(R Z5426 u93 93),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨Z1724,Z5822,Z1724,Z1724⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7256 u28 28) u75 75),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4789 u106 106)⟩,⟨⟨(R u84 Z892 84),(R Z5520 u93 93),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1928,Z6050,Z1928,Z1928⟩,Z3325,(R Z4942 u106 106)⟩,⟨⟨(R u7 Z1139 7),Z5635,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2342 u110 110) u111 111),Z6400,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,Z3569,Z5055⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z5352 u102 102),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1440 84),(R Z5744 u102 102),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2826,(R Z6841 u28 28),Z2826,Z2826⟩,Z3886⟩,⟨⟨(R u108 Z587 108),(R (R Z5454 u102 102) u106 106),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1773,Z5854,Z1773,Z1773⟩,⟨(R u121 Z3047 121),(R Z7590 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R Z4820 u93 93)⟩,⟨⟨(R Z942 u20 20),(R (R Z5548 u93 93) u106 106),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z2052,Z6118,Z2052,Z2052⟩,Z3375,Z4965⟩,⟨⟨(R u84 Z1221 84),(R Z5657 u102 102),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2407,Z6452,Z2407,Z2407⟩,Z3616,(R Z5236 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z5271 u106 106),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5693,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u121 Z2548 121),(R Z6524 u111 111),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3712⟩,⟨⟨(R u7 Z305 7),(R Z5376 u106 106),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1578 u15 15),(R Z5771 u106 106),(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨(R Z2925 u116 116),Z6895,(R Z2925 u116 116),(R Z2925 u116 116)⟩,(R Z4535 u102 102)⟩,⟨⟨(R u80 (R u79 Z791 79) 80),Z5482,(R u80 (R u79 Z791 79) 80),(R u80 (R u79 Z791 79) 80)⟩,⟨(R u52 Z1830 52),(R Z5964 u75 75),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u126 Z3201 126),(R Z7754 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R Z4857 u102 102)⟩,⟨⟨Z1023,(R (R Z5583 u93 93) u117 117),Z1023,Z1023⟩,⟨(R u46 Z2154 46),(R Z6216 u75 75),(R u46 Z2154 46),(R u46 Z2154 46)⟩,Z3443,(R (R Z5002 u102 102) u106 106)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5308 u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1362 u28 28),(R (R Z5711 u102 102) u106 106),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2658,(R Z6584 u95 95),Z2658,Z2658⟩,Z3799⟩,⟨⟨Z440,Z5411,Z440,Z440⟩,⟨(R u65 Z1689 65),Z5789,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2953 121),(R Z7097 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4746⟩,⟨⟨(R u65 Z856 65),(R Z5505 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1877,Z6006,Z1877,Z1877⟩,(R u126 Z3293 126),Z4893⟩,⟨⟨Z1103,(R Z5609 u106 106),Z1103,Z1103⟩,⟨(R u108 Z2288 108),Z6354,(R u108 Z2288 108),(R u108 Z2288 108)⟩,Z3519,(R Z5019 u106 106)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5334 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1426,(R Z5732 u102 102),Z1426,Z1426⟩,⟨(R u52 Z2683 52),Z6672,(R u52 Z2683 52),(R u52 Z2683 52)⟩,Z3860⟩,⟨⟨Z503,(R Z5432 u102 102),Z503,Z503⟩,⟨Z1735,Z5831,Z1735,Z1735⟩,⟨(R u57 Z3019 57),(R Z7491 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4796⟩,⟨⟨(R u84 Z901 84),(R Z5527 u93 93),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u7 Z1981 7),Z6058,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3333,Z4949⟩,⟨⟨(R u7 Z1146 7),Z5641,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z6412 u28 28),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3575,(R Z5208 u93 93)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z5360,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5751 u102 102),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2839,Z6856,Z2839,Z2839⟩,(R Z4083 u106 106)⟩,⟨⟨(R u108 (R u80 Z591 80) 108),(R Z5459 u102 102),(R u108 (R u80 Z591 80) 108),(R u108 (R u80 Z591 80) 108)⟩,⟨Z1791,(R Z5858 u117 117),Z1791,Z1791⟩,⟨(R u121 Z3057 121),(R Z7596 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R Z4828 u106 106)⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R Z5558 u93 93),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R (R Z2077 u102 102) u103 103),(R Z6132 u28 28),(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,Z3384,(R Z4973 u93 93)⟩,⟨⟨Z1235,(R Z5661 u102 102),Z1235,Z1235⟩,⟨Z2418,Z6464,Z2418,Z2418⟩,Z3633,(R Z5243 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5286,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1328,Z5697,Z1328,Z1328⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z6536 u28 28) u95 95),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3718⟩,⟨⟨(R u7 Z335 7),(R Z5380 u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5775 u106 106) u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2929 u116 116),(R Z6949 u28 28),(R Z2929 u116 116),(R Z2929 u116 116)⟩,(R Z4583 u106 106)⟩,⟨⟨(R u80 Z800 80),Z5487,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1845,Z5978,Z1845,Z1845⟩,⟨(R u126 Z3208 126),(R Z7777 u95 95),(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R Z4862 u106 106)⟩,⟨⟨Z1046,Z5590,Z1046,Z1046⟩,⟨(R Z2212 u44 44),(R Z6244 u77 77),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3486,(R Z5007 u102 102)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5314,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1366 u28 28),(R (R Z5715 u102 102) u106 106),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2663 u116 116),Z6610,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3806⟩,⟨⟨Z456,(R Z5418 u93 93),Z456,Z456⟩,⟨(R u65 Z1698 65),Z5799,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2957 121),(R Z7130 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4750⟩,⟨⟨Z882,(R (R Z5510 u93 93) u102 102),Z882,Z882⟩,⟨Z1893,(R Z6020 u111 111),Z1893,Z1893⟩,(R u126 Z3303 126),Z4902⟩,⟨⟨Z1123,(R Z5614 u106 106),Z1123,Z1123⟩,⟨(R u108 (R Z2292 u106 106) 108),(R Z6362 u28 28),(R u108 (R Z2292 u106 106) 108),(R u108 (R Z2292 u106 106) 108)⟩,Z3546,Z5029⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5339 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1431 84),(R Z5736 u102 102),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2735,(R Z6708 u111 111),Z2735,Z2735⟩,Z3866⟩,⟨⟨(R Z519 u15 15),Z5436,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1754,Z5838,Z1754,Z1754⟩,⟨(R u57 Z3029 57),(R (R Z7522 u28 28) u95 95),(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4800⟩,⟨⟨(R u84 Z905 84),(R (R Z5536 u93 93) u102 102),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u7 Z1990 7),(R Z6068 u95 95),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3351,Z4953⟩,⟨⟨Z1191,Z5646,Z1191,Z1191⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6424,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3593,Z5216⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5364 u102 102),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u126 Z1542 126),(R (R Z5757 u106 106) u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2873 u87 87) u117 117),Z6864,(R (R Z2873 u87 87) u117 117),(R (R Z2873 u87 87) u117 117)⟩,(R Z4269 u102 102)⟩,⟨⟨(R Z621 u15 15),(R Z5464 u106 106),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R (R Z1813 u67 67) u103 103),(R Z5863 u117 117),(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨Z3069,(R Z7652 u95 95),Z3069,Z3069⟩,(R Z4838 u102 102)⟩,⟨⟨(R u84 Z1001 84),(R Z5565 u93 93),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z2081 u72 72) u103 103),Z6150,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,Z3390,(R Z4981 u106 106)⟩,⟨⟨(R u57 Z1250 57),(R Z5666 u106 106),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u108 (R u80 Z2498 80) 108),Z6476,(R u108 (R u80 Z2498 80) 108),(R u108 (R u80 Z2498 80) 108)⟩,Z3644,Z5257⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5300,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1338,Z5701,Z1338,Z1338⟩,⟨Z2611,(R Z6548 u28 28),Z2611,Z2611⟩,Z3754⟩,⟨⟨(R u7 Z341 7),Z5398,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u80 Z1649 80),(R (R Z5779 u106 106) u117 117),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u57 Z2945 57),(R Z6993 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4737 u93 93)⟩,⟨⟨(R u1 Z814 1),Z5494,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1851,Z5986,Z1851,Z1851⟩,(R (R Z3232 u61 61) u64 64),(R Z4866 u106 106)⟩,⟨⟨(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R Z5598 u102 102) u106 106),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R u108 Z2273 108),(R (R Z6260 u77 77) u95 95),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3496,(R Z5011 u102 102)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5321,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1391 u75 75),(R Z5722 u102 102),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R u52 Z2668 52),Z6634,(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3830⟩,⟨⟨Z472,(R Z5422 u93 93),Z472,Z472⟩,⟨(R u65 Z1704 65),Z5810,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2961 121),(R (R Z7217 u28 28) u75 75),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4784⟩,⟨⟨(R Z887 u20 20),(R Z5514 u93 93),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117),(R Z6036 u75 75),(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117),(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117)⟩,Z3317,Z4937⟩,⟨⟨Z1128,Z5626,Z1128,Z1128⟩,⟨(R u46 Z2299 46),Z6374,(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3563,Z5040⟩⟩,⟨⟨⟨Z159,Z5347,Z159,Z159⟩,⟨(R u84 Z1435 84),(R Z5740 u102 102),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u126 Z2813 126),(R Z6774 u77 77),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3881⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z5442,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R Z1762 u106 106),Z5844,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u57 Z3033 57),(R Z7568 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4812⟩,⟨⟨Z917,(R (R Z5541 u93 93) u102 102),Z917,Z917⟩,⟨(R u7 Z1996 7),(R Z6092 u111 111),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3357,Z4958⟩,⟨⟨(R Z1205 u20 20),(R (R Z5653 u102 102) u106 106),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z6440 u111 111),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3610,(R (R Z5224 u93 93) u102 102)⟩⟩,⟨⟨⟨Z268,(R Z5368 u102 102),Z268,Z268⟩,⟨(R Z1547 u93 93),(R Z5762 u106 106),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2878,(R Z6885 u77 77),Z2878,Z2878⟩,(R Z4331 u106 106)⟩,⟨⟨Z657,(R Z5468 u106 106),Z657,Z657⟩,⟨(R (R Z1817 u67 67) u103 103),Z5868,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u108 Z3107 108),(R (R Z7736 u28 28) u95 95),(R u108 Z3107 108),(R u108 Z3107 108)⟩,Z4848⟩,⟨⟨(R u84 Z1008 84),(R (R Z5573 u93 93) u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u57 Z2099 57),(R Z6188 u75 75),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3425,Z4986⟩,⟨⟨(R u121 Z1271 121),(R Z5670 u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2512 57),(R Z6496 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3651,(R Z5261 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5266 u102 102),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1296,Z5686,Z1296,Z1296⟩,⟨(R u121 Z2541 121),Z6510,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3691⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R Z5373 u106 106),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1566,(R Z5768 u106 106),Z1566,Z1566⟩,⟨Z2908,(R Z6892 u95 95),Z2908,Z2908⟩,(R (R Z4407 u93 93) u117 117)⟩,⟨⟨(R u80 (R u79 Z787 79) 80),Z5476,(R u80 (R u79 Z787 79) 80),(R u80 (R u79 Z787 79) 80)⟩,⟨(R u52 Z1824 52),Z5956,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u126 Z3197 126),(R Z7743 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R Z4854 u102 102)⟩,⟨⟨(R (R u84 Z1020 84) u116 116),(R Z5580 u93 93),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u121 Z2128 121),(R Z6204 u75 75),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3434,Z4995⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5305,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1358,(R (R Z5708 u102 102) u106 106),Z1358,Z1358⟩,⟨(R u52 Z2623 52),(R Z6572 u95 95),(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3783⟩,⟨⟨(R u65 Z421 65),Z5407,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u1 Z1672 1),(R (R Z5785 u106 106) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2950 121),(R Z7045 u75 75),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4742⟩,⟨⟨(R u65 Z843 65),Z5500,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u108 Z1862 108),(R Z5996 u95 95),(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R (R Z3260 u95 95) u111 111),Z4889⟩,⟨⟨Z1079,(R Z5605 u102 102),Z1079,Z1079⟩,⟨(R u108 Z2285 108),(R (R Z6284 u77 77) u111 111),(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z3505,(R Z5016 u106 106)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5328 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1423,(R Z5729 u102 102),Z1423,Z1423⟩,⟨(R u52 Z2677 52),Z6654,(R u52 Z2677 52),(R u52 Z2677 52)⟩,Z3854⟩,⟨⟨(R Z489 u106 106),(R (R Z5427 u93 93) u117 117),(R Z489 u106 106),(R Z489 u106 106)⟩,⟨Z1726,Z5825,Z1726,Z1726⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7257 u75 75) u95 95),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4790⟩,⟨⟨(R u84 Z894 84),(R (R Z5521 u93 93) u102 102),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1931,Z6052,Z1931,Z1931⟩,Z3326,Z4944⟩,⟨⟨(R u7 Z1141 7),Z5638,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z2344 u77 77) u110 110) u111 111),Z6404,(R (R (R Z2344 u77 77) u110 110) u111 111),(R (R (R Z2344 u77 77) u110 110) u111 111)⟩,Z3570,(R Z5197 u102 102)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z5353 u106 106),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1443,(R Z5745 u102 102),Z1443,Z1443⟩,⟨Z2827,(R Z6843 u28 28),Z2827,Z2827⟩,(R Z4007 u102 102)⟩,⟨⟨(R u108 Z588 108),(R Z5456 u102 102),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1787,Z5855,Z1787,Z1787⟩,⟨(R u121 Z3048 121),(R Z7591 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4823 u93 93)⟩,⟨⟨Z943,(R (R Z5550 u93 93) u106 106),Z943,Z943⟩,⟨Z2053,Z6124,Z2053,Z2053⟩,Z3378,(R Z4966 u93 93)⟩,⟨⟨Z1223,(R Z5658 u102 102),Z1223,Z1223⟩,⟨Z2412,(R Z6456 u28 28),Z2412,Z2412⟩,Z3619,(R Z5237 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5272 u106 106),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5694 u117 117),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2560,Z6530,Z2560,Z2560⟩,Z3713⟩,⟨⟨(R u7 Z306 7),(R Z5377 u106 106),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1579 u15 15),(R Z5772 u106 106),(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨(R Z2926 u116 116),Z6896,(R Z2926 u116 116),(R Z2926 u116 116)⟩,(R Z4547 u102 102)⟩,⟨⟨(R u80 (R u79 Z794 79) 80),Z5483,(R u80 (R u79 Z794 79) 80),(R u80 (R u79 Z794 79) 80)⟩,⟨Z1831,(R Z5968 u77 77),Z1831,Z1831⟩,⟨(R u126 Z3203 126),(R Z7769 u95 95),(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R Z4858 u102 102)⟩,⟨⟨Z1028,(R Z5585 u93 93),Z1028,Z1028⟩,⟨(R (R Z2160 u44 44) u58 58),(R (R Z6224 u75 75) u111 111),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,Z3445,(R Z5004 u102 102)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5309 u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1363 u28 28),(R (R Z5712 u102 102) u106 106),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2660 u116 116),(R (R Z6592 u95 95) u111 111),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3800⟩,⟨⟨Z443,(R Z5414 u117 117),Z443,Z443⟩,⟨(R u65 Z1692 65),Z5791,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2954 121),Z7107,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4747 u117 117)⟩,⟨⟨Z859,Z5506,Z859,Z859⟩,⟨Z1879,Z6008,Z1879,Z1879⟩,(R u126 Z3294 126),Z4895⟩,⟨⟨Z1105,(R Z5611 u106 106),Z1105,Z1105⟩,⟨(R u108 (R Z2289 u106 106) 108),Z6356,(R u108 (R Z2289 u106 106) 108),(R u108 (R Z2289 u106 106) 108)⟩,Z3521,(R Z5020 u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5335 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1427,(R Z5733 u102 102),Z1427,Z1427⟩,⟨(R u52 (R Z2689 u20 20) 52),(R Z6680 u111 111),(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩,Z3861⟩,⟨⟨(R Z514 u15 15),(R Z5433 u106 106),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1736,(R Z5832 u117 117),Z1736,Z1736⟩,⟨(R u57 Z3020 57),(R Z7492 u95 95),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4797⟩,⟨⟨(R u84 Z902 84),(R Z5529 u93 93),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u7 Z1984 7),Z6060,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3337,Z4950⟩,⟨⟨(R u7 Z1148 7),Z5642,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z6414 u95 95),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3579,Z5209⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),Z5361,(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5753 u106 106),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2850,Z6857,Z2850,Z2850⟩,(R Z4197 u93 93)⟩,⟨⟨(R u108 Z592 108),(R (R Z5460 u102 102) u117 117),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1794,(R Z5859 u117 117),Z1794,Z1794⟩,⟨(R u121 Z3058 121),(R Z7597 u95 95),(R u121 Z3058 121),(R u121 Z3058 121)⟩,Z4832⟩,⟨⟨(R u84 Z997 84),(R Z5559 u93 93),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R (R Z2078 u72 72) u102 102) u103 103),(R Z6134 u95 95),(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R (R Z2078 u72 72) u102 102) u103 103)⟩,Z3385,(R Z4974 u93 93)⟩,⟨⟨(R u57 Z1239 57),(R Z5662 u102 102),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2425 u15 15),Z6468,(R Z2425 u15 15),(R Z2425 u15 15)⟩,Z3635,Z5246⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5292,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1331,(R Z5698 u117 117),Z1331,Z1331⟩,⟨(R Z2607 u116 116),(R Z6538 u28 28),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3719⟩,⟨⟨(R u7 Z337 7),(R Z5381 u106 106),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5776 u106 106),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2930 u116 116),(R Z6961 u28 28),(R Z2930 u116 116),(R Z2930 u116 116)⟩,Z4721⟩,⟨⟨(R u80 Z803 80),Z5488,(R u80 Z803 80),(R u80 Z803 80)⟩,⟨(R u108 Z1846 108),Z5980,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u126 (R Z3210 u110 110) 126),Z7798,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩,(R Z4863 u106 106)⟩,⟨⟨Z1047,Z5592,Z1047,Z1047⟩,⟨(R Z2213 u44 44),(R Z6248 u77 77),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3488,(R (R Z5008 u102 102) u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5316 u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1388 u75 75) u95 95),(R (R Z5716 u102 102) u106 106),(R (R Z1388 u75 75) u95 95),(R (R Z1388 u75 75) u95 95)⟩,⟨(R Z2664 u116 116),(R Z6620 u111 111),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3823⟩,⟨⟨Z459,(R Z5419 u93 93),Z459,Z459⟩,⟨(R u65 Z1700 65),Z5802,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2958 121),(R (R Z7134 u28 28) u111 111),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4768⟩,⟨⟨Z884,(R (R Z5511 u93 93) u106 106),Z884,Z884⟩,⟨Z1895,Z6026,Z1895,Z1895⟩,(R u126 Z3304 126),Z4921⟩,⟨⟨Z1124,(R Z5615 u106 106),Z1124,Z1124⟩,⟨(R u108 (R Z2294 u106 106) 108),(R Z6364 u28 28),(R u108 (R Z2294 u106 106) 108),(R u108 (R Z2294 u106 106) 108)⟩,Z3547,Z5034⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5341 u102 102),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1432,(R Z5737 u102 102),Z1432,Z1432⟩,⟨(R (R Z2740 u54 54) u61 61),Z6713,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3868⟩,⟨⟨Z546,Z5437,Z546,Z546⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5839 u117 117),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u57 Z3030 57),(R Z7531 u95 95),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4802 u102 102)⟩,⟨⟨(R u84 Z906 84),(R (R Z5537 u93 93) u102 102),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u7 Z1992 7),Z6070,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3352,Z4954⟩,⟨⟨Z1197,(R Z5647 u117 117),Z1197,Z1197⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6428,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3594,(R Z5218 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5365 u102 102),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u126 Z1544 126),(R Z5758 u106 106),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R (R Z2874 u87 87) u103 103) u117 117),Z6869,(R (R (R Z2874 u87 87) u103 103) u117 117),(R (R (R Z2874 u87 87) u103 103) u117 117)⟩,(R Z4271 u102 102)⟩,⟨⟨(R Z623 u15 15),(R Z5465 u106 106),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R (R Z1814 u67 67) u103 103),(R Z5865 u117 117),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨Z3071,(R Z7659 u95 95),Z3071,Z3071⟩,(R Z4839 u106 106)⟩,⟨⟨(R u84 Z1002 84),(R Z5566 u93 93),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z2083,(R Z6160 u111 111),Z2083,Z2083⟩,Z3415,Z4982⟩,⟨⟨(R u57 Z1253 57),(R Z5667 u106 106),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u108 (R u80 Z2499 80) 108),(R Z6484 u111 111),(R u108 (R u80 Z2499 80) 108),(R u108 (R u80 Z2499 80) 108)⟩,Z3645,(R (R Z5258 u102 102) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5301,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1339,(R Z5702 u117 117),Z1339,Z1339⟩,⟨(R Z2612 u116 116),(R Z6550 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3756⟩,⟨⟨(R u7 Z344 7),Z5400,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1654 u95 95),(R Z5780 u106 106),(R Z1654 u95 95),(R Z1654 u95 95)⟩,⟨(R u57 Z2946 57),(R Z6995 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4738⟩,⟨⟨(R u1 Z817 1),(R Z5495 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u108 Z1853 108),Z5988,(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R (R Z3233 u61 61) u64 64),(R Z4867 u106 106)⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R Z5599 u102 102),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨(R u108 Z2274 108),(R Z6264 u77 77),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3498,(R Z5012 u106 106)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5323 u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1392 u75 75) u95 95),(R Z5724 u102 102),(R (R Z1392 u75 75) u95 95),(R (R Z1392 u75 75) u95 95)⟩,⟨(R u52 Z2669 52),Z6636,(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z3833⟩,⟨⟨Z478,(R Z5423 u93 93),Z478,Z478⟩,⟨Z1706,Z5815,Z1706,Z1706⟩,⟨(R u121 Z2962 121),(R (R (R Z7248 u28 28) u75 75) u95 95),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4785 u93 93)⟩,⟨⟨(R Z888 u20 20),(R Z5515 u93 93),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117),(R Z6040 u77 77),(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117),(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117)⟩,Z3318,(R Z4938 u93 93)⟩,⟨⟨(R u7 Z1132 7),(R Z5628 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u46 Z2304 46),Z6382,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3564,Z5042⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5348 u117 117),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1436,(R Z5741 u102 102),Z1436,Z1436⟩,⟨(R u126 Z2816 126),(R Z6808 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3882⟩,⟨⟨(R (R (R Z571 u16 16) u28 28) u44 44),(R Z5443 u102 102),(R (R (R Z571 u16 16) u28 28) u44 44),(R (R (R Z571 u16 16) u28 28) u44 44)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5847 u117 117),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u57 Z3034 57),(R Z7578 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4813 u93 93)⟩,⟨⟨(R Z938 u20 20),(R (R Z5543 u93 93) u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1997 7),Z6100,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3359,Z4960⟩,⟨⟨Z1206,(R Z5654 u102 102),Z1206,Z1206⟩,⟨Z2402,Z6446,Z2402,Z2402⟩,Z3613,(R Z5227 u93 93)⟩⟩,⟨⟨⟨Z269,(R (R Z5369 u102 102) u117 117),Z269,Z269⟩,⟨Z1554,(R (R Z5764 u106 106) u117 117),Z1554,Z1554⟩,⟨(R u52 Z2884 52),Z6887,(R u52 Z2884 52),(R u52 Z2884 52)⟩,Z4367⟩,⟨⟨(R u80 Z689 80),(R (R Z5469 u106 106) u117 117),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1818,(R Z5869 u117 117),Z1818,Z1818⟩,⟨(R Z3119 u116 116),(R (R (R Z7738 u28 28) u95 95) u111 111),(R Z3119 u116 116),(R Z3119 u116 116)⟩,(R (R Z4849 u102 102) u106 106)⟩,⟨⟨(R u84 Z1010 84),(R Z5574 u93 93),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u121 Z2121 121),(R Z6190 u75 75),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3427,Z4990⟩,⟨⟨(R u121 Z1276 121),(R Z5671 u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2516 57),(R Z6500 u95 95),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3661,(R Z5262 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5267 u102 102),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5688,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2542 121),Z6512,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3696⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R Z5374 u106 106),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1571,(R Z5769 u106 106),Z1571,Z1571⟩,⟨Z2913,Z6893,Z2913,Z2913⟩,(R Z4431 u106 106)⟩,⟨⟨(R u80 (R u79 Z788 79) 80),Z5480,(R u80 (R u79 Z788 79) 80),(R u80 (R u79 Z788 79) 80)⟩,⟨Z1825,Z5958,Z1825,Z1825⟩,⟨(R u126 Z3199 126),(R Z7749 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R (R Z4855 u102 102) u117 117)⟩,⟨⟨(R (R u84 Z1021 84) u116 116),(R (R Z5581 u93 93) u117 117),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u46 Z2141 46),(R Z6208 u75 75),(R u46 Z2141 46),(R u46 Z2141 46)⟩,Z3437,Z4999⟩⟩,⟨⟨⟨Z35,Z5306,Z35,Z35⟩,⟨Z1360,(R (R Z5709 u102 102) u106 106),Z1360,Z1360⟩,⟨Z2626,(R Z6576 u95 95),Z2626,Z2626⟩,Z3793⟩,⟨⟨(R u65 Z422 65),Z5409,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u1 Z1677 1),(R Z5786 u106 106),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u121 Z2951 121),Z7083,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4743⟩,⟨⟨(R u65 Z849 65),Z5502,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1867 u116 116),Z5998,(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R u126 Z3291 126),Z4891⟩,⟨⟨Z1082,(R Z5607 u102 102),Z1082,Z1082⟩,⟨(R u108 Z2286 108),(R Z6292 u77 77),(R u108 Z2286 108),(R u108 Z2286 108)⟩,Z3506,(R (R Z5017 u106 106) u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5330 u93 93) u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1424,(R Z5730 u102 102),Z1424,Z1424⟩,⟨(R u52 Z2678 52),Z6656,(R u52 Z2678 52),(R u52 Z2678 52)⟩,Z3858⟩,⟨⟨(R Z490 u106 106),(R Z5430 u93 93),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1729,Z5827,Z1729,Z1729⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z7322 u28 28) u77 77),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4793⟩,⟨⟨Z897,(R (R Z5522 u93 93) u106 106),Z897,Z897⟩,⟨Z1937,Z6054,Z1937,Z1937⟩,Z3327,Z4946⟩,⟨⟨(R u7 Z1143 7),(R Z5639 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R Z2345 u77 77) u110 110) u111 111),Z6408,(R (R (R Z2345 u77 77) u110 110) u111 111),(R (R (R Z2345 u77 77) u110 110) u111 111)⟩,Z3572,(R Z5198 u106 106)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z5357,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1461,(R Z5746 u102 102),Z1461,Z1461⟩,⟨Z2830,(R Z6848 u95 95),Z2830,Z2830⟩,(R Z4011 u106 106)⟩,⟨⟨(R u80 Z589 80),(R Z5457 u102 102),(R u80 Z589 80),(R u80 Z589 80)⟩,⟨Z1788,Z5856,Z1788,Z1788⟩,⟨(R u121 Z3055 121),(R Z7592 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R Z4825 u93 93)⟩,⟨⟨(R u84 Z947 84),(R Z5551 u93 93),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z2055,Z6126,Z2055,Z2055⟩,Z3380,(R (R Z4969 u93 93) u106 106)⟩,⟨⟨(R u84 Z1226 84),(R (R Z5659 u102 102) u117 117),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2413,(R Z6460 u95 95),Z2413,Z2413⟩,Z3620,Z5239⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5274 u106 106),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1319,Z5695,Z1319,Z1319⟩,⟨(R u52 Z2564 52),Z6532,(R u52 Z2564 52),(R u52 Z2564 52)⟩,Z3715⟩,⟨⟨(R u7 Z316 7),(R (R Z5378 u106 106) u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1606,(R Z5773 u106 106),Z1606,Z1606⟩,⟨(R Z2927 u116 116),(R Z6898 u111 111),(R Z2927 u116 116),(R Z2927 u116 116)⟩,(R Z4555 u106 106)⟩,⟨⟨(R u80 Z796 80),(R Z5484 u117 117),(R u80 Z796 80),(R u80 Z796 80)⟩,⟨(R u52 Z1834 52),Z5974,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u126 Z3204 126),(R Z7771 u95 95),(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R Z4859 u106 106)⟩,⟨⟨Z1032,(R Z5587 u102 102),Z1032,Z1032⟩,⟨Z2189,(R Z6232 u75 75),Z2189,Z2189⟩,Z3446,(R Z5005 u102 102)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5310,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1364 u28 28),(R (R (R Z5713 u102 102) u106 106) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2661 u116 116),(R Z6600 u95 95),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3803⟩,⟨⟨Z452,Z5415,Z452,Z452⟩,⟨(R u65 Z1694 65),(R Z5792 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2955 121),(R (R Z7128 u28 28) u95 95),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4748⟩,⟨⟨Z864,Z5507,Z864,Z864⟩,⟨Z1885,Z6010,Z1885,Z1885⟩,(R u126 Z3301 126),(R Z4898 u117 117)⟩,⟨⟨Z1108,(R Z5612 u106 106),Z1108,Z1108⟩,⟨(R u108 (R Z2290 u106 106) 108),Z6358,(R u108 (R Z2290 u106 106) 108),(R u108 (R Z2290 u106 106) 108)⟩,Z3524,Z5023⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5336 u93 93) u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1428 84),(R (R Z5734 u102 102) u117 117),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u52 (R Z2691 u20 20) 52),Z6686,(R u52 (R Z2691 u20 20) 52),(R u52 (R Z2691 u20 20) 52)⟩,Z3863⟩,⟨⟨(R Z515 u15 15),Z5434,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1738,(R Z5834 u117 117),Z1738,Z1738⟩,⟨(R u57 Z3021 57),(R Z7502 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4798⟩,⟨⟨(R u84 Z903 84),(R Z5531 u93 93),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u7 Z1986 7),(R Z6062 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3339,Z4951⟩,⟨⟨(R u7 Z1149 7),(R Z5643 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z6416 u95 95),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3589,(R Z5211 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5362,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u126 Z1539 126),(R Z5755 u106 106),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2856,Z6858,Z2856,Z2856⟩,(R Z4209 u102 102)⟩,⟨⟨Z609,(R Z5461 u102 102),Z609,Z609⟩,⟨Z1799,Z5860,Z1799,Z1799⟩,⟨(R u121 Z3059 121),(R Z7633 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4835⟩,⟨⟨(R u84 Z998 84),(R Z5561 u93 93),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R (R Z2079 u72 72) u102 102) u103 103),Z6138,(R (R (R Z2079 u72 72) u102 102) u103 103),(R (R (R Z2079 u72 72) u102 102) u103 103)⟩,Z3386,(R Z4978 u93 93)⟩,⟨⟨(R u57 Z1242 57),(R Z5663 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2427 u15 15),Z6472,(R Z2427 u15 15),(R Z2427 u15 15)⟩,Z3641,(R Z5247 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5298,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1336,Z5699,Z1336,Z1336⟩,⟨(R Z2608 u116 116),(R Z6542 u28 28),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3722⟩,⟨⟨(R u7 Z338 7),Z5387,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5777 u106 106),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u57 Z2939 57),(R Z6972 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4734⟩,⟨⟨(R u80 (R Z810 u72 72) 80),(R Z5490 u117 117),(R u80 (R Z810 u72 72) 80),(R u80 (R Z810 u72 72) 80)⟩,⟨Z1848,Z5982,Z1848,Z1848⟩,⟨Z3211,Z7803,Z3211,Z3211⟩,(R (R Z4864 u106 106) u117 117)⟩,⟨⟨Z1049,Z5593,Z1049,Z1049⟩,⟨(R u108 Z2217 108),(R Z6252 u77 77),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3489,(R Z5009 u102 102)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5317 u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1389 u95 95),(R Z5717 u102 102),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2665,Z6628,Z2665,Z2665⟩,Z3824⟩,⟨⟨Z462,(R (R Z5420 u93 93) u102 102),Z462,Z462⟩,⟨(R u65 Z1701 65),Z5804,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2959 121),(R Z7136 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4773 u102 102)⟩,⟨⟨(R Z885 u20 20),(R Z5512 u93 93),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1897,Z6028,Z1897,Z1897⟩,(R u126 Z3305 126),(R Z4927 u106 106)⟩,⟨⟨Z1125,(R Z5616 u106 106),Z1125,Z1125⟩,⟨Z2295,(R Z6368 u95 95),Z2295,Z2295⟩,Z3550,Z5036⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5342 u106 106),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1433,(R Z5738 u102 102),Z1433,Z1433⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6738 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3875⟩,⟨⟨Z548,Z5438,Z548,Z548⟩,⟨(R (R Z1760 u102 102) u106 106),Z5840,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u57 Z3031 57),(R Z7532 u95 95),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4803 u106 106)⟩,⟨⟨Z910,(R (R Z5539 u93 93) u102 102),Z910,Z910⟩,⟨(R u7 Z1993 7),Z6074,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3353,(R Z4955 u102 102)⟩,⟨⟨Z1202,(R Z5649 u117 117),Z1202,Z1202⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6430,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3596,Z5221⟩⟩,⟨⟨⟨Z247,(R Z5366 u102 102),Z247,Z247⟩,⟨(R u126 Z1545 126),(R Z5760 u106 106),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R (R Z2875 u87 87) u103 103) u117 117),(R Z6875 u111 111),(R (R (R Z2875 u87 87) u103 103) u117 117),(R (R (R Z2875 u87 87) u103 103) u117 117)⟩,(R Z4275 u106 106)⟩,⟨⟨(R Z625 u15 15),(R Z5466 u106 106),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R Z1815 u67 67),Z5866,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z7733 u28 28) u95 95),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,Z4843⟩,⟨⟨(R u84 Z1004 84),(R Z5569 u93 93),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u57 Z2086 57),(R (R Z6172 u75 75) u77 77),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3422,Z4983⟩,⟨⟨(R u121 Z1265 121),(R (R Z5668 u106 106) u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2507,Z6492,Z2507,Z2507⟩,Z3647,(R Z5259 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5302,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1340,(R Z5703 u117 117),Z1340,Z1340⟩,⟨Z2613,(R (R Z6560 u28 28) u111 111),Z2613,Z2613⟩,Z3763⟩,⟨⟨(R u1 Z389 1),Z5403,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1659,(R Z5781 u106 106),Z1659,Z1659⟩,⟨(R u57 Z2947 57),(R Z6996 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4739⟩,⟨⟨(R u1 Z823 1),Z5496,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u108 Z1855 108),(R Z5990 u28 28),(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R (R Z3234 u61 61) u64 64),Z4870⟩,⟨⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R Z5600 u102 102),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R u108 Z2275 108),(R Z6268 u77 77),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3500,(R Z5013 u106 106)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5324,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1393 u75 75) u95 95),(R Z5725 u102 102),(R (R Z1393 u75 75) u95 95),(R (R Z1393 u75 75) u95 95)⟩,⟨(R u52 Z2671 52),(R Z6644 u111 111),(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z3835⟩,⟨⟨Z480,(R Z5424 u93 93),Z480,Z480⟩,⟨Z1712,Z5817,Z1712,Z1712⟩,⟨(R u121 Z2963 121),(R (R Z7249 u28 28) u75 75),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4787⟩,⟨⟨(R Z890 u20 20),(R Z5516 u93 93),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),Z6046,(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,Z3319,Z4940⟩,⟨⟨(R u7 Z1135 7),Z5631,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2308,(R Z6392 u111 111),Z2308,Z2308⟩,Z3566,Z5044⟩⟩,⟨⟨⟨Z163,Z5349,Z163,Z163⟩,⟨(R u84 Z1437 84),(R Z5742 u102 102),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R Z2821 u102 102) u117 117),(R (R Z6839 u28 28) u95 95),(R (R Z2821 u102 102) u117 117),(R (R Z2821 u102 102) u117 117)⟩,Z3883⟩,⟨⟨(R u80 Z583 80),(R Z5444 u106 106),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R (R Z1764 u102 102) u106 106),Z5850,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R u121 Z3045 121),(R (R Z7588 u28 28) u95 95),(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R (R Z4815 u93 93) u102 102)⟩,⟨⟨(R Z940 u20 20),(R (R Z5545 u93 93) u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2030,(R Z6102 u75 75),Z2030,Z2030⟩,Z3372,Z4961⟩,⟨⟨(R Z1207 u20 20),(R Z5655 u102 102),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2403,Z6448,Z2403,Z2403⟩,Z3614,(R (R Z5231 u93 93) u117 117)⟩⟩,⟨⟨⟨Z270,(R Z5370 u102 102),Z270,Z270⟩,⟨Z1557,(R Z5765 u106 106),Z1557,Z1557⟩,⟨(R u52 Z2885 52),Z6888,(R u52 Z2885 52),(R u52 Z2885 52)⟩,(R (R Z4379 u93 93) u102 102)⟩,⟨⟨(R u80 Z690 80),(R Z5470 u106 106),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨Z1819,(R Z5870 u117 117),Z1819,Z1819⟩,⟨(R u126 (R u121 Z3151 121) 126),(R (R Z7740 u28 28) u95 95),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,(R Z4850 u102 102)⟩,⟨⟨(R u84 Z1013 84),(R Z5576 u93 93),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u121 Z2123 121),(R Z6192 u75 75),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3428,(R Z4991 u102 102)⟩,⟨⟨(R u121 Z1277 121),Z5677,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2518 57),Z6502,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3663,(R Z5263 u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20362 ok20362)
