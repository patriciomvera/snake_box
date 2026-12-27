import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s23693 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 139646433312808) (lf 90117) (lf 90117)) (node (lf 90068884478223274941366282) (lf 1130514566271811592) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1728595) (lf 855785094605422618) (lf 1728595) (lf 1728595)) (lf 3211529)) (node (node (lf 6346382602072256233604) (lf 125357748158536) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12282388627) (lf 1103496267982045206) (lf 12282388627) (lf 12282388627)) (lf 140202833862863) (lf 3457357)) (node (node (lf 10256777044238822162438) (lf 864793390150582330) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 96114251527134608588390430) (lf 1103512761998884906) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 136354878750920) (lf 3383707)) (node (node (lf 1302685) (lf 9150593983432754987092) (lf 1302685) (lf 1302685)) (node (lf 126457663258818) (lf 7674593206973476683784) (lf 126457663258818) (lf 126457663258818)) (lf 8121147447) (lf 139647305891930))) (node (node (node (lf 1335435) (lf 837764094731173932) (lf 1335435) (lf 1335435)) (node (lf 103915728511147) (lf 1130493675819008012) (lf 103915728511147) (lf 103915728511147)) (node (lf 9003002017000365523092) (lf 828759099599880230) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3162391)) (node (node (lf 1302667) (lf 15435874390) (lf 1302667) (lf 1302667)) (node (lf 105015777091735) (lf 1103496268250480666) (lf 105015777091735) (lf 105015777091735)) (lf 15101321433) (lf 3375457)) (node (node (lf 1777801) (lf 102261695660090) (lf 1777801) (lf 1777801)) (node (lf 140200551833775) (lf 138002266783818) (lf 140200551833775) (lf 140200551833775)) (lf 13503516619794991923246) (lf 94567328481320)) (node (node (lf 1008911880251736208) (lf 1144040757645852758) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 1777865) (lf 6124985642184786214924) (lf 1777865) (lf 1777865)) (lf 206716307161204) (lf 94564040146984))) (node (node (node (lf 13221568645) (lf 105565330604086) (lf 13221568645) (lf 13221568645)) (node (lf 4228259887) (lf 1103512759985618956) (lf 4228259887) (lf 4228259887)) (node (lf 66526963769417) (lf 882809992917844030) (lf 66526963769417) (lf 66526963769417)) (lf 3424553)) (node (node (lf 11879456909) (lf 15301689444) (lf 11879456909) (lf 11879456909)) (node (lf 16711622839) (lf 1130514568150859812) (lf 16711622839) (lf 16711622839)) (lf 1603336999258325028) (lf 3359083)) (node (node (lf 837755303000948874) (lf 8486457146985404858440) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 12953526449) (lf 1103512763341062206) (lf 12953526449) (lf 12953526449)) (lf 1712305) (lf 12214951990)) (node (node (lf 55528357437477) (lf 9372063008604333998182) (lf 55528357437477) (lf 55528357437477)) (node (lf 5436432453) (lf 828747003226963980) (lf 5436432453) (lf 5436432453)) (lf 1941725) (lf 837769590141796392))) (node (node (node (lf 109960827576452) (lf 12483117114) (lf 109960827576452) (lf 109960827576452)) (node (lf 16040452263) (lf 1130517865612050452) (lf 16040452263) (lf 16040452263)) (lf 1558297154224275482) (lf 3359035)) (node (node (lf 10403111059) (lf 864791190053584950) (lf 10403111059) (lf 10403111059)) (node (lf 9224218816401005428890) (lf 1130517866820010022) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 1958119) (lf 3375481)) (node (node (lf 2080595991) (lf 8486511190180933402696) (lf 2080595991) (lf 2080595991)) (node (lf 5704851525) (lf 1103500669920936016) (lf 5704851525) (lf 5704851525)) (lf 2056419) (lf 1026922978950807610)) (node (node (lf 88859811120685952352403462) (lf 1103464381204840456) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14966989007) (lf 7674728321559367811092) (lf 14966989007) (lf 14966989007)) (lf 1148555360443547838) (lf 109956934729768)))) (node (node (node (node (lf 286727) (lf 109962706092076) (lf 286727) (lf 286727)) (node (lf 6862972516324592599178) (lf 1130522262853320712) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14295916739) (lf 1071957876719599642) (lf 14295916739) (lf 14295916739)) (lf 3326217)) (node (node (lf 774704907278172292) (lf 139651399532616) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1499191) (lf 1103512760656707606) (lf 1499191) (lf 1499191)) (lf 139653010940062) (lf 3391829)) (node (node (lf 12282159251) (lf 900822186095870010) (lf 12282159251) (lf 12282159251)) (node (lf 106115691405471) (lf 1103489672657010736) (lf 106115691405471) (lf 106115691405471)) (lf 58830516477995) (lf 3506559)) (node (node (lf 1843359) (lf 125351037190230) (lf 1843359) (lf 1843359)) (node (lf 1646665) (lf 882806691161735176) (lf 1646665) (lf 1646665)) (lf 7986798679) (lf 837755296490520604))) (node (node (node (lf 1597603) (lf 900814489246040108) (lf 1597603) (lf 1597603)) (node (lf 103915728511141) (lf 1130500272888872972) (lf 103915728511141) (lf 103915728511141)) (node (lf 65427317907479) (lf 936849888703545382) (lf 65427317907479) (lf 65427317907479)) (lf 3293463)) (node (node (lf 1695903) (lf 15033172058) (lf 1695903) (lf 1695903)) (node (lf 105015642841255) (lf 1130525562596212762) (lf 105015642841255) (lf 105015642841255)) (lf 15101272273) (lf 3514795)) (node (node (lf 50029725442067) (lf 1116994970223198266) (lf 50029725442067) (lf 50029725442067)) (node (lf 9371810785588751548574) (lf 134704671424600) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 16040911055) (lf 9329000488)) (node (node (lf 2886000675) (lf 1117015860944044122) (lf 2886000675) (lf 2886000675)) (node (lf 13490495625) (lf 7010429357724455305228) (lf 13490495625) (lf 13490495625)) (lf 16712130745) (lf 12214255656))) (node (node (node (lf 11074183301) (lf 12214550582) (lf 11074183301) (lf 11074183301)) (node (lf 7449468971) (lf 1130488178797658132) (lf 7449468971) (lf 7449468971)) (node (lf 136903762026697) (lf 972885284000301124) (lf 136903762026697) (lf 136903762026697)) (lf 3244331)) (node (node (lf 14026940553) (lf 136354877866086) (lf 14026940553) (lf 14026940553)) (node (lf 34638576115739) (lf 1130525563267301412) (lf 34638576115739) (lf 34638576115739)) (lf 15369789605) (lf 3162479)) (node (node (lf 156132597465100) (lf 109957203279944) (lf 156132597465100) (lf 156132597465100)) (node (lf 5570650179) (lf 1103500669115629636) (lf 5570650179) (lf 5570650179)) (lf 974899) (lf 15435874315)) (node (node (lf 125355869642914) (lf 137999850315814) (lf 125355869642914) (lf 125355869642914)) (node (lf 182524299526212) (lf 828755799320117260) (lf 182524299526212) (lf 182524299526212)) (lf 2089087) (lf 1144014369366392872))) (node (node (node (lf 352267) (lf 116561118134336) (lf 352267) (lf 352267)) (node (lf 35737416605737) (lf 1130488178931875862) (lf 35737416605737) (lf 35737416605737)) (lf 15101304989) (lf 3277119)) (node (node (lf 7748434236364146507923) (lf 8486403093894271664182) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12685107357) (lf 1130534359494672422) (lf 12685107357) (lf 12685107357)) (lf 16040911075) (lf 3506553)) (node (node (lf 6375596055) (lf 8486529204579442917448) (lf 6375596055) (lf 6375596055)) (node (lf 125908377182403) (lf 1130534362313244752) (lf 125908377182403) (lf 125908377182403)) (lf 1728691) (lf 109960491647048)) (node (node (lf 126456052433063) (lf 1130493675550572552) (lf 126456052433063) (lf 126456052433063)) (node (lf 16040714443) (lf 8191048005539336503318) (lf 16040714443) (lf 16040714443)) (lf 3195139) (lf 1008922871206674472)))) (node (node (node (node (lf 548883) (lf 123156845821996) (lf 548883) (lf 548883)) (node (lf 837765199679471754) (lf 666609718516678668) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 48933972254741) (lf 855785095276511268) (lf 48933972254741) (lf 48933972254741)) (lf 3293453)) (node (node (lf 385055) (lf 125358553464916) (lf 385055) (lf 385055)) (node (lf 34638307581975) (lf 1130496975293464602) (lf 34638307581975) (lf 34638307581975)) (lf 1843297) (lf 3359063)) (node (node (lf 1515671) (lf 102260621885498) (lf 1515671) (lf 1515671)) (node (lf 140200686117047) (lf 1130517867491098672) (lf 140200686117047) (lf 140200686117047)) (lf 1941733) (lf 10470121500)) (node (node (lf 1843357) (lf 139646433181782) (lf 1843357) (lf 1843357)) (node (lf 48933703852041) (lf 999900281473581064) (lf 48933703852041) (lf 48933703852041)) (lf 16712130791) (lf 7084369465202851627036))) (node (node (node (lf 1409359877) (lf 1144008871808516140) (lf 1409359877) (lf 1409359877)) (node (lf 8707709976289488486564) (lf 1103489670241091596) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 48934106603593) (lf 7674728331454972461094) (lf 48934106603593) (lf 48934106603593)) (lf 3277083)) (node (node (lf 1140957193) (lf 16643981402) (lf 1140957193) (lf 1140957193)) (node (lf 7010591510958326464662) (lf 1130496975964553252) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 7181492323) (lf 3424613)) (node (node (lf 85232590831888008332066826) (lf 1116998268757950528) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1581121) (lf 138004682702958) (lf 1581121) (lf 1581121)) (lf 140203773452463) (lf 837764098019508268)) (node (node (lf 11476967587) (lf 1144040757645852762) (lf 11476967587) (lf 11476967587)) (node (lf 7181393995) (lf 7969660049559096819724) (lf 7181393995) (lf 7181393995)) (lf 2056379) (lf 704552))) (node (node (node (lf 188423) (lf 12214681654) (lf 188423) (lf 188423)) (node (lf 11879702699) (lf 1130496974890811412) (lf 11879702699) (lf 11879702699)) (node (lf 16711950553) (lf 972888582535184458) (lf 16711950553) (lf 16711950553)) (lf 3522861)) (node (node (lf 1204243) (lf 139654620758136) (lf 1204243) (lf 1204243)) (node (lf 1414164371814629402) (lf 1130500274633703462) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 1892455) (lf 3482023)) (node (node (lf 86322065875085) (lf 109958277021768) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161584323) (lf 1103496271471706186) (lf 14161584323) (lf 14161584323)) (lf 2023669) (lf 16644137080)) (node (node (lf 1368103) (lf 138001863581764) (lf 1368103) (lf 1368103)) (node (lf 5436465227) (lf 882806691430170636) (lf 5436465227) (lf 5436465227)) (lf 1720444884563640414) (lf 102261695397928))) (node (node (node (lf 1400971) (lf 126456722931776) (lf 1400971) (lf 1400971)) (node (lf 11215908654132681310224) (lf 1130496975025029142) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 53332690034775) (lf 3408193)) (node (node (lf 1243008891726479364) (lf 1144014369366687798) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1564735) (lf 1130507971483648042) (lf 1564735) (lf 1564735)) (lf 16577781927) (lf 3375485)) (node (node (lf 1564831) (lf 1117002666804592712) (lf 1564831) (lf 1564831)) (node (lf 954873085387358340) (lf 5460866824533992112136) (lf 954873085387358340) (lf 954873085387358340)) (lf 958549) (lf 1117009265149542484)) (node (node (lf 26940786663433) (lf 1103478674856214536) (lf 26940786663433) (lf 26940786663433)) (node (lf 1712209) (lf 936849887629803542) (lf 1712209) (lf 1712209)) (lf 3285391) (lf 123151745466408)))) (node (node (node (node (lf 1204357) (lf 136350985551916) (lf 1204357) (lf 1204357)) (node (lf 24741897609229) (lf 1130485979237498892) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510330671253) (lf 972878685588357156) (lf 121510330671253) (lf 121510330671253)) (lf 3260687)) (node (node (lf 1187979) (lf 139652204838996) (lf 1187979) (lf 1187979)) (node (lf 11437512784544503578662) (lf 1130507970409906202) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 193520556818512) (lf 3473755)) (node (node (lf 1515669) (lf 1144016568389910586) (lf 1515669) (lf 1515669)) (node (lf 105015911309471) (lf 134702926594110) (lf 105015911309471) (lf 105015911309471)) (lf 69826438324327) (lf 85771235835932)) (node (node (lf 1581201) (lf 1144037459110920278) (lf 1581201) (lf 1581201)) (node (lf 1646789) (lf 8191327221019652587528) (lf 1646789) (lf 1646789)) (lf 16577781943) (lf 1116978477548617756))) (node (node (node (lf 4630683653) (lf 9371981911925203976236) (lf 4630683653) (lf 4630683653)) (node (lf 8707709976289488437388) (lf 1130517865075179532) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 66526426882121) (lf 909828291207708714) (lf 66526426882121) (lf 66526426882121)) (lf 3227943)) (node (node (lf 5435957257) (lf 15033253984) (lf 5435957257) (lf 5435957257)) (node (lf 9076653869361651826838) (lf 138001058660388) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1035953273856082082) (lf 3359079)) (node (node (lf 102815008776339) (lf 954873077937373256) (lf 102815008776339) (lf 102815008776339)) (node (lf 21475369008) (lf 1130517868430622782) (lf 21475369008) (lf 21475369008)) (lf 1958065) (lf 1008900883859898412)) (node (node (lf 15235080355) (lf 9150612004428334268512) (lf 15235080355) (lf 15235080355)) (node (lf 113263322349706) (lf 7231799293808627335180) (lf 113263322349706) (lf 113263322349706)) (lf 2056381) (lf 15435874344))) (node (node (node (lf 9740061023700435124228) (lf 116560715481146) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11745452199) (lf 1103489670777962516) (lf 11745452199) (lf 11745452199)) (node (lf 52232909905947) (lf 8191327254005001420868) (lf 52232909905947) (lf 52232909905947)) (lf 3309873)) (node (node (lf 3422773267) (lf 837769592289312822) (lf 3422773267) (lf 3422773267)) (node (lf 102816351084699) (lf 1103489671985922086) (lf 102816351084699) (lf 102816351084699)) (lf 13208400242012121219110) (lf 3473779)) (node (node (lf 14832345229) (lf 109958277054536) (lf 14832345229) (lf 14832345229)) (node (lf 1859779) (lf 1103503968053215306) (lf 1859779) (lf 1859779)) (lf 2056439) (lf 100064886997046)) (node (node (lf 88858040197222780681601030) (lf 1103458883646619656) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7449731147) (lf 8191264172823892541452) (lf 7449731147) (lf 7449731147)) (lf 140204310388959) (lf 105559156588584))) (node (node (node (lf 3020136461) (lf 116561655005256) (lf 3020136461) (lf 3020136461)) (node (lf 864788446912544912) (lf 1130507970141470742) (lf 864788446912544912) (lf 864788446912544912)) (lf 69825364451407) (lf 3408201)) (node (node (lf 954848892909928580) (lf 9372062982216054931510) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 34638576148527) (lf 1130517867088445482) (lf 34638576148527) (lf 34638576148527)) (lf 1892553) (lf 3473789)) (node (node (lf 14966579355) (lf 1117009263874195540) (lf 14966579355) (lf 14966579355)) (node (lf 1026937276696404100) (lf 828747002958528520) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 2023543) (lf 136348770959446)) (node (node (lf 58827831877675) (lf 1130507969201946632) (lf 58827831877675) (lf 58827831877675)) (node (lf 15101206735) (lf 7674755344256643710998) (lf 15101206735) (lf 15101206735)) (lf 3449251) (lf 139646433181736))))) (node (node (node (node (node (lf 155653) (lf 1144050653250650152) (lf 155653) (lf 155653)) (node (lf 90068884532267569981440010) (lf 1103496267042521096) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5839167571) (lf 882806692369694746) (lf 5839167571) (lf 5839167571)) (lf 3227913)) (node (node (lf 702640716170477700) (lf 126457259802696) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12550824099) (lf 1130517865746268182) (lf 12550824099) (lf 12550824099)) (lf 140202833862815) (lf 3490125)) (node (node (lf 10256777044239291965446) (lf 9371810782835944980538) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 96114251522628260181950494) (lf 1130534359763107882) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 61030076801099) (lf 3408255)) (node (node (lf 12953313437) (lf 9371954912317672259668) (lf 12953313437) (lf 12953313437)) (node (lf 15436677314) (lf 7969741112153366380552) (lf 15436677314) (lf 15436677314)) (lf 8523800679) (lf 1117015862219309152))) (node (node (node (lf 1597579) (lf 837764095804915756) (lf 1597579) (lf 1597579)) (node (lf 97318390292621) (lf 1103473177566429196) (lf 97318390292621) (lf 97318390292621)) (node (lf 9003002018649834291348) (lf 855785095410728998) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3211543)) (node (node (lf 1433739) (lf 868438) (lf 1433739) (lf 1433739)) (node (lf 135802505339063) (lf 1130517866014703642) (lf 135802505339063) (lf 135802505339063)) (lf 15101321425) (lf 3408225)) (node (node (lf 1777849) (lf 1116994970223067194) (lf 1777849) (lf 1777849)) (node (lf 140200551833759) (lf 114361558278224) (lf 140200551833759) (lf 140200551833759)) (lf 13503584176538449985582) (lf 100059182333963)) (node (node (lf 1335331) (lf 136347495776342) (lf 1335331) (lf 1335331)) (node (lf 14564270217) (lf 6272559594774731063308) (lf 14564270217) (lf 14564270217)) (lf 1693419988264583256) (lf 1035922479140667432))) (node (node (node (lf 10000375941) (lf 109963377180726) (lf 10000375941) (lf 10000375941)) (node (lf 7449485359) (lf 1130534357749841932) (lf 7449485359) (lf 7449485359)) (node (lf 123709622493385) (lf 936853188446388286) (lf 123709622493385) (lf 123709622493385)) (lf 3522857)) (node (node (lf 14026940557) (lf 136354743648356) (lf 14026940557) (lf 14026940557)) (node (lf 16711688377) (lf 1103496268921569316) (lf 16711688377) (lf 16711688377)) (lf 13134604253569890156580) (lf 3391851)) (node (node (lf 837756402512576650) (lf 954873079279550536) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 869299194305118384) (lf 1130534361105285182) (lf 869299194305118384) (lf 869299194305118384)) (lf 130857723101360) (lf 12483387450)) (node (node (lf 125905692565667) (lf 1144050653250650218) (lf 125905692565667) (lf 125905692565667)) (node (lf 5436432397) (lf 828752500785184780) (lf 5436432397) (lf 5436432397)) (lf 1941693) (lf 864791188308672552))) (node (node (node (lf 1138699) (lf 136351925076026) (lf 1138699) (lf 1138699)) (node (lf 16040583343) (lf 1103500665894404116) (lf 16040583343) (lf 16040583343)) (lf 1558297154224209946) (lf 3391803)) (node (node (lf 12013723795) (lf 8265006136212335362102) (lf 12013723795) (lf 12013723795)) (node (lf 9224227823600260169882) (lf 1103500667102363686) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 16040911015) (lf 3408249)) (node (node (lf 4228112411) (lf 1008916274808094792) (lf 4228112411) (lf 4228112411)) (node (lf 6778593349) (lf 1103503968455868496) (lf 6778593349) (lf 6778593349)) (lf 2056371) (lf 1035930178205564986)) (node (node (lf 100067236438178) (lf 1130485978969063432) (lf 100067236438178) (lf 100067236438178)) (node (lf 16040730831) (lf 7674755343157132083220) (lf 16040730831) (lf 16040730831)) (lf 1148555359906676926) (lf 1026930672914726952)))) (node (node (node (node (lf 155659) (lf 116559775957036) (lf 155659) (lf 155659)) (node (lf 783720904639398026) (lf 1103503963624030216) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14295916691) (lf 8191210137324945391642) (lf 14295916691) (lf 14295916691)) (lf 3178765)) (node (node (lf 253969) (lf 14227783764) (lf 253969) (lf 253969)) (node (lf 34638307680295) (lf 1130534358420930582) (lf 34638307680295) (lf 34638307680295)) (lf 1144037465621381278) (lf 3424597)) (node (node (lf 100066162565266) (lf 8412616119798322495546) (lf 100066162565266) (lf 100066162565266)) (node (lf 140200686117051) (lf 1103492971191943216) (lf 140200686117051) (lf 140200686117051)) (lf 1630363545429098570) (lf 3539327)) (node (node (lf 15101075615) (lf 126450683035734) (lf 15101075615) (lf 15101075615)) (node (lf 48933703852101) (lf 909828288926007304) (lf 48933703852101) (lf 48933703852101)) (lf 7986798647) (lf 109961632350236))) (node (node (node (lf 873787397950750852) (lf 9371846803936382615596) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 97318390243469) (lf 134702523580428) (lf 97318390243469) (lf 97318390243469)) (node (lf 12618104422856315822162) (lf 972878685722574886) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 3162395)) (node (node (lf 1695919) (lf 15301640282) (lf 1695919) (lf 1695919)) (node (lf 105015642841239) (lf 1130534358689366042) (lf 105015642841239) (lf 105015642841239)) (lf 1013431976714764496) (lf 3539297)) (node (node (lf 50031738724379) (lf 1144016568390074426) (lf 50031738724379) (lf 50031738724379)) (node (lf 9371810785588751483038) (lf 134705074077790) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 16040911023) (lf 136348770959400)) (node (node (lf 3422904355) (lf 1144037459110920282) (lf 3422904355) (lf 3422904355)) (node (lf 14027399305) (lf 7231790286609372577804) (lf 14027399305) (lf 14027399305)) (lf 16711884985) (lf 12885426216))) (node (node (node (lf 13221666949) (lf 123157516910646) (lf 13221666949) (lf 13221666949)) (node (lf 4228243495) (lf 1103473178103300116) (lf 4228243495) (lf 4228243495)) (node (lf 14564368585) (lf 999906881764573252) (lf 14564368585) (lf 14564368585)) (lf 3260715)) (node (node (lf 1450129) (lf 139653412798566) (lf 1450129) (lf 1450129)) (node (lf 34638576050203) (lf 1130534359360454692) (lf 34638576050203) (lf 34638576050203)) (lf 15906676901) (lf 3285391)) (node (node (lf 10537361557) (lf 1008916274136924232) (lf 10537361557) (lf 10537361557)) (node (lf 6644392003) (lf 1103503967650562116) (lf 6644392003) (lf 6644392003)) (lf 811091) (lf 868363)) (node (node (lf 1026915284114751620) (lf 138000118751274) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 182523896823820) (lf 7010528436916257636364) (lf 182523896823820) (lf 182523896823820)) (lf 69826975227999) (lf 864793387331960872))) (node (node (node (lf 614411) (lf 12885639232) (lf 614411) (lf 614411)) (node (lf 91880723694654925561987088) (lf 1130493676490096662) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 14832803997) (lf 3309887)) (node (node (lf 1220629) (lf 1144014369366655030) (lf 1220629) (lf 1220629)) (node (lf 12953559213) (lf 1130500274902138922) (lf 12953559213) (lf 12953559213)) (lf 15504007335) (lf 3539321)) (node (node (lf 6375858207) (lf 1026930673317609544) (lf 6375858207) (lf 6375858207)) (node (lf 125908377215173) (lf 1130525566756962392) (lf 125908377215173) (lf 125908377215173)) (lf 9224480056518695862450) (lf 109960491778120)) (node (node (lf 1035927981531652258) (lf 1103473177297993736) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1827023) (lf 828752501456273430) (lf 1827023) (lf 1827023)) (lf 3219847) (lf 1026937269984591912)))) (node (node (node (node (lf 548899) (lf 125355869110316) (lf 548899) (lf 548899)) (node (lf 1417261) (lf 1103463281961631756) (lf 1417261) (lf 1417261)) (node (lf 12544308436063486623812) (lf 882806693040783396) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3162383)) (node (node (lf 647199) (lf 126458065109076) (lf 647199) (lf 647199)) (node (lf 65425170161703) (lf 1130500273828397082) (lf 65425170161703) (lf 65425170161703)) (lf 53332690018385) (lf 3359067)) (node (node (lf 1777815) (lf 1008908577555529786) (lf 1777815) (lf 1777815)) (node (lf 140200686117039) (lf 1103500667773452336) (lf 140200686117039) (lf 140200686117039)) (lf 1941677) (lf 819740903416971292)) (node (node (lf 12953297041) (lf 1026943867054456918) (lf 12953297041) (lf 12953297041)) (node (lf 1477229061658452036) (lf 7453367386077380771848) (lf 1477229061658452036) (lf 1477229061658452036)) (lf 16712130743) (lf 9371765730346996776988))) (node (node (node (lf 2483101701) (lf 94565114265644) (lf 2483101701) (lf 2483101701)) (node (lf 8707655931444491223180) (lf 1103492968776024076) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 66526426882133) (lf 7969876236634862157862) (lf 66526426882133) (lf 66526426882133)) (lf 3293467)) (node (node (lf 3288473613) (lf 17046683738) (lf 3288473613) (lf 3288473613)) (node (lf 9076653869361651925158) (lf 1103478676735262756) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15504023779) (lf 3457381)) (node (node (lf 85232590957989897477251082) (lf 1144019866924826688) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 175926223028272) (lf 1130511271360757822) (lf 175926223028272) (lf 175926223028272)) (lf 1144045712428351662) (lf 900814492802809900)) (node (node (lf 12013838499) (lf 136347495776346) (lf 12013838499) (lf 12013838499)) (node (lf 58829979639883) (lf 8191020978444014092300) (lf 58829979639883) (lf 58829979639883)) (lf 3113076) (lf 737320))) (node (node (node (lf 319495) (lf 136351656640566) (lf 319495) (lf 319495)) (node (lf 11879702695) (lf 134702523645972) (lf 11879702695) (lf 11879702695)) (node (lf 16711885001) (lf 972891881070067792) (lf 16711885001) (lf 16711885001)) (lf 3178801)) (node (node (lf 1543675923) (lf 7084387493895012302902) (lf 1543675923) (lf 1543675923)) (node (lf 105016045559979) (lf 134702523793446) (lf 105016045559979) (lf 105016045559979)) (lf 61029808365607) (lf 3359091)) (node (node (lf 121506572230797) (lf 1117002666804428872) (lf 121506572230797) (lf 121506572230797)) (node (lf 15235326147) (lf 1130517869235929162) (lf 15235326147) (lf 15235326147)) (lf 2007267) (lf 837769595577647158)) (node (node (lf 30239724216359) (lf 138002266234954) (lf 30239724216359) (lf 30239724216359)) (node (lf 6376005711) (lf 909828289194442764) (lf 6376005711) (lf 6376005711)) (lf 1720444884563640382) (lf 1116994970222805032))) (node (node (node (lf 1663115) (lf 12885770304) (lf 1663115) (lf 1663115)) (node (lf 11879702701) (lf 1130500273559961622) (lf 11879702701) (lf 11879702701)) (lf 69825498701915) (lf 3440961)) (node (node (lf 10182981046450943836164) (lf 9371954895824997842998) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 35738356244535) (lf 1103489672254357546) (lf 35738356244535) (lf 35738356244535)) (lf 1892581) (lf 3391869)) (node (node (lf 1826975) (lf 9372062992111659581512) (lf 1826975) (lf 1826975)) (node (lf 1026930679425286276) (lf 7231754255613330292744) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 2040053) (lf 123154631229526)) (node (node (lf 26940786647049) (lf 1130500272620437512) (lf 26940786647049) (lf 26940786647049)) (node (lf 6510223433) (lf 8191210135125922136086) (lf 6510223433) (lf 6510223433)) (lf 3293443) (lf 136347495612456)))) (node (node (node (node (lf 1335429) (lf 139649520484396) (lf 1335429) (lf 1335429)) (node (lf 26941055082509) (lf 1103466580496564236) (lf 26941055082509) (lf 26941055082509)) (node (lf 9003002018649834406084) (lf 1071957877390688292) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3293455)) (node (node (lf 1302673) (lf 737366) (lf 1302673) (lf 1302673)) (node (lf 105015777091763) (lf 1103489671180615706) (lf 105015777091763) (lf 105015777091763)) (lf 193520556769360) (lf 3490139)) (node (node (lf 1777813) (lf 1008908577555562554) (lf 1777813) (lf 1777813)) (node (lf 140200551866551) (lf 138001461477438) (lf 140200551866551) (lf 140200551866551)) (lf 61030076833871) (lf 85771235967004)) (node (node (lf 1843345) (lf 1035953265466703958) (lf 1843345) (lf 1843345)) (node (lf 14564335817) (lf 5534689831825006821388) (lf 14564335817) (lf 14564335817)) (lf 1144050661371723958) (lf 11543085096))) (node (node (node (lf 4630814725) (lf 1116987273641803820) (lf 4630814725) (lf 4630814725)) (node (lf 1433647) (lf 1103500665357533196) (lf 1433647) (lf 1433647)) (node (lf 53332287332425) (lf 8781505956480817807402) (lf 53332287332425) (lf 53332287332425)) (lf 3260711)) (node (node (lf 5436219409) (lf 136354475212896) (lf 5436219409) (lf 5436219409)) (node (lf 9076653868811560468630) (lf 1130507971080994852) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1876069) (lf 3408231)) (node (node (lf 6862900449933387776138) (lf 954873078205808712) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115691389105) (lf 1103500668712976446) (lf 106115691389105) (lf 106115691389105)) (lf 16040730801) (lf 1035922481624170540)) (node (node (lf 12013887651) (lf 9372063005305799114848) (lf 12013887651) (lf 12013887651)) (node (lf 13826089098) (lf 7453160222693544607756) (lf 13826089098) (lf 13826089098)) (lf 2007277) (lf 868392))) (node (node (node (lf 9740205138888510980100) (lf 12482953274) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12819226795) (lf 1103492969312894996) (lf 12819226795) (lf 12819226795)) (node (lf 52232909840411) (lf 8191327260602071187536) (lf 52232909840411) (lf 52232909840411)) (lf 3359031)) (node (node (lf 5570256915) (lf 837769593363054646) (lf 5570256915) (lf 5570256915)) (node (lf 9224227824150620029098) (lf 1103492970520854566) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1612353544697692198) (lf 3506547)) (node (node (lf 121506572181645) (lf 1117002666804461640) (lf 121506572181645) (lf 121506572181645)) (node (lf 14161633475) (lf 1130525565817438282) (lf 14161633475) (lf 14161633475)) (lf 2023651) (lf 1116992772475125814)) (node (node (lf 88859811084653856798556166) (lf 1130480481410842632) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7449862223) (lf 8191327223218675843084) (lf 7449862223) (lf 7449862223)) (lf 140203773386943) (lf 1116998268757737512))) (node (node (node (lf 80999653353768227677749252) (lf 13422477384) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1466419) (lf 1103489670912180246) (lf 1466419) (lf 1466419)) (lf 69825364451359) (lf 3490121)) (node (node (lf 1237015) (lf 7379562422871689527354) (lf 1237015) (lf 1237015)) (node (lf 34638576148511) (lf 1103500667370799146) (lf 34638576148511) (lf 34638576148511)) (lf 2040037) (lf 3506557)) (node (node (lf 12819095703) (lf 1117009263874228308) (lf 12819095703) (lf 12819095703)) (node (lf 13893181635) (lf 828752500516749320) (lf 13893181635) (lf 13893181635)) (lf 8523817079) (lf 123154631229530)) (node (node (lf 58827831894059) (lf 1103489669972656136) (lf 58827831894059) (lf 58827831894059)) (node (lf 15101206729) (lf 828752501724708890) (lf 15101206729) (lf 15101206729)) (lf 3547567) (lf 1117015860944044072))))) (node (node (node (node (node (lf 286725) (lf 100067101294636) (lf 286725) (lf 286725)) (node (lf 96218878664867) (lf 1130517864806744072) (lf 96218878664867) (lf 96218878664867)) (node (lf 6107603027) (lf 909828290133966874) (lf 6107603027) (lf 6107603027)) (lf 3260681)) (node (node (lf 774698310208405636) (lf 13422641224) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12550824083) (lf 1103500666028621846) (lf 12550824083) (lf 12550824083)) (lf 139653010940110) (lf 3342673)) (node (node (lf 84023517546408279781031942) (lf 7822320309438543102010) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115691405495) (lf 138001058758704) (lf 106115691405495) (lf 106115691405495)) (lf 61030076801067) (lf 3441023)) (node (node (lf 15100797085) (lf 9150611997831264501844) (lf 15100797085) (lf 15100797085)) (node (lf 15436726472) (lf 828759097586614280) (lf 15436726472) (lf 15436726472)) (lf 8523800663) (lf 136348770959466))) (node (node (node (lf 1335443) (lf 864785693569187884) (lf 1335443) (lf 1335443)) (node (lf 103915460059301) (lf 1130494775330652172) (lf 103915460059301) (lf 103915460059301)) (node (lf 52232775720983) (lf 882806693175001126) (lf 52232775720983) (lf 52232775720983)) (lf 3227927)) (node (node (lf 1695883) (lf 16643981398) (lf 1695883) (lf 1695883)) (node (lf 101717107859607) (lf 1103500666297057306) (lf 101717107859607) (lf 101717107859607)) (lf 15101305049) (lf 3440993)) (node (node (lf 972878684649324680) (lf 1144016568389943354) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 7084410014100092207262) (lf 134704134553680) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 13503584176538181550126) (lf 102263909990440)) (node (node (lf 2617548835) (lf 1144050653250650198) (lf 2617548835) (lf 2617548835)) (node (lf 1646729) (lf 6493920523659648335884) (lf 1646729) (lf 1646729)) (lf 206716307144792) (lf 94565113888808))) (node (node (node (lf 11074117765) (lf 116560447045686) (lf 11074117765) (lf 11074117765)) (node (lf 3154468903) (lf 1103464382010146836) (lf 3154468903) (lf 3154468903)) (node (lf 136904298930389) (lf 909834889216999492) (lf 136904298930389) (lf 136904298930389)) (lf 3162411)) (node (node (lf 1187977) (lf 139653278580836) (lf 1187977) (lf 1187977)) (node (lf 136352328261814) (lf 1130517866685792292) (lf 136352328261814) (lf 136352328261814)) (lf 1603345245796859940) (lf 3441003)) (node (node (lf 1286173) (lf 9150539933640156676168) (lf 1286173) (lf 1286173)) (node (lf 1597507) (lf 1103492972534120516) (lf 1597507) (lf 1597507)) (lf 974947) (lf 13422911560)) (node (node (lf 125905692565637) (lf 137999045009434) (lf 125905692565637) (lf 125905692565637)) (node (lf 5033730061) (lf 6272640659568023879692) (lf 5033730061) (lf 5033730061)) (lf 1810621) (lf 900819985864507432))) (node (node (node (lf 106507) (lf 139650460008506) (lf 106507) (lf 106507)) (node (lf 8781505959783715651750) (lf 1130525562193559572) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1558295504352788506) (lf 3522875)) (node (node (lf 12013756563) (lf 864791191127326774) (lf 12013756563) (lf 12013756563)) (node (lf 12953559227) (lf 1130522264866586662) (lf 12953559227) (lf 12953559227)) (lf 16577781927) (lf 3424633)) (node (node (lf 6375596059) (lf 9150593976835685220424) (lf 6375596059) (lf 6375596059)) (node (lf 55531042054213) (lf 1130525566220091472) (lf 55531042054213) (lf 55531042054213)) (lf 1859795) (lf 102263910383674)) (node (node (lf 126455515504802) (lf 1130488177992351752) (lf 126455515504802) (lf 126455515504802)) (node (lf 1695947) (lf 828747003898052630) (lf 1695947) (lf 1695947)) (lf 9408965512754617893054) (lf 1035937872303685672)))) (node (node (node (node (lf 286731) (lf 11543429164) (lf 286731) (lf 286731)) (node (lf 837765199746654346) (lf 1130525561388253192) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 116562394103954) (lf 828753601907441700) (lf 116562394103954) (lf 116562394103954)) (lf 3195149)) (node (node (lf 647185) (lf 14227816532) (lf 647185) (lf 647185)) (node (lf 34638307680279) (lf 1130493676758532122) (lf 34638307680279) (lf 34638307680279)) (lf 1144037465621381278) (lf 3473749)) (node (node (lf 1237141) (lf 8486403096093294919738) (lf 1237141) (lf 1237141)) (node (lf 106115691372719) (lf 1130514568956166192) (lf 106115691372719) (lf 106115691372719)) (lf 1630363545429098538) (lf 102263909990407)) (node (node (lf 1286289) (lf 7114276950) (lf 1286289) (lf 1286289)) (node (lf 44535120437257) (lf 936849886690279432) (lf 44535120437257) (lf 44535120437257)) (lf 7986667575) (lf 10469687324))) (node (node (node (lf 1089541) (lf 954857684774584364) (lf 1089541) (lf 1089541)) (node (lf 103915728511117) (lf 138001058463756) (lf 103915728511117) (lf 103915728511117)) (node (lf 1777753) (lf 999900283486847014) (lf 1777753) (lf 1777753)) (lf 3195163)) (node (node (lf 927837191354318986) (lf 15435874394) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 100617327796375) (lf 1103473179177041956) (lf 100617327796375) (lf 100617327796375)) (lf 6913040483) (lf 3375461)) (node (node (lf 50031738740763) (lf 900825484362317888) (lf 50031738740763) (lf 50031738740763)) (node (lf 9371810785588483047582) (lf 138003608961118) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 17114718415) (lf 819749699509993516)) (node (node (lf 6644129827) (lf 1117018059967332442) (lf 6644129827) (lf 6644129827)) (node (lf 1663051) (lf 7453151215494289850380) (lf 1663051) (lf 1663051)) (lf 1121531563521802424) (lf 13422362664))) (node (node (node (lf 13221798021) (lf 125356540198966) (lf 13221798021) (lf 13221798021)) (node (lf 7449468967) (lf 1130494775867523092) (lf 7449468967) (lf 7449468967)) (node (lf 16711885013) (lf 1071964475802632260) (lf 16711885013) (lf 16711885013)) (lf 3309867)) (node (node (lf 1712273) (lf 16643981418) (lf 1712273) (lf 1712273)) (node (lf 32439015923739) (lf 1130496976098770982) (lf 32439015923739) (lf 32439015923739)) (lf 15369543845) (lf 3309935)) (node (node (lf 10537361549) (lf 1026930672914841672) (lf 10537361549) (lf 10537361549)) (node (lf 1614019) (lf 1103512763743715396) (lf 1614019) (lf 1614019)) (lf 811059) (lf 1138794)) (node (node (lf 125355399856260) (lf 138000521404464) (lf 125355399856260) (lf 125355399856260)) (node (lf 182524299477004) (lf 7453250294686092181516) (lf 182524299477004) (lf 182524299477004)) (lf 69826975227967) (lf 900822184887795752))) (node (node (node (lf 1155211) (lf 123158187999296) (lf 1155211) (lf 1155211)) (node (lf 11215841098488869093392) (lf 1103473178237517846) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 123160135106716) (lf 3350935)) (node (node (lf 46731190509587) (lf 1008906378532306998) (lf 46731190509587) (lf 46731190509587)) (node (lf 12953559197) (lf 134702523826218) (lf 12953559197) (lf 12953559197)) (lf 16577847527) (lf 3187075)) (node (node (lf 1302683) (lf 9150611991234194735176) (lf 1302683) (lf 1302683)) (node (lf 125908377182341) (lf 1130534362850115672) (lf 125908377182341) (lf 125908377182341)) (lf 991349) (lf 116557561380948)) (node (node (lf 26940786663461) (lf 1130494775062216712) (lf 26940786663461) (lf 26940786663461)) (node (lf 1958095) (lf 828753600967917590) (lf 1958095) (lf 1958095)) (lf 3227907) (lf 1117009263874179112)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126455380754476) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055131685) (lf 1130484879725854732) (lf 26941055131685) (lf 26941055131685)) (node (lf 12544308436063486623764) (lf 909828290805055524) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3211535)) (node (node (lf 647215) (lf 14227947604) (lf 647215) (lf 647215)) (node (lf 65425170161687) (lf 134702523695130) (lf 65425170161687) (lf 65425170161687)) (lf 1585320401457315920) (lf 3391835)) (node (node (lf 14564139159) (lf 102261695627322) (lf 14564139159) (lf 14564139159)) (node (lf 140200686117023) (lf 1130525564072607792) (lf 140200686117023) (lf 140200686117023)) (lf 15906676909) (lf 900805696709787676)) (node (node (lf 15100780689) (lf 123152416637014) (lf 15100780689) (lf 15100780689)) (node (lf 14027399365) (lf 7674728314962298044424) (lf 14027399365) (lf 14027399365)) (lf 17114783975) (lf 8486403079600620503068))) (node (node (node (lf 4630585349) (lf 1116987273641672748) (lf 4630585349) (lf 4630585349)) (node (lf 8707709976289488486540) (lf 1130514566540247052) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 53332287348809) (lf 7969930279830390702118) (lf 53332287348809) (lf 53332287348809)) (lf 3522845)) (node (node (lf 5435957261) (lf 125359358771296) (lf 5435957261) (lf 5435957261)) (node (lf 9076653869361651925142) (lf 1130500274499485732) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15369789635) (lf 3506533)) (node (node (lf 85232590957989897410068490) (lf 1116998268758081600) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 175926223028272) (lf 1103492972131467326) (lf 175926223028272) (lf 175926223028272)) (lf 1958125) (lf 954857688331354156)) (node (node (lf 11476983971) (lf 139646433312858) (lf 11476983971) (lf 11476983971)) (node (lf 58829979607107) (lf 8781316788803793485836) (lf 58829979607107) (lf 58829979607107)) (lf 2056429) (lf 15033172008))) (node (node (node (lf 1122313) (lf 139650191573046) (lf 1122313) (lf 1122313)) (node (lf 12819243183) (lf 1103486372243030036) (lf 12819243183) (lf 12819243183)) (node (lf 1117015867454554312) (lf 999913478834339920) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3211569)) (node (node (lf 1812111379) (lf 7379535399074901999670) (lf 1812111379) (lf 1812111379)) (node (lf 105015911276715) (lf 138001058676774) (lf 105015911276715) (lf 105015911276715)) (lf 65428391780391) (lf 3391859)) (node (node (lf 10537312397) (lf 1144024264971305032) (lf 10537312397) (lf 10537312397)) (node (lf 1663171) (lf 1103500669518282826) (lf 1663171) (lf 1663171)) (lf 2007251) (lf 864791188308672523)) (node (node (lf 56628540153895) (lf 138003608412254) (lf 56628540153895) (lf 56628540153895)) (node (lf 7449747535) (lf 936849886958714892) (lf 7449747535) (lf 7449747535)) (lf 1720444884563509310) (lf 1144016568389681192))) (node (node (node (lf 1155085) (lf 136352327729216) (lf 1155085) (lf 1155085)) (node (lf 12953460909) (lf 134702523662358) (lf 12953460909) (lf 12953460909)) (lf 69825498701911) (lf 3522881)) (node (node (lf 10537312403) (lf 1026920777712959542) (lf 10537312403) (lf 10537312403)) (node (lf 69823350956091) (lf 1130511270018580522) (lf 69823350956091) (lf 69823350956091)) (lf 15504023753) (lf 3416479)) (node (node (lf 10671579287) (lf 1008922871206690900) (lf 10671579287) (lf 10671579287)) (node (lf 8412670170696942895236) (lf 7453115184498247565320) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 2007269) (lf 126453166162006)) (node (node (lf 1333091880732508196) (lf 134702523547656) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 12396644407632502259728) (lf 7453367393773962166294) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3318163) (lf 7114276904)))) (node (node (node (node (lf 1597573) (lf 9371765739143089799212) (lf 1597573) (lf 1597573)) (node (lf 1351106279510409228) (lf 1130488178260787212) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 9003002018649834406036) (lf 7453367401470543560740) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3195157)) (node (node (lf 1433745) (lf 15033172054) (lf 1433745) (lf 1433745)) (node (lf 101717107957927) (lf 1130511268944838682) (lf 101717107957927) (lf 101717107957927)) (lf 15101321437) (lf 3277151)) (node (node (lf 12416360585) (lf 1026922976333479994) (lf 12416360585) (lf 12416360585)) (node (lf 140200551866543) (lf 134703329247300) (lf 140200551866543) (lf 140200551866543)) (lf 69826438324303) (lf 94560953106439)) (node (node (lf 1843393) (lf 1117018059967332438) (lf 1843393) (lf 1843393)) (node (lf 1712329) (lf 5682263784414951669772) (lf 1712329) (lf 1712329)) (lf 2039929) (lf 837764092583575592))) (node (node (node (lf 9463472261) (lf 1144008871808679980) (lf 9463472261) (lf 9463472261)) (node (lf 3288719403) (lf 1103503963892465676) (lf 3288719403) (lf 3288719403)) (node (lf 66526963769429) (lf 936849889374634032) (lf 66526963769429) (lf 66526963769429)) (lf 3309863)) (node (node (lf 9731940489) (lf 139653010145376) (lf 9731940489) (lf 9731940489)) (node (lf 12953526455) (lf 1103489671851704356) (lf 12953526455) (lf 12953526455)) (lf 1603345245797105732) (lf 3424615)) (node (node (lf 711654513434574986) (lf 8265096218100487585864) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 12953575609) (lf 1130522266477199422) (lf 12953575609) (lf 12953575609)) (lf 1941713) (lf 94567328989228)) (node (node (lf 15235113123) (lf 1117018059967381604) (lf 15235113123) (lf 15235113123)) (node (lf 13624688778) (lf 7674521151578461880332) (lf 13624688778) (lf 13624688778)) (lf 2007261) (lf 16643981352))) (node (node (node (lf 79791760605864921497911300) (lf 12482986042) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16040452267) (lf 1130514567077117972) (lf 16040452267) (lf 16040452267)) (lf 50033349713947) (lf 3408183)) (node (node (lf 10134659219) (lf 9150422830154240180278) (lf 10134659219) (lf 10134659219)) (node (lf 9224227824150620029082) (lf 1130514568285077542) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1892579) (lf 3539315)) (node (node (lf 8117414155484147122316) (lf 1144024264971337800) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15235375299) (lf 1103512764146368586) (lf 15235375299) (lf 15235375299)) (lf 2023635) (lf 900822189384204346)) (node (node (lf 88859811120682653817520134) (lf 1103463281693196296) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14027448523) (lf 828753600833699860) (lf 14027448523) (lf 14027448523)) (lf 1148555360443678942) (lf 1144019866924613672))) (node (node (node (lf 95118293082253) (lf 13422510152) (lf 95118293082253) (lf 95118293082253)) (node (lf 3959873587) (lf 1103492969447112726) (lf 3959873587) (lf 3959873587)) (lf 105785658228184424664121374) (lf 3162443)) (node (node (lf 10256632915856606773254) (lf 864793388808405050) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 69823216705591) (lf 1130522265135022122) (lf 69823216705591) (lf 69823216705591)) (lf 1876169) (lf 3539325)) (node (node (lf 14966579351) (lf 8412724220483030745172) (lf 14966579351) (lf 14966579351)) (node (lf 15503843529) (lf 828753600028393480) (lf 15503843529) (lf 15503843529)) (lf 8121147495) (lf 9329000538)) (node (node (lf 58827831861283) (lf 1130511267736879112) (lf 58827831861283) (lf 58827831861283)) (node (lf 14027399313) (lf 828753601236353050) (lf 14027399313) (lf 14027399313)) (lf 3383707) (lf 1117018059967332392))))) (node (node (node (node (node (lf 548869) (lf 105564659515436) (lf 548869) (lf 548869)) (node (lf 102816082665643) (lf 1103500665089097736) (lf 102816082665643) (lf 102816082665643)) (node (lf 6107619411) (lf 936849887898239002) (lf 6107619411) (lf 6107619411)) (lf 3293449)) (node (node (lf 774704907479523466) (lf 136352864600136) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 837769598262853778) (lf 1130525562327777302) (lf 837769598262853778) (lf 837769598262853778)) (lf 123160269275294) (lf 3375445)) (node (node (lf 10671546515) (lf 900822185827434554) (lf 10671546515) (lf 10671546515)) (node (lf 106115691405487) (lf 1130507971886301232) (lf 106115691405487) (lf 106115691405487)) (lf 61030076604459) (lf 3473791)) (node (node (lf 1581215) (lf 9372062998708729348180) (lf 1581215) (lf 1581215)) (node (lf 15436726466) (lf 855785093397463048) (lf 15436726466) (lf 15436726466)) (lf 8523800631) (lf 774704900767809564))) (node (node (node (lf 1597587) (lf 7822320301741961707564) (lf 1597587) (lf 1597587)) (node (lf 95119232770189) (lf 1130496974353940492) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232641470487) (lf 909828290939273254) (lf 52232641470487) (lf 52232641470487)) (lf 3277079)) (node (node (lf 1433759) (lf 17046683734) (lf 1433759) (lf 1433759)) (node (lf 135802102669479) (lf 1130522264061280282) (lf 135802102669479) (lf 135802102669479)) (lf 15101305041) (lf 3490145)) (node (node (lf 1269787) (lf 1008908578226700346) (lf 1269787) (lf 1269787)) (node (lf 9371810785588751548590) (lf 138002669437008) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 17114718439) (lf 126453166161960)) (node (node (lf 2885984291) (lf 1035951066443415642) (lf 2885984291) (lf 2885984291)) (node (lf 114912455598217) (lf 828743704692031500) (lf 114912455598217) (lf 114912455598217)) (lf 16712130777) (lf 1144008871808172072))) (node (node (node (lf 13221601413) (lf 12214517814) (lf 13221601413) (lf 13221601413)) (node (lf 4228243499) (lf 1103466581033435156) (lf 4228243499) (lf 4228243499)) (node (lf 15101272277) (lf 936856486981271620) (lf 15101272277) (lf 15101272277)) (lf 3195179)) (node (node (lf 11879456905) (lf 15435907174) (lf 11879456905) (lf 11879456905)) (node (lf 1531963) (lf 1103500666968145956) (lf 1531963) (lf 1531963)) (lf 15369789637) (lf 3457387)) (node (node (lf 15944730714125) (lf 9371900862525073948744) (lf 15944730714125) (lf 15944730714125)) (node (lf 5033730115) (lf 1103496271069052996) (lf 5033730115) (lf 5033730115)) (lf 974931) (lf 15301640203)) (node (node (lf 94569074278532) (lf 137999716098084) (lf 94569074278532) (lf 94569074278532)) (node (lf 5436383245) (lf 828753600296828940) (lf 5436383245) (lf 5436383245)) (lf 1126034063100707004) (lf 1116992771199516712))) (node (node (node (lf 221195) (lf 109964048269376) (lf 221195) (lf 221195)) (node (lf 1450033) (lf 1130534358286712852) (lf 1450033) (lf 1450033)) (lf 15101305045) (lf 3244351)) (node (node (lf 14161240211) (lf 9371810780636921724982) (lf 14161240211) (lf 14161240211)) (node (lf 12685107373) (lf 1130525563401519142) (lf 12685107373) (lf 12685107373)) (lf 1892519) (lf 3449251)) (node (node (lf 4228112407) (lf 9371954905720602493000) (lf 4228112407) (lf 4228112407)) (node (lf 6778691653) (lf 1103512764549021776) (lf 6778691653) (lf 6778691653)) (lf 1859763) (lf 1144016569262653498)) (node (node (lf 126456052375714) (lf 1103472077786349576) (lf 126456052375714) (lf 126456052375714)) (node (lf 14966972619) (lf 7010456384819777716246) (lf 14966972619) (lf 14966972619)) (lf 3187075) (lf 116554004594728)))) (node (node (node (node (lf 286739) (lf 11543461932) (lf 286739) (lf 286739)) (node (lf 837764100167843978) (lf 1130534357481406472) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1744981) (lf 828759099465662500) (lf 1744981) (lf 1744981)) (lf 3244301)) (node (node (lf 253963) (lf 123159530176596) (lf 253963) (lf 253963)) (node (lf 30239992635415) (lf 1130494776270176282) (lf 30239992635415) (lf 30239992635415)) (lf 139652943691934) (lf 3490133)) (node (node (lf 1237129) (lf 9150485882748046737466) (lf 1237129) (lf 1237129)) (node (lf 106115691372703) (lf 1103496269726875696) (lf 106115691372703) (lf 106115691372703)) (lf 1630361895557480490) (lf 774704907143184412)) (node (node (lf 1581213) (lf 136347495645270) (lf 1581213) (lf 1581213)) (node (lf 48933166948361) (lf 972878683709308936) (lf 48933166948361) (lf 48933166948361)) (lf 17114800375) (lf 136349911810076))) (node (node (node (lf 872488965) (lf 1116987273641639980) (lf 872488965) (lf 872488965)) (node (lf 6936768500368374268044) (lf 1130507969470382092) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 53332287348821) (lf 1071957877524906022) (lf 53332287348821) (lf 53332287348821)) (lf 3244315)) (node (node (lf 1187857) (lf 868442) (lf 1187857) (lf 1187857)) (node (lf 105015642742935) (lf 1130494776941264932) (lf 105015642742935) (lf 105015642742935)) (lf 7181475939) (lf 3391845)) (node (node (lf 85231410240267290920763402) (lf 8486403099391829803072) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9371806279240076607646) (lf 134706147819630) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 17114718383) (lf 837764092583575559)) (node (node (lf 11208532131) (lf 1144039658134208602) (lf 11208532131) (lf 11208532131)) (node (lf 6107521091) (lf 7674512144379207122956) (lf 6107521091) (lf 6107521091)) (lf 2089211) (lf 14227767336))) (node (node (node (lf 73735) (lf 126456051843126) (lf 73735) (lf 73735)) (node (lf 7449600047) (lf 1103475377126588436) (lf 7449600047) (lf 7449600047)) (node (lf 15101272265) (lf 936859785516154954) (lf 15101272265) (lf 15101272265)) (lf 3326251)) (node (node (lf 14027202705) (lf 17046683754) (lf 14027202705) (lf 14027202705)) (node (lf 1414164371814629418) (lf 1103478676869480486) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 9003074083391570215076) (lf 3342703)) (node (node (lf 14832345243) (lf 1035937872303800392) (lf 14832345243) (lf 14832345243)) (node (lf 13624713411) (lf 1130534361507938372) (lf 13624713411) (lf 13624713411)) (lf 13651122103079349665842) (lf 16643981323)) (node (node (lf 125355869642884) (lf 138001460928574) (lf 125355869642884) (lf 125355869642884)) (node (lf 1695823) (lf 7674638245168773726220) (lf 1695823) (lf 1695823)) (lf 69826438225983) (lf 102260621656104))) (node (node (node (lf 1269899) (lf 125357211287616) (lf 1269899) (lf 1269899)) (node (lf 11215908654132681342992) (lf 1130494776001740822) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 1826911) (lf 3375425)) (node (node (lf 46731190509573) (lf 1116992771199811638) (lf 46731190509573) (lf 46731190509573)) (node (lf 12684992669) (lf 138001058709546) (lf 12684992669) (lf 12684992669)) (lf 16040911015) (lf 3219847)) (node (node (lf 1302679) (lf 1035937872572366920) (lf 1302679) (lf 1302679)) (node (lf 1026937276696404162) (lf 1130534363252768862) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 958565) (lf 1008922874092453972)) (node (node (lf 22542605918217) (lf 1130496974085505032) (lf 22542605918217) (lf 22542605918217)) (node (lf 16040845519) (lf 828755799991205910) (lf 16040845519) (lf 16040845519)) (lf 3252619) (lf 1144030862041055272)))) (node (node (node (node (lf 1138821) (lf 11543593004) (lf 1138821) (lf 1138821)) (node (lf 26941055131661) (lf 1103464381473275916) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311307415701) (lf 936849888569327652) (lf 119311307415701) (lf 119311307415701)) (lf 3244303)) (node (node (lf 81605370723245044590002182) (lf 136353669906516) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 65424633159703) (lf 138001058578458) (lf 65424633159703) (lf 65424633159703)) (lf 193520556818520) (lf 3440987)) (node (node (lf 1220745) (lf 1116994970223034426) (lf 1220745) (lf 1220745)) (node (lf 105015911309487) (lf 1130534360165761072) (lf 105015911309487) (lf 105015911309487)) (lf 1957999) (lf 85771235803164)) (node (node (lf 15101075613) (lf 1117015860944044118) (lf 15101075613) (lf 15101075613)) (node (lf 14564270277) (lf 7674755336560062316552) (lf 14564270277) (lf 14564270277)) (lf 17114783927) (lf 1035913683047989276))) (node (node (node (lf 1409392645) (lf 9150620983040286703660) (lf 1409392645) (lf 1409392645)) (node (lf 8707709974640019669132) (lf 1103496267310956556) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 66526963769431) (lf 8191327237512327004198) (lf 66526963769431) (lf 66526963769431)) (lf 3162407)) (node (node (lf 3288473609) (lf 126458870415456) (lf 3288473609) (lf 3288473609)) (node (lf 9076626847213796245654) (lf 134702523777060) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15369789603) (lf 3539301)) (node (node (lf 102815008792731) (lf 1144019866924957760) (lf 102815008792731) (lf 102815008792731)) (node (lf 21475369022) (lf 1130514569895690302) (lf 21475369022) (lf 21475369022)) (lf 1958097) (lf 94567328858156)) (node (node (lf 12013854883) (lf 1144050653250650202) (lf 12013854883) (lf 12013854883)) (node (lf 99740291233317385788735498) (lf 6272568601973985820684) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2056413) (lf 15301640232))) (node (node (node (lf 40134926016521) (lf 109963645616186) (lf 40134926016521) (lf 40134926016521)) (node (lf 16040468655) (lf 1130507970007253012) (lf 16040468655) (lf 16040468655)) (node (lf 52232909905995) (lf 7969930296323065118788) (lf 52232909905995) (lf 52232909905995)) (lf 3244337)) (node (node (lf 1812127763) (lf 837769592020877366) (lf 1812127763) (lf 1812127763)) (node (lf 105015911211163) (lf 1130507971215212582) (lf 105015911211163) (lf 105015911211163)) (lf 1612353545167495266) (lf 3424627)) (node (node (lf 12684861581) (lf 1026930672914874440) (lf 12684861581) (lf 12684861581)) (node (lf 1728707) (lf 1130522267282505802) (lf 1728707) (lf 1728707)) (lf 2007219) (lf 100064886964278)) (node (node (lf 56628540203047) (lf 138004682154094) (lf 56628540203047) (lf 56628540203047)) (node (lf 6375989323) (lf 972878683977744396) (lf 6375989323) (lf 6375989323)) (lf 1720444884026638398) (lf 900825483422728232))) (node (node (node (lf 24740957921293) (lf 139650862661696) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879686289) (lf 138001058545686) (lf 11879686289) (lf 11879686289)) (lf 69825364451415) (lf 3547567)) (node (node (lf 14295474325) (lf 1144014369366818870) (lf 14295474325) (lf 14295474325)) (node (lf 69823350956087) (lf 1130514568553513002) (lf 69823350956087) (lf 69823350956087)) (lf 2040039) (lf 3441021)) (node (node (lf 12819095707) (lf 116555346788436) (lf 12819095707) (lf 12819095707)) (node (lf 1026937276495052932) (lf 7674476113383164837896) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 2007253) (lf 9329000534)) (node (node (lf 1400875) (lf 138001058430984) (lf 1400875) (lf 1400875)) (node (lf 14027448521) (lf 7674728322658879438870) (lf 14027448521) (lf 14027448521)) (lf 3416479) (lf 136347495645224)))) (node (node (node (node (lf 1204363) (lf 7379535393577343860780) (lf 1204363) (lf 1204363)) (node (lf 97318390292645) (lf 1103472078054785036) (lf 97318390292645) (lf 97318390292645)) (node (lf 9002984002601856041108) (lf 828755801064947750) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3227925)) (node (node (lf 1695889) (lf 15301640278) (lf 1695889) (lf 1695889)) (node (lf 105015777091751) (lf 1130514567479771162) (lf 105015777091751) (lf 105015777091751)) (lf 123710025179345) (lf 3318163)) (node (node (lf 1515657) (lf 1035930175722438714) (lf 1515657) (lf 1515657)) (node (lf 140200551866527) (lf 134703731900490) (lf 140200551866527) (lf 140200551866527)) (lf 69826438291535) (lf 94560953106443)) (node (node (lf 15101075601) (lf 1144039658134208598) (lf 15101075601) (lf 15101075601)) (node (lf 14027399305) (lf 6051198665889813790732) (lf 14027399305) (lf 14027399305)) (lf 1693419988264583256) (lf 94563771711528))) (node (node (node (lf 11074084997) (lf 9372062976718496792620) (lf 11074084997) (lf 11074084997)) (node (lf 3288719399) (lf 1130525561656688652) (lf 3288719399) (lf 3288719399)) (node (lf 66526426865737) (lf 8191327243009885143088) (lf 66526426865737) (lf 66526426865737)) (lf 3326247)) (node (node (lf 1187981) (lf 126459138850916) (lf 1187981) (lf 1187981)) (node (lf 136902151184567) (lf 1103492970386636836) (lf 136902151184567) (lf 136902151184567)) (lf 1603345245797105700) (lf 3457383)) (node (node (lf 837756402579759242) (lf 8412670170690432434248) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 12953575601) (lf 1130525565012131902) (lf 12953575601) (lf 12953575601)) (lf 1941681) (lf 1116987274916986924)) (node (node (lf 1351717) (lf 9372063007504822370404) (lf 1351717) (lf 1351717)) (node (lf 113263322349706) (lf 6272586616372495335436) (lf 113263322349706) (lf 113263322349706)) (lf 2007229) (lf 17046683688))) (node (node (node (lf 9740205152083120300038) (lf 123157785346106) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 12819226791) (lf 1103496267847827476) (lf 12819226791) (lf 12819226791)) (lf 1558297154224275530) (lf 3522871)) (node (node (lf 10403094675) (lf 9371783759039157452854) (lf 10403094675) (lf 10403094675)) (node (lf 9224227824150619963546) (lf 1103496269055787046) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 15504007335) (lf 3252619)) (node (node (lf 1302559) (lf 8412724213885960978504) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 1130534361910591562) (lf 1613893) (lf 1613893)) (lf 2023603) (lf 102263910252602)) (node (node (lf 88859811120685952419553286) (lf 1130484879457419272) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1712335) (lf 7453367392674450538516) (lf 1712335) (lf 1712335)) (lf 1148555360443678910) (lf 954873077803057192))) (node (node (node (lf 95118293049477) (lf 123158724870216) (lf 95118293049477) (lf 95118293049477)) (node (lf 12550856883) (lf 1130514567211335702) (lf 12550856883) (lf 12550856883)) (lf 105785658223678075989245982) (lf 3195211)) (node (node (lf 10256777031044682629126) (lf 864793389076840506) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 96111964126363120197550110) (lf 1130525563669954602) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 2040009) (lf 3359103)) (node (node (lf 14966841503) (lf 8486511196778003169364) (lf 14966841503) (lf 14966841503)) (node (lf 13826064578) (lf 7231871349203642138632) (lf 13826064578) (lf 13826064578)) (lf 8121147479) (lf 136348770959450)) (node (node (lf 90067113590792198824411146) (lf 1103492968507588616) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1008921229322158224) (lf 828755800259641370) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3178761) (lf 136347495776296))))))
set_option maxRecDepth 524288 in
private def p23693 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9240b08067079e01b40288ce9016e34944fb4d2d952205845384d2b960a34ac55c483980da055441c4d2b842a2bba690c6ed0c41347e2d7825f0b620cbc14f8d21007a347a694c03d1a4f13e40304d25807a0212672c059012e33942ff4d2384be0a7c0f14d218b7216d412f806d1a2e08c42d885af065602fc0c780809a3f2ae468ccb0503e627da3d1c5af0f4a1e9c28c87a29a2f16c40da82109a2316c42d7833b053e0c9a2f8c28906623452078c0f11a0a2c5a0fec5f10c4e03f2078c1fd01e216e42da82670462096c1508b3099f708fc02985b10b5e025c6748617066217bc1938639051207620fec17103f9337603680828c3b187431b43298b5e33746748b69106e33ca0fecd1101e208ac58b8d17141e33ec0fe81f106522ba20fecd111a362aac67d82891a2e283c02780f104562c5c1138b03047a34642f386210c6e33bc57482af151607f468ec16101f9346667d8d1101e208ac58b8d17141e02dc0278227160608f410985b10b5e158c2ac85ff0ca6016468c826b00620cc4533832b0232097c15b4d1b829a33fa67dc5b10b5e33ec1934d19809e043402c803114cd345e08f8b309a2b09ac65381d89a271bb431b4d1181e2343e6828d0a9a1b1bbc3164d0b8b7216d42d88235047201c412d8d0983620842683c6ef0c2934160b885b10b5e0954681c33f065503c60788b3099ff16c467bc06f027d03c607882a099b7179c2ff8058854316c42d78171067a0caa08ec17713ad03c62d885af0c3e1e7c58180f104aa2c5c10a8acb042e290c12f8ae9035208ec053828905422a2c02281c7004a275c555816101ae336c67b811d141d33de02981f101fa076467ac6270d9618ea66dcaab01ae05840298a67023e283c01881f1016e325607e80590c42187637685fe89eb1bbc30e40f199b62cc419d8b1702e203c427a85b10b5e072456581ed15d2325414f832e99b705c42d885af0656325607884f504be09545748b1703da0724565479f8b6201c467a41fd81a2035c66d41fb80e632520e7c5f50c7903c62d787a70f4203c40bf879f16dd03c60e787a50b621e743908cf7160607ec0fe84f5102612bc38e871f0f4216bc3d380f10ac615641788cfb064e0cac144825f04aa2ba415b8b1703b218e42f7861719fe025c05b8d01823e283a67fc8370766175c2858cfd8e061b0e37a86c299f70cf45984cf98c7a025c2fa861a99d716c46754cf78b6233d612d820c99e731fc5b740f181e22aac0b08a8b039f33c459841c98392006c0e74cf18b6216bc150861f867a0c9a078c15f011e022c2d8806f027e050c0a58145029a03445338a43006e01ec30785ef0c3e03c2677c1a903b133b62478b6e99d703840a14ce984d6339e04b865319cb1bb43094cdd817609ac32985e70c26025c1e888309073010c040483787ae20c66558b5e8f3f11dc3cf45fd8b6216bc04d809d065d17e612f85ab835e078a27ac5f909ea16ac59845f98bfa16bc41f883b05e213cc41b84b10b06135c35e85f90e0a174a2fec4f5085a16bc1788c690bfa15fc41845fd85e213d42168c690b5e20f42cf86e10bfa1ae427988390962135a634c57b0ba631a42cf44f589ea13ec66e883a99c70d341c14ce1803a00a40e34cdd89ea16bc41f84f3106e160c2588cdd0e0a17e435e84d699bf01041d34cdd8b5e20fc17885d299b7275c5554cd98ba61bfe37f85fd0de31bc42d949d78b6201bc0a144f585e213d2415c3eb091d13d64eb85af18d620f466c882b09ea20e4258857d0b421b842fe86b909ad33662d78b6d087220c2635c57b18d50ca614f8b30864f0ca4053832699af16c42d782630a663356054832a8cbf149c2ef45fb8bf6197a669c1b7037215aa668c58f089a15cc16185ac8d4b1a942054ccf8afa167a666c57b0ba917de2b685a3999a1bcc2fb86e30b4533362b685b2998716cc24c8cc30de5332e2c98573057e16b2664c5870ba9331e2fe866f066d196e33787010cb5331624a868919871bd435146a58dca17e435284968daf1b5c2a7468b8dce1a2a660c5af0b1e177a343c6870d271c043494cbf819609e234bc4610a9e1a5c37386d6997b10ac34386918e021a4265dc5b105ba0b7c141820a897315ac0128027097132e617685c6996f096c1044cb584b2082a659c5710862100c2094cb18032009c1b841b3836606c46524caf85ba329403881b104b6082a112c1b1044a0822656c30b05b932ae03983e506aa0efa654c26d194f18dc376865285c316c417382e0994b16c41704ca38136027c2434ca18b5e0bac2e34c9f8d96189a64ec0a5005513162b784c5193716cc35886e70ded32661f2837e992f01cc5068c9587ce0efa649c3ef015932460b98486991f0eac0304c8d8ae6163c2d64c8b814e0682644c5af0b6224aa643c0c700c132161d480609907280422d8a0c990316c448a43b980e60d3c1dc448987be0e541a68380890b12240548484874f03241d3806098ff05cc2518c7d87c2122a63dc3df073e0e021dcc3dd077131e62d983350de61bd43384c778762117c63ac5b30d2631ce38086f098e315b42d084bf18df1b8c357c6f50d5d31b61d8846498d716842e98c698dc2319e38086fe98cb039c09e440b8ada16042d144098812102c0154c63836a09640f54c6188e2101c22f4c5f886a0fcc1c94c5d83aa07d22cfc56d0b3d) (q (ReplayFast.packedGroup 6 0x1c76428883d0e3a16bc17e88ce907b35a438e8833107a16bc48a8aa9033a121248ac5b1124224546444d698b621d946b4816d027d35a638e8833031e20f26a8c2530b551c762d8871d10c1245623b89148e3b1c744284d4f8af616826a3c1711a0a047468d80250032342c0e34d1f9a8e2b42678c4e703d11a5637a86948e3b331c6758cc90e3a1c0a675c8af08ee228a38ec6f50cc61c72663c5af119d19866638660992f1b9c3724c8f8c36025a641ca9902a229e2593ca771443054454b46898dea1a2241cc21115e120ce19885b1107220cc644483d8b622882412c5af0b62208c41e82f51049288641c8900926f014c2d88cef03b2353c54848f7951e2a642b185590b6229a415d82911072236a472c33b152d20e62d7883905e60bf449b48398b5e23dc17a88e490670bdc46d47a799de0bdc13847a38b0a11d42ea47a1966e0f645a1479b80de16c43cd479d82ee0cba3cdc20f041a009405389d68f0f07dc1a08d1b043628a410c8ab482a305d4675414180de16c406f815102811c7613e82fd05a1192605f8838807300e43cd419f9522141c54f403984ce067c516803915aa07b40f88ab913ee031413385b5191e150a0cfc0390ac615642d785b104c605c419787a3056e067c56a81f1021e27da23ccc8313c9067e3cf81710ab2158c2d782630b620cbc01c87a3056e33ac692864906560cc43d3879d0f421c8438e88330a6602b426880af0326067c6a88787091611e40958aa890670f3c1f483e307de1e9467480bb16ca2d4c22d8aa28f4b04b423d8aa88f4716c413185af02e20cbc01c879f055e138c29981e5079e0f8c1f78025023a349469585af0b620cbc157832b066229dc0288aef164e08f405d826e8cab0f8c0564649847a08fc566461f87ae35ea28fc1f3155d00e613380390a3e351a2f6c4e30a6500e601c851f84c60a8201cc11f0a3e023c0af823f00a61e7c2d785b10c3e20cc3d28823107a07c46b7812d08f627bc4f281a913ae08040128019004e034406f86490396325c4ef86df099a28042f689fd068e00e400a461f8a3e023c04580f10f3e33c415080a30156187c69689ef03e2195230fc23f03a2014c283861f03e21e8c268871f995632a230fc15f13c628040b083bf13ca009c4eb451f81e208fc029879f19e2288430f871f03e2047c08c89e313de277c03481a901a603f431386cb0c96147c1008d1f1ad118ee07e80d701a6292228fc0530c3218ec04b851f03c11c7e51080f1047e014c3d2871f0a3a32ac673811f1ad1187e2d785b10512187a6bfc2011a0f025c68386468c8b1bb43224a218b5e206a10dc21b1442289a2f7ccab15ed179e0298243012e185c2f786390c26179c3298d7e99f701c412d85b1041a084410981a319f535fe2d885af1afe33ba6c1c6df0c7135e607e8a709aef02dc05989da9ad302dc6b48507140135be0f681f113d1086e10d82171561180e36f86029acb014c0f88d649a8f33c45168d471aee16d42d78a6f1af235ba6a3c5b100c6019c0348a8f159a05dc6a34d6f945a29bc6b7805101e235f412185b10b5e025c30b85ef0c4a0cf4193828901f936062838adc9aff0a24193833104e135f61ec8d7b99562b726bcc1691a5e2b9a6bbc0b71aeb047c4f64d6f81a2035c6b74d738176025a6b8c7010cc1347e05b80b31a3e352c4ed4d6f823a2a3a6b6c0a9065d35ae03983ba9ad31e7c05780b7016627bc513803d1acf01b404246558f3e05dc4eb80df14a233fc0a282431a36289c01b807b0c1a1954136498d884a2632510c2151441359601880589ac716c42d785630ab205c415082b7065d339e673826c98e70a2467746d38a9e16cc63986d28dff1bfc2ea4ccd8ada1bfc6664d619aae2d926afc045010135760358d5d00a605ec6ab8aff0b6216bc0b28d5f012e33a430b83310bde0c9c31c828903bd357e0bd8d5715fe116c0b2806b00a617ac04b8d5d816e17f608789ee8bd7084c03580530b6216bc30a86170bd617bc316863903be076c144800f0bfa0cbc09880a3028a01e40438a269ab71bbc3234d339a6618e26acc0531a99355e1f58d4899532b745008d4d016e32a26aac06d007a02026a5c3dd1a95354e30b80969aa305ec67585b10b5e0cac1978331051209c432985e70c2618dc04b81df025a2a3a6a7c1a3042135360d481da9a9701b41dd4d498b5e123a6a3c9d704b6351601282109a83096c1084d3b87b2345e6558b0c99d701bc675400980d2085c0598008945b345c685879f1a7628b45774b0599562a7a516cb0501e2345c69d8d0b04be16c42d7817106560cbc1578d411459350e02c800301f9323e01f8c8e9a8329dc6a0816100a202cc10b8331049201a46a18d45015a0f3c1374d458b6a03342a14d4380e61cf42838b209a832a5c69fc18f19fd19563778654960b34ec5824d3d80e60f740564d3b84be0a8269ccd35012d07f60fe80969a6f1b7c3124d358c4a34ce36f861683fb07f430c4d1784be345c698c1af0cb3139c0f2426f812e186c13785f58bea1962697cc7f0a8534ae6958aa902d229a2695c16102ca2a1a004c24304d633a4329800900a2179c5388645195608042838a7e9a4b019c0348a909a3f02ec05b8a049a2f097c0368d1701e216e42da85b10b5e08c40b8832b065e0cc414f82af017e02b468d8d1f1a562bbc53b8b05152e) (ReplayFast.packedGroup 6 0xa5e2d888d711b1002613780fb02da029c0b989331af62a64033800903e207bc58d8b0706820a5a004c16d1af62a6413780fb014e05cc499828f155e2c6c004816d0c762a623c9c50715e118ee6558b3708b61f62004c16d1532019c41c815f0136029c050804f0b62060c1a08d9b016e08fc31d8b4307b633a4109820d15e2002410a8a2f1abe2aea31dc23f0152029c2d7853309a2076c319cca704e10a3e07d816d014e1e4c0b9828f1ac62a62147c0670f260cc413780fb014e24cc14781f103de358c14bc15f0136029c0278839160e2aec13c8cc711ee14e46d1821315e228bc5a1824501620f6c6bf428f814e03ec3c9893304de02a405085b11af62abc147823f048a09346d38d9a851f20e406b806702be02a4027828f167202e41e980970c26185430b86ed0dde1b7c2ff85e90c5a18e40ed84d119562cdc22d8131028a0a5c1a2800706670e041c4805c852f026c050804f1b720052147caaf052e0a3c41c80d7009e18cc0ed863d0d3e32ac59b83d708b60cca319c0a90be7134431d4333939e019c0af804f0c3617cc3198097026202dc0a28dbb0666005433883490696370e37a8dc18daa153a557c83902be013c6e08aaf03b1370605480a7014216c411f8245049a2c1c6d3caf1168608446c78029145e14ec1df8b3907862cda6bdc0fb014e358a557c63d0d3e18a433949339ac62cfa3c9c33104de03ec0b685630ab20bc414882bb0f2623ac0b988fd12651846033824b014e028402785b1059604ac57f8211041a363c0d18213147e0764058802f00f6184431e49338b5e16c43e4890385ea1f0247ec0670496057c04d80a7009e07c40f78b15159209e466388f70a72084c2a08aff147e2dbc5b281a9059602c41ea8d0703fd23ce24883f491d705cc554479390660a446d3879302da32ac1d88a9e8f27369c2d788d705ea04ac3c9818511e611c447548d78b5e16c446f847711ad09be07d816d014e158c2ac8a8f1ac605cc15d8ad715ce09bc30f845b1af5187e2d785b11b4e0bcc17b892484df05cc573861f014e03ec6b18ad70ac6156415d816d151e019c0af80a90142013c2d888fd159a0844106802904260efc56e845b11c209d456880b7048209ba470c5af0b62238449982fd11fd23f60b98ae7014e03ec6b18ad702da2a3c2d785b105962abc48188ff08ee23f2557c0a701f6358c56b824702e62b9c30f8183155e2b441a08ad4955f05b4547806702be026c050804f016e09bc1098217042a28946af8aae9b7f013c0f7803300b136f630186569b77026c0508db9805a00bc0418a2e9073029c05085b1034606a441c4db79606331c5654db5815202841dd4db3848e08f45834db18152029c2d783d90bda2dba526c50716b505060178031144a05045264daf849e2c0a6d6ccab166d36ae2e785249b5302a40538d438b5e17b264ac04f1a861a7c31e81d9001e001464a4d43809e181c3148d42906f0f6c41b4d339a66077a6d3c5af0b6223c417a88d89b4b025c18086190d9619a26d1ccc715e202a405085391686141c6d0c3bb166d367e6c78a189b3b0f5c6558a7e9b372c1c1488a729b3316bc2d882550f3918be69b862e9a1320cc480464d8c3607fc34f864c956b16c455a8aeb0cd701c468442ff835219ac17f83010596173c29c8aaa8cd716bc333866b0dbe1a7c31c861b03c2025c26883db106e095c2994d979b2e2aaa663c1b1198d365e1658b029b2b06c411a4d9384a22b326c7c06d0b62088c1064d4f808a089c0d881c69a472bac1658b069a1f01c46c34ceb9b120ce2663c5b100e2087c10749d7835e348a3c3c04f016201ec02d86030c1d19ce06b80fc8c830b2c0ff42bf880e11c423041f58b5e16c40bb81d184aa0caa09fc06903fd047631087870e3a04743dd82bf198e04fc0a8806f0b72158c2ac85b50b6205b468d8d0f056a0aec0e88d87046a099c1a0825303ca13dc0fa86430c8219dc37386eb0ce6209449a86e5125120962b68d4e8f0f04fc310806f02da275c68d80250cc504fe3108151057e33ac3cd806f0f761c742b185590b6205b409f8d1b1572063c0c68d8f05762aec412821b0f0e2ad26c7cd05053e2ad40f88aae99d7188438e8ceb038e04760a885630ab200940d7811d05753466134833899d701bc2d8801902da050a3c3c25304f10afe2d782bf119d1b9617a8334857f1eec15f856d1a9e1b94373867303e606fc310815100de1c7402a816d1a32275c68d80250cc61e6c675833910e61e1c1a08aea99d7188403781bf02da346c4eb80250cc6205a15fc7bb03e618840a8871d00aa0afc68c46638b7216d42d88239046e15261288210857f1c742d785b1119e23344308ceb057e21cc19c82f50ce219d437a86770cc61c2c16885490ba934662b18559056a341468c4d878b62361a524c6f50cc5192e365864a8c4318845248119152d36161ef8aa7869a0dfa308c69f0c2123de060822b04f118ee1ce83848c431c7414487bb01d62a5c15e8111023e048c53489e5154e01440188d85153223dc0b3863b0c421bb42ff8d8f1526364c02d8d91817236426c9c3911b2315045514d8f816e016c1c8838f15462a7427384889b0b0a7c6828d849b1b01b4060822b1abd362e6828a929b13325c3394d87836a09641084d85951e07c45494d6984a6078a48ac5a1107b16cc37186f50de5))) (q (ReplayFast.packedGroup 6 0x116c0b2812d00ce238c1dd8990876b0ed404b4991809e274c5a98b0d15ba02e41e981a903e2025c17f86150c2e1bbc36f86470c72080c0ec84b10525238e48c825d11c526366828b0c924f16e42da85b100e2083410880ad0362249a48cc5af07da240627085328543000c02d412d825a2404150826312322cfa150c919167e0a84596490191da240422d8b3704c60a845904937878628fa48cc067001216e42da85b105962bfc0388d8704ba083448c821115ce2d6c0d181b104962b240f7898d126e2d924c6c04f0b5e02e41e882ff09a20fb4299490188b604b403380090b7216d42d882cb14d201c46c3825d041a08440d181b11232240449bc3df015a14ec493c0c3047124662d8807104ba084401483e9077d240602785af16a62b7456083ed01720f4c12581ef0a66134417f48ed80e60fa41dd45cd812e07bc01983b58c2e180c02e400982da0ed405b80b1017200245498a1d1546352c29d88ec8013002405480a70b6205c40b98d6b0b9a350c4808919167e2d6c5b782cb04dd246648085cd015235ac0b885af0b6224644908925124e173c49b49278b5e17342d88919124a029c0548009076a02e46a1816f15162da4488842508ea2db4254891a9233240405380a90012350c2e68d6b02e205bc1658a7916862cdc2838919131a2cf248cc17101520ed405c89010596286459c4901814e02a400483b50172350c2e6817302e205bc68785af15e229c457f8b0315f2173c4c8842515fa0e6c419c4e7070917361da80b1017202a46b5817302e205bc0048d0f014e16bc2d88a6b14d217341658d43052a20cc5ad85cf12022d5c2128918920302a41da80b91ad620cc50c8b52906705cc05380a90012350c14a8d0f14d205c453582cb02de158c2ac85b108b6141c5418b6b1902061c0c48901124e20cc21b82b5058224a2541c3b5017205cc5b280a91433026c1cd84a907fd17366538a191a962a0a1dac0090152029c1da8cab1a8623b21dac16d0012343c692815f0152029c02785cd02de05c40b98ab9155e025c30a86190dde1b2c31686470cfe1a746a18cab0b5e322458283b501ae04d416582cd139e2cfc59b8507076e26d41a4834b0b97172c3694b0595162c145a14c898b5e272c57885ef14e22bfc58185cf059226d2582c0d7059604d2526c00700b50ed653c8a7f076a0eda47ec5cf149917360b680091a1e34940af80a9014e013c0b7817102e629ac55c8a69155e025c30a86190dde1b2c3238669160a32ac14a8ca7059606ac5ad89d308b2173c64488fd060506ae16585af0b62141c22d845d1256080c4ea85cd0355329e543845b14fd0a5614a8b6e960b36a40044ab99572091c1248d4316852ae66878af11a8610a255ac38906fd2ac62f783d9160524ce2148932955f02a40538d43106e36c431d4a6b967e32ac22d8b3694d317bc22d8afe926f141c59b493395e209245a148fd8a0a0a32476c0091a1e05b4475c11d11cf067c55543b78a0e0eda214c2471b5d109e14481e2835b344459641ab835a06ac36943b5848e0b2c0088013026a0ed4101429588b620c2146c295051a1b4a164c5cf01ae116c281813508fe0b2421484270da5238e22d85ee91af0d2c2e588d3859a1b4a41cc613012d1f666d9824115e100260b780088f830f5c582479199b6184a3aac5391525199e333824d049e2b5a333cae904962d0a31dccab16b50cce2ff83328c23150457c42978b5e16c42e782cb124a0c0c495845b08b2141456e89d305270a4c147c28b0da509be2838920801305cc004816d02be029c050804f0b6229a45378a8700ce09bc6ce829714e2084401481b114d607bc1478a8b049a184417f80b70162367c539461181520ca62688386851f00240b68a6902e62a1c05080a90b62029c14b8a71042229bc0d88a6b03de3674137806702be013c2d7853309a20ca417f824b051d0bfe67c81da852f00240b98a871b3a29bc137816d14d2019c0af80a9014e013c2d78245052e2a2c29984d105fe076c31e869f0c36025c194c0b7017229cc29d8a8285ff07c429c8a72852f00240b98a8702da29a405385af1b6a29fc22d8507136a173c147cd6314f109be05380a10b62068c0d4821114e100262b1855901f609bc147800905e20a4415d82ff0c760ca43aa80b102e60a4430880d70522092c05480a70142013c2d785b1052e0b2c0c581df03b213440d181a50a66084455a8ab11606289c2e78d8d0306239a0c5c15f0c7a18e434f86df0c52199c082830108ea11dc470818b11d91d560af829104960bfc64a46118b622cb458a834111c21844469432984de0a3c004829101f6158c2ac82f105760bfc31d824b009e02dc3aa832902e62dbc033824b0b621e4457f82cb0f811e460af80a9014e02842d88211041a00a410983bf19d20f645ad4329809e092c14882ff016e1d5431d806702da057c05380a1052e0ca42e783db1b490ca62d883291b2e084c10647558152029c2d7853309a218cc0ef463b849605b40af80a7014223ac49b86370c721bb436f86530cce0c042e78aab0a722a4c05b827085ff0a44125816d02be02a402781f103de18ec4758a9715262a341a08cc71b221d5417f8a908c7707bc0f8829102e618ec47e8b2d06822c5231dc0a70b5e0a5c1658ab50c760d0447088e7025611cc3c8818511c518ee5778cc71571) (q (ReplayFast.packedGroup 6 0x26be1c4834506fd172e30a86ef0c5a184c37685ff02c604a4033804f0b960b2c150c2a102691f461db89ae8b9732ac30c86cb0d3a058c09480090b5e134c3e885cf08fa2574249847f0bde2bf41cb83c115e911fe12885b100e208341bec27701590d2e0948067009e16bc1e7837d167e273c0b28cab07da2cdc3338297012e1854377862d0cfe17340088349069604d423f8af1059a141c2e589b493630f0c51745cd876e2bc423fc3c3025a28ba003ccab166e013c1a28007068e017459981ef15760e64266804d06e50df61e7812900ce013c2d785b102c60fb433380970c2a186437786cb0c5a19fc34e8cab08fe0df454185cd126e0b2c1db8925135f173c5ad49378fa2173c1f9847c8fa32d6c57f812d126d1736027812907da0f3c03381630cce025c54186150dde18b430c86cb0d3a32ac23f837d0712186c34f86cd0c2e1b7c31c83450022004c09a838309a2078417e852488ff058c1e780670b5e27245738add15d2173c4da847d09260b2453c437d99561854377867f025216bc3e8847f150617342e789b512ba0df44d88589096213f427f87f9135e26dc0f78c708b9b058c1e780ab014a04a403385cc95071854377862d02c6027c052812900ce20c426982cb07820f0c0998b4f14860514023808288ff32ac30c86cb0d3a1854377867f025216c423f84d30596244223fc163079e02ac052812900ce11fc2e6c5cd16b60edc57f447f8b9e11fa3e8c6130dda17fc3e84a7994de044c5724a4d8b5e31fa514c0971a6a03fa480c5af04c6240250cc5af18fe2ce21dfc073077d2756121824d15a1274e12980ac925716bc63f8b1091c728e40968af88f4b16bc3d247d1809e29323d2c2610bd918de1f083ef16d10eee03983e70775179e0048d48825304a426ac0091aad134e30986ed0bfe2c0c0388d8715d236fc6db43af85223252147c24104962b42146c5af04ba2402101c5af001206aa0d6c5af03570fbc247412999560a3409480b7162a02e42a08b64825b09446c74129825a0a345b78b5b07b204a459f81ab15fe141c1018ae7035a28b2101c12d051a2dbc0d58aff00ce049c2d785b104062c540f888010bce1e943e84203801216bc2d8825514520caa0d5c009009e16bc2d880711b0e096c3cf8ae704220cbc1958213049a068c0d8828906622b240f781d90c6e1bb4329826b1a0a2c52094c12d051a2dbc1ec8067009e058c12780970c2a1bbc32381291a1e06ac57f4129825a0a345b783d900ce058c027824f012e1854377864715ce04a457f8507059606a41014129851a2b9c0968b6f07b2019c0b1804f049e025c22e8129162a07c4038824f012e185c36f863913aa16c46738213041e068c17f81d909aa134c147412980e2185437785e90c261bb4305828d00ce013c2d882511b1e08341088a3f0426068c017807b075e04a400a45059a3e2b52181c073060511661ee8d6a86070f7406780ac852f03c45a1428d99560a32149c5b50a850a3622d812d106e05940338b5f05260a5c57b828d166e097c12a898d14f10a3622d829715ee0a4c11d812d16be274c22c883702ca019c02785af0b620b2c2e7892b0a0a238c1298b0d016e025c30c86cb0cd20c0c590828d0222329a471c12d08b62d7c2e7829715ee0b2c56e88e305221e4465348e385e2158c2ac85af0b62237c3b3c2bb02220aca14bc12d106e019c0b282930476013c22d8251161a02dc5af825b166e173c05582970be60cce04b861b0d3e1b342924293852e04b422d8b5f08b220dc0b280670012013c2d785b106662bdc12488e30ece2cdc1978289131a025c30a86170c321bbc36f86cb0c8e189431c866914320a4a4c6c0b713191d9e57b85af0b620b2c2e787671233033405648e387be0a5a3c8c11116410cce096845b16be20dc0b2806711c61e4419948e3816e02c45868d8f14690a5e096845b16be20dc0b28067009e2d4c05c88e30476025c30c86cb0cd2246457b8297166e097c12a8a7995ba2c34535c1f10bcd0a5e2da829704a6150a14bc45b052e2d7a48cc5b504a2150a471c45b16a602e40968b5f08b220dc0b280670012013c2d785b111c60ccc57b8249012e185430b86190dde1b7c36586470c4a18e4334829312322cdc1978289143124665af85af0b6a16c416585cf0ece02b406585428527092400485af0b622b741498b37065e0cac144891885272b740d4824913a6059403382cb0b9e080c181850505250cce02785b100e2361c1088add0052068c0d8824d1582025c0f780330c260bfc37684d10665238e22d8b53017204b45af883702ca019c004804f0b5e16c43c88af70492025c30b86190dbe1b2c31c866911c629ac197832b0512246456e829f164124660278cef03e22c8419d8b0c91c7116c5af824902ca0b2c2e78303051233c414bc16504920a5a3c8c0a5025a116c5af883702ca019c02785b11b0e084456e81b1049a2b0404b81ef00661e42096c8ed0a6e238c5ad845d13aa04b4033804f16ca02e41e889190476095c130826304ba2c545738b3f15fe07c40d48163012e185430b86ef0dbe191c31c820319de1424149463383e218cc6774a2986762cb250cc2af0ce6329a2e6c04f0b62361c1088ae70362092c2e68ac891c714dc4714991816e02c451448e39232098c05580a308b6368448c826104ae08ec05580a308b2) (ReplayFast.packedGroup 6 0x4a403385b105961d7c09a8133001e03540a281ff0426085c10a853714c228e456287a50092027c04042c984c2343c2d78af905430f8c2f640db810a1e4c36a812900ce013c1648667012e184c30a86170dda1bbc36f85ff0c5a19fc31c80db05422ce456b8297195607c459b8d4d076e13441a3848916650a86094808503ee26bc2d882cb124235ac1508d8115d10a86042879300ce04a416581350006013c0f8805881b702143c98067009e0b2433380970c261bb42ff86d501b62ce449b8ad715e207c41508489166600d448042a180e216c426887d081b702143c98067009e0b2433380970c361a7c36680db15d2135457083df0be62b9a06dc0850f26019c02782c90cce025c30986ed0ca61b5400381290b5e07c4149878100e2036c30880ab09a20a843fc85b10a32248417a827085431b540f88067009e025c30986ed0bfe0a84480c05d07120e123c0c2c9010a001c09480090b5e099458189af09aa09bc2e787811231184603880970c261bb432985b10c220bfc14481a30c3e083c109826a81b701c436a85b101b5235e06180808fa30bfc0d1820f0426339a06dc21101b608323d3c04f012e185c36f86390c261bb432981f10f4d1e4e0b18a190f250b263e885370daa021409485b115c20b2459c47d18a6e1b5404285b115c22be459c824b00e20974108820d02c6036e0d1821301b51b5604280070252002458887d10daa2c5c68b83df10622bac28388ae9063096c49347d1810a001c5888067009e2c1c0b186d5162e093c04b861b0d3e1b341ef8b07162e093c2f38b150be7173c2f985248efb13441c246d5800e021429b8b10810b02141ea83d10fa2080c418450585960a4446c42c983e20b22042c3f1000e16d40428542898307c428242a180ce013c04b86150dde18b4094802d00060014017813101b6290c0a282130111036e033804f012e185c36f8639025207c467481d90512187a042c08507da2402042c08501b30fb43d24085801216bc1f688d7136a0fb4033804f0b5e036456b828d03e208fc57884e10a66028c04e8ce70426085c10a8a2f1576011404240d9936a145c0948067009e16bc2d88241012e184c30a86ed0dde17fc31686470efa0b2c4908925054204d41c6800f01b603640ff821509c2247c258858309ae1ae435d87010dea1ab436a84c10a9e24744e384cd13a11df64da824107da0a343be84e107120e341c0834d15e926d628b80070252019c02785af0b622c1c4e6816319560fb41468b0d0f4a2bac691828f1242249427080970a12247c30a85830dde135c31686bb026a1bd406d80d91b810a860948067009e0a823bec067009e025c30b86df0c721854377862d0c261bb432985ff02522b3457881f100ba000c002813503b20bcc13845cd8cce275407842c985961f3a003c129001216bc0038d0f04a60b241e785cd1a8626d414b83d90d3a033c05687810a3a1df24dac8370252002447ecd5704dd1a766b58b528b9b0f3c1ea83d10f4a20c2164cd050592001c1298d0f025200244d78d430d3a173447e89b48d3b2ce414b80cf06061a7405648fd8b620b2c499875f11f926d62d78b0315e22be42e780cf0f0202b24d7c3eb07da244448d8937126609ba49bc3df167124ce2d785b10596173c492491b87da0f7c5b4491187be2be247ec0ad019e2da21a4c3ef07c62d92164c0090b5e0b241a48d0511af123c3c943499a0a0b24003800906921e942e68d57167d1a761a58b368b9b343c09480090b5e123c137c5b115fe2dbc65582cb04de2d6a1a4c067009e0b2400382531572025c30a86ef0cfe343c09485af0b6214e42e689cf15e20a5c6558349166d1736164800704a6343c0948127001216bc2d880cb015a1d7c3c085cf1b2d0b2668282c888fb16bc2d88925123611d448842c985920fac3c942c9800e343c29c89330252019c02785af0b62025c30a86ef0cfe0b244e78af1052e32ac1f58b37167e0d2628385cd124226d41a488d68593001c68785391266019c02780970c321b2c34e86150dde18b409485af0b622a0c164847d05962484492851909ce247a23ec3eb15fd0b2668780670b5e16c42e78925136a11f416584930bde272c1648afd022629c23c9c16302ca2cfa003cd05000d1846699809689a70914677434b80e21e4c3be4007800e0d2c2a08b38869700242d7834b079e123c29c883716de0f6431d434b89aa001c09480090b5e16c41a5853909a62b9c5708ae90b9e033c4928781015a0b2c6c944d3800e0d2c29c8667025216bc2d88cab09a61844165892111fa2492308c0090c222d9457f80cf0b95184609480090b5e173c3c080cb015a094430844d382c6019c02780970c2a1bbc323862d025216c45b484d3019e0b2c0d4875f026607fc03c81450426021c521434b82c6001c0948067009e16bc2d885390cce025c30986ed0bfe0f7c5b28ae116d2173c49282cb15f2331c6df8ac4800f001c00485af0696123a2e5c07104a202b21a5c3eb000f04a4033804f06961f442e58b3f15ae05946558b370a72199c14b80970c26185437686ef0bfe19fc2e68345156a001a3e8c3d307a218ea2e5c34b0a72199c655806702c6013c04b86150dde19fc09485af0b62172c1c889af126e0b2c49287d102c6019c09486150dde18b4582811316d924de30c86cb0d3a058c094893709a5)))) (q (q (ReplayFast.packedGroup 6 0x29fc52e8af7006201a41018097079e20dc2478b5a8407013c30986170dda1b7c2ff862500b603f41c482890405050614580111a1e067c2d8806f0012050c06f80d1004e009404285eb02a210a402785af00d6050404b83cf07ae0f646764141800e0474687804f0c26185c37686df0bfe18940a0850714a235e4018828900b60e24101c1e301560dfa0a0c6130dda17fc0278a670062016c016c38909ce0e0a008c007001216bc016882b002100b6042828b0cce00b42f58151028217b468b41418516199c042802d00de05442f585b10012050c01280d108ae080c0a083d707b20f441498b6882831e6c109806b0b6201bc004814301a233fc0a285eb02a2013c04b86130c2e1bb436f860b0bfe18941078349028201ec5128059044e147a1a4c06b09a9083e0278a7306922b42101c5cd0bce080a016c00700122aac0cf8a93153e2a3c03583d9005a355c008402d816e013c04b86130dda17fc32981f1016e01c42d8802d004a083c109826c805b01c4003804f1b7e0164546802d006a06c4015834d153911f623e8a8a8a132c345758507162d135610981f1009e339a22bc5b10156084426a428b87da1e9404283ed051601bc00485b10286009c146c4e1070d0a2e1478007001216bc54f8a8f091e001c1468a9103520474284806b152607c405b89c5009e16bc2d8801115521f0417f80970f4e185c36f863919ce33bc0fc858b0516249422b86d28bdb2b7453f81f1075d17ae0048d1b132111fe2d8806f0012050c06f8aeb14a23594566412989c6079206ccdb30fb22baa042c007023a14e406c8297010a141c6d6408581b202141288af081b314e400480d908fe343c12981291ad6067a23fccab0a72199c06c80090ac615642d7847f02a204a415d848f04a216c40a88007023a16bc00882030b9a17bc31d8add14fe173c14888df03f209cc40e45cd8b6201bc004814301a20544003811d009e01ac1ec8507159a29c414880fd0c4e1b2c30c80970162346c5134203800e00442d8806f0012050c0688151009e2c0c5b785cd00d220dc31386cb0c32080c04b447f801211fc0cf42038162080a0cfc00711d50366003811d033e0364687891b1222141c65583df16a50366003819f0bd6004405580a50a7200242d886670bda05440a1802501a2084465584d507be03622f6c3df154517ae05580a5000e047400485b107c218dc1f38aa316a6050c283802504222be20cfc0ab014a14e400485b10bd6067c0a180250cb117ae00383eb002214e433380b90156029400485b1033e05440a1802501a2084465584d5879e001c08e804f09aa01a404b86170dbe18942e6850715ba0d2453f45cd809e2a2c1a48ae889ab0f3c05580a5009e02545668a7100d60a4404b8d351af1067e003811d155632ac0cf8a9f025a0f0c50e44c182ce2a2c53f847d8a0e29c21a4c29101f9080e68d8a42826b092c566412980de036e06580ac81b3001c00480b1017228e468d8aa2810b001c00485b115322bc40378084812b001c00485b1153e2bdc042cd45028500460b3816b150e05445544007801204a400380af016e02e4008809513222c440368d4b131a036407883df10622bac28380850fe903661318654812b3414008408580ae0e744ac404982220aea008c129000e02dc05880b9002201242d7808512562c1c58b8b150b9e1fe400381290b5e015c1ce895c810b04a400380b7016202e40088541009316c45888b3916d2238c165893312422d942838b5307ce1a72008c007017202dc09480090b6200441f1853b00922c1c16587cf000e04a42d88057073a2422008c007017202c405b80af025200242d88b11167228e44718257059601b405683ef06921f3c00381290b6e16c402b890908fa113c2554007825200240038011079e025406c808501e228b409a82031afa20c455881f101b5036600881290b5e16c406c8085106e080c26082cb1242249428e8cf2898300440428cab0f41021629b80848913123c59f434b842e2082042c011010a00246558b5307ae3582150c61f11c10366008800901b220dc101829307b2355c31d42938b5e33ca101c011010a2da41ec8cab16a504d669d8b1681b3004406c85ef07ae080c57f40d9879e0a32024cb1115d609744934011800e04a436a801101b203c451685cd0092130406dc04f00aa16bc2d887cf0ff21fd428c81f90a0e1c7a024c0070022036451685cd01e21b54042812900ce049c004804f0b5e012406d8831159a07c43fc87f50a3217bc6ae8d2d012e17ac67340db8022021436a83df00932be412d804881b3021406d853701b22b8206dc6d501b608f400485af002216c4099c263065e0a241958331009e18ca06dc01104c61b540428537009300242d785b1065e0a241958331009e2be40388d870f3e08445708213034607c411f8d1480231b5404280070252019c004804f0f26036c68787d9012e1854377862d0c8e19fc150848900922ce414b8cab166e0d2c28383b70022004c0988201028a084c10b8a2f0186021a024c7d90f26019c2d882cb0ebe04d40998293001e03540a281ff0426085c10a8049126623f2024ca6714862b2c02488d68913021406d8d0f02522be44d782c9873a20ca150c0850f26019c02786d5000e036c68787d9012e185437786470c5a16bc13082c909120a8459c4489810a) (q (ReplayFast.packedGroup 6 0x8e405f810587da02b2078c01b000e349c4f940d982c6158c2ac85af01b2029c054853309a203c456e8af702de05cc15d8a7f020a2d6a078c5af01b202a40538533013605bc0b981ad051634a4078428b8136001c69489ee835b02540d680b301e209bc14540d9800e0364099ca01023e2c8206cc09501b20abc1498133074f16bc63f845b0697047c59643498b72047c1a142938b5e31fc04a800701e211e4088812c81670b2c04a828f02c6019c2dc85b50b6208d41a48293042e02cc410872f1046116c1d98ae7012e06a43264349800e16c423c834b13b509be2d78c7f000e27cc1378b14855f16bc63f81ad95fe116c0968007023e27ba06cc09501b206b408f8ad4852f09bc57341ad812a03640d680ba852b0f446b941ff8762208205dc053051e058c1458295059606a41378b6507a203140338b150176025c30a86ef0c5a191c0ff82131aaa19240a28a6501aa04ba14ac26f15fd0a2e2dc85b50b6208d414582cb05260f0c5888b65042e116c4104293947e09be22d8133823e04b62dc85630ab20acc1a182a081b30a3c0b18067000e27b450289ef13e6014c05d83d1059606a404b86150dde18b432381ff0426085c10a89db13d201b40228649017e277c04080d5028a04ba04ac5b101b202840538133153e09bc04a812d0422287400d800713ca0f141e18a9d074e2a8a137c2670ea904ce0998203800e0502099c0d9014e028400385630ab216c429c813314022b7410182bb14fe0a44137829315ed09be5af85af0b620b2c46f85cf02e62d6a101c791026703640b98132833f141c68441338ac615640cf82bb0a72036405380a10b6204cc108826f023b001c2d789ed13c6283c23c8a0d05220472099c1330596080c14a413396062b34538829102650a562d888db11b2141c14a429384de0842082c29101ae092c02985af0b620b2c0d488d911be078423b81050c790a2e57c83c3144d067e0b780d98b6203640388251042204b4107819f04df031c00d821b874a0182107c0cf07be02b20fac3e10159067e00381359402001c50283c313b5036600380d90a72025409a81410ac6156415d85af0b620b2c0cf8add14fe2d7c14888df0b9e20ac5ad41058d3e18a4082419f8596158c2ac82bb0b62067c10781f5124211f4283829115d107d60cf85af091e07d2107c5630ab20aec1f5820383ea09bc150893306822cc20fac45b194e0a44573419f859616bc2d888d911b6116c283882b16dd05064fc811f163504d629c80950ac6156406c82bb0b5e2bc45668a7116060a4441581338b5e2bfc534811d8b9e23c2078c5630ab20aec00385b113da278c4fc84790a09036601c8539012a043c042409591ce1882042c0070b6227e45008a0f0596141c4908d5708f100e600385fc80230044123824515ad004609a8af080130ec4150400780223414004800701b20042004c011000e0024687808503ea346c68580950072351c10d4095800e00440fa8a2d00120214037825f19fe16c42d7832b065e064c05683ef055e02545398169162902160088007001216bc2d8825f065e0abc68780951a56089c0cf40079956004400485b101e201bc0a180251a8216c4078806f0012050c00c8025010a0044003811d0406142468d8d0b0072071c10d40f1810a025404580910022001c004804f0b5e16c45478a9303e203c4038879f04b60844109832b065e068c2f840f1800e02540458091002200242d785b1033e04cc54840d991da28b204accab002202540788d050bd5025600880d9001216bc2d8825f0656343c04a8d3f0022001c548823d1b15025600880d9001216bc2d8825f0656013c0a0806f19fe050c0688193015a0f3c107809700d201ac04a420f802200242d785b104be0cbc144804f0c2e1b7c31280fd002200242d785b104be0cbc14f8007164d07d668280108283004406c80090b5e16c412f832f053e001c54b40d98022158c2ac80d901e205442f581f51b320cec15b40f1816e00440038d8a81b3004406c823b01e205446b140f18b62004400485af04760cac0038a8f047e239454940d9802200242d880d900de050c0128d41028202140088007023a013c02a85af0b62083c078850907b235f428d851d0bde07c43ea81f91951083e06c8203802205441318d6282830364008814104b6080c034806b15ed080e003811d010a004406c814104b6098c28480f1009e025c30986ed0bfe11fc2838a6b15b905060a88d6300210366042800715262a7c54780d907ae0f445548a4d154503660f88007153e01ac0088009009e16bc2d8809719f6185c0cf8a910dbe098c31c8c73065d021600880070012158c2ac85af0b620954195832f0676288415b4011800e00242d88011153201bc0a18027010a0ef459b4085800e00446418a990b6201bc004814301a2009404285eb023a01ac0a08ad71a1e2bc406c8507052e0984107820302d22cfc113c3ef0f49080e0278203012d083e1e787a48407013c30b86df0c4a109c07e4141800e00446418a99001205040b48b3f1432346c4d84141810a00445838007153216c403780090286037c52b85eb1aca17fc3768613047e01ac02785af012e0f3c1eb8488802332ac003811d05160044687819f02a2130414580111a1e067c2d8806f0012050c06f80d1004e009404285eb02a210a402785af0282) (ReplayFast.packedGroup 6 0x189e1158d668c4305fc310462587d60e1a310c2631925187e1f583848c370d3430cc3eb06fd185e1ce837e8c2b0f7c1bf453d82b214f2309c3df07fd14f629e85c68c23030c0ad8cdc8c1f0d341b843ad8a3a0eb2306c34d070d182e0228cdc84670f7c1c3422f8466170c11745fd869a0e641ba45f3817e359a2f8c69308bd17be02280c319b917b61638331064901ee03d860f0c0601622f5c0c31acd17a61a683748bcf107c28f83368bcb055c1a9c1590b8d0d461a983510ad5020e02280828bc7107426a8494857303341ff42b18562157c15c45e187b636aa17fc05305fd177e0348640876f01ac1db45dd80ca1e1a2e6c5b1195d16e62d88cac80bb013c02e4059809e016202dc04f00b5017e027805e898715bc261412f80ce04ba0ecc05303b1080603482008263019c098407b80ca01ea0eec05303b9078602981e083b7014c0ed41df80a6077a07fc05101fd040602881008207014408140fd80a203f220ac571082916862b685a08b4b15b42d244138ae2104a25ec56f097912fe2b784be8b6b1b9c36b45b38dce1af22d6c6e70d61106e37a841a8ab31bb441c454f8dda1b222a4c6ed0cf9147e33b86748a3b19dc332451b8cee1942284c6770c85141633b863489ab1aa435344d38d521a6a267c6a90d1d1306354868289131aa433d447f8da21b1a23ec6d10d7d11e6368868088bb1b4435944578e021b02214c7010d71109e33686ce884719b434244218d3e1b3200ac6ef0029107e37e85b2883b1bec2d9441b8de616ca1dec6f90b650ece37b85b2875b1b742a743a78db6153a1a5c6d90a9d00562f480148693014c269430181ae014468e42c987be0b22171c5af0cbd0b7e0388cb485bb01c465b422580e20892044c06d01110b6e03983bc842301c4108420980e20822105c07104150abe2d785e4854316bc2f142978b5e177a14ac5b105b90a4e2d785dc851f16bc2f0428b8aee1072043c06d010d09be2ba84ce84cb15dc21142418aee107a113c577083508362bb8420840715cc2d6418b8b620b8a0c1c5b105bd05462d882da828701bc632413d80de04f209dc06f027500de1d6803682830d5464c4135807e321a003c007141104ce0038a04823b001c5004105800e27f205ac00713b502ce1758230812f07b4136408582c6014c1488672810701b405f8082810305cc24640398c9618c201bcd0500110046376862a801300dc5908039002200dc09385630ab2054415a871d0b720d0c0048b1a806f004401c8007023e28044fc806b02da33fc0a581451a36054400385af13e6278c6bb89db13be09040288167006e020403d860d0dde185414a8097140a0f5c63f8a0c8103001c10982170f3627ba008c01104a600e403780070b6205b468d80cb0286009400c81e50a82349c09a4011807201bc2d8816d0286009400885b10a91004601c81510ac6156415d8007002205042d8806f02da050c068801919fe032c68d81270e3a054405980d900c2063c0428105075602040048af716be29fc5a98a3500d2059c07e83d5016a34e2082c06f04ae0412042c08514ed036600389f681670d0408f82a1000e0ec4500408585222b52040c05100a629ba01cc11d00722c6c06c8039826600e42b185590102021408f810f056a060c0598b30830709842b18559056a138c0f440858102062c1a4408182660b2c0c580391a1e001c2dc85b50b6227cc042808103061f3c47f8269104208c40cfc1af03fd060e003822708f1020601c81ff00360202042c0070b5e16d45078d2f01090206687819f017e01b400389f30b7216d42d8826103fe06bc4f48231042a02044108183192611e20ffc2610251067e00389f3140216e42da85b1046a276c10b81ff1045062e01c85630ab214e4099820d021e047c15a8b31031602ce0598b20831700e429c8d0f041a16e40cf85b5031608dc01e80cb00da063c041418b8196094c2b1855904f2080c1a0801b031635a2106cd0f000e283c04281731aad067e08f819e84070d0406582530ac6156408782b51a4e07a20d6c16f0159067e2b185591aa2062e08782b4826700e40038d0f13de047c577412d821203a201cc039023b2a5c003811f13c900e601c820281b3001c08f89f8817709742994095807e018201cc0d9012a16d42d78d2f007102ce2d882cb033d012622e86d2807300e40038132807300e404a800700920d2c50640498ac6156422d812d00920a82042c00713de11e44998a0c8073025400385b9068600e408f8a00807302542dc834301b2001c01c8d75041a021419880530166047c0038479141a173c2d787f91a9e35ba059c3d9010a0a3c0b18067023e001c5068d770b9e025c30c86cb0cd20c04144811102390216003811f13e500e604a85b90686001c0428039052e27b2042c0950b720d0c06c85630ab205bc042403981b200e410640858576047c08e4039807202fc03680d9012a09942d880ad01660214165850701760e9c49040b3800e27bc1ef80ba807302540c581ad016600e2106c0071a01062e00389f315a209bc05d40f187c2150a06cc28b0b6a16e404a80d900e209742d8820d042206c411c80bf03460a3c2b185590b5e02a40b78533057613440788d2902e605bc00389ed08f228346b789e300a6187c0ed80d70522062a145c5b50b72025406c807104ba16c410682110362))) (q (ReplayFast.packedGroup 6 0x15f4256872d0b4124960f8823f19c9246e2ff80588df71014209449b8dc6101448d411d834a0472169c6fb0935089616982249243071c137491f8aee15cc22a491d85121bb248dc6890825001e00385c69233059c4704911834a0762480c14d19b923fe2bf859e91fb06a417f48f1848a3562320c1ef0c811d8e6c181da823b07b43b14037806e0472475cb97078a2dda473c1ef182d23962e4848c91c712b425e48e184960eba46bc5750d95208e28a85c683af36fc2ff81d70ab11f6620184128f3736f4136478585ee332419a870b8a3e1c2a3bfc5c708d60dc23bdc21f04f11dde0f881ef181d19562df86548ec708fc17f476185ce0a523acc1a5049a076a3abc46b044d1d4e64e83808e830fb41c0473f869e0efa39ec597052d1cee0288169191d1ce612281e0817b02f403047378e6e18fa327c2010c9e1cde21385208e6b1d042904731877a11fc285469988fe1a62396c6e30d5e12f234bc27d02561a5a29ac53519811c96293859505251c861b2871b895e12f238cc59706220a3a389c36309791c462858cfd0ba11c3626086b4879b0ef423c83cc8c9311cc22f421d838209a410e432f85ee0cda10bcc1f184e141c61741d3889a080a03bc64900b9018e38880770e621d4c41180a3013201b400b802103c61c9410b81d303aa1d8c69384f30ec2072c0e08b7b178602c45f5806f17f601cc60a87630e1a1d4c05180a100c60a44608832f02c2172429388391835085e398807300da005c0388021183e2f1c61382170432308460685410396133461482fb8782309203bc0770e2201cc03887130e7e1dfc17d878485c7165417147178e2e2ef41e08bb88e2f0f0c1e28bf68e2713fc052802306fd1c3e37d84968a3b114410140778e221c3c0c780770a3a1c4a341c57f0d0514763ac812b00da01bc03c8bc080ef208c388870f00ee063c38b851d033a1dea28ec56d01460084037812b04fa2f9420f851d05a20a440f18bfc8e2f1c64388807300e20bec38d43a7874e1266267841285f707e41d88c3880ef063c03b87190ada1bc4349871b0e2e0ec463040778ada01dc37886930eb204ac15f875680ef208c38880770e1d0b3e24382a080ef16042b6807300da018c038806f083a106c26a86e30b3e10dc3bb827d03f20b3c5ff8bef179230e417d82f900ee1e6c1e883d709311c3e396870f0e6a1604390819d0e711c862b6843d0b451c3e39687111046028c036802100de1cdc0f187210e1e235c396882301460284039807100de04ac5ff8c0517ca2ff40ea82910e76300419785271812141c39e470f8e6e09f42b6806f08d61c3c0958be517fa107c14887d891af1c3c17688d68e230b0c3a887110e861cb446fc58111b715b448a48218886089a3a1c2eb00da01c413a88208e231c443a148d980da01bc23588d781ee057241cc3d906651d062108c8e8e23208c0c7833d014600840f187110e8220e4036807100f22f145db8291179520e60fc874c906f12bc25f48338762117a418c3b10a1d20ae00b8021038d208e050801f0215195632a82369043144c11a481d877a117425e47f988fe14323fac2370fd7005c01081cc8d031a0428647df949219723ecc51d05a11f46374840a8f9f11cc23046bf8d7e104a3e0c259036a07923d3c2530f411e963f583630fbd0b3e0fc86f11ae20b3a0dec1bb037a15aa3d0c1af03c91e7e2f582ef19b91e76065834104f11e6e06b86f28f2701ac1eb8558827705dc16b813a8f23160c2e94787819605c40564781819605cc056475f87da0e123aac25104150826128821f03620822397c4af09851c7e1e183c117551c762b68709907a102a380c0cd017e2eba097c16101ae04ba37ec25506491bee26a841c8a47141c29146f980e2096c05646f781a6035c5ce46f58a26359a379c051145118be0b0812f0c5e03fa377c5990ad51b3e1f286ce8ddb05dc16b825b06491b9e16b82dc8dbf143417881f702a11b762a285d08db703046b346d9895a12fa36bc4290d591b5626a87088da7119c2e346d188ce089a367c35507011b362d686c48d9714442e346c98ae60de617785130b8d0dbe1b7801d06f11b1e2b085c68d83011c1a783708d7f133c20e46bd992e15b41d946b9877a11fc28746b38d461252358c47308c51aa626786e90b3d1a9e2bd859e8d3f096c195437d84e60df234ec2e70b8d1a6e29780ac8d1f362419b4685885a03dc14546838866168a340c47f077919fe13a85428cfb15bc378467b80d601a433bc4af0a1d19d620284648ce7096c16b879c8cdb01b405f80ac8cd300640e34667869a0e5c1bf466589b211f41a54165808e33720b1c16302c205920b1c16317ce05a4605416382ce058c0b58be88c6b033431a416582ca058c5f9465f817202c405b8bce832b0fac0b68143032a121a0fac173019a07d232ac5750399194e063865180823212326c167052203f2276c0471acd13a627484ed0ad50d260f783488c9711ac2e3435986b20d5c2b546498c3a076a042c291010a33d40ec464787be0e02321c52d052518f612a80cb0c7906ce0d981cc8c8306946df861d03b118f619f82788c770e4402d860908460fd2316c32b065a0ba4316463984ae09e231bc0ab07fd18d625181a08c67010c66e46278182011431346318596058c097462d84fe3292315c2ef0a2608da184c3090159) (q (ReplayFast.packedGroup 6 0x278c459441383621d520aec4fd02b9102e17486ee82bb1b2c4a5815d082a102c44388971162233420283b10825102e365815d082a252c4fb840b0b9a17ce38488488b9b27dc2e6870910851736202836108261bec1d884cf0fa2214223cc40506c20fcc20986fb07621a244f986b288171b2c0ae894b13ee20f42058844882b252c43f884b1176223c20a88a888270d841f98413079211e434642d388760b4a20ac3610b021052259c3b107920f2c24982190d72117a20ac6a90df50576365894b13ee09fc17485b102ba2be40938a6708de10542e688b1107a12ca2e6cc750be5105643c888d112a1a84447415d8d96252c33f8b3713ee09fc2d8841d0836133c26986e302ba12cc458415d85d2101433a8a9f082a049c1af80eb143a1734568826f003617040ae44b390fa0d8466786bf096622b233ac7cf0cea0ec44674b3790fe22a41b08a9e8cff1b2c4468895076213cc33f45f3880a11820aec5f302b9260e2028c6c8ddf2be409b831b14ce1cf42968486896710042ba84b30ddd1f3e20287ce928f260c2208946943b159c25b8ad0866b09a419a49cf88061afa4a5c94b139e287459b4b39850605424a5cb3d12962ce259ec975130210e449e4b3992ca10c44cb4b3792f210d44a249f393e6233a599c43710f52cc6458843711351bfe2c7830b15fa33041f7848701421bfa350c3b107e61a82577c46b085a2bba596c581164f15fc42346a1892a1a842314b21915e11c44514b1b915231b445c4b178ada277a58ac295030601c41414b1180de01c40c1428385060a140154a6994d22bf2586c0f708d60ba40ae8ad1031a006c6b34b0788e231da582c3b10d291bfe0bc86fe9607097414b4aff84fe0c6c2cb8add05752bf6185828e959b1bc43498c6c95630ec4324495588d62bf2387c4710e1d1e4621b844112a91a56238869518c11b7e25885190dbe1e4254cc1f715311b2e23582e90aea16c4365444b88d603dc2258264939b0ec455846ff814e05fc65d46b18b022732324c6f10d260ef423f84730d621924093854b0a8e143c37f81f715992ba62c9827f05d22ba257ec44d15dd2be613f831b05292bde13f831b02a12ba60a882df15d12bd61a782da951b2a344284af188e61bfa577c0f704c92bae289869c92a310dc220895095d30b041594ae785ee1e8a498c8ef12620bdc4db4ae58182150a570c47708e6265a56ec2df02a12b5e0938cba95a3329414a825b04152b361788182959731bc2cf431784fe0c5c0a84ac9889625ca1aec51106b92b061348c7894ff146453f8cfd0f212836506820a8cff223444c888f1582224a1eec5111ad60b6c1ee83e90cfe0d72562c5130cfd2b062398ab0957709fc0c54ab9880e25e248ac57d12292ac653f8cfd0ba112661b2872109321ad2557c403131d2aae0a98236941b12dc5064aa9824e07dc65245d18a32160c2e84aa393760d8421d8a9f880a1afa54ec1c118e12a1e1b38a870d1a104a54cc127030519de0fb8676952f11d42e844d78962146426b4a9384fe166415b494b886610fc4a546bf8ae21afa548c519116d2a3e2c782928e63145c3984a8d8b162a2e2b789148e1b0f2c38684c2950f117438d4089808a0222412c56d10491cbe1b38571083a0ecc4f284c10b5a0f2c10c872e95070ef423f8a7e86bb00a400e835c94ff12c428c850a94f30d9c490c4af103914161b384af0ae220720a4c41f0a0a05221aec35d069e248253bc26f09fa0dc2539c2f70bcd29c61b384bc94df10cc44e4a6b860a0af41a14a698abe154a396c3670e59299e18d8a658b2e0a3a169c3f305a529861b387d8877f11d4387435b86b60efa52ec5750d39295e2578a51993612fa526c2630a85292625787308d3b16c434e4a438b0a11dc37f4a3f8daa125251cc0a9065928d62b6856f118526562208439132928be2bf89cc8d2b1a5435945d38b0e0bdc2e94a2d830202b2514c35f0e35289e26786b482eb10cc21f895081c305d4070813c93fb27f44284a258866228a510c6e30b491ae62a586b8943b10dc22089389433163c3214687880a19d434384128d431a4c3504a0f803a0732506c1b104dd28262bf88a6940b0d946594a01899e1ba466749fd8d1e102a4fcc1c504dd27de2b68571112d209620d86e3104927ce23a88a293df06d412c821093db163c14749e982da06824f2c4af0d71278e2bd85a293bf20f42d249db887a10bc45249d5881621524e8c2c51651273e21d843d110d273621b85a28cab16ec32a4085849602124d7c0cb135d1bd606186f48f0f09543c3462f81ae18ba2efc2470bbd0ede1ec83b68bbb00bc2ee49cb8ada31aa410c4671041072e02681ca8f3f0bdc664463581861e7a2dcc1730c69086e063821a8aa70b942dc422589be154a05ec25b044900f601e80bc939305e40a14611808618424e3c4b10a1d1d2e25886b88ccf0fac3334443888612aa159c27f056519f63a3874b0cf719ec22b867c938b0c4439e49c183821b624dac25303d126c60128019039926be1a081a0932306bc0f3498d8186021a245c3ef02fe176c245473983521ce2397c3670e5d25762c4857f0b0a270249bc599070501ee017807a9267069412581d88397087c26681b1039524ae270874085bf06d416f407b816201ea493c51304f10de623483788aa7156c2a985610aca334c12981e48e5b) (ReplayFast.packedGroup 6 0x14f436082e9007a0d4c102854286a71b04174815906a501f6279807c8c931f243ea82f30fb917ae44c86fb11650bf617e89030f850ffe1ff8b7b0eee30322ebc50d0a8501f6023807d0db6175a1a9c3530b8d175e03e85eb0a22175c2a145eb808e17aa2ebc07d008e359c286c09d013e14ca1ffc6490a1901f6266807c87d30f841ff42fd85ee0bf43e543cd84c207921a9ccd700110a2e4b983cd130d01f657a82ef0a2201f4118803d0aea081601b835280fb011c17785110aea01f405580a90bae084203ec07d008e01b4341846b01ee08141458447008e01f411183e90a2219da102c409040a28b2341c223008e0fa403e82ef0a2215d41b880290422096c00483090cef0ffc2a143cd8ae20fcc1e6464983e607b45be43e985de14441f4853904610fa6288857504ba02ec10880a907d2175e014869f00121dfa2cdc8bb112e22c4443859b0d61168e2eb85a3128d17ce44c83611111126e2d288b3093622622f8cb8f00f62f5a2ebc973130e10ec4dd45a3887e10f44b3459b916211dc452450d98421ddc5c2418d831a0182281c18d145911e623c88b28987166c2b5441592f6256c1f98414896721b4433886b10d211cc3584479917a222423c889888cb15f44d0441586c210ec62b430988d2171a183c3070611102e21c88a28803100421f8433105110064168439104d05d60ba8943087225da169c4af0a150afe18e852f052d0abe2028ab882bb0c745818150822b1a6463640498092057445a815d0092230415781150ada01240ae82e905662624558899e856715b451742af881604542b6804902ba21343848437113d04560ae850d00930acc45c81150ad201242358685022a0acc157827f04f6212c2c088a9095e15bc2cf86e31b86101c44e42af85a60acc45d404980920acc08a827f1022212c2c082ae856704542b482bf08d61a14159811505a6233413f867710a10ace2eb811504fe0acc407880d086e1a92159c2bf0bae045413f82d30be60acc34142bf88ca175c08a827f0ade0b4c32489e30a05049e2378c76822b045445c811510220afc093857b055f0abc3da4127822a15bc200889d1152101c586812718ea2c6a200c11508ca22f215fc1150be10abe2578a9c822b175c08a8437101a228c08a8415055e0ace257856f15de0d7c20e83b30982134c2d684b309850abe2eb811505a6192208ac4150bae15bc1748115083a134c384885111460afc4f1812715f2233a08ac4150bae1aa42d181150ade278c2b7870f114d045623584af0ade0ba457c831b15ee2bfc2cb8127056603dc0fb81150516100415745a38bae15bc4f185a28d53105434185d68d4b203440284710d491a0e2b78677107a211a33bc56f0e11192621b89db1115105632485c90bae15bc1698b3108291926324840b116519262eb82d30be72cc42f945d78bae0b4c2b788cd107a22922ebc2d31161168e024846505d2226421e88cf0cee22ca281c56d08361b8c4ea40498b460b4c0ae8465137e26e44c28571137a0ba44d686490bae140c024899c8b470b4c45d82d30ade119417485a3107e20ec41a84af0c92012441745a385a6233416984650b460ba4341856f156222c2341c6dd136d168e169889688cb1aa423285a302ba25f42b686831325168e354815d08ca224417485a30d6e102c47a46b7887a1c722d1c43d0ada1adc18d859715f22bdc09381f70d06168c2a28547055e262235bc56d087a1c2442646a988ca0574286c2d311850abe20e86f109a6115c23082af0a1917ce2b785f2855f11bc28b82ae8cff15bc341446588ca223c2f8856f0d0622722f8c2d3117511962f8867f08162cb421e84648cff17c416988a513b623342018a868be30b4c44b840b0ade19fa232c56f0b45118e35b850918b90e9e2f886ac85a70e9c169815d11690e9e16983a711710ace13f8add05650e9e16982e9074e1bfc45e88a9113a15bc203847718ed0e9e16982e9074e119413f8ae905e2118c2b786f118ce115c36f86a914862272354c4f7134d118e2b789ab1332101c37883b10d26118a232c2d30ade0e9c43688bd1152212c44e82f71485118e2328aa913c90e9e1d3812705a615bc378846311510e9e1d3846b161a15a43fc43a785d215cc2c787d104f61aa425782d309fe15bc454884b113a223c43f84070b1a10c41b283a68913122435a472f885e2982024c6f10d26106c38185850f460afc02482f1024e09ec14a46dd87621cba2ebc4730ae2106c2eb87030db9175e239841b0de21c0c34984570bae1f3c28682f115311fe607b844d05151a56257850c8d1b0ef425787f889b3075426c46878d32142a169c15d05a6230416984ff02ba220445583f30762227c21a869485a713fc16988850ade0fcc5908cc285a70b4c1b185058ade2482169c4ff05a615bc1d985ad10f228a44aa43c987620f22169c4ff02ba14142b882d3110114162b8850505a6221233bc3b106ce1bec343868d024e11fc33b8ca4939f0d9c4e7483d880e2c1a3e8c5b115a232940128029081a06f23c2c56f14ad118e349845708c51d5605483fe8d97145c2378a8e8d7302ac12e82ce8d6715b44f14479887611e2358c36107e610ec66286fa88c70ec463684630a9611bc2858517151d1aa618d8ae88d4309a43c2415d89f6057233fc8450d62222a33ac09f091917361b08cb2882b))))) (q (q (q (ReplayFast.packedGroup 6 0xf842f9848c8083031c020806083f307e4219843d0ee507e63b684370edd01be0fc807300da01c40378079179a2efc1d8812b0ec918ae03680710c550cbe197879e8d0f0ec4343845e8ff315bc52447dd80e201bc3ecc2e503050a1e0148027050d0db628a836d13f1030611b80c119b91f461b388968d53155c2df85bb00e201b4354823500c51f0e08982b481d703ac2b985770fb2222a208c0b9016e2c3a0eecdbd04e104065618541156503be0d281ef03b903b62b98577129503ae0ce842d01d615cc2bb87c301da0b1444588a5082210fc3e8887a81db0a243e1842d032203ac2b98577111622943c68411087e03bc076887b0fa2047c1cc89fb14f6040464f860500b602e41fd8b468fa304941d48b1c8f8715cc08887d1114a104421f87c310f51f664ed889c8fab1ed445a81c110211f462bb888a8f9f15dc44747cb871e0e445a347c9895a20723e1c3991639160605c84788413160410445e98aea15dc2f444d98b16136236cc17302da29a2325c57705de192a276c5750bca1454276426b8db207cc135479b830e0c4439e8791833208123bfc469027912f62e085c504690e9e20284af06ce12f41d883a68e431c8421f8aca8eef1f642018cbc8eab101c419471d84ba084229ec58b03aa14f2387c3df07090cbe385832e8c2b1854384c01d00c11bfe0e088c28dbb21340e088048db300cc36c40ff8066016a06bc0d701fd04c606b81308db706d4094426b9b7a09aa36cc1f300b11b561ca8d848d8f00bc02d469d80321a72168c27d05a11b060348067177d1a7601383728d3706d412c81e28d2b0f941aa8386844b08943d3826e8167144c059426184c207a2347c0b70f360172346c46707f6110a296c47d0e0d12fe257845d08fe14b425f46898ade1a32342c1711a050ed602783b48cf3139c30646778d1219e2331c513194117c605b805c89371c2c24d45e188d632e22d1c6d709b514f613e82f3053114c635786c30db214b634a81bf03ee08c228ec593058214720ebc05303ad14ae12785e0898f01ac41c41fd80a207f223cc38d006a016a206c66f00910dc62b7841a86a7125436a85d4866b1654298829685db012c1b8415d852e09740ae818301ca04f20c6c2630319082634785a0840b14b434d418d82e2055e0cd80ac829f095452641358902190a022c315062602b201bc2f510ad001e19a804505de04d401b84790386001c46c81c50d0900de19a82ef000e011423583690a2215d426682390b8e194c16d8036826b001c23585a280eb14ac108400789e60cd417780450a22001c11a8239036201d40c8820880eb0cd4022851105de001c11c81c5046a1f040a78213028a15d43378455129608142428353187e30dc5ed853d031a2e62003c33505de01140ab807505da064409a833505de144400342ed8a2215d434e847880eb11a40a7820502ae01142a084551296121403a82ec82af133419a82ef008a14442ba81570d3a198a0abc1570a220cd402282ef098e071c35b4157866a144402282ef046e11a43e08cb10426063c0a28575098e194c22a894b02ae1b1c20640078aea11544a58006829f0644022833505de053c2f88663038614442ba84551296082411a8135000d082610486768cc711e4288823700e215d426381c70cc6171a2f8c14f0b470cd42888a5c8a7b07c403d44b3896e071a0a7c14f08d201142598cab08aa252c5eb8c51078a3122259c335029e11a417780450a22051422a894b099a084c11b82390f82194c0abcb8f183217c40f78c2a829f11a44a5818f08d2053c022833505de14f423c81570a2212cc0e1867704ce1b6a0abc5a302ad19de11a8211013a02ac12e867688f3144411b823904de09cc25b8210829f11a40a78478851711c424b414f866a0bbc0c782c508d209fc0a7829505e20a2a0abc157144114f629e833505de011428886c10052133435b46db99d61a9a360c53d066a0bbc02286c08a7b32c40c783350aea1b1c29e446592ba1192363c2c504fe16dc17783510546053c14a453d898e1036206853c8d8314441b8801b038a1ade11b823904e6084229ec18f058a09fc2db8575126e15aa19ac4f303220cd429e88d10d631e4445e453d8092063c358433589e614f40c783350aea144433786b1904a21d443182f51162232446683b114fd19be2d882e906110cd629e8049031e1acc43a88bb10c60bd419a866f18ce1e8c45246a980de01c465241c78a22071a352c5eb0a851a666208c4b0b9e3132051c099014609e2334c2f310a917ae05585ea8be7026c3aa45eb813e09e220ac0250cd10bb65ed8c59078e316a106c98f0762268a0e3c01b005229da0acc275047101f612d8210808b011401e815900f9055e34485f30bd501f617685110aea171c06c83dd067a002203acae1082a26a2022c07500fa055c022846b0a2215d4363826e808b01f403a81c703860114235806d04191a16235820d81ee102410641c789e601140e3868380520e0a1a9cae1131e11d44d4428b9396333414583528baf098c299459b8182175a29ecb1711a1126e17a8336866b206419a87bc855f0abc557897a80eb064403a4353952222e2102c889136e2a8c4c3407580ea252c102859b12961aca145c9f308e614644564205917a17cc24d828a80fb14442ba807d0b620ba432584f300fa16c4288857505d2) (q (ReplayFast.packedGroup 6 0x47c042809182422ca2042c11714a603ac08785510aae29d415a842502e22cac02ac3eb01d100e61f681ff09de00a41c3401581a607f2009c2750ae600e416280f5044601b406e85bd0aa2155c13b8273024604440098189032204f417080150576274c1fc83eb095500562a88685026a1e1a009c0390ae609d4088812302320b1414480f50446004c13b8213002a298c5278a450f9e069c02a8145029a291c180862f0c520b2c0e78a55053e0d245254055935e27a40af8171148e040c52a86231ab6177a00ac0390ae609d40888123058a0a2407a8223002600cc02782770426204457d8a8500d2069c069809101fa188c6ad801500aa26bc4f48171154a177c59d4055868a15d42bb807f06ee2d241a38cab16a900e62bb80dd01ea0404111806d0026155c13b827304ea084c57681a714a601540a2814d032206041708a95102203545948113010a2c642ef80390c61021653a8a9515da15442ab83250c5a0a2415b85c90602274c3148205079e190c2108b2f07ce148c58f405581ea01b4009803304ee09cc13a8055022606b40b78b29079e03bc0d040558aee037407a810104462bb4036801300aa09dc1398275024a03fc25481a113d205c454a80850036337207fca7500aa04940d38069009e084c592883301fe06844f4815f02e605c454a8b2b16320f4c1238d070bbd03fe02784a116560f4c08485ff01fd0426595816900d21564123824916322cbc1f68786820305543b740ff8aea15dc07f847907120dbc58e40f5802600cc06e8275020203d405c805b0bfe34840848a2b024604645098a3b01d61f3c0c88573058a0a240888107142e0c0450d410981ea0f1c1e181090202084c2ee80f5078e03740a3811901ea0f0c1e38a5915ea296a0a3c145028e15d42bb810715360e641b74109963a2bd458f40f5820203742bb8213021207d407c801d009608042a082db01e907d60a285dd04010426084854114bd042608080dd0426150451b85dd028a051c550810782da04f2080c0130aea15cc1c485410a7214042688107146e2d9c08084e715bd04060588100820f15cc2ba83890a0214e400980b9020e0e341c485750aee0f0c1b781411689041e2688a4109ce288c080c1ef1b7e18743ac401380260424080821f0caa041c2ba8577043628c41e08cab1465041e00981090202087c32a837507860f1c16d8b4480270424080821f0caa15d42bb821b0aea04043f5810904e6041c00983b7146e14ec52083db03ea28f21dbc107002609d40808109043e195410985dd028a0b6c07a853b0b720edc5ae83db16b10ede1ec83c5169903d607a8b46820f04242a08555020e28da009c109040202c408480130403150451b40138212040410f865504ea084c16d863b078a2d1c579853b169a141c124802f00ca013c02d85dd0bfe051432285490a9e15642dc82010a462d2c009847b076d18ee2a08b50820304040848a1f078e2af41cc879e8457124c31d41098c9a08ac2ba85770f0201fc2fe81088f0319341158781008e042655e8cab02111e0613b8cdc8edf010c07c464d8456040613381008aab0e243cf876f168d0dd62ba8577043701341bb410987822afa083ccab01eb0f145a840e98aea16fc13b851306fa172c03687f481bb037408c80e881bb03a410d827504ee15d44d88ab70066037400f837d079e03d408d81a1165203be24883f90c762c9206ec0a901d2037406f8a950aea26c455b821b003e00941398787010b29d42a88557056a2c640f18ad303de069404240e9820e042408985751362086c084801f06fa1e044198027003203a456183a1079e15d42b9857706ea2af41c6864d08f103a62ab855501d209d406885750436042400f837d0f0220cc01380190aee1e4c1d0837501dd1936304842311e61152077c5750ae614e4280883501de17fc6df847909ce2b62077c5730aea140426880ef07ca139c56d83c115b103be6898d2103de1934077875911e20a245a086ed160120d62688a8914f611e427385ff14da344c0f787588f27086c084801f06fa1e044198a81106a17fc1d0804f0aea15cc29c850116ce0f941f584e716a22d8c56f8169049a1e4a41ac21b0aea15cc07f8dbf07122b7c2738500906702e40918b248f0315cc2bb83f707f21152084c781043601542ba89b101a209d4563803310520a240848125150a024407e8c9f0c0a20cc02d80b90a822d82419c21b004e00642ba857707120dd42a08b49071a2d82048c2890122022c0b3864116760a7c57148298ae627423c0c21b003e09dc13982750f0220a405681078aae1554083816d01d120a62b9857707ee0fe44a54781885a007c2de8213105212ac1f587808c7702e431d48298ae615dc4a583890aae155441480e902222044529482993d205140a685dd142620463e780ea8437006410d88288f9f15cc2bb87cf085e10dc44b47cf8ae620443e7482d87da0e1a414c8290a82280a414c27504e6209c08489e1003e00942a88557105213e40f282bb056e1e1c0918119140e27741f580eb084a282a414c3f1104e15d42b985010212007c2de85510aae15cc2bb84e705760adc3c3812307d6281c255894a904f15cc16289f4902310cc45d46558052007432a480f86de28c22f4c0470bd11e7e2ba857706dd1dbe5188cab07862d12291c2490a451db625382b88ecb) (ReplayFast.packedGroup 6 0x5b60a38ba3048a04245b88ba705ba2ebc0878ba50252013c1e783eb07ca0fb45d98bad176a057c08881691735057e28380690e69051e0848b7102be2e9c0f78b9f174a0d040a3415f85ba2ebc0878ba5025202845d3816d0b96057c1e783eb07ca0fb45cf8bb3175a2ed40358759049a073c0e3416d974e0b745d7810f174a04a40508ba300d209144788d83039e06e40b680ad079e0fac5d981c782221cec5cd416d974601cc393816d175906e65d18069021e04245b8804f04ae09545da8ba905960eda0b6c4e1176a141c394415f85ba2ebc5d280a10b96072c1f2837482930a440e3414784a21dea094c3af09a204a43678bad0782338c5d54129873a0e640b68baa823b0e645d5810916e2128423d410399a60792064c0c904d50406064861481eb0fe432c40e787d603961c3834d06aa0dd2068c9b5019e2ebc046cba705120a9414f82a7053a2e6c1a88ba8811707c40da860300bd014e5cd8167020100861a680f4802f01440108017004613841ce875280a3040c5b880d109a2023414480ff17360524013801f02522e841488ba9174e0144045816902c22ecc5ce83eb067a1bb43c38ba3174a06a40f881db1a2617fc277405181fe2e6c046812917422e9c1488ba902062dc407280d109a20a240288149004e006400f80a1142a284c0af8053174a083c19d8baf065a0c9408785c90b2a0a0c26e84e10ad62ed40738b9d00ce0cca029c149036a039406884d102062dc40f88147174603fc5cd808d05222ea414480530372019c198811c837306d40298271001a1d8c32b415f84aa096c5d28ba3036a07c40a3412989ce0342081c3a5004e00640dc40e581a203945d783d509c22ed2072c027079e185a068c02701a20e1a06dc3c10205034607f8b9b029203441e783eb07ca0f7c5d98bad175e05a4035810f0de60f7c5d7810f01fe2e6c02883cf07d62ecc0b4814907ca2eb403585590bfe009c212838317620e5c1d18bab08f22dc2046c08d07d62ecc07f8b9b079e05a41ef8baf021e03440a483e5175a01ac0fe408d804e0dfc0728c9f0c0a04245b8808d1742036c5d2839d175e06d423c86791755036e01280a101b6094c094408d82122dc40728c9f0c0a18a40e7838902920c0c0af8ba5011a036a0afc39d0732057c5d7430383e2085400281d881cb0e2407f8b9b06522ea4278808b012605a40b080db17662e745d2810901ca039c5b88303174207c41a28149004e028450a8a13070e134427481df176a18fc211842707ea149424888e48607097c18144f181fe2e6c06880fc865303fc5cd80d102ce03f206dc0ff173601440a4802701b6094c12a825117422ea45d1816700d20ca46a9810f0c2e2eba06dc01f0142036a181c01f014202b407f8b9b004a2854509816902c22ecc5ce819501ca0b7c0f24129860604a45da43299b060ca439c44ef956a017a275cbad09a21a5216fc4eb09e215aa0a4c4ef047600940f184ef05be2ed4127814885bf13bc11d80250251062e3b082df031513be11d801f004a02845d0823f048a2e945d184ef06fa082a277cba1049a0fb45da44a182d203fc5cd447b809e0f4c0878d530c0611e21fcc0290d2a0e0c5d683990e3d0c0e1ea83d9175e0c0c5d6435182ce014408783f9005a17fc3018d2101fa002c1db8039176900b60878a15142611e45d58351005a016a1fcc16700a2043c0008003006603f45cf8d370f4e13bc5da83b787aa093c6a942cb9752059c0888b9a842b07c42f8416d89a21a5406e415f88f22eaa050c215175e0adc10a8baf021e02845d0815f02de05b40b882cb1735043e05c810e86eb1c7c5d642cb97522e7437b824b05220dd211ec29112650856087821502e22ea210ac3f901422e8410a81f105b908560508ba102be238405b82dc837b06f4108420187361c3a0dac0b7021d02860b780a0829305345d440a1973605c45d48173176605b45ce80a7014207940f183b709a20a245da83010c52108429540a182e22ea40b68b9d040202a405380a1142206dc0da8ba303160b2c28181490f110806084815f014e2dc427387a10f8207a45cf823d17460a240f98201176a01a41248ba5173615045d78215017205b437b81fc87f305bc5cd43b7814e04a211ecb9f03e608f21d7c541175d0dd603381fc86931a6c0348ba285ff0bfc2ac800512350d1e0658ba482f705ec085426b873e1c2463d423d8a722e9210ac3d10d2a2eb209fc23d042a09ac2f6813e868b0e745d742d785ae27ba170cba713ae2e7a16ec5411749091e03482471aa50ade1e883d5175a23b45da420183de2e9c1528ba083ff14e45da41f5847608f411f824317462e8436d8bb4838f042c5cd41b986fe027c03041ad8172017204bc215012d0606124864e829b0a7c5d3414780d223f208ec6ed1739043e5b88109823e2e9a081ccab1759014e11f805305fe047467381a303522e7c1098ba3017a1b9c16e82d515a101de000800d00ed04061d78b9a81ff04445d340f5873224aa078c0ad040a03c432140ef95862af41e38a1e81d31c7c5f040dd81ba2f8c1e28bae81bb0f1c042c3c11759015601481b9038e0dda009c013010a037408c81230222277450389e101d6109402a8a0a81bb004c4fa808584ea021406e81211051037613a8573010a0b140878a75022e294c0758425165601560b98054810b))) (q (ReplayFast.packedGroup 6 0x170c237874d115e123c20380ab033a21cc521841d05e20bd4269886115ae118206dc4830e9a036c29785d90009036e0ce80db05e221cc28888c10ade179a06dc51111820b8c29a873d118e2a3446640d191fe228a005c2eb0015033e2b78571127d032e1438358815f0ec408a850a814312b453840998cb60a6204bc2f50f45024e5ca83c31725023e38b8bf4811b2204045c36710f102163d2808506c21f8a042c3670f4901de05f808680e70e743094067809e249202fc0df0279014606f8106802f005c028844d1349014600b8051089a2b22029c35907050146028801708ce10b4029844d07e62c144db4053889a26ea028c017089a270a016c5470bed005e2b6842d13bd003e2bf889a801b15742b482b4801709d41a14005826a055a001c43314c100060008017019607d45d24001802e000415b87008003002c0008ba10006053400b810916e217e45cf81f3068d000e001800b00022e8400282a9002e1c0407f8b9b02d22ecc0b08b9d142a284c073819505bd001600b8003005a17fc32280ff173605845ce800b00022e840298ba5015e02740848b7100a202840068ba3000a0b82006c13b03261bb2002c1a7027d000e00580011742001407f8b9b002e02bc0848b71009e3394001803303fa2e7c1448076800b01a40338ba305ae2e72000c00b174e0cf40848b71014200145cf81a5002e02bc04e800b001a00042ff8d1303b20a243228053174a04fc5d181db01fe2e6c00786ed03ae05845ce4005801a005c0578053174a017c19881dd0003003400b80af02122dc402c802d0002001202fc00d0016003c002802d0bfe344c00b8701001a027c04c805100be036c5d5405f809a0d3401581a300e6076a016c01701fe2e6c3808169176602bc0848b7108f2017c5d583910cce2ec2002c00d002e02bc04f810916e2013c2ac8d5319ca17fc6c1800500be076c1c4877c801f03fc5cd8017015e04245b8806900ce023c5d18b9d123a3252006c01702122dc40f88346801703fc5cd8017015e027c0848b71009e2ea40b3800d174a033c5d7800f17420a44320800b173d003e0068ba5001e2ea40848b711aa22e7c019801701a203fc5cd80cf175e059c057804f1ad21a6c0db8ba309ca091c301802c801b003c0848b71001a07cc0f8808b173e06bc5d0400d802e02bc0848b7101fe2e6c5d48167001a23845d0400d801e04245b8800d00662e7c03bc1af002e02740f1400d81fe2e6c5d4816702122dc40278017015e33940078ba901fe2e6c00b809d00d200040068ba300ee2e7c0d8808b010a17fc689808d0b562e82046c29103b1022e00b809d02122dc40f881e31741021600b80af021201645b84077801e03fc5cd8ba902122dc40f9807717420a4439140778692003e5d4800f174201dc0358bad00d22e8c00b809f142a284c3e08ba709be166414e835b0ad501de07f8b9b02ce005c057809d02122dc402785590bfe022c03b8085174a2eac08781f31a622e7a045c701002d021600b809f0cf101de084808d16e1003e14480ff17362ea40b38017015e027c0848b71009e238432081f1173e2e940678baf0017002c2ac8d5303fa17fc6c1800f08f207845d5807389a21832005c017019e2ebc07f8b9b015e04245b8806900162e8c07e81cb193e2eac302847880a7032c00bc01700a60fac2508bb280a704245b88093010a2e840f8801700a62e6c0b38ba901421be45d1823f036a01cc2ff86071a2617d4478826d012e13441098b9f19c20e1a029c053175e024c0428ba1047e04245b881f100a20284085828900e617fc68981df09a20392039c053175e04245b88093010a2e840f881b5021e017c5d58389154d005e0298baf002e024c0428ba1047e04245b881f1036a01cc5d58035071a0ed403b806b09d501ce00b8093010a2e8411f810916e207c40da804f069a01cc6a9806b175a022c2688077023b0e240a0408b80d62eb41f2860c80e7022c1bf808b07ca2eb4035838309a201ca045c10916e2024c0428ba10712022a087c035071a06b2029c537073a043c22c8bad176a0f7c050839d023a014c37c8ba30a0e02145d08017012608fc0848b7103e21cdc478411d88b22eb40358073073a043e268870e80e7005c0498085174208fc0848b7103e206d402782fe80a72ea41ef80a102d62ecc30f84a305c6123200bc053002e2eba029c10f1766024c0428ba1047e06d40848b7103e203fc0298ba907aa0f445da8bad00e6188200bc017176a0f6422c8bac802f043c5d98093010a2e8411f81b502122dc40f880ff00a62ea400b8620821f024c0428ba1047e06d40848b7103e203fc0298ba901420f4c1ed83d7175e2ed45d682631a7903d62ed85d6810b043c1648baf01ea02ac33c84e717561b3c042410f81ea08ec12c8ba305922ebc03484e7023a039c5d940f581ea2ebc05083df015a008c273823281272e9416e8baf01262e8412980f589ce03d2049c2dd175e2e94050816d01260f541e88bb5175a095c03980ac81272e940ff8ba50252051c5d1824505ba2ebc087810916e2013c04980691aa6360c39c828902da0144050815f175a01cc056825502922ea20afcba50252051c5d1824505ba2ebc087810916e2013c0af809382da051c5d181a9174e2e9409480a101260b2c12a833b015a14e413c8073176a084c5d685070301) (q (ReplayFast.packedGroup 6 0x4e61fd825a803f007c09c4179863205e2153c5b1054d01560d7805482f70b540bd40e38556038a187c04f19c9019e05b806682bb029c0ae405580360152181c0bf09d9039e28980e685ff10f4537425b8906096a179c23f0d1d0b2e1758513059602ca09cc2e7004e006459c8b15040e04e4056415f87b6057a170c2cb04610b7e05f823485bb0bbc06d42d78afe15f445042d1905a189414941ff864214bc39e41b783fe06da166c36b08950b2e3058234857f027c05481a082af165c1918156856f0bd452141d987622a0a081c32303b10036006810284d302a429941db92a2258a04dc09b0ce907661fb83fd015906de3f384370fd105fe0bf80ac83171c641f789c4821f0c3c056400380060994668810e82f309fc0be817903160aea0bac56f1039043e087888110ce15bc20f851f06721eb41348808821f09940ba888110ce15bc17385130bce0ef41788cc10a2e14e425f810e82eb099400181d310ce05d444081b7108615bc17987ad158220220dbc56f11f623543e6881f038209a420f8c790a120bc462e82e3121905d600182651102074c2d7814709ee215c3c5884310fa04ac0db81d902e906de0db892e83b304ac2b781db03b2101c49641758ade1f5c3e287e10fca101c0ba42b58aee1782132c265110d0a9e0a3804884cb099443d42a5825631b214fc09d1915095e12b828385060f0c1e08bd0850731141e38bd28127024c47583c1078e2dd212bcbd5189e0f14623415789060a3a093c35f04ad033e14b855f03e9000e0018878811b07044e0826908c5000e00181271102033c1d985ad0d16023427b82a6811b023447141278006252c0678283054a000e00181271102163c09a82bf053e120c3a28156853f2a3c4f6831f033608143b4829f0ed50ace35d84d88007221c44080cf07661a2c001887a85532634572808685070d9c1d986bf0d16151c2fb8282854f2584397894e854b25b44af82b3129900b601686be85072594397895282eb12b40ba41d9895a09f42c581d50d2e1b2c33241b791d207643ca417584fa162c1d681b6824f05d406782a5127624fc4a18283024e0ec41548a8e854b05d406782a5054e29e44ac42a786ce0a7c3e484f712dd0a964ab8405054a1c942378c7712d50a964ab840512d225ac25882a5024e2a3a152c3b10e610a0e203893882eb033c0ba89571276256c1d9868b000625220bac283019e0a940ba8943128a0ec420e84d3122a2504392846f08be151c46d4175854e1c942378367074e25c40ba8a9e854f033c15342a98a2e1fe2153c40506ce0a9c1d884af074e1c6c123846f0d5a117428b82930d26115c2bc89830a1e0b341a542a78f9225ba123c3b1048d0a9614180cf127e25b4202896b07622b3463b846f0e4a25a42be84b111a61d2a141c90b121e2424482836705062a7a14fc36707620e9c3658246853b15f446d428b928a0d9c4b6428794e2289c5304283920e10cc482409381262dca136c1ed13d509ae1bc8d66842b344c2ff821484cb15fc46d42638b22080a12fc3fb0a85096e233844284b3119c255417b84b605ea12bc46b04c9091e38d86cd05a508ce04683611121083e1738150811f1c5c0478bbb078e2fe20ffc433087a1fc20e9c2c10b26074a0a1c1430ad5035e21280d683eb0c2c172815083c71efc0e0881a83c30fbc2a141df886232cc33b839283bb0bbc3c7409981320cda0ecc12b03b1076e0db87df0a7907661798661036d075e0628094839f07c404241cb80da08ba0a7c14f065503e6013801d01f1071e02684cd0bf906f6334886483730bcc2f341b785e60b420dac3ab0a8505ee2af85570ac615a40de40e381c605ea0d6c585152d06560538194835302c436340b384ea02ca0c9c59d03250566289815880a3052c02841a780ca1b020d2c0c302c9057618e815c8347144c35b419586261ae20c9c57b08c905661758158830302fc0b2416d8ada22c20b5c3950c25059e05f890081af058406b415f82d6173c199414d84be07a2068c0d11172043c46688a3086e15fc2cf86e909aa0a2c45741498912317a0a3c5130c9504fe23a832e8277163425681d509b504a629389c4821f13fc087411588e60d4a07fc4ad0e2503962c282f50dca1c2c2ea40df895a136206dc575104503463a680d101be036c4668a1913da063454740db81ca034406f80ff110a067406d88730956228c21c853705260a842cb82f113f9039621680d101be1c9446380ff110a114422388cd1146225450085cc81bf037c46680ff110a102c072410f910a13ec27b88c1118e04262b784ad19361c4a083c4210a41036e07f888501a2119c44a88af087e0d8437d84cf0dd2333c463872501b503fe22783fb01a212ac233889509fe233427c84fd118e1cb446040e78aee1b4a072c6b3119d036e35388ce81a3037c46688a30afe17dc06883fb01ca2212068c0df119a034406d8a251129036e06880db1145039606f840b1199034606f88cd01a21b84348846f114622bc2bf84070855036e3a680db02e6119c2bb80df119a15fc21c888509fa13e40cd819d11821eec46388730b421b8c37586af0a3e270419b8339102e099c575854310c2081417a88ce81bf13fc44280df09f6230206fc8a309ee231c25685890e261ab421484db0f76075428e885081b7228c0b980db119e1444460856f0a26) (ReplayFast.packedGroup 6 0x19461480fd00220f4457a8c2681fb30a45be85ff078606a408e8c268023058469080110ab20c04097823b05f20a241638325184502061e283cc80a30bfc165404b80a20e74025405180a230941cc804a80a302040288bfc81030204616811b185630a40868bed01ae327c3028581022e2df2040c0bf02d6046c6158c2901fa0fac0408c8d03f203e413e862482ab02fc16f40fd82aa03f2025c11b185605ac4a5804b184a32341a78317185202061e08c2707ce02021a7cc2d1856012c6128117021a2df45f6838f084a21ea18bcc8d07c20202025c16b0096183a0b5c16b18520d3c61583d307aa21fc18b834d02d630a41a78c2b07a6124c30c8c2c87ab02fc1c58391184a2df4025806087a705ac6148399184a0f041e6ccab184d09f60b98081015a09f40d0434f882e0c5e612816b185202fc07b82df8c6603f20b5c16b184a116461380bf01ee18cc12ec3c5178d05ae05f816a8337044c5f640cd87860d3c61340bf819a30a405f8bc703360334614809f078e1cfc6124207821a2fb20cdc3c3184d03f61e38bc680ef0f04613401f803e02b409e82070fb101b62c5858311f100061d58021031212ac23483cd0b8a17040cd812d07da0004036837d015a097416f400199560fb40cd819d071201dc31c84ff074a1d440c680ad04ba095c08c80dd0126095c32f8111058a00040478289062e17fc0698cf71a42058c07e43cd89fa087427c882c835b11d451f81ac82ff0f840bf435b880e0d6a1ddc7bd0dfe20621dbc4f30a190ed624d8096875f09fc10743ad8ade2202062c0c50ca100de01b88668003000402d41ed847e07b448842ab855621ba0d1c0f7024f068c0938b1683bb2e2c5c8845b16f104ae17388dd05d60b140ee82ef02821c3c1c28ce30706027c05488ef003a33dc0958cdd0506301a1d5c4e10ebd0e8e27d8002872f0d6416842fd85fa1922051c62b01450e4e65183e8813b027431b4387881209021bcc61f0ebe0a4a140c2810971074634f81d104690dd638783850ebe1a920efc3f303bd070e28a84b7038609ba1b6c56506da102216fc2df05c10d9e23a834286b711c434340558a22089402a81e486ab12c434343438b0a174429684d684d315fc44f41af835e09a219ac3b117b10cce35f854b02e900362c98573001a0ac2198c36505b90c762b7834282930d8c0a480fe860b100c218849885bb10ec2c182d788ea1dda165c8bb13b6225a152c50501a109a61e687a70a8504a60cc8128849f029c13441cb8f0a0342038c071039508760148a0e824b063c096407f839201fa070c0e10249076e23b8152837701e410e412d825a08dc0dd831b11b60b8c16b41bb81a215b446d85470afe216c44d83551599068e2b68a8b0a8a20720c5c4ad0669057e0dd831c82b716bc15a4005831200120abc24f02bd04a613a82ca80ff01fc0968159046e1c640c581ff06e901fe096815702b604a403f829d0f7101fe094807f053a20520adc15b11be1ea20adc15702b601fe0e0807e82b7237c4024157825a01bc0ab81290662236a0abc06f11be21320a9c4070d0d049e2168126825b209450488da814b0c1415e407f8ada326c41b80d0805b10fc1b0802c80df13cc27e8237054a16bc0ed81570a2201bc0a382dd0966029413785650ace12d431582ef0dde068c03f815302b604b401540a58b5e051c25982ef0dde0c0c0d1406f83b6055c11b82a500de14441c381ff0b2e0d9c05286430a050a961bc815683b706440abc157162e064c11b856d09fa0d6c0ed86f111b61a4c2a3857f0afa0ccc3cb82a51315055e0c9823702ae165c0ff8005070f236c2bf857d0ee90d9e0548323192229921adc5970636299c39e817907de121a0edc99503b50cce4898441120d064e0c988da862302ac66a406f89fa063c11b8333138a0c4415e853900dd0af615e800a80df08dc1b3819d06660d6c037879a86670d9c0ce88250d6101be199806e86f31674003436789e60d9a1bac1730cd90d9e11b8367033a0dd20f0c48d18fa07821bac1870e32062c2434367832617da1adc2e514d50d5644d812b0f190d4e1a9844116650d4e44e843910fd05be092816f02150d4627e8006810f021c28682a8869717bc25e40a59946121c13c80a501e10d261f183e105410d1e20d865d0a790cd62c581d50b46270213ec3130669026613e8098853307b414c434583820a42057c12b080e02ba159c4af0a620aca1a1c3670f910cf603c882e836f06dc3fd87f3085e1fb219cc5850b06266a145c32b05150cce21c84410ee50cc62bf857d133505de2b787c880bf329402f815102ee32920f5c0ab03d50cb60558a3881830304118432b86c60d844c242918ade29420fcc1f90ee21e0c2178778849b1444137424597e2310c1488c2881d3093412240dd81ba03a45ef42719ad60eec321424d849a2e041c78c30849b0e441c58b7e849700741c14245848a2e0a037c76b0eba1ccc38a806f0ed10916619838d186901661388dbd00b1087e122824d049630ea017c21f08250006018802f00010ca630f875f151d0c860558d6c83bf0d840ef423791be15b420d86e3164e1682036c07100da08da18fc4b10a32136218ec55f0e3a05ec14b4319807a194c11c42ff85fe222c21b888e85e70d9c1234261936a09842a142d583e20bca155c7ab0382201a12dc5af028d)))) (q (q (ReplayFast.packedGroup 6 0x3c0a4800309fe22c20a4c4fd0746256a007c00f11b504ae0ea8852803f2c4400f4079863e1aec23e86c30e0e1b7a035c78f00f22062034c0d10cf601ac034812b0dc61b0c0a48749138e03420a4c4f30e8d050e30585ef09e6166a09dc01508d904ae095813381ee1692098c56f083d04be22880b482571d3c27d867c821f0c3408741279b2a08e208ec3d107e901de39580770eb5045e256834481fb05cc64940cd899603f2023c047113d02d6161811709f602d444f87b11996211c64688a7023a203406680d0823b0bac13a851301a2146415940b589fe13ec08b80b50f5a1edc0ce814901d102d605a8117033a03a41b380d0816b13ec08b8263191a332c42a88c503aa062c05a881a82370e0c1c2802903d5045e0ce8263022e13ec45f411784c603a408b811b086a13fc441411b84c6045c64688cb0ade0efc074411784c62282086c56f0f6d03de07b8191025903de17f810d01ee04b2086c12d022e049c0864117859a0d4a086c26911b5041e10280ad052e09542a1410591ce2e3207ec513039103e617785c1155503d62bf872081e70ea418c40e58a6e0e4c14940d7806608540f640b580160534008402d81ca21fc07488bb016a00b402740b5816a22dc06b80e91176068c09640e9816a13dc45b40e5816a13e445b40e18a32034206dc2f1075d02d606d80e901c2212c06884b101ca22d438986ad085202d43da40e589f6036a070c0db09f6034425880db116a03840278a710d6a133c07280e989fe21fa072c04f140a2272070c1d301b50376191837c81b70a7445d40d789e622d2066c9c10dae0c7a05ac13b1139024e1308010811f0cf43cc4083916222943aa80d080bf0054280405789f60d4202ac519063e14b42e9404381a21464468402f86ba07ea00ac04309fa075c27d851100aa171423484a7094a12740008543005e067400a82930542157c2cb8171058a1bf4652805f01c100560ce851109e6010c02a84a7094a12740008543005e11a42e285b7099213ec06b82c50312015c0c9801480af14442ba814f05360a8c0a18ca4802b13ec0ce805508ce010c27e84f3099a11a425384a50a221274000854301ae27dc4648189058a0a2408c8111044a00bc04181d7016a33dc44381a702c603a40a08385043e0f3c00a87db0ffe033440140158126037404780570029035e02184cd00aa129c234808309fa050412b40b58b8a05440c182850efd01560ce805509fa13cc38740818756150a02ac51100aa150c036c4fd0755015602184fd03ae1334279862700aa235c11485eb070901560828133078e02d2021c4fb09e6035c06d806d00aa12ac12c8043119227dc0404055833a035c072851109fa036c0c484f3024212940918113088e0dd4279806f01b2235c28884fd0a8615d45758273045a053c02a82b1025609146558ce30505039603680d70002113c279875e80db036c0c481ab00de13cc464819d01ae14442a1849d01b60624133846f0aea123c2f58aeb00da03941a188d081cb12c407289a5041a146438840e58b0616244d2406d80da268a06dc4f301b613f430f40db80de036c14782930c861d440c640db89e614442ad826f09fa338a06bc4f307f61c3a06ac4b504dd020646880811161034e03784f31192234445880d1096214640ed88a4819b1464258858303b2336434082f105ea24c40fb8abb124502fe36e87a8817b078c46240b987762ada040c1d901a101de0ea8010809b01341b98449043501b64e1893501ca24a2027c04f00da25f2027c07709fe013a03bc04f127a13dc084897e80db13ec027406583ee04a202dc5af05d6036c0cc8187040a0a8456284fd07c21db2027c98111b615fc4ba404b8732338a023c7b103822032021c469025900c62be806c8023013c612804b072a30a46558c2707862f1c0c08ad5069a011c0218b7d071200445ee80310172016c30084f5028a059c5fe80d501e6103c066404f809632ac61383c1073a30a2025c0651852013c1bf801d009630946558c27017e2b4c56a83c500ee2f1a032ccab184e012c17d404f809630946558c2707be0202025c01117ba010c5be8031069a1b541bf8c29079e0fac616804b045630aa025c34d06fe24ac671806502260fac616804316fa1b5461480b9185e0f3c268801117ba00c40278cab184e01ac5f6816901a6012c610824302ae131c18781fd184617241ff8289064219cc266804d017a06ca069c04316fa02e46178cab184e01ac60f82170492041c39d404b985e0fac616804316fa02e4268804f1956309c03580bf0096055c611404b815202ac19f863d124e0884111872503a22a4c19640438096010c66f8c251956309c1cf803d04b90336181837681630fbc07a40778dea184c66e86350611010e6128cab008501960088bdd01a6066a025c0bf0ca1010e03b8c28802300440328c2501620f7c066837f00ca010c008804b06ae1b4407c40cd87f6012a058c155185102061e08c2880cb019436a8c2880cb01945e383c30799019605f80110c65010e03280811852010c61284170086309400880bf02ca0bb40668bc6810312a40254065889e012a021c15500232b54569804b00222f1c05f804304d5004608b8081184a0514025814b030a065c5fe820702c2004425184a9185a30ac06b86231a1a04c422d83b9184d00465be80b1009e) (q (ReplayFast.packedGroup 6 0x2b6c48c818d166901fe5a48b6107822d52013c03b07d6004c2dd817d00fe150c05380390046009c0858081091602b2040c18d015901fe1ce8079812601e401b807f0076128c00985bb0101024e07680788103150c01087ca80ff01e401b85750ae615dc3cf89fb01ee0caa03cc03b015201e430d8b4880f300ec00985bb123e127c040403b80760294049803700fe01e42ba85730aee0dbc05b838f05922b6407b81f10f7902de2ba857706de2d2416481cf15c500ee0528093006e004c2ba857716260dbc01d4093873a01e202cc0b700b101fe505809313c20294503842501d601fc4ee40a580f20e6c2b985770952115203cc079014a02e406183a11509030e08980a502222ca205cc0130b760202059c013161e0f045854079802616ec2a1857500f20874053c3ed051901e605280130b76150c05980a701f615cc2bb80b9018601a403c87ec818715d42b980690ff902e600985bb0a86145c2ba852709f2138c01b87b70ae615dc05c87ed060a1ffa05cc5510aae15dc11b82bb05e231a43f780f5100102ce2b980b300d21fca059c0130b76150c053c0390081029621685770b7a12ac2b98050812704444fa407f823227d2020c04100fe279c0f88aac80ff07cc1364041802627c455981ef159d00ee00989f1071e2c22019c03313f600ec4f34013814e029404985750ae615dc2a08013039201044f383bb0802281c09189f4808315d40e480930ae6031c020803d00c200741bf80ef0bd601fc1dd40a78a82024c05285750ae615dc00981c9014e0dbc077814b077502962ba821303920292019c03500662af2052c0a5012600dc2a080b30ca600f45188a370716048451d40b3842602942a080b313b2280c04981410bd227fc1e089fa8167024c01b85750aee029c51b838d101d029e04985750ae614e42808577014e2b0c27385e915be2d1c0f78084814f024c01b838d0722024c2b985770b7617a45a482a903221152052c213014e02cc03480a4816709443ce40a7812615d42bb836f014e024c054c5750ae615dc034828a814f2af410c8af2812702a4053825504a6024c056c5510aae1d9a054c19d068202a41d08b28815315cc2bb8050814f004c65f40a58aea15cc0e480b88127004c2b982c50aea072455b806580d20eea01bc26509ee220c13284fb01a200dc0538519014a024c44080650d1100de06880a90f5a1aec01b80a7063e210a054c26509f60dc44404037814e160c052826509f622041d684ad01520344340803719b207dc06d40a981c2029a049c0a701c2029c2c1826509f60eb4068887d0126063c01b409384ca13ec44080930ae619bc153808b048d00de01b8cd8814f029c44440a584ca13ec05240a787460992049c26509f6024c4418513014b202444081170f59024e27b826480fb0de4012c07d033a009203ec58f0b2e08dc2ca88c9014a01bc012807d114a230c45887d101a20c141d88887012606441dd806b0e19024e1fd88c90a260b140058092814b0054012407d8b1e01f444b4025804a01f62cb823680df12b425889bc804b00942c788970b1e22940168595119201f403788c280fb13f40ef888680f32324037c4ad050d00962c7805080330c2c3ee8199031e067436c806f0abe07d42a98195027a02b401283490032082a037c30b0fba0b9457e829702ba03f2036c4f709fe0ca200cc205158900260348009000e13cc27d801900da165c27e837880db23244c882c50016004202dc2bf0709002602d809f09fa005415c805b04ee002202dc4f309fa016c054838480b7015c00380150341002628a854309e6143400440318e7a03742a140198032033c27d80d2803313f42798ce309e6070c0f384fb000e0b1403780111192002e09587bc8013001c02b84f3002a093c0d040078e86001c00c8009021e0af2004c51504ea002c2a18009076d006628a82750016150c00380a50012015c175809f002f0b8438e801b19ba049a005c00709fa0294004805704ea0bac00a8515014e070c04e800b013e0844170400b89fa005415c400789fa13ec00b800700da2b1400b81c5014e070c0048057002a0bac3a185150aea171c00c800b0246046403e401980b6002402b85150aea0bac2e3806d158a005c26480a7038613cc27d80150e8605ec236836d0985005e0368ac5014e070c1f8800900ae13ec279805b002a13f401682eb0a2a15d40ac826f018615942b085670b8e184466e846d025a02742f9801904822324108813d085a005c018829505e2045447787f700f226ca053c00900ae13340d2815880fb0e1c236405b801209d41758515016608d427980570c1617bc2cd40098e86016c18585150e8609d402d831500121e442a140098e86035400a85750cc614542d782b500b6029c004866b02b2069403e40d5831e15d409d8662801309d41a580b2800f09d428a85af07ba001c00481431a15033e27e859709e60de2031c36901a900be27e802f0a2213cc1ba402f805e0dac2798ce2805f01b42888015014e2834017830b019d00be279802f09fa09346708382805f156c149802f052e0c544e28063002a029c288815b194603c40bf833b0552095a053c0a701560c4c29782ce8297204c405867f101901a635e813280cf01a4033407d838601f2045c3630115052622680b4800717240018389001f13dc19440039166) (ReplayFast.packedGroup 6 0x11607880b908e2030a00bc017033a035a01bc1bb0151005e00480b1083619c400b402f871a00da012c38f006d006e1c88036803310d401b400f800a015a004c0050012035400180b7000e003c51a80d705ea290c06d400f80120054003802d01aa02dc00780d6802f3464054400f876a036a004c0d1001201a451a84af077a11fc00781f71062000a007c005000e28d403483b3095e035c05b801705ce054413d827f01a6161c17b85b50006001405b82e70b622bc4202802d01ce032a005c4f70191001603680050036002c06780190089002e005825b019600240348019063a03da002c00b000a0ba41538025001e144c004801700d20a5c06885170a7212fc4fb83bc801f002c00280488017003c029800b00321404017807c801f003c029c00b003213f427f804581ee007e0348065003d00c6068804500d1002e00c80310abe165c2c7801b002e03dc003820f18c6002a018c06d0a2600c400d82e70012006400280170a020a5c147853900be328c0fb82e080630014004805d00d203443c281bf003203dc0ff817706be00c429b854101ca0a5c03881028063014c02e801901ee002403480d1000a16bc28985010f0a02b407781bf000601bc1688055074200741ab837b02be00c406085170b8a01cc05782f3044e03aa039c85f06b603a202fc517003213fc07b80d1146a01bc340404580ca1e12021c0130701006e036801b001213f4017801900f9002e162800b0021006e00c80f7146a006c03280070086034c06a834701ad010e00380b3014a06e4053401f895a0a4200dc1cb00d1006627c80030e4a13cc01b846f000a13dc03480d100321c6c35686b50d26130406e83f30791006603c8068800b000c03680d1000a009400c829308de005403483a701950066036800301a2001401283b101ea024400a80690a2e149c2ed82d301ee1b142d680ff006e0fec2278018800b000c036801500d2006c28b852f0a4e03dc06884ad07620b4c36285ad01fe00dc346846f0bb2054c0768004803701b400a8a3500361a34237841d09a6020a00dc06d002a01a401b83630036144c00180d1076228d40c8801f052611bc20e8c770982101c04783ca803f00dc036801500d2165408480f680370344036801f000e006a00fc06d003e165402f855d0732208200fc06d052e007c02f863d04bd007e1388135000601b400a84f900d200dc1b183b1039201945538c1c803701b400d8017052d006e03685970b2a03dc02f83fb0d1a04e412f848104c20b1403b837c803300041494017800e0bc40048a350bce035a003c19d002e066400c818f000e04a4280801f02b2337400d807500e62b1200fc1b100ea2b1404e866a8033063c00b8743000e14040cc801f0a52184c562401781a2005c289827504be2b141fb83fd0086063c00c40438e86061c02282ce803309d41758513002e2b141fe82e103ee13e400380690d12010c07b4017833213e41f682750a26063c175801705c2006405d40fb8e2600da06ec75501b901a603488c2812301a4048406f80d201ba005c069001501ae034806a80ef01a403b408380d2020a047c069011d010e034804281ef01a446440f580d20aba078c06915c103be034875081db01a43bc40eb80d225e2074c069122d0376034899681b701a445240d780d221d206ac06910c5034e0348852819701a444b40c380d2269205cc069137502de03488d0816701a43e940b180d22062056c0690f1d02a603487bc814f01a43ed40a580d21f1a029c597063629940bc82e304fe16bc3b080091392014c09e4097886200da049c3f3006d0246171828f052e2324237851706a9023640d87bf10aa21dc04688ca81030d8401b407f9896311422d8c0280f30d8c01b405d89ee13fc1bc40138026032a02ac013072d014e00982808083004c029403980261792019c0130819008e0098358803f0bac0cc8187060e007a001c0230082015401988490a3a00e442e802d0066000c45983710e06025c44d4039806600e4153888d063a13dc45640558f6600cc00188b300ba0154068405d915a13dc0194039807200544558039004604b42b788b10a3a000c4248a73116501661b28036808300e400a88aa8077004c57540398066000c01c88491166008c016813f113500e601984fb1156000c459802d03a613dc27f888d115a226c19880368047008c4354033916204cc64b816d0765008e01181251161008e05a845109fe00dc0a480e91136223427d84f7115622b4001836505ba22ca010c56f026231e40ba84c50bf6153414c4013804600840098033004600e40808b24807300dc01c838b0f3e2c72009c0130b7606d201cc023023e02440114021804200ce08f8022804314dc0118121164a2ca40118021074a2c74013c38b006d008e03c80130aea16fc2b985bb004613e41ce8543004e067c3e089e704620192013c0130b7601e41ce854309f200ec05880ad007605cc0118079073a0fac00985510b76209c354819d0332041c0f0402380f20e7403c801307320e8427c85bb0a86009c01d83eb0aea15cc2bb80a700721a54011821d008201fc0db8013082201e41c480330082017430484230b76150c248808100b204745a3405980f20e240098411008201742ff8d130aea15cc05983c115be2b0c540823f05aa08f406b8059042608241dd408194fa))) (q (ReplayFast.packedGroup 6 0x384035400381c2007c427400180ee00140008019003e000410080030002011401380d9000e00ec03980250016012c1d580410c3e016c07182ad0022002400681ef009e2e22006c0010076011404286990f7d002e0008045004e03640058385000602ac01b800c8017000c0008045004e0364039827f0081001e0048001008a008a001c01f00020114013801d001600140048003021a1efc00380130052006c042841b18261c0c3ea80bf00fe2b9c3d8401b800a0a9c036808b003500a600480350001004e00480d90426144c0a3836f010a2e2406c814500f600e45e8400780060074013800901b2051400081c9043a084c2898147000e02145c480130c4e01ec5e840038012000c011c21d0705004e32387410a85000e0048001006a0074013811b07fe1504012800100ea14fc046801101b200a403c80830706000c000861f0d9e004c011805b03de077416c80f88053187c3678043000600cc1be813700ad009e0908000803b000401d8009003a007c005802700521ea401687b100d204fc02f4029802200042168005005201244268059005a211c02e885480530754450802d119604fc03540278016021c0f4401d808a000200dc031170d002e00c8001802a000400f870e8003007c0048025002a006c01780010052009c015808f003a01f405f807f05ee002c042836f188202241c2402b804a0054000801b0052009c047801d00a2002405f807f008e0bdc01e85d50d421c0c40988150d5e12b407d4029812a20ac6708415007e00a401540279832009c6718c12807b11dc001400b84b211bc19787a88003005400f808100c20024005807d000200ba005c095007e00a40e640018016144c2a1800107de00f405d822e803b00740388052803b01f4465804d0156005400e404d809a07a4047c07300a5013603e87bf0022075403e805300e62152017c081005e002c012808f004e013400e408f818a020600f8080805f007c00a8061075600ba030c0150a82009400d80c704960182017c015005e020600d870f004900be00a8009001600942a18513019a306404987d48037012c017802700362e22017cc49005e2e3a027c0810126013a026c3eb1896124c01640298052027c1bf4037806e0c42003c04d000d023601b80a2811700dc17e400d801a001a044c0370659021e01b829e81071b24003407f806e0aaa03ecc8d000d01e601b85ea80ef0b0400340758b4e001a039c593000d01c62c8800680df00dc434406d806e0c9a035c03710e101a601b87aa80cf00dc4374065806e21da031c0371081014e1018006808b114c003403580760dba012c00709fe00dc00380250282014c0088045089a0194055809f079e0fac04a8c55171a071c623803500c6019c61e88f704ad018e012816900c5019600384fb008a08741bf406382262fc2029c007008a13dc06681ae808b001c27d8007182e009422880450faa014c3d88025085a2c8c031846f0bc5018e62a847500bf00143df4053800e00dc60b804500be2e3401284510faa041402381f3002230f41298279000a026c02980bc80bf04840124045982e009402f8c3d008a04845c6404583e6011202fc007004a13dc1398121008a0414008868303c901160038025089a0112012c00709ee314c02f80251719017e00e8383013e1c22012c02519c6311a029c47518a900ee226800680331144003400f800e00dc00c800509f621dc45388c5089a074c00784f70f7e215404688cb0b1a075401d8865037a026200cc007002a007c02f84fb0032228400b889e8033001c27d802d003211d4068809300a6125428c86a306e222fa02fc015003e187c00384450e1e0962024c00700da226402f8845006e21a444582f7009215bc521800280930124003405f800e017c28e804e80bf00dc003888b002a0064434859305820014101805f092e1aac28f833705e2018c13f87c280c700dc4348899076a216202fc00508ea226202dcc1316f600bc1008c168017002c00340518b061614450404586de02146234037800e13fc00384fb000e014401b836f025e00b41618005008a222c44c809308ea311c3b28c4a808b001c27b800500a204bc01680b5085a016c022405d8b0a0b5a02dc007016a10b41994051806e022c119404989f62242022c89f118a0ce416b40378292001a018cce30e1e31040178c42803b001c27b8384801f001c27f80070b8a17040e9803109f600dc101855d001e00741b984190d3a0874079816e806f001c27b85a9006e012c00e4037800e13dc2db8569008100c600380b50b8213dc1ba401f89ee001a00ec007002a1d5c368801d0b22001c05a805a803b001c12081190405005627f8006801f001c27f8007003a13dc1c1400989f6001e0018009001e00140038015008a03dc4e680d0801313cc003c00f0006036c0048049000e01a42b782b701a9002600480b100d215bc003841f0a3600dc0564007800e035a007c005016d001e00780070061003e279800e802f01e40bb400f800e000c00b801f002a0014288805d00c6003c16d808700a10176002801f002a000c242804519c2003c16d808900d60cd4068405181a21214022806b0669007e07b8007003d005e002801713ee014200bc9f7002d015e03f802f03b9014605b802d01b601441df404983220024024405581021afa029c0190359) (q (ReplayFast.packedGroup 2 0x40048891000e227a000c00f000a000400a889900b20a92000c001001e12ec001800b002a007c00682f70ba6161c38285b301be224c02c8020801b005c427400b800a0194004800b003e01aa005c00f00ce01a403780e10002018c06f86bb0d5e0282003c403012e0152001c01f01c222fc001856f14e6) (ReplayFast.packedGroup 0 0x3c004801500021ebc3db87b1012e273a000c015001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23693 : (runProg 6 (evenMask 217) (s23693,get4 s23693 0) p23693).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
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
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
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
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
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
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h26 h28 h30 h38 h46 h54 h61 h64 h76 h80 h84 h90 h99 h102 h107 h109 h116 h117 h120 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u35 := (R u99 Z1765 99)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s23693 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5189 u84 84) u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1046,Z6008,Z1046,Z1046⟩,⟨Z2083,(R Z7353 u28 28),Z2083,Z2083⟩,Z3352⟩,⟨⟨Z294,(R (R Z5357 u26 26) u90 90),Z294,Z294⟩,⟨(R u121 Z1277 121),Z6214,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2435,Z3675⟩,⟨⟨(R Z517 u12 12),(R Z5517 u117 117),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1578,Z6490,Z1578,Z1578⟩,(R u116 (R Z2716 u84 84) 116),Z3881⟩,⟨⟨(R u80 (R u76 Z785 76) 80),Z5772,(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z6813,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,(R u57 Z3022 57),(R Z4648 u109 109)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5227 u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1104,Z6048,Z1104,Z1104⟩,⟨Z2187,(R Z7578 u28 28),Z2187,Z2187⟩,Z3422⟩,⟨⟨(R u71 Z324 71),(R (R (R Z5385 u26 26) u90 90) u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1373,Z6274,Z1373,Z1373⟩,(R u80 Z2487 80),Z3758⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R (R Z5562 u109 109) u117 117),(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨Z1597,(R Z6548 u28 28),Z1597,Z1597⟩,(R Z2848 u56 56),(R Z4124 u84 84)⟩,⟨⟨(R u80 Z808 80),(R Z5810 u107 107),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u116 (R u99 Z1852 99) 116),Z6888,(R u116 (R u99 Z1852 99) 116),(R u116 (R u99 Z1852 99) 116)⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z5065 u84 84) u109 109)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5314 u26 26) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1137 7),Z6098,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2259,(R Z7733 u28 28),Z2259,Z2259⟩,Z3510⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5404 u26 26) u90 90) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u76 Z1430 76),Z6380,(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R (R Z2583 u52 52) u54 54),Z3801⟩,⟨⟨(R Z650 u109 109),Z5667,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u80 Z1649 80),Z6598,(R u80 Z1649 80),(R u80 Z1649 80)⟩,(R u120 (R u116 Z2923 116) 120),(R (R Z4256 u26 26) u90 90)⟩,⟨⟨Z877,Z5868,Z877,Z877⟩,⟨(R u38 Z1925 38),(R Z6922 u28 28),(R u38 Z1925 38),(R u38 Z1925 38)⟩,(R u126 Z3207 126),(R Z5088 u84 84)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R (R Z5336 u26 26) u90 90) u117 117),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u71 Z1174 71),Z6152,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R (R Z2318 u46 46) u61 61),Z3589⟩,⟨⟨(R u65 Z424 65),(R Z5435 u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1498,Z6432,Z1498,Z1498⟩,(R u116 (R u99 Z2645 99) 116),Z3858⟩,⟨⟨(R u7 Z716 7),Z5688,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u38 Z1723 38),Z6674,(R u38 Z1723 38),(R u38 Z1723 38)⟩,(R u121 Z2958 121),Z4400⟩,⟨⟨Z943,Z5962,Z943,Z943⟩,⟨(R u71 Z2012 71),Z7147,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R Z3260 u128 128),(R (R Z5129 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z5196 u26 26) u90 90),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1070,Z6016,Z1070,Z1070⟩,⟨(R u121 Z2117 121),(R Z7361 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3359⟩,⟨⟨(R Z298 u102 102),(R (R Z5362 u26 26) u90 90),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1341,Z6230,Z1341,Z1341⟩,(R (R Z2450 u107 107) u109 109),Z3708⟩,⟨⟨(R u76 Z522 76),(R Z5524 u109 109),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1582,Z6502,Z1582,Z1582⟩,Z2738,Z3885⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R (R Z5790 u107 107) u109 109),(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨Z1818,(R Z6840 u28 28),Z1818,Z1818⟩,(R u57 Z3032 57),(R Z4907 u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5249 u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1113,Z6060,Z1113,Z1113⟩,⟨Z2208,(R Z7592 u28 28),Z2208,Z2208⟩,Z3428⟩,⟨⟨(R u71 Z331 71),(R (R (R Z5390 u26 26) u90 90) u109 109),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1378,Z6284,Z1378,Z1378⟩,(R u80 Z2498 80),Z3763⟩,⟨⟨Z606,(R Z5582 u117 117),Z606,Z606⟩,⟨Z1602,(R Z6554 u28 28),Z1602,Z1602⟩,(R u120 Z2857 120),(R (R Z4176 u84 84) u117 117)⟩,⟨⟨(R u1 Z823 1),(R Z5821 u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u116 Z1860 116),Z6892,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u116 Z3106 116),(R (R (R Z5073 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5319 u26 26) u90 90) u109 109),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1145 7),Z6108,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2282,(R Z7744 u28 28),Z2282,Z2282⟩,Z3521⟩,⟨⟨(R u71 Z367 71),(R (R Z5410 u26 26) u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1459,Z6392,Z1459,Z1459⟩,(R u116 Z2590 116),Z3818⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R (R Z5672 u107 107) u109 109),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R u1 Z1677 1),Z6614,(R u1 Z1677 1),(R u1 Z1677 1)⟩,(R u57 Z2941 57),(R (R Z4295 u26 26) u90 90)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5902,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R (R u38 Z1945 38) u46 46) u54 54),(R Z6972 u28 28),(R (R (R u38 Z1945 38) u46 46) u54 54),(R (R (R u38 Z1945 38) u46 46) u54 54)⟩,Z3211,(R Z5101 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5342 u26 26) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1193,Z6172,Z1193,Z1193⟩,(R u126 Z2390 126),Z3610⟩,⟨⟨Z436,Z5449,Z436,Z436⟩,⟨(R u126 Z1536 126),Z6448,(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u99 Z2651 99),Z3863⟩,⟨⟨(R u7 Z723 7),Z5693,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1746,Z6688,Z1746,Z1746⟩,(R u121 Z2963 121),(R Z4484 u109 109)⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z5976,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u71 Z2019 71),Z7185,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3319,(R Z5150 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5201 u26 26) u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1075 u117 117),Z6029,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2151,(R Z7522 u28 28),Z2151,Z2151⟩,Z3378⟩,⟨⟨(R u7 Z314 7),(R (R Z5376 u26 26) u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1358,Z6248,Z1358,Z1358⟩,Z2454,Z3716⟩,⟨⟨(R u80 (R u76 Z578 76) 80),(R (R Z5551 u107 107) u109 109),(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,⟨Z1586,Z6516,Z1586,Z1586⟩,(R u126 (R u120 Z2809 120) 126),(R (R Z4060 u26 26) u90 90)⟩,⟨⟨(R u80 (R u76 Z797 76) 80),(R (R Z5795 u107 107) u109 109),(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨Z1836,(R Z6845 u28 28),Z1836,Z1836⟩,(R u121 Z3046 121),Z4953⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5284 u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1124,Z6070,Z1124,Z1124⟩,⟨Z2244,Z7607,Z2244,Z2244⟩,Z3446⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5395 u26 26) u90 90) u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1388,Z6356,Z1388,Z1388⟩,(R u57 Z2518 57),Z3778⟩,⟨⟨Z621,(R Z5630 u109 109),Z621,Z621⟩,⟨Z1606,(R Z6568 u28 28),Z1606,Z1606⟩,Z2869,Z4200⟩,⟨⟨(R u65 Z843 65),(R Z5831 u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u38 Z1879 38),Z6897,(R u38 Z1879 38),(R u38 Z1879 38)⟩,(R u126 (R u121 Z3157 121) 126),(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z5323 u26 26) u90 90) u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1158 71),Z6124,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u76 Z2287 76),(R Z7755 u28 28),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3534⟩,⟨⟨Z387,(R (R Z5417 u26 26) u90 90),Z387,Z387⟩,⟨(R (R Z1470 u30 30) u61 61),Z6408,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2613,Z3830⟩,⟨⟨Z683,(R (R Z5676 u107 107) u117 117),Z683,Z683⟩,⟨(R u65 Z1694 65),Z6654,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z2949 121),(R (R Z4308 u26 26) u90 90)⟩,⟨⟨Z917,Z5922,Z917,Z917⟩,⟨(R u7 Z1981 7),(R Z6993 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R Z3232 u61 61) u64 64),(R (R Z5111 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5347 u26 26) u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1207 u56 56),Z6188,(R Z1207 u56 56),(R Z1207 u56 56)⟩,Z2402,Z3615⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z5487 u109 109),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1553,Z6460,Z1553,Z1553⟩,(R u99 Z2659 99),Z3873⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5703 u117 117),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R Z1760 u102 102),Z6713,(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u62 (R u57 Z2971 57) 62),Z4584⟩,⟨⟨Z976,Z5986,Z976,Z976⟩,⟨Z2030,(R Z7252 u28 28),Z2030,Z2030⟩,Z3324,(R (R Z5158 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5206 u26 26) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1082,Z6036,Z1082,Z1082⟩,⟨Z2180,(R Z7527 u28 28),Z2180,Z2180⟩,Z3386⟩,⟨⟨(R u71 Z318 71),(R (R Z5381 u26 26) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1363 u28 28),Z6260,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R (R (R Z2478 u16 16) u46 46) u64 64),Z3738⟩,⟨⟨(R u80 (R u76 Z584 76) 80),(R Z5558 u107 107),(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨Z1591,(R Z6534 u28 28),Z1591,Z1591⟩,Z2836,(R Z4092 u109 109)⟩,⟨⟨(R u80 (R u76 Z801 76) 80),(R Z5801 u107 107),(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨(R u116 (R u99 Z1847 99) 116),Z6878,(R u116 (R u99 Z1847 99) 116),(R u116 (R u99 Z1847 99) 116)⟩,(R u121 Z3059 121),(R Z5027 u107 107)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5306,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1128,Z6084,Z1128,Z1128⟩,⟨Z2250,(R Z7646 u28 28),Z2250,Z2250⟩,Z3501⟩,⟨⟨(R u7 Z341 7),(R (R (R Z5399 u26 26) u90 90) u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1392,(R Z6364 u28 28),Z1392,Z1392⟩,(R Z2556 u117 117),Z3784⟩,⟨⟨Z637,(R Z5663 u107 107),Z637,Z637⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z6584,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,(R u120 (R u116 Z2911 116) 120),Z4228⟩,⟨⟨(R u65 Z853 65),Z5841,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1919 u102 102) u109 109),Z6909,(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,(R u126 Z3199 126),(R (R (R Z5083 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z5330 u26 26) u90 90),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u71 Z1167 71),Z6138,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2308,Z7812,Z2308,Z2308⟩,Z3550⟩,⟨⟨(R u1 Z404 1),(R Z5423 u109 109),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1490,Z6418,Z1490,Z1490⟩,(R Z2635 u52 52),Z3839⟩,⟨⟨(R u80 Z693 80),(R (R Z5683 u109 109) u117 117),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z6662,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,(R u121 Z2954 121),(R Z4340 u109 109)⟩,⟨⟨Z938,Z5954,Z938,Z938⟩,⟨(R u7 Z1993 7),Z7024,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3254,(R (R Z5119 u84 84) u109 109)⟩⟩,⟨⟨⟨(R u38 Z267 38),(R (R Z5353 u26 26) u90 90),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R Z1229 u84 84),Z6200,(R Z1229 u84 84),(R Z1229 u84 84)⟩,Z2415,Z3653⟩,⟨⟨(R Z491 u90 90),Z5508,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1564,Z6476,Z1564,Z1564⟩,(R u120 (R u116 Z2698 116) 120),Z3877⟩,⟨⟨(R u71 Z746 71),(R Z5759 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1764 u102 102),(R Z6769 u28 28),(R Z1764 u102 102),(R Z1764 u102 102)⟩,Z3018,(R Z4616 u107 107)⟩,⟨⟨Z1032,Z5996,Z1032,Z1032⟩,⟨(R u120 Z2064 120),Z7278,(R u120 Z2064 120),(R u120 Z2064 120)⟩,Z3333,(R (R Z5171 u84 84) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5192 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1049,Z6010,Z1049,Z1049⟩,⟨(R u57 Z2086 57),(R Z7354 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3353⟩,⟨⟨(R Z295 u102 102),(R (R Z5358 u26 26) u90 90),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u121 Z1279 121),Z6216,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2437,Z3677⟩,⟨⟨(R Z518 u12 12),Z5520,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1579,Z6492,Z1579,Z1579⟩,Z2731,Z3882⟩,⟨⟨(R u80 Z787 80),Z5773,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R (R u99 (R Z1815 u67 67) 99) u107 107),Z6814,(R (R u99 (R Z1815 u67 67) 99) u107 107),(R (R u99 (R Z1815 u67 67) 99) u107 107)⟩,(R u57 Z3029 57),Z4668⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5231 u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1105,Z6050,Z1105,Z1105⟩,⟨Z2188,(R Z7588 u28 28),Z2188,Z2188⟩,Z3424⟩,⟨⟨(R u71 Z325 71),(R (R (R (R Z5386 u26 26) u90 90) u107 107) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1374,Z6276,Z1374,Z1374⟩,(R u80 Z2489 80),Z3759⟩,⟨⟨(R u80 (R u76 Z591 76) 80),(R Z5564 u109 109),(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,⟨Z1598,(R Z6549 u28 28),Z1598,Z1598⟩,(R Z2849 u56 56),(R Z4131 u84 84)⟩,⟨⟨Z811,(R (R Z5812 u107 107) u117 117),Z811,Z811⟩,⟨(R u99 Z1853 99),Z6889,(R u99 Z1853 99),(R u99 Z1853 99)⟩,(R (R Z3094 u28 28) u64 64),(R Z5068 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5315 u26 26) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1139 7),Z6100,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2279,(R Z7736 u28 28),Z2279,Z2279⟩,Z3515⟩,⟨⟨(R u71 Z364 71),(R (R Z5406 u26 26) u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u76 Z1439 76),Z6382,(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R Z2585 u54 54),Z3803⟩,⟨⟨(R Z651 u109 109),(R Z5668 u117 117),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R Z1654 u128 128),Z6600,(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R (R u120 Z2928 120) u128 128),(R (R Z4260 u26 26) u90 90)⟩,⟨⟨Z897,(R Z5871 u117 117),Z897,Z897⟩,⟨(R u38 Z1928 38),(R Z6949 u28 28),(R u38 Z1928 38),(R u38 Z1928 38)⟩,(R u126 Z3208 126),(R Z5089 u84 84)⟩⟩,⟨⟨⟨Z194,(R (R Z5338 u26 26) u90 90),Z194,Z194⟩,⟨(R u71 Z1175 71),Z6154,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R Z2319 u46 46) u61 61),Z3591⟩,⟨⟨(R u65 Z427 65),Z5436,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1499,Z6434,Z1499,Z1499⟩,(R u116 Z2646 116),Z3859⟩,⟨⟨(R u7 Z719 7),(R Z5689 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u38 Z1724 38),Z6678,(R u38 Z1724 38),(R u38 Z1724 38)⟩,(R u121 Z2960 121),Z4404⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z5964,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u71 Z2013 71),Z7158,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R Z3261 u128 128),(R Z5132 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5198 u26 26) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1072 u117 117),Z6018,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u121 Z2119 121),Z7367,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3372⟩,⟨⟨(R u7 Z304 7),(R (R (R Z5373 u26 26) u90 90) u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1352,Z6232,Z1352,Z1352⟩,(R Z2451 u109 109),Z3710⟩,⟨⟨(R (R Z545 u67 67) u107 107),Z5526,(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨Z1583,Z6510,Z1583,Z1583⟩,(R (R Z2740 u54 54) u61 61),Z3886⟩,⟨⟨(R u80 Z794 80),(R (R Z5791 u107 107) u109 109),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1829,(R Z6842 u28 28),Z1829,Z1829⟩,(R u57 Z3033 57),(R (R Z4940 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z5257,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1114,(R Z6062 u28 28),Z1114,Z1114⟩,⟨(R Z2210 u35 35),(R Z7593 u28 28),(R Z2210 u35 35),(R Z2210 u35 35)⟩,Z3441⟩,⟨⟨(R u71 Z332 71),(R (R (R Z5391 u26 26) u90 90) u109 109),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1379,Z6292,Z1379,Z1379⟩,(R Z2501 u128 128),Z3764⟩,⟨⟨Z609,(R Z5583 u117 117),Z609,Z609⟩,⟨Z1603,(R Z6558 u28 28),Z1603,Z1603⟩,(R u120 Z2858 120),(R Z4184 u84 84)⟩,⟨⟨(R u1 Z828 1),(R Z5822 u109 109),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u116 Z1863 116),Z6893,(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u116 Z3117 116),(R (R (R Z5075 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5320 u26 26) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1146 7),Z6118,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u76 Z2283 76),(R Z7745 u28 28),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3522⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z5411 u26 26) u90 90),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1461,Z6400,Z1461,Z1461⟩,(R u116 Z2599 116),Z3823⟩,⟨⟨(R u80 Z679 80),(R Z5673 u107 107),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u1 Z1678 1),Z6618,(R u1 Z1678 1),(R u1 Z1678 1)⟩,(R u57 Z2945 57),(R (R (R Z4299 u26 26) u90 90) u117 117)⟩,⟨⟨(R Z913 u84 84),Z5906,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R (R u38 Z1949 38) u46 46) u54 54),Z6973,(R (R (R u38 Z1949 38) u46 46) u54 54),(R (R (R u38 Z1949 38) u46 46) u54 54)⟩,Z3228,(R Z5102 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5344 u26 26) u90 90) u109 109),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1203,Z6180,Z1203,Z1203⟩,(R u126 Z2393 126),Z3611⟩,⟨⟨Z440,(R Z5480 u107 107),Z440,Z440⟩,⟨(R u126 Z1541 126),Z6452,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u99 Z2655 99),Z3864⟩,⟨⟨(R u7 Z725 7),(R Z5694 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1752,Z6692,Z1752,Z1752⟩,(R u121 Z2964 121),(R Z4500 u117 117)⟩,⟨⟨(R Z969 u67 67),Z5978,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z7205 u28 28),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,Z3320,(R Z5151 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5202 u26 26) u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1076,Z6030,Z1076,Z1076⟩,⟨(R Z2157 u46 46),(R Z7523 u28 28),(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3382⟩,⟨⟨(R u7 Z315 7),(R (R Z5377 u26 26) u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1359,Z6252,Z1359,Z1359⟩,Z2459,Z3733⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R Z5552 u107 107),(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨Z1588,Z6518,Z1588,Z1588⟩,(R u126 (R u120 Z2813 120) 126),Z4064⟩,⟨⟨(R u80 Z798 80),(R Z5796 u107 107),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R (R Z1839 u35 35) u52 52),Z6857,(R (R Z1839 u35 35) u52 52),(R (R Z1839 u35 35) u52 52)⟩,(R u121 Z3048 121),Z4965⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5288 u109 109) u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1125,Z6078,Z1125,Z1125⟩,⟨Z2245,Z7608,Z2245,Z2245⟩,Z3447⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5396 u26 26) u90 90) u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1389,Z6358,Z1389,Z1389⟩,(R u121 Z2535 121),Z3780⟩,⟨⟨Z623,(R Z5631 u109 109),Z623,Z623⟩,⟨(R (R (R Z1627 u16 16) u28 28) u30 30),Z6572,(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R (R Z1627 u16 16) u28 28) u30 30)⟩,(R Z2877 u117 117),Z4208⟩,⟨⟨(R u65 Z845 65),(R (R Z5833 u109 109) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1885,Z6898,Z1885,Z1885⟩,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R (R (R Z5080 u26 26) u84 84) u90 90) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5325 u26 26) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1161 71),(R Z6130 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u76 Z2288 76),(R Z7759 u28 28),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3545⟩,⟨⟨(R u1 Z389 1),Z5418,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1475,(R Z6410 u28 28),Z1475,Z1475⟩,Z2626,Z3833⟩,⟨⟨Z687,(R Z5678 u107 107),Z687,Z687⟩,⟨(R u65 Z1695 65),Z6656,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 Z2951 121),Z4316⟩,⟨⟨Z922,Z5930,Z922,Z922⟩,⟨(R u7 Z1986 7),(R Z6995 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R Z3233 u61 61) u64 64),(R Z5113 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5348 u26 26) u90 90) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u120 Z1212 120),Z6192,(R u120 Z1212 120),(R u120 Z1212 120)⟩,Z2404,Z3616⟩,⟨⟨(R Z462 u12 12),Z5493,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1554,Z6462,Z1554,Z1554⟩,(R u120 (R u116 Z2693 116) 120),Z3874⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z5707,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R Z1761 u102 102),Z6723,(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u126 (R u121 Z2992 121) 126),(R Z4596 u107 107)⟩,⟨⟨Z982,Z5988,Z982,Z982⟩,⟨(R u38 Z2041 38),Z7262,(R u38 Z2041 38),(R u38 Z2041 38)⟩,Z3325,(R (R Z5163 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5207 u26 26) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1088,Z6038,Z1088,Z1088⟩,⟨Z2183,(R Z7530 u28 28),Z2183,Z2183⟩,Z3388⟩,⟨⟨(R u71 Z320 71),(R (R (R (R Z5382 u26 26) u90 90) u107 107) u109 109),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1368,Z6262,Z1368,Z1368⟩,(R (R (R Z2480 u16 16) u46 46) u64 64),Z3739⟩,⟨⟨(R u80 (R u76 Z585 76) 80),(R Z5559 u109 109),(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨Z1592,(R Z6536 u28 28),Z1592,Z1592⟩,Z2837,(R Z4108 u117 117)⟩,⟨⟨(R u80 (R u76 Z802 76) 80),(R Z5802 u107 107),(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨(R u99 Z1849 99),Z6884,(R u99 Z1849 99),(R u99 Z1849 99)⟩,(R Z3069 u107 107),(R (R (R Z5057 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5308 u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1129,Z6086,Z1129,Z1129⟩,⟨Z2253,Z7659,Z2253,Z2253⟩,Z3503⟩,⟨⟨(R u7 Z344 7),(R (R Z5401 u26 26) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1393,Z6368,Z1393,Z1393⟩,Z2560,Z3786⟩,⟨⟨Z646,(R Z5664 u109 109),Z646,Z646⟩,⟨Z1637,Z6586,Z1637,Z1637⟩,(R u120 Z2914 120),Z4236⟩,⟨⟨(R u65 Z854 65),Z5852,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),Z6911,(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,(R u126 Z3204 126),(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R Z5331 u26 26) u90 90) u107 107),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u71 Z1169 71),Z6146,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2310,Z7843,Z2310,Z2310⟩,Z3572⟩,⟨⟨(R u1 Z405 1),(R Z5427 u117 117),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1495,Z6426,Z1495,Z1495⟩,(R (R Z2637 u35 35) u52 52),Z3840⟩,⟨⟨Z696,(R Z5685 u109 109),Z696,Z696⟩,⟨(R u65 Z1703 65),Z6664,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 Z2955 121),Z4364⟩,⟨⟨Z940,Z5956,Z940,Z940⟩,⟨(R u7 Z1997 7),Z7031,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3257,(R Z5125 u84 84)⟩⟩,⟨⟨⟨Z268,(R (R (R Z5354 u26 26) u90 90) u107 107),Z268,Z268⟩,⟨Z1235,Z6202,Z1235,Z1235⟩,Z2417,Z3658⟩,⟨⟨Z493,Z5509,Z493,Z493⟩,⟨Z1565,Z6478,Z1565,Z1565⟩,(R u120 (R u116 Z2703 116) 120),Z3878⟩,⟨⟨(R u71 Z748 71),(R Z5766 u109 109),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u99 Z1792 99),(R Z6796 u28 28),(R u99 Z1792 99),(R u99 Z1792 99)⟩,(R u57 Z3019 57),(R Z4624 u109 109)⟩,⟨⟨Z1038,Z5998,Z1038,Z1038⟩,⟨(R u120 Z2073 120),(R Z7310 u28 28),(R u120 Z2073 120),(R u120 Z2073 120)⟩,Z3339,(R Z5176 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5193 u26 26) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1050,Z6012,Z1050,Z1050⟩,⟨(R u57 Z2089 57),(R Z7356 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3355⟩,⟨⟨(R Z296 u102 102),(R (R (R Z5359 u26 26) u90 90) u117 117),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u121 Z1280 121),Z6218,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R Z2448 u107 107) u109 109),Z3696⟩,⟨⟨Z519,Z5522,Z519,Z519⟩,⟨Z1580,(R Z6496 u28 28),Z1580,Z1580⟩,Z2732,Z3883⟩,⟨⟨(R u80 Z788 80),Z5777,(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R (R u99 (R Z1816 u67 67) 99) u107 107),(R Z6829 u28 28),(R (R u99 (R Z1816 u67 67) 99) u107 107),(R (R u99 (R Z1816 u67 67) 99) u107 107)⟩,(R u57 Z3030 57),(R Z4716 u117 117)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5243 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1107,Z6052,Z1107,Z1107⟩,⟨Z2196,(R Z7589 u28 28),Z2196,Z2196⟩,Z3425⟩,⟨⟨(R u71 Z326 71),(R (R (R Z5388 u26 26) u90 90) u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1375,Z6278,Z1375,Z1375⟩,(R u80 Z2493 80),Z3760⟩,⟨⟨(R u76 Z596 76),(R Z5565 u109 109),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1600,(R Z6550 u28 28),Z1600,Z1600⟩,(R Z2850 u56 56),(R Z4136 u84 84)⟩,⟨⟨(R u1 Z814 1),(R Z5816 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u116 (R u99 Z1854 99) 116),Z6890,(R u116 (R u99 Z1854 99) 116),(R u116 (R u99 Z1854 99) 116)⟩,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z5069 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5317 u26 26) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1141 7),Z6102,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2280,(R Z7742 u28 28),Z2280,Z2280⟩,Z3517⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z5407 u26 26) u90 90),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6384,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R (R Z2586 u52 52) u54 54),Z3805⟩,⟨⟨Z652,Z5670,Z652,Z652⟩,⟨Z1659,Z6606,Z1659,Z1659⟩,(R u57 Z2939 57),(R (R Z4268 u26 26) u90 90)⟩,⟨⟨Z909,Z5890,Z909,Z909⟩,⟨(R u38 Z1931 38),Z6959,(R u38 Z1931 38),(R u38 Z1931 38)⟩,(R u126 Z3209 126),(R Z5090 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5339 u26 26) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1177,Z6160,Z1177,Z1177⟩,(R (R Z2320 u46 46) u61 61),Z3596⟩,⟨⟨(R u65 Z430 65),(R Z5439 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u126 Z1530 126),Z6436,(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R u116 Z2648 116),Z3860⟩,⟨⟨(R u7 Z720 7),Z5691,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1726,Z6680,Z1726,Z1726⟩,(R u121 Z2961 121),(R Z4408 u117 117)⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z5968,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z7178 u28 28),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,Z3263,(R Z5133 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z5199 u26 26) u90 90) u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1073 u117 117),Z6020,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R (R Z2131 u107 107) u109 109),(R Z7491 u28 28),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,Z3373⟩,⟨⟨(R u7 Z306 7),(R (R (R Z5374 u26 26) u90 90) u109 109),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1353,Z6240,Z1353,Z1353⟩,(R Z2452 u107 107),Z3712⟩,⟨⟨(R u80 (R u76 Z573 76) 80),Z5527,(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨Z1584,Z6512,Z1584,Z1584⟩,(R (R Z2741 u54 54) u61 61),Z3918⟩,⟨⟨(R u80 (R u76 Z795 76) 80),(R (R (R Z5792 u107 107) u109 109) u117 117),(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨Z1831,(R Z6843 u28 28),Z1831,Z1831⟩,(R u57 Z3034 57),(R (R (R Z4943 u26 26) u90 90) u107 107)⟩⟩,⟨⟨⟨Z35,(R Z5268 u107 107),Z35,Z35⟩,⟨Z1116,(R Z6064 u28 28),Z1116,Z1116⟩,⟨Z2242,(R Z7594 u28 28),Z2242,Z2242⟩,Z3443⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R (R Z5392 u26 26) u90 90) u109 109),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1381,Z6350,Z1381,Z1381⟩,(R u57 Z2509 57),Z3775⟩,⟨⟨Z615,(R Z5589 u107 107),Z615,Z615⟩,⟨Z1604,(R Z6560 u28 28),Z1604,Z1604⟩,(R u120 Z2859 120),Z4196⟩,⟨⟨(R u1 Z830 1),(R Z5826 u109 109),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1871,Z6895,Z1871,Z1871⟩,(R Z3120 u128 128),(R (R (R Z5076 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5321 u26 26) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1148 7),Z6120,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u76 Z2284 76),(R Z7747 u28 28),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3524⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R (R Z5413 u26 26) u90 90) u117 117),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1464,Z6404,Z1464,Z1464⟩,(R u116 Z2602 116),Z3824⟩,⟨⟨(R u80 Z680 80),(R Z5674 u107 107),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z6626,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,(R u57 Z2946 57),(R (R (R Z4300 u26 26) u90 90) u117 117)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5910,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R (R u38 Z1950 38) u46 46) u54 54),Z6976,(R (R (R u38 Z1950 38) u46 46) u54 54),(R (R (R u38 Z1950 38) u46 46) u54 54)⟩,Z3229,(R Z5103 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5345 u26 26) u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1205 u56 56),Z6182,(R Z1205 u56 56),(R Z1205 u56 56)⟩,(R (R Z2396 u102 102) u109 109),Z3613⟩,⟨⟨Z447,(R Z5481 u109 109),Z447,Z447⟩,⟨(R u126 Z1542 126),(R Z6454 u28 28),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u99 Z2656 99),Z3866⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z5696,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1758,Z6700,Z1758,Z1758⟩,(R u62 (R u57 Z2966 57) 62),(R Z4556 u107 107)⟩,⟨⟨Z971,Z5980,Z971,Z971⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z7217 u28 28),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,Z3321,(R Z5155 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5203 u26 26) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1077,Z6032,Z1077,Z1077⟩,⟨(R Z2159 u46 46),(R Z7525 u28 28),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3384⟩,⟨⟨(R u7 Z316 7),(R (R (R Z5378 u26 26) u90 90) u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1360,(R Z6254 u28 28),Z1360,Z1360⟩,(R (R Z2475 u46 46) u64 64),Z3735⟩,⟨⟨(R u76 Z582 76),(R (R Z5555 u107 107) u117 117),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1589,Z6524,Z1589,Z1589⟩,(R u126 Z2816 126),Z4076⟩,⟨⟨(R u80 Z799 80),(R (R Z5798 u107 107) u117 117),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u99 Z1845 99),Z6858,(R u99 Z1845 99),(R u99 Z1845 99)⟩,(R u121 Z3055 121),Z4997⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5290 u109 109),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1126,Z6080,Z1126,Z1126⟩,⟨Z2247,Z7623,Z2247,Z2247⟩,Z3458⟩,⟨⟨(R u7 Z338 7),(R (R Z5397 u26 26) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1390,Z6360,Z1390,Z1390⟩,(R u121 Z2541 121),Z3782⟩,⟨⟨Z625,(R Z5648 u117 117),Z625,Z625⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6578,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u120 (R u116 Z2905 116) 120),Z4216⟩,⟨⟨(R u65 Z849 65),(R (R Z5834 u109 109) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1888,Z6900,Z1888,Z1888⟩,(R u126 Z3197 126),(R (R (R Z5081 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨Z141,(R (R Z5326 u26 26) u90 90),Z141,Z141⟩,⟨(R u71 Z1163 71),Z6134,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2289 u107 107),(R Z7760 u28 28),(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3546⟩,⟨⟨(R u1 Z392 1),Z5419,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1484,(R Z6412 u28 28),Z1484,Z1484⟩,Z2631,Z3835⟩,⟨⟨(R u80 Z689 80),(R Z5679 u107 107),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z6658,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,(R u121 Z2952 121),Z4319⟩,⟨⟨Z926,Z5942,Z926,Z926⟩,⟨(R u7 Z1987 7),(R Z6996 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R Z3234 u61 61) u64 64),(R Z5114 u84 84)⟩⟩,⟨⟨⟨Z247,(R (R Z5350 u26 26) u90 90),Z247,Z247⟩,⟨(R u120 Z1223 120),(R Z6194 u28 28),(R u120 Z1223 120),(R u120 Z1223 120)⟩,Z2407,Z3619⟩,⟨⟨(R u76 Z467 76),(R Z5495 u117 117),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1557,Z6464,Z1557,Z1557⟩,(R u116 Z2695 116),Z3875⟩,⟨⟨(R u71 Z742 71),(R Z5754 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1762,Z6725,Z1762,Z1762⟩,(R u126 (R u121 Z2996 121) 126),(R Z4604 u107 107)⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z5990 u28 28),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R Z2055 u56 56),Z7266,(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3326,(R (R (R Z5168 u84 84) u109 109) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5221,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1102 u30 30) u54 54),Z6040,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2185,Z7540,Z2185,Z2185⟩,Z3413⟩,⟨⟨(R u71 Z321 71),(R (R (R Z5383 u26 26) u90 90) u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1369,Z6264,Z1369,Z1369⟩,(R u80 Z2484 80),Z3754⟩,⟨⟨(R u76 Z586 76),(R Z5560 u109 109),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1594,(R Z6538 u28 28),Z1594,Z1594⟩,Z2839,(R Z4121 u84 84)⟩,⟨⟨(R u80 (R u76 Z803 76) 80),(R Z5805 u107 107),(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨(R u116 (R u99 Z1850 99) 116),Z6885,(R u116 (R u99 Z1850 99) 116),(R u116 (R u99 Z1850 99) 116)⟩,Z3071,(R Z5059 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5309 u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1132 7),Z6090,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2254,(R Z7692 u28 28),Z2254,Z2254⟩,Z3505⟩,⟨⟨(R u71 Z361 71),(R (R Z5402 u26 26) u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u76 Z1426 76),Z6370,(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R (R Z2581 u52 52) u54 54),Z3787⟩,⟨⟨(R Z647 u109 109),Z5665,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u80 Z1638 80),Z6588,(R u80 Z1638 80),(R u80 Z1638 80)⟩,(R u120 (R u116 Z2916 116) 120),(R Z4240 u117 117)⟩,⟨⟨(R u65 Z856 65),(R Z5858 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),Z6912,(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,(R u126 Z3205 126),(R (R (R Z5086 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨Z164,(R (R (R Z5332 u26 26) u90 90) u109 109),Z164,Z164⟩,⟨(R u71 Z1171 71),Z6148,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2313,Z3574⟩,⟨⟨(R u65 Z415 65),Z5429,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1496,Z6428,Z1496,Z1496⟩,(R u116 (R u99 Z2642 99) 116),Z3841⟩,⟨⟨Z703,(R Z5686 u109 109),Z703,Z703⟩,⟨(R u65 Z1704 65),Z6670,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 Z2956 121),Z4376⟩,⟨⟨Z941,Z5958,Z941,Z941⟩,⟨(R u71 Z2007 71),(R Z7097 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R Z3258 u128 128),(R Z5126 u84 84)⟩⟩,⟨⟨⟨Z287,(R (R (R Z5355 u26 26) u90 90) u109 109),Z287,Z287⟩,⟨(R u57 Z1248 57),Z6210,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2425,Z3661⟩,⟨⟨(R Z514 u12 12),(R Z5512 u107 107),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1566,Z6480,Z1566,Z1566⟩,(R u120 (R u116 Z2704 116) 120),Z3879⟩,⟨⟨(R u71 Z749 71),Z5768,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u99 Z1797 99),(R Z6808 u28 28),(R u99 Z1797 99),(R u99 Z1797 99)⟩,(R u57 Z3020 57),(R (R Z4636 u109 109) u117 117)⟩,⟨⟨Z1041,Z6000,Z1041,Z1041⟩,⟨(R u120 Z2075 120),(R Z7322 u28 28),(R u120 Z2075 120),(R u120 Z2075 120)⟩,Z3341,(R Z5181 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5195 u26 26) u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1051,Z6014,Z1051,Z1051⟩,⟨(R u57 Z2095 57),(R Z7357 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3357⟩,⟨⟨(R Z297 u102 102),(R (R Z5361 u26 26) u90 90),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R Z1282 u90 90),Z6224,(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R (R Z2449 u107 107) u109 109),Z3707⟩,⟨⟨(R u76 Z520 76),(R Z5523 u107 107),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1581,Z6500,Z1581,Z1581⟩,Z2735,Z3884⟩,⟨⟨(R u80 (R u76 Z790 76) 80),Z5788,(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨(R (R u99 (R Z1817 u67 67) 99) u107 107),(R Z6839 u28 28),(R (R u99 (R Z1817 u67 67) 99) u107 107),(R (R u99 (R Z1817 u67 67) 99) u107 107)⟩,(R u57 Z3031 57),(R Z4904 u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5248,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1108,Z6056,Z1108,Z1108⟩,⟨Z2202,(R Z7591 u28 28),Z2202,Z2202⟩,Z3427⟩,⟨⟨(R u71 Z330 71),(R (R (R Z5389 u26 26) u90 90) u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1376,Z6280,Z1376,Z1376⟩,(R u80 Z2495 80),Z3762⟩,⟨⟨Z599,(R Z5568 u117 117),Z599,Z599⟩,⟨Z1601,(R Z6552 u28 28),Z1601,Z1601⟩,(R u120 Z2856 120),(R Z4172 u84 84)⟩,⟨⟨(R u1 Z817 1),(R Z5818 u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1857,(R Z6891 u28 28),Z1857,Z1857⟩,(R u116 Z3105 116),(R Z5072 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5318 u26 26) u90 90) u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1143 7),Z6106,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u76 Z2281 76),(R Z7743 u28 28),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3519⟩,⟨⟨(R u71 Z366 71),(R (R (R Z5408 u26 26) u90 90) u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1447,Z6386,Z1447,Z1447⟩,(R u116 Z2589 116),Z3806⟩,⟨⟨Z657,Z5671,Z657,Z657⟩,⟨(R u1 Z1666 1),Z6610,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u57 Z2940 57),(R (R Z4291 u26 26) u90 90)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5898,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u38 Z1937 38),(R Z6961 u28 28),(R u38 Z1937 38),(R u38 Z1937 38)⟩,(R (R u126 Z3210 126) u128 128),(R Z5100 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5340 u26 26) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1182,Z6168,Z1182,Z1182⟩,(R u126 Z2386 126),Z3609⟩,⟨⟨(R u65 Z431 65),Z5442,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u126 Z1535 126),Z6440,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u116 (R u99 Z2649 99) 116),Z3861⟩,⟨⟨(R u7 Z722 7),Z5692,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u38 Z1729 38),Z6686,(R u38 Z1729 38),(R u38 Z1729 38)⟩,(R u121 Z2962 121),Z4420⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5974,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u71 Z2018 71),Z7179,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3318,(R (R Z5148 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z5200 u26 26) u90 90) u109 109),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1074 u117 117),Z6028,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2136,(R Z7512 u28 28),Z2136,Z2136⟩,Z3375⟩,⟨⟨(R u7 Z308 7),(R (R Z5375 u26 26) u90 90),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1355,Z6244,Z1355,Z1355⟩,(R (R Z2453 u107 107) u109 109),Z3713⟩,⟨⟨(R u80 (R u76 Z577 76) 80),Z5530,(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨Z1585,Z6514,Z1585,Z1585⟩,(R (R Z2744 u54 54) u61 61),Z4056⟩,⟨⟨(R u80 (R u76 Z796 76) 80),(R (R Z5794 u107 107) u109 109),(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨Z1833,(R Z6844 u28 28),Z1833,Z1833⟩,(R u121 Z3045 121),(R (R Z4950 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5283 u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1123,Z6068,Z1123,Z1123⟩,⟨Z2243,(R Z7596 u28 28),Z2243,Z2243⟩,Z3445⟩,⟨⟨Z334,(R (R (R (R Z5393 u26 26) u90 90) u109 109) u117 117),Z334,Z334⟩,⟨Z1384,Z6352,Z1384,Z1384⟩,(R u57 Z2512 57),Z3776⟩,⟨⟨Z620,Z5593,Z620,Z620⟩,⟨Z1605,(R Z6566 u28 28),Z1605,Z1605⟩,(R u120 Z2860 120),Z4197⟩,⟨⟨(R u65 Z840 65),(R Z5827 u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u38 Z1876 38),Z6896,(R u38 Z1876 38),(R u38 Z1876 38)⟩,(R u126 (R u121 Z3151 121) 126),(R (R (R Z5078 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5322 u26 26) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1149 7),Z6122,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u76 Z2286 76),(R Z7754 u28 28),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3525⟩,⟨⟨(R u71 Z370 71),(R (R (R Z5414 u26 26) u90 90) u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6406,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2611,Z3825⟩,⟨⟨(R u80 Z682 80),(R Z5675 u107 107),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R u65 Z1692 65),Z6628,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R u57 Z2948 57) u61 61),(R (R Z4307 u26 26) u90 90)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5918,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1977,Z6987,Z1977,Z1977⟩,Z3231,(R (R Z5107 u84 84) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5346 u26 26) u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1206 u56 56),Z6184,(R Z1206 u56 56),(R Z1206 u56 56)⟩,Z2401,Z3614⟩,⟨⟨Z458,(R Z5486 u109 109),Z458,Z458⟩,⟨(R u126 Z1546 126),(R Z6456 u28 28),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u99 Z2658 99),Z3868⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5698 u117 117),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R Z1759 u102 102),Z6708,(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R u62 (R u57 Z2970 57) 62),Z4564⟩,⟨⟨Z973,Z5984,Z973,Z973⟩,⟨(R u71 Z2023 71),(R Z7228 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3322,(R Z5156 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5204 u26 26) u90 90) u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1079,Z6034,Z1079,Z1079⟩,⟨Z2177,(R Z7526 u28 28),Z2177,Z2177⟩,Z3385⟩,⟨⟨(R u7 Z317 7),(R (R Z5380 u26 26) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1361,(R Z6256 u28 28),Z1361,Z1361⟩,(R (R (R Z2477 u16 16) u46 46) u64 64),Z3737⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R Z5557 u107 107),(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨Z1590,Z6532,Z1590,Z1590⟩,Z2825,(R Z4088 u107 107)⟩,⟨⟨(R u80 Z800 80),(R Z5800 u107 107),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u99 Z1846 99),Z6869,(R u99 Z1846 99),(R u99 Z1846 99)⟩,(R u121 Z3057 121),(R Z5024 u107 107)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5305,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1127,Z6082,Z1127,Z1127⟩,⟨Z2248,Z7627,Z2248,Z2248⟩,Z3498⟩,⟨⟨(R u7 Z340 7),(R (R Z5398 u26 26) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1391,(R Z6362 u28 28),Z1391,Z1391⟩,(R u121 Z2542 121),Z3783⟩,⟨⟨Z628,(R Z5649 u117 117),Z628,Z628⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z6580,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,(R u120 (R u116 Z2910 116) 120),(R Z4224 u109 109)⟩,⟨⟨(R u65 Z851 65),(R Z5837 u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1897,Z6905,Z1897,Z1897⟩,(R u126 Z3198 126),(R (R (R Z5082 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨Z160,(R (R Z5328 u26 26) u90 90),Z160,Z160⟩,⟨(R u71 Z1165 71),Z6136,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2306,Z7808,Z2306,Z2306⟩,Z3547⟩,⟨⟨(R u1 Z398 1),(R Z5422 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1487,Z6416,Z1487,Z1487⟩,(R (R Z2634 u35 35) u52 52),Z3837⟩,⟨⟨(R u80 Z692 80),(R Z5681 u109 109),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z6660,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,(R u121 Z2953 121),(R Z4336 u107 107)⟩,⟨⟨Z935,Z5950,Z935,Z935⟩,⟨(R u7 Z1992 7),(R Z6997 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R Z3235 u61 61) u64 64),(R Z5115 u84 84)⟩⟩,⟨⟨⟨Z261,(R (R Z5351 u26 26) u90 90),Z261,Z261⟩,⟨(R u120 Z1224 120),(R Z6196 u28 28),(R u120 Z1224 120),(R u120 Z1224 120)⟩,Z2413,Z3620⟩,⟨⟨(R u76 Z479 76),(R Z5505 u117 117),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1560,Z6472,Z1560,Z1560⟩,(R u120 (R u116 Z2697 116) 120),Z3876⟩,⟨⟨(R u71 Z745 71),(R (R Z5757 u107 107) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1763 u102 102),Z6726,(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z4608 u107 107) u117 117)⟩,⟨⟨Z1023,(R Z5992 u28 28),Z1023,Z1023⟩,⟨(R u120 Z2062 120),Z7267,(R u120 Z2062 120),(R u120 Z2062 120)⟩,Z3331,(R (R Z5170 u84 84) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5223,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1103,Z6046,Z1103,Z1103⟩,⟨Z2186,(R Z7568 u28 28),Z2186,Z2186⟩,Z3415⟩,⟨⟨(R u71 Z322 71),(R (R (R Z5384 u26 26) u90 90) u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1372,Z6272,Z1372,Z1372⟩,Z2485,Z3756⟩,⟨⟨(R u80 (R u76 Z589 76) 80),(R Z5561 u109 109),(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨Z1595,(R Z6546 u28 28),Z1595,Z1595⟩,Z2842,(R Z4123 u84 84)⟩,⟨⟨(R u80 Z804 80),(R Z5806 u107 107),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u99 Z1851 99),Z6887,(R u99 Z1851 99),(R u99 Z1851 99)⟩,(R (R Z3092 u52 52) u64 64),(R (R Z5064 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5312,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1135 7),Z6092,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2256,Z7727,Z2256,Z2256⟩,Z3506⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z5403 u26 26) u90 90),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1427,Z6378,Z1427,Z1427⟩,(R (R Z2582 u52 52) u54 54),Z3789⟩,⟨⟨(R Z649 u109 109),Z5666,(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u80 Z1640 80),Z6592,(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R u120 (R u116 Z2917 116) 120),Z4248⟩,⟨⟨Z864,Z5862,Z864,Z864⟩,⟨(R (R Z1923 u109 109) u117 117),Z6920,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,(R u126 Z3206 126),(R (R (R Z5087 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z5333 u26 26) u90 90),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u71 Z1172 71),Z6150,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R Z2316 u46 46) u61 61),Z3579⟩,⟨⟨(R u65 Z418 65),Z5430,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1497,Z6430,Z1497,Z1497⟩,(R u116 Z2643 116),Z3854⟩,⟨⟨Z705,Z5687,Z705,Z705⟩,⟨Z1712,Z6672,Z1712,Z1712⟩,(R u121 Z2957 121),(R Z4392 u109 109)⟩,⟨⟨Z942,Z5960,Z942,Z942⟩,⟨(R u99 (R u71 Z2010 71) 99),Z7146,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,(R Z3259 u128 128),(R Z5128 u84 84)⟩⟩,⟨⟨⟨Z290,(R (R Z5356 u26 26) u90 90),Z290,Z290⟩,⟨(R u121 Z1274 121),Z6212,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2427,Z3663⟩,⟨⟨(R Z515 u12 12),(R Z5513 u109 109),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1574,Z6484,Z1574,Z1574⟩,(R u120 (R u116 Z2709 116) 120),Z3880⟩,⟨⟨(R u71 Z751 71),Z5769,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R u99 (R Z1813 u67 67) 99) u107 107),Z6810,(R (R u99 (R Z1813 u67 67) 99) u107 107),(R (R u99 (R Z1813 u67 67) 99) u107 107)⟩,(R u57 Z3021 57),(R Z4644 u109 109)⟩,⟨⟨Z1044,Z6006,Z1044,Z1044⟩,⟨(R Z2078 u102 102),(R Z7333 u28 28),(R Z2078 u102 102),(R Z2078 u102 102)⟩,Z3351,(R (R Z5188 u84 84) u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23693 ok23693)
