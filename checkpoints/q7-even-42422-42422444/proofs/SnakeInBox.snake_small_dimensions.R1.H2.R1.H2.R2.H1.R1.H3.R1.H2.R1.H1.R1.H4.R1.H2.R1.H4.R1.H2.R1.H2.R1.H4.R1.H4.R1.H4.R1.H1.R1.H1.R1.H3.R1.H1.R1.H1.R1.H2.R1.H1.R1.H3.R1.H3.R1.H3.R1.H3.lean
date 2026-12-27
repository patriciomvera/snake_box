import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s34699 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 94567328989228) (lf 90117) (lf 90117)) (node (lf 8191210140627843104918) (lf 8412670155297269645356) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4362469408) (lf 8486529214475047567450) (lf 4362469408) (lf 4362469408)) (node (lf 1099004218327990436) (lf 7969687075554907602964) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1187977) (lf 9060565064) (lf 1187977) (lf 1187977)) (node (lf 15503515811) (lf 8412697181293080428596) (lf 15503515811) (lf 15503515811)) (node (lf 1035941177349128326) (lf 1103489670912180246) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131957436039342) (lf 1071957877122252832) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 11879587985) (lf 1117018060974129252) (lf 11879587985) (lf 11879587985)) (node (lf 11879702695) (lf 918839882200711232) (lf 11879702695) (lf 11879702695)) (node (lf 16040845519) (lf 828744803935240200) (lf 16040845519) (lf 16040845519)) (node (lf 3187075) (lf 909835988728627270) (lf 3187075) (lf 3187075))) (node (node (lf 14563942537) (lf 8412670146501176623132) (lf 14563942537) (lf 14563942537)) (node (lf 101717107957911) (lf 7114326088) (lf 101717107957911) (lf 101717107957911)) (node (lf 51683154083866) (lf 1071931485487693832) (lf 51683154083866) (lf 51683154083866)) (lf 3178821))) (node (node (node (lf 1138823) (lf 1026919677798285323) (lf 1138823) (lf 1138823)) (node (lf 106113677893777) (lf 9150620983040286703660) (lf 106113677893777) (lf 106113677893777)) (node (lf 5033730115) (lf 1117019159478976608) (lf 5033730115) (lf 5033730115)) (node (lf 135805189808295) (lf 7969885233938512265236) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 81000834017446539126980612) (lf 1117004865827602443) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12416491657) (lf 1116991671688314932) (lf 12416491657) (lf 12416491657)) (node (lf 99739700883462732043010058) (lf 134701315325990) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 6577340466) (lf 101166076461092) (lf 6577340466) (lf 6577340466))) (node (node (lf 1220629) (lf 6641602571436743295004) (lf 1220629) (lf 1220629)) (node (lf 11216124826914795126800) (lf 8043735284817523802176) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14698586323) (lf 828750301493461000) (lf 14698586323) (lf 14698586323)) (node (lf 3260685) (lf 7453376426261984362564) (lf 3260685) (lf 3260685))) (node (node (lf 120407060603027) (lf 8855464061865049227292) (lf 120407060603027) (lf 120407060603027)) (node (lf 12416639157) (lf 8486457149184428113996) (lf 12416639157) (lf 12416639157)) (node (lf 14832853197) (lf 8781316788803793485836) (lf 14832853197) (lf 14832853197)) (lf 3211625))) (node (node (node (lf 1409392645) (lf 100062001020939) (lf 1409392645) (lf 1409392645)) (node (lf 8338730055520019054755) (lf 8043645206227906461748) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55531042021443) (lf 1103472077786349576) (lf 55531042021443) (lf 55531042021443)) (node (lf 66528037642313) (lf 8191210135125922136086) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 385055) (lf 119855827910746) (lf 385055) (lf 385055)) (node (lf 1417261) (lf 8043699250522946633782) (lf 1417261) (lf 1417261)) (node (lf 42336164282380) (lf 134703328591940) (lf 42336164282380) (lf 42336164282380)) (node (lf 16712130791) (lf 882796793409601574) (lf 16712130791) (lf 16712130791))) (node (node (lf 14295474325) (lf 810733701947621404) (lf 14295474325) (lf 14295474325)) (node (lf 132504104607889) (lf 1080969471202164800) (lf 132504104607889) (lf 132504104607889)) (node (lf 119311307415701) (lf 747672311913824264) (lf 119311307415701) (lf 119311307415701)) (node (lf 3227927) (lf 1071975465952804952) (lf 3227927) (lf 3227927))) (node (node (lf 88521223397517) (lf 819749695013699628) (lf 88521223397517) (lf 88521223397517)) (node (lf 16711688377) (lf 9150611993433217990732) (lf 16711688377) (lf 16711688377)) (node (lf 14967062734) (lf 720652913172807692) (lf 14967062734) (lf 14967062734)) (lf 85771235688476))) (node (node (node (lf 1105927) (lf 1116998268757737479) (lf 1105927) (lf 1105927)) (node (lf 15369347237) (lf 7822338320538517733428) (lf 15369347237) (lf 15369347237)) (node (lf 954875284410613892) (lf 1103472078054785036) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1957999) (lf 882806692369694746) (lf 1957999) (lf 1957999))) (node (node (lf 1695903) (lf 126450683084811) (lf 1695903) (lf 1695903)) (node (lf 1062946280693907620) (lf 8855419040162426601526) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1695823) (lf 7453115184498247565320) (lf 1695823) (lf 1695823)) (node (lf 2105589) (lf 891809490222497840) (lf 2105589) (lf 2105589))) (node (node (lf 10805764245) (lf 864776897476165660) (lf 10805764245) (lf 10805764245)) (node (lf 29140480991253) (lf 112157300195400) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510288981) (lf 855758702970912776) (lf 6510288981) (lf 6510288981)) (lf 3211559)) (node (node (lf 2080595991) (lf 9150449846254446313516) (lf 2080595991) (lf 2080595991)) (node (lf 4362592303) (lf 1117009263874277460) (lf 4362592303) (lf 4362592303)) (node (lf 6913024035) (lf 7453340366678639755276) (lf 6913024035) (lf 6913024035)) (lf 1080949679992307723)))) (node (node (node (node (lf 155655) (lf 1116987273641295883) (lf 155655) (lf 155655)) (node (lf 35736342732817) (lf 981879283209945132) (lf 35736342732817) (lf 35736342732817)) (node (lf 106115691323553) (lf 1035947768177016922) (lf 106115691323553) (lf 106115691323553)) (node (lf 61029942616135) (lf 7969714097152671875092) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 352267) (lf 136348770959432) (lf 352267) (lf 352267)) (node (lf 100617059360931) (lf 1026919677798645812) (lf 100617059360931) (lf 100617059360931)) (node (lf 57730333745223) (lf 1103492969715548186) (lf 57730333745223) (lf 57730333745223)) (node (lf 7584202856) (lf 882793494874718240) (lf 7584202856) (lf 7584202856))) (node (node (lf 1543675923) (lf 126453166194790) (lf 1543675923) (lf 1543675923)) (node (lf 12819226795) (lf 1026926274868215872) (lf 12819226795) (lf 12819226795)) (node (lf 13826097296) (lf 7969669054559328321544) (lf 13826097296) (lf 13826097296)) (node (lf 3260675) (lf 1071965575314260038) (lf 3260675) (lf 3260675))) (node (node (lf 972865490509791368) (lf 981870487116922908) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 135802102669463) (lf 125351439925320) (lf 135802102669463) (lf 135802102669463)) (node (lf 121510733439179) (lf 6051198665889813790732) (lf 121510733439179) (lf 121510733439179)) (lf 3342661))) (node (node (node (lf 1204363) (lf 98963160465419) (lf 1204363) (lf 1204363)) (node (lf 2885984291) (lf 819754093060210740) (lf 2885984291) (lf 2885984291)) (node (lf 14161584323) (lf 1035953265735155812) (lf 14161584323) (lf 14161584323)) (node (lf 1108012517094375590) (lf 8781650059574266019860) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 112711552868493) (lf 1026937272333533268) (lf 112711552868493) (lf 112711552868493)) (node (lf 96768164659336) (lf 864791190456238134) (lf 96768164659336) (lf 96768164659336)) (node (lf 120410282221763) (lf 1103490771766001706) (lf 120410282221763) (lf 120410282221763)) (node (lf 2007219) (lf 828759099599880230) (lf 2007219) (lf 2007219))) (node (node (lf 46731190509573) (lf 774704904257503260) (lf 46731190509573) (lf 46731190509573)) (node (lf 132503030849709) (lf 954868681233039424) (lf 132503030849709) (lf 132503030849709)) (node (lf 14698569875) (lf 8191075019440519381000) (lf 14698569875) (lf 14698569875)) (node (lf 3211535) (lf 7969903274725300846660) (lf 3211535) (lf 3211535))) (node (node (lf 14698111123) (lf 1080949679992946716) (lf 14698111123) (lf 14698111123)) (node (lf 12953526455) (lf 981896875395989580) (lf 12953526455) (lf 12953526455)) (node (lf 14832738461) (lf 828747003226963980) (lf 14832738461) (lf 14832738461)) (lf 3309935))) (node (node (node (lf 4630683653) (lf 105562176553024) (lf 4630683653) (lf 4630683653)) (node (lf 29140078338053) (lf 864790091615698996) (lf 29140078338053) (lf 29140078338053)) (node (lf 55531042086981) (lf 1103486371437723656) (lf 55531042086981) (lf 55531042086981)) (node (lf 61030076604459) (lf 7969885235038023893014) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1187979) (lf 1026940568519524363) (lf 1187979) (lf 1187979)) (node (lf 26941055082509) (lf 918834386655871030) (lf 26941055082509) (lf 26941055082509)) (node (lf 15906480331) (lf 1103512763877933126) (lf 15906480331) (lf 15906480331)) (node (lf 2039929) (lf 972868785957175334) (lf 2039929) (lf 2039929))) (node (node (lf 99516339626117) (lf 7822239228152575868956) (lf 99516339626117) (lf 99516339626117)) (node (lf 3557187619) (lf 9150611986836148224064) (lf 3557187619) (lf 3557187619)) (node (lf 9002984002601856041108) (lf 8191120055436793167880) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3195163)) (node (node (lf 121506572230797) (lf 819749696624312364) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819259547) (lf 1117004865827848268) (lf 12819259547) (lf 12819259547)) (node (lf 14966964382) (lf 7305658327697637818380) (lf 14966964382) (lf 14966964382)) (lf 981870489734168604))) (node (node (node (lf 581639) (lf 116553870278663) (lf 581639) (lf 581639)) (node (lf 125906229502117) (lf 8486421107193269551156) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630279) (lf 1103486371706159116) (lf 1630279) (lf 1630279)) (node (lf 62129856897071) (lf 738678306798600224) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1140957193) (lf 131950455947360) (lf 1140957193) (lf 1140957193)) (node (lf 1433647) (lf 100062672453686) (lf 1433647) (lf 1433647)) (node (lf 6375989319) (lf 5682263782215928414216) (lf 6375989319) (lf 6375989319)) (node (lf 2007261) (lf 1071953475720249392) (lf 2007261) (lf 2007261))) (node (node (lf 12416458903) (lf 954848888547246108) (lf 12416458903) (lf 12416458903)) (node (lf 3557064724) (lf 1026937269984591944) (lf 3557064724) (lf 3557064724)) (node (lf 8120967257) (lf 8191237149027105013768) (lf 8120967257) (lf 8120967257)) (lf 3326247)) (node (node (lf 6375596055) (lf 1026915279751938092) (lf 6375596055) (lf 6375596055)) (node (lf 11732417495893667069982) (lf 9150611997831264501844) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15369789635) (lf 7453376395475658784780) (lf 15369789635) (lf 15369789635)) (lf 1116978478823964700)))) (node (node (node (node (lf 286739) (lf 98965106786356) (lf 286739) (lf 286739)) (node (lf 10625612834976808796176) (lf 9150566939844758159404) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 141300197630113) (lf 1117012562409242714) (lf 141300197630113) (lf 141300197630113)) (node (lf 495453140528414790) (lf 7453277320681902964756) (lf 495453140528414790) (lf 495453140528414790))) (node (node (lf 1400971) (lf 112156629106699) (lf 1400971) (lf 1400971)) (node (lf 11879637157) (lf 1116991671688233012) (lf 11879637157) (lf 11879637157)) (node (lf 48933166948361) (lf 1103478676735262756) (lf 48933166948361) (lf 48933166948361)) (node (lf 17248952559) (lf 828753601907441700) (lf 17248952559) (lf 17248952559))) (node (node (lf 10403094675) (lf 1117019160485757030) (lf 10403094675) (lf 10403094675)) (node (lf 16040583343) (lf 1116998268757803072) (lf 16040583343) (lf 16040583343)) (node (lf 16107798672) (lf 6125012661583527231496) (lf 16107798672) (lf 16107798672)) (node (lf 3211529) (lf 1071975470918910040) (lf 3211529) (lf 3211529))) (node (node (lf 972878685320413320) (lf 9150566931048665137180) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 135802505322663) (lf 1080990361923141704) (lf 135802505322663) (lf 135802505322663)) (node (lf 122610245001371) (lf 828743704692031500) (lf 122610245001371) (lf 122610245001371)) (lf 3293511))) (node (node (node (lf 1597587) (lf 1080962875944468532) (lf 1597587) (lf 1597587)) (node (lf 11476967587) (lf 8412535051706494795828) (lf 11476967587) (lf 11476967587)) (node (lf 15235342531) (lf 1117018059967381604) (lf 15235342531) (lf 15235342531)) (node (lf 66527500755045) (lf 7305658333195195957270) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 112711552966797) (lf 1035944471856726100) (lf 112711552966797) (lf 112711552966797)) (node (lf 1400875) (lf 981884780365283382) (lf 1400875) (lf 1400875)) (node (lf 981897982156300426) (lf 1103500667773452336) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1859795) (lf 891813892429758502) (lf 1859795) (lf 1859795))) (node (node (lf 10537312403) (lf 9150359765465805717532) (lf 10537312403) (lf 10537312403)) (node (lf 11879686289) (lf 8412697187890150195264) (lf 11879686289) (lf 11879686289)) (node (lf 46734814781461) (lf 738665112659066888) (lf 46734814781461) (lf 46734814781461)) (node (lf 3326223) (lf 8191327255104513048646) (lf 3326223) (lf 3326223))) (node (node (lf 18143888236557) (lf 810742495758942252) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711622839) (lf 9150566957436944203852) (lf 16711622839) (lf 16711622839)) (node (lf 6510338127) (lf 7969687071156861091852) (lf 6510338127) (lf 6510338127)) (lf 3219847))) (node (node (node (lf 13221568645) (lf 105562176749632) (lf 13221568645) (lf 13221568645)) (node (lf 10773348923200854310916) (lf 954862082686779444) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 117111747289283) (lf 1103500665089097736) (lf 117111747289283) (lf 117111747289283)) (node (lf 58830449360938) (lf 828750302701420570) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 1695889) (lf 1117012562409111559) (lf 1695889) (lf 1695889)) (node (lf 26391299260428) (lf 8486457137089800208438) (lf 26391299260428) (lf 26391299260428)) (node (lf 112713566560397) (lf 5460866824533992112136) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121024600) (lf 7969876238833885413418) (lf 8121024600) (lf 8121024600))) (node (node (lf 7822230220957683957892) (lf 8486322014807327686684) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12148170915) (lf 1080969471202246720) (lf 12148170915) (lf 12148170915)) (node (lf 6376071191) (lf 882806691161735176) (lf 6376071191) (lf 6376071191)) (lf 3178785)) (node (node (lf 990879889489084556) (lf 8855256905078282829868) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12752142490) (lf 8486484175180238897236) (lf 12752142490) (lf 12752142490)) (node (lf 53332622901280) (lf 7969759128750899150860) (lf 53332622901280) (lf 53332622901280)) (lf 1026906486007955484))) (node (node (node (lf 1630343) (lf 119852807815179) (lf 1630343) (lf 1630343)) (node (lf 1368103) (lf 8043735278220454035508) (lf 1368103) (lf 1368103)) (node (lf 6912794691) (lf 1103472078591655956) (lf 6912794691) (lf 6912794691)) (node (lf 7449960527) (lf 7305676353091263610912) (lf 7449960527) (lf 7449960527))) (node (node (lf 3288473609) (lf 136347495694347) (lf 3288473609) (lf 3288473609)) (node (lf 7449485359) (lf 1026920777712959542) (lf 7449485359) (lf 7449485359)) (node (lf 1695943) (lf 7305577260705321746440) (lf 1695943) (lf 1695943)) (node (lf 901214) (lf 104465953521726) (lf 901214) (lf 901214))) (node (node (lf 14564139159) (lf 85769021095964) (lf 14564139159) (lf 14564139159)) (node (lf 9002839869819446395028) (lf 1117009263874179144) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526426865737) (lf 7969885227341442498568) (lf 66526426865737) (lf 66526426865737)) (lf 3260715)) (node (node (lf 12819112095) (lf 7822338316140471222316) (lf 12819112095) (lf 12819112095)) (node (lf 12819292335) (lf 1080980466318524500) (lf 12819292335) (lf 12819292335)) (node (lf 1876069) (lf 7969903243938975268876) (lf 1876069) (lf 1876069)) (lf 94567328710700)))) (node (node (node (node (lf 1138821) (lf 981883683873701940) (lf 1138821) (lf 1138821)) (node (lf 106113677910173) (lf 1116987273641721900) (lf 106113677910173) (lf 106113677910173)) (node (lf 1153027620231053472) (lf 1080989262411497568) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 127008828350631) (lf 7305793440084505690132) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 42333143932933) (lf 1080976068271767563) (lf 42333143932933) (lf 42333143932933)) (node (lf 11879637129) (lf 9150611980239078457396) (lf 11879637129) (lf 11879637129)) (node (lf 58829040083011) (lf 134701181108260) (lf 58829040083011) (lf 58829040083011)) (node (lf 1153054011731837104) (lf 7969786163542802956324) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 12013723795) (lf 136347495776267) (lf 12013723795) (lf 12013723795)) (node (lf 62126769446957) (lf 8412634137495366893632) (lf 62126769446957) (lf 62126769446957)) (node (lf 5704933443) (lf 7453178234893030866952) (lf 5704933443) (lf 5704933443)) (node (lf 3326217) (lf 8191246185913173721150) (lf 3326217) (lf 3326217))) (node (node (lf 10404368998033136959498) (lf 1080949679992864796) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 9076626847213796245654) (lf 1117024657037197384) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 999920078253801626) (lf 7453151215494289850380) (lf 999920078253801626) (lf 999920078253801626)) (lf 3244363))) (node (node (node (lf 872488965) (lf 100064618414134) (lf 872488965) (lf 872488965)) (node (lf 12013854883) (lf 9150404814656219037748) (lf 12013854883) (lf 12013854883)) (node (lf 1613893) (lf 1117024657037197418) (lf 1613893) (lf 1613893)) (node (lf 66527500755017) (lf 101165136936982) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 7527046286980775231620) (lf 1080980468130512980) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11745468587) (lf 100062672257078) (lf 11745468587) (lf 11745468587)) (node (lf 42336231399437) (lf 16443179112) (lf 42336231399437) (lf 42336231399437)) (node (lf 2040053) (lf 101166210678822) (lf 2040053) (lf 2040053))) (node (node (lf 117108525670547) (lf 8043591149838238384156) (lf 117108525670547) (lf 117108525670547)) (node (lf 132503030833297) (lf 9150566950839874437184) (lf 132503030833297) (lf 132503030833297)) (node (lf 46734747664404) (lf 7305658325498614562824) (lf 46734747664404) (lf 46734747664404)) (node (lf 3277077) (lf 1071965570348154950) (lf 3277077) (lf 3277077))) (node (node (lf 17594132414476) (lf 810742497369554988) (lf 17594132414476) (lf 17594132414476)) (node (lf 1515701) (lf 1080976068271931468) (lf 1515701) (lf 1515701)) (node (lf 6376087631) (lf 7305631306099873546252) (lf 6376087631) (lf 6376087631)) (lf 810733698323546123))) (node (node (node (lf 11074183301) (lf 1035933474257109003) (lf 11074183301) (lf 11074183301)) (node (lf 125905692565667) (lf 1035926877187407924) (lf 125905692565667) (lf 125905692565667)) (node (lf 117111747289221) (lf 1103463281961631756) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676941) (lf 8191075029336124031002) (lf 15906676941) (lf 15906676941))) (node (node (lf 1302663) (lf 125351037239303) (lf 1302663) (lf 1302663)) (node (lf 130303739125901) (lf 981884780768084022) (lf 130303739125901) (lf 130303739125901)) (node (lf 13758931085) (lf 6124949611188743929864) (lf 13758931085) (lf 13758931085)) (node (lf 1153058410315284664) (lf 101166881767472) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10671546515) (lf 7822284264148849655836) (lf 10671546515) (lf 10671546515)) (node (lf 12282388627) (lf 981896874993221704) (lf 12282388627) (lf 12282388627)) (node (lf 6375923735) (lf 999900281473581064) (lf 6375923735) (lf 6375923735)) (lf 3195173)) (node (node (lf 2214846491) (lf 7822284272944942678060) (lf 2214846491) (lf 2214846491)) (node (lf 1564735) (lf 1026937269984690260) (lf 1564735) (lf 1564735)) (node (lf 6913040483) (lf 7969786150348663422988) (lf 6913040483) (lf 6913040483)) (lf 1035913685531148316))) (node (node (node (lf 9740205138888510980100) (lf 125351037042699) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10847144912192639614982) (lf 954862084163272756) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 113263053914246) (lf 1103489670777962516) (lf 113263053914246) (lf 113263053914246)) (node (lf 132507192058031) (lf 891813892027105312) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11879456909) (lf 1035953267949748324) (lf 11879456909) (lf 11879456909)) (node (lf 4228243495) (lf 8855473083357955145782) (lf 4228243495) (lf 4228243495)) (node (lf 14966972619) (lf 5682272789415183171592) (lf 14966972619) (lf 14966972619)) (node (lf 17249018097) (lf 972885284000301124) (lf 17249018097) (lf 17249018097))) (node (node (lf 12416360585) (lf 8486421093999130017820) (lf 12416360585) (lf 12416360585)) (node (lf 34638307581975) (lf 119853881704520) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794139) (lf 909801898499457032) (lf 1794139) (lf 1794139)) (lf 3244337)) (node (node (lf 14966579355) (lf 918828889097732140) (lf 14966579355) (lf 14966579355)) (node (lf 35738356162593) (lf 1035947767908532314) (lf 35738356162593) (lf 35738356162593)) (node (lf 55531914428452) (lf 999876090070286348) (lf 55531914428452) (lf 55531914428452)) (lf 1026915282369413164))))) (node (node (node (node (node (lf 155653) (lf 1080958477897957420) (lf 155653) (lf 155653)) (node (lf 1318945) (lf 8486457131592242069548) (lf 1318945) (lf 1318945)) (node (lf 106115691389105) (lf 1026940568922259546) (lf 106115691389105) (lf 106115691389105)) (node (lf 9003074083391570215076) (lf 828750302298767380) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1138699) (lf 9329000520) (lf 1138699) (lf 1138699)) (node (lf 12282355879) (lf 981883681927544884) (lf 12282355879) (lf 12282355879)) (node (lf 48933166964805) (lf 1103490770423824406) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407076245678) (lf 7305766425083811184672) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1319057) (lf 1117018059967332363) (lf 1319057) (lf 1319057)) (node (lf 12819243183) (lf 954868679756546112) (lf 12819243183) (lf 12819243183)) (node (lf 16174932173) (lf 7231799291609604079624) (lf 16174932173) (lf 16174932173)) (node (lf 3195139) (lf 972886383511928902) (lf 3195139) (lf 3195139))) (node (node (lf 14564139169) (lf 8486457122796149047324) (lf 14564139169) (lf 14564139169)) (node (lf 105015777091751) (lf 131948912312392) (lf 105015777091751) (lf 105015777091751)) (node (lf 51683154018330) (lf 5534689831825006821388) (lf 51683154018330) (lf 51683154018330)) (lf 3195205))) (node (node (node (lf 1204359) (lf 1035926879402246196) (lf 1204359) (lf 1204359)) (node (lf 12953329809) (lf 1080958476085968940) (lf 12953329809) (lf 12953329809)) (node (lf 5033746499) (lf 131948912394336) (lf 5033746499) (lf 5033746499)) (node (lf 1108016365720846534) (lf 8191246162823429537812) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 81000834017453136196747268) (lf 1117004867103031372) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12416589961) (lf 9150666023434607001652) (lf 12416589961) (lf 12416589961)) (node (lf 99740291233317385788735498) (lf 1103512761730449446) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023669) (lf 1071957877390688292) (lf 2023669) (lf 2023669))) (node (node (lf 29139004465171) (lf 774704902646890524) (lf 29139004465171) (lf 29139004465171)) (node (lf 11216124835161333678096) (lf 954868680561950784) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14295916739) (lf 7010483398720960593928) (lf 14295916739) (lf 14295916739)) (node (lf 3293453) (lf 7969885260326791331908) (lf 3293453) (lf 3293453))) (node (node (lf 14698127515) (lf 9150611967044938924060) (lf 14698127515) (lf 14698127515)) (node (lf 12416639157) (lf 954875278302806092) (lf 12416639157) (lf 12416639157)) (node (lf 14832853149) (lf 7305586270103599759372) (lf 14832853149) (lf 14832853149)) (lf 3228009))) (node (node (node (lf 2483134469) (lf 1035927978913873974) (lf 2483134469) (lf 2483134469)) (node (lf 1351717) (lf 864790090944610356) (lf 1351717) (lf 1351717)) (node (lf 46734412161093) (lf 1103473177297993736) (lf 46734412161093) (lf 46734412161093)) (node (lf 13282196226605860044872) (lf 7305793441184017317910) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 647199) (lf 119853210615819) (lf 647199) (lf 647199)) (node (lf 26941055131685) (lf 918834385984782390) (lf 26941055131685) (lf 26941055131685)) (node (lf 5167939596) (lf 1103500669249847366) (lf 5167939596) (lf 5167939596)) (node (lf 16712130743) (lf 7969885243834116915238) (lf 16712130743) (lf 16712130743))) (node (node (lf 12147925125) (lf 9150395794262824747036) (lf 12147925125) (lf 12147925125)) (node (lf 8855301943827497320592) (lf 1116998268757999680) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 121510330671253) (lf 8781397851398063046664) (lf 121510330671253) (lf 121510330671253)) (lf 3277079)) (node (node (lf 121506840682651) (lf 7527091331768779194412) (lf 121506840682651) (lf 121506840682651)) (node (lf 16711688377) (lf 8855473095452583051340) (lf 16711688377) (lf 16711688377)) (node (lf 122610177917086) (lf 828752500785184780) (lf 122610177917086) (lf 122610177917086)) (lf 918820090991050763))) (node (node (node (lf 73735) (lf 1116998268757737483) (lf 73735) (lf 73735)) (node (lf 12148056197) (lf 8043699249423435006004) (lf 12148056197) (lf 12148056197)) (node (lf 1026932878448541828) (lf 1103473177566429196) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 62129856929895) (lf 7305793443383040573466) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1695919) (lf 9060565088) (lf 1695919) (lf 1695919)) (node (lf 1062946280693907596) (lf 9150566945342316298294) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5302214727) (lf 8190984947447971807240) (lf 5302214727) (lf 5302214727)) (node (lf 2105581) (lf 8781541988576371720240) (lf 2105581) (lf 2105581))) (node (node (lf 10134659209) (lf 8855301932278463594524) (lf 10134659209) (lf 10134659209)) (node (lf 3557179428) (lf 1117004865827602504) (lf 3557179428) (lf 3557179428)) (node (lf 5973385289) (lf 7305793433487435923464) (lf 5973385289) (lf 5973385289)) (lf 3227943)) (node (node (lf 4228112411) (lf 918828887084433452) (lf 4228112411) (lf 4228112411)) (node (lf 4362592287) (lf 8486529211176512684116) (lf 4362592287) (lf 4362592287)) (node (lf 7181459523) (lf 7305793435686459179020) (lf 7181459523) (lf 7181459523)) (lf 1080949681804935196)))) (node (node (node (node (lf 155659) (lf 1116987274916986924) (lf 155659) (lf 155659)) (node (lf 53328528777233) (lf 8486484153190006341676) (lf 53328528777233) (lf 53328528777233)) (node (lf 141300197744817) (lf 8855473103149164445786) (lf 141300197744817) (lf 141300197744817)) (node (lf 61029942616103) (lf 8191075026037589147668) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 614411) (lf 954875280517398604) (lf 614411) (lf 614411)) (node (lf 127005338427555) (lf 1035926877187604532) (lf 127005338427555) (lf 127005338427555)) (node (lf 48933166964745) (lf 1103472079396962336) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129789796400) (lf 7969885240535582031904) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 1812111379) (lf 1080990363466727526) (lf 1812111379) (lf 1812111379)) (node (lf 16040452267) (lf 1035933474257174592) (lf 16040452267) (lf 16040452267)) (node (lf 131955221430416) (lf 8191029983444245594120) (lf 131955221430416) (lf 131955221430416)) (node (lf 3293443) (lf 111063023288394) (lf 3293443) (lf 3293443))) (node (node (lf 972878685320429716) (lf 8412697168098940895260) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 105015642841239) (lf 1080989262411497544) (lf 105015642841239) (lf 105015642841239)) (node (lf 121510733373595) (lf 6124985642184786214924) (lf 121510733373595) (lf 121510733373595)) (lf 3162439))) (node (node (node (lf 1335435) (lf 98965375500340) (lf 1335435) (lf 1335435)) (node (lf 2886000675) (lf 7527091336166825705524) (lf 2886000675) (lf 2886000675)) (node (lf 15235326147) (lf 8855473108646722584676) (lf 15235326147) (lf 15235326147)) (node (lf 1108016365720617126) (lf 7305631311597431685142) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 95118293049477) (lf 1026937269984591883) (lf 95118293049477) (lf 95118293049477)) (node (lf 101166211170440) (lf 9150449851752004452406) (lf 101166211170440) (lf 101166211170440)) (node (lf 120410416439491) (lf 1103500667370799146) (lf 120410416439491) (lf 120410416439491)) (node (lf 2023651) (lf 8781442903887011250214) (lf 2023651) (lf 2023651))) (node (node (lf 46732801187861) (lf 8412490002516081475612) (lf 46732801187861) (lf 46732801187861)) (node (lf 16174686383) (lf 8855392024062220468288) (lf 16174686383) (lf 16174686383)) (node (lf 981901281160872082) (lf 720650714149552136) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3244303) (lf 972885278631592004) (lf 3244303) (lf 3244303))) (node (node (lf 8043492070650799079562) (lf 1116978477548781596) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 136902151184567) (lf 8486484170782192386124) (lf 136902151184567) (lf 136902151184567)) (node (lf 1826911) (lf 7231817308207136849932) (lf 1826911) (lf 1826911)) (lf 3342703))) (node (node (node (lf 4630814725) (lf 105562444988480) (lf 4630814725) (lf 4630814725)) (node (lf 55528894341157) (lf 8855301945472603127860) (lf 55528894341157) (lf 55528894341157)) (node (lf 55530505150469) (lf 1103489669972656136) (lf 55530505150469) (lf 55530505150469)) (node (lf 60480320979018) (lf 891795196571336726) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 1187975) (lf 1035947767908483083) (lf 1187975) (lf 1187975)) (node (lf 26391299309604) (lf 9150503894947532996662) (lf 26391299309604) (lf 26391299309604)) (node (lf 13758980237) (lf 1103503968992739416) (lf 13758980237) (lf 13758980237)) (node (lf 8121024600) (lf 828759099868315690) (lf 8121024600) (lf 8121024600))) (node (node (lf 117108525670533) (lf 8043600157037493141532) (lf 117108525670533) (lf 117108525670533)) (node (lf 3557187603) (lf 1035933474525855808) (lf 3557187603) (lf 3557187603)) (node (lf 9003002017000365523092) (lf 7231916385199915925512) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3244315)) (node (node (lf 121506572181645) (lf 8412535047308448284716) (lf 121506572181645) (lf 121506572181645)) (node (lf 12819194011) (lf 9150666036628746534988) (lf 12819194011) (lf 12819194011)) (node (lf 122610177917086) (lf 747674510937079820) (lf 122610177917086) (lf 122610177917086)) (lf 981870486713761803))) (node (node (node (lf 1122439) (lf 116557292929096) (lf 1122439) (lf 1122439)) (node (lf 125905692565637) (lf 918833287144243252) (lf 125905692565637) (lf 125905692565637)) (node (lf 4899528771) (lf 1103489670241091596) (lf 4899528771) (lf 4899528771)) (node (lf 7584211023) (lf 828753601639006240) (lf 7584211023) (lf 7584211023))) (node (node (lf 2214731789) (lf 131948912312331) (lf 2214731789) (lf 2214731789)) (node (lf 3288719403) (lf 1080963973644025910) (lf 3288719403) (lf 3288719403)) (node (lf 7449731143) (lf 5903624711100845686792) (lf 7449731143) (lf 7449731143)) (node (lf 1941725) (lf 891817192172601406) (lf 1941725) (lf 1941725))) (node (node (lf 14563942551) (lf 85768350007324) (lf 14563942551) (lf 14563942551)) (node (lf 99517816152213) (lf 1035944469373550664) (lf 99517816152213) (lf 99517816152213)) (node (lf 8120901705) (lf 882780300735184904) (lf 8120901705) (lf 8120901705)) (lf 3162411)) (node (node (lf 6375858207) (lf 1035922479140896812) (lf 6375858207) (lf 6375858207)) (node (lf 12953575607) (lf 1035944469642133588) (lf 12953575607) (lf 12953575607)) (node (lf 15369789603) (lf 7969885229540465754124) (lf 15369789603) (lf 15369789603)) (lf 810742494416699399)))) (node (node (node (node (lf 548899) (lf 98965375221812) (lf 548899) (lf 548899)) (node (lf 10625756950164884652048) (lf 1035922479141093420) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 869299194036617376) (lf 9150666044325327929434) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 495453140528414758) (lf 8781442893991406600212) (lf 495453140528414758) (lf 495453140528414758))) (node (node (lf 1663115) (lf 1026932871938015243) (lf 1663115) (lf 1663115)) (node (lf 12416508069) (lf 8486529193584326639668) (lf 12416508069) (lf 12416508069)) (node (lf 57729259970569) (lf 1103489671851704356) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175194289) (lf 828755800930730020) (lf 16175194289) (lf 16175194289))) (node (node (lf 12013707411) (lf 1117019159478976523) (lf 12013707411) (lf 12013707411)) (node (lf 1450033) (lf 7822338327135587500096) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 6272586614173472079880) (lf 1728595) (lf 1728595)) (node (lf 3227913) (lf 1071978769453793374) (lf 3227913) (lf 3227913))) (node (node (lf 1269787) (lf 1026906483659112476) (lf 1269787) (lf 1269787)) (node (lf 7010591510958326464662) (lf 1117019159478976584) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 120410684874907) (lf 7010429357724455305228) (lf 120410684874907) (lf 120410684874907)) (lf 3342663))) (node (node (node (lf 1597603) (lf 1116991672695062580) (lf 1597603) (lf 1597603)) (node (lf 12013838499) (lf 8486322028001467220020) (lf 12013838499) (lf 12013838499)) (node (lf 14161633475) (lf 9150666049822886068324) (lf 14161633475) (lf 14161633475)) (node (lf 57731273498697) (lf 747680008495218710) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 6346382602072256233604) (lf 116557293109332) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 10994466657705893576714) (lf 100062001168438) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 981896882577490058) (lf 134703329247300) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1859763) (lf 909828290939273254) (lf 1859763) (lf 1859763))) (node (node (lf 12147925139) (lf 810733699665920028) (lf 12147925139) (lf 12147925139)) (node (lf 16174686381) (lf 8486484164185122619456) (lf 16174686381) (lf 16174686381)) (node (lf 48933972254741) (lf 6272640657369000624136) (lf 48933972254741) (lf 48933972254741)) (node (lf 3178773) (lf 972886378143219782) (lf 3178773) (lf 3178773))) (node (node (lf 15944730714125) (lf 7527082324569524437036) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953526453) (lf 1026932871938179148) (lf 12953526453) (lf 12953526453)) (node (lf 794719) (lf 6493974566855176880140) (lf 794719) (lf 794719)) (lf 85771235328007))) (node (node (node (lf 10000375941) (lf 105559559241739) (lf 10000375941) (lf 10000375941)) (node (lf 11611185315) (lf 981883680853655604) (lf 11611185315) (lf 11611185315)) (node (lf 125907840311491) (lf 1103503963624030216) (lf 125907840311491) (lf 125907840311491)) (node (lf 16175177957) (lf 7231844337501482516506) (lf 16175177957) (lf 16175177957))) (node (node (lf 1302667) (lf 1117012563415990362) (lf 1302667) (lf 1302667)) (node (lf 97318390292645) (lf 954863183674900534) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886871693) (lf 5534653800828964536328) (lf 130305886871693) (lf 130305886871693)) (node (lf 141303956299961) (lf 7969903260431649685546) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1237015) (lf 819740901202378780) (lf 1237015) (lf 1237015)) (node (lf 12148170899) (lf 1116998268758081600) (lf 12148170899) (lf 12148170899)) (node (lf 5973270551) (lf 891813890416492552) (lf 5973270551) (lf 5973270551)) (lf 3211553)) (node (node (lf 990878240020267148) (lf 9150404810258172526636) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12752076954) (lf 981901274113589332) (lf 12752076954) (lf 12752076954)) (node (lf 6510329888) (lf 828759097855049740) (lf 6510329888) (lf 6510329888)) (lf 1026906483658555403))) (node (node (node (lf 1122313) (lf 6443040775) (lf 1122313) (lf 1122313)) (node (lf 30239724199971) (lf 954862083492184116) (lf 30239724199971) (lf 30239724199971)) (node (lf 6912860231) (lf 1103473178103300116) (lf 6912860231) (lf 6912860231)) (node (lf 7449960495) (lf 765699904562872352) (lf 7449960495) (lf 7449960495))) (node (node (lf 3288604689) (lf 136348770959456) (lf 3288604689) (lf 3288604689)) (node (lf 3154468903) (lf 8855464076158700388406) (lf 3154468903) (lf 3154468903)) (node (lf 1827023) (lf 7969660047360073564168) (lf 1827023) (lf 1827023)) (node (lf 901182) (lf 1071961177267748926) (lf 901182) (lf 901182))) (node (node (lf 10805747849) (lf 1116978477548503068) (lf 10805747849) (lf 10805747849)) (node (lf 1098977826827436180) (lf 119853210615880) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 66526963769417) (lf 8191246156226359771144) (lf 66526963769417) (lf 66526963769417)) (lf 3309867)) (node (node (lf 14966595743) (lf 918828888426643500) (lf 14966595743) (lf 14966595743)) (node (lf 12819292319) (lf 1117009263874359380) (lf 12819292319) (lf 12819292319)) (node (lf 57731139018789) (lf 8191264172823892541452) (lf 57731139018789) (lf 57731139018789)) (lf 954857688331354156)))) (node (node (node (node (lf 1204357) (lf 98965106982964) (lf 1204357) (lf 1204357)) (node (lf 12953329823) (lf 8486529189186280128556) (lf 12953329823) (lf 12953329823)) (node (lf 1153027619828400288) (lf 1117018059967332448) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 135805726941383) (lf 7969876226739257507860) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 42334217805837) (lf 1080976070084001868) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416508041) (lf 1035926877456089140) (lf 12416508041) (lf 12416508041)) (node (lf 58829979623499) (lf 134702523793446) (lf 58829979623499) (lf 58829979623499)) (node (lf 811091) (lf 909828290805055524) (lf 811091) (lf 811091))) (node (node (lf 14161207443) (lf 136348770959466) (lf 14161207443) (lf 14161207443)) (node (lf 62125695672337) (lf 8486421113790339317824) (lf 62125695672337) (lf 62125695672337)) (node (lf 5704933395) (lf 6125039683181291503624) (lf 5704933395) (lf 5704933395)) (node (lf 3178765) (lf 891817186803892286) (lf 3178765) (lf 3178765))) (node (node (lf 10671595675) (lf 1116978477548699676) (lf 10671595675) (lf 10671595675)) (node (lf 9076653869361651826838) (lf 8043735291414593568844) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 990912328639266970) (lf 7969660049559096819724) (lf 990912328639266970) (lf 990912328639266970)) (lf 3260747))) (node (node (node (lf 1409359877) (lf 100064886849590) (lf 1409359877) (lf 1409359877)) (node (lf 15235080355) (lf 864790089333997620) (lf 15235080355) (lf 15235080355)) (node (lf 42336097181763) (lf 1103458883646619656) (lf 42336097181763) (lf 42336097181763)) (node (lf 66528037642341) (lf 1071957876451164182) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 253969) (lf 1117009264881107028) (lf 253969) (lf 253969)) (node (lf 11611234467) (lf 1080963973643829302) (lf 11611234467) (lf 11611234467)) (node (lf 5167988804) (lf 1103500668712976446) (lf 5167988804) (lf 5167988804)) (node (lf 2007269) (lf 1071957877524906022) (lf 2007269) (lf 2007269))) (node (node (lf 117110136283283) (lf 810733701276532764) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953460881) (lf 1026926274868412480) (lf 12953460881) (lf 12953460881)) (node (lf 48384216432660) (lf 7453232278088559411208) (lf 48384216432660) (lf 48384216432660)) (node (lf 3326229) (lf 972888577166475338) (lf 3326229) (lf 3326229))) (node (node (lf 15944663597068) (lf 8412526040109193527340) (lf 15944663597068) (lf 15944663597068)) (node (lf 16711622837) (lf 1117004865827766348) (lf 16711622837) (lf 16711622837)) (node (lf 778331) (lf 7453205258689818394636) (lf 778331) (lf 778331)) (lf 819740903148535836))) (node (node (node (lf 13221666949) (lf 105562176831552) (lf 13221666949) (lf 13221666949)) (node (lf 125906229436579) (lf 98963160629300) (lf 125906229436579) (lf 125906229436579)) (node (lf 125907840311429) (lf 1103464381473275916) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906676909) (lf 720660609754202138) (lf 15906676909) (lf 15906676909))) (node (node (lf 1433735) (lf 125353386082400) (lf 1433735) (lf 1433735)) (node (lf 97318390243469) (lf 8412697182392592056374) (lf 97318390243469) (lf 97318390243469)) (node (lf 14832738445) (lf 6493884492663606050824) (lf 14832738445) (lf 14832738445)) (node (lf 9445854497302812229816) (lf 1071957878195994672) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12282159251) (lf 8043645193033766928412) (lf 12282159251) (lf 12282159251)) (node (lf 1466531) (lf 112156629106760) (lf 1466531) (lf 1466531)) (node (lf 51682952757318) (lf 101164197412872) (lf 51682952757318) (lf 51682952757318)) (lf 3227941)) (node (node (lf 2214846487) (lf 8043645201829859950636) (lf 2214846487) (lf 2214846487)) (node (lf 35738356211759) (lf 1035944469373648980) (lf 35738356211759) (lf 35738356211759)) (node (lf 7181475939) (lf 891813890684928012) (lf 7181475939) (lf 7181475939)) (lf 85770967531548))) (node (node (node (lf 1188989884648439812) (lf 125353654517832) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 10847144912193109417990) (lf 8855392017465150701620) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1035941177349128326) (lf 1103490770289606676) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131957436235982) (lf 972878685319921696) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1187981) (lf 125351439925259) (lf 1187981) (lf 1187981)) (node (lf 7449468967) (lf 1080963973644107830) (lf 7449468967) (lf 7449468967)) (node (lf 16040714443) (lf 5903633718300100444168) (lf 16040714443) (lf 16040714443)) (node (lf 17249018049) (lf 999906881764573252) (lf 17249018049) (lf 17249018049))) (node (node (lf 14563844233) (lf 918820093004709916) (lf 14563844233) (lf 14563844233)) (node (lf 34088551858214) (lf 1117012562409111624) (lf 34088551858214) (lf 34088551858214)) (node (lf 52232909840411) (lf 8191327221019652587528) (lf 52232909840411) (lf 52232909840411)) (lf 3309873)) (node (node (lf 12819095703) (lf 9150503889449974857772) (lf 12819095703) (lf 12819095703)) (node (lf 4362584112) (lf 119853881753690) (lf 4362584112) (lf 4362584112)) (node (lf 57181383196708) (lf 828747003763834900) (lf 57181383196708) (lf 57181383196708)) (lf 1035922479140667399))))) (node (node (node (node (node (lf 286725) (lf 1116987273641295879) (lf 286725) (lf 286725)) (node (lf 35736342749213) (lf 954857686116761644) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115691389089) (lf 8855464095949909688410) (lf 106115691389089) (lf 106115691389089)) (node (lf 1099008066820014244) (lf 7231844334202947633172) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 106507) (lf 131950724382792) (lf 106507) (lf 106507)) (node (lf 15503581351) (lf 8855419039062914973748) (lf 15503581351) (lf 15503581351)) (node (lf 57729259987013) (lf 1103500666028621846) (lf 57729259987013) (lf 57729259987013)) (node (lf 1974385) (lf 855771897110446112) (lf 1974385) (lf 1974385))) (node (node (lf 1450129) (lf 1117018061242564708) (lf 1450129) (lf 1450129)) (node (lf 16040468655) (lf 981890277923422272) (lf 16040468655) (lf 16040468655)) (node (lf 16174915729) (lf 7305586267904576503816) (lf 16174915729) (lf 16174915729)) (node (lf 3227907) (lf 999907981276201030) (lf 3227907) (lf 3227907))) (node (node (lf 14564139145) (lf 954848890023739420) (lf 14564139145) (lf 14564139145)) (node (lf 105015777091735) (lf 136347495694408) (lf 105015777091735) (lf 105015777091735)) (node (lf 50033282596890) (lf 5682263784414951669772) (lf 50033282596890) (lf 50033282596890)) (lf 3227973))) (node (node (node (lf 1335431) (lf 1035926877187244043) (lf 1335431) (lf 1335431)) (node (lf 864779649745649808) (lf 1116987273641803820) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 13356277955) (lf 136347495776352) (lf 13356277955) (lf 13356277955)) (node (lf 1108016365720846502) (lf 891794097059708948) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 95118293082253) (lf 981901273039798283) (lf 95118293082253) (lf 95118293082253)) (node (lf 828759099600830600) (lf 864791188845625398) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 113813212455107) (lf 1103478677137915946) (lf 113813212455107) (lf 113813212455107)) (node (lf 2007267) (lf 7969903257133114802212) (lf 2007267) (lf 2007267))) (node (node (lf 46732801122323) (lf 7527046286976412385308) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879702701) (lf 8412670166292385923136) (lf 11879702701) (lf 11879702701)) (node (lf 14295916691) (lf 7231844327605877866504) (lf 14295916691) (lf 14295916691)) (node (lf 3326221) (lf 891820485338775620) (lf 3326221) (lf 3326221))) (node (node (lf 10671579283) (lf 1035913683316555804) (lf 10671579283) (lf 10671579283)) (node (lf 136901614297269) (lf 8855392030659290234956) (lf 136901614297269) (lf 136901614297269)) (node (lf 14832804045) (lf 675616916899020812) (lf 14832804045) (lf 14832804045)) (lf 3309929))) (node (node (node (lf 4630618117) (lf 100064887128118) (lf 4630618117) (lf 4630618117)) (node (lf 29140078338083) (lf 8412580087702768582708) (lf 29140078338083) (lf 29140078338083)) (node (lf 55530505183301) (lf 1103475376321282056) (lf 55530505183301) (lf 55530505183301)) (node (lf 13282196226605860028488) (lf 7969876227838769135638) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 647215) (lf 119856096346202) (lf 647215) (lf 647215)) (node (lf 26941055131661) (lf 8412634131997808754742) (lf 26941055131661) (lf 26941055131661)) (node (lf 13758980293) (lf 1103503967784779846) (lf 13758980293) (lf 13758980293)) (node (lf 16577781943) (lf 891803992664358950) (lf 16577781943) (lf 16577781943))) (node (node (lf 14295408773) (lf 819740898920677404) (lf 14295408773) (lf 14295408773)) (node (lf 1466419) (lf 1026926275271098432) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834406084) (lf 7305676339897124077576) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3293463)) (node (node (lf 86322065875085) (lf 7822239236948668891180) (lf 86322065875085) (lf 86322065875085)) (node (lf 2039993) (lf 9150621000632472748108) (lf 2039993) (lf 2039993)) (node (lf 14967062686) (lf 7969732107153134878732) (lf 14967062686) (lf 14967062686)) (lf 954848891969896476))) (node (node (node (lf 188423) (lf 112159246352456) (lf 188423) (lf 188423)) (node (lf 15369412773) (lf 918833286473154612) (lf 15369412773) (lf 15369412773)) (node (lf 1026937276495052932) (lf 1103475376589717516) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7584211051) (lf 7969885237237047148570) (lf 7584211051) (lf 7584211051))) (node (node (lf 7600842271574581133446) (lf 7114326027) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1062944631225090188) (lf 1026920777310273590) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6375989323) (lf 630578721601978376) (lf 6375989323) (lf 6375989323)) (node (lf 2105565) (lf 972874283515314224) (lf 2105565) (lf 2105565))) (node (node (lf 14563860629) (lf 9150449837458353291292) (lf 14563860629) (lf 14563860629)) (node (lf 3557179412) (lf 981901273039798344) (lf 3557179412) (lf 3557179412)) (node (lf 8120901717) (lf 7453367386077380771848) (lf 8120901717) (lf 8120901717)) (lf 3260711)) (node (node (lf 6375596059) (lf 954857684640268332) (lf 6375596059) (lf 6375596059)) (node (lf 4228309039) (lf 1026937270387376212) (lf 4228309039) (lf 4228309039)) (node (lf 7181459491) (lf 7969876222341210996748) (lf 7181459491) (lf 7181459491)) (lf 1116978478555529244)))) (node (node (node (node (lf 286731) (lf 864790093561856052) (lf 286731) (lf 286731)) (node (lf 53330676293661) (lf 981879283881033772) (lf 53330676293661) (lf 53330676293661)) (node (lf 141300197744801) (lf 9150621008329054142554) (lf 141300197744801) (lf 141300197744801)) (node (lf 57731273252903) (lf 828753600833699860) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1155211) (lf 981896874993221643) (lf 1155211) (lf 1155211)) (node (lf 127005875298467) (lf 98963160825908) (lf 127005875298467) (lf 127005875298467)) (node (lf 57729259986953) (lf 1103500666699710496) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584202800) (lf 891800694129475616) (lf 7584202800) (lf 7584202800))) (node (node (lf 1812127763) (lf 1080990361923141643) (lf 1812127763) (lf 1812127763)) (node (lf 12819226791) (lf 105560230395968) (lf 12819226791) (lf 12819226791)) (node (lf 131955221430416) (lf 675614717875765256) (lf 131955221430416) (lf 131955221430416)) (node (lf 3318163) (lf 999917876880851032) (lf 3318163) (lf 3318163))) (node (node (lf 972878684649324680) (lf 981870487788011548) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 100617327796375) (lf 1117018059967332424) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610245066955) (lf 6272559594774731063308) (lf 122610245066955) (lf 122610245066955)) (lf 3211591))) (node (node (node (lf 1597579) (lf 1080962875676033076) (lf 1597579) (lf 1597579)) (node (lf 3422871587) (lf 8043600170231632674868) (lf 3422871587) (lf 3422871587)) (node (lf 13624729795) (lf 9150621013826612281444) (lf 13624729795) (lf 13624729795)) (node (lf 9076870067985174806694) (lf 720658410730946582) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 112710479093893) (lf 1035944471588290644) (lf 112710479093893) (lf 112710479093893)) (node (lf 101166882275464) (lf 918834384642572342) (lf 101166882275464) (lf 101166882275464)) (node (lf 8043708269824413548682) (lf 134701583761450) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2023635) (lf 855785095410728998) (lf 2023635) (lf 2023635))) (node (node (lf 46732801122309) (lf 8486276978811053899804) (lf 46732801122309) (lf 46732801122309)) (node (lf 132504104607919) (lf 9150539929242110165056) (lf 132504104607919) (lf 132504104607919)) (node (lf 1744981) (lf 8781370829800298774536) (lf 1744981) (lf 1744981)) (node (lf 3260687) (lf 7969903275824812474438) (lf 3260687) (lf 3260687))) (node (node (lf 1286173) (lf 9150666010240467468316) (lf 1286173) (lf 1286173)) (node (lf 1515703) (lf 981896876067078220) (lf 1515703) (lf 1515703)) (node (lf 6510338139) (lf 7305604284502109274124) (lf 6510338139) (lf 6510338139)) (lf 3252619))) (node (node (node (lf 9463472261) (lf 954868679756480523) (lf 9463472261) (lf 9463472261)) (node (lf 55528894275589) (lf 9150449850652492824628) (lf 55528894275589) (lf 55528894275589)) (node (lf 55531042021381) (lf 1103490769484300296) (lf 55531042021381) (lf 55531042021381)) (node (lf 60480320978986) (lf 972859989864153110) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 1302673) (lf 119856096428122) (lf 1302673) (lf 1302673)) (node (lf 26391299309580) (lf 8043735279319965663286) (lf 26391299309580) (lf 26391299309580)) (node (lf 121509793849541) (lf 134704670769240) (lf 121509793849541) (lf 121509793849541)) (node (lf 991336) (lf 7969786166841337839658) (lf 991336) (lf 991336))) (node (node (lf 117110136348821) (lf 819740900531290140) (lf 117110136348821) (lf 117110136348821)) (node (lf 12282405043) (lf 8855473088855513284672) (lf 12282405043) (lf 12282405043)) (node (lf 9003002018649834291348) (lf 7453277314084833198088) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3277083)) (node (node (lf 720662262378037388) (lf 8486322023603420708908) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12013887643) (lf 981901273442500692) (lf 12013887643) (lf 12013887643)) (node (lf 53332690018337) (lf 828755799320117260) (lf 53332690018337) (lf 53332690018337)) (lf 85768349646859))) (node (node (node (lf 1237127) (lf 116557561364552) (lf 1237127) (lf 1237127)) (node (lf 125906229436549) (lf 8855355988668131672116) (lf 125906229436549) (lf 125906229436549)) (node (lf 5302198343) (lf 1103490769752735756) (lf 5302198343) (lf 5302198343)) (node (lf 7449960551) (lf 7305658338692754096160) (lf 7449960551) (lf 7449960551))) (node (node (lf 3288473613) (lf 136347495694343) (lf 3288473613) (lf 3288473613)) (node (lf 3288719399) (lf 1116992771199860790) (lf 3288719399) (lf 3288719399)) (node (lf 7449862223) (lf 828743704423596040) (lf 7449862223) (lf 7449862223)) (node (lf 140753864851676) (lf 972881985465417790) (lf 140753864851676) (lf 140753864851676))) (node (node (lf 12416376969) (lf 1026906483658915868) (lf 12416376969) (lf 12416376969)) (node (lf 1098979476296319140) (lf 116555346772040) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 53332287332425) (lf 8781532959386884407304) (lf 53332287332425) (lf 53332287332425)) (lf 3195179)) (node (node (lf 10805829787) (lf 94565114118188) (lf 10805829787) (lf 10805829787)) (node (lf 12953575599) (lf 8855473099850629562452) (lf 12953575599) (lf 12953575599)) (node (lf 15504007363) (lf 891789699013197836) (lf 15504007363) (lf 15504007363)) (lf 810742499986800684)))) (node (node (node (node (lf 77978150488493595035746308) (lf 918833289090400308) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10625756967207516225552) (lf 94565114314796) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1153027620231119024) (lf 1035953265466703968) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 131407143526599) (lf 972878684514615316) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1155085) (lf 1035940071326973963) (lf 1155085) (lf 1155085)) (node (lf 11208532105) (lf 1026919678201331764) (lf 11208532105) (lf 11208532105)) (node (lf 57730333745161) (lf 1103490771363348516) (lf 57730333745161) (lf 57730333745161)) (node (lf 16175177905) (lf 7969759141945038684196) (lf 16175177905) (lf 16175177905))) (node (node (lf 14161191059) (lf 1117019160754192486) (lf 14161191059) (lf 14161191059)) (node (lf 35737416622125) (lf 8043699256020504772672) (lf 35737416622125) (lf 35737416622125)) (node (lf 696403) (lf 7231817306008113594376) (lf 696403) (lf 696403)) (node (lf 3260681) (lf 130854232637544) (lf 3260681) (lf 3260681))) (node (node (lf 10404098780955983101962) (lf 1035913683048071196) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 9076653869361651925158) (lf 131948912394312) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 999920078253867210) (lf 7231790286609372577804) (lf 999920078253867210) (lf 999920078253867210)) (lf 3162443))) (node (node (node (lf 7158066364012550996100) (lf 1116991671687872523) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15235063971) (lf 819754095341912116) (lf 15235063971) (lf 15235063971)) (node (lf 15235375299) (lf 1117019159479009382) (lf 15235375299) (lf 15235375299)) (node (lf 66528037642343) (lf 882806692101259286) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7526974222789667537028) (lf 116557561544788) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 90068884478223274941366282) (lf 1026920777310076982) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 981897982089117834) (lf 134703463465030) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1728691) (lf 972878685722574886) (lf 1728691) (lf 1728691))) (node (node (lf 14295408787) (lf 7527082315773431414812) (lf 14295408787) (lf 14295408787)) (node (lf 106114751766673) (lf 981890278997311552) (lf 106114751766673) (lf 106114751766673)) (node (lf 48384216547396) (lf 828753600028393480) (lf 48384216547396) (lf 48384216547396)) (node (lf 3195157) (lf 8781623065464292442182) (lf 3195157) (lf 3195157))) (node (node (lf 18143888187405) (lf 7822230229749414133804) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953526453) (lf 1035940071327137868) (lf 12953526453) (lf 12953526453)) (node (lf 6510338127) (lf 828750301761896460) (lf 6510338127) (lf 6510338127)) (lf 126452897726475))) (node (node (node (lf 11074117765) (lf 1026926277217255488) (lf 11074117765) (lf 11074117765)) (node (lf 12148056227) (lf 98962489540660) (lf 12148056227) (lf 12148056227)) (node (lf 125908377182403) (lf 134699302060040) (lf 125908377182403) (lf 125908377182403)) (node (lf 16175177933) (lf 7305631313796454940698) (lf 16175177933) (lf 16175177933))) (node (node (lf 1433739) (lf 1117012562409111563) (lf 1433739) (lf 1433739)) (node (lf 97318390292621) (lf 8855392018564662329398) (lf 97318390292621) (lf 97318390292621)) (node (lf 14832738501) (lf 5682227753418909384712) (lf 14832738501) (lf 14832738501)) (node (lf 141303956054201) (lf 891813893100847152) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 3691241495) (lf 9150404801462079504412) (lf 3691241495) (lf 3691241495)) (node (lf 1499315) (lf 9150666030031676768320) (lf 1499315) (lf 1499315)) (node (lf 6376022039) (lf 909828288926007304) (lf 6376022039) (lf 6376022039)) (lf 3244321)) (node (node (lf 990879889489035404) (lf 864785691287486508) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 11946770586) (lf 8855419056655101018196) (lf 11946770586) (lf 11946770586)) (node (lf 6510280736) (lf 7305703363693911605260) (lf 6510280736) (lf 6510280736)) (lf 1035913685262712860))) (node (node (node (lf 1188959098322862084) (lf 9060483144) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 10846928735012479320070) (lf 8412670159695316156468) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 98531217785703672605851654) (lf 1103478675661520916) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 110620845065368920025317422) (lf 7305703374689027883040) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 9731940489) (lf 1035953267681312868) (lf 9731940489) (lf 9731940489)) (node (lf 4228243499) (lf 9150611981338590085174) (lf 4228243499) (lf 4228243499)) (node (lf 1958095) (lf 8191020976244990836744) (lf 1958095) (lf 1958095)) (node (lf 770110) (lf 891820490707484740) (lf 770110) (lf 770110))) (node (node (lf 12416458901) (lf 918820092333621276) (lf 12416458901) (lf 12416458901)) (node (lf 1098979476296204436) (lf 1026940568519524424) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 16711885013) (lf 891787499989942280) (lf 16711885013) (lf 16711885013)) (lf 3178801)) (node (node (lf 10671579287) (lf 8412634126500250615852) (lf 10671579287) (lf 10671579287)) (node (lf 864796144030826654) (lf 9150666041026793046100) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 57181383442500) (lf 8781559983183671934988) (lf 57181383442500) (lf 57181383442500)) (lf 94567060471852)))) (node (node (node (node (lf 1335429) (lf 98965375418420) (lf 1335429) (lf 1335429)) (node (lf 10805813393) (lf 1026915280154820652) (lf 10805813393) (lf 10805813393)) (node (lf 1597507) (lf 126450951569504) (lf 1597507) (lf 1597507)) (node (lf 135805726941351) (lf 8191237155624174780436) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 80999653353768227677749252) (lf 1117004865827602439) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12416589989) (lf 8855473082258443518004) (lf 12416589989) (lf 12416589989)) (node (lf 58829979639883) (lf 1103490771497566246) (lf 58829979639883) (lf 58829979639883)) (node (lf 811059) (lf 972878685588357156) (lf 811059) (lf 811059))) (node (node (lf 14161240211) (lf 1117024657037197323) (lf 14161240211) (lf 14161240211)) (node (lf 62126769446929) (lf 918839884214009920) (lf 62126769446929) (lf 62126769446929)) (node (lf 745555) (lf 6272613635771236352008) (lf 745555) (lf 745555)) (node (lf 3195149) (lf 8191327250706466537534) (lf 3195149) (lf 3195149))) (node (node (lf 120407194837147) (lf 8486529180390187106332) (lf 120407194837147) (lf 120407194837147)) (node (lf 9076653868811560468630) (lf 954875277631717452) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 999919527894007962) (lf 8191020978444014092300) (lf 999919527894007962) (lf 999919527894007962)) (lf 3342667))) (node (node (node (lf 2483101701) (lf 954863185621057590) (lf 2483101701) (lf 2483101701)) (node (lf 12013887651) (lf 7527136372163099492404) (lf 12013887651) (lf 12013887651)) (node (lf 46734412128323) (lf 1103463281693196296) (lf 46734412128323) (lf 46734412128323)) (node (lf 62129454227529) (lf 7305766419586253045782) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 385041) (lf 1117009263874179083) (lf 385041) (lf 385041)) (node (lf 11745452195) (lf 1116992771199664182) (lf 11745452195) (lf 11745452195)) (node (lf 42336164282380) (lf 1103490773510832196) (lf 42336164282380) (lf 42336164282380)) (node (lf 2007253) (lf 8191210143922015158310) (lf 2007253) (lf 2007253))) (node (node (lf 10537312389) (lf 8412526031313100505116) (lf 10537312389) (lf 10537312389)) (node (lf 16174817457) (lf 1035933474257371200) (lf 16174817457) (lf 16174817457)) (node (lf 119311307530437) (lf 7969741112153366380552) (lf 119311307530437) (lf 119311307530437)) (node (lf 3162391) (lf 8781650089261079969866) (lf 3162391) (lf 3162391))) (node (node (lf 17594132365324) (lf 810742498040643628) (lf 17594132365324) (lf 17594132365324)) (node (lf 16711622837) (lf 8486529206778466173004) (lf 16711622837) (lf 16711622837)) (node (lf 6376087583) (lf 7969714092754625363980) (lf 6376087583) (lf 6376087583)) (lf 819740897712504843))) (node (node (node (lf 13221798021) (lf 105560230330379) (lf 13221798021) (lf 13221798021)) (node (lf 12148121765) (lf 1080962874132201524) (lf 12148121765) (lf 12148121765)) (node (lf 125908377182341) (lf 1103466580496564236) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906480301) (lf 828753601236353050) (lf 15906480301) (lf 15906480301))) (node (node (lf 1695879) (lf 125351037239307) (lf 1695879) (lf 1695879)) (node (lf 130304007577741) (lf 8486484158687564480566) (lf 130304007577741) (lf 130304007577741)) (node (lf 15906480269) (lf 828739306377019400) (lf 15906480269) (lf 15906480269)) (node (lf 1121531563521802424) (lf 882802290967740464) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 12282224791) (lf 864776896805077020) (lf 12282224791) (lf 12282224791)) (node (lf 1466515) (lf 1026932871938015304) (lf 1466515) (lf 1466515)) (node (lf 51682952757270) (lf 1071957875511640072) (lf 51682952757270) (lf 51682952757270)) (lf 3309861)) (node (node (lf 4228128799) (lf 864785693569187884) (lf 4228128799) (lf 4228128799)) (node (lf 35738356211743) (lf 116555346870356) (lf 35738356211743) (lf 35738356211743)) (node (lf 7181492323) (lf 101164465848332) (lf 7181492323) (lf 7181492323)) (lf 85769020735499))) (node (node (node (lf 1188989885118226438) (lf 126450682888203) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 88859811120685952352403462) (lf 9150539922645040398388) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 126457193447558) (lf 1103500665894404116) (lf 126457193447558) (lf 126457193447558)) (node (lf 131957436235950) (lf 999900283084193824) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 10805715081) (lf 1080989262411497483) (lf 10805715081) (lf 10805715081)) (node (lf 7449600047) (lf 1116992771199942710) (lf 7449600047) (lf 7449600047)) (node (lf 14966972615) (lf 6124994647185017716744) (lf 14966972615) (lf 14966972615)) (node (lf 17248952513) (lf 107764488405060) (lf 17248952513) (lf 17248952513))) (node (node (lf 14564139157) (lf 9150503880653881835548) (lf 14564139157) (lf 14564139157)) (node (lf 34088551858198) (lf 125351037239368) (lf 34088551858198) (lf 34088551858198)) (node (lf 50033349713947) (lf 972852293282758664) (lf 50033349713947) (lf 50033349713947)) (lf 3309887)) (node (node (lf 14966579351) (lf 8043735273822407524396) (lf 14966579351) (lf 14966579351)) (node (lf 4362584096) (lf 1080983764853325914) (lf 4362584096) (lf 4362584096)) (node (lf 1099008066820260036) (lf 7231817312605183361044) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 1035922479140667403))))) (node (node (node (node (node (lf 548869) (lf 1116987274648551468) (lf 548869) (lf 548869)) (node (lf 53328528793629) (lf 9150539918246993887276) (lf 53328528793629) (lf 53328528793629)) (node (lf 141300197744825) (lf 9150612001129799385178) (lf 141300197744825) (lf 141300197744825)) (node (lf 1892455) (lf 7305631310497920057364) (lf 1892455) (lf 1892455))) (node (node (lf 221195) (lf 136348502523976) (lf 221195) (lf 221195)) (node (lf 15503646887) (lf 9150566944242804670516) (lf 15503646887) (lf 15503646887)) (node (lf 40136939708425) (lf 1103469879971020826) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856913457) (lf 7305793446681575456800) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1204243) (lf 126450951569419) (lf 1204243) (lf 1204243)) (node (lf 11745452199) (lf 105559559307328) (lf 11745452199) (lf 11745452199)) (node (lf 16107815116) (lf 7453160220494521352200) (lf 16107815116) (lf 16107815116)) (node (lf 3252619) (lf 108864000032838) (lf 3252619) (lf 3252619))) (node (node (lf 828750302433935496) (lf 9150539909450900865052) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 101717107859607) (lf 1035953265466703944) (lf 101717107859607) (lf 101717107859607)) (node (lf 423388398255423514) (lf 5903624713299868942348) (lf 423388398255423514) (lf 423388398255423514)) (lf 3260741))) (node (node (node (lf 1597575) (lf 98965107064884) (lf 1597575) (lf 1597575)) (node (lf 2617548835) (lf 9150666019036560490540) (lf 2617548835) (lf 2617548835)) (node (lf 13624713411) (lf 1117024657037197408) (lf 13624713411) (lf 13624713411)) (node (lf 1071983720075411622) (lf 999880488116797460) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 112710479126669) (lf 116557293027412) (lf 112710479126669) (lf 112710479126669)) (node (lf 101166882275492) (lf 8043645207327418089526) (lf 101166882275492) (lf 101166882275492)) (node (lf 120410416455883) (lf 1103489672254357546) (lf 120410416455883) (lf 120410416455883)) (node (lf 2007251) (lf 828755801064947750) (lf 2007251) (lf 2007251))) (node (node (lf 29139004465157) (lf 7822194192156302082076) (lf 29139004465157) (lf 29139004465157)) (node (lf 106114751783085) (lf 8486457142587358347328) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698569923) (lf 7453205256490795139080) (lf 14698569923) (lf 14698569923)) (node (lf 3162383) (lf 8781541999571487998020) (lf 3162383) (lf 3162383))) (node (node (lf 14698143899) (lf 9150620974244193681436) (lf 14698143899) (lf 14698143899)) (node (lf 12953526455) (lf 9150539935839179931724) (lf 12953526455) (lf 12953526455)) (node (lf 14832803997) (lf 6272586616372495335436) (lf 14832803997) (lf 14832803997)) (lf 3285391))) (node (node (node (lf 2483200005) (lf 105557948628999) (lf 2483200005) (lf 2483200005)) (node (lf 55528894275619) (lf 8486367063997741006900) (lf 55528894275619) (lf 55528894275619)) (node (lf 55531042054213) (lf 134702523547656) (lf 55531042054213) (lf 55531042054213)) (node (lf 61030076801099) (lf 882787997316579350) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 81605370723245044590002182) (lf 1026940570868416602) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 24741897609229) (lf 8486421108292781178934) (lf 24741897609229) (lf 24741897609229)) (node (lf 14832738507) (lf 134703462809670) (lf 14832738507) (lf 14832738507)) (node (lf 136356019617974) (lf 909818391173873702) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 14295670933) (lf 7527091322972686172188) (lf 14295670933) (lf 14295670933)) (node (lf 3691421747) (lf 8855464081656258527296) (lf 3691421747) (lf 3691421747)) (node (lf 9003002018649834406036) (lf 7453250292487068925960) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3162395)) (node (node (lf 121506572230805) (lf 8043600165833586163756) (lf 121506572230805) (lf 121506572230805)) (node (lf 12819259563) (lf 1080976068272013388) (lf 12819259563) (lf 12819259563)) (node (lf 122610177917086) (lf 828753600296828940) (lf 122610177917086) (lf 122610177917086)) (lf 954848888546885643))) (node (node (node (lf 319495) (lf 112159514787912) (lf 319495) (lf 319495)) (node (lf 15369281669) (lf 8412634130898297126964) (lf 15369281669) (lf 15369281669)) (node (lf 1026937276964839556) (lf 1103478675124649996) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7584211047) (lf 7305649331493499338784) (lf 7584211047) (lf 7584211047))) (node (node (lf 1187857) (lf 131948912312327) (lf 1187857) (lf 1187857)) (node (lf 1062946280693858444) (lf 1035927976699232310) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7449731147) (lf 5534689829625983565832) (lf 7449731147) (lf 7449731147)) (node (lf 2007277) (lf 8781650074967428808752) (lf 2007277) (lf 2007277))) (node (node (lf 10805764233) (lf 918820090991411228) (lf 10805764233) (lf 10805764233)) (node (lf 29140413874196) (lf 116554675683400) (lf 29140413874196) (lf 29140413874196)) (node (lf 6510288969) (lf 7969876220142187741192) (lf 6510288969) (lf 6510288969)) (lf 3309863)) (node (node (lf 4228112407) (lf 94564443029548) (lf 4228112407) (lf 4228112407)) (node (lf 4228309023) (lf 8855464092651374805076) (lf 4228309023) (lf 4228309023)) (node (lf 15504023779) (lf 882782499758440460) (lf 15504023779) (lf 15504023779)) (lf 1116978477548142603)))) (node (node (node (node (lf 548875) (lf 864790088797028363) (lf 548875) (lf 548875)) (node (lf 53330676293649) (lf 8855419034664868462636) (lf 53330676293649) (lf 53330676293649)) (node (lf 106115288670369) (lf 1080983764853407834) (lf 106115288670369) (lf 106115288670369)) (node (lf 61029808136231) (lf 6494019607249497178132) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1269899) (lf 112159246516300) (lf 1269899) (lf 1269899)) (node (lf 8486322024707295297670) (lf 1080962874132398132) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57730333745221) (lf 1103475378200330276) (lf 57730333745221) (lf 57730333745221)) (node (lf 7584153648) (lf 999887085186564128) (lf 7584153648) (lf 7584153648))) (node (node (lf 10134659219) (lf 1080990363735162982) (lf 10134659219) (lf 10134659219)) (node (lf 16040452263) (lf 1080969471201968192) (lf 16040452263) (lf 16040452263)) (node (lf 16107815056) (lf 5903651732698609958920) (lf 16107815056) (lf 16107815056)) (node (lf 3178761) (lf 118759604682840) (lf 3178761) (lf 3178761))) (node (node (lf 972878685320429704) (lf 8855419025868775440412) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 105015642742935) (lf 126450951569480) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245066907) (lf 6493920523659648335884) (lf 122610245066907) (lf 122610245066907)) (lf 3227975))) (node (node (node (lf 1335443) (lf 1080962874132037643) (lf 1335443) (lf 1335443)) (node (lf 11208532131) (lf 819754094670823476) (lf 11208532131) (lf 11208532131)) (node (lf 14161600707) (lf 1080989262411546724) (lf 14161600707) (lf 14161600707)) (node (lf 62129454243941) (lf 828753600967917590) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 112711552835717) (lf 1035944469373550603) (lf 112711552835717) (lf 112711552835717)) (node (lf 101166882259080) (lf 954863182198407222) (lf 101166882259080) (lf 101166882259080)) (node (lf 927853687049044106) (lf 1103490772168654896) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2023603) (lf 882806693175001126) (lf 2023603) (lf 2023603))) (node (node (lf 10182981046450943836164) (lf 774704904928591900) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12953460909) (lf 981890278326222912) (lf 12953460909) (lf 12953460909)) (node (lf 48933972369429) (lf 7231862342004387381256) (lf 48933972369429) (lf 48933972369429)) (node (lf 3293455) (lf 909835983359918150) (lf 3293455) (lf 3293455))) (node (node (lf 18143888236565) (lf 6715425585324827770924) (lf 18143888236565) (lf 18143888236565)) (node (lf 16711622839) (lf 8855419052257054507084) (lf 16711622839) (lf 16711622839)) (node (lf 6510338139) (lf 7453178237092054122508) (lf 6510338139) (lf 6510338139)) (lf 3187075))) (node (node (node (lf 11074084997) (lf 981890277923356683) (lf 11074084997) (lf 11074084997)) (node (lf 10773132750418740527108) (lf 918833285130944564) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 97926090784102505085681668) (lf 1103492968507588616) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 60480320782378) (lf 1071939182069088278) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 1433745) (lf 1080983764853276683) (lf 1433745) (lf 1433745)) (node (lf 24741830492172) (lf 954863183003811894) (lf 24741830492172) (lf 24741830492172)) (node (lf 130305886871749) (lf 134706147213416) (lf 130305886871749) (lf 130305886871749)) (node (lf 991320) (lf 101166479114282) (lf 991320) (lf 991320))) (node (node (lf 117110136283269) (lf 8412535038512355262492) (lf 117110136283269) (lf 117110136283269)) (node (lf 1482931) (lf 9150620994035402981440) (lf 1482931) (lf 1482931)) (node (lf 6376071239) (lf 792708308187611144) (lf 6376071239) (lf 6376071239)) (lf 3293467)) (node (node (lf 990879889489084564) (lf 819749697295401004) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12752142506) (lf 8412697198885266473044) (lf 12752142506) (lf 12752142506)) (node (lf 6510329944) (lf 7453250294686092181516) (lf 6510329944) (lf 6510329944)) (lf 85771235885084))) (node (node (node (lf 1368199) (lf 119855827861576) (lf 1368199) (lf 1368199)) (node (lf 8412526040113556504708) (lf 9150503893848021368884) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 6912811079) (lf 134699570495500) (lf 6912811079) (lf 6912811079)) (node (lf 61030076833839) (lf 747685506053357600) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 2214731785) (lf 136348502524000) (lf 2214731785) (lf 2214731785)) (node (lf 4228259887) (lf 8486529194683838267446) (lf 4228259887) (lf 4228259887)) (node (lf 1695947) (lf 7231790284410349322248) (lf 1695947) (lf 1695947)) (node (lf 7449862207) (lf 999903583229689918) (lf 7449862207) (lf 7449862207))) (node (node (lf 14563860617) (lf 1035913683047874588) (lf 14563860617) (lf 14563860617)) (node (lf 1098979476296319124) (lf 1080980466318344264) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 66526963769429) (lf 7453376393276635529224) (lf 66526963769429) (lf 66526963769429)) (lf 3244331)) (node (node (lf 10805829783) (lf 1116987273641525292) (lf 10805829783) (lf 10805829783)) (node (lf 12953575583) (lf 9150621005030519259220) (lf 12953575583) (lf 12953575583)) (node (lf 15504007331) (lf 8781541968785162420236) (lf 15504007331) (lf 15504007331)) (lf 94562832187399)))) (node (node (node (node (lf 1106053) (lf 954862086109429812) (lf 1106053) (lf 1106053)) (node (lf 10805829789) (lf 1080958476085887020) (lf 10805829789) (lf 10805829789)) (node (lf 1153027620231119008) (lf 125351439925344) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 131407143526567) (lf 1071957876316946452) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 42334217707533) (lf 112157300195339) (lf 42334217707533) (lf 42334217707533)) (node (lf 12416589991) (lf 8855464075059188760628) (lf 12416589991) (lf 12416589991)) (node (lf 1663051) (lf 1103500666968145956) (lf 1663051) (lf 1663051)) (node (lf 17248952497) (lf 828759099465662500) (lf 17248952497) (lf 17248952497))) (node (node (lf 10403111059) (lf 131950724382826) (lf 10403111059) (lf 10403111059)) (node (lf 62126769446959) (lf 918839883542921280) (lf 62126769446959) (lf 62126769446959)) (node (lf 6107603027) (lf 7305604282303086018568) (lf 6107603027) (lf 6107603027)) (node (lf 3293449) (lf 7969885257028256448574) (lf 3293449) (lf 3293449))) (node (node (lf 85232590831888008332066826) (lf 85769021292572) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9076653869361651925142) (lf 136347495776328) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 999920078253867162) (lf 7305577262904345001996) (lf 999920078253867162) (lf 999920078253867162)) (lf 3195211))) (node (node (node (lf 1089541) (lf 100060390408199) (lf 1089541) (lf 1089541)) (node (lf 11476983971) (lf 8855256909476329340980) (lf 11476983971) (lf 11476983971)) (node (lf 8338874188302428700867) (lf 9150666050922397696102) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 62129454243913) (lf 999900282413105174) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 7527046280383705464964) (lf 1080980467862077524) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 10994736874783047434250) (lf 1035927976699035702) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1679437) (lf 134704671424600) (lf 1679437) (lf 1679437)) (node (lf 1108019663920054450) (lf 999900283486847014) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 99516339626131) (lf 7822230220953321111580) (lf 99516339626131) (lf 99516339626131)) (node (lf 132504104607917) (lf 8855419045659984740416) (lf 132504104607917) (lf 132504104607917)) (node (lf 48384216547348) (lf 7231871349203642138632) (lf 48384216547348) (lf 48384216547348)) (node (lf 3227925) (lf 8781650087062056714310) (lf 3227925) (lf 3227925))) (node (node (lf 17594132414484) (lf 8043591158634331406380) (lf 17594132414484) (lf 17594132414484)) (node (lf 136902151184565) (lf 112157300359244) (lf 136902151184565) (lf 136902151184565)) (node (lf 6510338079) (lf 7231844329804901122060) (lf 6510338079) (lf 6510338079)) (lf 774704900767711243))) (node (node (node (lf 13221601413) (lf 1035933476472012864) (lf 13221601413) (lf 13221601413)) (node (lf 15369281699) (lf 1026919677798449204) (lf 15369281699) (lf 15369281699)) (node (lf 125908377247941) (lf 1103512759717183496) (lf 125908377247941) (lf 125908377247941)) (node (lf 16175177901) (lf 7969714100451206758426) (lf 16175177901) (lf 16175177901))) (node (node (lf 1695883) (lf 1117012563684425818) (lf 1695883) (lf 1695883)) (node (lf 95119232770189) (lf 9150539923744552026166) (lf 95119232770189) (lf 95119232770189)) (node (lf 15906480325) (lf 5903588682303826657288) (lf 15906480325) (lf 15906480325)) (node (lf 1153058410315284696) (lf 972878686393663536) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10256632915856606773254) (lf 864776895194464284) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12282388643) (lf 954875276826345544) (lf 12282388643) (lf 12282388643)) (node (lf 5570617367) (lf 972878683709308936) (lf 5570617367) (lf 5570617367)) (lf 3277089)) (node (node (lf 1302559) (lf 7527136367765052981292) (lf 1302559) (lf 1302559)) (node (lf 104465551409306) (lf 9150566961834990714964) (lf 104465551409306) (lf 104465551409306)) (node (lf 1859683) (lf 7453277316283856453644) (lf 1859683) (lf 1859683)) (lf 1035913683047514123))) (node (node (node (lf 9740205138888510980100) (lf 125353386082376) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10847144907794593103878) (lf 8486457135990288580660) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 127007486173379) (lf 1103486372243030036) (lf 127007486173379) (lf 127007486173379)) (node (lf 132507192058063) (lf 792721502327144480) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10805715085) (lf 1035953265466703883) (lf 10805715085) (lf 10805715085)) (node (lf 7449468971) (lf 1035927976967716918) (lf 7449468971) (lf 7449468971)) (node (lf 13893198023) (lf 666607518621007880) (lf 13893198023) (lf 13893198023)) (node (lf 7382745150) (lf 909834889216999492) (lf 7382745150) (lf 7382745150))) (node (node (lf 14563942549) (lf 8412634117704157593628) (lf 14563942549) (lf 14563942549)) (node (lf 1499191) (lf 1035947767908483144) (lf 1499191) (lf 1499191)) (node (lf 16644776148) (lf 8781541966586139164680) (lf 16644776148) (lf 16644776148)) (lf 3211569)) (node (node (lf 12819095707) (lf 8486421102795223040044) (lf 12819095707) (lf 12819095707)) (node (lf 1581121) (lf 1026940568519573594) (lf 1581121) (lf 1581121)) (node (lf 57181383442468) (lf 972854492306014220) (lf 57181383442468) (lf 57181383442468)) (lf 94564442800139)))) (node (node (node (node (lf 1597573) (lf 1026919680147488820) (lf 1597573) (lf 1597573)) (node (lf 12953329821) (lf 9150611975841031946284) (lf 12953329821) (lf 12953329821)) (node (lf 4765294659) (lf 1080990361923141728) (lf 4765294659) (lf 4765294659)) (node (lf 131407143297191) (lf 882786897804951572) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 81000833945388945089052676) (lf 1117004866834595916) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879620745) (lf 9150620987438333214772) (lf 11879620745) (lf 11879620745)) (node (lf 58829979607107) (lf 1103500667102363686) (lf 58829979607107) (lf 58829979607107)) (node (lf 679987) (lf 999900283352629284) (lf 679987) (lf 679987))) (node (node (lf 7748434236364146507923) (lf 1117024658312331376) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11215908654132681342992) (lf 9150503900445091135552) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6107586579) (lf 6493974564656153624584) (lf 6107586579) (lf 6107586579)) (node (lf 3244301) (lf 8781650082664010203198) (lf 3244301) (lf 3244301))) (node (node (lf 10537361555) (lf 1026906484061798428) (lf 10537361555) (lf 10537361555)) (node (lf 106115288719541) (lf 8412670172889455689804) (lf 106115288719541) (lf 106115288719541)) (node (lf 14832853205) (lf 666609717644263436) (lf 14832853205) (lf 14832853205)) (lf 3318163))) (node (node (node (lf 4630585349) (lf 981884783385329718) (lf 4630585349) (lf 4630585349)) (node (lf 15235113123) (lf 7822284277342989189172) (lf 15235113123) (lf 15235113123)) (node (lf 55530505150531) (lf 1103464381204840456) (lf 55530505150531) (lf 55530505150531)) (node (lf 66527500738633) (lf 7969849206241004863510) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 647185) (lf 1117009265149542484) (lf 647185) (lf 647185)) (node (lf 783720904639398026) (lf 7822338321638029361206) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5167988748) (lf 1103500669115629636) (lf 5167988748) (lf 5167988748)) (node (lf 2007221) (lf 7305793449980110340134) (lf 2007221) (lf 2007221))) (node (node (lf 12147990677) (lf 8486313007608072929308) (lf 12147990677) (lf 12147990677)) (node (lf 16174686353) (lf 105560230592576) (lf 16174686353) (lf 16174686353)) (node (lf 121510599237829) (lf 8191102041038283653128) (lf 121510599237829) (lf 121510599237829)) (node (lf 3211543) (lf 999917871512141912) (lf 3211543) (lf 3211543))) (node (node (lf 88521223397525) (lf 9150395803058917769260) (lf 88521223397525) (lf 88521223397525)) (node (lf 1581241) (lf 1026932872340865100) (lf 1581241) (lf 1581241)) (node (lf 778319) (lf 8191075021639542636556) (lf 778319) (lf 778319)) (lf 864776894657298443))) (node (node (node (lf 7231862348606289805445) (lf 1080969471201902603) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11611185285) (lf 1116991671688036404) (lf 11611185285) (lf 11611185285)) (node (lf 1026937276964839618) (lf 1103469879031496716) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1080994217999302828) (lf 7453250302382673575962) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1433759) (lf 126452897726560) (lf 1433759) (lf 1433759)) (node (lf 792728653582860428) (lf 981884781439172662) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8707854107422429315212) (lf 7231754255613330292744) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1153058410180837560) (lf 7969885249331675054128) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 819742003734659206) (lf 8412580074508629049372) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1482805) (lf 1035940071326974024) (lf 1482805) (lf 1482805)) (node (lf 1777753) (lf 7231979435594699227144) (lf 1777753) (lf 1777753)) (lf 3162407)) (node (node (lf 6375612447) (lf 8855301941074556616748) (lf 6375612447) (lf 6375612447)) (node (lf 4362592311) (lf 1080980466318442580) (lf 4362592311) (lf 4362592311)) (node (lf 6913024067) (lf 1071957875780075532) (lf 6913024067) (lf 6913024067)) (lf 1080949681536499740))) (node (node (node (lf 1122437) (lf 126453166161992) (lf 1122437) (lf 1122437)) (node (lf 11745419427) (lf 981883681256456244) (lf 11745419427) (lf 11745419427)) (node (lf 126457663250566) (lf 1103503964429336596) (lf 126457663250566) (lf 126457663250566)) (node (lf 1080995317645164718) (lf 101165808025632) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1187977) (lf 1080989264223535204) (lf 1187977) (lf 1187977)) (node (lf 11879702699) (lf 9150666024534118629430) (lf 11879702699) (lf 11879702699)) (node (lf 16040714439) (lf 6272568599774962565128) (lf 16040714439) (lf 16040714439)) (node (lf 141303889133760) (lf 1071964475802632260) (lf 141303889133760) (lf 141303889133760))) (node (node (lf 12416458889) (lf 954848889352650780) (lf 12416458889) (lf 12416458889)) (node (lf 101717107957927) (lf 126450683084872) (lf 101717107957927) (lf 101717107957927)) (node (lf 51683154083914) (lf 999873891047030792) (lf 51683154083914) (lf 51683154083914)) (lf 3350935)) (node (node (lf 14966841503) (lf 954857685445673004) (lf 14966841503) (lf 14966841503)) (node (lf 35738289045536) (lf 1117012562409160794) (lf 35738289045536) (lf 35738289045536)) (node (lf 1099008066820260004) (lf 7305604288900155785236) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 94565113888779))))))
set_option maxRecDepth 524288 in
private def p34699 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b7a7b0c0711ec13d9607f8f64a10f040c7b640b9811a02e205bc08d016d17fe35d85fe86e31afc1b843738d7e0dca7a9c06f1ea512be04984ae8967024c259428f80de0a3a15fc091057d151e35e854682bf01b40af40b5811a02d2059c08d016517f635d85fc8c0b1aec30246018d761802301c6bb0c05153635e854c8a931af42a445458d7a15122a5c6bd0a950dbe35f836e86eb1afc1ba436d8d7e0db236cc6b90db11b7635c86dc8db71ae436d4f51811e3d420d5c08f035511f6038847c88ff01c423f50858d821b5a7c0c6bf1f013df62168f7c9e9f01bc7a750838622404a840c6590dd940de2f4843680eb40dc03a507f810e042c0d781948b6b16d4378500781e2401a818c65d05c11dde17780f307f20c7a3a6c08903c61d340ca476d8eee1db23bec1e300ce0de4818448180e212023a6c74d056d1dc60f985c88e9b1dc43a647678f3e1df23a7c74f0ecd41f637284148f3b1dfc3ce47478f5e1d1a815c01520561d9a83dc10902ad41e6018801b08c941de0ad811e8e5b0c2c341457d8afa1a8213bc06704ed031e39680c6a0eb0ccc2855073820a13c407250718a3a3d62837c1051fad1d7e3af80a0a0db0cac07247398f4e1ce2835c3f9042141a61bc8feea0cf1e2c387506589ea1a02831c06300e94186387807ca097108c825505f820a03927f8cff1018d3f361798fcca0bb041482d5029860a40a23cbc7b10f2d416e04882ff01c912c604984b086730ce407244b5812612d282cc06f060203927efc3791fbd415e32386a0a0ab00e405050538e261dba828c0f109c64122827c0f109d21834824504d8a0a0392398c731018d412e32484a2a0931234383c0630e0d1c9e39380c69f9f3f3c13b4ffb86f23fea822c0632089411e389877880fb018c03e5045807a01d2821c0ef05da3f7a820c0631fd501e60318078a07f0fe41914ffb85f23f7e0318ffb0f3e1d9c13a8011000a3f7a7fdc0630e2e1d147fd4ff19fe209ea7f1c015018e3f8c381503d81c6143a81cc1e3010e40e23c2c7ad0f0940ee11882e28f271dfc3c9503987d206543be874f8f3e1d3a3afc75f018d1ca639480c6a06f4034108503580c603a404e807720671c4c38f5031821a055a817c51d205b16b42c042b381120aca3b8c7a70ee1401604680f905b640123b9c773002a40ae3cf870aa0531a4c34050278cc218b2812c6610c491cbe39780c6a0470e9c20a5021875a0e5280fc3df07f540762d986f4a0370efc20a4079892600fc03c50198c621b3280bc6671f8d1cd639a87b10e21405628b86a0a02713d4072501186260ab2386c0f50e191dae3d7876aa01f08ac307827c8ec71eb43b1500d8eaa1c4e3d68712a01706bc108500780ce401a7f9cb4b0cce3fca804c76d0eee0c82803c03b00e91c763d8871c8eeb1dd4190500580aa02ca7fec7b10ed93fc67f887629fdb019c7fe478f83b206c4063809f0ebf1c9c3d7871a8e1b023402680b28e031d7c3b387010e1a1c3c3c88fec8e571cac0634707818e1c9c39587010e0e1c3c3c78fed9fda01e2801c0c708ea1cac800c7ad0f1d3ffe3b3879f0f213ff611582769ff701d400181569ff31c743bbc7b10eed3fde0498ff589de03927f7cfef018d1d063d687409fe72d443368b4c9fe31eb43954fef8e5a3e0c0ab477b8e1a1dea7f6c00708e91cf63d7873c9fd701d47e5c0c71f961c3a7f4c7a70e993f6e7ed875e9fcf07840ab4fe58f5e1d7a3a4c7b10e911e2e3d7878a9fc71ec43944fe18ea2084a3a1c7430f4e1d927efc15700ea3f7639e8fdb8f5e1c3a7ecc7b10e693f5e27980e49ef7024c7bd4fd58e1a1d9a7e9c5db0c953f4626581d09f9f1d9c063870d0e5d3f3611582748eeb031c3ba8fcb8f5e1c9a7e4c2651f0d3f1e1ec86f2847715cc32086ca847308e411d86b69f3316a47cc4fc58c721b2a7ddc6bf1f753f0e2b486ce9f83040c1124fbf8a2a14da7dec46f0ab53eee1a6836e9f731ae437c86d88daf1ae437c86d69f6f1ae41d886dc9f6b08d401a4fb387b23ec62d586f49f5f04fc7d54fad81c617227d5c6b9069e0ef41b74fa9843a05040e74fa7841a0ff27d2c3b91f471af41a7814706dd3e862d086ec9f3f1ae41e086da9f3b1ae436b4f9b87a20f4c1ad82be86830d0419680e49f33088405381d08a230c1c15f45078a0e03442884f978d7617f437585449f2b0f7c1bd4f938ac63e4628a85349f1f006c01884609f1b08cc11883d49f170f441ea809104620c2415f4f89812613dc21684b49f0f1afc1d9836c9f0b0c843af87af0ee911e603884789f071e9c3a14f81869e0db27bfc0d701ba00d211ac233046a1ada7bec07109ee11e27bdc4f909693de628080e49eef07cc2e146df8df61b7a7bac6c10db93dce0188429085605441b586b69ee3032c06c82249edf1ae436f4f6d89e6143a7b5c0df04493da608083429ecf13cc28780cd0b8d171635f82650c0912b60498427095911ee2788071084a11ea2e0c5c501c217027b2c4f10a1d3d8e27985c6895b131427784ac9ec313c423c4f5f84da096c01a4f5d8cba1a9c7adc5a90dd93d6624d857e9eaf126c3274f55893616127a9c61f1e9d3d4608e81aa9e3f148c29280349d7b3c7c78c860f1d793d3e11b8307051d3d362d68f4b8a3a15fa7a4c5690ad62c1a7a3c5690ad62aca7a2cb430ace2c427a1c3190595) (ReplayFast.packedGroup 6 0x12f44128f93115d3a9637c86ec9be315b429d4825a29e244c22b88f71bca20940a687d71be21bec88f88e09be3453c48983bb1edd37960428089120f092c16748958d3a17e225ec8950872022c04284c088cf45c425e89071bca457432e845f88be007c2334de5920e21f48b888af2262453c48986b91bca1bb437c84c50a0d3796483887d22e222bc470856d2262453c48986b91be21bb437c8506920f21f48b888af11c212f42b69131011602244838447088623dc44a915d1d4a3b4c6f290e69d4b21f48b888af226223842b68907088e23dc8ae8443112a453c48986b9010a132c37684ef0df61be442c850f020607546de820d0fad379616b8604920f21f48b888af11c212f42b69131229e244c35c808b010a02247948de51da20b6437686f909a7132c28344bd90fa45c445788e10ada44c48a789130d72022c04287fd120e23dc2238ea51e52379425e86ed0df61be442c890d063218f434744bd8116021426984bd11293a968be890711ee21f48b888af11c21ff42b6914f12263a94125882507760dd2752c08b010a3714752805709a2119a483c87d22e222bc470856d22ba45d4483917922fa17f2483c08b0112175c3288906a2fb21f48b888af11c215b402e917d098a37c6045808509b237c28bec87d22e222bc470856d0116021423084271be245ee07d80b6a2f3022c0428dc51d4a181402b84d122ef109c2305175a29e244c0458089048645cc483864f0df2199448651739f3a1aac2ff5131810e022c042910b119616848988894a2e3021c045916d1196160c470516f8b5e17428b6c59f0a42151a8b5c34f07a9161e2dd8586a2d314842a55167810a02248945137816244da8b2c5a10162458e0d181d2a2c3115c2a5515f8dfa0cf434c515d8cb2446c44a515b8ade1b3a8acc26506e9455e1a3915587be0df28a9c6b10bfe17f402e842908c1454622b8602a29f3f0c470514d8c761b328a5c5650a6d4526332864ea28f0f641e851458b4645028a1c4390a8945060d18596a27f17ac01a45838b5e160a899c0870116144c2909132a27b1bf419e841aa2771bf437651398bd617a401a513783aa080c2ea51358a42165219cc329067144ce2c288caa263110c25e512f8abe1b3a896c55f225705042a3512986320b32893c12b037544962b286cea2470f641fe51218c761b2a88fd11310b1447611882bea237022c04284bea233022c044910ca22f0ecc1ba511584061062889c087010a444610681b8a21f080c20b510d8bb61942885c5170b094426033879120023f54883c72b001a09da882c08b09ce1c9a881c5a91f32039404681d0a20316842cd50ff80ae02d287ec71d0f1943ee211848d20cd43e60f981031fad1eae020806501d643dc3d5873d0e3543de0da809c87d30bbc1fc83e8a1eb00fc078849300ed43ce17783f921e31cbc3b383e8a1df00fc243906788ea419c03b50ed809a02d2875c69321d313d433f50e78cba137a2c7c58f1ea1439606880cf0d01438e36f8224a1c31adc11a80350bd209ba86fc3f903ba01d286ec3ad02bd436e0f3837902ad40261618229201143662bc85c28c3713cc2e446158c2a186c35b50d78b4e1bb23bec303068510c6218842f0d6d1d0e1bc877d0e8609d286ad05108c1426620886ec85bb0b7484c50d38b5a084a868c6ab0db1433e1a6836ca19b40cc04f50cb896e027a864c6970d2a1bb2852c0e92149431e0718508a18b15e40cc50c38b4a1bb2860c37707e942fe1fa835507a942f61f780e4a1770c0c0ff906ea17307fc7bc50b7821e057a841c1fb00da420a85ac213013e1c743a950b3a0a21192858c2ed0c161a1c33a4f7986223de2857c4fd08fd42b639b871ea157109427e8478a0ab1c4c39b905500ed42a6278909ea14f16942a350a58072418a851c4f10a1142863879006a13f109423c4f8585da182c3438f8504ed3f863938fe0a13b14cc097509b846a09ba84cc4dd016d425e188909589fe0392804c2eb20120ad2849c73d1fcd424608681d9211f1c6c3a38194a11b0274845c71f21131c4c831507b81f6136405b5073884a1192829d05320c541562b1812ea0a310ac21486b69fbb418c7ee8fe6a09f0c441fa504b868e0d8a3adc6f91edd093e127875b0edd410e0818508a07f145c1cdc4430a690e4e1c986af07353ffe7ff84748ebf02143af4fcf80ce3f3a7f8c0671fe11e3e075878e9ee7016c7b9503581164142807c2ed209d1c0603487008e9b0bd43a64f4985de40fa7a2c08b20951ec6034900e8f5f021481a47ad9e923d123d5c1db20f51ea603890728f4f076c82147a5810a415203dc06300f501de0318076832b021c0ca427580ce09d2050c0850141028e04280a2856b022415a4197810e065a0ccc087033111d60348474813b021404e427980ce09e213ec06704f909ee033827a82af01940ab44a18116128204fc085013d0ade04482b68947022c25147058f5a1c123d1c7ad0f451d6e3d6875a8e6f1eb439b47278f5e1c9a3cac7af0f291dfe3bf87aa8f131dfc3c4479f8f3e1ea23c1c79f0f491d763cf875c8eaf1e9c3ab47038f621c0a3acc7b10f051c2e3d88758802b1c2c00a47098e120052382c70500291c0e381801480eb03bc03180749f9b019c7e64fe7821a01947f34fa98b4e3ea283fc1d920fd144604885109eeb1ae47ba46df8d72)) (q (ReplayFast.packedGroup 6 0x123479f4e2781ba03642e48e368c57360441c88ef00e201ac3158e27114e15c49358d711e463cc62498f329c4f3cc446f8e270c5601c40be92749e63237c713807100d605f46a94e278c56037406c80cb00e2388c79885090b4a49b42a2462b9b0220e44778e27114e15c42bb862a9c4f360446f883911de33d4038854108ae236c31f8f331c47360441c856b11dd33d606e80cb0a11237e67a807111be388a67accf5091a237c71352858362422a67ac06b11be33d2488c60d11ea24426c0c5670b9d35b66c084851ad94a0e2f385fe91eb18e431f88f4a503083c7e7478f810e1e3a93fd1050e1d49f63cb87609e7f122c46f8f3e8c57037406c80710b923cc2313c62b0d56189a93dc0391fd549e60389279092a122c78352799e06123478752778aee150493ad2750926121c78352759dea123477e5273a1920ab2856c5410aed422e01c908b013d39560da90ac9b5b36b472a81b31b7136b60da81af1b5949c634f855aa2c316948b0526f8b22171a936c5210b85491e1139246a4d720e42bb5269804e005c32a865308c5498e06e802724c5499e21184a09a1f03640118f5b035533ae28b8534900f201c419824b120133a666a8ceb19a206c46744cd599aa335c0d98d0e99ab06d40d78cd4a4cb092c2fd50ad813e42b409752638caa12ba833c013000a419a930c34723fd497e32985fca4bb0f6480e525b866e106a92cc2030ba1495e36183ab23e5493632d86eca1df1b0c1d2924c9f43107c8774e3780e201b40358d7b1a16154c6b94839878a20e446f8e369ddf199c3784e3780da01c47868f050aa638da46fc0dd01b2172242bc0dd019614247d0884981ba032c28786550a1120e61e285750abe495c92d88491072210a424d25b24ae036406e85c901b6496446f83f51dde215c23783df1091215e1ef8856a4b7037406d807100de1b0436c862b0df21a0246fc0d901ba172492c855f23e61b0492d846f0b9e237a92dc55f0b9e21d292cc0711e09495e037806d0d8649561aa8398a4a70f7c37a52518b46068c0e7524f8b461bb2926c06f00da0d341cc483990723ef441e524b80e201bc924c5e70c513ef628a8fbc87d307741f4524785da3f3a380c70104ed49161aa83d0a487089c920c2fb04ed48fe00f8027005a00cc78f8548a47b13fc240523b81a2033c3415239821606cc0cb52378af6066291ac4350d6d09f6179827ca4670c0416a9231846e0afa917c11b02bd48b627d8435095d48ae04d81bca4531a741b35227888e48962ed85f4a447111431f85f4a44307c48cc521fa42a1a6c32545318d3614c42fc521d8dd607440e78053016d486e2f385fca43317642fa51778bfe17f402e9176a42f0d4c09d8372a42b16bc2bf52138cba02c4171521187be0ff2907c3130d15483669a8eaf090e3ac2905cea71d66192475d52098d8247ca903c12106cd481604680910cb609a417246db8df615d436d52038ae61b3a900cecf1bba0b1476c51ff8bba1a828fec2c91b9947ee36086d8a3f316ec2d988c4a3ef108c7f151f5877e47ce37d86d8a3e317242ce51ef824245728f6c1210a7147ae2248534a3d3194c37651e789363d328f2c6610de537ee7018dfb036236428f1c26105bd47860468091066e47428efc34706c9477609081d2a3b7176c2fb51d98936192a8ebc093011e167c8e951d582420d928e9c5210b35474632b82e2a1f7138c87d51cf8a2e16bc7ac51cd853e106a8e5c6bf0dd9472601c807720661e928e3c21f082d471628b85369b7b06cc6de51c380ae02da8e0c66d0de546fe11e823f0d6d46f62e480cd0a1946ee082850ca373022c2728726a36f0be40f5872aa36b03b40798cd6a36703e416a80b6a36304048d7c1f101c946b60f980e4a35713fc23f51a98c7e18ec5c84b8b8c6a18e43188b8a9e8318e47a08ec90c1e3cca8d3c5170b0146962ed85f8a34701748594e13a332039404783d49c230c641fd4e0f9c22384c3248e0ea34315ec250519f8c3e0a3a8cecfe90e42027a8cdc1e1021a0652865c0e900723f0428481ad21954276024909ca333024418480e48e6b1244299873500ed465e084810d1b091cd639a812ea32b1c0c3885193858a08ac159519180ba00d28c7c229058e0aca8c6c5ed23171b1435b476d85d60c7c3b682b2a31313ac30484749ff33fe4190518783ea045c0af51858136130a8c1c64d23030f648bfc2b1079d45f61e490bea2f303e405b517587d60d541e751718b5202c40ea510f87b2443a8aec5150ac214da8a7c5d90bed44ce197841aa2630f0436f511f827e0dba794c25d06d93b4e37d86ec91c31994379446788ce157c25e88e09da31abc6f8c3bd06dd244e21c8534921b1ac42fe48f787b2105a465c0870116160a457c4390a7521f618483f490b314842a2446791c2119c457887d0ffb15b425ec5b30b9d119e23386e50979119e43e8087011623842339131115e167c2c188ca897b12f43fe4467897a119c3fe88ae88cf2384233812110fa453c48986b91be2111c376915d11ed20962238f928ffb44cc2a247d78a2a158c29b44bd897a3b4445784670a8620943fe865d229e244c35c86ed11c212f476888af08ae23dc41287fd087221f48a789130df61be442c890d0c7a19742fd824322261a3c3eb831301620b9a768c43908ce048443e8df111c1209643e84670872) (ReplayFast.packedGroup 6 0xec06e80cb24d2142428784b709aa13646ed80e920c61c4438e809f035a44ec7b8440f887635c4038840f1b7238dc6dc843b0a7e35c43b5807101ba032c3e485088ed7372408480dd01b2032c038806f1baa1dac24a8ec5200e1c3c388873d0e3a436c78d840521951dae06e80d9019601c40378ec30ed6401c20287110e3a432a6f1c4c5095a45b42304dd59bda12546f54dc980e201b47644db9830610ea6d1c2c901391dae078807100de01b47248ec31e2e0bb4936440f8ed603740658509081e4a3c06c80cb0b5208923e4c4d91e451dae0388e271b911b562498cbc887735c429f80710daa39e43b58e75087633d40388da31d1910ee038806d1c5604240378e6d0076018401380171b72021407487c91baa1c7c04f84b7053a399c82282270e221c0c7ec843b025e3a1c29684609bab01c46dc80e91bd11f260388db901d201b4715806f1cda00ec6d687c91d06079c7fd47c980e20f2c73887c9058e0a7473347c980de01c4736822b05e603a482982b28ed714fc038806d0daa38ac084806f1cda35c480382ed0e1e1dac39e90db1d061f246ea8db91b5a0f2c8c98e709bab14fc6b886d500e21f240d6806d1c5604240378e6d200e1c3c39e90db0e2e1dec17680f10196005c05982c107fa0c7a6d1c49309b23a1a3e4c07100da38ac084806f1cda401c3888fd90e3a03c401d812f0a5a1f2474384931d191f260388027002e118425b84d9013e36e236ac6d503b635c429f806d00e203bc01d80dd0196142425b8e4b0926390c83184d90e22368c38e8f2c8dab35c429f80ef0076037406c80cb00e2008c28488490a1e12dc36a87c91c6237542d485a109aa06ac6d68de3092637bc38f8f2d1bd937be0778de9807642226f1c07100da378c7218e6321223cb26eac4b701de00ec03880610dda43243488ebf0926418c38787110e3a3cb46ea8def1bc60bb426291051bd13afe01d8ded1dc23cb481990069c630484038806d0d761ba47138c83197a31b40ea8109036a395422387d08f930374065850f1092142403884d90996136c3e48dc98d7a1ae465e849110af15dc66147c981de00ec03880610dda43243488f2705f61f242498f2124fe418a3e4c2fb01de01c40308f2f1dc2441485046d581ba032c2848d7100e214fc0378eb10daa372426c8ebf09263b1236ac06d00e201bc7188109193a03740658509096e2124077803b036a3cb472a871f0e4214b482a87571d86084c2bb88390daa16b437688570b521f22793cf2709263ce23aad0890ea93cb60da8f2c9e77022411587029e630104796c0eb013d3c9602081b3025d399639b874a9c4b06d485a4e2380d601b40c44e1f808237de0758e549ae337dc6b84e198d62152a6fbc0dd01b201c40358d758b9216cc6b94d718a7e01ac0388d53024235c446d8d750c7e49e26b8c84901ba032c284807100d601b468285431ae20f142bb8cf18b4a115c677c90d0a95150e2a88e228a7f37dc29f807100d6150c7998d528a8737dc2a1807100d633bc0be8cf099df14fc6fb8cef0a8533de68184851a1933be67b806b090a05f46774cf780d605f467b47a786f21e9a6fbce190926387c7328df700e23892732c53f1cc93b9616480a09c3301c429f8e1f1dea150c0be8e189dbf194c90d4e6580e249d270fc53f00e249d42a1853f090e12340be8e1e9c8b060c0ea4e21844e09d26fbc17d0a85234e3338610918f199c315c3df0de514fe29f85430c5616ac06e80cb0a1213542628df70a7a165446385bb1181231e2a1862b0b5614fc06e80cb0a1213146fb84d50a7a16542ba84570abe16bc46388d31c2b18fc3684df7878a15da29fce2701ba032c037806b0a7e33ce939850e8a7f150c01380170a7e1354230454381ba032c6fb8cf30a86385426a85089c2b01c40358d0f9a1e354c2488ef49a1f122c2418d508a8733cc6fb807100d638546ab8f030a86121c77c4cf39bee0374065806d00d6142426a85a50b52343c679927703120f0c7b84cf380e201ac6798e21090e386a687cdf70dd6037406585090dca1ba442b8d0f09b616a42d284d5096e18ac036806b0046005c0ba8151077a49dc73285591a12121c7224e8b841a1752732c07100d635c47458deb1cca03bc9424ec99c9212547254e379dbe12547704df79e4a18ac71b8f3125160374065850900de01b40308f2d091a3cac7728ec91c9a131426c80f105da07a479d92931bed3cb694580dd01961424038806f00da018476f8e491d863c8c07881e905da131426c8f2d1bd64a4e8dc803925231c3c831528b8ace15ac93cc3c511dd3cc693c8f258c5601c40358f251ae201b49454f258c563cc4038806d00d63c926b1c489091e358a71bce370dc24a3e06e80cb2192143a945c5591a113cc62a7862a9e4b15446824f239e623c8c24a8f249e6312447984e3780e24a2c7138e37251b3cac661849119793cae243848d09163caa945c8490dd94a261158fcea50f092c1b44fed85e63fb2934c0dd0196135c934850aa4ef15ac2b188baa4db079c7ef50ad85921dd279fcd75090635aa6bec6570dd9359e6b88d67090a35f271bc07100d6314462684831895389e01380170d7a1aec2324543804e005c26a854308c1237e0d192448c57237c3158e271c6e20e403590ad02fa3cce6ad84851aa138de41c807102fa49da713c62b1c4e))) (q (q (ReplayFast.packedGroup 6 0x30b266dc6670cca2e3a66cca5716d204ac4b64cd78c5e18f431d8b9297172e345c58b868fab00e43ea4cd580d603d47bc4c8181ea43b2488c9251256112449348f58a42165a453c6b720a221262f780348a2308dc28847d581d242323dac4f924dd0ef637c83bd0db11dae0fd83f48cfb08bc147467b8cf6038c33e453f8aca15a4453440f868e1a82139c60f24810286036840f04e6028429f848b091a393229fc06d00d634242448d0c814301b403582730142103c29f876b030633ea3b5c48d00da060c716453f84e6103c29f8121040623d4243848d0f6a33d43b58911190201b406e80cb00e201bc424850f0dda1a446d28e331c9e189c0da860f0fa9320603684d51c8d1dae243848d00da1dac72348f581ba032c284853f04e601b403588f519a606d4101840f0242037406589111092143c64084d519ed3206035806d00de33f461f80710dda1a4468686270c1a1f52488c5a903a923d6139840f00d601b43b58cf68f9306d46d147b580da389c64045438b4a152a236c0411c4911ae3b0827684e7103c29f80a10a8635c43da846b030623d4013801708ca15d4139846d08c612dc06e80d900d601843b58ce10f92335a236c06f00d61dac66c4273802e009c23184b708ca14b4084806f00d601041398df71a3509ce04a8017004e118c25b80dd01b2032c035806104e6349c28784e3084633544888d1f236a11b40f485c91a512446038806f00d61a4c69586271221335617682fb1a3e1a4c69648f591ea389c21c818319ea12dc26a8457251e01042af810900de01ac66a8d1b1a7603ac6e44cd5812a01ac03082731a3e349c8da82ed09c6108c23681e924d511b6030827300820254042810900d63fbc23683790e3a3cec691809f1a3a0f2c66a4273808202140ed80eb04e63cb247ac18301ba0364037806b00c21dac67a8ce119ae336425b87c98116138c21181db0f92336c07982ed08da15643cb8ce321b212823e4ccf509aa389c947446b8f921ed2139c71d08da03142358272900f16440d547c9898a33d23dacd710a8602840c1853f081e0374065806f00d601843da88070f9235ec0ed8509096e132c47a8d371a96337c17680f3036a3cc438e846c91eb03740658509099612dc0ed806b00c2107c024848511ea031405f846d0e3a3cb467248f581ba032c28484cb00d6339406e80cb0a1212dc037806b00c209cc6a047c9881e150c6b888070f6a02840c1853f021201bc03580610f9223d42718d191a6e34946a58d5f05da076c07990689a3301ac2428d2b090a01ac6a7848500de01ac6a080f303b60424035806105da3fbc1bc8d6091eb01ac47a47c9881e150c6b888070f6a02840c1853f021201bc03580610f92349c69d8d651a9a076c20f804901e60bb423687491e76351c1e58d19035e466a3e4c40f0142150c6b888070f6a060c06e80cb1ad6142442484df0b4a1f242bb85429ad7138c06e80cb00d6142442484db1ad635e40ed8d7f1ada03cc6a74d7f80de01ac6a782ed1a8135e60358d2a9adb03740658509096e108c27180d900d6018423685590f2e12842bc85c31afd35ae06d80d900de01ac2428db11a6e34946a586ed0c1a076c07982ed080e43047f84d318d7a34be35c8576900f201c045806b19ea132c47acd65090a35e2403c08500d6337c2428ce488db11b439447b59ae20284207853f00d637043498d6d00de01c43138695078a01ac084806f00c20ccc14e83b90c0a201c6a08d6b1a62183c20f8049044e1ed48159242900f01ac24288f5100e34ba6e0c0dd1b73032c2874db38cba1bb26d8cc55090a312a6bdc06b1a4a12146954d718a8602840c1840f090e12346bd8d710ed63a226b8cd7b081e12342a180a1030601bc7378d7b081e14fc01d8543014204246d8848d030601846e080e91ae20a747344db19af6150c0508183081e14fc6d880e901e236ca6d8ccf5096e060c06e80cb1b7236c4342850e9b73123473b4db1891a401c17687170ef60c846e08109200e1c3c39e90db0e221c74246803b013e0b140d98e5b1d0a0f2c7394d7b881e1234243853f01ba032c6bd8509096e135426d8dca9af7103c24684870a7e037406580611b6235ec424850f1b721dac6ea869719821bb26eac76b1db9372e0778de7036a422a6dcc0dd0196142425b8061091a03642ac846b08da09cc2e48df89b63103c24684870a7e150c077803b0abe042406e80cb00de142425b8db11b7213146e58ec71b933cb472a84e308461c6c3ca8ceb094136e60378ec09b630374065850900de13647604d7b83b603bc80382ed0e1e1c4c7f2846f08da441a6b8c085044e411423591948da306d40d78db08a87103c2ac840f0da235c42a1848b0a7e0484036806b24b206226b8c8ef0f93156441c46d1881e150c245848d0da1150e2a1806b01b203743e485c91af51f262ac840e814301ac050840f1e6601ac050806f188e03740658cf509aa33ca139c041010a04240ed8f2d01d61c7c38d87410e0a1c9c13981568ed70374065875c8143103c06e80cb00e2123405080e924ea37743aec4d90a1110ee3ae8250814314fc01d9063081e123429f803b01ba036c065807100de01b403080250e221c7493a8eb91c72042428484b7098a13647858ddd0846028479d82c1057e3b3a207c0711ae2103c93a8d710a7e01c42078cb50876) (ReplayFast.packedGroup 6 0x125c7968f31221a398c5ec8583179d398e731910b17ed398e7318e8b1e553cc615884971e623cce8868b249e6344348858b309e5b131c7524f279e5a0b9c0c9883d04c212d4018801f02a2109c24b84c71d4a3c9c5e9858317b93c9e70e8f2722162fea793ce571d163c9a70ec961167e2d145948b35161a04ac2d784471c393cb625a8193084e10d415884971e5a17f4797d10d15023d345444ea58d723a92796c49714f2442c5414f2ba216262a793d10b13193c962c18b349e47145c816483d8572024c37e83370a0612d40138031107a131c89d86a90a0a42f41e8483d879606ac0f68418802f20f400b4cf58ade14ea459ccf5031d22b635c8ed2907b02c42d084a70952024c0d182bb22ca07442cb8121022a080c0b085130d5a1ac435a8f5d07a20f640f8840d1e4601bc03881750732413c3168f25102e22cc41e926111593c967928e8505ce0c4c1ff915d10a13c968ae881a9e4700d46f3806180b20b9a00bc01700c13c8653c914914f53c6e23786109dcb19943784edd8b661742762c95f18f22cea5f3c2310c05268666d8b9491d3158429a48b7846217fa030c5a10b2e14a435a86b10d5a1a9c1e886ed00c22f9a3efc12b22951f4629b8563172d018615d82b9094e0ac476e8e391dba0f642548093092e018477287d11d9200d48a488b680c33b7425384a90126125c03089a11d92054401a806f00e218b48a487df11d126868868e8322ba04ac8a489a080c30f647628035015e49744cb8061025603941f991df15d13c2e5ee89851f4e2ca2770c12b23bd3b7637c809309520f6424b8edd006a3b24770910d1e1640745ec4f0ba03a449460d4ee19dc23b9680e8bdc9dc340748928c249dbb0f64050901d10e93b1680e88e297cf16842cb86b507a20aec29486b105623b1425483d9092e44345f38ec9203a2a22764c45b1d8f09ac3014be781262f9c01a4ec587b240745464ec381422202760c12b0ca23afe34e83649d1b1a6c29a4e89935a04ac5fa4e498cce1bca454c1ed01c9005e2658017094e12a40498e4911523a1e05088749c93129c1588093092e392446d8e290a0a3a0c030cbdd132e04ac0308e8584860da2741d10d2292306273bd14d1845392615884971c9139d6886865117b2264c34e8e7291b7238c88688da9ce704ac1b24e718cc21a6270dc63918290e764cb8c17170204ac22385631c35005e265839d002d39be2eb86509cdb2694734c5b31ddd399e09583689c9f393c29b4be781422042454c2bb035238a401a810504d60b9a1cec39d098a14fe1308604873b0aec0d484a709520ac40498497073a22a429f47d1a21a45245f3439d857606a425384a901261f4428780cb0739398e2b6856f1719396e2b6856f221a2e3272bc56d0ade2e5a42ac56f22411f4625382b10126125c37e85051c5215843e88e8b10a9395613085fe9c9f1a6c3284e4d865e104a3edc26105cd1f463e8910d0fb521ae050886a915322cc88688a89c9718f49134e338256216e10681b690ab2154886885a9c070c2c34c4c7982564572634c12b041a380a631c12b041a382262dc32f2035312608881508f7704ac29d47af83da089200bc4cb0b42129c25482b101260b040d483cd07960aec37680170a7f38a41cec035020a097c173406186620b9a00bc6bb0d461ae424b84b7002e01b40378151073a1314719853f00e201bc03580610f76312409580a10f5d312663f8c7718f231cc63d8c3d03d6011417c84e901d21d7a3ddc06f00da31a462c8c5b18c604ac1bc87ba8a7f22ec29f86ce8f5f01bc036806b0f5e1eec6248c4306f230fa724ca89221a2a32714c2b9034e0392485ca75221a29e23efc7df121604ac33685b31c51391e29b8e438d3e0d9271cc30b0d0138de2b6856f14bd38ce40f910d104d38c65519149154138b628a91fe8f9303cc3e4446d81d611b2715c067236d389e07782129c4b13cc8de474385f21d0a66ac08d19a937e60858f248087010c7724df780ce3cea6f7cf2b1e4537b6332921e9bd7079491b4de98c6246a26f3c3032361379602090f68b0f14742c34dd581e63d226e5c4e31e891ec617b87b08f5f00e43d74d4b8b46352a44bc59f112d1ed60fc87b4900f07e44034dc980823cb26dec6fd24b51b6e1e186da9b6318bc8a74da5861e467a6d1c1ff209d35fe0f98fc09af70ecc8ac42dd81f60b723d2c0e90f4935e61a783ce8b1f07e42c74d27816a015c6934d719a4a358405b4d6d80aa09ba6b5c4270a95359625884af086645026b0c01d003e357e15f80e3095d353e30787009a9b1a6c2c24d4b834616626a0c4ef095d34b63758d2b834634a62cb86b507a9349e00f805322d212ca692c0cf01a20afc01984ae9a47140418580e49a3f0afc17f82a891fb177432848218282152a3ffc7ff104123ee22484c08fff446c3ff489982420da244bc1a311e91ffe04580890ffe194c32c8893912e452444c47ff8ffe224c32a88fd11f620a6045808922911ffe6f287ff0cba20a268ec355072920be1e28f6e8fff44643ff4829a232225a410cd1d105e194c4149119104134760458089229220a268dc6c11a330f1436c4d0d8d8247d267ec6b30c5133ee078870099ef0d3c1e84cf5a16e0642672c2c30eed1c06833870084fb08ac13e4ce388924692368c6d11b7a395a670c5bb20e1337e31e86370c82)) (q (ReplayFast.packedGroup 6 0x24c2a2854708b249ce2138135006917ee15d8061004e024c9398f1f0bf53a3e33288db8b761bc22fdc5fb11b63a3c2d286bd0dfe1bb293ad2770d9545062d284c50a893a3e2fd806124e60aec01382b122823a3c0f682250356034401884b49d1f169475292730326009c04984971d1e443493c8111006a109c93a8544a4f3125c88681930b4a151c93ac55f24ea161c5fb52758d9e160c60351418576169404984570a960444792d14100693a3e2d28ea50326125c7928e8f1e9a300a792c58717f53a3e7929275041a49e42c18b790c7e16cc74752798b06304293ac583131949ce00d801f1c9b06ac07084b48bf7236c0c985a500c20ac424b883d24e603840d581110a96115c26885fb1a9a30122fdc0e1035604442a584390d7a0f2c726909905ce49d4121927924ee17ea726c3bf1c9949e66018f4d182d49d693a8c22a4ef18ec31e8b96a4eb3d346075273896a00c40d580cd0a1d236e2d2806124d612d407088db035549b631e85faa4d7109c87b40618b4a14840308596a43f14842d284c521ed236e08888778aea151a030c4a709520ac4049849700c2148446d85a510ee115c2a2855f0d9e466e050888690ef3b0c88680a110ed236e2d2883911b644de22b90f78aea151246dc5b311b538a6090885a80c306a415d85210b4a38a401a80a908b2152c08280609e5f038c25a4bcf98223d34612439da3362a8200bc39d002e2f3c87b91371e5e02c42d482b1092e3014328869d1a9a064c90f526987b20dea8dac34706cd44de89b91b524d243dc5f25269a29a2fc28dad0f7226e125c8da8f491cef39dc60b51b5a26e300c8a68c0ea1ef0aec87b5141886a17f2013c027228144de79785a9092e44dc8da8bf3115a2ca45ee85af24a6160c5698193248a46de1ec86f4a36b145c24b8f78a26f2f4c5fd85610b5244dc0908e46979f005c1ce82bb0562125c87b91b5179e46dc89292611f862f62930c2b1221946de2d48ea5092e46dc8868be8a36f125c88685a91d4a125c7a48c1a979f0aec87b82b1092e46dc930910d179d4986158849724b74434920d15b17ed46de2d48ea5092e443460351b5802e0e740588f2f092e46d48db85a917ba160c90a81930d3e487e8ea81d2a37b064c88551b7a24a145c2d48ea5092e485461251b58b523a945e991b19822456c5fd51a98d3e0d8a8cfc33305cd466e8868a98a32b085c0725193850e189a8b2c21d03a13cbe15d90f71e5d45662b886cea2ab066c0e850f78162448422990f72283037425a512189de17f4883c435096943de2d4809308a6116c01a90cb833e04c40e94f2f8562125c4858f2f219644347a48a88a197125c1588f2f20d33d245464f2f950644345404c05a21a45246024d4d9a9a194272dc43520d1380e17f8e02916f08fc45b47d194e23cbc53c439d873a396c15884970fa24304865914916da43b632086cca19745245f950c197ea2dbc718c56b0d9d1f46718839d002e396c89287d0a16b18d436650a18ade15c45c04f218c6a1b2a3e8c2b1092e3c848a48c111356145c09587d09e43304c4d68517025614dc2b18b989c630e7415884971e420e7472d849705624494718509183ea045c0d5508d87be28d2845c69f0a6d4226081850ea0d3109c2fe506789f61a0282ac5171ef1414e7a48c10a09f37b4543502da21a456c4d1502b9e9a2f4a803c19310b5396e2778e5a9fb3179c7314f798b7615fa7a2c20d03793d067a48c0e9e7304ac799c5170a711f6e19787da9e5f29ec6f68a729e57145c2074ebd9e922de272cce5917e1396e00b839d1d7a1bec25a8031086a10cc71c82bb05723e24731850f019a03fc0d58e5b06aa0a3c1e282d29e170fcc1cb4ebd8d72131c37642d3855a0b4c1554e638d82188a72dc6b90d6e0f4436183f49cb3199c5f54e1d935204ac5f84e0b94760f7c5144b918cca19b45c84dbf8cca19b460f4c638cca19b45f6439d8a060e72348c5bb24a50e761998017096a109c21a85fd002e3cb47318f7918c6131c24b82b1107a080c79784b50062007c0a88427086a009c15d82b91f121414910857707a2491435486af0dda1a44311828f073a44346df8bd918362df460a85711e8136fe8868f391cb617521cec5771c3a3c2c1ce8c698ac21752631c2d7096a007c796803102a2109c21a8027107a0ae47c482b10126125c28280e5098e3f646318c69221a36fc5ec8bf71326306c5be8517025615c429b4dbf892e0ac488684b50062007c0a88ebd13022f3c10685af1b7e39640d98e0a9d7b125c158910d01260ae425a802701ca396c75e83d91f4e3cca75ec3d1248a08041a281531e5531a61588e751e4e0ac472d82b11e89318e70e8c6317ba265c60b8c25170204ac22385710a75318e63183d91f4e26ac4cf89710c7e1b32631c2bb05720f4492282010d521abc37686910c460a3c6318ad317a631a45f54c639cae318c4c68953134a31a62d783df1d79318e634817118c53f6624b82b11e5d3de626582e69e733d345e74f2f9e5e3ce27b8c5af24a53d762d78f31841a1742795cf3102e2318c7954f498a2e48527a2d10d0d9e2d22785cad307be3c2a79dc12b03793ce65418f4d15193cce36789a29cfb08342d78e7c9e6331a4795d155129d398e1998e629e4f3ccc5944e63802e064c41e84cb05ce3c9c1308e628fbf14543ef4e638562) (q (ReplayFast.packedGroup 6 0x31ec22491df18fe33d45744c7f86aa0fac1e84c7b8d923b143674c778d8a3472639c3f70dda1a9c63d8c7318fe31642cb806909d202140c983cb036e31dc8ef81df01d60be4878522b943a2efc8a5c09b097d393e09582b10ca21a6c8a54e03937a193c88686610c4e40b20dec6d71abe4ba46b8851105624a9424b8e03037a449472789ab179230c42d181a303a611242cb81210a2614e2727d10d0ca2193c4d185d70bba19842d181a3185a18b43568596837b1b5c7018d5f25d20ac424b9125037a2d4c8868b48837b1b5c8928e031abe35840d6815125d20ac4952849725de06f42c44e038df213bc25780331a4b380c15f4589944a2f249768c30837b06b415884971cea125c158910d0256083469286e90b1248ac95888fd1c9e157c84281bd0136286a958d10d23be2b1432883550d86175c35b522b943e48ac5e04d25841a125c158910d025606b46b88d250a224ac43d78ea51b0e287c04d8bc0a563125c88692a50b2e1ab4358843325664ac425784fb0c594bbe1ce89bd221a193c328902d0cc2175c73152ed8496026c1674d5f805e00c46af49bd937a2a54535844925d7026c26052e99ac2396c25788b71efd4b6e4de8a6b013606e296cd2db25b20fd2973c347258d4b965f992bd0d9d4b8e1069210a5c30ccc17052df84864b3618982e0a543477c57646d7802e4a8436b92cca5bb0a1c31452db819e038c19484af05c6007c05a52d9866e4b1296bc2430c094b56199929ca5a719b452352d1841a0f541e7819307b244441ff809506260b8a967c69f0a714b3619992c585c20b8c12f80fb01694afe04a82e4a5530ccc12182e094d3299c53490238cda3f4a7e2d0851cab157c72346d78dae0aec00b92a9002e0aec36b92bf1caa0ac43728e7120464b145f98bdd17d62db42b98fc4a58b125c96288fd17dd4b1624b88fd17b6480c5b552bf8df24aa272ac017254239549629125179226ac0958c251cae2e5c221853aa5534aa419992bea5970f641fd52c784860d8a962caa122b62a32954d02300623502811c5e70bfe17f413584271efe12ba72ac6d70562125c32885d71ca939c629481a90b2d1b5e36b86fd066e4b1c24b8017258a39c436b92a9066e1bf49658bf3174612ec8118ad3068e1b342f98362a5970ac4964c49722194b1e68692bea58b39c436b92a9066e0ac400b92a1092e443495d86fd12f604ac81191df159139c636b92a9066e1bf400b92a11ce22f944cf812b20464b0e8ef8af09ce31b5c1588e70a0470fac8114e71866e1bf424b8e70a5531b5c1588017092e4aa2960c09505cd4afe34c84ef0e594aa648592a9221a29ac95dc44909754aa619b86fd152a39c6738864ea05b2a5447e8a929e4f390c29c4ec5979215bc5db46d7a5520ac400b92a52542125c7628f27205a44344c292bb0abe4af45f98bdd0b661b5c92986c315a54af62b58b6ca5773a2c5ee502d97ca23f45f186510c9e175c34e86611cc62fa436783650ad63362762d2a90562005c9508497205a3a942c58ec50abe4214958910d2576112495a8561132d4ad609592b4a57715845db52b1a56223f42b08c16a563158460a4ec585623b1488692bb02564ac48ae8b3ea57747ac4bd52b1a21a04ac9588e8b176d3b167628b45182e3a2c4cf4ec59d8a0ac495989930b661bd492983d9248a253a959c12b1c9d40b695482b1002e4a8424b902d221a4acc2b289ab17924ae609592b788924ad628a8538a5674434957812b0d9e2f24958c4490a754abe36789aaa05b4aa400b92a1092e1f7c8168565255b158460d47df98621f7c4cf502d856240b43678c79183540b68168992a5530ac400b92a1092e242c9548a8d12822924634c20d18d14aa68868a451512158495451eb8a2a47aa955c35523194aa6886893d1d162a22953c5650d954a9621684f7095d4a8e35a83d0a543168c0d185971a5214a421982bb095e3dfc055813d03a54a7e4af844712ad4a7613082e0a17f06ac85f529b868e4a6628e86a0a52f0f7c5664017802e132c945529586aa0fcc1e7529383ee06aa945c33305c549d626590c905c549ce89387cc9ebb021c0429126823b10cc08e8f7f09693c9637d8c5a9d07169426284ef0a8a148c29084b49cfb13bc2874c058d8218b241ec52320ed12961df82a680c3148c942402780c212942d2802724ea0aec0588c05107a024c78f8820980b024c78f85450a8e109c09c8034907b024c2138541006a067c0e944a580c20aec049802724ea3c7c2d284a508ae152c09a8f24894b129415d809300c2009c93a8f1f056220f424b8c051e9a3a0a2fdc5bb0de912967ae85a50d7a1bb494586ff251649cc7ae85fb057601840139275057212942af925d1cfa3092947c5af0de912960498f1f0b4a0f441ae8035084e12942a5817702ca05f41008413066a0392945c57524e70aec0498061004e49d478f85a50a8a49cc2a352798d863eda7aec2bb0126018401392751e3e3d7293ac01f20ef13bc25a4e7d984649d460b483d8b4a018415c85fb107a4a2c7528f5d2282009c73e803106ba12d41e880e107ea04d483b4e7d892e0ac4886855f057616940498035084e152c0bb817d0d9e306c4d18c071cfa2d227aec0610b4a3a9441e82bb24f2157c8978f5ca517007c942c503096949fe07083f49ebb26ac5a98c111eba309293cc0270b4a) (ReplayFast.packedGroup 6 0xf3c12583f1234a111c282888701c920ce09585a1094e024c4198a9525fe31fc1f58ea50326069c48081b70682445297fd2f716912a56095883306aa125c54a92fd82560da41b2869d0ca20ac416382c3224e0fec0c983d907ad2a5697b8a1e90671be43f6d15d18351fae09586cf0ade193e8ef8ae4825304a454a882514b504a624b81290fd61fb4419864ea3033a9453448338b42129c0498497230244347e982b10cc24adc7528d2910664bc60d383410d314ade4128a3aa54f1ae489d51818d9e15bc953481f8d9e15bc979464f892e1fb42d084a70126207c522913b0d4e1aa42cb81a706821a64330864f23021bca3f6c7ed07523f4a836c6b507ad0ea63308699062610041fd820d075129a63368a9e8fdb0fdc51883df14d11fae37e86f90fd61fb2813c33f20d91fae24b92f1221a0ac48138193224a28e44df8a9107be1faa1d4c3df145d04a62d0849702524adc1d492fd221a3f4c158917525f229343628e12a5fb125c88682b122ea28ec97ac63f244d0ea6522917507d644ec28886a30752347295bc497256e4bd47e992f90d8a384c97dca5f152208342b685d4a5f319b454f92f78d86384a97ace03254f4a9c31f8a54a5e719b454552b7892e359454986c5256e2a64709c3af0db104a637e86f902521fb6526915b148504a637c84a7092e4bc48868fd30562409c0c9835505620f3c1f883d9252a0bdc25b81290fd6206c2828e128fd7083488882c507fd04a61ec87ed0fd626e470986710dea444442d80e70b6e04a43af52f195324ade8ad8a88926b092c1b14911a56e24922c5c6610c9506f60de87df0b16244449b89351ae2260249ac497130a35944c192a51fa61984313827122be0a1c4ac89351291244636b858b122228145d192ef81364bb624b84be922335c448852e99aca29da488c58b0dae244205cc0550171244624b92a5122140b68168fd2922324446b292e9173f452c5cf8ba104963f4c1b18661068e189c1438abea5d335945008a031fa6198431392e922be2762974c271050e271449ac3471f2924464da914b14c1162e0de87df0dae162c49a891112f624bc8da8d71133d46d61258449236a26ac4d2c5f90d36176429a89a5259f157c84251b58bf21a6c2b28534922335c448849479aca269a488c6d7037a1f7c2c59125126a125c48892cf22ea251c5df89a31aca34344ce494792ee46d44a385db049614c420752cfa54a125c9678bbf12be268c6b286b909de267425786c1086610d49558623129e4b96330862aa59f4a9424b897d12ee13bc7e98d65095e19844bc84351cc5244624b8925122212ea95bc977128e4ace125904a9a5725dc12592870d9e14cc8d24935924235c424b8935128133d635791f4926b24d449e8bbf8892443426082c719c51f7e2d18d2a8b1735c436b858b2566125c3ef812b092e28748a58bbf179233d435c83550d8613bc2579235886648d250ec9f9256e28723efc6c9025606b496792e50136130422487dea5cb4a1c5df52cf825627e450e84490aca14ea959c4971ae226f22c5cd710b1528866b28a20a56335945e250278dca34a24f4c2432505162e2c586d713d2409c0958497229646d624b8d65250e43c65e08fc51779409e0958497204e4aec50f8d651f8a286a813d2a5092e27d44fd8fd31aca19844fb8e63086a3502803c6fd0df234a450c900713c127a64f484972296393e09586cf06d215c41258b5c93d304ac72786cf06ca15c434f8539089227a2727c9f513e71b341b483650be64b3a4ebc9f3041a275a2c5c58b1ae3396c6a04d658bba19b43254a69948a3e9c544458b8b161b5c95284971ae23f4c33092bb14de29a437c8d5f8d82189c36c82970d31162e0de92a5092e357c2c583d307aa0f6435786b31aca409c127c24f221935968e08a931d8a1bca6afd2a50dae125c6b28e4f0dfa1bb46af86a50d46093c813502d8cc2457a813ca691fa63b1633086229c9f125c6b28d711c9e093e2248fd305ee1304671809b013208a4127918e9c9f28f45328e038ade3a2a6b8c4971abd35968868d5f94ce452c4dd45899abe35846b88511012635940d181d101c603842558f7f0b2e074c7cd823d0d5a05840ba821f0b1131ce35386ec8b130e641fa41bd8dae357c97481bd0b1231cc4c285a31d4a4b92639c2b1092e31cc37e8e03221a2602639c2b1092e44346b8809313022c942d18d6503460744071820307fa0f647cd4589837a1b5c6af92e90562393c639851105624a9424b85889c9f125c36b82b11abe4ba40de890a98e728145d192ed17c9162688688fd0c9e2f8c3308626837b1b5c6af92e905624a9424b81bd0dfa16247018c731c9e26ac4a0892f133e22b4125858b18fe3b0682589529c9f1bf47018e4f221a194432788fd0bae1984731899c9c9f44344d14c73837a1bf470185890dae357c9748511254a125c639897b2576267a701c5a318f7068c37686a70b2d31ce158849718e6168c886915b132531ce37686a70d461a942cb81a3221a23f43279027133916260de86d71abe4ba46b082b1035a05446398c7b1c0604ac24b8589245622b42c58c7f257233d64fc8cf51591380e15884971d8133d612591b498f7125c4de92a5092e193c328910d0cc2175c8168e63153131ce37e851105624a9424b8e031c9e04ac6b88511254a125c9158c730b16))))) (q (q (q (ReplayFast.packedGroup 6 0x194c32b8497140e44347e98a030562198473186270dae1acc13889c5079e0d1c934492b97d2359468d8be2924b1fec12781290caa194c32b892b124a4a9424b86cd0c622e7a495c6570ca6195449285db13e2488c4f24925a54a125c5008d65173d1fee09486570caa1f1412789b514c224dc04d865525da29823b9c3471595093e09486550ca6195c24b87c5049e1dcc4cf8941125e46d44bd47738caa194c32b922b137a04ac943812b1439093e24b8773049e2efc09486530cae19543e287fb0dc6125c6b2899d224a346c4d147fb849e4bbc3b9424f8ee6093c09486570caa1f143fd86530caa25dc24b89251a5625f4842855f097a25d2492d02312f11fee12787730252195432992cf0256125c6b28e4f21e11dce3fd8773092e4aea3b9c7fb0252195c32a87c5049e1dcc93186eb0dce24940958e71092e44341588d29032606dc4eb892123be270a3fdc1290cae19543e2824f0ee6194c495812b224a3f1450f47738ffe195c24b8a7718f61dcc6b2892c8ee7112432b84970256130404c84491fa64434339866d0ff6338c29c8247231e146428d877287570d548ba83eb0d860eac288839498f7195432b902313ed29de32986571aca286a127c1290cae19543e28653092e093c53b8bbf0caa20945274a7794ce24f404d84bf14cd2486362809318fe45d42c98d61237e4aac01a424f8252195c32a87c50252195c24b86530caa24844dd824f1365205e2d986f08f8b1bac2c48d2c8daf19549529192837b080c8914129837a168473886d70252205c63d92fd0f8a1aec254809314ed31ee40b8129037a16847e886f918f626144c084970bb63df437c8d650c96260c3308d5e9fa31b5c0948817037a16842538b2503461f7c2cb86b507a20c2415f8025106648847e84b2592fe3f0c4c34817825206f42d088170dae39c435d84a9012621ac53bc90b098a17f435886b30d56099c8704a75880229d4168490b8c0a17fc22d913e902f04a40de85a10dae125c40b86b90df244ec4858a3f16522c944ec8b230496476c7e98661234a1a645818313091e0b442ea8a75836a0da2485c6f9121629d42af908514ee280c6b28be30496476c8d2848f16d5280e5009023140529de5028be50496412c97b8ad294eb1be453a8a770496412c74592f7159d29de7458bd894eb3a2c4ff490b94f229d4539820d1fa619b453b90851177157c2ea48178dae06f40949261102e16842538093092e242c94f904d11762fca826c497209a4af2953d04b15a54136953824b221a476c158863f06c60d1c82652a78ad22f6294fd29f17ca2fcc365863f16d94a7e2d084a70126125c36788bb97d222ec9788b2ca09b2c0c8ba8aaea05b0cf420a490b9402281481689d8902f125c36b81bd0252168493084a70126205c51f913b12161a9c35482b10b2e0f3c0d383ed20994986930929f254e4af45f952a7a53e4a9c9878be90496476c8d2848f16e14c3e3668569260f2f6431f8b66a54f281c2b489fea53f1b3c7458be0a4c329cc53e820d0ad2175211ac20d080104a695381bd025208d4930929f0abe4c1a94fc6f91f3a1aac94f5307837a1b5c97e8a95097a265c4a68515068e14d48ff843924362652930c6d7037a04a497e823524c21b3c2b8856f12d5498624b89ab12e6359493089a6a54f04a411a86d7037a4bf44a084971aca4a9c49f52fd8b42129c0d187df0b2e1ac435a8f8b07a2180c18484d1057e0744419802524414b763598f8aa5af1b141cc48af848617fa11ac1bd0b4204a435d913b092e449411a812b25ae4b7459f8b431aca2cf4842921b0abe22ba96ecc7904694b5e11a812b037a44940948c6925ae477c54a8fbf0ac62aca96bc497184a359461092a78bce4a7e26285fc846b06f42d081290d7644ec24b8235147629246b28a4724c3486c88ac4391f2508d60de85a1224a024c73881290d7612a424b8c6915222a3440d8d6515164a0c84286c12436157c21c845b0a6a00d42898234934b14dc29d869f08724b5c1b3495f8d6617f23f2c6c525b904a68928129037a168436b926112be1f9497e8c7b13491f962d0895f092e44542d0895f094e4a9c983824b0fca1ae489d929f23491f9604984970fca2594978c6fd22761a9c7e985970cc24bc2983cea512614a9e752894292bf257c63d8ea50dfa2d224afc95f254e268a930d125025206f42d086d724c24c1c4d281a31d4a165c9808c24934b250449789ab04962694986c44712e14c1e7528c30a4c3449409481bd0b421b5c24b9261222a4c1a985caed25662862983c49726064c1412593072613092c82591a5088e25cc97b8944a60f1be48d2844712e54c1649886f91fa619b468d892ca607250c37c8fd30cda346c49f5261a4c2068c752859718364c0635a92ff8b664b0e8db83d0a4c3264c4d18a95129e45961ef901ca22b49843ef4833814e4592094c1bd0dae04a44199125222a04ac96192cf23be273a97ec6fd0df22d4a967c24b1ccd44560958a95200f45746124a958df24bda443c5111a3920ce36b81bd025204ac24b91251066221c943812b1202477c4e08d65088e2734967853a910f20cc095849723be2bd46b28fc515dd20ce09584a70126125c419910d056245d44438a95250e4bdc4f04a9586aa04ac97e92f7120327bc223853b0ada2862443c3550256168437c9007252a) (ReplayFast.packedGroup 6 0x2d3a811c59f08ae14842a581210b2e064c24b885b1dbe31da7e8c5eb1c53095c2ff48bb8252005c45d8d7188ae3586290859f143b44bc2a249a784b2269a457c6530b3e148472d84af0d9e157c2a2916d08ba04847bf83690bd622ba4d3c2bb05c922ee094839d8ca635c20dcc5eb04b217fa094c017112e04a4290859f0b2e35840dc8497073a22ec4988973049628747e986330cc2269c8258955050e3df431348bb91762d0c4f08b11049625d48d2848f097922ee2cf85210b2e064c45d8a190496167c2908e289f8b157c745439d802e35845a48897134614842cf8597032622ec60d41b98326125c4df894315322934548839d041a06dc0dc8121058e152c21c91a49e5b026c8884e75875a14c2714d1a513760da26b0c0171c523582727c55f1d0538a62908e038d9e157c8a04d61802e44bc2cf85210a8a34ae2138d409557026c534c4c1037626ee21c81210a9524fe533809b137504a60948657002e009c49f4a4786aa0fc41e7493f8cae167c35e92748253195c00b859f0a42165c0c98e71112e125c094893f148e2d242ed86511fa60ac433692a9169e469453484391556152c1a39206948f167c2908497148e34ac45d916512a934ae60d8aed221a412c1ef82b104864b341fd4a478d7a148424b8355148e0ac45348c7725a2251a63bcd65184129a61aa859f0a421af436292ab0d6e12bc2f780d11a563dfa523d10d11fa194461685d7231524fe094893f002d28ce079924694631b3c2af8e2922d920368ef880d0d9d24fe32b859f1ce2225c29086cf0abe15148b684270242016c25783691efe034412182bb1a4e0b92453c6c5114d2036090855f0a8d04a69528657002e225c24b8129073a293454c8a9112860ac47e992d10cc225245344129802e225c2cf85210b2e069c4068129148a4a9432b84971fa6443433092d305624b644a483ce8253195c95281a7092e24fc5448a2f07be40647e9910d15161984158812925b2280249fc1a714624a9432b84971fa64434330866d05624b641e786af0d66188c49f92e3146528c649e92e31461203663b8355002e225c35e86570b3e39c42908093092e20346b28d61148d31de1aa8657002e167c35e8e71112e1484049849718ee206c5448fd3221a4bcc15886c525561adc25785ef01a200d4695cd271abe0b9263bc0170b3e14842cb8193112e125c6958c769ac31b1495586b7095e17bc06880351a4e467c6afc59f0a4234b602e80590a9534ae1aa910d1a530ac463dd25d079d31de49e88bb841a216c09088bb0a8d30060c99146977f194c72d481f8626407a00bc81f002e195479649018df234621bdc6b906aa1b0c35b4271977e0afa094c37b04e2189a00bc1290f3e005c094849712022f5c7a68be097cf0d541eb4901892e24047a693070d9924065e686cf0ae62d923cfc6531201005e09480170caa24da3c8c79f0f212f8e5db8f4917592796350834715850ea62ed840f13910d863578622802f04a41b080170df21ae41d4849713163d6c49b49c58892111c5b0401786c204a400b89e513892efe2f58be6938b125c49391b120d23d246128a15138a092c3678533112b22541b1498b932e3d244c6436186c20ea4094801713ca1be435c86c9092e24dc7ad898b26064c24982498b93263d244c54b9f8b5e27ca53bc4470a69287649889751345284e02e846486c304a44f283609407359454549f38cda1bc24c0c44312ef15b46754531850e31da1b0c0170252125c50183610a2e44944bb89808a5f14c435043619f12125c1b08a111302092c7e986610cda30348258627050e2b8a1b0d2410bb627cc367852f0d4214cc1b091a49407280c28b8f49151225de2ed86510d420ac41a28976940729fc8ad8a8694030d141e743a982520ea44f2ce5b096a140c25949d781c6260e01982be87530ea40948017130604ac24b8927138b4a1c4deca0d1e9228524c1c49720aa2a0a00bc129002e24da493cc031e92305a480ce5b20ed1fae0c983d28753207c09489270fd6207c00b83a9025204ac24b89831fa6198433692871f12125c48084ef096a10d47318a131e92282a4c1cf89092e260427784b5086a35944c186611d7e192a4c1ce6318023d2460a498198363d2460349758496476a3f5c129075204ac40f89f3124e06b424b84ef0fd612d40188975056225e61aa83d5252a06aa4bac1ad1cea3d2492d481f825224da3e2c6ef07f50ea60948f890f8a24dc1d4881f092e3f4c33084c722764604492c6a30d4a188a40fc1290f8a24dc4ba83a99f12125c49389251fa6198440f84ef096a10d41d48e6325f64ada1d4d2f907524b4a40fc6f915223d2454347c582523e2424b87c5221a3f4c158866125ea207c4a48a5312ef46f41ea47c582521f1449b8975892e249435d84c722751f163e292f51476380c52a49498d5e1acc311493789de12c2127c1ab049d1f1609484970f8a2494493ce5b2509249682a8a808f8b12cc72d8a8114ce1b5e28b85bb1eb1093e85f83d28253093c09486550cae125c3e286d70ff72e8c4c2914b14091b5e3fd81290cae19543e2824f124a194c4c084971fa61b5c33689828daf194c4c08657124e092c24b8fd30cc2412c36b8948925715646ce4925924a1fec094824f0ca61b8c24b892b126e452c32a8ba70496195437192f720962afa49bc655254a)) (q (ReplayFast.packedGroup 6 0x269e41e85210b3e225c2cb8a23134e14842cf85451557157c25e49a78326167c2908497184a44dc4d34a2380c2288c73b8e830ad21b2a511c061107a225c2cf85210b2e064c24b8d71134e358421c8a23155612ec2b98b6094472f1c5119185135135866b0883c95571b2c3208b6113da2aac4b84e4f8c8218d42fe85e7171d300e22b865914d120f649b883d0872018481184971c9e3d346078a0d18062d3c5bc4e4f8872308c50a8c1717022d3e125926c907b16945a78fc5107a151472785751821408e8118457084e12ca811d023126d41a62d78eeea0473f1432c9023181e486c82ace691811408e2d2890d0a96048424b8e432429243632c890c9f8b125c797cbfb1d8714747bc4e839d0618ec3208b889d0730bc31f8b94969f3f0c5a74e158abe22ba701c43520ed349e12b8f1e969f01846118b4f229a305a5a7cb4f1a4e12c425980e3006610cc21382bf22ea2ba41a383650d9e04842af85489a4f169422b8d270d622872693c457179f19642fe4b4f95fa12c425980e301c200cc0188433084e0afc50e85a7049d2bf622b8a318cb24482030c23900c224da510d04b15d125069598ae880c3009c00b8239169e125c5e780611c0522be0a0854c8473005c11c88af11c715d489848af802e1af42cf82390df235f429088af0b2e064c44b8027092e0e744718a4912822a3410692da91c71be42cf85210b2e064c4d388a7133e24bc125904b25ee254a457c239002e15d474148a7915e167c2908b45114e277412583670d3a17e42ba9142915f216c453c1210aea45b211cc017004e08e4453859f0a42165c35e913b0cae064c44b8497134e3f0c5e489ab15562892453c0170b3e14842cb8193112e009c4538aa1149225045188a8c914f009c00b88970472167c2908597032639c445788a713562d4c612885b02423f148b648a78b3e39c40498fc30b3e148435e8c1711c6287440686cf15d2157c80c835522da307402d88a6934f2edc4cb8aab142922be2cf80930ca62884213845d095e3b0c01a80d11a4e269c5108439115e2f244d59185144928860498bbf095e03743298a210ca6357c3024289a5662bf211cc017004e273444b84c51d06157c11c8edf1e5e4abc7458b53168a38545864239802e14842cf84c50a96009c2cb8ec30126129c0d3850501ca3a0c25486551ce21af40a2817b02fa059401a835b057a49d414486c721c208e419582a485130a241f883929e5f1b3c6124a2194d200d2013c027002e288449b8b4f8b4a13bc25a843324d5288600b85210b3e009c510926b1a81288600b921f004d27de290859f21ed04a61d88d1c804f04a4013893692f30a6431348bb849624b2013c8bb004e2a440948a87092e3d32013c027002e04a44fb479f95c60f7c59c477395c64acc50844d18d8a17bc35b4027802e169432a88bb0252125c3cf8a21004e1dcc268854b024225e45a792a10b5e160c0c989110de928860308a21098a16942a2854b02422d3c9508e4f8abe39362d785ce969f477c5714a21892e3f4c3308f89169e10e48d2824b232628825a7c355139a16942a2855f0d7a125c27784b5231a2d3c63b8e8b1e9a26423cfc8bb0252125c3cf8c071e9a306a410c5a710412ef628883ce929f1ac4356894e94d317ac2fe497986aa25e408883d486c30d84533c3d507a20c2415f49f78b4a13bc25684b5086620824e6c6bd0caa169489d49cb8d5e0f4245dc129117624da4e1c69f24291dce35a85250ee64a4c1ea49bb8d3e24b249fc93f07a526ce4868a1c933b3c7c50e49519cb63cbc138494f851a18b249fc2b10ca122ee45d80169243064c488c3d907a522ee72786ce8ee71ad429185251c9a0f5a268c65509a24a2a094c0170d7a125c290859f112e165c0c981292276195c32a88bb0ee6250c5378aab137d1dce45d80170a42167c09486bd2276194c32b8897092e1dcc49889a30496176c886892d05620d1c8ba89548ee722ec00b812912221dcc35e859f2276195c32a89fb092e27bc22284ba8ee7005c09488bb0b3e39c435e913b0cae19544889263092e092c8a585db0b3e148435e8497256224b44908772927b0d1c496c367137617e2488c59f0d7a44ec32a86530cae287c5e0809b25da2f0245dc0170b3e04a435e913b0caa194c44b88bb122224f44a3892d1265244645d8129002e14842cf85970d7a44ec32a86530cae064c24b89110bb624fc4d99223136124fe24b80170a42167c2cb81930d7a44ec32b86530caa24445558947149e24b62af8e14922324fc5348a66917704a400b86bd0b3e44ec32a865324c6195c2908e71112e125c4e1894f1176248448890230d7a167c89d865724c619547388521112e194c4a785db049617e421c8a1c9177359449685db049644346b282b10bf245d421c88bb12a1253e2cf85210d7a125c6b2899d124220344a749c38252005c35e859f2276195432992630cae14842cb81931ce2125c40689cd1242272c2ed89c32296488c4e049c3938625d431f8aac9397272c5558ac4939b1af489d880d1aca19543298657177a4434158917513ee452c4e649f7958e4acc4fb4bbd977a2aac50d504d824206ea811c9230c7e111491249478b3e14842a2916d084e016c23148bb8a9604848ef412982520e7400b88bb0252115c76f8897092e41348118946a09b115c76f8b4f9aca) (q (ReplayFast.packedGroup 6 0x2ee442a8c27093635946868c1e84771614447823b13ee3a3c50e4afd8cca126c7ab88e10c960ac41ec869b07a6064c7aa4a75962e18ac5614a1d99c22ee24fbc659130b169c26f89bd038a26124dec5fd25ba18124c2c65919dd25ee447897b0872115c4de8985093626a48a486cd068a19041b184c1058e279a4ebca0106c526f65dc89b3893612ea4d4c49b229226961588927079d26168768b5a90ab2ee424d88548b0b223c6118bfb130a30942dd851d0b0a2cfc1d58ae9068e1bd435083d90bae3bbc3788581183a19840c986c10c4a14441e945858b76494c37a858515d1261661190ed170125ee2d386cf143a157c358854d0c02257e0908e84911f169c3298ea5111e2ffc460895f08aa11745b989a517f24a0c4cf824320962b624b0c64d06aa45fa4afc6531d4a26cc5ff488f8476257c2d389610ca63a944c2849b1776223c4bd845508ba2d6c4d28bb52506267c121904b1585269631c86cc930b194c75289a5130a2bb482589e918ed2616329897b0872261494182430d9e0d8c1a38f46934b194c75289a511de31dc76f845508ba267a4d2c97b0872115422e8e87133e26166b28984933f0d5432986bb2506179c3628f8b0d6e023c78f828d132f18a4312898b89fe11e24c2c4bb176925ee32989b292bf169c329835f08ae137c0468e8712bd25862d386531d4a3094367856b1701257e329845712be194c2d386bb08ae137c05685fd0c0a1ac43558f8b033e438211dc093047613e43da85c712a7037c0ff8f9a84770d7c11d49118c562b323f5c6bb0cb23d6a2c2c3d9025108ee030823b0b0a1fac44b85a7092e359445789110cca2bf432584b30bae1a7421984270a9604844fb836692232b84605834715fa179c1b184b30486109c30048af8b5e160c90a81930d36194437a88a7856224423f5c8970fd620f692e81288fd720f41aa85a70d761bfc3768659096212cc0718033057e31ea2c2c061112e08ec3f5883d0b4e125c2c28347114e22ba4a8d1d50a95229e1a3865908ae380c96386028b0b2bac2c28ad8907b45d441e84b113ae12ca41ec4570cb225448ba47eb912e125c42a87eb165e1616332914911c2192c15883d90d360f4c0c985848fd7125c44b88550b4e229c497914911c20ac41ec87eb107924be094892787b22382453c6bb0dfe229c37683470cb222be1b284b3024210cc6b548a78d76125c37f86ed0cb212cc2198427143a31dc9558aec90ab1aec5fe8b411aca307c2f388550d222baa42ac3550d8a1adc2898f7882531b0c1aa83cf0a2204a241ec3df0b0e2b62267c65908ae486a266c575115d08ee26680610476133c41e88a710aa31e4497485580c2133c11d84cd107a229c493895312c2092c42a8c791d8121561d58855025635c41b3856f2115215642a89aa92c331e44cf4953985e387412583670d3e0d1c29b8afb0ade0eac61c492780c2133c11d84cd107a229c493824b12f626144a98c7912c1254e125831920963d0c158898b132e399c4a9499786aa4b2c1eb498ba096456c0c985931da638cc4a9837b0bae4c342fc4985892e399c4c5497b935231a45a84927933e31a45a248a7942a265c9678c16907b2fc4502898517ca092c41e92a7075645345f9483d96521fee18c8a74859f0d9c167809523b91f960908203039d133626784cd114e1fec7368433228a018411d84cf092e20f43f2892708922f8a3fdc5a9099a133c45387fb03461f7c25385970d6a0f445338025106648848f781ce8ff7125c03084cf0476133445387fb0fca249c2238ebc8fcb08ec2678497137a3e2424b89270496412c2fc8f4915be25ec2eb87e48ff71fec41e48a7969e168c3ef85890b521fee0d193010b2d1336030823b142a305c1258e77184a13347368433086a0dec51044cd942a092c24b8f2f184613346d88c1c899b1b042d481a30fbe129c2cb85111c721ac4312423b9f8a229c21c84cf092e08ec3fd8a15132e4bac5db423b9f8a229c21c84cf0cb2133481180610476158421c8f9084772fc4502898516da08ec5f98beb1349408e5ee92b5132d401e45b82be9f8b229c21384c51cdb12cc2d185890fbd2fae18c823493ef090c30048a793ee133c24b88a717d61fee3fd8d618ac212f25f5c8a700c2133c4fb8beb0cb2358490d8e6d22b93d063338e4e9cdb04ac7364ed3935604ac8034d619c3a45725f5c65917e2486c7348bea934b22b459448a7914e01844fb84cf092e2f746118a15132e26948a58bb6934b168432c89a5184a486c60e86671ac22854727c3190d192696095856513492d3e24b902a9447179c30049f7914e269e2d187df0b12196497e48a780c2133c7e288a7134e12c427d8f89092e20f44fb90531fb225ea4fbcbf31fb225c24d3cfc50cb2125c90d883d12f725c47a4905492e32f4c8348bea914f01842678fc5114e24dc32c8e4f0d99229e24b883d9e822fc2267c83d112e167c290859703261af403084971446269c4fb90230872133c32f89710976229c5e44971897625ea267c4390b3e1af42678971169e229e76988a6969f30e45128c3124ee49924b8c92f1352267c5a78970a04720f42cf85210a8a152c09089a7144615d46b8ca25250e30c2443d17507d6221a4fbc9a7144620f40308c23142a309460b8b810c7a27dc21c92649ac322b459f49a780c2269c5e3c4570a0d) (ReplayFast.packedGroup 6 0x456c4f48b7b15c6304446888d514222ec42b68443068e14d429d84c30b9e12ec34d85190a3604b404b84e50b6e0d8c12282c70e0a1934339872a93d33c8c4f48981239e2e5a4f4cbc9159622bc2d783470afa191c378498584762d9c0d6898515da2eec5c288f111da2ed45ff8c251eae0d1c2218f590d42126c2608a6903ca17942f18041024a1c260ca8fe90e1126163678571214226145ad8b7309362bf41a38d6517060d8c5bf865313d12d9e5b38e771e932d949018bd69cef39dc7a44b67973a2f845b38bcd17ba126c36786cd091e12ea75ec5171e4633ac29b8193087204846068f8b14ce180c00e86eb1f89227e0538ebd113d3d5e5dd8bb517fe3d54612489f84763d5c1aa889f1f12408e6068f8b14ce007401984610c013f160e781d301ee02da7c4c1931e462ec45bd8f7988863e4a44fcbbb170a3094221889e9eaf2f5c5f08f4997e6479c5d34f3d8a2e3d52797c6650d1109c613882bf1e43007401984609da701441544d4d89363532760cb0508862c5275ec23b1c8539b635d8e6c9cef1b3c2b98b5716ca479c5b64e6d8bce462a721c0dd0d9d38de2d589f29c53099c3024e238bfa380e2f585e91c29349e2298d269b73303432c85fd0bfe114c7c68e149a4f492c41385fe815b16a432c801f015a116c5f24bf195da15b455e497192e22fc2606c6b30bd6299a010c3d107a600841ad86ca976b2ffc28b8be094d314e45f04a5194a2297c548856d14f929465348e370ae62942534ca550ae229ca4c2cacf0ae22aca053c0a7080e068c363c61b0967034c4a944078cb24bf46a54239903608e20c7c0c901ae143a053c23b014e15dc3f585a90cb21aec363913b0966101c0c744b388b6114c32c802110de0f3c1ad835d18ee3dfc6dc418f843e063c10f8985011e034c06a80d72205063e035806d031d008604780211c65037625985610ad203724b0c02f0a56258245bcc77079d21960128241057a0392259c8650aca12ca437c8b70d971b2c70a486597c215ac5b3481588f2189a363c8150476029c363802101b2036c74383f510de3e6a363c45b08a61b1c53488651c2929a604780d301aa0fd471948658262114c32c802b06b62192363c5a90cb21aec6068c771c2a00bc2f5852b0d6e1b1c12b9282930b116c2298e150cb200bc229889784ae242a40ac355014e20540128e8714ce21be0c980a1205e21ba40ac81506aa2204229865902622196432890a9103023c0158a6690cb116c2298f8b011e209e12b8e14902b116c22985a9181a38542f586591c5112ce2b18b8481bb159c5b840a78b8212cc32c80a70bd217f2053c5a90cb22f9404680ad014e143c06e8a691c2912ce11d85770b52196400b84df011a02b42fe86050d6617ac2f48f8b1c2a07140e08e22847712cc22b85a70476223c283423b8966205422e845508ae169c11d834f029a30341b9825b1c2a0284432888110ea479c437423b896608ec40ac5a70a42225c0d1859b09f22c5a11dc4b308ae08ec4138814921b064c416ca67116e0f52413c4bd0ace15a452f48238bba198c32644b38b4e2ed4259481b89f2172240cc6290c460a1434044b3899a0504259481594fe29946708a8c8d97036c15f44b38b4e12cc486854b0d621494291854d0abe303411d8601102a390c3658aa315422a1c537849b209d1b2e29186b10d5a1b2c40c924b132e08bc1338f1e9033206c133881890373c843208a58903320b469348159c0629fc5468e8f151d12ce2e0823b0b4e194c76f89850bfa181435886b30bd617a42a58f8b096604e40a5814d011e00d47bf80db10322054413881b10461a0c2d7866d09363cf2721c26d1f463d7c0c180cb016e0752701ce871ebd261632985a7130a380c0309151069e096c136814d1f1604742a54e3387a20f4c0488c769c3b023c04883d29c2b31dc01a8d71833e299a6b5c0d12385227e44f8bfe99df1b8c2ff4c7ba05e284263bc35b06ba00d2606c08f011a074a5f2d07709bd2f8e07d850e978f0bfc15f4a31984628547088b3e92f72b647aa8ac2921b169c32c890d0a9628c44bd84de8477169c11d8bb58a42475c44b81a30b3613e44a985c8962f115c21384ae92c31aec1ad85eb0d6d227e4d98bba899b169c266479f85261b6211dc79f08ba115422b84390476258458b85070b4e1aec329888f2276227c5d88b7b098602540a081d5040616cc4cfc5670ba1227e2d788af13e6126c5e2889f163e267c9298aca962f1e7c11d8b1716f22d862d98d80962f10e42d385af162e130c2e98095040607440ea819302422d3e7218580962f115c6c08b6092c33f0c11d49518bba19b48c186f28f3f254458b823b0f3e25845a78b518cca205a5a7cc110b663bbc2e78c090abe1b0490d86e31f3925866078c130b6627cc80e8c0b07b2179c094860125ce2b823cfc5a70d76194c76f888f2276303460885dd0cda47041ec89610f3d254611d85af0b4e25442c081930b9e157c2a286b525852c5e2d38e150d9d287636282870bce18922c2c5850b012546289869f12a127de24d8d64930b194c4c2499d868a0d8a4bdc1c51379223e3298ea48b0b064c1e8423b911e08ec5e385848a7b1ab429e8f9c8b0b169c2c284cd17fd21563158ad88b0b223c5fe85a711822314366863517f2179c300826704ae267211dc23b0b0a25ec4478e8f08ae)))) (q (q (ReplayFast.packedGroup 6 0x8419686fb0fd6495c41c8ba315922eb41a385af0a2e1a8437a85d707b23c8c0c989cb0ba120e637d87eb107e343441c8665118239a45d548c18b5e1bc241fc6fb0fd61fd40c9883f112f194c3608edf250623048f9483f907e33d45344851a3ce2f5241ccbaf173e2f0a413cc0d20460d141b283630242090c2ff86010dd63f1437bc05703a50086053823b0042168c0d189a7111e16ac25988390f8a16dc43e86af14661b8c5df86d903063e722dbc1a3014e168c44789a70b5620e43e283550d86299c416801d0dc62efc7e281750db1008619680a704761bdc42880210c0e179c360897112f616da3f2c6e31a3116de3f288270b6e199444b89db160a2c54760856d098614d4346869b058a193244bc62b1c9e271a2dbcae1141e233c59b83470b6e412a413cbd51642199448847e58fca22bc2d78193093617447728ba48043214437b832d014e008444b823b12c2282c33685dd0de619341ec82b1104e0f4a505cc0b15ba2ccc4dec6650c55258645785af093627cc58d9253158d225e11d835512c2064c41f8b6712a2302c7ab8a0a907f22bc2d78f23093627cc5d0402190a21bdc19689bd047602b40108193011e28c455f8453033e066c32c88970d6631dc2ff92e7107d225e32c80ad10de0f3c1fa80db112d2afe2d78f2313e6318c568862b164d26f637b832d137a029a518c0ad0cb2370471149bd8cb20d544168193110202b411d89bd14622afc57d8e02957f1b0c2fe837b0872144c7db8534946325445e849bd86aa22042d788391c061604289837a90a3029c11d8653111e1be42d488510d823b7c94186d9118301742f38461084a0a4c3144851814e223c2d486f7065a08ec54a88c1104f064c3f2882710a20d1c8b28e2d1665214656e85b313e516de31592531f2a484412286730ce216dc940482797a22c8494b91c08fcb22bc79185af09362c4c9298abe8def0cb4053823b1b7221444b886c10bce2ee45e481930ba2303c59a8a0d0dee2b7a2e8c5170b5e209c37186eb1f3a157c29b87e50ba125ee05386c10bce196405685fd031e349a4b8c0a70d8225c42f3837b0d8208ec4bd915292e30d5444085e70cb202b482948519b7208ec7098971181221444de8193181e2cd45068c0d0def0c6437b49bd8b5e28c2010c659137a1f1422980209c2736e411d8961032625c4604cf23181e302459a8f41141936e611d8a951182064c5e4cbb91e462cd48b28ade97732f4c5948f7115a521f61ea887d07a12bee2d9883894eb0c643454a319462494c7f986f094632bec7778af690a32b7c57d906915ed1b5e16384c0865b029c19686d70fea28c4428866507861bcc8f983d91395214605386d70df61fac19687f5146234344284a31984647d435786c107a2405c60e48519462307c71b89a68feb194c67a882c8def0d1c825840106ca090c10181210bfe1bac0e746d78fea0cb405386f711821b5c4d385ab13e63b942d585a304762d0460f8a3324a61b043718e1315d51b5e460823b17921b5c332896114ea2bf4428496186aa1b0c533803312c11b5e4608bfd0dae2ee25e4cb9d17be2bf45e64a33981a2f22518cbfd177227dc60f48c1981a194c413c82d0bfe0d1496346f7865a30340538b3f104e308c46089a70b563bbc9298c1d15d21b041aa83d114ce0f6470a86f69183285459f8c23063208ec5ee8c0d17f6145c46082b105960b3412180950bfe1804375843923da074a460c3d307b228c2413c23b17ba194c4de911517011fd6053832d0b5219647528407014e16a432c8ea5065a02b44de882d0f8a114c1aa802181b2036c1fa8020880f101c2d588390f8b19644de845b031e36e2196c0a70476064c0d1819b0f8a1bec3f587f5104e1bec0c9902b07860cb45fe86650de60f648e3432d8df6023c447832d038623dc379432d8ca61bec330866d0d322fe419685e70f52398a3e2c1a30326029c11d87c50fea209c4608a95205628245978f5717f925ee3718e12918323044618b2f15b20d1c1ef862b2096494c9088f9523820fec33881df1465230628b910b1eaa25ec7128a7490ab0bfc1e74827979a2e7428e8f548feb2f748158bfa8f8b068c05386590b523a9446087c5209e19943fa882710a321545974827832640aa3fac6c306aa19640d180ad0b523a943e2904f011e209c3fa89511eae214459e8e0320a7349c90d47f58d861fd470185fd087233ac7dbc55f1f6d413e0d1819317fa40ae28b85189c4b191c20747c58b52196475281a303262fec50a8b3f1846145c18c85810f8a1a3270ac6610cce307414686249183029c2d486591d4a08ec4ff8bdd16463d5c5ef4827811e068c05688c11c0619642fe85ff08a6209a44bc8971c292efe259921d01a21722053c0a70476025c5df8e25134d3e261fa8f9a9eaf0c64332868c977f068c2d18653134e09c435a859b177e39de27c84ae84e30f541e8830904e1269e0d185a3134e16625e4d17722a6166a5dad1e714c10ace11487050ede0aca5b3c951166529a64a88baa93d3064c79149858ca64a0a28cc5bb0b01011e8258047068e103c2f2851891ab194c302489f877e0642384c3550a3716bc37a83d907a2064c81745199eb21a847aa81e50bc6042c3844097814e025c11d8a510a3229bc52f8a7d207e2a1a28cc097047629443674097913e029c11d8b67130a) (ReplayFast.packedGroup 6 0x16cc3e891e724a6225c80e47d18dea0f641ef812915891b1e2d986f507b20f7c0948ada8a7b2d1458c91e7166102b61528faf015a14f436385af23ce494c2d7901d12423d3481786f107b2144426681930cc204a42eb85d907a22bdc35786248d8f14f42d79253121a16de2ed857d915e133680e902f099a15f229ec53d0b6e479c4ee45b7a3ce2924125901d205e0f640c9899d07a114f62d78b1d0bb6147437a902f0d4213361ec8193059f0d141e840ad9f5e02b401082a5002e0b3c26685b30dea0f641ef8129138d13363e886c70df216cc92984cd107a2b7a266c5b70fd6169c266853d10e916de671824b0ac216da3f5c83d15991f465d785b30df2494c97b8ac0859f290458a8b3513b6092c2d985db0dea0f6467181290fd61f42056c0171f5e0b3c05688ce880b16bc8db83ce815b16bc49e80ad0dea0f641ef8404927b16bc18c80ad24a63bbc2e7855f127a092c16582b1124340bc490901c927b2a6c51a83b11ee9243641e8ac8919f005c7d782cf121a393c3328a83049616cc82588ce859f16cc16780ad205e1bd40c983d91dde1bc41e883d31696198435786b30a221892477c3d91c21225e1ec812915e10a9615281930b52162400b889711de40bc363c5b324a61b1c5704911887217e2486c5b31dca2832477d02f0b66494c467d01d0de20f64332812915bd225e44b902f166d225e2d9902f059d101609489ce859f3b9459a42a5804216a42c482a50b660b3c41e84050dea0f7c57846c7a36e04a2202c5b30dea0f7c378866515e50b3e2d98b451dca2d1a152c0170b52162435c82a5002e170420285a90b1240741ec83d107a60d1415886c707be0b3c4e789d110ef19943fe46c78b660b3c4ef8ee513b9101635c86c706aa1b0c1d884050aea1b72363cfaf0b6616a42c4901d07b20f441e9835b057e0bfc1858897211a21dc1ef86c6912f29247728a4a90ef494c4d742cf84960b3a43ac14110ed0a961aa86c3076204a41ea8f8b080a0fc428881411f520d0c1cc81cf02ce0a92437c5db0d411b1e51b866506323b9a2c4c6551d49005e00b84b38b46068c42886ad0d6a299c1ea801d0a223f142c484b30b9221f406883b1016e0e640b081d0802f068c36381a3107e14842d18faf1066166400b84a70a1d21ae96485988b13168c0d185890b3121462d181a3228a166c259881a907f068c8809145094e12cc2e4482da35216023e2c56d0f89209e1a7814d1be1204631e86888ffb176c32647f580e242523f5c4450976469424b824b13b2276c2d381a323a51f465828b031476275455285a30a42092c49e47c5888e33aa2dbca8123d6298a202ca6707aa00bc202440788621202202c0330a5646fa1d2c34f1f160eec7c0432d8872497a053c34f076e0cb2010c0210346168c1d280a7111e101c1d280210346168c4d384b3080a16dc43e86b50d97206c2cd4405934e029c2d188ad0df6068c25985c901ae038c06884f91f3648742cd84050d5a1b621d2c02103460d3c1d245d181c2142228cc10501c60d0a1d2cf8b027e0dca138c26507723e02136c3d9056235e212dc34f04770ee488f40ad8b5e3b92050c4f90961025e13286008043008404b823b015a096c0508021015a025c136827122b221d2136c8ef04e102860508021015a025c11d825b90d609c2050c021012e02b412d826d014209c61a78659105a067c0a488811c0617f42ff84531ebd096e32c834f121a3c8a056c021012e0d3c11d825b015a2f745e68b9d093626a45ef865304e2064c2c340ad84b600841d280ad184a2edc5c090a1207d0e965b9915917fd02b611d8021012e0d3c12d80ad2046064c79e9159177502b65ad80ad0ca609c40c98f3c865b3e2c1b6425b8476008412d8f490b5e03742e7425b84b60084136856d065a1b3c5d8432d8042096c7bc826da2b62dea12dc23b0042025c1a789e9204502b65c08b5b13522e0a010c021065a14642d480ad111e063c518845304b609b45468a4313723d5c547426d865a146405685a9111e063c518845304b6008411d826d136a29e453d8f57147d09b61968519015a16a4447818f1462114c12d8439004209b454189b7150a3d5c520426d8b52223c4bb8021102227a43e2425b8cb221bc1a78d7907aa07dc0cf825b1f02242c1d2802501b5096e12d826d1ebd14662e8802104761b2c5328b9d17520d3c28b902303261462365c23b0ba200843658faf14c11b2e2e886cb0ffa2d62365c5d1065a0084365856d1f5e28f42d792531d7a0d5451546cb80423ebc52745d1804208ec7d785d084db43bc06dc34f110200d436580db07ea35e20a4c14904da0dca2e8c5d114aa2a345398a7f0886126c6758a030abe2bf48428a8e8ba3174425b87d1176a29e23e8c98123ce296a2e8ca710ffa294a196c02104761bec3f58faf065a29545328a7314fe110c2b18cea865b0cb45318a6b0b5e17447728a6c8ba329844f487f4865b0cb42e8898114f2126c3e8889725d1174652d849b1bda359452e889714b10cb65388f7914a5008611d835f014e008437d87eb065a068c67a9022865b08ec1af80a700420cb42e886fb0fd620fc0c98826907f20fc8178bd2907f3c8c3fe8b788ba308ec1af80a700421bec3f5882706be029c01085d1111e070c41cc3c12279174611d835f0ba20cb46b08b5110a1174611d835f014e)) (q (ReplayFast.packedGroup 6 0x8ec2028bfb0afb16ec41f40db90d612cc06d886f0d9d036e43580db0476169c2be86ce90df15ac4f348498bda2122435c017096608ec2028bff01b64c2c06d8017096608ec2d38a19049616ec43583ad236e08e2435c6ad099920fe28e85858bf60f642c2483d849617da3d0c6cf015908ee00b8e430159036e25980db0f4220f42b58a5481b708ec0a6836f07661e8411d814d06de0dcc7c5819b0b4e253c367855f0a8e148c06d423b896608ec53987a10aca20f636787a0906711442a547a18966005c54880ad029a0ee41b7457d8abe092c1b491a5024215f23b9c3a70cbf1bf481644b39f8612ca2dbc24b099b0da41b181210d3a24442a544b3896615e405685a7002e08ec26685af0b6e064c63d85810496144c34d89ba8b6f197c1e8457d88721532297c017099b16dc55044b3802e4bfc0d185b304762a1c508824b0b8212cc05685a7004205041d68e9f203a0f641e7823904621ab4137805d0a9512ce11d84b3015a005c2028772896702b400b8a87080b148442840db84aa098c1d080da86c309541318034847f0fd4188830d0c4d02b600b8021015a306c5f48c31047e1ad41a286a90d660d6c2028361180e145c457905711810d8661881a30b4645142cd85ab13e63b943788c2d1866198425992a506c110160108017015a306c11f835515ea2d241d2c82724a616bc603423f815a005c0108c1b186215f460388af1182191c26640ad802e02b450c825b1522092c612823f234a111c5c240ad84b6005c11f80ad137e28942ed83a50d6a0d544e988511e5628421d2c017074a20fc50843a58346214428985b3119d02b611f825b015a0d1435a8935002e2a842ed8851202a2a1a144c3bf227902b6144823f04b6005c2be886b002e06b405691750562101441e83a4880b31fc0c98f23150d02b62ed8017035a02b4125883d074a0ac42028ae3068e14bc1b343a58496469422684410bb644343268907059619c4076809f0e361d1c3ca84a10b5e3c8c2e9907f06d102b600b8a87074a064c05643a58b5e4b0a144c01710660a2451285b714210a264198017047e096c3d0834506aa0a241d2851710dd1e8600b823f10661e84435cc11107f3c8c0c992fe8f43005c11f825b106620f44a881ad25fe064c7918a871672092c4ba91a5088e1134694824b120e3d0c165864301da027c38e87a0907b479c671824b150d20ce2be88278d6a21422bec1a325fd12ce37e8046847f005c5f985db17c212cc00b825b14fa068c503824b17e6412c56b835507aa299c4a882b10a2208fc5f787fd0d8a4092259c57d17ad0ede28882a8875718c48a7428985122a821d2c773150d0a963ca871a838f476c34582c30ff904a61318372815b40bc54340a7849646942998368808f19547ad4017838e02b40108017008e1b6c5ec4047802e20f40e380ad0042005c1d58ae5182e2fdc28b804715120d1c8ff8d0d1829011e0e380ad00422fdc00b86fb069e0edc053836f037e23dc2fd4017838e02b401082a5002e12cc0948bf6802f071c0568021054a2ecc60b88dd11b206b4572801717b20e945fb882715120d1c1b2851d008d0e960e380ad00422b9400b8bd90b4e243200bc1c7015a00841528bb3182e237446c81ad002e2fdc28b8f3d03260e945448347008e0d92152c0ad0042071c2d485891832305c49781c7015a00845728b3b0b52162460c89bd182d071e05681c7142a3ebc546824b054a0eac51042a5815a071c50a8faf151a092c1528bfb20962ba4094c1290cbf0f642fd42a5896602b40e385a303462cfc50a8faf151a092c2c48c23063220fc35a83d505620b2a11cc355177a34720e3c239015a21ac1d58833038e0a942ed851d0b763d644f28a64854b176c53f8a0915b2092c1a382a50b4e220435041c7906621ac37d86b900420d3c1db80a706de071c0df86ed08360cf432f4833815a08e443583ab1f5e16a42c48921035a0fdc2ed851d0b7617ec35088330de216041a583470ce640e2490c5db14fe282456c824b054b0d1c35082a5110314545e6486b847202b47d7886b124204a41ec85fb14fe28241258881234924860568faf0472176c49e892114121a444e44921815a08e47d7886b0bb624f4496824b1242412c6708ac2925b254c53f486b815a3ebc11c85a910d604a41ec892c929f00bc6b8492d8b5216242fd892c90d716244a7886b142e26f44e4486b90d63a3c49049538d2228ba4a7cb2f1d1e2d0249ecb2f14864a6c554492d91c22ff2490ca7f25662b62440cba9088a2dca435caeb25662a3a432d2b3159d20ce7728a8e8473168c0d180ad0d72008441986fb014e1bb411c88510cbe1ac435a8f9911020f441ea8a6707de0fb41588511004a03942538d4b0a0213f460289209067168c0d180ad10a212cc35886b50b1222041e883d514ce3e2c1588511061220cc4358f8910ca129c6a5850109fa253c490cdbf0ff921ae0d188510d6a0f5415888810b46254c435490d8a4221d2467c6f50d420b3e1ec82ce854b0d1c2078513125908e60d188510d6a0f441f786b90df6168c37682390d8e352c15285c88db7169c36d4897849636c2056c0ad0a7b16cc37d86f507b214f241ec8510d5a47d23f5c35d14cd1b6e36d86ad10e91f462b091ea8d8f16a42c4453d8786471a152c21f01a24872056c01700420a94056853d0d8e) (q (ReplayFast.packedGroup 6 0x1b7c357817706dd1f3e4ae8baf12521f3c51089991772266c36690b50c7626549418992977334341e091f3132a1abc3558f870bfe24ec4c9824b0c5e3a82510c7cf094a264c19e8baf144225ac5d9c6330c7e2654686899a944324a4366899b07822eb4157870d1441129619e86fd130a1a6427a8683061e12923e7c2430f9e26545dc89990dfa0cf45d9899b2032264c34c82650cc224ec37983d906c60d1c20a83a712992ece19e8bb297731f3c4ca8243216a266c5dc8db113252ee612182651276495c5dbd04b12991f3e686899b0d9a1f3c4cc864112d51f3e5d787cf1d0e1bf419e86990cc219e45d8899304ae0afc37983d907a610640f68aa0976334345d84bb5867a1bf480d4baf865e2ebc4c98bb317632ec44cd4bb38f9e3a1c68683c10df6265420a841b07b207c472489990d320c445504bb18d9a18fc4b54baf865e09841708bad13361b342ff85e7132a18e44b54bad9a1a0f0492b8f4f054d0e7e1cf8fba95e3176c57885f697570cdc37e8418974b01744e74ba38cae44ea5d0c57b1cb92e7e307860b1e0d2e761768cfa96cf0ae400b4b5983da023c0818ff496973dbc37c850e949300ec08581af01de065c5248076968b03fc03581ff1fad2cfe08581d9032d2cc62e681df1c4d1cd601d87349643103437648f58b3e23d258ec0f100ed2c6e28a855c9633068c9514ac189d6089c5604b158b4e44aa589c5150ab52bee57d8fc31d0d2bee7438afb23352c162cf880c96073ac457ec5591d6d2bde35986ab07312bc63fe824305620b82574c6570dfa0cdc34c47c980821f22496c0b1125921962d1886490eb169c43a4ad38cba3b2229fc65b0a7d2b4632c9150959307fc66a404381da010a563c0eb1bc923de2d188f68373196c0dc48598b3e2162562c0651fdd2b0e0ee90f29583183c7ff8272866b0cd419380e4957f09849414aa982be0d4c1b74aa18206404a1ffc31907fd2a7606f80e10d01029632980a5002e02c4130919e9537023404984de9507023c049859a950337bc6b34a7b89ca15ec9334a7982b60e62538c4c5220129b635686af023d26de329845b1c5102963298fd10d76005c130833325aa18142ff82e701221acc35585e900ae029486a89b70046269a535c5e714d31b141438996816f03d405b4a638bd211542fe4a2b94562cb2530c6050bfe17a42304a5d8ca611747144a53830606041554a498e921c4251fc0d30b91187630e86b6947b1b1431449a798ee269a51bc0ff0559053622e814c934f169c78f89a7006928d606790c694671eb425e4a3183e221f2515c563162128961a6918c94433a846ee82c71d9d285e22a85230a952856047809107a9284632985fe941f3b2c8fe8e92939f024c4e74a0d83fe0f42505ca0b1d9a37641638e989417282c16182c91ba1282e6e282c51d29281630d859894071ab44cb48f7834223da4f2c5c90b31277606685d093b748ec34c49d9a476254a4e8c34f06dd273e2138034856b192415a49cb8b7616cc5ff47a18d6a1acc3d0423b819a08ea4e4c3110d0526de7bf8508935f168c29481a1135e26d673b859a935f168c4908597095e06847bf49a98a3a14545eb49a7927a04e44cec19f023e05ac0e7495392a61a624c0c6c5129e1ada4bdc39902361ada4bbc5ff0d660db209bc5ff0d6617a42f58373026e00d24bac35106a600d20a6c4550299253e1ab894e92e3015c83d496193de28642b68a0692a713d4284494f86b200d24a0c4f30a1105360a6921706e60d4401a493d8b4e3c7c01a81390a8d24464888b42822b3bb476b83f91cf5044e08981150d6d24d62d38e450a8d24be10e9194925b16a487349218b461652488cb1f16722cb44c08b10921b02940e848f78a52165a469c26105c9233e1f690bc9177015405b456b8aca15ac5b248af8142009a440c6310c762a72437ce7f1db20fe477848658346166a428c2432349209e06780cd07e91e8621b8c768afb18cc61b456f876644f2297c30307e9146e1b0836c889303bc03b40ad889202b2259c6631e351016513824b1545029e33286f307b2029a0e3c63d038d0ea62ec88d2847703442e540ad888e2d8a053c3cf00430ac43fe40178752157c0538021015a005c60d823b0d6a0d141a78a8906ca04842b28bd90b4e151a11dc0a7004202b411d84050afa2fda1d4c0a7004202b400b86cf183502b60538017004202b461885690042005c05380ad0d9e30c21d2c5dd0c9902b67e180ac81b704842a340ad8042029c00b80ad074a036c35a8851180e16bc8f38bc1139a3b9461943a5814e005c0108b4901b60d541d28af481b7029c00b8021015a101428d8c06814f12cc06d834f014e2a3450a83551281029e06d86b5014e169c89686cf002e12cc06d834f15221ad405385a714320d1429740a78ade1e8425980db06aa209c05389ff1412145c1d440a7814e21922b7c5db0966036c1a7834514e6209c80a8a7e8967036c35a856f0b4e44b4367886f0966005c512856f0b4e036c35a85b690df12cc06d834f002e1b3c550456f8966036c1aa834f015a1e842b78a7915a64acc502486b8c7e28ea41fc21f051112ce7e184b2904f209c06d452f8bb622ea259c0170966176c06d83550a5e274c413929b142114be25980ad0b4e176c06d83450d6a22ea259c0db069e1ad400b852f10a22a1a06dc4b301b6) (ReplayFast.packedGroup 6 0x5a40cc0d501a6024404788cd10170fd41e947e989c647da3ccc8cd0f31129632984a48f331e643f4880b0bce35cc40c80d501920d0c4c282911a2120662f380d70122023c1ea86af067a2062405ce1d01aa24143cc87e911a60244047880b07a9234e04680911236196c469491b853e0a8c06a80c912360d0c32985ff0d6603540698091011e0fd41eb491b8122023c70e833d07b20f542e289151c92247a3f4c091011e38741ec87e918120f5435791f51236470448a4c0981aa241606983f4914736b4604480b99a61abc8fa89148fd338743cc86bb01ae03540698091011e179c48283f507aa340c357880b1032194c76f86fd0dda005c21c87e909aa46144514d118122023c67e83d49a171abc40c4d09a5ce17fa683c6530d31334e06a80d70d0600ac1478cd31a71340e06b80d51fb21a0432986f919fd334e3068cd299ff179c36086290f3e4a0a482c08d0122478a479ceab0c1a3b8a3ccc799119a33e448288890c7a247c70e888901aa034c0468019012200ac1fa833d23c22f1c144880b04de23cc0c08567141533f63578cfc99f3063c37c8091011e0f1436c86af07a9339e6c485f31b291e663cc88cd86aa28523ccc799119a03540698ce719a6183448a8e1d23ea0fd2669c0d501ae1a0c06a802b051e024c69d809119a6350c304890899cf1abc50a4cd39a6619246a147998f3238741ec88cd0ab21bd23ccca3f0f31235e0d882128f3338740498091011e1e646898d4719fe35242bd88d68f33334c70e80d300521e640af8093070a35523ccce1d11ae035c06a80d300521e6424d815f0d8a0e141c786270d023ee448d48d781a600a40af80d701aa024c04786c5070a0e3c3138a3d0d021ac42ce8fb911ad1e66466842309c6387430380d30052339c67c84a10f3240043b18475090a057c1bb838f04fa34da67cc42309c6181c0698029011e057c67c87690f2611d42428d150af635a2673c8cd1c3a181c67385791c3a034c014815f070a47e46ac4cf986ee0e3c13e8d110af634fa673c42309c6034c0168029003212843cc90010ec611d4244815f08ca0ddc1c791d704fa34f42ba88d699a7181c4668093011a00b400c808f19f2334c6858d070af613a40f284231a8a12843cc879b20023fa423a92390a9e12146738d091a0615042324d458126341c0468cd3005a006425b84b908c6340a51fc0d7147d345e14386290d660e525e3c091011e45aa466cbc71aea023c68b80911a8a024c6b780d701aa034c36083c511992f1e7118d77078a2f1a6bbc9050c6622226bac0d701a635d44794bc7811e345c0488d45012635bc06b80d501a63894466c6d90dca1be434085c90b3235dc5e386491199389606b80d500561b0c341828f1a7335dc3058d389c4724541e28d52921719644854e198cae3a9270ac5a508ae38645684e13843e05048b84e098cb6117476340f985ca03e405a4e078bd609645684a978696048c1b247a5a0661e92440c881152618d454b4e058b223dda116c227045a0d8a701c22704f1380634e83629bff12446604dfd8e3a37226fbc4d908bd37b607d84d921fd379635d86b90d7e2a6409589a29bb301842ca4dd18dc21b9c34c4dc5933604ac5f04dc18d721af406e4db98d7e1ae435e8a510d76258412592ad17d136de35d86bd20e5227e10f889e9b6b19e434c4cc58aa615446624af186262bc26d5c6bd21ad1636219858d096935e615d83d484d309a49414d7384c235c632d85fe941b07e450644b38c6e12ca682c0631a09359e1a483649a9f0bdc17982eb1d55341603280691a0934ae37581d09a5300cc0158025003a22da5dfcbbf2089349e35e859f0dd902de02680b6990f016c2a24c078cca193255fc65b157d30166438c05180d347632c860499f7169c2a54cef8742433a66ac6e9039d321e0da8c0698f70be413d4c5f89d6353a62ec0e900ed30b6278847e982f305c64381b518b9305e0d981af18bd303e60781b3035e36da607cdab036a394a604cc091b2d30366cd8e0103623822605cdfd03623812604ce07036237fa603cdb5035e36a2602c1b31ca12f4601c809c8eab00e43aa4bcd898a34aa5e4c23b01c92f1e6b9857b1add2f0e2bc81aa977f411c18f4bbd8846138c23a4bb9819a03842854bb180362ec23b6c22905861db25d9c2f308d52ec60188462975f13646404a258cb617f23d0c7a1079d266627b842d0901003e8848475001e004c7e74791884e39da33ac7910ce92656329915e88d737dc235495d8dc60b82335c65705c116d633585b4929b1b8c90d43bb877609941b685c58d5e1acc67786d886e30ee41b8442b92ea00d4099836e86e3194c1328fd10b8a17fc1b8842b00b604cc01a49298b463a923e7c6bf14490eae4ae87cf075624a44a6899b175e26544cc4baf87820cf45d78838932b1b8c4ca86670782495c8f986df0d5e1bcc1ec841703020f3c7a782aa975f1b7c510c181055d253649489950f9e253485a8998929b194c80c899292531f3c4ae8d0d133624a4329899312d62ecc366492992ba1f3c4cc8d0d1252264c49dc6590a0d24a64cd863b0d9a266a1d5c95d048625344c983ab176226521d5cdb1133228841d5899b12522a545db893a94430f0480c899a929b1b8c32d825704ca24ec5108347129a0e9c1f59175178e1052510c265258e24ea494c56f23e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x465c6c983db010e06642dc872a9c6f07ec0ff892b1b05388e3878e2d1c4534de1788d369c5b367c3bf80e101e243d403e8d95091a427c6cb4e0f9212383a714c07b092612346ca847b1b2d383e6c48e0f0efd36de0f781ed1b6d383e6b48cd1007a0ddc07890630e1e1cf47148d91070e360c7ee8e0e9c5307ec0fb8db79b6e360a6fdc1ff03e637ea712c4eb09ce365c45ccf7d1b31036645c81f101b2361a711cd6919a122e66b488b9010e383e6c281ed1bf736b46c348b999a2364c17e8dad1b0e07b40f98d851b3a13b46fd803d1b120a4445c80f11b1d37ee0f98d9d09da0bf403281d71fd603c43bfcd451b1d03666b481ff1b3a13b40fb8d8503ae038466880ef01b21dfa6d6cd451b5936de7f38d849b5b037c6c78cd11b260fe417780ef121236245df82c1058648c46c64d45852e364269bc687064522e604381d71a8a41023bfc5590efe365a06cc0e1019a036417b82fd05e236346c98d8f244207ec14b81868eff021c820803f0e17427c6ca44f79f9e08de3938005252108a6038809701ca4664174830d060636346c58d8f04561c2c13b80f10ed21dfc858864909ee3662012c2371b1a08bc6c4802b004a22e430f82291a6e365a45cc033247a365c2ac8d9d03fe22e26bbc1051b1d35be174806f012e35bc3038f4f051e363401782eb1b1e35d46c18559020a42e46ce4d7583f6057a6b7c0bd21f6351601e8d448a5701bc1c686b720a2046c78f852a9ad30a6c6c84ce7892612042128d948e17025c306860b1b2e425c6d042298452094607f8cd0845308a4121861f1b2e367c30380e701a200f4246807721f61c446cc81050e16363c161825119ce109c26284ae9a933f6c03b44038806368a6a3c48d1b3d35166c882931b11350e6028d888313249c0c4816982d23642493c1711b210bce17682f31b1e41746c648b989ea17220c4c15b02ba22e407f81889173057403683771b36316445c8cd103220e1c1c483811b16249c6cb84311ec1249e05f80c509c2122c27184eb1b32368404980e506163634115892704e934fe6c883871b1534f682891909a77360c0b78d9a9a7318346cf4d37a17224aa699c01104e934560bf8d909a17363c681c2a31b2133e6161832099a70e1c6c8458d89f216321c1c3831b21333e7be8d96999302249444cc584f63fc47f280012521328e30784eb20021d8c23a801304e532865e68d94993b42e4641c0971b3d13de27b80710c1646646c6822b1fda3e147f282c30e1e362495284c51b2a43d46688c0585423642493cfe520c1245e03e8cd0921f3f7c6c149098526364247fcd9102da05c4668848b1b3523e62758da1217248b428290e491a7234c0b48d8691a707648c38d84918b09cc6cb48b982da364245ac655243922c66028dfa913719f4157488b965a25940958a4c910b333c663860f1941220e07491c882a3016c0a8487f99f20b9243dc1e11fd21d5c869819690db320c6628cc290cf219c305860d1991219e65186091939212e0ac811e908b015c6db483187aa07dc1e7480381f6136c4a047f18b8e279407247e38be62da23ccc6f9105d19fe086908e88d700cc23240d58bba476204bc819012e11ac32986bb01ae035437e899505121bb43418edf09aa410a24fc33d055d11ae00c802b0fc62f1c1378799118a19fc31f86310126024447c87f110264acc125888310760d8c1b491a5075a0a1c1a4834b00923a447498e9b05e6127c23547e3812e0ccc405467f8f3238c443d4097812e23fc68a4189832243740c44097918a34e469b867f012e245c24d88031172024c046802900322f1c00b883102a21f8c04d8cd2812f212c04b482b850e0ab204bc909118a34e445a8799012e10e42b28cea812f179c04b8a231056090c82588cd108919fe3cc8d030cfe226c4428d39117223143cc86390ae2243c67585e708722f3a33fcd39118a1e6432086350cfe219c5e38d0b11a621b443f48678f321904433484b924e387233fc7990c8234dc44580d501920d0c4258319178e19fa445cd330f3119fe3cc8d390cfe4494445467f8f3223146858401040618d43208d39011a023c33f87d98b52074233fc0d701aa024c014801901220544436867f11621f640958e0e90db179c3e08bcf10da10e479c49098f32245c31a89089a73344406b80c90a1534de3cc8d37110a18d455f887e9a6f1e6431c8641157e243a699c6410fe1340e48b8641110523e63cc8d0310f618e447c48ff8f3218fc32088fe9a2b1e64442863b10f5344e04d8f3a918b344c3cc8fc31189344e06b80d30126023c50a86b523e1344632c8d10981b126c88646d18da23032688c5a508ae2a6a685c7991062190440947db8cb61f6a67cc019005633e2681c7990c7e18c443f4cf9866609ba4f2c0d701a6024c04789e49227244c54d47998f3200b47b04cd382563662604c3330d31246e32e8f5a8f332f1c4668798920b090c16f480b811a02448e8479981221e6406a80d3011e202a3ccc79919f201cc00c802b1c3a0efc1ec890508120abc48d91e104de47944ca491b877e1e640398e1d19f2241420482af01aa00ac156828f01ae0064048808f123609bc1ea85e71a15246e06b80c9011a024417189158cba1432482d13d123e38741ec8091011e0f5435786b31c921bcc762891491a70efc046808f043e0744372841b065e) (ReplayFast.packedGroup 6 0x1d3c6c785b904e608dc668474f801e360c0638d8b1b2209446cb84eb03c2187404380650e5e3f54307829d24863622383c2511b2e13ac0078d8303c2187404380c71b16183c7f8461984a2365c0078d83004600a401280e701ca13cc49540c784a2365c0078d83004600a401280c701b2363c180906f1255031e0c986190e0e003c6c181e1010e09446cb861d018e36846c8829b1b3e33443049048818f021c0078d8303c2187403281930c321c1c0638f83020e00bc187828f06ee055a383c2511b2e003c0118029005e009427084eb09d236846ce830f051e03941ac811f0a5208ea30cc193001e094430c800f1b0609446cb84f50ed118860078d83010e0784083861d1589186653689490c461ac408f461786060c246c78d8d01b2332230acd691b1509d60078d83004600a401290bb020a364c82c83791b150946278803108f108a601287a8823735146c541178e961d8c115806786f209d2007c03104a2368408d8707001e09446d0830f1b160c2c6c6822b0c3a019c69c827680cf003c1288da1061e362c03381171b0a0c146c780d90452038c043861d020e00c43b087630e92340c395411b801e09446d0830f1b160c2c6c6822b060a363c06c83111b26038c08b8d850236046430e8c590c0e18546cb8d3b0e9e09da128c00f04a2363c17f83011b1a362c30b87610c32181c7f646198c2e1d8400782511b1e0c046c582ff1b1a08ac462800f01c600c42404617822e361400782511b1e0bfc6c683011b1608ac11480e30c3a041c0188ffd0e920adc0cc864919c9094630b8d9704a2362c00780e300620a14240461784a2362c30b8cd100c6045c6c2800f061a364c06c8229010e1874275872f0ef618641fc873c8c33036469b8d9e8c2f003c1288d8b061a0c1c6c68d931a2a361c1fc80d90eda0a546c445b981b2183c9238d4284a300c430b80d90452019c08b8d85010e1874395800f01c600c423c8d9711fe328a114c00f01c6033c08b8d850c3a008c01480bb018607940ec81e31b3a361c6c990b91a2a0c346d08cd11b1608a46cb8d4718bd08a601282291b3d003e0118029004a234c0728999001e368430c81171b0a07641288d8b00ce045c6c280870c3a00a4011802511a6039407380c71fd218846cc8107006216e263dc579096918860078da109ce00a4011802511a6039407382511b16045c6c2861d020e334c3a1400f8052008c01288d301ca18846c9811b023200c462c89c90d02181c30a8d97001e366428284ae801f00a4011802511a6039407382511b16045c6c2861d09c631ec47f800e99a7019c04381e5018e3fa46f548d391a613c42798d971b3a334c66880ef1b0e05ac2a78d9a99a713c438548d38c42364c6698d91070a234a669c4ef022e3614043861d09c209446c58067018e3fa46698da10e5640040838d991bd6367427e8d970c1e108c47f847499a7041c28084fb19a6367269dc1e30c3a041c0188cc91a0706642718ce58af212d46cc4cd39bd63662383d23d1b2d188608b83d902320f4230cc0310c2f13ac7b08d9684a3334c08d8119005e316414782511b2e186431086b684a3316408d8119005e0a3c30b8da10c0e045c6c282511ad23344275810709de13cc6cc8d9d1b3e108c24684750f1a1d246f54251804600a401280e504a200a4011802501ca039c62c811b023200bc14786171b4213ac30381171b0a021c30e8ce51a8e1c1a672c029004600940728c7b83b226660818d868ed300942ac87438b92367230fc0ff19a2123403e461d8e8618746d082f10efd187627a802905d2008c3a180310036316463b861f0d06185e30b861c8c3f1d0c1748025023614a46c186830c3e365c2ac85cb8b9636723a1cd8b00460bce17d8da1004a13d417941e983d2077c6c1873d82d2361a385cd970e1636742a785591a751c5e1829012800f1da47f287930e1e11d4003807a856b0bdc15a470b89e6075e2e48025804a363c0eb8d0319a1009607080cd0a1e1a140128d8b03ae33446cf8c051b12089c18982a71a2a361c0c2816d1b36360c38587791baa364c0ff85511b391c2e0128d8b05da03843b182770c0e183418fc47f1b2d075e6cf80251b16075c0778d8703de07b40f88d831b0a364c1bc8db70e861d147c180051faa1c54714860718f507ee349850e83af0c7c0128d8b03ae07ec6cb860d091a003c17c8e371b2507ee7be8d990e2e367418f80e103f601e438541fb811600946c581d70e1e1c4c3a38e2b1b2607ec0fb8d831b0a465c91b431f817e1c5c6ce84e51b320c7c2498d95098a277218fc0bf0e2e36742748d97063e418238bc0251b16075c0fe81ff1b063fec6c9431f9fca1d1c06280251b160c7c303827704f6004438b8d8306f2364c0ff8d9d09ca22e238bc1d701c207d40fe8d851b3a13946cc842d0b73431425a431f817e00946c581d70b72364c18f8d9d03fa3fec6c145b983fe367418fc4e513323662012c77f004a036607980f11b0e3454668402581be364414d829319a2362471687170ef600946c980d91b0607bc6c38ce50eee3634160923081b3364414d80251b260bbc6688e2d0e2e1dec6fd8d9d0e26018c70782931b12388c3a3873d01b236b46d08d870b720c7c2ac82c31b2e3d4c6c640259c1e07ec71b8d831b2e03646d080251b4916e60eb81ef03da07c46db8d831b0a)) (q (ReplayFast.packedGroup 6 0xe241c08d8b1b26101c17681dd0c0e3312003c0c300de365c038800700da362c176806b19a20364031802509e2046c6cf809701ca0c2c6c6808902d21cac66487130c0e43d423d8d9482d3046c0378d9700e213c40128d9f012e03941888168823701bc6cb81e9023636646d0806f1b2e13c40128071030605a48cc8d8d0c9201b46c5822b000e0bb47f687611ffa0ada0c1c11b1b32022c0c1806f1b2e07a63038c2c8307030c003806d1b160bb40358cd101b2018c27b41699b2613c401281eb0e85046e0378cce818701bc6cb80c31b42139c45c40c382363674003806d1b160bb406c806b19a2030c0c18d9300de365c0388c9c8237001c0368d8b05da03640358cd10186060c6c9806f1b2e01c401284ed09ca36846cc83111fed030e007802502d101be08d80c300dd05a60c4815e823701ac668800701b201b46c582ed1a7208ec6cf406f800e01b46c582ed00d6334406c806f0c0e367c11d80bf89d2008a037c00700da362c0358cd11b3e18342468467173a403c011c0231b3901b603783071b1a0c3c6d0800701b201ac6688d9f0d0e24246c4900900da19243bc8d990e262f3487a8d9480df01bc0128ff71b32046c05f8d96823701bc01284f1023502fe0378025017e3674279811b9906039205fc06f1b3e001c0358cd1004a025c07284f51b42182417881e9206901b61758cf8800f001c6c74013898a142a003cd9f0236001c04b80250c1618346d08d97060a1fd2003c06b19a2001c036806f00e2360c05f8d8b1b2e12340b4822910860de46c98d91053a362401e80770e1e004c1138da08453001c0358cd100e2365c246806f1b1601b405f83770452362414e8d9082d301ac668800700e2365c246806f1b1601b405f8cfd02d20ddc3628399053a3624114ce03007a35220b4cd91000e05a4038806f0c4e365c0368d83044f100c495416980d633440378d8b00da02fc6c982f90305001e11b8da1012e01ac6688025044e08a46c5862702d2416c0728d8d000e0c0c0448fed1b261d8c7f2870f00fa01ac66884931b2a42ac7128e2b1b3908a611b8da1012e01ac668802520b208a46cb848d09de366421181d70f261c641488d89007a01ea114c301012e08a2113c11b046e368404b806b19a2009417d816920b603946c680071fda3f9438782271b2e13ac11d422780d63344673822682d30bec04b806b19a2009407184e102d208ec3d48d9684771234380416980d633440b480be846f025c0128116844f245c035cd0b180a367c11b8da1012e01ac07f80250e1613c40728d890c2a367c34382e901b234546c3860b044e09dc7c2876305861de46c68dd50612364a11bcd9f012e01ac07f80250e1613c407280d91a2a361c18583111b1a364c1fc8c050eda3622009cfe50f1609cc00991888307360c0f3890e82d303bc39e40bf812e03646c7802500e6001c3d48d9701de361c6c185531b36060c6c8400799a203646c780bf060a0c0417f8da11b1636343058fed02d2365c246800682d333440778d8702d2360c06c8d8f0602362c1818d9306f20c146d0860b05fe36347f68fe50e1e1d947c180bb02ae000c03d8493215236520ebc48d231106660ef91b8822f041438b40c79ff6362a011c4e103ad003e1288d97018e361400784e909c636743da8d98801f08ec6c581991b3a09446cb8025001e036411b8d8f01c609d418282ff0b8636846c6860f04fa49f427d400f801e360c0cc8d9d004600a408b81db1b0e43e40718770822f08ec6c581171b2609446cb8d390476362c0638d850c3a33241e58d8c822f09446cb800f1b0608ec6c5837904f6368408b8d390c3a08ec7f88d8a84f709ec11d8d8b04a2365c30e860f1fe206646ce80c71b0a008c01480250116366427c8591179109ee0cc8d9d018e361401280e304f6022c9378d9884f708ec6c5800f1b06019430e872b0ec609ec6d0830b1f9a363213dc2511b2e1874307827a847706646ce823b060e36341878da1011218741808d8f01b2003c6c18065061a364c0f387310f3a13ec07180250b8513ee0638d8504a2365c2bc85911b96366225ac4f91c0908ee0cc8d9d046e031c6c282511b2e003c6c180650c3a008c014802521f213cc6c380e503b6170c2c88d9901161c9c387861f1b3d08de0118029004a039c7eb4117818e3614018808b022e36620ccc00f1b0609442ac8d96822f13ec0d484b4818f09446cb800f1b0624ac2dc8d93005208dc01185cb018e003c0c98a6d04a2365c08b84e31b3223e43144117805208dc6c781170046009406c861701ca003c6c181e1010e019430e81070e521d240cc8579047516e611b8d8f018e362c0078d8306f216e211bc2371b42008c0148025060a417c30bc23709ea36822e5c2371b4213d401282371b42363c08b8029004648ec07245b9822e03640638d8b0c42003c6c180230052009427080e501fe040c66887a71b0d045e06c82371b42031c6c5800f1b0607841288d970c3a041c01280e306220c2c6c98d8d06f2045c310819909d215e42e54237818e362c0078d8303c209446cb861d0c1e13ac11b85b91b1e036438383790c2e364a2dcc23701c609446cb80c71b16003c6c181e1020e009417f83031b1a364c1bc85590f6236743b0874921b2066211bc61904a2365c27580c71b16003c6c181e1010e019430e872f1faa) (q (ReplayFast.packedGroup 6 0x2e1431e8c2684470efc1114b8b876a3e8a59fc20305110c7e8c3831e962b19646784ad18b4e1532117c5eb045e17fa2b2c5690aca27fa562ce83186249dc61c48a9811e22a2561c5b30b7629fa546c6bd01ba3332536c57701ba3c3a52dc2c31b8514ae32c9282871b0e344cc852a949302140458dae94073c7c2a549af935e15642a88f16935f3c642a98f1c89d701a427590028ef31fa42a4439981261de41cc49998d6e1f3e294852700691de621987ce8e7b07c4112437986f21ddc177873d0ef125ee06880cd0b9124d66df8c22925706a4294811e924f02446914917819a038428749158d7a430a487c0610efd0e3e1c7838492133c545cf8eb8920b00ec077906291ff041428748f98a9e154471e48d78d5e1acc31248d3816219745f248c5812a241245cc4f50a1d22d6130833311aa37b4173489b8d0e0fea428c08d05bd210e0028f0e9067094c12f803490373e3c0a842f9984227cc61242f585f20bd4753480784c223523fac1191ae9156e28e85bb0ab51fa609a814500691d060ec874089f7167c27d400b8206002a3d8c1d914911da601787688ecf1ac43b347a789c6499a383c6a50e0d07ee08281fa89ef1bec27b42518dfa094205fc65d017d001e08280068cd716944194337866e19aa3cfc03918b91e4e0d78b3e8eff167c89a4237837e08da3b6c35912f51da600d89ae8ecf149c5014593828224d2268c35709a104762c9811c8ecb1094217854a8ec716cc5b9474f91360ab23a2c0f721fd1d0e02c8fb48e8303ac46b473d8e821d8c69990da88c70b145e8401389de004a214c051175e13644b8826108c6117c2148b148e6303b4856471988161bb238bc5911ef50c2e185911c8e1703b47fc809c8e0f1aac35981b08cd318c45c74317862e19a4345470186261a3a30eca8d0b6618742e746218cae36aa30fc91b002d1876546856714b50e561ca8ae88c331aec8f446178d824a0c14992488c2b0ec42984241851a09022e5d22f216e151a2e1c5e715a116e636085e725061e7c4cb457d8cce1a2227dc859179a44d227bc6c11f3d139e35d924c801713d4005439b8a2a0e6a270c65b065e4a72063c6fd018d11ae1c28f4f079d101e02e840388d609ba1f4c3e9186e19b461c43e98cca199c61a43a3810a018c074927a83f713d40fd4399874610ac0a18fba85a3026c168439589ea197c89e810300150e262d28544870f068c5334385861a0a3a1c1c1f707e908ae1158bb287030a4434c431f816e061a111c223063d0dce2e683fc867738042fb400d801a189218fc33b08350c1e37c8c0885e702541628a0e856f10c423c427d805e00cc790890b08c909ee02d90b284ef042c39a427589ca4682029c1d100a6073a139c08b0fd1034e06480d30449097639689c9079d094632b8d26847704440d54237822207b40d5422980a602d20d8c43108f900160028cdf036218fc31c8c2a8363337c61985f119be15f2022c04501d606c48ce8196844f195c45a41e98a4629a20f3c15d06aa3c2a0c4c6010d660dca0c1c059009e06320b4c25d19dd046e27784cb096103ee04984f92359039e371841481b316cc5fc40cb8b662ff2063c3370829031632b8914818704147b640bf8b42472a03ec35500cd01c632d860280df1b3c2af8b1480db10e424b892c80d70b9c21c885080cf45144328a0d1035015e0ff85c8806f197400b40258dca1b8c26f802381f602ca007c9cb0de1003635986ab0729002e18891ae800f0c143498342800b2e2c6f48cd71731000e02b89ce800300040028d8b0006364c177877e800700146c58d4500160ddc0028d8b00d6334400080c5000e039c6c782f105d6000c6d08d8d1b2e367c7a78d6f0c0e36647d08ca0801700946c1806b19a2000400380e700de363c17582ef000636346c98d971b3e123403e83cb0e1e424c6c240058002001c06582f2800700041778d9305d636341788da105da362c1c18f52800300040018d99017e333a001c4e5004500060338001000a362c005806f1b1e00946c1800701ce01ac66880631fd600dc001803f007a2b146ca8d8906ee003a002c001004a360c003800b001a0012033c007004a360c006c1db1331001600380e701a201ac66880630e4e1cac7f5870f0ec6001403e827708de181c18f400b8112021c6c683cb1b0900060128d83000e039c0358cd11b26079c063877f000e039c0358cd1004a360c6c981e7018e002c0128d831b26079c0358cd100c6001c07380010e4e1c3c0068d9500ce00dc01e8d89001f08bc00380cf019603240358cd1001e0a3c3038035139e10946cc8d97206a367a033c0251b06364c0f3806b19a2018c00380e700023faa006c06b19a200fc03840019b2600946c18001001a01b46c480710e1e3f9403389091b1501c600380e700d6418c668406d800e364c4cc806b19a2021c6c2808b1b3200040128d8303ce001c073800f07f2437c82281ad0e2a201c3ab8d9d0b660852005cd93000e35dc036800b06ee00946c181e7000e040c6c381570e8a1d9c1f4406d86ee001c073806b19a2018c08181051b0e2b0c6c74025801e00940af8d3f00da365c69c806f1b1e0bb40358cd100da365c007802502be062400380e711fe1c02037c105000d01b6493800f004a057c0c48377000e039c068806b19a2316408181051b0e06446c78387070a) (ReplayFast.packedGroup 6 0x4ee27d813b1c6205743648d97001a320c26788490d9e157c3d6814722da0c7e1ef8d46829b025c0a68a228277365c09d8e31001a057464184cf077e0c7a09dcd971c620574641813b09f7212c36785691c62090c27d45699c62365c0ae8c830bce288c941845d08aa1bac2b481891019212e6cb8e31001a057464184cf10932ae44e08945155a026c25f9185092e126c21c8ab117a214842cf859b02420d460c981ba82bb05744c282651c62365c0ae84cf130a090c76f8439014a13ec006835089f7412c6914351938225148c28aac82bb38c46cb80170d9e0d4427d882b1f4a0572415cb0907be20aa0aece3102ba21241b9d25307be0dca424c9e7256629520aec9d525660572415c96d1ade2df227dc00d1e8d0d466cb8e310d9e157c5da83d90dea16ac27d87628503197448a4189812e1ab4140413b812e06246bd8fc908aa0d4409d431f8b4e050410f81d5063e073a320c1a510950e5604b83948c732124312450b82ee05f420b44d188a62f3a146c5e7249210944cb41e98cb2362a0c4c265031100362858bed001a07a422a8a6b0c6a190426841e9801a0a345f6850b0c6a19040f484d199b6205c5bf41e98d76025c36285e7050e28740f48a691f2e17f492490e5153a134400f84770dd60394501830502fa05ec415450b851a142c31c8b950cda205c5c1450b851a142c53c4beda24a2fb432086350a162daa5f6c28d0a1644945f6863916dd366e3e785948a170a3400680970d8a0a1c50e924921ca2a7427f80e5060a28743628287249213fc2f38097075a0d6415389d9084a2f3c2854d9986aa25424ecc26704ae00d24c0d2831fa2099c01a4189812e18040c485e90bd604ea286c0cf01c6143245cd0e51171152e00d845d1b22298c35d80970bfa1ac4355854a8017002c20d428d801a194c7e88981051a029404b83ad13b2365c5318a5d19421fa44a7803502b6047c897818b031a02043d74d978d92390a4ecc6530dfa0cf44ec89949b2b39dc0304d9393ba3f023bcca63012e17f435885eb0ef1364604b86050bfe363e22e8ce69b17025c302845312152606006838d8d92194c1c68e42818f2ba400580c6871b025c5318457162a17f42f587e886ff141428180e4851b1b2400680a50ca63b7c4c28d8b00ba179c362809706fe298c4cb828d13010dfe02e85e70d8a1aec04b8f2108c2454c2bb842524920a547368f73071a0dfc0c64d8b9b1600326c6c0d101c208926c5cedf0bce114c53440db8d9e1a841b2855f0a26036a6c3c63f1c3500366c38fc3001a18e45be4d89841a237e2d985d2837b06f446f400d9b0e00347e18c149b0f0034318863f1a291dce1f587729b0b16ec5fb40e78dfa039c34c4d838d7a148435b49818d7a32844c0414f85760b8209dc14f027535de2d28d690a8e151422887e89ad316942918ca10fd211642a64c878bde321a6afc5c903f2166a643c6b10bda1fa42a34a45990e151a3a1c6eb0dca1a622a5c7430a9521ae02e8ed282bb21ac522400d801a0a1c362815d07b21bcc33086250c4e17b47b04d17892e1dfa1c9c5211abd05761d682870d8a025c8108d170726235c27f815d0cf203946818081105518ee0ff80e4837b06f4928400d9ad218c431d800d14f33f0c60f400d9ad218ec31f8b83050e0eb4006413b827600d21acc35914f10036362901d102e19841ec800c9abf1af46af909a8a630fac1d385309adf3e9c5844d699f8635a251eca3d086229a26b4cb7d0c823062641c6cd190618ec57d4b598b522d626a4cd39251d351e37a87638b761d8a3ecc0b10fb1351680e8b7c9a8719945784d3f8a42167c2db4d3d94b234ee95989ea872b0efc1ca4d3987b22ed269bc621002d34ce8258aa49a473f0c52a4d159f862dfa198c32506620392685c0cf1ed52bee7e18b828ad315a452a4947928e1dfa140cca10502265a0f4c6b103d10e3657d838c94072bec501492795f6249a454cafb1151266657d89988f9f2bec3e7439995f60e623bccafb0ef11d0e57d874290672bec41947e995f61fa2005cafb00150e5657d83949a072bec81340fb95f603ea13ecafb04f9212657d884899f32bec7fb400395f6000a678cafb1a792e9657d8ba4822f2bec08b498195f62602673cafb22711fc657d87f0916f2bec45b47a195f61e8219acafb06692a8657d8aa086e32bec1b8442b95f610aa497cafb125d04de57d8136934f2bec4d349cf95f6273a467cafb119d24f657d893c92eb2bec4ba414d95f605324a7cafb129d0d8657d836098ef2bec63b4ce595f638ca485cafb1215337e57d922099a72bec82d4cd195f64662667cafb1bcd0ce657d833899932bec87c4cc595f642e2651cafb21750d0657d834081cb2bec072403595f600d2650cafb1e3d32761a783b91e51320e7e18b7c98bf3f0c4f34c5d82563efa5accafb016245c44968b5903a50ade35f834d056d3166125833a986f197405882e495e32bc43454b19952a2ab2183c657060d219658c886498671ad443240ad96e202b45c64b579266092c4b64a4f8266146e57d851a92cf293c5ab812b12cd0e262288388896717742594c09883e113a602c5b31e192fe633687fc97a3167c8b44b1d9fca1c3c58e4bc98af2065a4d7c9af1c812ece058865d05cd2ebe09f89d0921b26bc71f42218442243237bc05b0ded2e7e2908f50973b)))) (q (q (ReplayFast.packedGroup 6 0xd4c10f84131aea062a10dc129046e1bec10d4237846e09ee5c58576846f04a409f889e8447169c2d4845e8437087c09f832282532e2c09440c7818e36f20c6cb91134105ce2d284de8287343c3f541338266182c3068f0882673ac43048eba8253050c1da812902e60ed437e87f513a104a61da8143093e050c0c68133076a1bf402c836b1f922ed42b7833d04460954101821b02ee0ab487180dd046e0e141c8890b056e04a40378a81069908de5da83b5067a0ab4186856f0436095437e822306d63ca402c8133178e0d840728f8b0cee08dc3a1827a831b0ed437e836f0d5e0ef4191821b0aee0632191c3b50716105a063d1e1018d05ce1ba8173227906367dd818c86073a446e382c71d4d08562638d4081e303c4191904720c5050e1b683bb076a085442485770286142c7c38375178e05cc1b887a112ee1b8c20b841b06060a6446b86811e1e30e45cb863718691e861da821506da21241dd85771229142e10a836d0776099446b8c3117e620945cb43bb876a1b7c8f9817b1da10db61d9821510920db41dd837502420dcc42543bb842a21241b6857704ca2b14485436d8766085437d86df23e6482492b83bb0d5e0db46f882550a160e141ec8313105620343d04915958a3c3a0c6caa90319242e1d98f0e91af0ed403786c914d908561b983f704291a0646b8cfd08ee1a02460c4f111fd0d3676e8b84856f0d3435f82b708623dfa1c5c36f0716061a1c2c2ad070a105245ccdef1e7d22de2ac8f08916b16cc78247eb8fd63be243fcab70c5e2ad23aac0051e2908561da82150eaa15dc06e88b90cca3c423aacb9916c2309a10ac3b50dbe343410a40cb8b76032a10ac67b10fe36fc37d83b523e61abc7c3836f02ee05ec0b2841b1d02357471d900501de076c6ef8755042921fe37d8fab24ba142a43dcf091d76183478a484b9f7e2fca424c84916da15845c048498ac6159c5ee482ba03a2e02406c68f0c7a18dc61447f582e647323f5cd57090e3c0a3d0d01d18451de622385f59d1a17d23b4c5a309cd1cc670a8d1108ae169432c8a1717ca01545018e0700451b5e29086d7084e166a28fc5771d690f76048808d05c90df632b8091011a21fc17142b38a3e44647e9910d05ee0aca0aac3dd02aa0df2380c45717a1053e01983331066195c0a746d78a4226d447a467f91d6444c3f0466b9ef601820a5c14b0272339a180c701176504de13292050cb617fc359813682930c041474137829204da334c4571a39190623e842f0a890a2e1a7828a834b00a40d2463586ba1902231c0e908c509f6015827c8c63134448545698b46458a2b2c0310ed113462f484d08a97021c524438b87161fd22a4c5230cd509ce0348272821b043443d452583c619fa27dce1d0f410bce18982f284fb007413e445d81e22efa21bc56512c110ae70e88b6872b10dc3568628871b0d0c157427b8f9e12ac664859482531afc13d812921650e0e042873086e30ee44ba837086e701bc3664371885600bc28d431f85b645e2145c3b9149e27420a1c2630286445a138c12117a109b62d98d8484bf069c12985990d6a2832129c1a70b350696018801b116e339415c81a501c9093e030859881b316ec06c414783521faa09dc35d1255039e19e82af055a19f4187830d01cd036e1a78f8101b60e0c7c540db869e3e0488e83ce80171d0c005907c80df01bc09d86c9000a09c406d413b81b6051c04b813a828f051c03780db04be093c8928fa516d5093e2ee866d238209b432641479b2e036c12780970ca6298c52e897506e104ee1328a110d660dc206dce3100de036c68a863515f5036e06d8e311a45036e7188d970d7a01bc09d85a7028e029412f8ba305160d1c12985dd01b50a2e0068ab50c622ada0a3c017027704ec0c4813b1c62365c037800d028e0a2c318839510550a2e1ca825284bf01bc3348b8884a72dfc585815d86e61b3a09dce3102763f0c5c0413b9c62094c0ae83471b2e04ec367836523fe157c0908513209645b42a4843904be317c14586d711f90a2e24d8fc316e5097e7e18b5a82bb0034718815c84a70e3409d86311c62365c0068b89156a0d1c1298b5d23fe27dc2898b0516e9094e4e6882a827738c46cb806f001a2adc5c789eb12de0d1c09d865304a62d7c367855f06ca04848b68b770ef2126c21c92ea84a700340378e31071a04ea127c06f2406361a0a6c65b0299062632b88b4829b2ecc17380ab14c104ee55b8d3d170d01be0378c9d027501be7188d97027605340c485a7012e01bc121825304be3284006824f101a348a127cab5099a28a2037ce311b2e04ec0a6818919060ccc32b809705c20b9c15d80ab194201ba0c4c5a7012e196c0dc854b14c6269a0a6c13b157e05320aecfc3156505360068d971c6204ec0a386c9029a0574367855f0f5a0c7c92985ab128d05760068d970276053404b85a50d9e157c643815d0d5a1ad429185250a4235a44cb82bb051620c4127415d8b4a025c2a28547148a11443f48c7705760f3c41883f5047e038c23c414d9c6204ec6418d9715d22734330867720863f1c5d54147990625145598147154a08342e985ab0b5e243c558414784a22ba45588661118104ee7188d9702ba320c09d814704ca05320a3ce31001a365c09d85a702ba320c2f38d230d9e157c7a3880d0282148c568845d0311) (ReplayFast.packedGroup 6 0x154e75884211efa3aca0b1c99902c6428c4a08eb11d6e154c2ac81651c5d154e75b8eb10a9e3ad22a0c5531d61058e25b816302ee150473541639d6a0e240b188591501154e2a98e2e95033d8475885530a9e38bc75b81fd1ec5058e1c48eb50b4a12dc26c84c51d662a040b18f6115192a4e2448eb8951b38bc75a85531d612a066e38999193634d45468eb109161e7c38787950f4e153c2bc8a80951b13c46794a818b823ada2a0c52d02f6150469a8eaf110603bc01f80770e221d64604844f1d6210747b04a798582005a53ac0971d7129b63d88e5c94d7076c534c16f1c5d298e2468eb89107124c75c40439106010c16082c51d220c2e1858ea6933303fc08282ac80db176c03648d79a1a2f6a35bc67b1e29116e26889d90c6108be32c86c30d72486c2f3845b11ae1adc4cc822f0ecd0f762b18fbc8373298c05885a90cb609841ee90cb0371298e22985e91449096e106840104b63d1252ec6ef0ba5226644c8a0293af0ac41ec89d6949f0ff41fd8203062645c44af8bb294930ae41714a4598422d845c94a319d7e193245bcf13116e38ea486c95502562b5a47cc8f912192876279863a823f1ac4359811e93d7066c92249d193a229643178a5693a318f431b8a9290a3214454c460988d2182414c829f02663a8475c8ac11e2918266ae86091ab526d61b98afe935f15e42e0484381ba15dc42146df978a3bbc5e546cd917226fa20ac6cd082a01bc5cc46cd882a1b345cc4415882a2e0c2d989af07b21b0c1e28355072e054c36e855f0aea2c6c5b7441595761b7c1898415161e494c2d98b82882b0f1437d841507b226be80e8b828dbf2aec4d786fb078a1b7c2af889f170526be80f8b0e818f0f04063483981ce1b7c0c088388fcb1b043f249a78d822402415c3c51055268e514824b138109ae13582590069268663b83d6933b01a404584e30e550bb61768e20930f0dcc4e543378462036c137402199c6090c57483370cc200821b7c66306dd21d62ba88750d5a1b7247cc8f9135d261651883d0864719ec2e089cb064525de017801b04dd25d62e0867b031a1d8c7894241857609020dcc1b9006a09ac31849618d623824650494f8562208a4a3c5611c9924f692c84129257194c7e889b709a200d2485cc03121524563628edf050e0a32485c4d10fd22c520a5cd8f02951db636186d90dc6486c94185e70d720a1c924876d084a276246bc45308b6253a469c2b110ed22e6503812b126101b6912806d0c95227e2d98edd221e1bd21c5c38b0a0d21560e082e290a32a8c3178a9e80470154011484b8ada3e42424cf7d2152137a0a7c14f006920f60118172905715d47ba460b8c162e12406c57524f11de612587788feb024404682e28fdb0aec69447eb803200b42328a9a8fa3024442847a5833e0f523d0c18102f645c23becd5b06d637723bcd2290bed1cc60cf8131039d0d5e1df83568e034acc4ea46d78a26429a365c3d9251d19de2ec883c8c730efc063414f8056053a2f7c59f0dad09062f782408c1b0f141c843898a460e222b7c0db2135146e35c8a8c808b0764022450d879634aa1a0c341119e105221bc08f01261662218c9cf1b350ef606e85770779105e2cf841688371fa45e8441783521b5a1dec3ad1e1d0ee684883d086af087c20d414b8d62052c67d424186ae09021d0c2af14c20144302439998ee169c49e8ca1006a15044ce436b8f4a42921accce713310d4e7df8a06869f20c40d5431f80aa0c7a131c7010e61095660d89a3041a2d22087c1050a11036e35f80db178e0d3c1de83a10d8a0a1c96b8fbb19de043c12a8cf10a360e64218836a847716a4469416986b218e206dc3bd02d2005c1de83a102d2036c677826304aa3eec1a78bc704763e2c20885a10f9e044428d84a90add099621b8a070ef2287a12dc3132581036e12d83b901b627440908f8104ca0d3c794850d02523e2c0c98fa50a0e2a5420b89510cee1832056c35301591a0646d8b7a8cef2fbc5e287d1184118363f68be88c1718cc61045ed981e302c000456f8c361652286c3bd0a170034366449f8bb2184a23bc66714e9105e5a989ab10b6309211dca670476104606f82bf10610ef61dc80da87772e5c5b1849b16f50ed688e83cf10620fd21d9c4f123750e7e082877d10aa0d0a1cac563130d0e462ba875a871739f426f40db975e036a1bac0e324fd0dc66318e5886df18bc578436b8bda0e521a6c30506850a2e50685c881b70dc41b58bc70516327409480db00620d3c1a685a10a4e16541b785c886e30dac5e3828b006232741a7812909520d3406dc0df01b50dae5e3828b0066274464e834f02520dac1b88fb90f321b040bd846b06e90dc61b88081193a04a41b7850886e32f1c1458033069e0dac1b8846b025232741bac2ad0656036a1b8cf81178e0a2c7d18c9d025215dc1b8837508ee036c067850886eb189c14a8d9313ba22ca1b8c67901b50dbe07180da86db45945be436b993a04a428680da86c319945fa40f981f20b821a9c35306c22fa20a4c2af02920aaa1b0c443088e2f021a9c445088e2e9a10ac597042a16721a6c1ab10f90c8e1f48f12856f0c3415642378b8208da13dc6cb0b2d08de4e58f0c84371b9420881d080171bf4005413f950237bc6b188b88253086c1dd812904f604fc1d9821b02520e7c1ba836f053e)) (q (ReplayFast.packedGroup 6 0x3aa40fd860882af13cc0218eb3008a3ac427184231d5e05743a9873f0e22016c706804900d2022c4cc80771a6a29ac39482e902de38bc084815702c602340728a1d03f23ab472e83db2015058e4cc84f300b63834757804900863acc0228eb109c6108c0ae871100ee34d40b78e2f0a12143c32a84b71b8e137c0da81db0b521f04292416180863acc0228eb10846138c3c6815d8f2e010c759899909e6142425b89af0941011602d8999008901e66af85c0808b13f4284850f08f242bc2e085a10eca25042bb40439efa05746e380431cd6016c70681b503ca3abc0248981096e011469a920d00f105762658980823701940318e2f018305bc69a40438086371c27784cb2085010e0f28043030203047be920c8183016c02181e51c1a030472e81b3030234d47578049012601e425b81e28183010c0b58e2f096a3adc7be81608177121475c40438086057475b40438086371c26580bb003e39da05dc7911d5e13e402d8e0d0182397408580431b8e3ad44cc80b5035a4274399874702c639ac2588579032e02ec0f087350235058e02d8e0d1d6a030472e810b213a1cdc3a5411b9c5e059c69a40c18086371c08d8eb70996030208dc5910235010e0ae8eb700861ed472e4043808639ac02d8e0d036a3ad408581d90e961cdc84e84271d5e1d4c25687491791010e75a809300b638340ca8d3501d23df4758848b0f3e010c72e81b304ee058c2a98eae8087065424b80430f6a3ada0cacf7d1d6a059c2a0415d9d6a153c26940439a6a03a40218eb281db016c70681ef03ea29b473540439d6a34d4060805b1c1a00ec4cc8c9b096e132c26384c50992371c757849100ee01e438881ad036a06cc38e8e6b1cba1ebc84c8b211d523ab402186ef1d75030675a854f254a3ac2051c48d013f42a475840139d72016c7068041013a3a4475d809f1d520254009830305fe0b0402d89991936028c46085070686189c09984d509ae42640ea896e81470bfc1608e910d2a005c16080db200e2d5a009c05b1c1a010404e8e911d76027c75480c100b63834020809d1d223aec04f8ea91332230428380131d6204cc25b8eb3177a43f405140c18666005c491409f85920bc4343870a813b016c706804100ba075c69a829f1d52027475d82f10d0e1c2c20a82c1058a1d0c53c8ea7066e2654447895712d625cc006815d128902760eb8d35053e3aa4076805b1c1a010404f871b013a0b04162830a813f075c69a809f09ea42a475884611d6e07e42e4409f8e8e13d40eb8d35053e3aa4076805b1c1a010472e810b013e0b0404e87230c8a1dec34283210182065204fc05b1c1a397427a81d71a6a0a7c75480ed01b60174020863b096e027c38f87370f4637e42968645083e100a322c9990a1d107e2f88685083d18ee27a864483af016c706804100e601e43cf84b70e1e1e2c8088ea903ae13d434991ba83af3aec5e68eb303ae3ac421284f1102a11ea0ebc42303ad1496032805b1c1a01044cc809f0f1e1494174863b1d591d060b38e2e83cb13144c0416380b638340d9810b0e1e1c443a3871d02c6065a0f1c05b1c1a39740d98d3502163df4906879f0e1e1c443a3871d02c6065c2bc893682c7016c70681b3133207940f18eb71d5a13e466f8ccf02c5076e02d8e0d036a0104717810903b61d0439b812f0a5a216425b8dc908da1c6c2b087951d6a15dc81787a71d623d9461689418df247ea42cce2f0e432664390474180b638344cc871f1b9212dc390d0a312822c0a022c4b7092e131426588591d5e371c3908757008a39747be8a68808b016c706810b0e823d340224a698f6a3ac42308eb6930313bc322c9990a11109e02d8e0d035e042c75a8645213a34d42138eae90b3016c70684b709961d666e48dc68e97016c706874b20fd109e21380511bc5191602d8e0d01de2cc413b8eb71d5e42ac2568eb10af2122c3d845538af212b2269cf7d1d61118e079906a88c3153c2ac8a691d69107e037864484533ad4113c48f1d7100fe01f8448839737b46e341c58ab238ba0b1cea708c63aa20b0c5591d6101e63cf80e92199016e0b0805b02ee39aa02dc16102f634d402d8eaf00f207144418162838b016c7578999096e08a42308dc682c7016c7578163083e154a0b1c16102f634d402d8eaf007e03bc03b87110eb2157c0908fbf089d01e6101816302c226640bd8d3501de071472e8859039601e43878795044e3db4283850f09a63adc2788eb31d6212dc53d4227844e3a9203cc05b1d5e05840bd80791a69216602d8eaf02c205ec69a803f035a21620e2c05b1d5e05840bd8d35007e06b40e288599b8e118404f871f0a3f1c4c03cc0791d7111864cc84b70972277451a8cf91d65058e0b081630aed05860b1816101ba3ad20b0c99908c23adc75a81611cd61e6428f416182c21544717451f80b63abc4cc854f1d623df4759842109ca3d9469a803f092203bc03b87630e1e15e43ca84a1026312dc851405b80b63ac40988eb50a3e153c75b451f8262058c75a80dd133211863cc8f6c8263058c4cc85770262131428f8f6d0df21b6435684608a3f0594717805b160511862e0861b03f24402098c1651c5e016c758899912822bf202dc05b02c6326c839813108c211ec2f381130d82037428f446181b60542098ca750262058c02d9073084a118432c898108f9) (q (ReplayFast.packedGroup 6 0x38bc160832500ca1dd475440b781e608241058ea9067a2c8a059c09d001200444bf80b301e6083c754833d12b102ce0048011007e046c4b4801300863acc757842100b63834024800709ca077c04589990e561ca439b8797025e041c08481ab1c5e15e40b784a102624832051c03f0026002475780431d66001c27281df0116016c70680eb0972046c05b40119d5e010c759805b1c1a26645e88b9f0356150c00d8107016a004204ec009000e016c051809d17a234dc37c89868147004c02d8e0d00123abc02480431d66001c27281df011634d40779040813b00fc003809d09e23ac404fc16f0389027601f89990a121b1c2bb403f80863acc0048eaf000e016c7068eb5013a397401f8c9b0a9e461c75884f11ec211fc21792aa813b042c0d7857b213a013673287928027002475780070b56010c759805b1c1a266417480131a6a011475884f11ec211fc016842f01ca013475a803f247e3dd429981f51cba16742bd856b17ad01360098d35133201147588f6105d213c401680e5009a39740fb8ead05de0bf475481fb1d7501360098d35000e05bc71780bd00863acc0048eaf0842016c70681af021a1e6c13a84b70e4101162308006802700247578883001201cc174805b1d5e001c101899900263ac42788f61005a03940228186802702f417480431d6613942348fa10ab2181c71780131d5243ac0998eb8808b010c75981f5174203b2009c99905de0bac1788ead1d4e3aec04890828013001c0228009002634d40518eb88027027c0b78eb51526002600480131d6a013472e808f013a07d406080431d66001c27281df00b638344cc8063007603bc03b870f0e2a1e2c3ca81990eae0ba410980e509ea13c475d8eb108462ef42d6866f094502760228006809b004c75a800700863acc02d8e0d0af61ec469a816f008b38bc2ac809e8027002400381df00b638344cc855f0b9a011469a80510026084c0758dc709b210a44b885d10099004e3a9871d0026266426c805b1c1a001c0ef80090b9a011469a89710ba201442af8429009b02340218eb9054e045c19891b309e2482c4bc8133171d004e101805b0abe001c00485cd0316371c4b581cd011e07d404e805b1c1a002474880130f92045c7544045807611248068e268013016c70681ad036a072a003ceb7008a010c759800709c63ac40048eb500b638348558eaf0a6600fc0fe90af1ec23dd4018923f1d722dc4006815e807f016c101818a8023055c6e340099d6a42ac1138eae800f011475a80071d6e00240ae8eae8013011475a8227000f002475d80bb1d5a07740228eb51d6e010c759808b00b638344cc80111a6a00ec0778449007e1c4438a82ef05ea1c743ab8ea9124e001c0fc8dc71cba0b540d7827712e23aba008c0091d7602ec75680451d6e080c02d89990166058400882f5009a249a0b0c0451d6e01a47588eb500b638348558f611d5e48fc299886881673adc022820300b603ac0798dc71d52023408b804d83fa062a008ceb700123aec28080bb1d5a07740218eb30116016c70689990e521cbc393871d0ef61d440038dc7011a013400881ad035e02cc72e82c103f2039418287771d5100460ee80431d66022c393875108c607ec754400783ba016c70681b5158e118c10882c11d520fdc003400981763ab40ee8eb700863acc045805b1c1a198417e80091d5e00446e3804101d606d40b0803f21563ac4034842309d64414304875108c63aa201fc063007d05860048eaf008a3ad475b815da1562a4c758403f9f961122008c0091d5e3adc4cc84f30eb9002605d8ead05fa07740228eb500863acc045805b1c1a10e4299803f1a6a004403280091c5e055c6e3815d02c212dc6408ad110d105860218eb30842016c7068049089e1e043c387950e7212840978579035a06bc8488e5c82bb011411441578972387a008c0451d6a089c00840b79bfa1ca2008c0431d66022c0228eb501763ab40ee82fd007e34d402d8e0d0a6610e475b801101d603cc6e38ea9009a0b7475c829f10063a44302854d0fc500460218eb30116077417e803f1a6a108402d8e0d0a6601243958729220a1cdc3c28ffd0ea2113c25b84b91b8e013464080b7035a0b04231909d1d5200448d982b51d4d00fe031849101de3f2c01f40bb808a080c02d819100b638340228eb501763abc2998eb700863acc4cc81571d762b246628dc7011e12e470f810b1cb9055e02d8e0d01763abc0248eb703fe26642798cd11d4e011410180431d660bdc0ab8ca3011e023472e81cd1162371c3d984b90f1d055e7548ea700863acc324866100b6383475a8eaf0a663ae42478687082a1d0c2a68b6c81773adc0ff899909e6334475380451d6a010c75990ab1d62108c75c8097091233146518ebb2416353c0998ea923121a1c33a409d813a3ae2022c1571d6e0114758815d01763aba0aeceb709e62664284850f0caa12dc0ab80431d66011475884e30abe016c70684d509b2371c07581b51b921c7c39b815d02de38bc0ed85570a4a244c6fc415d94c634d20abceb700b638344cc815702ba34d401d80ef00ee1c4438e84f30a1212dc26c875882bb26640ab816f1c5e010c75980451d62138c101805b1c1a13cc28484b709b2371c07581b503b614940c981cd0f81055e0218eb3008a3ac421184e302c211d40ab80ef01e6) (ReplayFast.packedGroup 6 0x28e2d0825f0c3501ee017814680bf04cc484405780c216844f284a709521c5c02b8c7707a1013e2d08dd8808b019432a8045004616840d186ed0d523e2a011c0b30046163402280650b4219548e5805f00761c5c05d80a3227602a41c9856f00b2015402e804f1a3235fc2d58f7d0aee037409f86d100f502ee1188d24804702cc032805f008a168432a91cb0076140c011852100f102ce02280650b4219548e5805f0076018448780238caa284c01184de80bf168402f84371ce224aa02fc65500ca011412b8d250b42099c02f89e50f9d017e268804504ce16845418c77125606a402f40458b42011435d8a1111aa26dc35886b30d5617ac5418359035229c2036c8cf079d0116022806d0b422794059832b06fe140c0d380bd00ae1662059c0650caa01b400b85a1008a27940598699017602f4502837f035219e418782a7055205e438684df00a20f140c2837322da09f404f85ab086102f60d3906d04a502ee28285a1198a0c442cc81a706fd02ce32a85a12276097c35483cf07da0dfa04fca4505f227cc04f404580da168432a91cb012612a403085910152011400e8fb3134102a603086af00bf3ecc1eb40458b42195403691cb00c2164425484a70126019402280a903fe0f5c4d080b300bd02de4d5861d1ce62fca059cf6103f6252202fc373012612a426584c51a3201fc20d805f0aee03740908a0b06a502a632a837f1a0636d2051c6a907a901162d08655239601840328d19098a0dcc2d584a90126106c06e80450b9e182c60d409f93562fcc5a98e571e61011606e80450b9e2e12036c6550b4201b4051809e808b037413285cf008a209460d40a38b221bb435f8060813f019403685a10caa12a404f8d25057a08f40488a0d06fd027e639821480f7173c4b5406d8caa168437686a70b421654129861a80cb01ec32a85a100da1bb430c80bf06fa097c032807706661aa41be865505c60f3c0548cc50d3101b6370807b0b42279403680650a0602c4057809f0b1e01e204fd1010d6a35e43e7407b80ca19542d08591094e027c03d86ec813f1aa450683d107aa1414668407b866601ec25480930caa20cc04ec2e712ba02bc15d803480f701942c8809306ba28341ea807785720dfa032c0650b4239c421b85950d4e149c03680af029d01b62d0825f0caa4324524837e80cb036c030406398660f5202dc66500d9013615c83ed07a5010e0958992807700cc00f826e802722044284011802200ec0098b2280770134008804313fe00ec5678a9517be018c97b8abf0dc6016c5ec4063802200ec5678a9517be0ebc0268bdb0cce1ada01dc06517b6018c00883c5008627fc01d86d880cb004436083c51a323ee45ef804313fe2afc5ec804d0dc6016a031c0110df2231c5ef405b9a862f72026c01100b62c8c02683d907be2b3c54a83550c2a2f7c1e78bdb129e2f7202dc0110027010c4ff801311ad01363798011008627fc330830711362f7a021c01117ba01145ef866500862c8c37988d707b2208c1588cf5079d01160218b23008a0044024c3c11a1a20e2021c01100922f7c37c80db14e6010c56783df2096407c379824b062619846838bd880930c64021901f159d010e0218045952a0042021c01117be0c6416086c307620fec1ec8238807f2f6c5ef804313fe00fc008404381b6225c539403f97b6199c7e38f248077004c3618acf16460f7c4638bdf23ca0c1a009cf25018e0f647248bde80230dcc5f040098cfa0c3c1c04007800e39ac00980090021004e01f8eaf0026220c69a400980b638340098d35007601ec0218eb309ca002401f8eaf08421c3c3ca84a10af21d8a004c009133204c201fd0a90011004e0038e6b0302002485480071cd61d040098eb5001213c40038e6b13323ae404b85511d6e07cc6bf90870dfa0d02009c05b1c1a3ad4757853300863acc21080490012001c7358999035a059c71790a3021212dc097873b0f123ae4247844e8013001c735800903de3ac40098eb50a9e186c75b4013800e39ac0b580099c5e3ac42ac8eb7000e002473540119d6e00260f9861a800f0024757800703be010c759805b1c1a01340088dc70b5a0272008c009000e0044758806500250046008852d013e00fa009c01300b638340048eaf0092001c0ef80431d66018c4ce871300890136008852d007e004c0218eb300123abc210805b1c1a012400384e503be028c6e3809f1d62018c4ce804d0e261e5c2508443008b01dc0228d34813f266464d809e8147108425c8dc9054a128204fcf61003e13c405190a309b6027a051c4dd018a45ea04fc6ed0a1e1be42bb404d8026010c759800709ca077c045806900c61ca2008c05b1c1a00247578049000e010c75980111cba042c0d7857b009a04ba04ec4b908d9004600980431d660024757842100b63834024800709ca077c04589990022141c28784b709e23ac403480630e561e14227806588c24832031c03f000e03bc04f8d348023002475780431d66016c7068c9b002207d44ee8e2f0212055c6e384db00c603cc8648ea880c7019425b801300863acc0048eaf0842001c27281df01161ca43cb85bb09410046047801300123abc0218eb3000e13940ef808b013a004405980b7014634d4031851f0e55028e0518dc70d0a00fc00980431d66001c27281df011632040b7870d06fe))))) (q (q (q (ReplayFast.packedGroup 6 0x36c083415194ba0ff20a7c2730975053606d8a3a828b386403085a30141018e0d18062827f36fc60e413b805e00a46bb907881db0f7c80f83fd063a04fa032c0651b2901b650a806c8173179c6b8407b9a22242a012c3731545006e1e180ec801b002c098801b001a01ec21c802508ae142c4b992b516e101ee00d80250372005a012c025014a0dcc5cb8b6300f6005c55f80bf148a27dc5bd86ff0ed101ee1aa826104ae0e1c05c402588720dcc012835513de25cc5b18b9725d6125c1dd92b516e21dfc29085ab1cda27cc522402586aa2afc03d400d8262002c012800c81732e5c5b18ce116f5003600d83550d7604ec92f86011ae6095c50a80b9001a0e1c0c683730d0102e63628287147900366b98601017217f4375825704ce090c92f818d0cf622641af836912ce0eb478a8eff1bbe003425c8b971aca291209dc01b0bce0d5403dc373172e254452240258262002c1aa835f00f6179c2f4813b014a007446a89b700ca201c012829d05222bdc8488f8a804b009432c86990a06097209dc131001601ec32c813b0c0900f601e8b1d05d904ee2f3867b031a1aac00d83550d76098409d81451e2a3b6c0068291148a1c1c43d4145853a0a4c774800d148a06c4479413b8cf6063420a8145074e142c09d41459e2a221c006813b96220c644f7407b979e04c200dc3af06aa4bdc50a876d0dc62a540c686b7028a181400d8d910cd2105c4ba401b80f64bdc37181450bfe1ac43028a95075e0d5450a876d031a1adc37286c306be053400d8f8f037204ec62481e704f625d209dc145152a0ebc1aa8a150eda063435b814d02b604ec4ba414d83d2141a03dd2f70dc605142ff8605152a0ebc1aa8a150eda063435b8fd10d86495c1af801704720fc40a6807b19ce05440f4805107420aac7b4838f030d05360c686b71b2201ee03d8974828b2a541d78355142a1db40c686c304c23f1c11c40b38cca205c5c2400b8262053420a80a5128a2acc329883b016627041b98abd028a002c5568aa5041a344c3068aae816702cc1b98abc829b2ae43328147902e2aca0a2c945028a2abc58a895f0cd105160958e671e4e090c21c8d1c826304c40a68145161204a437e8a57028e495c55a834706ca336419e8356828b0db40a28ab4829b04c4306814786e62e320a2c131152a051a098c1311612051455a814d24ae2e320a6c1450a162ad20a3c50b171905160a285b316f905160988b090252295c1a3814512da051c7398b68828f04c45848c83171a10542ba84f7170e39a45be414596fa04c45848c83171a173c2b086db16d104c60988ab507be105443c83fb07fa0c7406d88c7027e295a098c415028a0d541e782b117120dcc4118131171905161ec8d44827f0d1c315925320963e5427681df248d04c630a8b8681671be40c482610c4202ca086cae707be2cf2083c107021a2a3c31c8022822f041c0868a8f018e008a086c61d00460434544813115222afc08b4131804604345448107025f0cbc270826117590436332881114a9041e521810d145e0f7c0978107151d043630e812f151e19940868a42825f04bc54a8a43145e008c08dd2e5060d008e30e8023151e046c54486651372071c52a411b86e62a4440e811b026228bc099c3af0ed904c630e8023151e0dcc548811b1a1a26f4521411b86e62a441e28a8b00462a3c30e86630cf63c5431b8a548047008c5458373134e2a42011c11b06e62a4400b8a5500221be47bc83dd14ca008c561411b86e61834548400b8d7244ec19e83c10015045e85a8a8a821b207408b812f021a004452a88db1c9612cc08d8a7e825f0dcc548411b951208bc545410d86e62a443788ac30a4204342eb837a822f187408d8011022e175c2ee86f10de62a2c1ef8a2f0d8a0d546c18ac2823729947bc8a54822f299430e8ce114fe043637885ab1a2e192a085c3df020f1bcc077c6650c3903b637d91c6818b0ca452440c184961fea05fc32f0fa20fdc92b8c7f22ea14c43b983eb074e0aec20980bf018201bc1de40c18cf60b041f483231d463b6c77981a905de11746ae807f1086339c6b840bf8a0e28846bb40bd890211ec2f4925e817728443558900816f1b0437c86d90ca63b7c30b84250b7102ce0c48333029902a662a80a3998e121c6604065803a19aa02ec8c52221015e838861c80134bdc004405581b6297a027c90d147101162f48602803b019406d8057009e00741aa8a67008a1644030404580ae00740228065009e0d5420885a113ca017400b865509be1a5c1bf870d00aa0edc523404f8146011437c80db00ca1bf400b805d0b42279432a837300ae02a412f84df0d2e0dfc3868055055214441868285009e0f3a054c5a1008a279402b806500f6028c06d80171256018400f87170df21bf400e8a67068a16ac24b86f507b20f4c15883730152443405b405781b601740328045002e015c01240a996922bd412a92108147036c02e8bd1028a017403280170caa015c41e405d8b42279402e845108b231dc06d890f013f283430d405d808a1be406d80650dfa005c2d089e50dc22f3412f805d01460074864837f10d6291c142837308d6013e35a809f0b56013a051c5a1179a2794032807b1256140c23280330a4e01e4218405d8b422f344f2806500f624ac02e833704fa028c218405d8a22007402e80511a3d) (ReplayFast.packedGroup 6 0x61a05ec6f9053e0a8c8688a1080531be405b8c2d005200241e28d190d56284414f8f05152a194c05b8fd1078a052400480b701b230b407640298ca63f44004832b152a02dc14786f9017a00a45298009067a194c37c80bd00520a7436c86ad067e1aec08881771eb608940698635125505660f8852e822300240c486530df202f4014833d002e364a05ed173053a3dba014c57500120cf454a802906561dac06d86f9078a34643558a1124be090c14f8187017a007406d8a9507b202dc2f881112096002c23780d90de9044656186f4817b062400b881a80530f1437c86d90d5e0e4401480bd1256023c04883d6817b002437c86d90d56062406d8a9524be284414f83910052005c40d818713ba057a014c6f90db21aac92f8f8f0052002419586f90db21aac508829f06fe05641008111030d002637c8653001203fc4a98d190d56497c26a86188013002432986f90d3213d48548edf0179002632986f919fe0f1437c82ad00120aba0f3c39d0efd079610a8e5b0b390626052818883c7342c6c688a9044a26141f983d08017002c51441758c56494c27683df068e0fec1fe904b1f2a03cc0ef817483c30dcc52241dd8cce18bc2ec8db105da184a0ecc1d916562ca43328817002107660ee81d9164e27cc59441dd8b6600420ecc9a706e62cb20ebc6ab1a11072e29190368393258412c8240838715cc00840ed85221a4c02f4037806e03b20d6c0371fc106ae01b9040833f00dc7f14175806e491a0a2c0370e0504de01b872e802b00dc00a411d806e1c12080c0370ee902fe223884a81432ffc11a8b388117022c16382c91949022e64782c51921022650782f3058e3a5a03ac10119a501060ef81b50faa010403a8089006e077c0da80eb120a1c543ab8213008216c48204089862a0f841fd40878df644cc898818124ae482437d832f0e9e0e1413f82ac810b16848404083935a19944d5405984c202fa01bc37301b600dc05081d700b21834415885f08ce199c04188db109d020e01b80db014201642ba808b010e0214826916c806f022c041803722261fda01bc085011244a406d8037023a072c083411d80b20f14045813711d6047430687991f724acc008855f0d561eec19688dc826f444c045411d91d62a54420408b806e022c3de81d70f7e020c3db8059152a0472045c03701b61ee40eb87bf01061edc09b904b06321f8404580890486092c3e98a111cde1f7209bc0370106078c3db411da2ce1f82050c03703ae021c04287bf0142203a041c11d0106078208ec083006e021c045811d0b061f2a08ed1130106075c043808b0b06213a050d1271099020e01b8083023a028409b882911c904de88d91130f85028608e8037014204dc02c8037010e022c042808911d6386432b859f0f9a0044893910d11fa045c46e826908cd04de01b805922261f8470c8d6103b9047602c81d710ba20a442f86f90cae349c4268d6110a5020e02c81d7011602242d08589010621748a4885e810701642d080370b12020c41480a18fba444c4724083806e19fa02cc1d710c600dc3f3911311e100de01b8a79101200dc04580891232443448181b92236228201bc1d7002e020c01b819b042e1f6201bc137010616a401b87d903a6021c04281751b5100de0418137006e0f2c90981e50a5d00de3f6819f026e051404186c7014216a401b8059019e2d9c61b8ba50359016609b814501061b1c05085a90d72187c26284ef19f203fc5ac81ab1766484c02c83cd0476441c08e923506f61b04369874e8143022c04280891b9e152c15c83cb20ca37846fa8f670391020e0a285c10142022c04281371be602246e7854b079637840e1808281433ebc0a280a100c207620f2c08501120ec46e641c38116021437784f51be9020e09b80850116152c0448dcf079637840cd81450106171c0f28df31c320ce40e18dd71b760fe442785af10a50796042808b0112373c71c85c71bea07263778df2828b04dc0418087010a02242d181a30ad2152c0e88da705760ae40a28565125e04f42558f7e828b168c0d181d1094e24ba09bc1c90162021c04581e70df2195c3108929026e05144488583111905160f481e4826f1be43108657015602c4043808b011204dc0a28e5f05ae29820f4c087011607a4461910b002107a60458085119623ec45241e5810e079446e41c983921be40f3c0b103b3446c0ec41e591563c8c46441d98116022444941c983921ae40ec86ec83c7021404482cc83af078c0eb88cb16c221c20f1c1d703c3021c04585871185075e043808503ae1ae437d913101b6076c08b857500221ffc927927283bb168c2cf87c683b744c42af86fb0786227a0ecc0db0ffd075e48c80db03ae1f9c2d180870116005c0d1804d044220a448e8ba3049e1aa46448a0d09f21fc20ebc1d701b620d20ebc087010a07644049127117a06ec0eb827083b33d7445e808b0112094448e91491231075e21c808b010a0224483890325d6115c45041cba2261ee20e3c00d14bd07169508106836325f458f820d177506be55e9253162106b6058838a83570414283865d0715066681d82e6806b00d463b8d78832f1bf431041959daa3bac1fc8e7883231fb400b418b846608c41a78f8c82cf233c1e84163819e40f20b0c2e70a1a0b7a09dc13b1761057631786330829056e06d802482af)) (q (ReplayFast.packedGroup 6 0x34098803f009221cc08b8b7300220ddc0058021075e0a1c7ba80070abe08b467591c504f211342208125028a1d82024c03f002a00f46b08b650b5e00841d78f750abe173a01fc00b00fa2dfa006c00b007e00f406d8a5906ee17c4006403f807a17c406d8377004204cc0068812802b00f401083af0016005401f804916fe2dac6348b0a8093005401f8021010e3dd42af804918ba0042043c03d01b600840838a3b1f4e0f6430a403f802a036c01091310abe002c6868a5918ba2daa00ac00b002a008435c803f0df63434927896e807f00f4010803f0016021c5bf8b0712d600447ba855f1c8e04840de40878016012403ecd6116d501260108aab1ee900fe01e80db0016296449982870ece01f201ec021007a343401e803f160e16cc02484150de21994586404980422aac842403f809200fc0058086813f0f7c7ca815507f6494c31582fb01e616fc0d6408782ea055a024d165007f2acc01e802110563584557403d80162adc01e8b0b01b605d452c403d81da008437d800b025229645bf8b6b007a31e44b7403d8042002c5bf80150d72493c00d86cb16ed002e005803d0c0e00840638f25031a3f1a01ec607007a10540c68e4907b2012415883a5007e2ae44638b0c8093002c303818d082a00541e786b31ae604c40ae8db125be1a2a01ec03d0016181c00a80210d721be4199830709ea1cb434180c51afa136c962403f809200fc20a837701ce0032024c0db1b32187201fca95004100f6010803f152a002c303803f06ee19ec0c68021075e021c0ae80491aba10549078edb0bb217dc01e849e810f04c40dc850680930084005803f24f21e84283403f8016181c0108049010e00fc55c40878c0e00840058049082a00541b781311ae61acc4a8404986660c1c27a923b0e5a484c284403f81b6187400a80210d72105433d818d006e2c3489886fb249e04bc45683c12266157c5bc813104463bfc101916f1b56246c4e2803e801700840248009082a021c04f85f10166036c463800a816700840048415075e23bc01086c30471027e02480870042002420a85f101b6027c4d840498262034c3f780b3010e008408789c1152a10540ae80490cce1a2c7248317063a07741f18fd5026d043e2ec840f22ae155492940d3826202cc010824b01a6412c54a810f0cda2ae2087c021152a412c0a340b3810e036c4d880b3082a057423b40b381b60fdc00a80210df22a547058a290de6198440f8698810f021c059812900420f04898855f0df6227c08340ed91c60082059c021010e44c42af80b3097a279a073c15d0af902ce05980150042034c098800d03ae47d2069c15d0ced02ce01091310782181c00a8a95067a457c073818109ea2724209408780422754043813101b628ec33b824b02ba2a546994087829a17c400a800d2096090c2ff86b312a22c32024c5d90cce18442748eee802b036c0598021010e105400a80490c3a296454a8e0b238102ce3f28020810f036c3718087002a187400a80491c16238200ac015001a1b8c37580150262139c02480b313aa00844478415161a412c12282490cca1bcc1f383e50cb22c044238b07002e16d44ab868d230a2a5c8a5831b0842067a059c6eb00420054098888f082a027e01b800c802b01243718015013e021c552409f8092005404f8700802b00543758021016610542c4809f13c6092c8258b188167027c05989ed01a626f44e040d38dc6021a059c0150dc6008435c824b0182412c0438aad0c3e251200ac0210166105454a80d301da092c364904b18b20d8c55c8837068a0d241a591a512a2112c21f86430f060052076c049013e27048b289d481a7027c4f380210166105454a92b3156502ce1af809f0dc602cc01b80871382268c70889d71e8502ce04f804913aa1b8c01092b325ee2a9204fc0490dd61b8c0108e19082a027c586803725ee2ae204fc0210dd6386420a86650d1200843758e19082a1994371815d102e346c5bf4087a5ee0082024c09f025200840598d0d0782012420a808701a61964098887f13a2057469d40d3813e012428340b3813e02cc20a804980920082059c68500420f04686818d0d6d027e92b802186e6008201bc8c7006d01560d1852101a500865cb802101661052010c0550ee62c445c2809f12e600845bd80d98b5e02f610685d2813f00845bd8b8500aa036c52f8355013e27bc05285af0262092c1b1869f0b023004947409f8cae00845bd8b8500aa036c5888a5f111216bc04f83bb149e02c41ec80c513d60dfa04fc0211e962dea02ac05500422dec6a48b8480ab2e140108b7b0b5e06ba010c0550042005c4b9809f0d76194c5c280bd157a0d1c7398b710b3e44ec2d981ae817b027c2f8835f06ee071a04fc973004227bc09892cf1a7e2dc2010c05506be2e5c0c48021162202f40d185a3013e093a069c5ef1041027e2d59253157a0d5404f40bd86be2e5c0c48021026200745b1897325722dc448785ab013e0d540d74021826200745b1825100422dc205dc4f90ee102de2b881c2811317842ef843b002902162b081d88053283c0448a5b1ba50026004861b0012038405b86f90d7600a404285c080531be43298509021e276a004c6f90d7600a404286f9001202ec14e86d90d56497c3568653017a00a454a833f067a036c0f3839d03ca24848c387af1036) (q (ReplayFast.packedGroup 6 0x238459a403d8a160d5401f8bff0d8600f4016803f07b223845fd403f807e142c016800b06aa08347d383d907c60f841e883cf03260ac402d88d11822199432681b70142178c2f2812702460c742da819e80b71b0c1aa803c80a30ee41cb403f8016036c52081070a162a1c36183551f4e0f6401ec3d121220ebc1cb402d80162cdc5fe898f041a032c4cf8006801f0ebc4c8400b805a003c285800a805b495c005400f801630443b98c130cca003a005c373001600ae0108bfe8017076c005402196c2001a005c8e301b6045c4c48ad91dc20042002c05b002d0006000802d0d761ae435e806f007a00140289073124a0a6c1b98021148900160378001005a1aec35286a30d72002c0158004801701bc01680070016000435286a31982120c6638c2d00570a6c312400b8002002c37086e70d3200ac016816f000200b435d86a50d461ae466680050c4a0a6c65b403d800201e2015c02b000200b400586e10dce1a6407f8f6c805701bc000800b0dce1b8434c802d030a32146658f650ab221b2000c06f005a00ac373800b00020b9c0c2808d007e370435e86b90d762fa464b8ccd0be600f201fc06f005a00ac373800b00020b9c1df829b01ea0b843fa82c102f205b40c280a3000e023437486bb0d721af43538563191a32c46428c9f06f232ec66283cb0b2e335412a89a914ed00ae150802c800300b40378185000e023435d86b90d7a00040158a1f140e111c2b1803d810e32fa015c0a3005a01bc0bc86e900021c340e783bf030a0234045802b007a002c658809505860f2c6554001805a01bc0bc81850146001c04686e90d721af40ea80a9007e000403e8c8b18c2325c0da839480fb00b4037817901461ba40ea808d00fa061405480070d721af435f824b077e29f44a18a4d182e0f2c2b180948003002c6388c7505920002054c0070d721af435f8a070d9a158c63e40a380de05fc0164095801632ec65883f9191902366e086ce810f1aec35e8df680df32e435c80070d7a01bc65a8489010d01be35c80070d7a01bc659848f010f15dc65b407980163742016cdc1005a34c4628402d810e00b427e86e90d4e3df403c402d805a001c35d86bd08be34bc946402d811a00b4003408d896e002c35d86bd0d7e023465784d918da0dac16082c9080e3252046c6bd000e12346978ccc810f1ae435e8087000e34c404680dd1986123428d408d9a62001c04390a901520232045cdc1192d021e6298087187e34c42a88c50810f311c35c86bd02e20374628406f8d7a1aec22f86e90dce01ba03ec6bb0d721af46f28be880df2114424402b8d761ae435f802b169100fe005808b18ce31841618c64807b001c35e80b71b7100ae1258a4c8043219c44240198926001a005c6e90d761b9c35f801900160c14010806f131600ac3d486931772212401e82ab05b600ea01ec03f0056001c01e806f001613fc84f8c4b091e314437486e70d260c1400c87a91772212408280211886262c20e91ab0c0e0a740be83bf02e2310461e834d187e012c16a810904563112037c021007a002c35d86a50d461ae431486930009008601f8020807b00fc03e400b807e002c010c299052e311a005c087185a021c01080070d761ae4005800510ce0ccc522863f1435002e01e800b007e01bc62a400b810e00fc35c8a45185a002a043c6a50d46189449286e7007e1ba435d86b90d7a0a641488c5718aa310403780871092117c0568c4a810f01bc01f8f7d189e1aec35c88452466312c62285f30c9230c201fc03f0dce1ba40438849012a006427883310d520b544184095807e1b9c3748087109202540594087807e0ecc00386bb0d7a117c05480210d720ccc04383730736281a043c021000e1aec35c86bd13e227ec4fa92f513f100fe01080070d761af401f845f096e021c26c836b18dd021e35d86bd08be12dc0108007091a13641b58c6c807f01cc016c03f0145008600386bb0d4a1a8c35e86bf0582008401d829f14260a444cb847d010d00861608021005600b485480b31896001c35c86bd18aa123c2bb8c50816700b485480070d721af40548577011902a624a8dfe811b32fc2498ccc805b00ac003802d12e2021e054803f807e1b54626403f890a1234625402d98de31b42468c3a80570a64151802b0d461a9431486bb0d7200fc65c402b85321a9435184f1185a40a4312402180420b040168087000e1ae435e808d005632f42478856811b0bfc4c18f60810f00b404a86e90d761ae435e86e7198e212422f8049198100b6003802d091a121c0158cc0805b00b403ecc55007b0a8c65c402d800e122424286b90d7a00ac2bb8cbe80570bfc35e827d057d008604a80070dd21aec35286a30d721af4373802d08be2124010802b091a00f414c8629007f00140378a450d26219a01ecc45058e3102016c095000e1ba4373803f005a21240108485005500b635d86b90d7a02b4037802b99320b1c6564021992a0b1c65440198d761af435f802b01220064016808d08ca0084137803d00fa00fc635407d8d7a1aec37386e90fd61ae4024c373015900fe64982c7194d00f601086bd0d76025c00387f91002489c3f9402181ae1af435d86e70dd21fac0649074801b19b4006401598521994615400d8cce30ba005cc43189a183c62b4007807a001c4068020800f00f406d8021002a) (ReplayFast.packedGroup 6 0x49a031c63907b2034c12181270312024402481030346018c3ef83d5254a07fc1aa823e822f0d743d240918212045c671809082070f644c386f481a7036c02480d324261a5c05940d3800e0f640b9404986660122048c1430021012609383cb05620624084804900161ff48868661092e1d0c12f8a048093040c06d8189021218e4003812707960ac41ec8579115e062c02a804908be05d4912863303c20a1c1d683090122034c5a282d282eb18e41ec82b1024e040c06d81890212062c5fc81748317303408b41758af206240848639024e01540fb8c0d037a05d40e34103800e0f2c08183d90fb2036c0b9c01d001618e40c48033021205cc08380110452111c793417382121f140a1c1d91f4e2c9208bc1b107fa06d2081c33302060eb431c814303e20fd41ba8309022d050e0f886391f81040e0f88639020608944058baf028606040b98a1d19f2352c10c805501b905ce18492131469050e15b81f1020618e41128baf0312202c1bf8a1d00aa040c85180070092117c77a8efb028605ac2ac8e34822f484c82140f3815200cc09381d704a2028c0d69071001502a605180a904021bd492983d91cea0512054c0a31b02001a051c5ab121e261a035c1b111be06b2019c189024e042402a801d0b4a02fc1be8657130e1704030806b015e37b405180a9005e00cc0c5809c8153169408b8ca1024215142af85cf0fd20714054820080d7169432b8173014601aa02ac1890cae169c1be8055016200742e08061125a028c0cc80f280cf0684005405580ce0624084819700aa06f4119c06f038d015602a81270016261c8384197832e06d40eb812723ce01540054067824e0d54033800b130e14747ac8709035908be37f84e6845b19744198331013908ae55f81e084530dcc6e2410986e60422027c373009d020e1b9808283630dcc0d841c586e60712113c3730d99088e1b986de84330dcc11b421786e628aa10ac3730809084e1b988b884230dcc744420f86e60d82105c373173908061b982f883fb0dcc1f441f986e6222a0fbc373122107d61b98bf083df0dcc40241e986e623b20f3c373117d07961b9891e83bb0dcc43041d786e62d0a0e7c37316a907261b98ba6838f0dcc56541c386e627ea0dec37314dd06d61b98b1e835f0dcc5e541ad86e62eea0cdc373113906361b9897c830b0dcc4cd417f86e626b20bec373126105e61b98a4c82ef0dcc51c417186e629f20b6c37315ad05761b98a0682ab0dcc513414d86e628620a4c37313c1051e1b98c26828b0dcc576413786e6274a099c37312c904c61b989be825f0dcc4a1412986e62552093c37300423092091c633000d03be0778024808b19642298044802b23dc005400d801a005208fc521001504765e8800a80cf1484033411b82e613bc08280a30a1d03ce22880f2822f169454d8a0282271654005411191ea002a087c11d0edd042e22180068213008460d41018fae001a07ac6550dfa0252079c459073103b64668355039239b2073cf2303b1034e77d8ef70af63982065c11f19cd032637582e6800300048d140c7800248d2062c0010c3d02fe0008db2816f000438c40b38002246a056c0010225011e00080468153000495540a38002432204ac0010dd901e62db8106805721242788be280471684005401b8ca6457c27a90430511002e005802300422cba005c02b001601e4471801b24ba004203cc0791ef2001a03cc001001600ac37d861f0a7a2ea2011c07901b6008c04a8a2d00562a5454280ef012a008c516802b152a2a14050c811000d008e06d80950046042c54240238056046c04a80db22ca008a04ac09500de01e204ac02b012a2a5404a80a100f2001c015880d104a2f52050c07900a2025403c80a10d1e0c6419d8243000e028c9128f9317a5028e0058445088e2e6c18089fc814300ac1d888750015025603c802b15b20254570860d000e02fc566409595b200ac04a8add1056358456640959cd22b62046c637000d01e6003808d00f22d845fe8a0903122fda046c079011a025400581b90d0a141a04ac00716c22822046c02117ed01e6160807880570dcc015408b86c61a7403e85f8810f092c44a407d888a001a03cc0170015016e32a80b1018a140c1bf819b125e1f62028c63d000d00fe10c9154807b04ac723802d8ac6001a007c447000d002e06d800b001e24e4083820d00a200b2007c00b001e00fc004805b152a00f456d405b801e00fc54a805a80bb03cc080405b8016016c037894a80b700fc005800f00b604ac02e8ad900df043c0ba405d9f4e183494b405b8016477c56c885b03263e9c1678364801700fc007860d00160764005895b01b62904095915d165d014601f8a95001d00fe005803f06e62ce201fc03f06e62ffa01fc3731322272c05e402da42228b2007c02d001e2ff40058b2f01b600dc083403d84da494a016c02d001e00f400580db007e4b8c520403f80160d1c9718b371ce607644158e691665003e016800f0016036c5168aa715b22b841068adf17d63e9c20089c707b20c4c01f82b110462b7455f887715b500fe1e783d3068a064c02e8362807b002c016800f06e62b8c59c92e317fd00b6007894b01b624e4005895b006e263a007c3550a1600f44c886c3005a003c028402d807a00b41ec88e1131900f6016800b0a1600f459c805b07b2)))) (q (q (ReplayFast.packedGroup 6 0x199405580650212176c7e986f1092e16ac0cc81770d6a4a6413440ab822e049c06d80aa822f03b409380650212176c1aa819881db073c002817f1b12051a032c11700ca03b40938d99045503b6093835f031202ae094816c80cb06241af812701560d540768064815704a4093816d015606c4117416da18205860ec89bd02d904a6002801d025204ac8ef8365136a05dc0934129834205fa07ac35f009e04a40b68161038e03d4011851703ea14da0b0c137167e344a02dc12703c2058402d82c706a1068609480370265065e0e4812b031905de34e81a082970ac4518413da44a049a085c2b102c100be017835b1f1a08c44188bc281ab05e404a8fb100c1031e8d28126804b036c01240b383b2085c05940bb82e214540b8810b005a14d2059c10b0a6902c612d81ac812f025c34481e4815702ac7478691136902ae74781ce804b16dc01240938126089204ac17707be05e2009c02503c2004c23b405b8cda0e9445386f280ab001400b404d81ca03ec0f892a3001500d628e8035093615fc20785ad028900fe2ed910d0936040a01ac40f038d001600281a3006a197405880c500b61bfc10d87f5007d00d601a8109024e176c00281c50346013402483d10d6a089424b893e809b001404a83d9009a3ec411a404d800a068c02a804d024e125c95290671aca07840a586ad0d62188a04ac055024e00140e281a307a21ad4112814b092e35940f04055800a07140d186ff012a01541e983d105b21ad40e882250176002a02ac005038a068c02a82bb05b20f1c0e881d3130a07c40598235044a17240ee81cb015502ce09384971aca078436280c71cee12bc00a80ab827a3dfa02ac127038a068c1ea86b50d5e1acc1aa82250016125c95280ab1b463594186862d03c1001602a8005006a042409380b30c72012467b9245003a035424d8233036903562ed893e8167049c02a826d028e06bc24d80350212176c4e1929880ab0354002c005032e02cc002832f00aa051c01a81092426234c09340b3800a015437f80b3032f06e40d64005837201540028197018a384c37f400580aa064c01a810903fe049c4a390c100a200120ffc5af03fd01560c9805b037206b42d7805503ff469c0e441b999c2049a0a5c1c5009a089400592a520ce13e44a4828a822f036c00e403f8b5202c401f81a30fb201341108cc901ca081c11a40d5818a016c3ec821f0dfd014e9648224806b2afc0ff8053031200d440c8127037207840fe867b0bba0354111864d056209dc08b814b08f6289213bc1c90de6145c1ec8a010d41088e11d85bb1e6d07fe0298189024e06e42d58abf03c207f42ee91d90445058609381e103fa0e92055c3d507a607fc8be4053831200d40e2822e806b09e40d181c504ee139c51f805309f2089435a81dd03960f441358035081a102c055816080a709dc0e281a3009a088451f80e502ce233c3b8803f0d6a1acc1ae835b07a6014c16b8225139e01c213cc53f0312049c0dc8439136606bc5a881ac84ef07140d18235002a002c04986b10866196c01a826b0dee180a11ac1a3038a08d202dc0b30dfa206402d427583ae01bc0a240ef81de1bc2139c00f1f2109c633281ae84df188c0f0426d9d1e049a132c2650976034a134c1b10225099644a81bd04bf04c48c2812e84bb064c112405581b6015212dd185029909665a68123168d095641383750a1d094e08f81b10a8d093e0f08123021106ce0de8c59038501860978107041a06cc129885b024209540ad80610b5e45bc79185810abe1b5c0b84061820e008c0308113049e175212ac107025e00745f5813084a704bc083801d02623cb40de41b3832604bc083820d003a04c412982550222008c0b882350016144c35a824f00c214dc01281b307fe44a41ec82b107ad095608380d9025d094e0978107041a064c02b811104a3041c5288edc80af06f408385ad00ad093e08f8a50800f121c0034249891a001a122c489000d09062428006847f120c003423d891e001a11dc46f000d08e62b38006846f15b4003400b8b2e002a11ac599001508962cd800a843316740054207894e002a0cec19d0015069e0d3800a840312ac00541f78952002a0d4c1a90015068e0d1800a83bb149c00541cb8a52002a0e2c5a3001506c62cf800a82b310240ac40a188aa072a00ec0a1003a00920a8ccd71e5d02863428151021203bc05041a1868a06620a8c01d004a2afc0f081270966001a048c1711ac2041a032c95103c1009e3fe82cb074a0424121852b03c1007631c806503120424093801d05621ff40978179020e08340a8401d8c7204bc0bc865700920f4c1e7819306aa05dc1ef92530b56009c0d0800b0efe0074048810704864afc88841a1a51e041a032c04900ca2194005863902f2041c0d08f7102ed0686024806510ca002c31c8179015205c408389e9248901960248127031204242ed849700ca018421a842d0f6a35941e881e10d5e162c3114199934a301a075c65700920d941b48a971ace1a741a2824307a20f3c12d81930562049c0ee81b7037628c4328820701d6026433886730932067a0cbc1af03172d44093409f87be027c1fe4175899e04220b9c17d041a05220a1c7fd0211040e94d81c681a706f412581c280c7036c019404980920f6406d80a30de90126024865725c20f6403181e12382) (ReplayFast.packedGroup 6 0x47c6964003824e036c013801d009e006c00189b5068e00f467081ae807b079406d803d0039000e002866502ee025c37885ab0b7606c401c81110352000c24b82431fa60d9c0848121142e09aa013c0550036014c093800500b6010433280490de216ac2dd802725de00e202ec0b10309014e00d804d01b600140108175000a041c0a6820b049649943bc85f70872048434d8543023a1ad42dd8584809f14c4026401b809e20fc06d86390036042402e805280c306f4069889480bb016c03e80c70496097a02dc021035901660d8811f0999014e31c80271a721bd2026c0db009a078409380050cda028c378404f939a0012026c3bf0cf607f42838755009701ec00240418042051a01cc11f04d1009e2d9814c8033037c7d6400581b602440138039000a015400c8011030a3b840a2403da58e000a00cc12716a2006201cc03d0072053201ec0550032049c01e8b51030900f601e82430496042400c80410d0a04ac95a84391446016a020c041003100f600c803d0083062c008403d80aa399c025403980aa0d7c0ae822722b9006600c83bf004d006601c8027007a18e4026804104861dcc32f80f507b20d1c80e8018809b009c41f80388083009c01c80db227a080c128403d804e00e4252810901b600f40b8863902ba092c06e85771d3900f601c8027094a042400780dd1f2100e68608d61028d009e01c8055004e43040ad82110201007e007801e804f009c01e80db00aa0102022c0db00c100fe18e8209080100f601c8055015600f40be80831c9d00f606d802700aa00e401e80610b5603ba013c03f024e072401c820f015607640ae831900aa2c940f380db02e2058437986f1004e03041ec85bb0562042422d81a917cd00fe01c8127007e076410780ab1c9e057201fc12711c200fc09386650c560f8406d80bb007202ac02281930a2a393c02a81ef02fa084c89383690a722a5c6b38a310132463c21e810e808b0f6402a80390156393c109813702962f9a01fc515016500e606d804500720154083812f041a094201cc055008a00fc01c92b5009735840c2404583b200fc28a88e903ad00fe02a80db007e0764020c1f922ba075a01fc055006a00e421c8d6101b6041c0c2814d259e399c084824311a900e65928d890021007e02885f4803308a41b3400187621b0c92b880d25ee1be400c8d5b003e3c1c0038efd0a0e12dc26c8ddd007e3b6401c8ea100023b6401c8ea1055a09843be8283223a4802000c355000100fe28384b711fe0414071804480733774164877c803f4bdc37c86e50dc600aa00cd2f70df21b9437192790abe20341d89257122e141c30d84b7003e00ac6a98f0500323bd426c84c51bb63c0401c84e5007e038c06884f51e12011476a868705e2010407881eb03be0ff2022c34305820daa020c2f1074500fe28380191dea131478084e509b2376c0748039096e422447f8e791daa077c0d5804106d60c5429d81d8805700ac283401fa5ee1be428384b70762245c30d9279048209246a88d5909b2131466e8d550b7615643d38d010f3a05940b5872519da372469040058a62495c31c917503fa049c15880590285000e01a8005007e033407083ef034e059c35a832f00061b9401180650832007c0f984af0431000e01a803f034e033407081670d6a0cbc1f783d3024e0ac41ad86b3034a037c1128497009a106437182e7000601c48868108807f00fc0678035064e0ae4818800505be02d400f80e3009601b201fc035007e0114197804b806a013c35a80530dc61bac02583c918b5014e35a82e1078e0f3402586e518b5012e1128e7700150116031801f007e1ad401a800500ca017402280e5016a080402582de808b00d431c90e5024e1acc35786b5008a0424029895d05be03dc20c83c9044a125c9528d6504dd014e35a82b1079a014a032c6eb0dca008c06480f9016a0f1c07b841880c70cbc01a405d807e1ad401a865d0046013c0fb8225079a0cbc170404f804602fc32e835d0d6a31dc04e80af066a0b94103804b879a0892022c6b3009601145698c7680971acc038835b06ba1ad4002832f09c21f6c1e383cd0e8a000c20c86e5044900fe01a8639007e051c01a85b3203a0f6419783bf047224f201fc127007e02e405381088093205c0c2403f824e00d431c81e102a20424046865b024e1994345831302160b8201ac0db00ca042400280ab006a007401980491c3a00fc13a818500220d5492292b9079e069c03b81ac807f001401f8d61164900fe00e85b3007e02f4042403f9e6231740ec4033815600d4002811f0362036c00e8033015203cc035813301d604845558546806b00d40558063009500d6002803f0326013c01a8b2501b2004201ac0ab009200d41aa83cf056201940848127007e064c3fe86730bb6194424e86850582469c79185bd0dde07a41fd805d07f9013e07381d6809702ac024803506aa0f3c158803f032601940848127000a0b046a681b50ffa19c433980db003a02a40cd818d032e072479981b703760da4025820504121d7a01ac0db007e064c0328109000a007401a804f04ea16bc5a74035803a019408481270bb602ac0198034807f049c055804900ca042467b924507a60074158806f006600fa037c0ab000a0194084804919ee491400e83d1068a0d94027c04f00de07e2055c12701da)) (q (ReplayFast.packedGroup 6 0x1e404a8003001e001401683df1dd9003e002807900fa01845798af915aa048c0079218800b01e448b809500060184002801d0b9600fc57c801b15d500fe03c89170c360f7c47c401b847208ec781400380f201840228917007a000c00e861b047622d2001c079007a141c030804500fa013c06d80490006005c0298677046e003c3dd803f0a6a014428b81a30fb1006648b861b0a1e13bc089401780de017437180430d5e005c00d806100f20f441e7867b0326461c15c8f4f05a603f404988a90032068c278805f80de018447c805f205e023a00dc0690106337c0ac808b10aa024a00bc06f00ea01a400b801a80eb010c357806f00fa018403c83cf07a23d3c8c381ed010e0a9c01a8074810f060c19b407d80de010c357805d0dc61aac6b985ff00fa038c043407d80de010c357805d0dc63f44030846b0d5635cc03c807d146e143a016c02d0472004200dc01b0e79025600d82548007006c12c40018002000a049c01b03c50026004800281232504001408f80360432045c01b1309021e00d83b4810b47ec001408380360dd203ec01b073d01ee7dc800280f31d6c0014077860e000a038d2f7000501be93c800280db1714001406b9696000a034c01b104d019e00d887c80cb3f64001406380361daa030cf75000501767b7800280b71b0c00140598d82000a02bc6f90005015600d8b3c80a7006c0ec40518036258a027c01b168d013600d8b3a8097006c1a140498036292a022c01b1699010e36e8002807f006c4ef403d80362d0201cc575000500d600d851880670f14001402f803608e45a08b3b167a01441d4400d801a003c1b8401d800a11ec320401b8036076c001401b8036004400e8100804f010c008401d804e007400d83f7002204ac1d540078bda228c0038ce8803300644d781c503460f4435a8224804f20fc28380030df60312012c23b1625007600191310abe036c25e81068037238c00140159056000a009c0030d8247ec146894c800b000c372882e8007007406d80030036009c0128013000a047c0d8805b002a008402e81850872026c08e84bf0242125c12e81ba802b00bc0be4013804e00cc0ce8025000a004c0a08005036204740ea8d6b0069004e01380050006004c08f80a50066067400a81bf0382094c08e81810b26087401a80e3071900d60098005162e172401c4033804e009400281b1023e04441128791104100560028027023e004c00a84551041005600280270362047c0128033006a019c00a822509f21dc40e6897b117500d60028013004e06c408f803513b100ce00280270362047c0198035811e024a019c00502722764009402780aa0094013800300d607844fb8126804f009402b80250b7614742bf88db0026049c83882710c8e245408140258096004e084801d00260084012814d0496055a009c00300aa004c0354025821201f406340138026000c01380250f5a156a012c01d00aa00cc012817c80670074012802f9b120532012c0db004a009c2dd80130212092c62c889506c608f4938402781b6000c0028033004a047c2d28109004e237c08480050b4a015408f80030066009401385b702e5009e00285b70299009602a8003020e04bc6c48178803728cc0eb401380aa007401381090006001401780350036004c09981cf036a036c0bc8c5904960164168868711b5004e06d800307b20424009817f025e31640d08e7519ad004e084801301820094093401380060f6404a8e750025006e0018035005e0f64084814902aa05f41f083e307be04dc06d81311cea01a40f08cd708e611c400d4035805e009c0018109006a05241f083e301b6000c0be81c302921a140988a970116091c126807d007a1004104814e807b070c03484c304ca138c1c14035805e009c0848005006a063406d812f049601641b180871d8616ec670834b069212e4416874d120d00d60138109006a00f406d8060807b009c08480db048206ca01ac10900fa4612017c027005e000c0848005006a04cc0da85fb01361bd42d5807d0072125c2604035821200142fd86f50362047c2d585b7008900be0018034804b00140d78ce10362047c0124027804e000c00e802f006b05240be8fa7029900be0138109000a169406d85fb203a047c03c4027804e00d411f802e806b009c00e8109006a3164010814c806b036c001812f02f23a2c083402f827a0422013c01d021201441228241004e036c0ad82151129009e1ec80db049e39d400280030212028c06a85cf04e90076001803480370cec123824d007e2a5c0cf4019803203ea001c04f0036013406d8005004e0074001803d005e00e4020c97b1ed900be093865d000a00bc2e181090bb601040288d4280834a6c4da402f8b76049c02a8243005e010408480c723b608f42e7820a808300142d2865d031e098c01580a10fd100f6002804d004e000c2d280db003a0b0424b8f7d007a107429183890a9207dc090817b02ca16ec68280411d0a170a020c127021201242bf824d056500f624b8005009a006c01380030b4a19740c7812701b6007401e8041040e16ec02985c302124434158842b016e40c2029c0050b4a0154121802f1efe3284024813522c1012609380050212176c4dd857e808300140c7803d18ee0a0463d828b0222069c0d4822c807b19742d28459015e046c27782e718f6) (q (ReplayFast.packedGroup 5 0xe001800500b601ec33d4003800a016c0018007001205bc14a9254801300040024007800a001c000800500b6000c0b7829924a9001e002805b00f6000c0038d5d02de3d9445b4007800e000c002805b00f600e42af800d1f220dc2003c00500b601ec00180390abe01c4000806d0dc61b940b7807f02f6060430285ff072e298421c8a150c62032c1e58731035240c438680290a3a001c29a8370800f00141bb8e3b1c2e3a043d58dde800b005c00880050006461c0b5816502de00e4048800b0012036c00781070032004c15682ab0666090c802803b1426001c5db4013802201ec3578003000a05bc048800901b6004c00a401980220014001918702d6059404881cd00360064195828f00c6064200dc005000605940b59187039a00440b78057055a0aac023831e801f001400181530abe003a00cc011000a000c0b780910012036c3a782af04fe0c3c03b8d6c802b1d3c15780df061e057c03b897680273d3c8c3832b00c60f5a008c005122e057c08c918700cd003e28a85b30ab9002e23e847f006203840af40058022002c004800500b202142f380130dc61b940074005801600246168163002a0204005801104ce095c00480030abe141c48b861b0a1e33e487484d1116e3dfc0028e4d0046072c089401580160044130800902c60052008c0030016006430280390872000c2af8f91097a004200cc00b001224ea00ac0190e9d003e14282950a0e245c015818f08b601940568aa1030d002e0058017002a000c06d855f001e0074083801b183e007c60a401b847609cc00d8c1911b2193c046866708ee04b4092904b0112184200ec00f0006157c2d9802500424594577400f8006157c25e80210099002e00b80030abe002c25e82730099002e0018017003a005c0058d6115c9002e06d800b22ca041a005c07b0d5a003c92985ab0b66193c2dd8027038a068c0054017801e005c0084021800600762af82728033041402540158042005200bcaab00050056001855f01220054008801b01b6041c00c801680372bac00f8ae48033004409583470032007c01b804c8033239c04f803c802f036c0838e550005003e01c8002800b04fc3338934800701bc002806100f2245c30d800300aa08e4602400380f2245c0028061185a000c03e823b0cce003c07f850f09ea00bc79a400f802e22ca002c00500d2020c035400580c230b400b8005032a0454122886e800b01e4283810500c230b403c8005053201ac0fd80c309de00d403f800f09b20b5427d400f80f2017437280430d5a006403584ef122e1abc0308c2d00fa439c09d815f07a2064c02f4005802e01e448b88b28007) (ReplayFast.packedGroup 1 0x6600140008003012203fc28784f501ae001402d828700fe05a2001c005000601cc00040038006001402d807b0081)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34699 : (runProg 6 (evenMask 217) (s34699,get4 s34699 0) p34699).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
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
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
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
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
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
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h54 h58 h61 h63 h64 h76 h84 h93 h94 h100 h104 h107 h112 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s34699 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4240 u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z754,Z5271,Z754,Z754⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5823,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2610 u116 116),Z7064,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),(R (R Z4498 u100 100) u117 117),(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u84 Z947 84),Z5391,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1817 u107 107),Z6202,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z7452 u28 28),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z368 71),Z4686,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1161 71),(R Z5587 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2023 71),(R Z6754 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3318,(R Z7748 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u76 Z590 76),Z5015,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1370,(R (R (R Z5689 u100 100) u112 112) u117 117),Z1370,Z1370⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z6883 u116 116),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4291,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z798,Z5305,Z798,Z798⟩,⟨(R u1 Z1666 1),(R Z5845 u112 112),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2659,Z7154,Z2659,Z2659⟩⟩,⟨⟨Z270,Z4547,Z270,Z270⟩,⟨(R u84 Z1010 84),(R Z5413 u117 117),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1893,(R Z6442 u116 116),Z1893,Z1893⟩,⟨(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),(R (R Z7529 u28 28) u116 116),(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨Z440,Z4921,Z440,Z440⟩,⟨(R Z1205 u20 20),Z5609,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 Z2115 121),(R Z6783 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3376,Z7797,Z3376,Z3376⟩⟩,⟨⟨Z632,Z5044,Z632,Z632⟩,⟨(R u84 Z1422 84),Z5712,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u126 Z2382 126),Z6900,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4343 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z859,Z5344,Z859,Z859⟩,⟨Z1720,Z5974,Z1720,Z1720⟩,⟨Z2683,Z7262,Z2683,Z2683⟩⟩,⟨⟨(R u7 Z314 7),(R Z4622 u112 112),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1076,Z5456,Z1076,Z1076⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6622 u116 116),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z3046 121),(R Z7610 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4948 u117 117),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1228,(R Z5635 u112 112),Z1228,Z1228⟩,⟨Z2177,(R Z6816 u116 116),Z2177,Z2177⟩,⟨Z3425,(R Z7851 u116 116),Z3425,Z3425⟩⟩,⟨⟨Z680,(R Z5210 u100 100),Z680,Z680⟩,⟨(R u84 Z1438 84),Z5741,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),(R Z6944 u116 116),(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,(R Z4076 u100 100)⟩⟩,⟨⟨⟨Z88,Z4461,Z88,Z88⟩,⟨(R u84 Z903 84),Z5363,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1760 u100 100),Z6046,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2825,(R Z7354 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z331 71),(R Z4655 u112 112),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1124 u94 94),Z5485,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1977,Z6725,Z1977,Z1977⟩,⟨(R u126 Z3200 126),(R Z7716 u116 116),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4987 u117 117),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1296,(R (R Z5659 u100 100) u117 117),Z1296,Z1296⟩,⟨(R u43 Z2243 43),(R Z6854 u116 116),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3500⟩,⟨⟨(R u7 Z716 7),Z5245,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u63 Z1562 63),(R Z5772 u112 112),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u57 Z2522 57),Z7003,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z4111⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4247,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z772,(R Z5285 u112 112),Z772,Z772⟩,⟨Z1640,(R Z5828 u117 117),Z1640,Z1640⟩,⟨Z2619,Z7078,Z2619,Z2619⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4508 u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z954,(R Z5397 u112 112),Z954,Z954⟩,⟨Z1826,Z6270,Z1826,Z1826⟩,⟨(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R Z7466 u116 116),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4696 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1169 71),(R Z5592 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R u104 (R Z2078 u100 100) 104) u112 112),Z6760,(R (R u104 (R Z2078 u100 100) 104) u112 112),(R (R u104 (R Z2078 u100 100) 104) u112 112)⟩,⟨Z3323,(R Z7753 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u76 Z594 76),(R Z5029 u112 112),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1377,(R (R Z5694 u100 100) u117 117),Z1377,Z1377⟩,⟨Z2326,Z6887,Z2326,Z2326⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4299 u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u1 Z817 1),(R Z5315 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1694 65),(R Z5853 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2663 u116 116),Z7171,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z289,Z4566,Z289,Z289⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5436 u112 112),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1902,Z6466,Z1902,Z1902⟩,⟨(R u121 Z2953 121),(R Z7578 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z458,(R Z4930 u112 112),Z458,Z458⟩,⟨Z1212,(R Z5613 u117 117),Z1212,Z1212⟩,⟨(R u121 Z2128 121),Z6790,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3384,Z7804,Z3384,Z3384⟩⟩,⟨⟨(R u93 Z644 93),(R Z5051 u117 117),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u76 Z1426 76),(R Z5725 u112 112),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u126 Z2394 126),(R Z6922 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4422 u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z881,(R Z5348 u117 117),Z881,Z881⟩,⟨Z1729,Z5994,Z1729,Z1729⟩,⟨Z2735,Z7274,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z318 71),Z4627,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1088,(R Z5460 u117 117),Z1088,Z1088⟩,⟨(R u104 Z1953 104),Z6650,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z3071,(R Z7628 u116 116),Z3071,Z3071⟩⟩,⟨⟨Z483,Z4956,Z483,Z483⟩,⟨(R u57 Z1244 57),Z5641,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2186,Z6826,Z2186,Z2186⟩,Z3443⟩,⟨⟨Z687,(R Z5215 u112 112),Z687,Z687⟩,⟨(R u93 Z1485 93),(R Z5748 u117 117),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),Z6964,(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,Z4090⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4473 u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z908,Z5368,Z908,Z908⟩,⟨Z1765,Z6066,Z1765,Z1765⟩,⟨Z2832,(R Z7409 u116 116),Z2832,Z2832⟩⟩,⟨⟨(R u7 Z335 7),(R Z4662 u112 112),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1129,(R (R Z5490 u112 112) u117 117),Z1129,Z1129⟩,⟨(R u7 Z1995 7),Z6732,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3205 126),(R Z7732 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4992 u100 100),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5666 u100 100),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u43 Z2248 43),Z6860,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3506⟩,⟨⟨(R u7 Z723 7),(R Z5252 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1574 u29 29),Z5777,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u121 Z2541 121),Z7016,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4266 u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z779 u12 12),Z5290,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1652,(R Z5833 u117 117),Z1652,Z1652⟩,⟨(R (R Z2634 u59 59) u179 179),Z7122,(R (R Z2634 u59 59) u179 179),(R (R Z2634 u59 59) u179 179)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4527 u112 112),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z997 84),(R Z5401 u112 112),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1833,Z6358,Z1833,Z1833⟩,⟨(R u104 Z2912 104),(R Z7491 u28 28),(R u104 Z2912 104),(R u104 Z2912 104)⟩⟩,⟨⟨(R u65 Z418 65),Z4702,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1175 71),(R Z5596 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R u104 (R Z2082 u100 100) 104) u112 112),Z6766,(R (R u104 (R Z2082 u100 100) 104) u112 112),(R (R u104 (R Z2082 u100 100) 104) u112 112)⟩,⟨Z3352,(R Z7765 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u76 Z598 76),Z5034,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1385,(R Z5699 u100 100),Z1385,Z1385⟩,⟨Z2336,(R Z6891 u28 28),Z2336,Z2336⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4304,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z843 65),Z5321,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1701 65),(R Z5858 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2668,Z7220,Z2668,Z2668⟩⟩,⟨⟨Z293,Z4572,Z293,Z293⟩,⟨Z1023,(R Z5446 u100 100),Z1023,Z1023⟩,⟨(R Z1921 u117 117),Z6518,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2961 121),(R Z7590 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z467 76),Z4935,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u84 Z1220 84),Z5626,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2145,(R Z6804 u116 116),Z2145,Z2145⟩,⟨Z3390,Z7827,Z3390,Z3390⟩⟩,⟨⟨Z654,(R Z5196 u100 100),Z654,Z654⟩,⟨(R u76 Z1430 76),Z5730,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u43 Z2406 43),Z6928,(R u43 Z2406 43),(R u43 Z2406 43)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4442 u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z887 u20 20),(R Z5353 u100 100),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1743,Z6014,Z1743,Z1743⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7297 u28 28),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z322 71),Z4641,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5468,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1957,Z6713,Z1957,Z1957⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z7663,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z491,Z4961,Z491,Z491⟩,⟨(R u121 Z1270 121),(R Z5647 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u43 Z2196 43),(R Z6840 u28 28),(R u43 Z2196 43),(R u43 Z2196 43)⟩,Z3469⟩,⟨⟨(R Z702 u94 94),Z5219,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z5763,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z6978,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z4098⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4483 u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z917,Z5374,Z917,Z917⟩,⟨(R u43 Z1779 43),Z6114,(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨(R u63 Z2839 63),Z7427,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4667 u112 112),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1139 7),(R Z5495 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6741,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R (R Z7739 u28 28) u116 116),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z4998 u100 100) u117 117),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1338,(R Z5670 u100 100),Z1338,Z1338⟩,⟨Z2256,Z6865,Z2256,Z2256⟩,Z3522⟩,⟨⟨(R u71 Z739 71),Z5258,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u93 Z1590 93),(R Z5783 u117 117),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2560,Z7023,Z2560,Z2560⟩,(R Z4208 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4282,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z787,(R Z5296 u112 112),Z787,Z787⟩,⟨(R Z1656 u94 94),(R Z5840 u112 112),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2655,Z7145,Z2655,Z2655⟩⟩,⟨⟨Z265,Z4543,Z265,Z265⟩,⟨(R u84 Z1002 84),Z5406,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1877,(R Z6394 u116 116),Z1877,Z1877⟩,⟨(R Z2926 u116 116),Z7518,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4715 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1197,Z5602,Z1197,Z1197⟩,⟨(R u57 Z2091 57),Z6773,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3359,Z7779,Z3359,Z3359⟩⟩,⟨⟨(R Z625 u29 29),(R Z5039 u112 112),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1391,(R Z5705 u100 100),Z1391,Z1391⟩,⟨(R Z2345 u125 125),Z6895,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4322 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z851 65),Z5325,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1712,(R Z5869 u117 117),Z1712,Z1712⟩,⟨Z2674,(R (R Z7255 u28 28) u116 116),Z2674,Z2674⟩⟩,⟨⟨Z298,Z4580,Z298,Z298⟩,⟨(R u93 Z1051 93),(R (R Z5450 u100 100) u117 117),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1931,(R (R Z6562 u28 28) u116 116),Z1931,Z1931⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7595 u28 28) u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z473,Z4944,Z473,Z473⟩,⟨Z1224,Z5630,Z1224,Z1224⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6811,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3417,(R Z7832 u116 116),Z3417,Z3417⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5201 u112 112),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u84 (R u76 Z1434 76) 84),(R Z5735 u112 112),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R u43 Z2412 43),Z6939,(R u43 Z2412 43),(R u43 Z2412 43)⟩,Z4059⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4451,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z897,(R Z5358 u100 100),Z897,Z897⟩,⟨Z1756,Z6030,Z1756,Z1756⟩,⟨(R u126 Z2815 126),Z7304,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4649 u112 112),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1112,(R Z5481 u112 112),Z1112,Z1112⟩,⟨(R u104 Z1963 104),Z6718,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R Z3119 u116 116),(R (R Z7695 u28 28) u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u76 Z520 76),Z4981,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u121 Z1277 121),(R Z5655 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u43 Z2207 43),(R Z6845 u28 28),(R u43 Z2207 43),(R u43 Z2207 43)⟩,Z3489⟩,⟨⟨(R u7 Z707 7),Z5237,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1553,(R Z5768 u112 112),Z1553,Z1553⟩,⟨(R u57 Z2509 57),Z6988,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4104⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4491 u100 100),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z941 u20 20),(R Z5378 u117 117),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z1813 u100 100) u107 107),Z6138,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2858,(R Z7446 u28 28),Z2858,Z2858⟩⟩,⟨⟨(R u71 Z363 71),Z4676,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1146 7),Z5500,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2018 71),Z6748,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3301 126),(R Z7744 u28 28),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u76 Z586 76),Z5007,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1358,(R (R Z5683 u100 100) u117 117),Z1358,Z1358⟩,⟨Z2295,(R Z6872 u116 116),Z2295,Z2295⟩,Z3547⟩,⟨⟨(R u71 Z746 71),(R Z5264 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1614,(R Z5818 u112 112),Z1614,Z1614⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z7034 u116 116),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,Z4232⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4244,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z758,Z5272,Z758,Z758⟩,⟨Z1637,(R Z5824 u117 117),Z1637,Z1637⟩,⟨Z2611,(R Z7072 u28 28),Z2611,Z2611⟩⟩,⟨⟨Z194,(R (R Z4500 u100 100) u117 117),Z194,Z194⟩,⟨(R u84 Z948 84),(R Z5393 u117 117),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1820,Z6206,Z1820,Z1820⟩,⟨(R (R Z2877 u117 117) u127 127),Z7454,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4687,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u71 Z1163 71),(R Z5588 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u104 Z2059 104),Z6756,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨Z3319,(R Z7750 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u76 Z591 76),Z5016,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1372,(R (R Z5690 u100 100) u112 112),Z1372,Z1372⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6884,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4294,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u76 Z801 76),(R Z5307 u117 117),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u1 Z1672 1),(R (R Z5847 u112 112) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2660 u116 116),Z7155,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z272,Z4548,Z272,Z272⟩,⟨(R u84 Z1013 84),Z5415,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1897,Z6446,Z1897,Z1897⟩,⟨(R u121 Z2949 121),(R Z7530 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z446,(R Z4925 u100 100),Z446,Z446⟩,⟨(R Z1207 u20 20),(R Z5610 u112 112),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u121 Z2117 121),Z6784,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3378,Z7799,Z3378,Z3378⟩⟩,⟨⟨(R u93 Z635 93),Z5045,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u76 Z1423 76),(R Z5713 u117 117),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u126 Z2384 126),Z6910,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4350,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z864,(R Z5345 u112 112),Z864,Z864⟩,⟨Z1723,Z5978,Z1723,Z1723⟩,⟨(R Z2691 u20 20),Z7265,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4623 u112 112),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1077,(R Z5457 u112 112),Z1077,Z1077⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),Z6638,(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u121 Z3048 121),Z7614,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z480 76),Z4950,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1232,(R Z5636 u112 112),Z1232,Z1232⟩,⟨Z2180,Z6817,Z2180,Z2180⟩,Z3427⟩,⟨⟨Z682,Z5211,Z682,Z682⟩,⟨(R u76 Z1439 76),Z5744,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2449 u107 107) u112 112),(R Z6949 u28 28),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,Z4079⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4463,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z904 84),Z5365,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1761 u100 100),Z6050,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2826,Z7370,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4658 u112 112) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1126 u94 94),Z5486,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1990 7),Z6728,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3201 126),Z7717,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u76 Z574 76),Z4988,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5661 u100 100),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u43 Z2244 43),Z6856,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3501⟩,⟨⟨(R u7 Z719 7),(R Z5247 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u63 Z1563 63),Z5774,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u57 Z2524 57),Z7009,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4248,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z773,Z5287,Z773,Z773⟩,⟨Z1641,Z5829,Z1641,Z1641⟩,⟨Z2620,Z7079,Z2620,Z2620⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4516,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z956,(R Z5398 u112 112),Z956,Z956⟩,⟨Z1827,Z6294,Z1827,Z1827⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z7470,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u1 Z392 1),Z4698,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1171 71),(R Z5593 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u104 (R Z2079 u100 100) 104),Z6761,(R u104 (R Z2079 u100 100) 104),(R u104 (R Z2079 u100 100) 104)⟩,⟨Z3325,(R (R Z7757 u28 28) u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u76 Z595 76),Z5030,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1379,(R Z5695 u100 100),Z1379,Z1379⟩,⟨Z2330,Z6888,Z2330,Z2330⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4300 u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u1 Z823 1),Z5316,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1695 65),Z5854,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2664 u116 116),Z7195,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z290,Z4567,Z290,Z290⟩,⟨(R (R u84 Z1020 84) u116 116),Z5441,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1908,Z6478,Z1908,Z1908⟩,⟨(R u121 Z2955 121),Z7587,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z459,Z4931,Z459,Z459⟩,⟨(R u84 Z1215 84),Z5614,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z2131 u107 107),(R Z6791 u116 116),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3385,(R Z7813 u116 116),Z3385,Z3385⟩⟩,⟨⟨Z647,(R Z5052 u117 117),Z647,Z647⟩,⟨Z1427,Z5727,Z1427,Z1427⟩,⟨Z2401,Z6924,Z2401,Z2401⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4424 u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z882,Z5349,Z882,Z882⟩,⟨Z1731,Z5998,Z1731,Z1731⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z7276 u116 116),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z319 71),Z4631,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5462,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u104 Z1954 104),Z6690,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R (R (R Z3092 u58 58) u59 59) u64 64) u188 188),(R Z7633 u28 28),(R (R (R (R Z3092 u58 58) u59 59) u64 64) u188 188),(R (R (R (R Z3092 u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨Z484,Z4958,Z484,Z484⟩,⟨(R u57 Z1245 57),(R Z5643 u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2187,Z6831,Z2187,Z2187⟩,Z3445⟩,⟨⟨Z696,Z5216,Z696,Z696⟩,⟨(R u93 Z1487 93),Z5750,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6969 u116 116),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z4091⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4474 u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z909,(R Z5369 u117 117),Z909,Z909⟩,⟨(R u43 Z1767 43),Z6070,(R u43 Z1767 43),(R u43 Z1767 43)⟩,⟨(R u63 Z2833 63),(R Z7413 u28 28),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4663 u112 112),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1132 7),(R Z5491 u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1996 7),Z6733,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3207 126),(R Z7734 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z579 76),(R (R Z4995 u100 100) u112 112),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1322,(R Z5667 u100 100),Z1322,Z1322⟩,⟨(R u43 Z2250 43),(R Z6861 u116 116),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3517⟩,⟨⟨(R u7 Z725 7),(R Z5253 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u93 Z1580 93),(R Z5779 u117 117),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u121 Z2542 121),Z7018,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4189⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4268 u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z780 u12 12),(R Z5293 u112 112),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1653 u94 94),Z5835,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R (R Z2635 u59 59) u179 179),Z7127,(R (R Z2635 u59 59) u179 179),(R (R Z2635 u59 59) u179 179)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4531,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z998 84),Z5403,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1834,Z6370,Z1834,Z1834⟩,⟨(R u104 Z2914 104),(R Z7502 u28 28),(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u65 Z421 65),Z4703,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1182,Z5598,Z1182,Z1182⟩,⟨Z2083,Z6767,Z2083,Z2083⟩,⟨Z3353,(R Z7767 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z599,(R Z5036 u112 112),Z599,Z599⟩,⟨Z1388,(R Z5700 u100 100),Z1388,Z1388⟩,⟨Z2339,Z6892,Z2339,Z2339⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4306,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z845 65),Z5322,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1703 65),Z5860,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2669,(R Z7225 u116 116),Z2669,Z2669⟩⟩,⟨⟨Z294,(R Z4574 u117 117),Z294,Z294⟩,⟨(R Z1044 u29 29),(R (R Z5447 u100 100) u112 112),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R Z1922 u117 117),(R Z6538 u28 28),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2962 121),(R Z7591 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z469 76),(R Z4940 u100 100),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u84 Z1221 84),Z5627,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2151,Z6806,Z2151,Z2151⟩,⟨Z3412,(R Z7828 u116 116),Z3412,Z3412⟩⟩,⟨⟨Z657,Z5197,Z657,Z657⟩,⟨(R u84 Z1431 84),(R Z5732 u112 112),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u63 (R u43 Z2407 43) 63),Z6935,(R u63 (R u43 Z2407 43) 63),(R u63 (R u43 Z2407 43) 63)⟩,Z3898⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4443 u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z891 84),(R Z5355 u100 100),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1744,Z6018,Z1744,Z1744⟩,⟨(R u126 Z2809 126),Z7299,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z324 71),Z4642,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1103,(R Z5469 u117 117),Z1103,Z1103⟩,⟨Z1960,Z6714,Z1960,Z1960⟩,⟨Z3104,Z7674,Z3104,Z3104⟩⟩,⟨⟨Z493,(R Z4962 u117 117),Z493,Z493⟩,⟨(R u121 Z1271 121),(R Z5648 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u43 Z2198 43),(R Z6841 u28 28),(R u43 Z2198 43),(R u43 Z2198 43)⟩,Z3470⟩,⟨⟨(R Z703 u94 94),Z5220,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5764 u117 117),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R Z6982 u28 28),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩,Z4099⟩⟩,⟨⟨⟨Z141,(R (R Z4485 u100 100) u112 112),Z141,Z141⟩,⟨Z928,(R Z5375 u112 112),Z928,Z928⟩,⟨(R u43 Z1782 43),Z6118,(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨(R u63 Z2840 63),(R Z7432 u116 116),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4668 u112 112),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1141 7),Z5496,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6744,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R Z7740 u28 28),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u76 Z583 76),(R Z5000 u100 100),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R Z1339 u94 94),(R (R Z5680 u100 100) u112 112),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2259,Z6866,Z2259,Z2259⟩,Z3524⟩,⟨⟨(R u71 Z740 71),(R Z5261 u112 112),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u93 Z1591 93),(R Z5784 u117 117),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2576,Z7024,Z2576,Z2576⟩,Z4216⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4286 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u76 Z790 76),Z5298,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R Z1658 u94 94),(R Z5841 u112 112),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2656,Z7148,Z2656,Z2656⟩⟩,⟨⟨Z267,Z4544,Z267,Z267⟩,⟨(R u84 Z1004 84),(R Z5408 u117 117),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1879,(R Z6410 u28 28),Z1879,Z1879⟩,⟨(R u57 Z2945 57),(R Z7525 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4716 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1198,Z5603,Z1198,Z1198⟩,⟨(R u57 Z2093 57),Z6780,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3372,(R Z7780 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u93 Z628 93),(R Z5040 u112 112),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1392,Z5709,Z1392,Z1392⟩,⟨(R Z2346 u125 125),Z6897,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4324 u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z853 65),(R Z5340 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1713,Z5954,Z1713,Z1713⟩,⟨Z2677,(R Z7256 u28 28),Z2677,Z2677⟩⟩,⟨⟨(R u7 Z304 7),Z4582,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u93 Z1054 93),(R Z5451 u100 100),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),Z6586,(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7596 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z476,(R Z4945 u112 112),Z476,Z476⟩,⟨(R u84 Z1225 84),(R Z5632 u112 112),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6812,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3420,(R Z7838 u116 116),Z3420,Z3420⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5202,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u84 Z1435 84),(R Z5736 u112 112),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u63 (R u43 Z2413 43) 63),Z6940,(R u63 (R u43 Z2413 43) 63),(R u63 (R u43 Z2413 43) 63)⟩,Z4062⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4454 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z899,(R (R Z5359 u100 100) u117 117),Z899,Z899⟩,⟨Z1757,Z6034,Z1757,Z1757⟩,⟨(R u126 Z2816 126),(R Z7305 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4650 u112 112),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1114,Z5482,Z1114,Z1114⟩,⟨(R u104 Z1965 104),Z6720,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z3120,(R Z7696 u28 28),Z3120,Z3120⟩⟩,⟨⟨(R u76 Z522 76),Z4983,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5656 u100 100) u112 112),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R (R (R u43 Z2210 43) u59 59) u171 171),(R (R Z6846 u28 28) u116 116),(R (R (R u43 Z2210 43) u59 59) u171 171),(R (R (R u43 Z2210 43) u59 59) u171 171)⟩,Z3491⟩,⟨⟨(R u7 Z710 7),Z5239,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1558,(R Z5769 u112 112),Z1558,Z1558⟩,⟨(R u57 Z2512 57),(R Z6994 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R Z4106 u117 117)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4492 u100 100),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R Z942 u20 20),Z5379,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1814 u100 100),Z6142,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z7449 u28 28),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4679 u117 117),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u7 Z1148 7),(R Z5503 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2019 71),Z6749,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3303 126),(R Z7745 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u76 Z587 76),(R Z5008 u117 117),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z5685 u100 100),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩,⟨Z2310,Z6878,Z2310,Z2310⟩,Z3550⟩,⟨⟨(R u71 Z748 71),Z5266,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z5819 u112 112) u117 117),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z7058 u28 28),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,Z4233⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4245,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z761,(R Z5273 u117 117),Z761,Z761⟩,⟨Z1638,Z5825,Z1638,Z1638⟩,⟨(R Z2612 u116 116),Z7074,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4504 u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z950 84),Z5394,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1821,Z6218,Z1821,Z1821⟩,⟨Z2878,(R Z7459 u116 116),Z2878,Z2878⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4688,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u71 Z1165 71),(R Z5590 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u104 Z2072 104),Z6757,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z3321,(R Z7751 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u76 Z592 76),(R Z5017 u117 117),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1373,(R (R Z5691 u100 100) u112 112),Z1373,Z1373⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6885,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4295,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z808 u112 112),(R Z5308 u117 117),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R u65 Z1689 65),(R (R Z5848 u112 112) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2661 u116 116),(R Z7156 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z287,Z4559,Z287,Z287⟩,⟨(R u84 Z1017 84),(R Z5431 u100 100),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1898,Z6450,Z1898,Z1898⟩,⟨(R u121 Z2951 121),Z7553,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z450,Z4926,Z450,Z450⟩,⟨(R u84 Z1209 84),Z5611,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 Z2119 121),Z6785,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3380,(R Z7801 u116 116),Z3380,Z3380⟩⟩,⟨⟨(R u93 Z637 93),(R Z5047 u117 117),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1424,Z5714,Z1424,Z1424⟩,⟨(R u126 Z2391 126),(R Z6915 u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4356 u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z869,Z5346,Z869,Z869⟩,⟨Z1724,Z5982,Z1724,Z1724⟩,⟨(R Z2692 u20 20),Z7268,(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4624 u112 112),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1079,Z5458,Z1079,Z1079⟩,⟨(R u104 Z1951 104),Z6642,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u121 Z3059 121),(R Z7616 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4954 u100 100),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1235,(R Z5639 u117 117),Z1235,Z1235⟩,⟨Z2183,Z6822,Z2183,Z2183⟩,Z3428⟩,⟨⟨Z683,Z5212,Z683,Z683⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5745,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),Z6955,(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,Z4082⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4470 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z905 84),(R Z5366 u112 112),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1762 u100 100),Z6054,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u63 Z2827 63),Z7379,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4659 u112 112) u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1127 u94 94),(R Z5488 u112 112),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1992 7),(R Z6729 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3202 126),(R Z7728 u116 116),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u76 Z576 76),Z4989,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5664 u100 100),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u43 Z2245 43),Z6857,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3503⟩,⟨⟨(R u7 Z720 7),(R Z5248 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u63 Z1571 63),(R Z5775 u117 117),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u57 Z2525 57),Z7012,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4262,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z774,(R Z5288 u117 117),Z774,Z774⟩,⟨Z1642,Z5830,Z1642,Z1642⟩,⟨Z2623,(R Z7097 u28 28),Z2623,Z2623⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4523,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z958,(R (R Z5399 u112 112) u117 117),Z958,Z958⟩,⟨Z1828,Z6334,Z1828,Z1828⟩,⟨(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R Z7472 u116 116),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u1 Z398 1),Z4699,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1172 71),(R (R Z5594 u100 100) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R u104 Z2080 104) u112 112),(R Z6762 u116 116),(R (R u104 Z2080 104) u112 112),(R (R u104 Z2080 104) u112 112)⟩,⟨Z3326,(R Z7763 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u76 Z596 76),(R Z5032 u117 117),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1381,(R Z5696 u100 100),Z1381,Z1381⟩,⟨Z2332,Z6889,Z2332,Z2332⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4302,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u1 Z825 1),Z5319,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1698 65),Z5855,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2665,(R Z7200 u116 116),Z2665,Z2665⟩⟩,⟨⟨Z291,Z4570,Z291,Z291⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5443 u100 100),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1919,(R Z6486 u116 116),Z1919,Z1919⟩,⟨(R u121 Z2956 121),(R Z7588 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z460,Z4932,Z460,Z460⟩,⟨Z1217,Z5615,Z1217,Z1217⟩,⟨Z2136,Z6792,Z2136,Z2136⟩,⟨Z3386,Z7819,Z3386,Z3386⟩⟩,⟨⟨Z652,Z5054,Z652,Z652⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z5728 u117 117),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R u43 Z2402 43),Z6925,(R u43 Z2402 43),(R u43 Z2402 43)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4431,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z884,Z5350,Z884,Z884⟩,⟨Z1732,Z6002,Z1732,Z1732⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z7288 u116 116),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4636 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5465,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1955,(R Z6694 u116 116),Z1955,Z1955⟩,⟨(R (R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64) u188 188),Z7639,(R (R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64) u188 188),(R (R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨Z485,(R Z4959 u112 112),Z485,Z485⟩,⟨(R u121 Z1265 121),Z5644,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2188,Z6833,Z2188,Z2188⟩,Z3446⟩,⟨⟨(R Z699 u94 94),Z5217,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u93 Z1490 93),(R Z5761 u112 112),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2461,(R Z6972 u28 28),Z2461,Z2461⟩,(R Z4095 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4476 u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z910,Z5370,Z910,Z910⟩,⟨(R u43 Z1770 43),Z6074,(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨(R u63 Z2836 63),Z7416,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4665 u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1135 7),(R Z5492 u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1997 7),(R Z6738 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R (R Z3210 u94 94) u125 125) 126),(R Z7737 u28 28),(R u126 (R (R Z3210 u94 94) u125 125) 126),(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4996 u100 100),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1336 u94 94),(R (R Z5668 u100 100) u117 117),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2253,Z6862,Z2253,Z2253⟩,Z3519⟩,⟨⟨(R u71 Z733 71),(R (R Z5254 u100 100) u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u93 Z1581 93),Z5780,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u121 Z2547 121),(R Z7020 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4190⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4270,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z783 u12 12),(R (R Z5294 u112 112) u117 117),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1654 u94 94),(R Z5838 u112 112),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2651,(R Z7133 u28 28),Z2651,Z2651⟩⟩,⟨⟨Z247,Z4535,Z247,Z247⟩,⟨(R u84 Z999 84),(R Z5404 u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1838,Z6374,Z1838,Z1838⟩,⟨(R u104 Z2920 104),Z7508,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u65 Z422 65),Z4704,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1184,Z5600,Z1184,Z1184⟩,⟨(R u57 (R u43 Z2086 43) 57),Z6771,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨Z3355,(R (R Z7768 u28 28) u116 116),Z3355,Z3355⟩⟩,⟨⟨(R Z620 u29 29),(R Z5037 u112 112),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1389,(R (R Z5702 u100 100) u117 117),Z1389,Z1389⟩,⟨(R Z2342 u125 125),Z6893,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4307,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z847 65),(R Z5323 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1704 65),(R Z5864 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2671,(R Z7249 u28 28),Z2671,Z2671⟩⟩,⟨⟨Z295,(R Z4576 u117 117),Z295,Z295⟩,⟨Z1046,(R Z5448 u100 100),Z1046,Z1046⟩,⟨(R Z1923 u117 117),(R Z6542 u28 28),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2963 121),(R Z7593 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z470 76),Z4941,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1222,(R Z5628 u117 117),Z1222,Z1222⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6808 u28 28),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3413,Z7829,Z3413,Z3413⟩⟩,⟨⟨Z663,Z5198,Z663,Z663⟩,⟨(R u76 Z1432 76),(R Z5733 u112 112),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u63 Z2409 63),(R Z6936 u28 28),(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3955⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4446,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z892 84),(R (R Z5356 u100 100) u112 112),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1746,(R Z6022 u116 116),Z1746,Z1746⟩,⟨(R u126 Z2812 126),Z7300,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z325 71),Z4643,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1105,Z5470,Z1105,Z1105⟩,⟨(R u104 Z1961 104),Z6715,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z3116,(R Z7690 u28 28),Z3116,Z3116⟩⟩,⟨⟨(R u43 Z512 43),Z4964,(R u43 Z512 43),(R u43 Z512 43)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5650,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u43 Z2202 43),(R Z6842 u28 28),(R u43 Z2202 43),(R u43 Z2202 43)⟩,Z3471⟩,⟨⟨(R Z704 u94 94),(R Z5235 u100 100),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5765,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),Z6985,(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩,Z4102⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z4486 u100 100) u112 112),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R Z938 u20 20),Z5376,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1788,Z6126,Z1788,Z1788⟩,⟨Z2848,Z7437,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z361 71),Z4674,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1143 7),Z5497,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6745,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R Z7741 u28 28),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u76 Z584 76),(R Z5005 u112 112),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R Z1340 u94 94),(R Z5681 u100 100),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u76 Z2284 76),(R Z6867 u116 116),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3545⟩,⟨⟨(R u71 Z742 71),Z5262,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1604 u127 127),Z5786,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z7026,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,(R Z4226 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4288 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u76 Z795 76),(R Z5299 u117 117),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1659,(R (R Z5843 u112 112) u117 117),Z1659,Z1659⟩,⟨Z2657,Z7149,Z2657,Z2657⟩⟩,⟨⟨Z268,Z4545,Z268,Z268⟩,⟨(R u84 Z1007 84),Z5409,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1885,Z6422,Z1885,Z1885⟩,⟨(R u57 Z2946 57),(R Z7527 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4723,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1202,(R Z5604 u117 117),Z1202,Z1202⟩,⟨(R u57 (R u43 Z2095 43) 57),Z6781,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨Z3373,Z7791,Z3373,Z3373⟩⟩,⟨⟨Z629,Z5042,Z629,Z629⟩,⟨Z1393,(R Z5710 u112 112),Z1393,Z1393⟩,⟨(R Z2347 u125 125),Z6898,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4330,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z854 65),Z5341,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1717,Z5958,Z1717,Z1717⟩,⟨Z2678,Z7258,Z2678,Z2678⟩⟩,⟨⟨(R u7 Z305 7),Z4583,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u93 Z1060 93),(R Z5452 u100 100),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R (R (R Z1946 u40 40) u46 46) u166 166),Z6602,(R (R (R Z1946 u40 40) u46 46) u166 166),(R (R (R Z1946 u40 40) u46 46) u166 166)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7602,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z477 76),Z4946,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u84 Z1226 84),(R Z5633 u112 112),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2164,Z6814,Z2164,Z2164⟩,⟨Z3422,Z7841,Z3422,Z3422⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5204 u117 117),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u76 Z1436 76),Z5738,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u63 Z2417 63),Z6942,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z4063⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4455 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z901 84),(R Z5360 u100 100),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1758,Z6038,Z1758,Z1758⟩,⟨(R u126 Z2818 126),(R Z7322 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4651 u112 112),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1118,Z5483,Z1118,Z1118⟩,⟨(R u104 Z1966 104),(R Z6721 u28 28),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R Z3121 u116 116),(R Z7710 u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4984 u112 112),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5657 u100 100),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R (R (R u43 Z2212 43) u59 59) u171 171),(R Z6847 u28 28),(R (R (R u43 Z2212 43) u59 59) u171 171),(R (R (R u43 Z2212 43) u59 59) u171 171)⟩,Z3495⟩,⟨⟨(R u7 Z713 7),(R Z5243 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1559,(R (R Z5770 u112 112) u117 117),Z1559,Z1559⟩,⟨(R u57 Z2518 57),(R (R Z6999 u28 28) u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R Z4107 u117 117)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z4495 u100 100),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z943,Z5380,Z943,Z943⟩,⟨(R (R Z1815 u100 100) u107 107),Z6154,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z7450 u28 28),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z365 71),Z4683,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1149 7),(R Z5504 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2021 71),Z6751,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3305 126),(R (R Z7746 u28 28) u116 116),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u76 Z588 76),Z5010,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R Z5687 u100 100) u112 112),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩,⟨Z2313,(R Z6879 u116 116),Z2313,Z2313⟩,Z3611⟩,⟨⟨(R u71 Z749 71),Z5269,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z5820 u112 112),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2607 u116 116),Z7060,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z4235⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4246,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z762,Z5275,Z762,Z762⟩,⟨Z1639,Z5826,Z1639,Z1639⟩,⟨Z2613,Z7075,Z2613,Z2613⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4506 u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z952 84),Z5395,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1822,Z6234,Z1822,Z1822⟩,⟨Z2885,Z7461,Z2885,Z2885⟩⟩,⟨⟨Z387,(R Z4695 u117 117),Z387,Z387⟩,⟨(R u71 Z1167 71),(R (R Z5591 u100 100) u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R u104 (R Z2077 u100 100) 104) u112 112),Z6758,(R (R u104 (R Z2077 u100 100) 104) u112 112),(R (R u104 (R Z2077 u100 100) 104) u112 112)⟩,⟨Z3322,(R (R Z7752 u28 28) u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u76 Z593 76),Z5019,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1375,(R Z5693 u100 100),Z1375,Z1375⟩,⟨(R (R Z2321 u61 61) u173 173),Z6886,(R (R Z2321 u61 61) u173 173),(R (R Z2321 u61 61) u173 173)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4298 u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z814 1),Z5310,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1692 65),(R Z5850 u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2662 u116 116),(R Z7170 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z288,(R Z4562 u112 112),Z288,Z288⟩,⟨(R (R u84 Z1018 84) u116 116),Z5435,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1899,Z6462,Z1899,Z1899⟩,⟨(R u121 Z2952 121),(R Z7568 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z457,Z4927,Z457,Z457⟩,⟨Z1210,Z5612,Z1210,Z1210⟩,⟨(R u121 Z2126 121),Z6787,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3382,Z7802,Z3382,Z3382⟩⟩,⟨⟨(R u93 Z641 93),Z5049,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u84 Z1425 84),Z5715,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u126 Z2393 126),Z6920,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4421 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z873,Z5347,Z873,Z873⟩,⟨Z1726,(R Z5990 u28 28),Z1726,Z1726⟩,⟨Z2731,(R Z7270 u116 116),Z2731,Z2731⟩⟩,⟨⟨(R u7 Z317 7),Z4626,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1082,Z5459,Z1082,Z1082⟩,⟨(R u104 Z1952 104),(R Z6646 u116 116),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z7621 u116 116),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u76 Z482 76),Z4955,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u57 Z1239 57),Z5640,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2185,Z6823,Z2185,Z2185⟩,Z3441⟩,⟨⟨Z685,Z5214,Z685,Z685⟩,⟨(R u93 Z1484 93),(R Z5747 u117 117),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z6961 u28 28),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z4083⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4472 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z906 84),Z5367,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1764 u100 100),Z6058,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u63 Z2830 63),Z7404,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z334,(R Z4661 u112 112),Z334,Z334⟩,⟨(R Z1128 u94 94),(R Z5489 u112 112),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1993 7),Z6731,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3204 126),Z7731,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4991 u100 100),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z5665 u100 100) u112 112),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u43 Z2247 43),Z6859,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3505⟩,⟨⟨(R u7 Z722 7),(R (R Z5251 u100 100) u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u63 Z1572 63),Z5776,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R u121 Z2535 121),(R Z7014 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4263,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z778,Z5289,Z778,Z778⟩,⟨Z1649,(R Z5832 u117 117),Z1649,Z1649⟩,⟨Z2632,Z7107,Z2632,Z2632⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4526 u112 112),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z969,(R Z5400 u112 112),Z969,Z969⟩,⟨Z1832,Z6354,Z1832,Z1832⟩,⟨(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R Z7486 u116 116),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u65 Z415 65),Z4700,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1174 71),(R Z5595 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u112 112),Z6764,(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112)⟩,⟨Z3351,(R (R Z7764 u28 28) u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u76 Z597 76),Z5033,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1384,(R (R Z5698 u100 100) u117 117),Z1384,Z1384⟩,⟨Z2334,Z6890,Z2334,Z2334⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4303,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z840 65),(R Z5320 u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1700 65),(R Z5857 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2667,(R Z7217 u28 28),Z2667,Z2667⟩⟩,⟨⟨Z292,Z4571,Z292,Z292⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5444 u100 100),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R Z1920 u117 117),Z6506,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2957 121),(R Z7589 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4933 u117 117),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u84 Z1219 84),(R Z5625 u112 112),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2140,Z6798,Z2140,Z2140⟩,⟨Z3388,(R Z7821 u116 116),Z3388,Z3388⟩⟩,⟨⟨Z653,Z5193,Z653,Z653⟩,⟨(R u84 Z1429 84),Z5729,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u63 Z2404 63),Z6926,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4439,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z885 u20 20),(R Z5352 u100 100),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1734,Z6006,Z1734,Z1734⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z7292 u116 116),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z321 71),Z4639,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5466 u112 112),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1956,(R Z6710 u116 116),Z1956,Z1956⟩,⟨(R (R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64) u188 188),(R (R Z7650 u28 28) u116 116),(R (R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64) u188 188),(R (R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨Z486,Z4960,Z486,Z486⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5645,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u43 Z2194 43),(R Z6837 u116 116),(R u43 Z2194 43),(R u43 Z2194 43)⟩,Z3447⟩,⟨⟨(R Z701 u94 94),(R Z5218 u117 117),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z5762,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),Z6976,(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,(R Z4096 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4482 u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z915,Z5371,Z915,Z915⟩,⟨(R u43 Z1773 43),(R Z6094 u116 116),(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨Z2838,(R Z7421 u116 116),Z2838,Z2838⟩⟩,⟨⟨(R u7 Z339 7),(R Z4666 u112 112),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1137 7),Z5494,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6740,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u63 Z3231 63),(R Z7738 u28 28),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4997 u100 100),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1337 u94 94),(R Z5669 u100 100),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2254,Z6863,Z2254,Z2254⟩,Z3521⟩,⟨⟨(R u71 Z736 71),(R Z5256 u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u93 Z1582 93),Z5781,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u121 Z2548 121),Z7021,(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z4205 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4274,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u76 Z785 76),(R Z5295 u112 112),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1655 u94 94),(R (R Z5839 u112 112) u117 117),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2652,(R Z7136 u28 28),Z2652,Z2652⟩⟩,⟨⟨Z263,(R Z4539 u117 117),Z263,Z263⟩,⟨(R u84 Z1001 84),Z5405,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1871,Z6386,Z1871,Z1871⟩,⟨(R u104 Z2924 104),(R Z7512 u28 28),(R u104 Z2924 104),(R u104 Z2924 104)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4712 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1191,(R Z5601 u112 112),Z1191,Z1191⟩,⟨(R u57 Z2089 57),Z6772,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3357,Z7778,Z3357,Z3357⟩⟩,⟨⟨Z621,(R (R Z5038 u112 112) u117 117),Z621,Z621⟩,⟨Z1390,(R (R Z5703 u100 100) u117 117),Z1390,Z1390⟩,⟨(R Z2344 u125 125),Z6894,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3663⟩⟩,⟨⟨⟨Z35,(R Z4321 u100 100),Z35,Z35⟩,⟨(R u65 Z849 65),Z5324,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1706,Z5866,Z1706,Z1706⟩,⟨Z2672,(R Z7254 u28 28),Z2672,Z2672⟩⟩,⟨⟨Z296,Z4578,Z296,Z296⟩,⟨(R Z1049 u29 29),(R Z5449 u100 100),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1924,(R Z6554 u28 28),Z1924,Z1924⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7594 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z472,Z4942,Z472,Z472⟩,⟨Z1223,Z5629,Z1223,Z1223⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6810,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3415,Z7831,Z3415,Z3415⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5200,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1433,(R (R Z5734 u112 112) u117 117),Z1433,Z1433⟩,⟨(R u63 Z2411 63),Z6938,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z4055⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4450,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z894 84),(R Z5357 u100 100),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1755,Z6026,Z1755,Z1755⟩,⟨(R u126 Z2813 126),Z7303,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4644,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1108,Z5471,Z1108,Z1108⟩,⟨(R u104 Z1962 104),Z6716,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R Z3118 u116 116),(R Z7693 u28 28),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4979 u100 100),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u121 Z1276 121),(R Z5653 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u43 Z2204 43),(R Z6844 u28 28),(R u43 Z2204 43),(R u43 Z2204 43)⟩,Z3472⟩,⟨⟨Z705,Z5236,Z705,Z705⟩,⟨(R (R u93 Z1499 93) u125 125),Z5766,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2507,Z6986,Z2507,Z2507⟩,Z4103⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4490 u100 100),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z940 u20 20),Z5377,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1803,Z6134,Z1803,Z1803⟩,⟨Z2857,(R Z7442 u116 116),Z2857,Z2857⟩⟩,⟨⟨(R u71 Z362 71),Z4675,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1145 7),(R Z5499 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2016 71),(R Z6746 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R Z7742 u28 28),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u76 Z585 76),Z5006,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1341,(R Z5682 u100 100),Z1341,Z1341⟩,⟨(R (R (R Z2289 u100 100) u107 107) u112 112),Z6868,(R (R (R Z2289 u100 100) u107 107) u112 112),(R (R (R Z2289 u100 100) u107 107) u112 112)⟩,Z3546⟩,⟨⟨(R u71 Z745 71),Z5263,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1606,(R Z5817 u112 112),Z1606,Z1606⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z7032 u116 116),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,(R Z4227 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4290,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u76 Z796 76),Z5301,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u1 Z1663 1),(R Z5844 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2658,(R Z7150 u116 116),Z2658,Z2658⟩⟩,⟨⟨Z269,Z4546,Z269,Z269⟩,⟨(R u84 Z1008 84),Z5410,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1888,Z6434,Z1888,Z1888⟩,⟨(R u57 Z2947 57),(R Z7528 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z436,Z4724,Z436,Z436⟩,⟨(R Z1203 u20 20),Z5606,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u57 Z2102 57),Z6782,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3375,Z7795,Z3375,Z3375⟩⟩,⟨⟨(R u93 Z631 93),(R Z5043 u117 117),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1421,Z5711,Z1421,Z1421⟩,⟨(R u126 Z2380 126),(R Z6899 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4338,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z856 65),Z5342,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1718,Z5962,Z1718,Z1718⟩,⟨Z2680,Z7261,Z2680,Z2680⟩⟩,⟨⟨(R u7 Z306 7),Z4584,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1072 u117 117),Z5454,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),Z6614,(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7605,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u76 Z478 76),Z4947,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u84 Z1227 84),(R (R Z5634 u112 112) u117 117),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2173,Z6815,Z2173,Z2173⟩,⟨Z3424,(R Z7849 u116 116),Z3424,Z3424⟩⟩,⟨⟨Z679,Z5206,Z679,Z679⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z5739 u117 117),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u63 (R u43 Z2418 43) 63),Z6943,(R u63 (R u43 Z2418 43) 63),(R u63 (R u43 Z2418 43) 63)⟩,Z4071⟩⟩,⟨⟨⟨Z87,Z4459,Z87,Z87⟩,⟨(R u84 Z902 84),(R Z5361 u100 100),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1759 u100 100),Z6042,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R Z2821 u117 117),Z7337,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4654 u112 112),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1123 u94 94),(R Z5484 u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1975,Z6723,Z1975,Z1975⟩,⟨(R Z3123 u116 116),Z7714,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R Z545 u107 107),Z4985,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1288,(R Z5658 u100 100),Z1288,Z1288⟩,⟨Z2242,Z6848,Z2242,Z2242⟩,Z3498⟩,⟨⟨(R u7 Z714 7),Z5244,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u63 Z1560 63),(R Z5771 u112 112),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u57 Z2521 57),(R Z7000 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z4110⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),(R Z4496 u100 100),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u84 Z944 84),(R Z5390 u112 112),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R (R Z1816 u100 100) u107 107),Z6158,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R Z2874 u117 117),(R (R Z7451 u28 28) u116 116),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4684,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u71 Z1158 71),Z5506,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2022 71),Z6752,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3315 u112 112) u127 127),(R Z7747 u28 28),(R (R Z3315 u112 112) u127 127),(R (R Z3315 u112 112) u127 127)⟩⟩,⟨⟨(R u76 Z589 76),(R Z5014 u112 112),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1369,(R (R Z5688 u100 100) u112 112),Z1369,Z1369⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6881 u116 116),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3613⟩,⟨⟨(R u71 Z751 71),(R Z5270 u112 112),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z5821 u112 112),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R Z2608 u116 116),Z7061,(R Z2608 u116 116),(R Z2608 u116 116)⟩,(R Z4239 u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34699 ok34699)
