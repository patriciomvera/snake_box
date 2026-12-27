import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s32759 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 918828887084204043) (lf 90117) (lf 90117)) (node (lf 4362346527) (lf 131953475846196) (lf 4362346527) (lf 4362346527)) (node (lf 13356277955) (lf 1071957875511640072) (lf 13356277955) (lf 13356277955)) (node (lf 61030076604459) (lf 828753601639006240) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 9740205138888510980100) (lf 16644104312) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1450151) (lf 8412580091001303466042) (lf 1450151) (lf 1450151)) (node (lf 44535388921925) (lf 8191075021639542636556) (lf 44535388921925) (lf 44535388921925)) (node (lf 974947) (lf 7969930278730879074340) (lf 974947) (lf 974947))) (node (node (lf 5435957257) (lf 1080976068271767576) (lf 5435957257) (lf 5435957257)) (node (lf 16040468655) (lf 16643981384) (lf 16040468655) (lf 16040468655)) (node (lf 1794259) (lf 7231844334202947633172) (lf 1794259) (lf 1794259)) (node (lf 3178765) (lf 7969903263730184568880) (lf 3178765) (lf 3178765))) (node (node (lf 48929945346057) (lf 98967589650476) (lf 48929945346057) (lf 48929945346057)) (node (lf 101717107859607) (lf 9372063007504822370404) (lf 101717107859607) (lf 101717107859607)) (node (lf 6308954192) (lf 909809593067487254) (lf 6308954192) (lf 6308954192)) (lf 3260743))) (node (node (node (lf 1335429) (lf 837769590141796363) (lf 1335429) (lf 1335429)) (node (lf 2617548835) (lf 8633913996089433210934) (lf 2617548835) (lf 2617548835)) (node (lf 11953940561512599404548) (lf 8781559980984648679432) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 69826572574827) (lf 999900283084193824) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 80999653353768227677749252) (lf 85766739034136) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 25841543503907) (lf 136351925076026) (lf 25841543503907) (lf 25841543503907)) (node (lf 14027432077) (lf 792710504392294412) (lf 14027432077) (lf 14027432077)) (node (lf 8121147495) (lf 999900283486847014) (lf 8121147495) (lf 8121147495))) (node (node (lf 1543675923) (lf 1117024657037197336) (lf 1543675923) (lf 1543675923)) (node (lf 132503030849709) (lf 1144050653250650184) (lf 132503030849709) (lf 132503030849709)) (node (lf 16577716375) (lf 909808493555859476) (lf 16577716375) (lf 16577716375)) (node (lf 3293461) (lf 1071964475802632260) (lf 3293461) (lf 3293461))) (node (node (lf 120407060603027) (lf 1053936877918814252) (lf 120407060603027) (lf 120407060603027)) (node (lf 16711622837) (lf 7453115184498247565320) (lf 16711622837) (lf 16711622837)) (node (lf 15772475619) (lf 6051252716781923729434) (lf 15772475619) (lf 15772475619)) (lf 3309935))) (node (node (node (lf 4630585349) (lf 1116994971498381370) (lf 4630585349) (lf 4630585349)) (node (lf 55528894275619) (lf 1116992771199664182) (lf 55528894275619) (lf 55528894275619)) (node (lf 12027736546106405347334) (lf 8191020978444014092300) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 132507192090855) (lf 7674755349754201849888) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 139275) (lf 12080021528) (lf 139275) (lf 139275)) (node (lf 8633913990596238000266) (lf 1144019866924679232) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14966989007) (lf 936825693676224524) (lf 14966989007) (lf 14966989007)) (node (lf 991350) (lf 7453277332776530870314) (lf 991350) (lf 991350))) (node (node (lf 1220629) (lf 837755297430192156) (lf 1220629) (lf 1220629)) (node (lf 3959857203) (lf 125358956118106) (lf 3959857203) (lf 3959857203)) (node (lf 50033349713947) (lf 7305604289999667413014) (lf 50033349713947) (lf 50033349713947)) (node (lf 3277089) (lf 1071964470836232254) (lf 3277089) (lf 3277089))) (node (node (lf 17594132365324) (lf 8855419034664868462636) (lf 17594132365324) (lf 17594132365324)) (node (lf 102816283967642) (lf 828750301493461000) (lf 102816283967642) (lf 102816283967642)) (node (lf 65428391780423) (lf 7453232287984164061210) (lf 65428391780423) (lf 65428391780423)) (lf 9060286488))) (node (node (node (lf 13221798021) (lf 13691347020) (lf 13221798021) (lf 13221798021)) (node (lf 125906229436549) (lf 8634058111277509328950) (lf 125906229436549) (lf 125906229436549)) (node (lf 1663051) (lf 693631312589963276) (lf 1663051) (lf 1663051)) (node (lf 9372026984762366017710) (lf 101166076117028) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1433739) (lf 981890277923356696) (lf 1433739) (lf 1433739)) (node (lf 96768634470540) (lf 9371972915721065496640) (lf 96768634470540) (lf 96768634470540)) (node (lf 62127843418185) (lf 5682272796012252938260) (lf 62127843418185) (lf 62127843418185)) (node (lf 17114710238) (lf 882806693846089776) (lf 17114710238) (lf 17114710238))) (node (node (lf 98966516703364) (lf 126454307012636) (lf 98966516703364) (lf 98966516703364)) (node (lf 3557064724) (lf 136355146301546) (lf 3557064724) (lf 3557064724)) (node (lf 1826911) (lf 6494019608349008805910) (lf 1826911) (lf 1826911)) (node (lf 3244337) (lf 7969903275824812474438) (lf 3244337) (lf 3244337))) (node (node (lf 6375612447) (lf 864790089333997620) (lf 6375612447) (lf 6375612447)) (node (lf 1581121) (lf 828755799051681800) (lf 1581121) (lf 1581121)) (node (lf 135805726941351) (lf 936849887898239002) (lf 135805726941351) (lf 135805726941351)) (lf 810733704162213916)))) (node (node (node (node (lf 155655) (lf 981879282806915083) (lf 155655) (lf 155655)) (node (lf 4362346521) (lf 8855419039062914973748) (lf 4362346521) (lf 4362346521)) (node (lf 13624729795) (lf 936823494652968968) (lf 13624729795) (lf 13624729795)) (node (lf 58830449360938) (lf 7969759139746015428640) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 79174032212100) (lf 1026940568519524363) (lf 79174032212100) (lf 79174032212100)) (node (lf 12416589989) (lf 12482838586) (lf 12416589989) (lf 12416589989)) (node (lf 43985633099844) (lf 7969732107153134878732) (lf 43985633099844) (lf 43985633099844)) (node (lf 811059) (lf 7453250308979743342630) (lf 811059) (lf 811059))) (node (node (lf 9731940489) (lf 15435874328) (lf 9731940489) (lf 9731940489)) (node (lf 1450033) (lf 1117012562409111624) (lf 1450033) (lf 1450033)) (node (lf 14564352199) (lf 828752501322055700) (lf 14564352199) (lf 14564352199)) (node (lf 3293453) (lf 8781623053369664536624) (lf 3293453) (lf 3293453))) (node (node (lf 48930482233353) (lf 100067101294636) (lf 48930482233353) (lf 48930482233353)) (node (lf 1107986675685277846) (lf 9372063008604333998182) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1859683) (lf 7453376400973216923670) (lf 1859683) (lf 1859683)) (lf 3195211))) (node (node (node (lf 1597575) (lf 12214255627) (lf 1597575) (lf 1597575)) (node (lf 11208532131) (lf 105565330604086) (lf 11208532131) (lf 11208532131)) (node (lf 112163408068740) (lf 5903624713299868942348) (lf 112163408068740) (lf 112163408068740)) (node (lf 69826572574799) (lf 909815090625626144) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 95117487743109) (lf 1053928081825431576) (lf 95117487743109) (lf 95117487743109)) (node (lf 90068884478223274941366282) (lf 9150611983537613340730) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465227) (lf 7969786150348663422988) (lf 5436465227) (lf 5436465227)) (node (lf 7986798647) (lf 909818389160509478) (lf 7986798647) (lf 7986798647))) (node (node (lf 1812127763) (lf 9150359765465805717532) (lf 1812127763) (lf 1812127763)) (node (lf 12953460909) (lf 131955086458956) (lf 12953460909) (lf 12953460909)) (node (lf 1108007568621060246) (lf 7453376399873705295892) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3227927) (lf 1071965575314260038) (lf 3227927) (lf 3227927))) (node (node (lf 6862900449933387776138) (lf 112161729380396) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 34638576115739) (lf 828743704423596040) (lf 34638576115739) (lf 34638576115739)) (node (lf 15772442787) (lf 720660606935629850) (lf 15772442787) (lf 15772442787)) (lf 3219847))) (node (node (node (lf 2483200005) (lf 918839882200645643) (lf 2483200005) (lf 2483200005)) (node (lf 11611185315) (lf 8633995060882726027318) (lf 11611185315) (lf 11611185315)) (node (lf 1035941177349128326) (lf 6272568601973985820684) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 140203907735783) (lf 8191291205416773091360) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 253963) (lf 918834384642424856) (lf 253963) (lf 253963)) (node (lf 26941055131661) (lf 119859653066816) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714443) (lf 7969876222341210996748) (lf 16040714443) (lf 16040714443)) (node (lf 16711884985) (lf 936849888971980842) (lf 16711884985) (lf 16711884985))) (node (node (lf 29139004465157) (lf 105563585773596) (lf 29139004465157) (lf 29139004465157)) (node (lf 12550840499) (lf 136354072559706) (lf 12550840499) (lf 12550840499)) (node (lf 50033282596890) (lf 7453205264187376533526) (lf 50033282596890) (lf 50033282596890)) (node (lf 3211559) (lf 1071965570347876414) (lf 3211559) (lf 3211559))) (node (node (lf 86322065875085) (lf 9150611975841031946284) (lf 86322065875085) (lf 86322065875085)) (node (lf 69823350956091) (lf 7969714090555602108424) (lf 69823350956091) (lf 69823350956091)) (node (lf 16040911075) (lf 7674611231267590848538) (lf 16040911075) (lf 16040911075)) (lf 196619))) (node (node (node (lf 188423) (lf 1144026463994478603) (lf 188423) (lf 188423)) (node (lf 10847144907794593103878) (lf 8855464076158700388406) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99740291233317385855918090) (lf 7674539165976971395084) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 9372022478413690945710) (lf 936849888569327652) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1695879) (lf 1116998268757737496) (lf 1695879) (lf 1695879)) (node (lf 3288719403) (lf 9150639008433912496192) (lf 3288719403) (lf 3288719403)) (node (lf 101553901283135817486237712) (lf 7969669061156398088212) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3195139) (lf 972878686393663536) (lf 3195139) (lf 3195139))) (node (node (lf 10256524826167014998022) (lf 139648446742556) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 101167217918116) (lf 139654620758136) (lf 101167217918116) (lf 101167217918116)) (node (lf 8523603999) (lf 7453277321781414592534) (lf 8523603999) (lf 8523603999)) (node (lf 3211583) (lf 7969930299621600002122) (lf 3211583) (lf 3211583))) (node (node (lf 4228112407) (lf 12080185396) (lf 4228112407) (lf 4228112407)) (node (lf 35738289045536) (lf 7231916385199915925512) (lf 35738289045536) (lf 35738289045536)) (node (lf 16175128805) (lf 7453376403172240179226) (lf 16175128805) (lf 16175128805)) (lf 10469212171)))) (node (node (node (node (lf 548875) (lf 1116987274916986924) (lf 548875) (lf 548875)) (node (lf 106113677893777) (lf 9150666023434607001652) (lf 106113677893777) (lf 106113677893777)) (node (lf 15235375299) (lf 7674728314962298044424) (lf 15235375299) (lf 15235375299)) (node (lf 131407411765419) (lf 7453277327278972731424) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 352267) (lf 1117012563684425818) (lf 352267) (lf 352267)) (node (lf 1515685) (lf 1144016568389795898) (lf 1515685) (lf 1515685)) (node (lf 114912724082885) (lf 7305658327697637818380) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023635) (lf 7969786164642314584102) (lf 2023635) (lf 2023635))) (node (node (lf 10805715081) (lf 17046683672) (lf 10805715081) (lf 10805715081)) (node (lf 62126769446957) (lf 1144039658134208584) (lf 62126769446957) (lf 62126769446957)) (node (lf 16577667271) (lf 828759098391920660) (lf 16577667271) (lf 16577667271)) (node (lf 3244303) (lf 114361557975102) (lf 3244303) (lf 3244303))) (node (node (lf 32437673615379) (lf 7084387488397454164012) (lf 32437673615379) (lf 32437673615379)) (node (lf 106115288719541) (lf 5460866824533992112136) (lf 106115288719541) (lf 106115288719541)) (node (lf 7181492323) (lf 8781541974282720559126) (lf 7181492323) (lf 7181492323)) (lf 3244369))) (node (node (node (lf 1335443) (lf 1144014369366392843) (lf 1335443) (lf 1335443)) (node (lf 11476983971) (lf 8633941017687197483062) (lf 11476983971) (lf 11476983971)) (node (lf 1630279) (lf 6493920523659648335884) (lf 1630279) (lf 1630279)) (node (lf 69826438324303) (lf 1071944679626883104) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 112710479093893) (lf 819749693805658136) (lf 112710479093893) (lf 112710479093893)) (node (lf 129204361732267) (lf 9150666026733141884986) (lf 129204361732267) (lf 129204361732267)) (node (lf 5302214727) (lf 891813890684928012) (lf 5302214727) (lf 5302214727)) (node (lf 17114783975) (lf 7969876236634862157862) (lf 17114783975) (lf 17114783975))) (node (node (lf 12013707411) (lf 9150395794262824747036) (lf 12013707411) (lf 12013707411)) (node (lf 132503030833297) (lf 8855419052257054507084) (lf 132503030833297) (lf 132503030833297)) (node (lf 1777753) (lf 8781559987581718446100) (lf 1777753) (lf 1777753)) (node (lf 3162395) (lf 972891881070067792) (lf 3162395) (lf 3162395))) (node (node (lf 8043618172539877081226) (lf 125355869110316) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 34088820293658) (lf 828744803935240200) (lf 34088820293658) (lf 34088820293658)) (node (lf 6778798116) (lf 7674566195271317061658) (lf 6778798116) (lf 6778798116)) (lf 85771235328024))) (node (node (node (lf 10000343173) (lf 1080969471201902603) (lf 10000343173) (lf 10000343173)) (node (lf 12148121765) (lf 125356540198966) (lf 12148121765) (lf 12148121765)) (node (lf 48933703852103) (lf 7453160222693544607756) (lf 48933703852103) (lf 48933703852103)) (node (lf 140203773485287) (lf 7305658340891777351716) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 647215) (lf 864793387331960856) (lf 647215) (lf 647215)) (node (lf 26391299309580) (lf 131954281152576) (lf 26391299309580) (lf 26391299309580)) (node (lf 1712209) (lf 8191246158425383026700) (lf 1712209) (lf 1712209)) (node (lf 69826908110942) (lf 7453367404769078444074) (lf 69826908110942) (lf 69826908110942))) (node (node (lf 10182836931263069331460) (lf 8855301932278463594524) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 12282388643) (lf 131956697071716) (lf 12282388643) (lf 12282388643)) (node (lf 122610245066907) (lf 7305649325995941199894) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326247) (lf 972891874627551294) (lf 3326247) (lf 3326247))) (node (node (lf 10805813397) (lf 9372062976718496792620) (lf 10805813397) (lf 10805813397)) (node (lf 69823350956079) (lf 7969732104954111623176) (lf 69823350956079) (lf 69823350956079)) (node (lf 16040911047) (lf 7453277323980437848090) (lf 16040911047) (lf 16040911047)) (lf 126452897726488))) (node (node (node (lf 1237127) (lf 15301640203) (lf 1237127) (lf 1237127)) (node (lf 12282355879) (lf 9371981917422762115126) (lf 12282355879) (lf 12282355879)) (node (lf 129206509461699) (lf 6272613637970259607564) (lf 129206509461699) (lf 129206509461699)) (node (lf 7584202800) (lf 936838887815757860) (lf 7584202800) (lf 7584202800))) (node (node (lf 7600842271574581133446) (lf 125351037042712) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3154468903) (lf 1026932871938015304) (lf 3154468903) (lf 3154468903)) (node (lf 114912791199888) (lf 828747003763834900) (lf 114912791199888) (lf 114912791199888)) (node (lf 3293443) (lf 891809487940730928) (lf 3293443) (lf 3293443))) (node (node (lf 12282159251) (lf 9150566931048665137180) (lf 12282159251) (lf 12282159251)) (node (lf 1499191) (lf 9150612001129799385178) (lf 1499191) (lf 1499191)) (node (lf 14967070879) (lf 101165136592918) (lf 14967070879) (lf 14967070879)) (node (lf 3350935) (lf 8781623070961850581072) (lf 3350935) (lf 3350935))) (node (node (lf 10805829783) (lf 1144013269854912564) (lf 10805829783) (lf 10805829783)) (node (lf 12953518256) (lf 7969786148149640167432) (lf 12953518256) (lf 12953518256)) (node (lf 1974503) (lf 8781559990880253329434) (lf 1974503) (lf 1974503)) (lf 1053928084040663068)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12080021515) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 864779649745649808) (lf 102266795671606) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 55530505150531) (lf 7969885227341442498568) (lf 55530505150531) (lf 55530505150531)) (node (lf 130857655943338) (lf 891813892027105312) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1400971) (lf 1144046255204073483) (lf 1400971) (lf 1400971)) (node (lf 1450121) (lf 119859250413626) (lf 1450121) (lf 1450121)) (node (lf 112713566560397) (lf 765688906628022284) (lf 112713566560397) (lf 112713566560397)) (node (lf 1728691) (lf 891813892429758502) (lf 1728691) (lf 1728691))) (node (node (lf 14027071633) (lf 1080983764853276696) (lf 14027071633) (lf 14027071633)) (node (lf 91882494649641645491191824) (lf 1080992560946430024) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14967005335) (lf 891813891221798932) (lf 14967005335) (lf 14967005335)) (node (lf 3178773) (lf 909834889216999492) (lf 3178773) (lf 3178773))) (node (node (lf 85232590957989897477251082) (lf 9150449846254446313516) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 136902151184567) (lf 6272523563778688778248) (lf 136902151184567) (lf 136902151184567)) (node (lf 15504023779) (lf 8781559988681230073878) (lf 15504023779) (lf 15504023779)) (lf 3277151))) (node (node (node (lf 1089541) (lf 12482723851) (lf 1089541) (lf 1089541)) (node (lf 15235113123) (lf 12214403126) (lf 15235113123) (lf 15235113123)) (node (lf 56630151012419) (lf 7305577262904345001996) (lf 56630151012419) (lf 56630151012419)) (node (lf 110620845065368920025317422) (lf 7969876233336327274528) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7526974222789667537028) (lf 1026915279751708696) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 129205167022243) (lf 12885491776) (lf 129205167022243) (lf 129205167022243)) (node (lf 7449731143) (lf 999900281742016524) (lf 7449731143) (lf 7449731143)) (node (lf 16577781943) (lf 7674755353052736733222) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161207443) (lf 100066027552796) (lf 14161207443) (lf 14161207443)) (node (lf 132504104607889) (lf 8855491109851092566092) (lf 132504104607889) (lf 132504104607889)) (node (lf 1549304248486395928) (lf 6051225692985136201750) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 3293467) (lf 909834881834975294) (lf 3293467) (lf 3293467))) (node (node (lf 15944730714125) (lf 136350985551916) (lf 15944730714125) (lf 15944730714125)) (node (lf 102816283967642) (lf 5903651732698609958920) (lf 102816283967642) (lf 102816283967642)) (node (lf 125909316706469) (lf 828752501724708890) (lf 125909316706469) (lf 125909316706469)) (lf 100064886702104))) (node (node (node (lf 11074117765) (lf 589831) (lf 11074117765) (lf 11074117765)) (node (lf 15369412773) (lf 136351656640566) (lf 15369412773) (lf 15369412773)) (node (lf 44535120437257) (lf 6125012663782550487052) (lf 44535120437257) (lf 44535120437257)) (node (lf 140203773485231) (lf 792723698531827748) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1302673) (lf 1116994970222805016) (lf 1302673) (lf 1302673)) (node (lf 95119232770189) (lf 8486484164185122619456) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465225) (lf 8781559983183671934988) (lf 5436465225) (lf 5436465225)) (node (lf 140204310388959) (lf 7969903260431649685546) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 85771907383428) (lf 1116978477548503068) (lf 85771907383428) (lf 85771907383428)) (node (lf 6863008549520194945170) (lf 131956831289446) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1794253) (lf 828753600967917590) (lf 1794253) (lf 1794253)) (node (lf 3260715) (lf 7674737355146901635140) (lf 3260715) (lf 3260715))) (node (node (lf 1302559) (lf 9150404814656219037748) (lf 1302559) (lf 1302559)) (node (lf 96111964126363120197550110) (lf 7453232278088559411208) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 131407143526599) (lf 101165405028378) (lf 131407143526599) (lf 131407143526599)) (lf 136347495104523))) (node (node (node (lf 40133852209157) (lf 15704612970) (lf 40133852209157) (lf 40133852209157)) (node (lf 11879637157) (lf 9372062982216054931510) (lf 11879637157) (lf 11879637157)) (node (lf 8634058124478226456714) (lf 7231844329804901122060) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 16175194289) (lf 8191237164420267802660) (lf 16175194289) (lf 16175194289))) (node (node (lf 3288473613) (lf 136347495497752) (lf 3288473613) (lf 3288473613)) (node (lf 7449468967) (lf 15301640264) (lf 7449468967) (lf 7449468967)) (node (lf 131955422757008) (lf 7453178241490100633620) (lf 131955422757008) (lf 131955422757008)) (node (lf 3227913) (lf 7969876242132420296752) (lf 3227913) (lf 3227913))) (node (node (lf 13745439023113) (lf 9150666010240467468316) (lf 13745439023113) (lf 13745439023113)) (node (lf 531458844581576742) (lf 9150666044325327929434) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 6376071249) (lf 936849887629803542) (lf 6376071249) (lf 6376071249)) (lf 3342661)) (node (node (lf 14966579351) (lf 119858847760436) (lf 14966579351) (lf 14966579351)) (node (lf 1597507) (lf 909828288926007304) (lf 1597507) (lf 1597507)) (node (lf 2040037) (lf 8781650062872800903194) (lf 2040037) (lf 2040037)) (lf 837764092583575563))))) (node (node (node (node (node (lf 155653) (lf 918828891312324652) (lf 155653) (lf 155653)) (node (lf 35736342732825) (lf 136351522422836) (lf 35736342732825) (lf 35736342732825)) (node (lf 13624713411) (lf 882780298319216648) (lf 13624713411) (lf 13624713411)) (node (lf 60480320979018) (lf 7305658338692754096160) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 9740205143286557491204) (lf 16643981323) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12416508041) (lf 8486367067296275890234) (lf 12416508041) (lf 12416508041)) (node (lf 44535388921869) (lf 8781370831999322030092) (lf 44535388921869) (lf 44535388921869)) (node (lf 974931) (lf 8191291207615796346916) (lf 974931) (lf 974931))) (node (node (lf 3288604689) (lf 1117004865827602456) (lf 3288604689) (lf 3288604689)) (node (lf 11745452199) (lf 17046683720) (lf 11745452199) (lf 11745452199)) (node (lf 1728707) (lf 7305631310497920057364) (lf 1728707) (lf 1728707)) (node (lf 3195149) (lf 8191264192615101841456) (lf 3195149) (lf 3195149))) (node (node (lf 18143619751945) (lf 9150395803058917769260) (lf 18143619751945) (lf 18143619751945)) (node (lf 100617327796375) (lf 8855491124144743727206) (lf 100617327796375) (lf 100617327796375)) (node (lf 6308954144) (lf 972859988790198294) (lf 6308954144) (lf 6308954144)) (lf 3293511))) (node (node (node (lf 1597573) (lf 837769595577647158) (lf 1597573) (lf 1597573)) (node (lf 2885984291) (lf 9150422830154240180278) (lf 2885984291) (lf 2885984291)) (node (lf 125907840311491) (lf 7969930263337716285448) (lf 125907840311491) (lf 125907840311491)) (node (lf 69826572574823) (lf 1071957877122252832) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 81000833945388945089052676) (lf 10469212184) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 58826892337187) (lf 139650460008506) (lf 58826892337187) (lf 58826892337187)) (node (lf 13758931085) (lf 7305703363693911605260) (lf 13758931085) (lf 13758931085)) (node (lf 8121147447) (lf 1071957877524906022) (lf 8121147447) (lf 8121147447))) (node (node (lf 1812111379) (lf 1144050653250650136) (lf 1812111379) (lf 1812111379)) (node (lf 12953460911) (lf 119860458373196) (lf 12953460911) (lf 12953460911)) (node (lf 16577519767) (lf 972858889278570516) (lf 16577519767) (lf 16577519767)) (node (lf 3326229) (lf 909835988728627270) (lf 3326229) (lf 3326229))) (node (node (lf 120409073885339) (lf 1080958476085690412) (lf 120409073885339) (lf 120409073885339)) (node (lf 16711688377) (lf 7969624018563054534664) (lf 16711688377) (lf 16711688377)) (node (lf 15504007363) (lf 6125039693076896153626) (lf 15504007363) (lf 15504007363)) (lf 3342703))) (node (node (node (lf 1409392645) (lf 1144016568389681163) (lf 1409392645) (lf 1409392645)) (node (lf 55528894341157) (lf 1144014369366540342) (lf 55528894341157) (lf 55528894341157)) (node (lf 12027736546106338197510) (lf 8781316788803793485836) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 140203907735787) (lf 7969903254934091546656) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 253969) (lf 837769590141796376) (lf 253969) (lf 253969)) (node (lf 8633913991695749628042) (lf 112163071557696) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16040730831) (lf 972854491232059404) (lf 16040730831) (lf 16040730831)) (node (lf 8121139288) (lf 7969786166841337839658) (lf 8121139288) (lf 8121139288))) (node (node (lf 15944596496403) (lf 8043618171436002656284) (lf 15944596496403) (lf 15944596496403)) (node (lf 3557187603) (lf 126458467762266) (lf 3557187603) (lf 3557187603)) (node (lf 51683154083914) (lf 7453178242589612261398) (lf 51683154083914) (lf 51683154083914)) (node (lf 3195173) (lf 909835981346619454) (lf 3195173) (lf 3195173))) (node (node (lf 88521223397525) (lf 9150566939844758159404) (lf 88521223397525) (lf 88521223397525)) (node (lf 102816283967642) (lf 7305631303900850290696) (lf 102816283967642) (lf 102816283967642)) (node (lf 61029808136231) (lf 6494019610548032061466) (lf 61029808136231) (lf 61029808136231)) (lf 112159246352408))) (node (node (node (lf 7231862348606289805445) (lf 981896878281670732) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8412526040113556504708) (lf 8855419040162426601526) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 58829979623499) (lf 7231817308207136849932) (lf 58829979623499) (lf 58829979623499)) (node (lf 8855513644349823500462) (lf 882806693040783396) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1695883) (lf 1026926274868150296) (lf 1695883) (lf 1695883)) (node (lf 95119165653132) (lf 8634112159970596012096) (lf 95119165653132) (lf 95119165653132)) (node (lf 7583965261) (lf 828744804740546580) (lf 7583965261) (lf 7583965261)) (node (lf 140204243271902) (lf 891813893100847152) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 1237015) (lf 128653330300956) (lf 1237015) (lf 1237015)) (node (lf 101716973740181) (lf 139653681234026) (lf 101716973740181) (lf 101716973740181)) (node (lf 6376087631) (lf 7305676347593705472022) (lf 6376087631) (lf 6376087631)) (node (lf 3260721) (lf 8191264204709729747014) (lf 3260721) (lf 3260721))) (node (node (lf 2080595991) (lf 105565196386356) (lf 2080595991) (lf 2080595991)) (node (lf 35738356162593) (lf 7305676339897124077576) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407143297191) (lf 909811792090742810) (lf 131407143297191) (lf 131407143297191)) (lf 85771235688476)))) (node (node (node (node (lf 548871) (lf 981879286095626284) (lf 548871) (lf 548871)) (node (lf 4362346513) (lf 9150566944242804670516) (lf 4362346513) (lf 4362346513)) (node (lf 14161600707) (lf 972852292208803848) (lf 14161600707) (lf 14161600707)) (node (lf 495454789460115498) (lf 828759099197227040) (lf 495454789460115498) (lf 495454789460115498))) (node (node (lf 1138699) (lf 1053962168901124186) (lf 1138699) (lf 1138699)) (node (lf 11879620745) (lf 1053944574500208698) (lf 11879620745) (lf 11879620745)) (node (lf 43985633099788) (lf 8191093036038052151308) (lf 43985633099788) (lf 43985633099788)) (node (lf 679987) (lf 828759099599880230) (lf 679987) (lf 679987))) (node (node (lf 10805715085) (lf 15704342552) (lf 10805715085) (lf 10805715085)) (node (lf 35737416622125) (lf 1035953265466703944) (lf 35737416622125) (lf 35737416622125)) (node (lf 14564352151) (lf 828753600833699860) (lf 14564352151) (lf 14564352151)) (node (lf 3326221) (lf 107764488110142) (lf 3326221) (lf 3326221))) (node (node (lf 1269787) (lf 8043600165833586163756) (lf 1269787) (lf 1269787)) (node (lf 9076626847213796245654) (lf 9150666053121420951658) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6913040483) (lf 7674737329858134196246) (lf 6913040483) (lf 6913040483)) (lf 3244363))) (node (node (node (lf 1204363) (lf 12214951990) (lf 1204363) (lf 1204363)) (node (lf 11476967587) (lf 8043645207327418089526) (lf 11476967587) (lf 11476967587)) (node (lf 1026932878448541828) (lf 6051198665889813790732) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 69826572574767) (lf 936836688792502304) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 95118293082253) (lf 1080949679992307736) (lf 95118293082253) (lf 95118293082253)) (node (lf 90068884532267570048622602) (lf 9371972912422530613306) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5436465223) (lf 8191147079233580695564) (lf 5436465223) (lf 5436465223)) (node (lf 17114800375) (lf 972868784883220518) (lf 17114800375) (lf 17114800375))) (node (node (lf 5570256915) (lf 810733699665920028) (lf 5570256915) (lf 5570256915)) (node (lf 11879686289) (lf 136353133035596) (lf 11879686289) (lf 11879686289)) (node (lf 1108004269683425430) (lf 7969885233938512265236) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3277079) (lf 936859785516154954) (lf 3277079) (lf 3277079))) (node (node (lf 8043492070650799079562) (lf 8633995055385167888428) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 34638576050203) (lf 7453151213295266594824) (lf 34638576050203) (lf 34638576050203)) (node (lf 8634112179769926238370) (lf 7231844337501482516506) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 9059893259))) (node (node (node (lf 4630683653) (lf 12885426187) (lf 4630683653) (lf 4630683653)) (node (lf 12148056227) (lf 9150503894947532996662) (lf 12148056227) (lf 12148056227)) (node (lf 44535120453701) (lf 6493929530858903093260) (lf 44535120453701) (lf 44535120453701)) (node (lf 132507192058031) (lf 8191327234213792120864) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 385035) (lf 12214255640) (lf 385035) (lf 385035)) (node (lf 24741897609229) (lf 125357211287616) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972615) (lf 7453376395475658784780) (lf 14966972615) (lf 14966972615)) (node (lf 136905708208312) (lf 882798990016888874) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 83417800140907063963435012) (lf 8043645193033766928412) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12148170915) (lf 139652607492186) (lf 12148170915) (lf 12148170915)) (node (lf 14967070923) (lf 7969714098252183502870) (lf 14967070923) (lf 14967070923)) (node (lf 3227943) (lf 936859778536783934) (lf 3227943) (lf 3227943))) (node (node (lf 10537361557) (lf 8634112148975479734316) (lf 10537361557) (lf 10537361557)) (node (lf 35738356211759) (lf 6272631650169745866760) (lf 35738356211759) (lf 35738356211759)) (node (lf 15504007367) (lf 8191120065332397817882) (lf 15504007367) (lf 15504007367)) (lf 1138712))) (node (node (node (lf 319495) (lf 14630469643) (lf 319495) (lf 319495)) (node (lf 10847144912193109417990) (lf 9150611981338590085174) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 99740291233317385788735498) (lf 7969687071156861091852) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1974385) (lf 1071957877390688292) (lf 1974385) (lf 1974385))) (node (node (lf 1433759) (lf 1144019866924613656) (lf 1433759) (lf 1433759)) (node (lf 3288719399) (lf 9150666030031676768320) (lf 3288719399) (lf 3288719399)) (node (lf 132505178595533) (lf 6051225691885624573972) (lf 132505178595533) (lf 132505178595533)) (node (lf 3227907) (lf 999900284157935664) (lf 3227907) (lf 3227907))) (node (node (lf 10256632912558071889926) (lf 8412697168098940895260) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 101167217918100) (lf 8486529214475047567450) (lf 101167217918100) (lf 101167217918100)) (node (lf 69825364451407) (lf 7674638250666331865110) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244351) (lf 8191291228506517274698) (lf 3244351) (lf 3244351))) (node (node (lf 6375596055) (lf 981883680853655604) (lf 6375596055) (lf 6375596055)) (node (lf 4362469408) (lf 7305703361494888349704) (lf 4362469408) (lf 4362469408)) (node (lf 16711999717) (lf 7674755346455666966554) (lf 16711999717) (lf 16711999717)) (lf 10470121500)))) (node (node (node (node (lf 286739) (lf 1144008871808172043) (lf 286739) (lf 286739)) (node (lf 864779649745649808) (lf 9372062981116543303732) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 8338874188302428700867) (lf 7969876220142187741192) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 129207851638955) (lf 7969786161343779700768) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 614411) (lf 1053967664244621323) (lf 614411) (lf 614411)) (node (lf 1351817) (lf 112162668904506) (lf 1351817) (lf 1351817)) (node (lf 14027432139) (lf 7453232280287582666764) (lf 14027432139) (lf 14027432139)) (node (lf 2023603) (lf 8781442903887011250214) (lf 2023603) (lf 2023603))) (node (node (lf 11879456905) (lf 1026940568519524376) (lf 11879456905) (lf 11879456905)) (node (lf 62126769446929) (lf 1053968763756265544) (lf 62126769446929) (lf 62126769446929)) (node (lf 14564253847) (lf 7453277320681902964756) (lf 14564253847) (lf 14564253847)) (node (lf 3260687) (lf 118759604551742) (lf 3260687) (lf 3260687))) (node (node (lf 50031738740763) (lf 9150422824656682041388) (lf 50031738740763) (lf 50031738740763)) (node (lf 12416639157) (lf 5682227753418909384712) (lf 12416639157) (lf 12416639157)) (node (lf 6913024067) (lf 7674755344256643710998) (lf 6913024067) (lf 6913024067)) (lf 3293521))) (node (node (node (lf 1597587) (lf 1144014370239397942) (lf 1597587) (lf 1597587)) (node (lf 12013854883) (lf 9150449851752004452406) (lf 12013854883) (lf 12013854883)) (node (lf 43435608825923) (lf 828743704692031500) (lf 43435608825923) (lf 43435608825923)) (node (lf 69826438324271) (lf 7305793446681575456800) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 112711552835717) (lf 837764092583575576) (lf 112711552835717) (lf 112711552835717)) (node (lf 129204227498147) (lf 9372026955618059157562) (lf 129204227498147) (lf 129204227498147)) (node (lf 6375989323) (lf 909828289194442764) (lf 6375989323) (lf 6375989323)) (node (lf 2089207) (lf 7453376409769309945894) (lf 2089207) (lf 2089207))) (node (node (lf 14161191059) (lf 9371756723147742019612) (lf 14161191059) (lf 14161191059)) (node (lf 12953460881) (lf 8486529206778466173004) (lf 12953460881) (lf 12953460881)) (node (lf 8120901705) (lf 7969930269934786052116) (lf 8120901705) (lf 8120901705)) (node (lf 3195163) (lf 999913478834339920) (lf 3195163) (lf 3195163))) (node (node (lf 1286173) (lf 126455380754476) (lf 1286173) (lf 1286173)) (node (lf 34088820228122) (lf 7305586267904576503816) (lf 34088820228122) (lf 34088820228122)) (node (lf 55531914428452) (lf 7969714100451206758426) (lf 55531914428452) (lf 55531914428452)) (lf 94567328481304))) (node (node (node (lf 11074084997) (lf 1144019866924613643) (lf 11074084997) (lf 11074084997)) (node (lf 11611185285) (lf 126456051843126) (lf 11611185285) (lf 11611185285)) (node (lf 44535120453641) (lf 7969669056758351577100) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407411994831) (lf 7453232293481722200100) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 81605370723245044590002182) (lf 102259413696536) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26391299260428) (lf 136352327729216) (lf 26391299260428) (lf 26391299260428)) (node (lf 44535523156041) (lf 7674755338759085572108) (lf 44535523156041) (lf 44535523156041)) (node (lf 69826908110910) (lf 7969876238833885413418) (lf 69826908110910) (lf 69826908110910))) (node (node (lf 99516339626131) (lf 9371810766343270563868) (lf 99516339626131) (lf 99516339626131)) (node (lf 12282388627) (lf 136354743648356) (lf 12282388627) (lf 12282388627)) (node (lf 122610245001371) (lf 7453223278585886048278) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162411) (lf 1071971067906097214) (lf 3162411) (lf 3162411))) (node (node (lf 10805813389) (lf 819754093060210740) (lf 10805813389) (lf 10805813389)) (node (lf 69823350956063) (lf 828753600028393480) (lf 69823350956063) (lf 69823350956063)) (node (lf 16040911015) (lf 7969786158045244817434) (lf 16040911015) (lf 16040911015)) (lf 128649974185995))) (node (node (node (lf 1368199) (lf 15435874315) (lf 1368199) (lf 1368199)) (node (lf 15503581351) (lf 9150639002936354357302) (lf 15503581351) (lf 15503581351)) (node (lf 129207314768067) (lf 6493974566855176880140) (lf 129207314768067) (lf 129207314768067)) (node (lf 62129789599792) (lf 972867685371592740) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 1187857) (lf 126450682888216) (lf 1187857) (lf 1187857)) (node (lf 4228243499) (lf 1117004865827602504) (lf 4228243499) (lf 4228243499)) (node (lf 1080978823360118928) (lf 693635710636474388) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3318163) (lf 909823886718648368) (lf 3318163) (lf 3318163))) (node (node (lf 12282224791) (lf 9371972895929856196636) (lf 12282224791) (lf 12282224791)) (node (lf 34638307680295) (lf 8855473103149164445786) (lf 34638307680295) (lf 34638307680295)) (node (lf 17114587343) (lf 882806692101259286) (lf 17114587343) (lf 17114587343)) (lf 3178821)) (node (node (lf 14966595743) (lf 112162266251316) (lf 14966595743) (lf 14966595743)) (node (lf 12953518240) (lf 101164197068808) (lf 12953518240) (lf 12953518240)) (node (lf 2040039) (lf 7969930273233320935450) (lf 2040039) (lf 2040039)) (lf 1080949681804935196)))) (node (node (node (node (lf 1106053) (lf 12080734260) (lf 1106053) (lf 1106053)) (node (lf 105563922088080) (lf 8043618185729653817398) (lf 105563922088080) (lf 105563922088080)) (node (lf 55530505183301) (lf 8191246156226359771144) (lf 55530505183301) (lf 55530505183301)) (node (lf 129207784521898) (lf 909828290536620064) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1663115) (lf 774704900767711256) (lf 1663115) (lf 1663115)) (node (lf 1515657) (lf 125356808634426) (lf 1515657) (lf 1515657)) (node (lf 13758980237) (lf 7453250294686092181516) (lf 13758980237) (lf 13758980237)) (node (lf 135255098540210) (lf 909828290939273254) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 14027202705) (lf 1053967664244621336) (lf 14027202705) (lf 14027202705)) (node (lf 11216124835161333678096) (lf 1144042956669141064) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14161600663) (lf 909828289731313684) (lf 14161600663) (lf 14161600663)) (node (lf 3195157) (lf 936856486981271620) (lf 3195157) (lf 3195157))) (node (node (lf 85232590957989897410068490) (lf 9371810775139363586092) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 16711622839) (lf 6493884492663606050824) (lf 16711622839) (lf 16711622839)) (node (lf 15772459235) (lf 7969930271034297679894) (lf 15772459235) (lf 15772459235)) (lf 3318163))) (node (node (node (lf 872488965) (lf 981886982677020730) (lf 872488965) (lf 872488965)) (node (lf 8338730055520019054755) (lf 1026920777310076982) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12027628456416746422278) (lf 7453151215494289850380) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 110621361578709332567638062) (lf 8191237162221244547104) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 7527046280383705464964) (lf 1053936877918584856) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 6862972516324592599178) (lf 1026926274868215872) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449862223) (lf 1071957875780075532) (lf 7449862223) (lf 7449862223)) (node (lf 2023607) (lf 8191264187117543702566) (lf 2023607) (lf 2023607))) (node (node (lf 12013756563) (lf 8043600157037493141532) (lf 12013756563) (lf 12013756563)) (node (lf 8855301943827497320592) (lf 9150639015030982262860) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 2031833) (lf 6272586621870053474326) (lf 2031833) (lf 2031833)) (node (lf 3178785) (lf 936856480001851454) (lf 3178785) (lf 3178785))) (node (node (lf 18143888187405) (lf 139649520484396) (lf 18143888187405) (lf 18143888187405)) (node (lf 12550815914) (lf 828747002958528520) (lf 12550815914) (lf 12550815914)) (node (lf 15369543845) (lf 7453223280784909303834) (lf 15369543845) (lf 15369543845)) (lf 102258473893899))) (node (node (node (lf 13221601413) (lf 1105992) (lf 13221601413) (lf 13221601413)) (node (lf 15369281669) (lf 139650191573046) (lf 15369281669) (lf 15369281669)) (node (lf 48933166948361) (lf 6272586616372495335436) (lf 48933166948361) (lf 48933166948361)) (node (lf 140203773452495) (lf 7305703376888051138596) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1433745) (lf 1144016568389681176) (lf 1433745) (lf 1433745)) (node (lf 97318390243469) (lf 8855419045659984740416) (lf 97318390243469) (lf 97318390243469)) (node (lf 62127843434569) (lf 8191291194421656813580) (lf 62127843434569) (lf 62127843434569)) (node (lf 140204243271902) (lf 8191264189316566958122) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 98966516703378) (lf 1144000075715379228) (lf 98966516703378) (lf 98966516703378)) (node (lf 1482805) (lf 136354877866086) (lf 1482805) (lf 1482805)) (node (lf 1794205) (lf 7305658333195195957270) (lf 1794205) (lf 1794205)) (node (lf 3309867) (lf 7969885260326791331908) (lf 3309867) (lf 3309867))) (node (node (lf 2214846491) (lf 837768491569725492) (lf 2214846491) (lf 2214846491)) (node (lf 96114251527134608856825886) (lf 7674593206973476683784) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 131407143526567) (lf 882806692369694746) (lf 131407143526567) (lf 131407143526567)) (lf 139647305891864))) (node (node (node (lf 40133852274697) (lf 16107233392) (lf 40133852274697) (lf 40133852274697)) (node (lf 12416508069) (lf 864793387868880954) (lf 12416508069) (lf 12416508069)) (node (lf 8634058123378647646346) (lf 7305631306099873546252) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 132507191877809) (lf 7453376408669798318116) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5435957261) (lf 139646433034264) (lf 5435957261) (lf 5435957261)) (node (lf 7449600047) (lf 15435874376) (lf 7449600047) (lf 7449600047)) (node (lf 1728595) (lf 6272613642368306118676) (lf 1728595) (lf 1728595)) (node (lf 3260681) (lf 7453376415266868084784) (lf 3260681) (lf 3260681))) (node (node (lf 48929945346069) (lf 9372026939125384740892) (lf 48929945346069) (lf 48929945346069)) (node (lf 531458844581576726) (lf 8855491123045232099428) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 6376071201) (lf 972878684648833046) (lf 6376071201) (lf 6376071201)) (lf 3162439)) (node (node (lf 999887088878043286) (lf 125356405981236) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 4765294659) (lf 936849886690279432) (lf 4765294659) (lf 4765294659)) (node (lf 2040049) (lf 828752502127362080) (lf 2040049) (lf 2040049)) (lf 837764098019508268))))) (node (node (node (node (node (lf 286725) (lf 11543085067) (lf 286725) (lf 286725)) (node (lf 2214830105) (lf 139650057355316) (lf 2214830105) (lf 2214830105)) (node (lf 14161584323) (lf 891787497708175368) (lf 14161584323) (lf 14161584323)) (node (lf 60480320978986) (lf 7453232291282698944544) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 9740205143287027277830) (lf 16644137080) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1515687) (lf 9150449853951027707962) (lf 1515687) (lf 1515687)) (node (lf 42336231399437) (lf 738667308863750156) (lf 42336231399437) (lf 42336231399437)) (node (lf 974899) (lf 6494019617145101828134) (lf 974899) (lf 974899))) (node (node (lf 5436088337) (lf 14630469656) (lf 5436088337) (lf 5436088337)) (node (lf 16040452267) (lf 1026940568519524424) (lf 16040452267) (lf 16040452267)) (node (lf 1728659) (lf 7453205263087864905748) (lf 1728659) (lf 1728659)) (node (lf 3244301) (lf 7969930285327948841008) (lf 3244301) (lf 3244301))) (node (node (lf 48930482233365) (lf 6863008545114027376684) (lf 48930482233365) (lf 48930482233365)) (node (lf 828762948696850582) (lf 9150639029324633423974) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 6308888608) (lf 7305793441184017317910) (lf 6308888608) (lf 6308888608)) (lf 3342663))) (node (node (node (lf 1204359) (lf 864791188308672523) (lf 1204359) (lf 1204359)) (node (lf 3422855203) (lf 9371783759039157452854) (lf 3422855203) (lf 3422855203)) (node (lf 125907840311429) (lf 5534689831825006821388) (lf 125907840311429) (lf 125907840311429)) (node (lf 62129856897103) (lf 882793492458749984) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 81000834017446539126980612) (lf 1026906483658555416) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 58827831877675) (lf 9150566947541339553850) (lf 58827831877675) (lf 58827831877675)) (node (lf 936861435992506508) (lf 7453277316283856453644) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8523800679) (lf 882796790993633318) (lf 8523800679) (lf 8523800679))) (node (node (lf 3422724115) (lf 94568469331996) (lf 3422724115) (lf 3422724115)) (node (lf 16174686383) (lf 125358016593996) (lf 16174686383) (lf 16174686383)) (node (lf 1108007568621060294) (lf 7305793440084505690132) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 3162391) (lf 936857586492899398) (lf 3162391) (lf 3162391))) (node (node (lf 120409073901723) (lf 1116987273641525292) (lf 120409073901723) (lf 120409073901723)) (node (lf 1116998273120780468) (lf 5682263782215928414216) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 15504007331) (lf 6272613645666841002010) (lf 15504007331) (lf 15504007331)) (lf 3252619))) (node (node (node (lf 2483134469) (lf 1144016569262653498) (lf 2483134469) (lf 2483134469)) (node (lf 10773132750418740527108) (lf 112162400469046) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15503777987) (lf 5682272791614206427148) (lf 15503777987) (lf 15503777987)) (node (lf 132507192090831) (lf 8191264183819008819232) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 385041) (lf 864791188308672536) (lf 385041) (lf 385041)) (node (lf 1417261) (lf 8855355995265201438784) (lf 1417261) (lf 1417261)) (node (lf 13893198023) (lf 999876089398935564) (lf 13893198023) (lf 13893198023)) (node (lf 991320) (lf 882806693443436586) (lf 991320) (lf 991320))) (node (node (lf 29139004465171) (lf 9371783744745506291740) (lf 29139004465171) (lf 29139004465171)) (node (lf 3959873587) (lf 128657491050586) (lf 3959873587) (lf 3959873587)) (node (lf 51683154083866) (lf 828750302432985110) (lf 51683154083866) (lf 51683154083866)) (node (lf 3227941) (lf 936857579513495614) (lf 3227941) (lf 3227941))) (node (node (lf 88521223397517) (lf 8634103141776224976940) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738356244535) (lf 7453205256490795139080) (lf 35738356244535) (lf 35738356244535)) (node (lf 531485236082262086) (lf 828755800259641370) (lf 531485236082262086) (lf 531485236082262086)) (lf 112155286503435))) (node (node (node (lf 1105927) (lf 1053954470104891403) (lf 1105927) (lf 1105927)) (node (lf 1368103) (lf 9150566945342316298294) (lf 1368103) (lf 1368103)) (node (lf 99739700883462732043010058) (lf 7305604284502109274124) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9372026984762365821102) (lf 891813892295540772) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1302663) (lf 1035933474257109016) (lf 1302663) (lf 1302663)) (node (lf 96768634421388) (lf 9150620994035402981440) (lf 96768634421388) (lf 96768634421388)) (node (lf 7583965257) (lf 7231799298206673846292) (lf 7583965257) (lf 7583965257)) (node (lf 3162371) (lf 909828291610361904) (lf 3162371) (lf 3162371))) (node (node (lf 30238650343447) (lf 131951865233436) (lf 30238650343447) (lf 30238650343447)) (node (lf 99517816152213) (lf 136355548954736) (lf 99517816152213) (lf 99517816152213)) (node (lf 8523604059) (lf 7453250300183650320406) (lf 8523604059) (lf 8523604059)) (node (lf 3309873) (lf 8781560015069509140550) (lf 3309873) (lf 3309873))) (node (node (lf 4228112411) (lf 8043645206227906461748) (lf 4228112411) (lf 4228112411)) (node (lf 4362584112) (lf 7453250292487068925960) (lf 4362584112) (lf 4362584112)) (node (lf 135805189808295) (lf 7305793443383040573466) (lf 135805189808295) (lf 135805189808295)) (lf 918820095219302428)))) (node (node (node (node (lf 155659) (lf 1053936880133685292) (lf 155659) (lf 155659)) (node (lf 87045020344130017658339344) (lf 9150611980239078457396) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 15235342531) (lf 1071931485487349768) (lf 15235342531) (lf 15235342531)) (node (lf 131407411962059) (lf 792721499508572192) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 106507) (lf 1080983766665396314) (lf 106507) (lf 106507)) (node (lf 1450149) (lf 1080966172667084858) (lf 1450149) (lf 1450149)) (node (lf 42336164282380) (lf 6272640659568023879692) (lf 42336164282380) (lf 42336164282380)) (node (lf 64877763379250) (lf 7305703377987562766374) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 11879456909) (lf 16107044888) (lf 11879456909) (lf 11879456909)) (node (lf 62126769446959) (lf 1053967664244621384) (lf 62126769446959) (lf 62126769446959)) (node (lf 14967054535) (lf 7453232284685629177876) (lf 14967054535) (lf 14967054535)) (node (lf 3162383) (lf 108863999754302) (lf 3162383) (lf 3162383))) (node (node (lf 32437673631771) (lf 9150404810258172526636) (lf 32437673631771) (lf 32437673631771)) (node (lf 1107986675685179542) (lf 9372063010803357253738) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 7181475939) (lf 7969885235038023893014) (lf 7181475939) (lf 7181475939)) (lf 3342667))) (node (node (node (lf 1335435) (lf 1035927979182309430) (lf 1335435) (lf 1335435)) (node (lf 12013838499) (lf 8412580088802280210486) (lf 12013838499) (lf 12013838499)) (node (lf 125357547602052) (lf 6124985642184786214924) (lf 125357547602052) (lf 125357547602052)) (node (lf 69826438324327) (lf 972865486348337184) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 112710479126669) (lf 1116978477548142616) (lf 112710479126669) (lf 112710479126669)) (node (lf 90068884532267569981440010) (lf 8855473085556978401338) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6376005711) (lf 101164465504268) (lf 6376005711) (lf 6376005711)) (node (lf 2040055) (lf 7305793449980110340134) (lf 2040055) (lf 2040055))) (node (node (lf 10134659219) (lf 98966515908636) (lf 10134659219) (lf 10134659219)) (node (lf 16174686381) (lf 139651667968076) (lf 16174686381) (lf 16174686381)) (node (lf 1108007568620961942) (lf 7674755343157132083220) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 3293463) (lf 972888582535184458) (lf 3293463) (lf 3293463))) (node (node (lf 8043618172539944263818) (lf 9150503889449974857772) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 32439015923739) (lf 7969660047360073564168) (lf 32439015923739) (lf 32439015923739)) (node (lf 1876069) (lf 7305631313796454940698) (lf 1876069) (lf 1876069)) (lf 9060286475))) (node (node (node (lf 4630814725) (lf 981890277923356683) (lf 4630814725) (lf 4630814725)) (node (lf 15369281699) (lf 9371864823832450269238) (lf 15369281699) (lf 15369281699)) (node (lf 48933166964805) (lf 828744804203675660) (lf 48933166964805) (lf 48933166964805)) (node (lf 140203907735759) (lf 8781650066171335786528) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 385031) (lf 1116992771199516696) (lf 385031) (lf 385031)) (node (lf 26941055082509) (lf 126456722931776) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714439) (lf 7674737324360576057356) (lf 16040714439) (lf 16040714439)) (node (lf 2089087) (lf 909820588183765034) (lf 2089087) (lf 2089087))) (node (node (lf 10182728842672787832836) (lf 8412580074508629049372) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12148170899) (lf 126459138850916) (lf 12148170899) (lf 12148170899)) (node (lf 14967070875) (lf 6272631657866327261206) (lf 14967070875) (lf 14967070875)) (node (lf 3260711) (lf 972888576092618814) (lf 3260711) (lf 3260711))) (node (node (lf 10537361549) (lf 9150620983040286703660) (lf 10537361549) (lf 10537361549)) (node (lf 35738356211743) (lf 6493992579054663139336) (lf 35738356211743) (lf 35738356211743)) (node (lf 15504007335) (lf 828759098794573850) (lf 15504007335) (lf 15504007335)) (lf 119852807421963))) (node (node (node (lf 581639) (lf 14630871130) (lf 581639) (lf 581639)) (node (lf 88859811120685952352403462) (lf 9371972910223507357750) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129206375243971) (lf 8191048000041778364428) (lf 129206375243971) (lf 129206375243971)) (node (lf 62129856716849) (lf 891802890870964260) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1695903) (lf 112155286896664) (lf 1695903) (lf 1695903)) (node (lf 4228259887) (lf 9372062987713613070400) (lf 4228259887) (lf 4228259887)) (node (lf 132505178579089) (lf 6125012668180596998164) (lf 132505178579089) (lf 132505178579089)) (node (lf 3252619) (lf 1071957878195994672) (lf 3252619) (lf 3252619))) (node (node (lf 10256632915856673923078) (lf 8486484144393913319452) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 99517749035156) (lf 8634103167064992415834) (lf 99517749035156) (lf 99517749035156)) (node (lf 12913288357382577569822) (lf 7969786155846221561878) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3277119) (lf 8191327257303536304202) (lf 3277119) (lf 3277119))) (node (node (lf 6375858207) (lf 1053941275965325364) (lf 6375858207) (lf 6375858207)) (node (lf 106115288670369) (lf 7453277314084833198088) (lf 106115288670369) (lf 106115288670369)) (node (lf 1892581) (lf 7969903251635556663322) (lf 1892581) (lf 1892581)) (lf 981870490002604060)))) (node (node (node (node (lf 548883) (lf 864790088797028363) (lf 548883) (lf 548883)) (node (lf 88521290514576) (lf 7084387493895012302902) (lf 88521290514576) (lf 88521290514576)) (node (lf 1613893) (lf 7453376393276635529224) (lf 1613893) (lf 1613893)) (node (lf 130857656139978) (lf 101165807681568) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1155211) (lf 1117021359777448042) (lf 1155211) (lf 1155211)) (node (lf 12416589961) (lf 8855355991966666555450) (lf 12416589961) (lf 12416589961)) (node (lf 114912724082829) (lf 8191102043237306908684) (lf 114912724082829) (lf 114912724082829)) (node (lf 1859795) (lf 101166210334758) (lf 1859795) (lf 1859795))) (node (node (lf 14026940553) (lf 1035947767908483096) (lf 14026940553) (lf 14026940553)) (node (lf 11215908654132681342992) (lf 1080990361923141704) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16577667223) (lf 101165002375188) (lf 16577667223) (lf 16577667223)) (node (lf 3293455) (lf 130854232637502) (lf 3293455) (lf 3293455))) (node (node (lf 85231410240267290920763402) (lf 9371783753541599313964) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 136901614297269) (lf 5903588682303826657288) (lf 136901614297269) (lf 136901614297269)) (node (lf 7181459523) (lf 7969903249436533407766) (lf 7181459523) (lf 7181459523)) (lf 3342673))) (node (node (node (lf 1597603) (lf 864793387331960843) (lf 1597603) (lf 1597603)) (node (lf 15235080355) (lf 9371810780636921724982) (lf 15235080355) (lf 15235080355)) (node (lf 56629748359235) (lf 666609714825691148) (lf 56629748359235) (lf 56629748359235)) (node (lf 69826438291535) (lf 7453367399271520305184) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 112711552966797) (lf 11543085080) (lf 112711552966797) (lf 112711552966797)) (node (lf 129205167038635) (lf 9372062984415078187066) (lf 129205167038635) (lf 129205167038635)) (node (lf 7449731147) (lf 936849886958714892) (lf 7449731147) (lf 7449731147)) (node (lf 17114783927) (lf 7674737338654227218470) (lf 17114783927) (lf 17114783927))) (node (node (lf 10403111059) (lf 6863008536317934354460) (lf 10403111059) (lf 10403111059)) (node (lf 16174817457) (lf 8634103159368411021388) (lf 16174817457) (lf 16174817457)) (node (lf 5973286937) (lf 8781623037976501747732) (lf 5973286937) (lf 5973286937)) (node (lf 3244315) (lf 1071971072872398928) (lf 3244315) (lf 3244315))) (node (node (lf 18143888236565) (lf 128654404042796) (lf 18143888236565) (lf 18143888236565)) (node (lf 32438948806682) (lf 7453160220494521352200) (lf 32438948806682) (lf 32438948806682)) (node (lf 6778552356) (lf 6272631660065350516762) (lf 6778552356) (lf 6778552356)) (lf 98965375057944))) (node (node (node (lf 13221568645) (lf 1144019867797536832) (lf 13221568645) (lf 13221568645)) (node (lf 15369347237) (lf 128655075131446) (lf 15369347237) (lf 15369347237)) (node (lf 48933166964745) (lf 5903651734897633214476) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407411994799) (lf 7453250307880231714852) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1187979) (lf 12482723864) (lf 1187979) (lf 1187979)) (node (lf 97318390292645) (lf 139650862661696) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465229) (lf 7969903243938975268876) (lf 5436465229) (lf 5436465229)) (node (lf 69826907979838) (lf 7453376411968333201450) (lf 69826907979838) (lf 69826907979838))) (node (node (lf 99516339626117) (lf 10469572636) (lf 99516339626117) (lf 99516339626117)) (node (lf 12550824099) (lf 139653278580836) (lf 12550824099) (lf 12550824099)) (node (lf 120410684874907) (lf 7969732112650693017622) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195179) (lf 999917870841004094) (lf 3195179) (lf 3195179))) (node (node (lf 10537312397) (lf 100067638165556) (lf 10537312397) (lf 10537312397)) (node (lf 34638576148511) (lf 7231871349203642138632) (lf 34638576148511) (lf 34638576148511)) (node (lf 16577781959) (lf 8191147086930162090010) (lf 16577781959) (lf 16577781959)) (lf 136347495104519))) (node (node (node (lf 1630343) (lf 15704342535) (lf 1630343) (lf 1630343)) (node (lf 15503646887) (lf 9371999931821271629878) (lf 15503646887) (lf 15503646887)) (node (lf 8043708269824413548682) (lf 828750301761896460) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7583957040) (lf 7453367401470543560740) (lf 7583957040) (lf 7583957040))) (node (node (lf 1140957193) (lf 128649974579224) (lf 1140957193) (lf 1140957193)) (node (lf 7449468971) (lf 1144026463994478664) (lf 7449468971) (lf 7449468971)) (node (lf 1080978823360118928) (lf 7231817312605183361044) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3178761) (lf 972874282441359408) (lf 3178761) (lf 3178761))) (node (node (lf 819742003734659206) (lf 8855473069064303984668) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 34638307581975) (lf 8855491117547673960538) (lf 34638307581975) (lf 34638307581975)) (node (lf 17114587295) (lf 891813891356016662) (lf 17114587295) (lf 17114587295)) (lf 3195205)) (node (node (lf 10671579287) (lf 8855355988668131672116) (lf 10671579287) (lf 10671579287)) (node (lf 12953452704) (lf 882806691161735176) (lf 12953452704) (lf 12953452704)) (node (lf 16712081637) (lf 8191291202118238208026) (lf 16712081637) (lf 16712081637)) (lf 1144000076588236828)))) (node (node (node (node (lf 1138821) (lf 1053941278180196404) (lf 1138821) (lf 1138821)) (node (lf 105563922071696) (lf 8412553067204515938358) (lf 105563922071696) (lf 105563922071696)) (node (lf 42336097181701) (lf 7674755336560062316552) (lf 42336097181701) (lf 42336097181701)) (node (lf 1957999) (lf 936849888300892192) (lf 1957999) (lf 1957999))) (node (node (lf 1155085) (lf 819740897712504856) (lf 1155085) (lf 1155085)) (node (lf 828759099600830600) (lf 128655343566906) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14027432133) (lf 7969759128750899150860) (lf 14027432133) (lf 14027432133)) (node (lf 2023543) (lf 936849888703545382) (lf 2023543) (lf 2023543))) (node (node (lf 7674638256168252833928) (lf 1117019159478976536) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11879702701) (lf 1117024657037197384) (lf 11879702701) (lf 11879702701)) (node (lf 16577716423) (lf 936849887495585812) (lf 16577716423) (lf 16577716423)) (node (lf 3227925) (lf 972885284000301124) (lf 3227925) (lf 3227925))) (node (node (lf 102815008792731) (lf 918828887084433452) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953526453) (lf 828739306377019400) (lf 12953526453) (lf 12953526453)) (node (lf 15369789635) (lf 8781587010278994346006) (lf 15369789635) (lf 15369789635)) (lf 3162479))) (node (node (node (lf 1409359877) (lf 1080966172666970123) (lf 1409359877) (lf 1409359877)) (node (lf 1351717) (lf 1053942375476953142) (lf 1351717) (lf 1351717)) (node (lf 98531217785703672605851654) (lf 7674512144379207122956) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 110621361578709332299202606) (lf 7453376406470775062560) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 7527046286980976582794) (lf 1116987273641295896) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8633859947400709554314) (lf 1053947873035092032) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027448523) (lf 882782497342472204) (lf 14027448523) (lf 14027448523)) (node (lf 2039929) (lf 7969930279830390702118) (lf 2039929) (lf 2039929))) (node (node (lf 14161240211) (lf 9371765730346996776988) (lf 14161240211) (lf 14161240211)) (node (lf 1466419) (lf 9150666036628746534988) (lf 1466419) (lf 1466419)) (node (lf 1794139) (lf 6493947550754970746902) (lf 1794139) (lf 1794139)) (node (lf 3211553) (lf 972885277557686334) (lf 3211553) (lf 3211553))) (node (node (lf 17594132414484) (lf 8412697176895033917484) (lf 17594132414484) (lf 17594132414484)) (node (lf 12550815898) (lf 7305604282303086018568) (lf 12550815898) (lf 12550815898)) (node (lf 125909249589412) (lf 6494001596149522546714) (lf 125909249589412) (lf 125909249589412)) (lf 102263909990424))) (node (node (node (lf 11074183301) (lf 589835) (lf 11074183301) (lf 11074183301)) (node (lf 125906229502117) (lf 8412697182392592056374) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933703852041) (lf 6493947545257412608012) (lf 48933703852041) (lf 48933703852041)) (node (lf 140203773452463) (lf 7453277329477995986980) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1695889) (lf 105557948629016) (lf 1695889) (lf 1695889)) (node (lf 792728653582860428) (lf 9150566950839874437184) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7583965263) (lf 8781623033578455236620) (lf 7583965263) (lf 7583965263)) (node (lf 17114775790) (lf 7969930282029413957674) (lf 17114775790) (lf 17114775790))) (node (node (lf 98966046916740) (lf 119857237147676) (lf 98966046916740) (lf 98966046916740)) (node (lf 3557179428) (lf 139653412798566) (lf 3557179428) (lf 3557179428)) (node (lf 1679517) (lf 7453232285785140805654) (lf 1679517) (lf 1679517)) (node (lf 3178801) (lf 7969930296323065118788) (lf 3178801) (lf 3178801))) (node (node (lf 2214846487) (lf 102266661453876) (lf 2214846487) (lf 2214846487)) (node (lf 96114251527134608588390430) (lf 7969741112153366380552) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 127008828350631) (lf 891813891624452122) (lf 127008828350631) (lf 127008828350631)) (lf 774704907143184412))) (node (node (node (lf 9739988966106397196292) (lf 16107044875) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1368229) (lf 105565599039546) (lf 1368229) (lf 1368229)) (node (lf 8634058124478159274122) (lf 7453205258689818394636) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16174948529) (lf 7674737337554715590692) (lf 16174948529) (lf 16174948529))) (node (node (lf 2214731785) (lf 13690830872) (lf 2214731785) (lf 2214731785)) (node (lf 11879702699) (lf 15704342600) (lf 11879702699) (lf 11879702699)) (node (lf 6107586627) (lf 828750302298767380) (lf 6107586627) (lf 6107586627)) (node (lf 3293449) (lf 7674737344151785357360) (lf 3293449) (lf 3293449))) (node (node (lf 18143619768329) (lf 6862999537914772619308) (lf 18143619768329) (lf 18143619768329)) (node (lf 101717107957927) (lf 9150639028225121796196) (lf 101717107957927) (lf 101717107957927)) (node (lf 6376005665) (lf 999900282413105174) (lf 6376005665) (lf 6376005665)) (lf 3211591)) (node (node (lf 1318945) (lf 126455917625396) (lf 1318945) (lf 1318945)) (node (lf 5033730115) (lf 972878683709308936) (lf 5033730115) (lf 5033730115)) (node (lf 136355549855972) (lf 7453223284083444187168) (lf 136355549855972) (lf 136355549855972)) (lf 864785690750451723))))) (node (node (node (node (node (lf 548869) (lf 11543863340) (lf 548869) (lf 548869)) (node (lf 4362346525) (lf 8412697181293080428596) (lf 4362346525) (lf 4362346525)) (node (lf 15235326147) (lf 909801896486092808) (lf 15235326147) (lf 15235326147)) (node (lf 60480320782378) (lf 7453250305681208459296) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 9731907717) (lf 17046683659) (lf 9731907717) (lf 9731907717)) (node (lf 1368201) (lf 918836583665827898) (lf 1368201) (lf 1368201)) (node (lf 44535388872717) (lf 7453223273088327909388) (lf 44535388872717) (lf 44535388872717)) (node (lf 811091) (lf 828755801064947750) (lf 811091) (lf 811091))) (node (node (lf 5436219409) (lf 15301640216) (lf 5436219409) (lf 5436219409)) (node (lf 16040452263) (lf 1035947767908483144) (lf 16040452263) (lf 16040452263)) (node (lf 14967054547) (lf 7969714097152671875092) (lf 14967054547) (lf 14967054547)) (node (lf 3260685) (lf 8191327243009885143088) (lf 3260685) (lf 3260685))) (node (node (lf 48929945329673) (lf 7084369473998944649260) (lf 48929945329673) (lf 48929945329673)) (node (lf 1107986675685277862) (lf 9150666050922397696102) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 5906235424) (lf 7969876227838769135638) (lf 5906235424) (lf 5906235424)) (lf 3162443))) (node (node (node (lf 1335431) (lf 864791193341919286) (lf 1335431) (lf 1335431)) (node (lf 2886000675) (lf 864791188845625398) (lf 2886000675) (lf 2886000675)) (node (lf 125358017388738) (lf 5682263784414951669772) (lf 125358017388738) (lf 125358017388738)) (node (lf 62129856897071) (lf 891800691847708704) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 81000834017453136196747268) (lf 1035913683047514136) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 90067113590792198824411146) (lf 8855464078357723643962) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1695823) (lf 7674638245168773726220) (lf 1695823) (lf 1695823)) (node (lf 8523800631) (lf 891803990382592038) (lf 8523800631) (lf 8523800631))) (node (node (lf 5570207763) (lf 8043555121041219354652) (lf 5570207763) (lf 5570207763)) (node (lf 132504104607919) (lf 128656551526476) (lf 132504104607919) (lf 132504104607919)) (node (lf 999917878626533526) (lf 7969876226739257507860) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 3211543) (lf 999907981276201030) (lf 3211543) (lf 3211543))) (node (node (lf 120409073868947) (lf 1144008871808401452) (lf 120409073868947) (lf 120409073868947)) (node (lf 1531963) (lf 5903624711100845686792) (lf 1531963) (lf 1531963)) (node (lf 15772442819) (lf 828750302701420570) (lf 15772442819) (lf 15772442819)) (lf 3187075))) (node (node (node (lf 4630618117) (lf 105562176553024) (lf 4630618117) (lf 4630618117)) (node (lf 10773348923200854310916) (lf 8412634131997808754742) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15503843527) (lf 6051207673089068548108) (lf 15503843527) (lf 15503843527)) (node (lf 132507192090799) (lf 7969930276531855818784) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 647185) (lf 100060390408216) (lf 647185) (lf 647185)) (node (lf 26941055131685) (lf 9150503900445091135552) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972619) (lf 7453367388276404027404) (lf 14966972619) (lf 14966972619)) (node (lf 16712130777) (lf 909828291207708714) (lf 16712130777) (lf 16712130777))) (node (node (lf 29139004497941) (lf 864776895194464284) (lf 29139004497941) (lf 29139004497941)) (node (lf 12282405043) (lf 131956025983066) (lf 12282405043) (lf 12282405043)) (node (lf 51683154018330) (lf 7305631311597431685142) (lf 51683154018330) (lf 51683154018330)) (node (lf 3162407) (lf 972886377069330494) (lf 3162407) (lf 3162407))) (node (node (lf 10805813403) (lf 8855464070661142249516) (lf 10805813403) (lf 10805813403)) (node (lf 35738356244527) (lf 7674566185375712411656) (lf 35738356244527) (lf 35738356244527)) (node (lf 531485236082262054) (lf 7453250302382673575962) (lf 531485236082262054) (lf 531485236082262054)) (lf 1105944))) (node (node (node (lf 73735) (lf 1117004867103031372) (lf 73735) (lf 73735)) (node (lf 10846928735012479320070) (lf 9371927874227233570870) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 99740291179273090748661770) (lf 7453178237092054122508) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9372026984762097385646) (lf 909828290805055524) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1433735) (lf 1080969471201902616) (lf 1433735) (lf 1433735)) (node (lf 1433647) (lf 9371981922920320254016) (lf 1433647) (lf 1433647)) (node (lf 7583965201) (lf 7453160227091591118868) (lf 7583965201) (lf 7583965201)) (node (lf 3187075) (lf 936849889374634032) (lf 3187075) (lf 3187075))) (node (node (lf 84022336846697872777953286) (lf 136349911810076) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101716973625493) (lf 139654083887216) (lf 101716973625493) (lf 101716973625493)) (node (lf 8523604047) (lf 7305703369191469744150) (lf 8523604047) (lf 8523604047)) (node (lf 3162431) (lf 7969930297422576746566) (lf 3162431) (lf 3162431))) (node (node (lf 6375596059) (lf 918833285130944564) (lf 6375596059) (lf 6375596059)) (node (lf 4362584096) (lf 828759097586614280) (lf 4362584096) (lf 4362584096)) (node (lf 9076870067985174806694) (lf 7969876230037792391194) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 10470088732)))) (node (node (node (node (lf 286731) (lf 1080958477897957420) (lf 286731) (lf 286731)) (node (lf 106113677910173) (lf 9150639001836842729524) (lf 106113677910173) (lf 106113677910173)) (node (lf 14161633475) (lf 7305793433487435923464) (lf 14161633475) (lf 14161633475)) (node (lf 131407411962027) (lf 7305703374689027883040) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 221195) (lf 1117012562409111559) (lf 221195) (lf 221195)) (node (lf 12416491657) (lf 1116994970222919738) (lf 12416491657) (lf 12416491657)) (node (lf 43985633050636) (lf 828753600296828940) (lf 43985633050636) (lf 43985633050636)) (node (lf 2023651) (lf 7453277330577507614758) (lf 2023651) (lf 2023651))) (node (node (lf 14026940557) (lf 16643981336) (lf 14026940557) (lf 14026940557)) (node (lf 35737416605713) (lf 1080989262411497544) (lf 35737416605713) (lf 35737416605713)) (node (lf 14967054487) (lf 7453250299084138692628) (lf 14967054487) (lf 14967054487)) (node (lf 3211535) (lf 111063023042622) (lf 3211535) (lf 3211535))) (node (node (lf 50031738724379) (lf 9371765739143089799212) (lf 50031738724379) (lf 50031738724379)) (node (lf 1107986125593821334) (lf 9372063014101892137072) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6778806339) (lf 8191246163922941165590) (lf 6778806339) (lf 6778806339)) (lf 3178833))) (node (node (node (lf 1597579) (lf 1116992772475125814) (lf 1597579) (lf 1597579)) (node (lf 15235063971) (lf 8486367065097252634678) (lf 15235063971) (lf 15235063971)) (node (lf 125358017388676) (lf 6272559594774731063308) (lf 125358017388676) (lf 125358017388676)) (node (lf 61030076833839) (lf 999887084515213344) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 95118293049477) (lf 1144000075715018776) (lf 95118293049477) (lf 95118293049477)) (node (lf 102816082665643) (lf 9371981919621785370682) (lf 102816082665643) (lf 102816082665643)) (node (lf 7449747535) (lf 882806691430170636) (lf 7449747535) (lf 7449747535)) (node (lf 16712130743) (lf 7674728331454972461094) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403094675) (lf 8043591149838238384156) (lf 10403094675) (lf 10403094675)) (node (lf 132504104607917) (lf 8412697194487219961932) (lf 132504104607917) (lf 132504104607917)) (node (lf 1108007568218308758) (lf 8191264177221939052564) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3326231) (lf 999910180299456586) (lf 3326231) (lf 3326231))) (node (node (lf 8043618171440365453450) (lf 119858310889516) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 34088820293674) (lf 6493929528659879837704) (lf 34088820293674) (lf 34088820293674)) (node (lf 6778798148) (lf 7453205266386399789082) (lf 6778798148) (lf 6778798148)) (lf 112159246352395))) (node (node (node (lf 9463472261) (lf 1026926274868150283) (lf 9463472261) (lf 9463472261)) (node (lf 125906229436579) (lf 119858981978166) (lf 125906229436579) (lf 125906229436579)) (node (lf 40136939708425) (lf 7305586270103599759372) (lf 40136939708425) (lf 40136939708425)) (node (lf 140203907735727) (lf 828753601907441700) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 647199) (lf 1144014369366392856) (lf 647199) (lf 647199)) (node (lf 26391299309604) (lf 128655746220096) (lf 26391299309604) (lf 26391299309604)) (node (lf 16040845519) (lf 7969885229540465754124) (lf 16040845519) (lf 16040845519)) (node (lf 69826438225983) (lf 936842186350641194) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10182836929063844724740) (lf 8486367050803601473564) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12550856883) (lf 128658162139236) (lf 12550856883) (lf 12550856883)) (node (lf 14698504347) (lf 6493992586751244533782) (lf 14698504347) (lf 14698504347)) (node (lf 3309863) (lf 999910174259494974) (lf 3309863) (lf 3309863))) (node (node (lf 88521223348365) (lf 9150666019036560490540) (lf 88521223348365) (lf 88521223348365)) (node (lf 69823350956087) (lf 828752500516749320) (lf 69823350956087) (lf 69823350956087)) (node (lf 16577847527) (lf 7305703371390492999706) (lf 16577847527) (lf 16577847527)) (lf 119856096296984))) (node (node (node (lf 1122439) (lf 15301640199) (lf 1122439) (lf 1122439)) (node (lf 12282290339) (lf 9150620988537844842550) (lf 12282290339) (lf 12282290339)) (node (lf 129207314784459) (lf 8781343810401557757964) (lf 129207314784459) (lf 129207314784459)) (node (lf 7584202832) (lf 909817289648881700) (lf 7584202832) (lf 7584202832))) (node (node (lf 1695919) (lf 589848) (lf 1695919) (lf 1695919)) (node (lf 7449485359) (lf 13690830920) (lf 7449485359) (lf 7449485359)) (node (lf 131955422773452) (lf 6272586620770541846548) (lf 131955422773452) (lf 131955422773452)) (node (lf 3260675) (lf 882802288551772208) (lf 3260675) (lf 3260675))) (node (node (lf 10256632915856606773254) (lf 8855419025868775440412) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 101167217803412) (lf 8855464095949909688410) (lf 101167217803412) (lf 101167217803412)) (node (lf 17114587355) (lf 8781442895090918227990) (lf 17114587355) (lf 17114587355)) (node (lf 3309887) (lf 8781650089261079969866) (lf 3309887) (lf 3309887))) (node (node (lf 10805829787) (lf 1080962874132201524) (lf 10805829787) (lf 10805829787)) (node (lf 106115221553312) (lf 7674638242969750470664) (lf 106115221553312) (lf 106115221553312)) (node (lf 16712081639) (lf 8191264180520473935898) (lf 16712081639) (lf 16712081639)) (lf 1026906486276390940)))) (node (node (node (node (lf 548899) (lf 98960878764043) (lf 548899) (lf 548899)) (node (lf 105563922088092) (lf 837769591081353270) (lf 105563922088092) (lf 105563922088092)) (node (lf 42336097181763) (lf 7674737322161552801800) (lf 42336097181763) (lf 42336097181763)) (node (lf 130857656139946) (lf 882806692772347936) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1269899) (lf 1117024658043895920) (lf 1269899) (lf 1269899)) (node (lf 1515697) (lf 9150503897146556252218) (lf 1515697) (lf 1515697)) (node (lf 13758980293) (lf 828755799320117260) (lf 13758980293) (lf 13758980293)) (node (lf 1859763) (lf 882806693175001126) (lf 1859763) (lf 1859763))) (node (node (lf 11879587985) (lf 1053962166686400536) (lf 11879587985) (lf 11879587985)) (node (lf 11216124826914795126800) (lf 1144040757645852744) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14967005383) (lf 882806691967041556) (lf 14967005383) (lf 14967005383)) (node (lf 3326223) (lf 891820490707484740) (lf 3326223) (lf 3326223))) (node (node (lf 85232590831888008332066826) (lf 864785691287486508) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953526455) (lf 6051162634893771505672) (lf 12953526455) (lf 12953526455)) (node (lf 7181459491) (lf 8191264178321450680342) (lf 7181459491) (lf 7181459491)) (lf 3277145))) (node (node (node (lf 7158066364012550996100) (lf 102263910105146) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12013887651) (lf 918834384642572342) (lf 12013887651) (lf 12013887651)) (node (lf 56630151028807) (lf 7231790286609372577804) (lf 56630151028807) (lf 56630151028807)) (node (lf 69826438291503) (lf 7674728328156437577760) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 6346382602072256233604) (lf 981879282806915096) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 129205167055019) (lf 918839882200711232) (lf 129205167055019) (lf 129205167055019)) (node (lf 6375989319) (lf 972878683977744396) (lf 6375989319) (lf 6375989319)) (node (lf 2023655) (lf 7969885243834116915238) (lf 2023655) (lf 2023655))) (node (node (lf 12013723795) (lf 7084369465202851627036) (lf 12013723795) (lf 12013723795)) (node (lf 16174686353) (lf 8855464088253328293964) (lf 16174686353) (lf 16174686353)) (node (lf 8120901657) (lf 5903651740395191353366) (lf 8120901657) (lf 8120901657)) (node (lf 3277083) (lf 891820483057057854) (lf 3277083) (lf 3277083))) (node (node (lf 18143888236557) (lf 131952938975276) (lf 18143888236557) (lf 18143888236557)) (node (lf 102816351084699) (lf 7969669054559328321544) (lf 102816351084699) (lf 102816351084699)) (node (lf 15369789637) (lf 6493992588950267789338) (lf 15369789637) (lf 15369789637)) (lf 100064618266648))) (node (node (node (lf 10000375941) (lf 112155286896651) (lf 10000375941) (lf 10000375941)) (node (lf 12148056197) (lf 131953610063926) (lf 12148056197) (lf 12148056197)) (node (lf 48933703852101) (lf 6051225687487578062860) (lf 48933703852101) (lf 48933703852101)) (node (lf 140203773485263) (lf 7969759141945038684196) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1187975) (lf 1053944574500093976) (lf 1187975) (lf 1187975)) (node (lf 97318390292621) (lf 8412697187890150195264) (lf 97318390292621) (lf 97318390292621)) (node (lf 62127843434573) (lf 8191264172823892541452) (lf 62127843434573) (lf 62127843434573)) (node (lf 69826371108926) (lf 7674755355251759988778) (lf 69826371108926) (lf 69826371108926))) (node (node (lf 810733704834072708) (lf 981870486714122268) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12550824083) (lf 128658296356966) (lf 12550824083) (lf 12550824083)) (node (lf 999919527894007962) (lf 6494001593950499291158) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3244331) (lf 1071975465952673854) (lf 3244331) (lf 3244331))) (node (node (lf 720662262378037388) (lf 8043600170231632674868) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 69823216705591) (lf 7305658325498614562824) (lf 69823216705591) (lf 69823216705591)) (node (lf 15503777959) (lf 8781442897289941483546) (lf 15503777959) (lf 15503777959)) (lf 136348502523928))) (node (node (node (lf 1122313) (lf 15704342539) (lf 1122313) (lf 1122313)) (node (lf 8486322024707295297670) (lf 9150666024534118629430) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8634004080183119200394) (lf 720652910354235404) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175194321) (lf 7969876235535350530084) (lf 16175194321) (lf 16175194321))) (node (node (lf 2214731789) (lf 131948912115736) (lf 2214731789) (lf 2214731789)) (node (lf 4228243495) (lf 14630469704) (lf 4228243495) (lf 4228243495)) (node (lf 131955422773392) (lf 7305604288900155785236) (lf 131955422773392) (lf 131955422773392)) (node (lf 3211529) (lf 7674728336952530599984) (lf 3211529) (lf 3211529))) (node (node (lf 18143619768341) (lf 9150620974244193681436) (lf 18143619768341) (lf 18143619768341)) (node (lf 65425170161703) (lf 9150639022727563657306) (lf 65425170161703) (lf 65425170161703)) (node (lf 1144036915530023070) (lf 909828289865531414) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3293509)) (node (node (lf 14966579355) (lf 9150503893848021368884) (lf 14966579355) (lf 14966579355)) (node (lf 106115221553312) (lf 891813890416492552) (lf 106115221553312) (lf 106115221553312)) (node (lf 1974501) (lf 8781587012478017601562) (lf 1974501) (lf 1974501)) (lf 810742494416699403)))) (node (node (node (node (lf 1204357) (lf 1080962874132037643) (lf 1204357) (lf 1204357)) (node (lf 1335331) (lf 8486340043499488362550) (lf 1335331) (lf 1335331)) (node (lf 11953832472922519257092) (lf 8191264170624869285896) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 62129856929895) (lf 972878685319921696) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 42334217805837) (lf 837755296490422296) (lf 42334217805837) (lf 42334217805837)) (node (lf 1400875) (lf 131953878499386) (lf 1400875) (lf 1400875)) (node (lf 114912724033677) (lf 828759097855049740) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523817079) (lf 972878685722574886) (lf 8523817079) (lf 8523817079))) (node (node (lf 1204243) (lf 1117021358502264856) (lf 1204243) (lf 1204243)) (node (lf 106114751783085) (lf 1144046255204073544) (lf 106114751783085) (lf 106114751783085)) (node (lf 14966907031) (lf 999900282278887444) (lf 14966907031) (lf 14966907031)) (node (lf 3277077) (lf 999906881764573252) (lf 3277077) (lf 3277077))) (node (node (lf 102814874558611) (lf 11543314476) (lf 102814874558611) (lf 102814874558611)) (node (lf 136902151184565) (lf 7305541231908302716936) (lf 136902151184565) (lf 136902151184565)) (node (lf 15369789603) (lf 8781623039076013375510) (lf 15369789603) (lf 15369789603)) (lf 3285391))) (node (node (node (lf 2483101701) (lf 1080966174479351866) (lf 2483101701) (lf 2483101701)) (node (lf 29140078338083) (lf 1080963973643829302) (lf 29140078338083) (lf 29140078338083)) (node (lf 12027736542807803314182) (lf 7969660049559096819724) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 110621361574202983892762670) (lf 7969885240535582031904) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 7527046286980775231620) (lf 1144008871808172056) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8633913991695816810634) (lf 1116998268757803072) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14027448519) (lf 909804095509348364) (lf 14027448519) (lf 14027448519)) (node (lf 8121139288) (lf 792726997066711082) (lf 8121139288) (lf 8121139288))) (node (node (lf 7748434236364146507923) (lf 7084387479601361141788) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3691421747) (lf 9372026965513663807564) (lf 3691421747) (lf 3691421747)) (node (lf 52232909840411) (lf 828747003898052630) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244321) (lf 999906875724562494) (lf 3244321) (lf 3244321))) (node (node (lf 17594132414476) (lf 8486484153190006341676) (lf 17594132414476) (lf 17594132414476)) (node (lf 12550750362) (lf 7453178234893030866952) (lf 12550750362) (lf 12550750362)) (node (lf 1892455) (lf 828753601236353050) (lf 1892455) (lf 1892455)) (lf 105562176487448))) (node (node (node (lf 13221666949) (lf 1138760) (lf 13221666949) (lf 13221666949)) (node (lf 125905692565637) (lf 8486484158687564480566) (lf 125905692565637) (lf 125905692565637)) (node (lf 396360752573235268) (lf 828747003226963980) (lf 396360752573235268) (lf 396360752573235268)) (node (lf 9372026984762366017742) (lf 7969786163542802956324) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1302667) (lf 12885426200) (lf 1302667) (lf 1302667)) (node (lf 96768634470564) (lf 9150611986836148224064) (lf 96768634470564) (lf 96768634470564)) (node (lf 5436448841) (lf 8781650055176219508748) (lf 5436448841) (lf 5436448841)) (node (lf 17114775774) (lf 101166881423408) (lf 17114775774) (lf 17114775774))) (node (node (lf 810733704834072708) (lf 125354795368476) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3557179412) (lf 131957099724906) (lf 3557179412) (lf 3557179412)) (node (lf 14631403676) (lf 7969741119849947774998) (lf 14631403676) (lf 14631403676)) (node (lf 3211569) (lf 7674755370644922777670) (lf 3211569) (lf 3211569))) (node (node (lf 4228128799) (lf 9150422829054728552500) (lf 4228128799) (lf 4228128799)) (node (lf 96114251522628260181950494) (lf 6494019600652427411464) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 135805726941383) (lf 909828290133966874) (lf 135805726941383) (lf 135805726941383)) (lf 810733698323546123))) (node (node (node (lf 79791760533807327459983364) (lf 16643981319) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12416589991) (lf 8043645209526441345082) (lf 12416589991) (lf 12416589991)) (node (lf 1679437) (lf 7969714092754625363980) (lf 1679437) (lf 1679437)) (node (lf 132507124760752) (lf 7969885242734605287460) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 3288473609) (lf 1026932871938015256) (lf 3288473609) (lf 3288473609)) (node (lf 11879702695) (lf 16107044936) (lf 11879702695) (lf 11879702695)) (node (lf 6107586579) (lf 720657308400746516) (lf 6107586579) (lf 6107586579)) (node (lf 3326217) (lf 7969885249331675054128) (lf 3326217) (lf 3326217))) (node (node (lf 48930482233367) (lf 810742495758942252) (lf 48930482233367) (lf 48930482233367)) (node (lf 101717107957911) (lf 9372026978707803340900) (lf 101717107957911) (lf 101717107957911)) (node (lf 5973352481) (lf 891795194289569814) (lf 5973352481) (lf 5973352481)) (lf 3227975)) (node (node (lf 35736342749213) (lf 128654940913716) (lf 35736342749213) (lf 35736342749213)) (node (lf 5033746499) (lf 999900281473581064) (lf 5033746499) (lf 5033746499)) (node (lf 1925227) (lf 7969732118148251156512) (lf 1925227) (lf 1925227)) (lf 94562832187399))))))
set_option maxRecDepth 524288 in
private def p32759 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25c0fb9106a23f01cc0f8838102e944760f880f0a0eb41d41564f8581323e1288dc0551f1944661828668a007034c3369002a22f1504346511580d609a2889c107095a034a888c6a50da1443e14782dea21b1c4c069510b83660652856c06b2159442608d84bf01e1441e08d9105898203c249fd051014924d649a83cf127d440e1108266864b0c940785101852e0fca38fc79f0e3d43fe22990fd8cda13a287dc3e3041943e60489064a1ef05e403e50f58ef61bd2879c1b3042543c61628314a1df1bd404250ed800a01f281dd03b01a543ae1789006a1d31df43c4c7a90f11439e04c82fd01e111e604d8478a1cb019c069870d0f4e1bd404080052011438e19880f0a1c3045c10a477f81a61c3438887a70f4a1bd43bf807f000e10ea86ec0d30e1a1c443d387a50dea1dfc86e843a88fb026c23e50df80e60bfc07850d983ca023c86c50dd800e020286dc37520294366094837520c9435e15680130329435601d80a4a1a70ddc34650d1a0d21d5a3c7c78f09d11c5e38b80d2a19f1d5c3d290cd8e5243222b6c6cf0ad9432e069870d0f4e1bd404050c980ce05f40b450bb81b2037c85d50c78e1a034a801d003063540268048268a18b1d3c3cd872d02dd4236846874ea187100421450b780ce42da860c3ab07b1406680c8756a17f41a43b050bd8dea1e9c3928168a177127c05c50b980ce021285bc03f00f942d60be80fd05d64052859c067205d42c61f1831aa02b019c822879b0e9e099c00980052029411603386fd0e5a411281dd03b04d542be033817d02d91db63cf876ca15b04a40f1809107560dd40ca9099215740f439a501f8032034c80f86e8a1531e6c3ad502581324092853c0ef09ed42960f2808f21491e163b88784a14b0f640ca90a38ede42863cd8738a0a34144069509f8e1e034a810c3ab01a640840ca506ba0d6083284ec06701ea028403f909ba0d21c1284cc12902cd0a9e04882a6a12f1e7c3ac50958f2a1dc4385509385524246050908f8eb642363cd8708a117025408682db20b942264ff890b028e258a38ac71501a5421e1a0835ea10b17c43344fc38ea63f0c18a5059844e416480350838a6e1a12840c34507ae0ec283fc10b206941f626180f0a0f7133c2bb507982121bca7fec0d901be3ff283bc34106b941d6069901f0ea941ce3d38752a0e305f403e506f81a640ec803506d8f4a1d2a835c73f20d31e9437c506180d64182832c06920c9419e08c821aa0cb034c38886ed8dda1ca40b7506380a23e92830c03d00f91c0e3d48702a0bf043c82ec059016d416e048806b044e412482cc2a920af1d2482ac7a90ea940ee81d874aa0a701ac82450518e1a1e9c380503781f20b3418b46f3812a013c05b46e78e8e1d3c37386f30dea1e0c81b504f8e22034a81bd037010141363d2877ea0971d3c3cd8782a093089c134504787fe110a822c07d0006059a821c0a1062a1c0c820c7a90ebd40fe04d84bd01e140e681c80d2a07b1e94394503b8f4a1c4281cc7131f76059a3b2c6f30ec940de003843ca06b02540e78ffca0671e9c392501d80d24072818c069007e03f40be902f80fa400606990010de940b63cf8736a02340443a3502b83c6059a814c7a70e8d409e3d48732a04b08ac161477b8f4e1dea811c0d30e221bb43bf843aa0431ccc80fc7a90e1d06b604b81aca03b04a480dc0d30e224066376872902d1405e09681748e571cac3cf874ca02b059c03e90138e4a40463d386f4a01f1ea438d4fb581363ed2806c6f30e9d402e2c68602a0131d3c06986f30e2906c604b81b0a00f089c13341b1826a06c2802c31501a6400e3ae90018f4e1c327ffc28d07ed3ff602b80b69ff71a943694ff984b23f227fbc09703613fd634f86c09fe7192436e42358a661afa119c233046a1a6a7f8c68b0a893fbe35086be9fdb063c0de4feb8d3e1b527f4c34706d53f9e35783990d953f9611680369fc71a9c36a4fe184120f9a7efc20707cd3f761d186ca9fb71aac36e4fd9877a0efc1aa82bc86733f5c34d432786720c9c0784fd7806200cc2d54fd584720c1415e44ff86060af227cc4ff083e00643b987a70dc913be27780dd09f10de635383cf06f13f4e00f803308513f4628f8517027d3f3e1f882169f9b0d9409881568a5b10242964fcb81361314204847c9f930e741b44fc7825a055a7e2c5cb0d353f0e3d3875c8ecf1e9c3b34fc181ba03b410a4fb79f6e14aa7dfc0750d6e1122044c11101113ef63c08fbb8f3e1caa2eac4490b96175434d4fb986920da27dbc1f30d6615da117c0e301d200da116c22d045e1a6a7dac4c708f93ece364853a9f6301bc08c80889f5f04447d6c1f104253eae34786950a513ea62b285849f4f04440f882149f4b04447d1c06f011108760968158842f087406c82169f431aac3654f9f898213da7cec0eb04313e6e18086668a5b026c26284748a4f14b434885269f33130427b80d90aed3e5e0f982149f17026c2018f8a9f2b12fc7c9c075080211227c8c4bf09ed3e3e0f984c10aed3e36037811501113e2e24884bd08e93e2628185050d320da4127c261049e00da361c6a30a6e1b0a7c3c4630a853e1618282be9f0708c415d4f8188c6181a7bfc4630a913df62f18f729ef704f40d54f798d461b0a342c6c30d0a0d727bbc3110ce93dd61a283c5075d3dce118830304ed) (ReplayFast.packedGroup 6 0x350c1ba8227012201ac803874b0f4a1d5c15482c70e2336ec1478dde89b3089c04882ed07560ab43ab87a50e9601ac1769007053628821dcc1e500d60dd484c431985363a6a042c31907723aa47798de31d9a301c6c082eb011e089c07f808502fa05e47148d210216299a042c12903c603fc113808f05d601ac80c8d21010a13643888e2889b3042c81a82c50e9d021680c8d2100ae078c07f8227011e0bac03581cf1c521c9485b807d010a13647378041021e02b479c8f4b08a63d0c20085bb08551c9609481e30dea1e9c39290c889b303fc042905705521d543d4870f0ebe034c18b84a709b219ac27b8f4aa0af03fc03e80411e72021404a82c50176127c7a5857d08a611747a78f430a1a3d3280cc12903c603fc03590bd20c11c46388905b055216fc3ab87550f4a1ea437c870f0ebe01f404280d3062e010421b90568e2305f407f82eb00d6025416282c71cde016405b810f1e9615f47a790cd0f4a1c4406984ab1e8614340b48f4d0e4a11743d390ee94eb00cc0af4a67839e40d416282a90eaa1ea43af90a106291d3e80c82a88e53023c53a43b986320ee47478e8917b237046ae80910756079409484d714421ca40cd81950e9e3814867809105da0ab411182911ca51d3e0d9809105da042c39b874f1f2e3aea3a7c7550f521da4387912a8e6f024404a82ad0556088c162905d1ca51ca607f80670756024417687350e6e1e943cf86f90eb20ab41558005058a1ca48388e048e53019c83f90f71a19135e09481e501fe019c1d5809105da135c0cd819503661bb475d872902fa38140858f968e53079407f806707560bb484c87250f4e1bd40338091208a1e6c3ad90ed05591bb6832816f0ad61cb43b783de89af019c04887350e6e1e943cf87290eb24264155817d02f20b14702907f1a190ee618c806b05ee0ee451083751a8635a45da8d65011e079407f83ab044e0ab43ab87550eb61e943d4879b0e8a1d2c387875f0ed21ce413480d30b7e129c26b853d0dda365c3a78d4907c642c41ed866b0c521b346cc866701d615da3a7c1e5021607cc3a783e10426286e04781b3039e06540918ce68e9f07cc17b83db0d9a15da376c0ff01a6129c88984bb1b26366408786918cee13da26bc08f0336066408f8003024606cc673805702ae0d6c1b38d53058e09121dcc2f700d60ee45df8dd11b8e350c07f8091044e07a485a9007202a36bc3a581790f4a33e43ab907f058a0aa21dcc2f700d6023c89781e505ee3b046b28be5216a03fc703901502163b1c0c081791db2343c0e78f97077244b410b43b994360ee434886df14c21a3c30d4319a0b21d3c29e86ed14ce3a3c7448bd91b82324c17680910756019c07f81e500760b2415587550eb61ea43cd870f0ebe1da438480d321aa02840d981b71c0a44ac75d90a105da0f6c18c86cd09ae3e3c75c512b81fe019c17680d30ad60f6c850c3e1042d299e1ba90a11a851bb682c8a6720b21d3c04781e522563a3c7448bd91aba324c17683ab00ce04a416486ed055544ae0f2808f00d60bdc8958ec11ad20eac113812922670ab4376c6ed0ead44ae17b806b011e44ac897c3ab044e0ab43ab87a50e96401a895c2f703ca35945f290b501fe381c80a818102f23b64687912d225607cc897821aa25744ac76d5131823213da895c0ff225544b61f0912d22623b6a896c12905ee01ac0f2913305ee15ac86c512b85ee158c86c50599d523bcc6f18ecd180e360465f806b05d6023c11380ff03c604a401d82c90552416c3ab87550eb616fc3d287a90f361bac37c870f0ebe1c2400c808101a60c5c05284170866415e26d8f391e863e547a5474fa25a1d3c533cdc11ba2319c6e3806b05ee023416490588e9f44b4533808f03ca44ac0f2808f05ee1d3c7608d690756089c0948a758336285684b82ac8e9f0bdc0f2874f07c2285407f8a7520ae42d480a8e07030205e476c8d0f2262286a899c3dd0dda1daa898c2f703a23e5c897c1191dae143486c84ab1da9430617b8577094e436250dc3bf2146286c1ce908713ad428e2808556942b07940478be5176a0eac86081292146066a3a7c2f703ca44bc3a78a1501fe29d482b90b5202a381c0bc8d0f03a2085a50acbe507560efc50a474f85ee01ac0f2808f07c6415c094874f17ca326c70380ff007607cc10b821b036604640cb8ed70e6a1ccc39887a50f521e9c37c870f0e02020406984d301451d3e17b806b03ca023c1d5874ea0af0bdc035808f1aca31441d590070592415c155512f87721a445308a2b225e298c18882e1131544be32186e0a25b44b46e083751a8544b604781e5214244ae7478e891aba324c17683ab02520b240cd82ab212f425c39b50a183ca023c03582f706ea35a45da8d6518a203fc1d5822700760b2415687570eaa1d6c3d287a90f361be4387875f0e1201f404080d3062e0c5405080a50406129c33584db08fe35246c9811909e5299e6ef8f0f1442299c74d476f8f361dba53ac2f700d607948608a31200d299e17b806b03ca023c7638d77075604a43a7d007033642843a74a318e961e943b546918aae1a4436f43b98772186c1df86950aae286c51583c914cd28868948e9a8773298453a8a310aae0f2434c83b9144144a61ba8d768f1b1dc43c651278f4e1cc2892c08d01f20b3402280a0a24704840bb8166a243)) (q (ReplayFast.packedGroup 6 0x2840a183cd02ea00cc87844399e0607c4176807103ca0eac80b817505da02441d58227055a1d543d4870f0eae1e943a586eb00d60794019811f142a42ec07f80d32092129c2df8d29037200f400c84390892332a694c5bf094e30ec01d80190872112469450bb975606e45d050178122324c68682c9024606e4155909703293c0e0f8871380e2405a312c089010a18946e88bed1d1e3b0404781e50756019c17b8227055a1d543ad87a90f361c3c39c8ee50e26384407e80d31c6a344c096808f00e205d40fc87531e0606cc2b181989c6b023c09181b503291c4e03881f102ea047c8774625811202143128dc71d122f9404781e500d638d470383e320be1c4c6874ebb8b4e00da389c12d00ae0f8c176807102ea036438981891d8e3b6475d803f1caa3b461b3815c8e2707e476d80ed01b20f8c07f82ed0e2608342be857b03663b5c76c90bb1d760104768471381fe0bb439f87410f4a1e7c37c87130ec601f488990b100823b5c3358ed1093e13ca82fc0ff030606d483590609c6b07c40858e89218a433c0f8807102ea04b4687803d0366047c00f810b00d6079404782ed1d763b640c38e349d7703fc04a85130a1e3b5476d84b701a6401438682c50f4e02ec37a808108a6113c76b849f1da138d601e80ff20c21c6e37b87a90e360532134c06b0032099c134859321a518960448085219a1892399c5670da1189603887330c4a2efc6d784dd19f204b40ba8ddf025a07543a9c05702ae3ff41b382de89bb0f8c0ef80ff044e01ac04882ed012a060c83086f50df21e9c3d2870d0ea61cfc3b080d30552083485882c5058e13740d98dbb20be37aa312c22700d60244176807103ca0eac15687570eaa1d6c3d287a90f361be43a5870f0ebe1da439c86f30c4a04b40ba81f91d7603fc06990490b7e43cc1f18e45222612dc7208e3d0a263e547218e352207010422d8080a1e716fc07680eb03ca0bb41ed831506361b3431a82c50cd63ff433381b31ede15ac0cc4ebb83f204b402b81e505da2f1460f810307c6034c1ed856b033234c60d981588de70bb4048822707560ab43aa87a90e1e1d5c3d2874b0df21bac0f2806b024628540da8bc501fe00f406990490032020425385bf07f210d42248e3c8c4b0bb4048822707560ab43aa87a90ed21d7c38787570f4a1d2c0f2806b00e22eac68280ff07c6034c82490b107b6129c2df866b0c4a1b34698866701b603ac37981748e670244176807117b2370470280ff03ca0eac1f1873d1a1a04b40ba80d903f23aec87987a90e661d5415687370026442a879c0670e1e1da4069856707b51cf60c181b50e7a0832866c089010a43cc86650f781fe4182879c22703e20bb403881750066047c09690ef177e33e407f803d07aa43cc6ef43d5844e01ac04881ed1bde147c2878de91bda115404086f50f4e1d1c3a9900707aa0ab2879cbbf007a03fc113809105da01c487882a9058e0a446dd50f1844e01ac04887570eaa1e943d486eb0df21d2c38780190102412406984350b7e129c2248de8a1df042c50a90ed83660852866c089010a2f646e081f1021601c40ba812d1a1a433486bc1f1219f0f8410d50cd807a047c1d581e501fe019c085809105da43140d981950e6a1ccc3d287a90df21c3c3af808101a60c6c253866b09b613dc75c50c582160852379c11f003e0eac04882ed012a0ab450a875503661ea405b875f21e1022604486f2a17b01c40f88174a143023c08f812d032a06e468946f385363b92044c08501121bcc4be5041851e39524bec29b1d8d1bce1768091044e25f4379904118ce36bc164909985521d543d4875f1f85410611382ed208232cc70d909181f20b240db9058a0af415c1648cb2a0e3047c0968a1520bb41740db81b51875417663e81b91a094106113904105920b1c1478c86a0830bb404883ab055a1d543d4875f0eae1e943a28fc318fa03e482c81b920820144682505981220eac156875b0f361c2450a800301413f0e1768fc2a08306cc63e81b91a0a04b40ab835b06ce37f402282448de74104113809100d60bb40f283ab055a1d543ad87a90f361c3c39c86f3142a066408f829b05da01c470d810302ea034c0fc85631e5d1bce08481b30de60b1414d90578eaa1ea43af82ed1c363f0e08183e3062925f6113809105da01c408881f102ea047c09b812d07863f0c4be8c6719f203e4164804305521d543ad87a90f361d7c384831501420f84879497d844e024417683ab142a0ab40d987551f5e1ea43af897d196606e468d497d87c20a3c1ce82dd12fa0b241638c8692fb0c54459897d01f2051c61d4fc380e207c40ba811f044e0bb47e181b3142a410614d8dde942b02440f283ab142a06527e1c1111f5e1bcc88783f081133a246e080891c0a0f8c08183ab05da3f0c74d473d81221d0439e879f0f521d6439990d69f8702441478e5304460b1c7e182aca06b41043aa408980e207c40ba801f0111136684882aa811301c40444085810a136453350199cde0a3c7874a6785363c3a26cc4d91ba23a3c7608d69011e07941d5812900d60bdc113837522651d3e72a828f1d8d1c961768e891b823574649809103ca0eac09482c905561d6c3cd8739032a06dc0dc8e0520c6343226cc2ed063213646e38d6503ca0dd4763812900d64314035828f2206395226cc2ed09b2) (ReplayFast.packedGroup 6 0x36ec07f84dd07c61e840ef8cf907ba350c38a8367036608340c485671bda143c6f74367825a0164386815706ce136635d838687ab089c04882eb00d60dc41ea8c071bc603fc3ad8749201a41b482a86fd05520b1483f8d21024600f487b86e9010205e40c38d811e9a136482781e70a1e3d3a26cc43309b10f561b8897d03e2089c04882eb00d61d6c3a4900d205241b482a86fd0eba0ab415483ab058a2efc83f80ff19f200f40408a6707aa413a533c10b14ce433c18d4a67894e19ac26d84f71bd525f611382eb0eb61d248069055055a0aa41d582c5177e350c83f80ff03d241140bc8cf88ebf048c50a4319855600e41b883190e7b3bcc6e88ec10e6f0bcc1d582270e230ab41c6c75720da099a1c2c3850d260e3218cc31912f9135e825843c86330aac175803906e2089c3ad874920aa0ab415482c714ce0eac38842ab80720dc46e08ea91d123a3c1d582f303ca0c6464982c901f20aac3ab875920aa42a4834903d0eda1d7c3848c8707c20f8c7028e9b09ae2f6401d879f014206cc3928d5d03e2084c08c8eb9062e13840404725825205ba26bcc9301f23a241648dc10e4a0a3c7d78e530366088c7be43199b823aa40f28e8905e60eac747803906e2025418c8bd901fe135c6ae80710e6e38141f183d90e7a1da4686905500ae04b4156821f0026088c01b90a51ca606cc53a83671d351cde6e084d71aba07c40f283ab0e6e3e0c0e78d0c9f0737041d581e509ae35740f88f830e6f042c17982130e6e0f843ac876d07b13e0e6e081230216135c6ae82f3075606cc86b90a48ddb07b4376473d83b61cf27bec2f320b129d60118a749ef70234821493f811a24fa7b9c06b201113f6035903a89f313f427c45d580ea1752772c10721fd1b9e03686e69cbb07748184a1585e6285271ac2ed216115b625d856c9c230bdc86c4d298966411a689c08d21391ea62ae8fce8f4f077489147a580ea44223d1c1dd21911e860ee90b48f3f023486a408180ce020203ec06700f9020e033808280ff019c03f4195811e0652133c06b04cd029604680a4814f023405342a981220aa20cbc08f032d066e047819a887f01b421f443d80da10f2050c08d0141119e0498466887701b421d444380da110a220c06d08810666047819884db01ac136426b80d609aa0b7c06902dd05a6034816882d701a40b5416d80d205b20b3c06902cd1196049846488d3024c23440a3811a028a156c091055911ae049846a8557024415546eb8f4a1baa3a2c7a50e891c763d2871c8f3b1e9c86346e58f4e1b923cdc7a70f391e1e3d387868ee31dc43d147958ee21e523bcc7710ef11e663cd87a08f2f1e7c3cc47758f3e1e5a3a0c79f0e811ba63d486e88e871ea43ba46f18f521d0a00cc6f100311bbe37780188dd71bac00c46e98dd20062372c6e500310f3607e80670799321e1d581e505e60f625f6c06703b603fc0c1803d036a0f323adc06b21d51d56094806920551d2e1b3874780ba055a398c1db1c691c3e04c8fd489ff026427f470d80ba3f3237cc1151f211bce08c8f9e88eb026c23a40bf812a02fa05dc095017518960398f7c88ef026c23b447b813611ea13bc07304ed0b0e04c82c28577026415d42bd81320af215fc099057d164e04c8f8285830264160444980ea11220bac07102e902e604a80b8816f025405b40bd812a02f2134c0971ef506ae04b81aa8353025c0d441af812e06ba069c0551f4902160398f728073021401c8ea91de609a47148de303b63b340478a67180e050c690812d020601c40ba81f91e9e034c1638e6f08723c3a069c22705d601ac154905b0eae1d542df87a50f521be438780d3222612dc7a58f431f2a144c79c91031e99050e08181db044e023c175806b0246060c0da803d20c21bd43d386e50e621d1c00c81431c6913662898f4284d33b341138de3011e3bcc1758f031a4209a465f80f90592010c0dc909284d307c40e990c48287065c82490070b2613f41d680898d521a3201cc0850112189401c8dd117da3a3c7608ca5011e079417b83ab044e03d4156875b0f361ce48508ee5217a38440db8e3520b2344c16584391cb900e61768143007237046338dc71b5e02341648227213100e6176808f03ca09a401c8be51936381c07f803b07c606dc82f90431a1e0b3472a8ec708730d9c02e812d02b90f36835807c807301ac0f2808f05da01c41d582270de641c415681750eae1d543ad80d901da07e43d287a90f361be4387875f0e1210e407f80d320ae136401c8a15000601f41e6870c807303fc035808f036600e4386803b059206dc04090d5062e11fc269866b09e63902386cc7d19ae062425b8cd50a26332a01cc06b216e01f401c803b02ae0d9c64344d99a0a30ec1648fc288730bb45e2909117410f36164905884d3023c1768e8917b2381464983ab01fe06dc01d82c909b1050e0a18dc719363a245f28f031a1e09a41d4c2211caa0a44763426981fe01ac0f2808f007a048c1768269030e3b64289850f1daa3b6c25b80d320121c3438787a70f521bd43748081086a0062134c1b901fe01ac0f2808f007a048c17690610dea1e9c37287310e8e00640ca819709fa0ea413441439e0607c41768071012210e467c8dc1177e319c01e806b044e03fc16482a90eae1d543ad87a50f521e6c37c874b0ebe1c2487b9007062a))) (q (q (ReplayFast.packedGroup 6 0x16fc73a8f931cf52efe0918bab8372053218cc3191a35050e1788227028636041d5905b055a06cc3ab9069216e01f46a9803b1755050e1789091202a0dd4787812902862ed61448e6e9757422c6284753858a0b6c3a98e6e974319ac31c48d79c0e39023a7c6430c310c7e82482f1044e02440358039063e044c086811702362efc6038bc517423e7460e83ab036e3a3c156905900064154380909f09aa028a18fc039063e2efc14a8dde863f41241788227012201ac01c831f11ae3e745d58bb5180e0eac50a82ad02561d6482a902d213e1d3c0cc4bb585e21d2c14582951ccd2eae04e82f1044e06cc0db905d178a38a402883ab055a1d5c81e874507723524838828b02ae37f41ad80450596091246bc2f1044e307c46b8c0707560c6485682ad17562ed43ab90971e05235e178874b20320bc411383ab142a0ab408f875720da235c80b90bc983f02741788227036606e460f8c0721760eac15687570eb240f43b683b920be3eb45da4c1fa1420bc411383ab055a1d5c3ac906d0eda235c7d783ed20be346a46bc29514421d6a18fd04905e2089c048806b0072235c18f8f9d213a301c5d083ab215a02541568bb50eb24154038902d213e06642538563183e07e428f80f1182a0c0425c8c20a13b0a6401c431f91ae4124178822700720c7c6038ba10756285485682ad02462ed43ac8bab03e21db40e7905f04250c7e46b904905e2089c18f8cbf0756285485682ad023e31443ab90bd212f41b480b431f91ae412401c8295063e427484b431f80720a5446b9049063e42760e78f0f044e28540918d1a91af00e482482f1044e024403581b311ae42747ce8299180e2e845e283ab012a06d41568bab0eae415402b903d213e02e41dc84a7176a01c407881f9183e12b42508c1ca1430a54787509d91ae06cc82482f1044e02440359097180e2e841d581e5012a0ab43ab9055207a427c1dc84a7176a4266038911ca12f41241788227012201ac01c806f212e32fc1d581e5055a1d5c82a903d213e0ee42538c5103e203c41df87bca12f0bc41139079058a0aa43ab903d06523ebc14a8f0f077235da848c1e503c6360246bc1b300720c0418f9091180e0eac1df861911ad4246848905d212701447d15091836642427cec1e503b638a218fc039063e3e72848c31d20f10c7e18f83ed196641e45fc508f88fe028a835c0f5007601f2830c0ef09e1417e1f083ed190e0dc47818a20a0b7416437a807d0006001450a505987560bcc893907320ae004c1565057875607940ca50499d36411e14b8038a08b05640b0813106d1410e33386652083168430d503b87f610ea818c64501e140ae0308428a02f0dc43ad5009886610b2803c59b0c353f5638e87049f9f04247024fcda24e065a3a5c2cb0e953e0e24380a29efb40cc6ae4ef382d23eec3774edb897e13c20a1c143216d3b5e1a083ae9dab043c0ea84a101713b461a283b08f1f1e743c74ec182d242ac0cb4eb98f3218ea38fc71f0ddd3aa60d982169d1f065484b82ac9cab0e9c0ca4e53899a3e4a155c0ff08ba0aaa703c4ab1c7938160278fa29b831acc36d4d5d83c604a40b44d0f9f7605a2686c031026e0dac1314c938b7610b25f2d06900f92f66087849f017529d62dd8a67880210b24bec07d0ed31bd481987a28ea7088c01f82a921a201f23a7c5630a851d2e02282230142423c15444dda07a05a221cd01300f910ce20384050d350aae33684af09d1050e37a903302d100e601c82ab028637447608ef3044e0bcc1b3c3ab06e21c4218cc1b90ebd050e0a182ab00720d9c18c8ecd1d8e326c70383e31b8e06dc1ea8e5506e210cc5f287a117da359421c8d0e8867326c70383e31b8e06dc82083d585d60ea607c8045059a3dea1b3c03905560c646e3814319360ea4766837107aa2f94763803b01f2079404782eb00d610cc3a4900d0e061bf438a8081094e137472a8367014611fc2698ed70e7b046427844dd807603e480686fd010240a43ae87490de21c0c1758221059a091c3cf831708361384244443385d60dc426e4367836606e41b38d0e87ab1d3c07c82eb008a088416682670e9240a4381875d01420c540d983e11f5d0ea676683851aca0dc417581e5025210cc133838d8e9a3eec0b74367825a1d2a18cc2ab044e0bac0a1803906e20c6463382c905521d5c836875a8633089c175838d055a0aa41d582c9197d050e155803906e21cf418c82ab0072050c6e38ecd17ca023c0f283a91c0e0f8c5f68d0f06e21e846b28ecd01fe0bac035836703123b64763850f1db60f5426ec267086708841488e5487ab0f8c3a6900d0eda1c542b383dc86cf0dc43d08d651d9a0f8c17583d504ce0014110836707990f561b887a11aca3b341f180ff0e9a40343a086fd041a42dc1b3c1b306ce39521d4c2eb01fe0f540f88ecd03ca023c1b884dd1a1e048c1d481f109ba343c01e80ff05d601ac1338749201a1bf438a8753030e02043748ed90866144c76a4753a1ee343c26ec1cf21890f5676681e506e20e146b2901502f2343c0e790c50ea60d4c35d838e82870aac175831900720dc411383d509ba301c6f18e290f42050c3ad8d811a421d2482a82a9058e39bc02b8f0f025a3b42386c2ad20aa1da226ec22701220bac03583710eb61d243a6900d20aa1d043b682ad05520eac1638bbf1b5e) (ReplayFast.packedGroup 6 0x307c0a18039209204ac0798bc501fa03d460381991bbe06640fd8cb302c70b6c0b141fb83323a3c0f88f0f1a5e086a0ccc3ed0332319c0fd8cf902f234b46a1419987da0bc4113819903f60c646288f0306ce32fa18cc129042e06cc50a8cbe83f7073c60e4199844e34b410b81b31cce339c3af8d8082c7073c10b412ba0920bc4113806b0122050c01c8bc5063204ac6d78183031205f467c8ded1a86143c6f18def03be06646f581630a2637a425b8715201a42a43cc82ad0eb60f5c28a856b1be2170c31f41638a1e37bc178806b0122144c6f484b70e2a40340b1419982fa350c0c48ded0a1e15f46f74163825a405c0ba412b8072050c8248bc50632066409582971e1d04ae095831f075a07ec7ce82f1044e01ac1d58c21055a1d5c83681630a2614542b586ed097612dc7b246ed9ec612e47b7456b8cf61b7c0768f9b0b7e44521d6cf9d05e201ac04883ad025a05d41b886ed031241bc253856b1e9a3d3c28984b71e8515ae178822707560ab43ab875920da1db41368c8707be16fc10186cd0ad619ec7cd43ad9f3a046c178822700d634841d58c21055a129c8548709075a05f46cb84bb096e36646c483010cf61e9404a84f318a211fc01d81b701450eb61d582f1044e01ac0488d491bfa39120ccc3191f3a00e40a19049178a04ac08d822700d613041d681f91a4230840cc818902fa36542868d8909723664388c67b09ed1c362d48eba875b0eb42878163852e058a376c2f1044e1bb471443ad9f3a34841d6822705e20eac15687590eda352409483750e520f7c29e86cd21810eb60be82971aed058e70d81891e5904ae18f82f1044e01ac0488f9d02561c440b181f90e1a3d2c7a784ad0e2a403485483ac8e1b089c0358c210e1a062439b851311ae12b425b8f5e91af3dac2558f628e6f3da42568f6c8e230c7c0958f9d044e01ac69081fb184206640c4817d1b2a364c2558a208bbf17642ef869a8333089c17883ab055a1d5c81e8d4902520dd40b7412b844e01ac095812d02ea0dc40cc87371e9638a42be8f4e8ddb0eac38841999f3a143c28f8199184238a40c48f4c8333235c0c48f6909563d82095cf9d05e2089c03580911a420eac610812b1cde04a40be83750e521bb4722412b844e0bc469083ab055a1d648168f9d00d630842b08d1b1aa6080c50a81990256150a6a9ce411a9212ac0c08e3d0a1a390a690ce2902fa360268dc2f1044e01ac1d58c21055a1d643b68c8706ea35246c9818909563654510c50d1b110c7e14b831e8e1b39042568e44863f346c0c18e1a863300e418f8039028641245e283190e1a0a5c80881d903e207cc78782f1044e01ac04883ab14423cbc6a98d768ad70bc4113806b0756079461082ad0eae1d64836902d0eda09b40cc83df0ad618d47b7470d85e2089c3864a1b83a2084a386c3ed0e1a3c3a16dc3ed20fe073c02b82db20890c666908e8f03e239d408b82f1044e01ac78783ab03ca308415684a70eb240b46978faf14360c62697c2271cf60c62690c3ed2022089c0ec81f103e6348409181791b023aa450a4d2185e2089c03580911a42339c7038d2e9aa704a46a95011822e086a7d7c1171f5b03ac10d4e8f9cea35da73dc22705e20eac15687590eda07941f083d92252346c0f8812321dd39d60bc8d1a9cdf364c2568d969437025410980f100e2286a733c12902f228546904e07875637f609483751aa71bb4394470d87561c3482f440b881a102c34d4d2d83e2086a682c09105e6308438b801719971e1421d4cc781220bcc8104c2181220bcc1d59074828700e40a18c1f852e3b1a0c6c4a103a602e20a1c039063e050c5e280f50072063414b8cb2831b06340a18bc501fa41240628039180e089c83f81cf058a0aa43ab906d0eb60dc47818c1d14423c3a60ec3ed042d301e14b8e1a886b10cc214418d82862f1408080fd2092089c06080c500d606347148d051c820eac091803d055a1d5c834906d0dd60fe40419053086a16fc1dc8e3c831b050c5e281010182031407990490072063414b8d1b024600f4787822700d60eac156875720d241b4375808320a60fe421a85bf1e460ee625f8448831b089c7a58d2d0756048c1568a150eae06cc81e83b91b2606347954bc580720a6414b8bf8977f193436d41438286411c763474b844242dc808826689ab0d1c1b44143828600e418fc2971bbd050e18f90490072050c086811709aa32fc71481b705e21d2c73782891e1d2ed601d8459090e01fc3a9d09b014513567ce82f1044e0eac5e282ac86330c64659418d83e206320c8c1f902e906361f6821282870c7c82482f1044e00e40a1816309aa07947ce8753197e00ec03e86f50dee40a4839900f0eb60ab41b8818d03223c0c0a68d208ea707947ce82f1044e1d4c83f8d21007a301c03e44d58072412418f814305e2089c048806b176a2f1415683ab197e00ec03e86f50dee40a43ce8703201e1d6c2538371177e34847818e29036e028c23f84d51e9619f427a4bc585e20244035875720aa41a4836909f00fa42e482984a7008200ec21b85bf198e3e4c6654bb58072412418f8143178a3c3c5e28163176a0bc411390b7180f1bd48149073075b1d6c82982ad0d520eb41bd4bc585e2089c048806b0756416c15681b30eae4154845906920da427c85b807d2172414c2538041086e)) (q (ReplayFast.packedGroup 6 0x39a201cc7cb007222123d9c6b11fe509e61a283d7218d00e63da803904f210bc2ae853110be21841dac4df0b0109e601c87b501c6037c06a8279085e085429883b509ee19f41fb43b58b021f8c04d8095005e007427284df0fe61f942fa842d094909e662b882b1b46037c06a802b003a08540ac882c807321e43da8da304f20ed44368c570136025c04c803901be0354015801d0a7e08540ac8cf10fba1ec43f78fff06dd0ed635685ff076a1fb43ee818f0f651fb6152856101be0354015801d042a056441985650dbe1fd21dac0df01aa00ac00e880b042a05643f642798f6a315c4158da301c6035404c855d191a17ec27a8279076a202c4468863054a138c76443b581c6035427a809b076a203c40184e308c63caa1dac345013602641528ec7054a14fc1da42798136025404c8097101a222c01c853f04f132363da8da30136026430c861b191a19e41f84c8d8d5a158407180e10136026482186950d96176429744e189c219ba62ec4e50cdd315e070802d188b17cc13b48798f6a037c06a855b042a0fca13cc3451b8a317c69f82c9059637346dc83b106ea09e46df4807866a0fc23d9c7dd0f66037c06a8097042a08146d347b58f6a4354403482d906633fc1d58c448fc31f8444247f1867e1fc2411c33f06bd1ed61d188850f6a1f863f088228fe3051c1af47e18d861ef23dac3a3110a368c3f0882b073a36d41f687f1012a02643da882d050a21e41668c4906ea323243ccd6106ea3a12416c09501323afc1668c98903b18f43cc87148f6b0e7483b86c30f691fc6162809b012a007404c802d054a20741d58c850fe231c240ec2a5058a026c00e8099005a317462b87f184c6401c83b881c8fc31f8406f80d504291f861ce882d0fc11fae12190768fc31f843f590868fdf026c04c80970fde401c3f882a51a7633bc0bb8da48fdf1f84162801d005a025c13187ef048633ac6d081771a7120b61d18885073a00ac00e815710660a9404d809910f2186c2d0882d0d81311604a8097188a33fa416c6a30d4220b2642c2cb058e328262ec095012e0b2c1638c5c98e332141648e588fdb1fb444582a5106702644198c71036e06e467d4c719066025404c8c2f036a31c23e5c7cb0d8620aa40dc4630c051fae3f587cb028e206a6b2c2a508c63b346b283751d1136d604a802b003a025c0ae81d698af025404c809718ae36d41648db69a6f08f483b4ced812a02641704ce1812a02641714c4599da0dd46708d37037631126d1c0df005605d22e4c5c90d3533b604a80971b4633b40dd8c5890ab0a941da4833812a026404b8c5b1b4a06ec677482790aa20cc1e4882690ab0f141eb8854a1ab026404a90d4a1c71a8c36050d9868a431a86bc09b01321d3a86ac32905c143362c685b09b5309441714cff812a025c630cc61219a33fc0dc8c7698c331846d44cf1812a025c6d38c5f037633c2869c03b00fe426c3cf50d1878a0f9a867c3090ce533ce321867e98c333cc0dd8c60a19b06d40db8c348a8315042c4868c9077159441d50c980b602ea863c2a5075d431611b82390d35430604882e90e291b9603582210dc942ee25a83ff0b86110a85ac4770ab211f2858c09309661e72856c2f703da413a855c0f902062e52852c2210489428608682d7017542762ff82bca12f045c848c1f301e13c7678e84591e61423e17e82d504560aea83fc3ed1de141d60298fa2a0b301c482c50718b1a16ca837c31107c915ae2b5843aa0bf30fc0c08c24a0bb05e40c38d6ca0b717cc224505980ea149a824c4cd0db5411e08c810b18791766286840d0db6176422450358076120c051502188ba11646c3501b80ba057280cc7010141064e2f18276801712d430082f501f6120c051870120e61e1c23384690016005c60e819305592f965f28704a02f426c0504a1581ea00ec50a84f10366423a7d7c04b02993e7630b8fca8e37116c38d807e9edf04840948c269edb04ec7fb4f6b80d2406a7b2c061006d0a9e1748315206a0a9a7b1c2e904460b1c1544f2d898a3cb27b0c6af072a1b2a7afc605053e0eea7a7c6810da13d360e883f29e970d3c1dd4f438b1616c20b0c25106d1056e0b0801f02b53cbe1ca83889e5b1024224442f8d5a1b2a213c427004610ba787c4e50ce93aee1d0836e9d53043c05d4e8f80b6126473dc403085139d619f835c9cdf1a5c2de4e678aca160a722c34907810ece1e483b29c87023404882d09c8309741b64e3d86920db2714c6bb0a5d386e35d83889c0f09641b74dfd867e0f3c1bd46078c42181a6f8c59b0c2937be2b285469bdb1a7c35f4deb8412161a6f4c59f0b3a00da190c32121c5365e32780f085a30c441684d958d661b7a6c9c25906d1360615a86169aef15bc36f4d53856a0eea6a4c32f0cfd350e1a083b49a5f08ac15e4d21812602346904d2986520fc2690c4e30915346e047808d19f3081c0df4ce78b1a182260fc06b0f064134806904f001e445260ec093096a1e72603c095021603c25e2c05b017128861d583de942b046410c48d78e061df23afc43d0eb343d4040473783e60464882472980d234a47de816e8ddb06ec050463f8b4218522b5d0f500fd0eb602780b886cf04d485e431f83ea04d40d443198d661b720fdc1f502e906660f4837502cd050e09781ef038606a2095c0fb008e121c05240398072) (q (ReplayFast.packedGroup 6 0x1bc5eb82d717d60bac0818316977b06ec5de4c1b8122089c3744bbd81ee028a1f6c07500de01c45d9812101d2035c6d683ed182e157427843eda2860f84037807500e22ecc60281e900e62f5c1f68beb05d60dd40b7872d0ede0f743668dad020e306c8328e11011a2ef40e28b9e983701bc03a80e901ca12b42548c1b182a152c2bb4dad81ca035c10a4bab80862eaa692c04301ee36b2672d1551f6603a406b8e3309ee339473f914500ea01cc038806f00ca006c5d48bf717a62ec45fa84b703d60fec766867d0fde2f9c2e184430f0a349476a8b9c9c67339473f807500de458c5fb8bf508962fea692c08d05d603e438b4ce59c6645546928fb319c93afe07480d709e20394756c55d0429339667280751fc63862692c0e91c66035c27b866b09e23494672915500ea07f47d990411d9a19f489d8f289c67349422c8ce522aa01d47d98f249bcb0dd43d04d85859a0292692cce51cfe451403a8d251d7e01d47ac84ad020236142be8e329b0b01d40398ead00e2361407280d7042a070c6f24ebf99ca4554268853108bd33966728453089e39fc8aa8fb300ea01c489c8d731fc644f2672d16508a6113c8a284b71cfe03a406b807500e601bc0328ce503d6458c89c8e9709ee3b3433e87ef1dc2170c07f8ebf22a53396038914b19c94596229844f1cfe45548b28fb31e35459607480d709e139fe73f91639f6645528b0c22104cd457e1528f74a2bb188c2e2515b8c460f3c7fd4e7f80ea45748ad8e7f1a3145760378e7f1751456e014801b0852157424e91450ac201d4038802508a634740af8c9306d21a648acc6930a5d455e1038586a2ab451482cc56120b1454e07f82eb0f3a3dac37a800300f93ade1138f729ca3090c1b042f185e2414a648c0ff00ea01cc7288c91007e0b345f2879e9cff00a400d8e7e9a5713cc014801b1a553ad6014801b093a10a271bce1d08a63862719ce3308a638da73fd14b08511f4603a80731d6e1f4475a4e7d9cfe117473e51518d421b028a7c781209a3eec827800d02d1453634a868f0a55452e012801b229315740ac514785ee436a8a2cb95086e22042c0514381ca035c10d5141807640ba89fcd73227b05f470b512d8a6244b289dc47f00ea01cc0388065089e010474c8d751c323b8c17c80fd03ba01f437a86f70dfa307438187651e460c6c24a8207014632c289ccf25226f113c78d4c938052006c6494ebf9d7e0044221512f894232ba740cbe5014536b60dd8fd498f73a046d681b918f53a060dd81b518c934ae2fb842a972b2e5422e8437225e34ac89b853b1d0144de07280d703a208526f2cf371c223792695d12f172a117444b843700ea01c469581790a763632695c897172a117421b80750a7634aa89ac07500e2351c0bc8d02974f15645d3513388de1852897cb9508ba10dc896c6c50fad2e5621b8b95110314cc4404b9580de225c03a84370a76306244bc4e5172a114421b86c5112d3a261108e88972b10dc5ca806f0896114c228853b182540761ff84649773078c80e4ba781ca00945d2c55d03552e56014801b0bee10b25c9cb93174e2e440db8ba497272e4c5ca81b917712e4e0dd81b5172544ae12185b49fab028c7ea814c8f5f01bc04680930f5e2e7424c8bf8a2531eac7b5467985f20bac600867917cd448e8878bf68ebf005c002875ea23b11646c2511380de2fd287fc07100de43fa21bc43710b613942fd887aa21f114c22c8f169fff1bd43bd843a91af235c0514e8180ea01c42298d8d02fa38fa3e8c07500e601bc228845d17ad1f0685f8316886f3ffc889910f01d2039406b807500e601c4037821b052e0a442f985fb09ee44746118d9b1d7a3d9c7408e471e0a05f43e082eb0f561f4421b8e5ca23b44743e34bd19aaa2f440be8dfea23b14d442d51138746443e7ff842ea2171a94884c6230da144165fe817f176143fe87990ff175201c4037910382ee2ec287fc07121e601bc5e050f3a1e605f40c18ce2a1e733f40bc8d44a1e30e3413650ef82f235e2875c17d1c413f8e06b80e909ee13c433e87a8908f0f3c7f147c18f82082442350d58aba10a2820c07500e201bc6ba8bf702fa38627ffc5310b013fce12e8e6f9cde0da2766c0e901ae1a42763c6fb0f02114c21d800700fd3b06809816c9d7f0bac60f4e8985d63dca373c6e7222939661a783bc9b9b0fec226843a9b7308846dbc2f9222936d611784489b4313342244d3f893234ee20184749a73048c0dc819699ff1ad436e4cfb85de03e482745518aa23fda678c53f03351c960f1872499df01a40f5871499d7140c208869a9943154c2964c8d85e209b262bc1e902dd22360f18129036a05dc760488b89921834208847690f327ec4af8147120d21b6458809f1139192632486b10db5218e35d869a90c31abc1cd86ca907f16342d748378d6a1b7a419c41b0b5d20b634086c0905720343438602901f162c2d7480d8aca150a405c61f0b22180a401c0b505c11fee1e783e68feb026c04c90408fe70fc418486708fdf3c84600844f1e511fb65e98e97089e3a623f2ce871d36180475147e18fc200e23f1c0950132097417147e1812a0264194825105b91f76128836e8f6b1a641b4403980721ed43f047cb8ac216123dac0390f6a17ec3fd883f01c6035441b84f709ca025404c8cb51d920b241658ee7051a) (ReplayFast.packedGroup 6 0x66414b8c531ada03d42788ecd08fe367c2e182911aaa36148468db880cb01c40378065176d0fb60dd845e8037006c16acfb3004d06360e280b881cf154c0d540e5892613c2014c1dd0051006e82c80e5003633940bc84370fad039600d807b08aa1b1200dc01b00cb01d403885270ac210dc440401b80361f1a014c1031ed5006e037807b19ca05dc5e4801b1826112c75f8c22803701bc67281771792039406b80290036435410a402799ca009c037807b00e201945d8844f08a635cc75a90ee80cb3394013817900ca01bc6728141004e43fc03d911308963f8c5fd40658052006c214802719ca050487f80e501ae3ab2013c07b19ca01c4037818d176204840138bfb09560fb40f584d317ce039c24c867900de06346728071176204840138bfb00f6112c5fa82d50e4e01cc5e9806519262f3c11086e907fe125c5fc449980de06340138bfb00f6112c24c8bf48cf30634037807b004e2fec2258bf50f5e11fc24c44d380de01c45d8807317a60bac083912887db0634037807b004e225c5fd42d5831a01bc03d802717f633940388bb10242136c44b40e780920a345e7402781d2035c278806f031a12845ce849300f601bc0c68bf90962024c23f8ce51d6a2fd402583fb00e22ec4090807317a603a406b8065004e13dc33c867d174e2f9c5dd80f903c6427a013c08d00e601bc5e980e700ca009c3c487030dd2306c233822117c217fc5e782bd058a0b5405280f917cd066607480d7093e34aa0c6c19901fa03fc07a807b08a60fb47738c9f031a382a1f6c0e901ae0fb433e84f687db066407a807b08a601d489c84d319690666672803d00fa06641f686e50052006c24b84288dcb339403d845300e235e409080731d3a1bd401e8f2b01260ffc3728c931cd10fb60cc8fe307da339403886f5206601ec2298e1d1af21ce60ee8169824205a21f6cce500e21bdc381807b08a600f422a80e901ae13c423f849f0e720fb42b085808e7335145de8c4c87db339437a903302420fb471084db83d605a21f6cbb319c9066603d844f00e63a5c2298f1b0dfa1d9437a879b205203a407380d700ea01bc01384f71d9a19ac33e87ef1dc212e42e182ef062e414c31c82c5213a3b1203dcce501d2035c03a807300e20fb43f3807b1d3235d40bc8199221e3c9427884f71d9a19ac33e8f291dc60bbc07f90f70dfa1d9418d83e117ad066603d83ed19ca01c403a8d7502f2048426d8f2703d605a41f6807b00ea339401e87e700e235d40bc81991e4a04047dd86fb216e324c73244db87da3394038807500f635d40bc803d0fce066479285611729066603a80e901ca035c0c684f71d9a32c4335867d1e5203d403e8ee305de1bdc37e87030eca0c6c1f08a1480f71f9c1f68ce500ea01c414b807b0332417477f845d1dfa01d40c68ca301ea01d40388d6700e63a341488e5b173e1d2c1ba8ef0833301ec5f587e719ca0fb40cc84d389461266014801b08510e962488428833306640bc80ff007a01d475a87d121ee1bd437b90330e061bc41488e7d074a333422e8cce874b0884014801b074a0b3423f82470b5a10aa1d2cd850f7d066607f803d00ea01c46c6845d030e362c03e86f70dfa1c0c3b2818d189e066423f80a5059a0a446a8419980e201d40398d5b05d603a406b8029003613cc215866b0b760c5c1668d50831b035c00d818c80f72fac67283ed0fce0a5c03a80711d7e1b24148819902f201ec6c58d671aa235fc1d28c4f1b5a12640e281231a810e96038807500e605e46ad803d01ae019404682cd074a06cc0a38f97214a363c3a284ad21590e96166822105d60ea422f83e10e0a1d1483690a504ce0d6c1b883a4893301c403a80731ab60bac75f8d8b01ae019400d8dad038a134c6a08739205a023c0f28765221a136c25483171b120b1424c80ba89a701c403a80731ab60bac07480e700ca009c0d981c51a82023c0f29057032e06546b1853d074e34fc15d8d89058a12a480283e12285117e16680a083330fb467287e7052e01d45f586c90a6200f4038845f020201f437a903309a61edc6b38121033241fc8a1416783d6059a269c07505220a5c01e80731d1a01c403a80731ab604043d5806500fa1bd475382ed03d21e7426984a90f86324424c8eb28f6f04043eb81fd05d643dc37a903320520a447bc87b68f7f01d40388d511cda04840cc47b780ea01c43db874b04ce0e5c6a880130f7e06641f3445f97d614c420a845e97d70fb403a8ce50fce3afc5f586c91a8e05e48964e0386220faa6a3c07500e244746c54c159d5a13c25f5cbeb08ba116c7ac4beb9eb611647b34bd781ca035c2ae82188fcf01d43f38e1917ae0a5c7074be383d2451a5ebcce500ea01c43f38d47024201cc701814107da44d487b86f52066066471347e797ae1f9c1f68ce500e201d46c5897d8242060c07e803d12f92ece0908768973f01d417582f71de11f9e67280e901ca035c03a802509e22e7c2ae8559035631ec3f34b9f81d2035c25084f087db01bc03a8071176633945fb83ed17860774090817702d21cb43b28727173e305c5ebc57d17292e7e0378075178603a406b84f109ee19ac2ae8bd70086012c5cf849f181d2f5e23f870300de01d40388bb3024201cc5eb8065177a2e7c24f8c0f092a2fac60a8be307fa306a5f5c0d7003602dc162807300ea))))) (q (q (q (ReplayFast.packedGroup 6 0x156c3e8848d12d224b44b1892508c2278c4b089b30bd2257a4d9cecd12c512364d98b63091a17d43f7448d8fa226cc4da8b27013e11845a7848d08362bf24d9c5f70fa211847728eeb1daa11844f189b31d9a2d4c2f78b4c936726e42f789b29dd728144fd8a03201618b42f789fc9dcb3ad47fa8ed593762d54766c24321993ad64f989fb0b1a20cc4f44d8b848639d24f1c5910c5a180a35cc6b90f8d1f5e02c80b88fa317ec3eb8e5b0ab2156c3eb8eb51cda278c4b487d112cd278e2ac855b0fae362c4f18ed51d9a2b4a76aceb51cda3b3456a87d18d3e1f4435f4ecd87760cf41ae823d05be0c24763c20707d5278e4f18a05040e0eec1a787fb13a93b1611e8ebf86120b7a6c6c61d1b811f4629887d10a49362e1978d8b05be0b8402c80b901b6043c6c64eb58d3215541e04eb383160efa756c10f01711f5e2fb87d69d4f08f41ae4d8b897a362a73fc4bd08ed1f5e14f85591cda118428087d719ce2c9c57e841b1cfd1f5e5a787d7169a182435b86810a4a17bc29886bf16a539fe26f84889cfb137c2c34e6d8812131423b4e0b8806356a11ac2350936382a72dc7d10dbd39360c585469c9327e44f189d5140628142b283cf1fd538ee0f783be9c6718748054e0b865a0b826c6d0851a912ab61f186cf10a52a76359869a92f708142c348e391c62532478c5330a6e23c24bac5331bd925ce0768174846b157411a4875806200cc16180ef08f90fa607580ed07d120b6019802302b91d7e0188ff68d17140c01b460b8d160d72303c6a7079e1b4a11ac559046a27746898fcb053e118443a8e0b153a20b43af8973155a182c30389688c1725ec3058e3312e92ab655686070a92063c5514aad9b1a2ab4719c5990d6e179a556cab30c162ab24b9cce716a225cc3038549031e2aaa416c29f08c220b45a38607169520b614f84611a1a20b45a44a9d846a21d47198963053e363454e4e358d6a1b8a719c5591689382e14f84610bee382c6738b41153636344af4e0b853e2d1454e89631b1b063c6a149dd89920c141f44875846a156414f846113ba27e449689ff031e15262a4860887d30b0c01a847c846b36341f488751b2a0a7c2308e0b1c6608d4416c82d0c1108d65b1869f046a2bf2719cb610c0e2da2705c29f08c22d7c5b3860b0bda2d626aac389190307d409a81aa90eb0fa46c684610ebe0a7c43a497399ce181c4b948759aaa2d8c3f7cff516c118ae26484e799d611f20e0c20703810fa63f784c9097a129c07680dd0ab234346c6846108fe126c24b8e0b0bf20a7c6aa8219058a2d8c5af8b4512c62b3c43a8565040e39247268e3b1902139c315866d008e24fc1e983e89c171fbc07680dd1c15389e19e83bc9c431b245e04d5186523542044c33f0111382e19483a3042a0fda6a3ce0b16bd1fbe2ac8d8d0936343414f84610bf235543f783091a8d1fbe230829f1a1a17e42f98d5505ca0a4c148847d080634346728fcb16c61fbc5af4e0f8d5a1a6a3f7cafd16ae188c3f74e0b8c462d5a703cee71c1615f47754b158c4218b458a4db78c4218b45ac4dad881e00cc356852f19d60d3c0ba4d8d9b1a13ac264832d0cfd367e282869a9b1f14140b88e289b1b0cb46c684930cfe17c488c86df0d260ef23c7c1070f1d363619685591b192ff678e8bfc9b1b11f4208840f09260edc33f869b0b9e1acc88c4d8b899219fa6c4c61f16b9182e2c8862d0c152c6619482e48e871d0c58c425f884a097c2de4d85852e0b926bfc68906bd358e3118ffa9abf07bc0784d5b84aa16f26aacce716aa181c5a84d5184aa0b92471c20511c5216e68e8cfd0afa347a00dc01b10b5351e57e8f0f16bd350627285869a57081c0de4d1384620c0c161475f8dc21b7c358875e9a1b1aac36f4cfb840e2baa678c1ef043133961828664999f14dc36245d98a221762663c1e5198d30860f28c20999b04b46864ca381f23dea1f6c10307d9327e352915c990b04047634c71990a31c2649c08d19f5324620d880e8e5307ac3944a2185e62882646c4af1dc9117e0f7845e9757048c5d54c4f808a3612415c6211055306e0f38cf097d703ec7c146ed80861bb25dac0fb17692f5e0818e348adb07b42b64bbd8076344a232c4a908c9134e0fb84d281cf07dc0734bb380862ef25d3c0ff2155064e183819283f704d40fd4b9f873a381a3d3c0690f4d1e7e07a879e972b0d241dd455183ee1542589c0571da91c3e307870e8b270c0c2c94a158be2112244bc5c30dcd152634385489103023c0488d428fcf133c18280f08faf164430447d18d260eea3e3c34f070d1dfe3bf8001002215aa3e1c79d002210ea3dfc17d228d1ede1a483bc8f5f0fec21f47ab858e3f0a3afc4c9060a184433146e78ebe1b9a3cdc22719191df63a18b170c3e2c6a3a1c6230c422c4a330c03b0cc1154609e85508dcb088417b8266875b04241d6468d81f612bc49f45a58b4a00da232c3fd0902119233cc5d11b4113fe11884fe8cc303d480b807c8cbf04f42aa8ff689a7131c2a985768933169c236861488bf071c10a4229845209da21bc65f01de198216ac2b505bd066622b8487008e12ac1fd8dcd0efa1d0c20f40e987f612ac0958705209a10ea03dc0551f45019619f868c804f170c6db401b81d2035c039807119ca01ec013801b05aa019422a803d089e114c6af8d871b36) (ReplayFast.packedGroup 6 0x10743018b2715fa0ed448546038e3e180c4838b25076b14d41da460395e2180c582471f90f64554301848b935e362c527448984860d7220ec349073e2e543f7822b06d1105e35189a1169e268489686a3215a2be44fd8acb164a105c2ad8b40882f137c84684630c061224245808f083a105c4d8886f14a20cfc38f49a1a25a42b44f689a1215a27fc524841b225626d2524c9ab1b1629224f6d12d215a27b48b3841b107d27b689689ed0ab62bda4f6d0ad1d6627b48b3c9f322ab29146c589a89d6742b48aa84630c063acc67349ed89be106c2318488934328f44d08d8b13d945564ce8a371b16279a896c349074245fa889c5290a56132c2bb4fe380ae0572351c55b0aba1a8a596c53516011a8e596916f0bea1a8a6c9c0ed09e12cb61a483bd039644b23f7cb950fde0af2351c6a322e121ee46089e90a6a459a34ec61d0ac21a72351c3491ff21a8a3f7c30506311a8e3518fe316bd1a8e35187ef135e2c8c7728ac88fdf1a8c59687ef13522b0c18891548fdf118c12c8fb907261fbc77289890d8622d23f7c80b0bda2b32351cb47165a0d248bd86a30fde2ca443d9113153a13ec7bf818b1cb2295c361890c965b0d247fc8b2d1b26243a8bed17d0c3a3f6a596d18506922cb45698b2b09c64234580490392063b94474518586922cb45b251838a062a726c9c34916592eae2638478965b0e846c947ef8bf22eac1a48ff90fdd25d6281869a8fdf15742fc8b2d230a1fbc8c1918708c625d459551879056278c4ba8b5b0bd22d928c2cac922ee2c8a596cb2d16062b5426f908d1221460e4068aeea3030d241cf917f86d6072c1de517d862219ca8bdc15504c20db24d1c4e3134545e627184df15fd45de57b89050d0f137c846460388c63dfc2a386870ac2180a8bac6210c0d3a9e19e8ea6a2e7158468650ad869e42b47a588371fb61c3c28c8a9c861f0c3c185910ca2e317e48b7c55b175545b62638476a2d7187436d515591fa410610483ea97572eac5018bab2082452c7bc89d4975741042ae8baa9fdf13942c08feb8ac21b7a5d5d1551fd629645a48b0116c221fc4dc888316560cfc26f84630912122c20e84171fde14d438fc35f06ba08fc165854902461c7c5d54fef96922cac5b084630916027452c833f0b0e07f473a835f059605042a4818b03ad3fae7f58fef22d314cc8718a389fdf3de451c84df1fde160452985610d621b7a7f5ca451fd62bba8aad15516962bdc4ba8b48a2ab45ac8b4853322aa2c0a8b5cb61165620345b45169a2d23de452a880d14b545a68aa8b2ca2cf27cc1da89e8a08315748a18b4916c22cac2318e5920823d2a8b2c021006a10a28b1c5190d35450e3628533228623ba8aec4630a9145566f6853315de2bdc4068afca2a714cc36251138b3e16748894a318a6e24421ecca3107b1452e501853313d145162998ab8a28714dc580513da2220eea351c09707791a7e34f86a30d4229c289dc4e309ca279a89cc479226b131c264869ca25b09641b651298b22187c302511d877a0efc04c9110a233025c04c83bea227444401b819f077944461aa8357006d440688083f4a1ef0efc1de80990d2643da4b9cfcb08f225cc29750ff85fa0af287bcfd9077e43be18286dca15b0d3c35a8c8b071d42ae1dd870f0d3542962018476901b118c406509d88c620aa846c5351bd5268e26f89a29ebf16443168f5ea10b138c337507f8bf22de282ec6830c0a1514759c29f1d65416635d87c6a0a71884337504183160a7c2a450178c4619ba7fdc2c70ce120366f7880d03161a1c5d24feb8a663de27f1c9b5159e2c9c772c31109c619d276ac6231d6b0c443384e83859a0d8273cc40308f539362b286d49c6708140de4d4980ae043405b4c8b89fe0eea5d2c3bf053e18223e8c69707751b8602f842a8c931adc34d42358bf608d45b08ff516c6192441b8e32891b0f3c1f242358bf617dc11a8c8b091a1b843e884c908fa00cc84280eb060a2e941df47d189261f42645c2350dc2123423c847b01de12f426480350046100c6a482bd1d6a322c5a98d491d9a26e2645c4bd09923d2c75a80dd1a9202ec13190e314a2296c5228a4f1312090c2b28e831cf2121c6454e4994a23b344c443c3a1c628a211ac5f7078639242468fe3046a20dc2308ed5106e19248718ee49c9317dc7248e4d16d21184805862d1cb53c761ab83ba9cb717c45ad4e4d8be245447fa8b5c9c932d547fa8b528787280c1e1864922a227f21e1ca05078611842f489e313f90f0e24689f9140a159423089fb19ce392414f834f1c9a0f0a370c48d1cb61b8411a84c908f1396e3708e5b0992193c78e847c9fc711e43598bbe9f0701842164f7b8c5a444235cc2750d713c7601a82bc9e1f00c415e4e3396ae29547198b609dab3b545a94efd82ea14ba778c34f1e961abc1cc84ff070d3bae3578399070d12362ac848c9dcb29648a88a529367062c695495f8aaa1a6a3e8c3350cfd0c9619b83248d3b1aac36d448d8fa212342fb883712be1a744da8a551b162d3a34ec83708c21a744d98ed5a016187436d86ab14b2362c4dc49b38c9211845a689b316a51a763248ed52016187436d869d0d813b565a68e3314a1257e24685f7106e192423089ff13f627f44ea8e3312be280a719c6a90d8126ce2c886038d561b6c30e860292bf1aac71986da891b)) (q (ReplayFast.packedGroup 6 0x432a8e0c5d71f2546fe01e8123036a03f40cb917f00fd46f60f581689b9b12ac6e651bb89620ffc21d51b98246076c0cb4239857e0aec11c8614a36f04d4073471b807a1c6a8dac1eb02dd46ce3088ce4a363043c25e84950172008c23a51af8b36185a8d6c4e30b0946ae3218616a3533a7c1ba8f12a34f03fc04050eb8b4236026becd7d21d62ffa26bc4b90442135a8d2c61108ed468e1218f4287630d041d851a18a0215bc297519f8d2e1a3c1c5519d883a08f414f82dea337360415a87d087db010c1f64c8589563212510c1e514411ce60bb873893bb18444ee4c4f81f2313a376c0f70dd913760bd84dc9a0b0794682503980d240e28a7c069229d412e2e190bb209609aa26bc5c309ae009a8ccc459008201fa8cbc74d0df601f400291148ad705f464284531f761e8c00a80030ad546560478bb89d073a0c1f5519380be3f4c0ac4d9780be10a2351c6dd060a1a8c1df813b035519363268d96a3230fc48c7c301212d199606d80dd0cc9463607580ed0cc9462e0b8852b22d614a28c4c1710715451682e9144a30f025c705c09501aa037c70551858d32386a8c0c1090175276e1e489daa2ff409c37b45e18bc21a6a461c3c91185440e25e84f09ba7374c52c4fad81b63eb2879c1ef1fed3dee02f815c9d873dec57649758a06104a130c6bb12e9093e130824e9cbf0a946a14e57a1e62f048818ba89b3f190430b4ce98d6e367a3afc75f057532a604d8ce8993b134c1de4c8999123b0c65482cb1cbd322664482c7059a3272644cc890592395a4c2c3cf079226128bdd05d10c71404431517785fa0c0430b517185fa0aea6c9c0d91b252fae0238bea9a9708ac1604d0786920daa674c403006d2eb66a58d07175a05f46744de7865e0b926a5cde7176e060c6a54de782ee05e45e44bed9c72304c77c8d2717da379a507ca0f130545be20784749ba714cc51c4db39ba60f8c6d9516b899611228aad15513a137f63538dfc9ef72ad41e28a789eab0f241f34f07868e218a725ce4b1eaa0f8c7834e379c6e2f02127c24f21de45aa778cef11ef545ae0a9836a942f0f2450b5167880243ba507c9df054a283a8aacb8d054a2ad28a2c6bb1b3d44b630d8647057544ae0a98036a1df0d2c1a68036a0bb0d4482e4bd980b62f62856c37f0d3542ae0768448a11b1454285869aa107036c06e8668a0bb0d4c01b4ff1898213c27bfc53711dd39f61048e7c9ef72a141eb8a32965b2cb44874f4f87921b52247c4df091d3d2e35d850506a61a6a518ca3116d13ba68a28ad294fb3c4c77483e31c3d236e1e288da8eff01b43bf4a2994fa0f5c5144ef1879e0f245114ee587920eba59fcb1f09be2cfa72dc13102661a6a724c0dd01da086a705c21b03ad322e09b852a98431b2478d4b45844e30824fac3c91ac527be4fa84df13dd2cde2ad855d056a166c30d86170992382c23a4b35851a0da2292c52b03221492599c2cd0cc12cc6781852a8d7f1a7c35f4b2f8a0633ac2094acf84fa0e2a562c39f07e529261d183f6933b0f3c83748f18c9e1b72406c61f13391a8e87783ba8917164430243b5901a0ed424586a311e237b45aa4973975625ca523c6b70d3616962d185a493db062c7f849bb872e201a245c3b51fea122a4dac56122d51b0e2b085828d0b092c12b803689170ed440689bb091628141218a310d09122e3618a5b0d76122a361c6c312210ed635183b5136a2d4a4f1c4631bdd27163538e4c936b0ed44068b69136a280c4dc8ecd16c126d65b08349136a2d245a28b651ebe396a4dac1a30f6d20364da86a3101a333c48349b5901a0ed43518b52935715cc36d499da19a19c4163841c901b1a8c406899d13561b1429b88b4935726ac7a5829f19fe187420e89ff1216090c84149ab9356438c52a49aba1c639244ea499d901a1acc2458b95053e156c8718a55149e339c231855d148921be29b890a901b0ed44dc8b61101a3b34501480d8ab62d24359880c89170e4c245482b853e1072406c349101a13ec85586dc901b2d841a483bd03163dfc2ae8b2a89170d3c64587c6876b1a8c2458b4f09161a8c1da855b16aa2d04406855d1649122e4158ef10ab621bc4ce848b1de229546c589b48917122c406855d22a92676415918113fe21bc2ad882b230227e4406855d13e521be1da882b23023bc45028a5b067e0d7412189ba90570ed4351855b0aba20ac565886f16aa267440689c51dca17ec5bd499d8aca2cd44238f7b148e2ccc1a783bb053e267431085ef166d26767a7860490df2cbc58284df10dd20ae415855d076a26744d589e30aca27b4524880d12152926406868715f927b647e82090b0614d457749e393c624443438b0293c717ec59f49ab8ab6157441589ab22ee26724d5c5fb16612676415855d076a267456a8acf1356118c4f18ad10bde2b324d5c5fb158926762ad8ac891771a0c2a2482b8aba0ed42ad89ed20ba2924846882b135622ec27182091f5120ae310882b18ba118c4ce508d968a380c104890aa0bb26ec701820912213ace271858693db27b456a4b458aca1634310905d0da129265a2862118ba2bda4f6cacf0c42317455c49a18c42107243dcc4505390ed62ae83b490df423448947ef84861c7e1ae86890b61180e272908c883b163430244179fb6133c68643b5a15a1aac351841721ee1b7c0c581a30ac2) (q (ReplayFast.packedGroup 6 0x49fc7085211986648441428c2ca4234a140be8c250a2630e407e81d900ce30d417d81f5184e023c827906d209a4a049088442a503170c940528589764a0c62081f920bd4a0e25c84bb1872143462052818a2630e293fc0ff186149f685b8c2a84ff09fc619527b8202432a93cc03f24cd49de17682fb1862310c08d84c321bd426608b9098a4eb12a41fe8466a4e70c1c2668662950330c431ec297186518e61d5819a8a97310c33684af020e16fc1738a81184a01a40f490f1185a0c0c2ee8c2f21821e6431c863d0c021b3c61d8c410a963e72878c1e900d20dd47e5904f20ca41b4009826c9f97003400790f090df0b9c17f8c2d186a089c1ba826d0e561c923c7c66d0f1d18c662180db095e12e425d84b5187a30e46208c3b0a1a30fc9028fcb0ade3e7c2f78a310c6221bc5b05241823630f425584ad248230e2938c4ab095a30e428e8c40a4df05f4936c175184949ae0c490b8a4d319b418b5267986609ec61552658a1a30fa931c013222901be037811301e149860ef82ed0f39497e04882f3209d3d962198f64a4bb30cc1c08c24a4b7143c61f436784420bac255806d020e037426784c9188230ec049836718520784827904d2376112c03d8c3686cf024c255806d24a646ec3c1904d201a413c13381eb03ce0dc46128367184d49669298c31020e00fc04086f50ef648f462184c9237630ea92bc2c7185d36e608890471722494c01f92548b9f173c2e18783201a36e292ac10101010a5661882951865494e229844b1722034c61b5251858e0c5a927c38118653ade0488eb6a49b143c6125245a496491221ec5c309724134836843d002e009a925c10705f2114c44b50a589224292924c491186d491e2a98fcaa48b2e441478c32a4873094920c51f1881436e612905f21b548fe13d8c32a47b30c4177810708a6225c7bfcc2d1d870a146194ae1826a2b82596c1fb15c3309c0f28c34955f009c61c4aab853630ca540c51f0a2631042bc8c3e8b9f170c1fd84b9088517262e785c894e329c460984531eb929c6225844f184529b65968a2f8a663dfa516c3691fd201740ac4a1f865a488250ecacb07922a6a4cdca2f155e0f14538499594da2b841e28aaa9323264451683d7150126461e783c91439263e51783cf0792287a4c2c5110a121a6a475c8eb130e26441eb899a91d726144c783c51329147628b851d0465236e46188db11d5230e46188ce9a9f387c5e081811a89312e7788ec2988f311c16582c71895311e62382c91a9d48ee291869a9303417470d4925916a24940a389808b1f318491d858f19f948ee1f1858f1a2148e60e7815ea46f12ec3ce50d381ea434a0afc05702bd48d602f815e99ef33dc1714d0f83c6343a84ad09509d148ce7b5914f002a10ea461c8c311890b5611e82d4a4630454849522f889a23ba50bc3cf142d2a8e52d8aa3078a2b528f0c4970a964782916c021006a10b2915c591103548a61038fec9b53025404c8da899ef00740168cf69c8b00ac00e855b02b133de19682628fc32f2c3f04c7b847a0b725e6d0430c312e6e70a817d1ae12e6663d8cf6972f2e645e68b97058e2e6a5e6c2c905962f325efc09b0132186a5e5c099012e39125cccb9917960b345ef4359806a00cc1ac52278132026c8035225856a0b54911c2e3021a02e2910c25105bd487e2b78dc086870d0c0a2835ea43b426c3cf521b822241d2809c07d0242404c0b552198366235a90bc12102d5020e04190f5a1ea46ea90ac495021e12f4279521385020fc2908c0172229483e3818bb2a41b127c5e248d781f646ec24188d6a41709dc14e520983d205a28ccc10123312efe2b98bbea007041c80143d985ee0dd41ec826aa40f1a9c1eb86d2a40b168430b5203873a201a8c8c39f082e34348c88fdaa3ff0e8c6945191a3220fca76bd1ff1dad48061e28f7523ff0f9414f8ebea3fb02ac17251fb88c218fa8fcc309233930866108f5ca3ef03fc85b51f580ae02fa8f9c111042947c622c8ef8a28b451401b518f899e463a8f7c6b30aea1b7a8f4c1f707794606280916e87530f8c17683a8a17f42fc85b4da7809e46026cfc3d7068a0eba573c6210c09257e4af83c0950716846cf458f9506369c8f44419859a005c00387490e061bc462782470b1e10642d744d587261352320c6410c7d2a0e0dd91e8945f2b9c54183d7145d225e25c8896a3db03d40404dab886e198c26786de98f30c1416148bb8aca22ec3684c6398c606e40da8c7898c7318c0dd8daa99ef33dc61c51eb85320fda67bcd03036e33da8f4cc75036a317a6d3c1b91b4d4416882818902fa35ea5d7cbaf031205f46b64baf975e05fc5f851e7807602828f2c129032d478e86282baa3c3131c69d51df8a7a06aa85fd0bf0629477617b879ca3b700ec03f50a5897a42928ecc091011e316a801c2ef20050a9e11182c7054d475e01a803306b210ca8eac1771865253e3bc870a914f229c104894e9a5b0444696495792b615944ab415d80a205728e9c111043547460088f73802e3dca8e7d1cf11d608144a951cf8412081c45751cd897612bc2c047339f9e0a72314c6290e651f0607f87c10101472e2638474a3931a64349852887230e447f451c787221352802c107095a40128cec58d233a16c28e2c06119510abe15b82af076943f608390fca38707240d550cb80ce) (ReplayFast.packedGroup 6 0x148c040456da34e148e0028266887b04dc612811f0a1a417c0b54337826e309408f8033066e0bfc17e8c2d186a30bc22485bf18ae0dce395879a866f04dc6129293023e00cc012802b020a03c403780f3022e2e44614817d03ba40e40478c27027604f42ea42f184fe30b2153c4a9188630ec2f19265066d09ce13b83710e49084e39a906d044e04e61ba8266826f0dcc09b8c43060a30bc06d8301186230d46198135184e0eac9408105052230ac15383e107c6086c614413786e604dc61882fd05fe30bc61681390e92084c2df82f0842704e43a48373026e30c417f8c2d05fa30bc113928d155d04e609a8c2706e604dc6188c3505fa30bc1d582ff185a089c57080ef2526047c0199055204e0ab40cd85ff0c0214f423e8c3a826f04e461c8137185a0dcc077803304e6112209cc137185a2aac5c88067026a309c1b98c35060630bc1d5928101b6047c08284b9198e06cc09c83e107c6084c6144139a5020a9c9334137a50210f462084bb15c201ac09a8c27011e4a4c827904d0e2a403409b8c390b86009e2918026826f0dcc0778139026e00cc2ea4541a1ca432c2df8041251d10f67e8928124fe2b840358135184e023c949904f0a3e30e421e845524b5148e00b844288d7494c44b8b9086ef41348dd4373986a1734616806b026a309c04781372526047c01881e50ada3dcc3b1902d06e6129c26684cf09921c5c61c8c4118761e3429f8c1b07fe0eac3cb846a86e71d8c816856d1ee604d461385cd185a04e409b803106e616fc2ef8c390a460ddc617452383ca4a4c08f8033044e0eac75b82f1033612c43a4853d1876415423e85ff05590dde93b860f0c910dce0158025020a03c43b1902d0ada3dcc09a8c2703ca17346168139026e047c01980312176148c1b98c3b229e49dc7da8c2f0a7a18e21b9c0330ada148c7b98135184e07942e68c2d026e04e40158025020a03c485d87630eda40b408f8031168a49dc3348c2f0d9a1b641d58a210d36066c1bb83730a812d1603585ff0a421a6c3078b448a4715b47b98135184e023c94981e50b9a30b40358033026e04e40158025020a03c485d87170f1a1d8c816811f0062310491d8c3b0a7e306c1d58c2f24ee183c2ff869b08d60ffc2918c38a477309c85a914f80d617fc3088b45968a30ba85dd0bb188212dc2598c391876453c91d50bb8a3e30e42558c3d217612c461d50bba52e13b444585210d351d8e2b68f73026a309c0f285cd185a01ac0478139026e4a4c019910d24fa31043b184ab0a3e30e23b1c033026e04e42b68135184e079404792930b9a30b40358f73221a00ac0128105094e03c493e8c410ec61d340188c3d208e441c6148c3107c60c6c33590bb187212c461d92970b7e0bc4617861124ed4a5e33186670c1a1b6434d527d896e30e485dc5df1b413dce012802b020a03cc94a80f1098630f22b6c135184e17346168025005604146218f7301e64a540788c3d097e130425e8c39188230ec29f856c8f2f17fc93b8c2e8adb42ec3cb856c9ee7310c09a8c2703ca1734616806b011e4a4c93e8fd1209e41349468c390b863dcc221528d8066147c2898c41187e15e41dc8c3ca4fb1adc2df8c43026a309c0f285cd185a04e409b929300621a6c2d09277185e3adc7e8c137026a12ec25c8c411fa230e293bc3bd0585173692785cc8bcb0a0491e45dd8bba179434d45cd827204dc01882770d6e173434d52658062064c3068f4a8bc3114c93f4337866e198a2edc5db0bc1453e264860d21691dae25784b9096a30f461c8c3b01361e921eec6cd185207741b880f301aa30c4082807702fa04746198c3524ee0f8c1ee876b20d209ec93e507d895e0bec82747bf860241f2348c0fd031201fa17cd14f08750a56806879a820b49fc14a8691187a4a540828c391d8630b4076845d08b230fc61b8f930a1a16fc2e885131882310c612921105f24a2a14ac691187a0a542568c41020a30e49328691187a0a542568c4103e615fc61442958f7e2e443488c3d252a4a3494b8ec3185a076406c907518563a2414a529980463e8a94bc691187a4a547618c2d011e032c61381f5184a4a2e8788c348f7f4a5c6148691187a4a543df928aa52f1a4461e9295251a3b0c61681d9155607bc5c88c27186a023c17b90e4a52b040493f528da4fe16fc0828c3903b203b494984491e5a100461d8c3701264a32949cec3185a4a4617b8c34a51f3e4c61b528d8082432a082c691187a041461281f1185207e4945c57d18814a26225903aa50f0a6c8ea41058d2230f49438c29095604142b5927ea50f1a4461e84ab1d8630b455581ef1722309c61a81011c214a161ba86e4a42312dc9088c388d2349fc3488c34a46f3eec3d15211897612cc621921118751a463488a80a423102433c46918d2230940f88c2901fa07d4613808f03f2310407680d909ee3b0c61682f700d60764335867717ae310c91b875c8eab19bc5eb469181da03643aa92110d22310a3aacec3185a0dd417b92870eaa30a407e8de50e964a12943c72d201a3b0c616837503b2451c37280ff250b30ac1468c308f7f3b0c61681d903f207cc6128c350f7e30a2940c0ff24fd1d560f881ef184a1d54613527f95562e423cbc7970f0148469088c3f20be06240f88c28a4234a149088c2903e207bc6128c27186a3b0c6198c2d052e)))) (q (q (ReplayFast.packedGroup 6 0x4f485c86fd0eca1d5461a4229822a2e4461580db042630a433b84c30d9208a414a826d18710a562e88f930cf217f420685bc84db1b241759281000a041413685bf0cc617f42cd8283184a05f472e90b7001a1da2141c1750a161454856426d85d64a0461a81df00dd08a69088c41004a4932109c119034f19dc0d0c4c309ed04f622d8455186e30e42e88f92826f100433c40c780ce02141148c2f18560244179803f205d00be1ff8442804f0784858402598522e440be8025186a031c0678073228e30b2012c027020a00941809106804f0014016801d005e026c61d84b1187217446da402598522e446188027094e04140788025185a30d409e83dd026d05962e98666826f0dc461483e31722009c06784a7020a15dc09b86bb0a7a14047b78c27215e08cc393872d204e1dbc0cd8c87074e30bc161860f10c60df4619413d986a0f8c5c8817d018e034491f8c2b0ba642fc0429256826f129c2698c3b096230e42f1850d0cce30fc2fd8a6c804f0c1c61680259bca30d2002c033000a30e40138c27027604f401284a7097212dc2588c43188230ec2a9847d0c1a1a6c36c84d2804b009c6138137184a4a4c08f8025005604141098c4105060a5462181a7099e03c40b28c3d208e448408a8c2918622e440be802882cb0a0c1098c41052a310c0d3826d000a30e409b8c252526047c0b28c2903ba15ac7b592871721059614182951886069c1098c4104da06846168005187204dc6128069252600940158aab231e494c5c88c3121ba0a9c3c18785201a1bfc2b6816521710a9e0028c3924a60a5462182131882133c0138c27006646ec21d8c3b07f6154c23a8497186d0a561418213188200940138c27052a30c48908c3d000a30e40d08c2d0b8609b409b8c25252601bc0ee8c29155611aa14ac0051872068461685c304263104141826d026e30949498025005601bc0ee8c2915561cdc5c8924b18790a0e0d08c2d000a30e409b8c2525260a54153828318850a5607781a1185a001461c8137184a047c0619295250230f4618843d06020bf40b78c43185e1cb42e18294854f06846168137184a4a4c08f8305186a30bc0f4837521f10a0e2e1928a83430a9c1818c2f01224a4c17f8c31250204dc6128069186a07a4827903d023e06846148f6b0f4647541418b9083432aac5c882a705fe0c1c62180db042631040138c27000a30e47cb923d034230f418c8f8e854f084c6208027184e04f409d8137184a4a4c08f803104da0a9c62185db034e09dc1b89065066f07a461a42a7854e0a1c5c880050bca30e2153c213188209b409b8c25004a00ac0828c3d0e6e130461480f103ba04545c8817d042631040138c27000a30e409b8c252526047c7b5877f0126113c61d8c370aa63e2a136c02500560414079929501e2130461e42139efe0a9c61880051872084c62185c304da04dc612811f05fa30bc61a837506e646d2136c137184a0cdc1364213854e30c409b8c2503d64a4c08f83011ee6084c0d3c027184e00cc0188091012630bc0d38c3a8bbf184463c45dd8b8601ba153d28104db04dc61281eb000a30e40138c27252600cc018806f0b86310c1368091012630bc61d8305034f132430882c3034e11f2136c137184a4a4c0f5811f042709b4832406f983e47442214027986a009c1098c30804f009c6218137184a023c0028c3925260094015810506023dcc15380f100de045c08d8b91185230f40be84ab17710a9e0138c43026e30940f1808f000a30e40349293094e13242618717187630f43c283ff0bc210ea109c21325023b0c6168137184a38440028c39026e3094012802b020a129c25580f1187a04548238b911bca30a2109d281004e310c7618c2d026e30940f1800518724a4c08f8033020a03bc1828c35185e0dd41d58213054e066c25b84b10a7a310461d847d0cb241ea013cec3185a04dc612802718624a0413685dc804f009c0028c391d8630b42e18137184a0bf44378c2e804f001461c8ec3185a170c09b8c25004e0cde1368336804f001461c84b91d8630b42e18137184a078c047806925261c5438b900d0f0a009a2eec005187212e409b8c2503c64a4c0478ec3185a170c27e4337800a30e409b8c25023e0094015810501e64a540788c3d098212f4620872918750a9e09b8c25011e078c08f929320c9001619b82a7026e30941368004887b04dc612802b020a046c61a90df06ea30b219bc033089200141b88137184a00c40778277185a09b61ba8c34800b04dc6129293023e001425384cb098a12fc6208c3b187a07ac049929520c9001693f826d1862001461e80330a0a112409b8c25023e041419b850d188207ac0b78fbb087a05f46149047182910f694085bf026e30949499197185a17742f1813b1886309c25d9194866f09b46189281006611242df85051f7e04dc949852920be10f47dd9197054f175c616426d800a30f40198449004a00ac082833702361e943df90e70c61001601984490b7e04dc94992950bbe31042868c3f15562e4431c843d20be1174618872d1f760a9c80686fb185a01fc002826c8c73177c620850d187e04dc21e8fbb20be117437d85cc8bbf4a5401984490b7e141409b8c252526047c0f584ad20ca023c7e58c27185a04ec2ee45cda50242e2153c02b020a0cdc17f90df0f4a1dac1538c3c8a47) (ReplayFast.packedGroup 6 0x1cc8238c2902fa3b0485b4073804a30e45558b91095a12bc6208c430bc601ca012c06f184a01c455584ab097212dc61e9047001b310c0128c40800b01c40798aab1722019c0378c25186a07a4006904f20da40f40028c2d06ea04e40098c56800b2aac5c89279010201bc6128c3503d22aac5c8806700e203cc006879d0dea035c61b8005020a40bc9378c29186609ec0638c2a81af2aac5c88041027900360408c3500de309403880d7000a02440498001001e30bc61d800d185608ac8e28c37027a1bd48148139247e30b209ec07101e62aac5c88005020a0a9c03e904706cd0036006806f184a30d47618c2d06ea1b943a68fbb18ad02060408f7e818f01c406e8db9238230e2040c07100de30941328c3501e6001408286bb1c220e3c613834f0352156c7fb406f80e203cc5558b9100ce001408280810236045c61e8c2900de1dec13580c724de06240b68c3f185a144c61a8c3903be0bdc22987c2818f089c6169291044e30b4063837100e2020409e86bb01e62aac5c8874b18560a243e3426b80e24904040413d844e30b40379029018e0dc43ad8c2f0102423c61586e51869031e082800502e901be04082f10dea01c404081171852046c61e80f315562e440638c3f0a26143c61c8c4109560784948806e818f11749354081810230e428f8c410a2630fc06385791879031e0408c390a3e31042898c3f00e204642bd8c28810330c41138c2d05d6020437a877b2052031c09e8337222a005c21f413d81021bd43bd80c71862089c61682eb155601c48148005187a0474255843b002e099c1b890bc818f020437a8c31044e30b41758aab1722114c22a8c3d187e0cdc28780c718810206002810502ea2aac5c88c31044e30b403880f301ae035400283710d7604f462085190a1e30fc22a83dd010230ac0208273045a3d9461b413d85d62aac5c88071096e01bc0f08c29208e494c1b9856d000e332c3a8406f80e203cc5558b9100ce01bc19b8c3d08a604f2113c005020a493c0ba413da1ba00041b940c7896e1dec03880f315562e4403384410886114c0089047018e1e72038cc35027a01c428d8c38827b04f461e826b15023b0c61682eb15562e449408005020a089c61b804108b20a9c86586f5001e40a413383710a4630d2113c071187210041138c2f013204f461e8071187201d4540810505fe11240788c35060a152a17fcc3515023b0c61682eb25022aac5c8806700e230e42628c3b09963104858875d027a30f42668c430cda0c6c1f08bd71c9230a2113c13d187a09ac0388c3915023b0c61682eb15562e4494080670122089c75b90c1209e16fc854879920d20a9c61b84011e5a368461d8c430c0219b480182ad0c760f2461a42a78082116492a413d827a01c461c851d05fe30ec04982a70b9a30d2153ca811d8630b4175928105fe30ec0498aab1722019c13587170f1a310c60e875d00e230e425f8541020a16fc7ca8449054e30dc1fc8c3f0082144c8178c2502fa11f461445cd84d62a047618c2d05d64a04002810509fa0dc4291c37524d9147661a851b83d207b492142ff80e230e479685bf186a01c461c826b15024a047618c2d05d643c4612851b081212fc2ea8273800a04140ba837f186509ae5408ec3185a0bac9408aab172209ac139827f85fe30d2139c4a700e230e403a81052506310c1398c41095a12cc61e8c3b207e3cb432584f684e701c413f426b80e230e428f9211188101c6291827300e2147461a407180e230f45558b9115024a047618c2d05d60cdc09e8c430dce113c61b826b0ea21dc48258c3b097a429421e85ff17410cde2e183368a4712c425b8c3b188201c461e84c115562e44291844f249213c2291c071187a2a047618c2d05d62aac5c89281112e0cde09e8c4284e72a047618c2d05d64a041398c4309721772139c071027a30f2038c43115023b0c61682eb15562e449408105249609cc22984ab1886148c6178099060a03c40388c25066e1eb42e645238a4630d22edc54d0355173603390dc8a473b0c6168227012212ac5558b9108a62a04175928100ce43742558aab1722114c5408ec3185a0bac28e82670ea240a437a91a7000e332a28ec1e9184a0dc4596447d85de419c1f0831b0cd6187c277847f08cd11ae1749250887b1244279437388a649521b3d26f18510c0e177904e84ff143461c4273987230b413f8c2b04e6310c925927e84ff0bac0369295094e491462184c9099e30ec620809307fe17848118005020a07ac6128aab172246ec3c18785201a1bfc1b9852284e70bac18484c91876133c62085e101264a542538367172200fc92c90cb018f0784614407384fe143461f845d099601cc03381051862147c28e8c2520be173437a906920660c0c1398c27012e031c0784303a52a0c0c1838c35185e310c0f4809120f905b60be925c818f10f42988005020a30c461980c720be0e040ba40c784f630ac37e8765000a30d40b68c250702447c06381df185105b637a8c3504f630ac37e8765206607a4063837102d9031e07980db018e09dc0429271185e411c3d58c28887b499c1eec03f06fb03cc040437386e205d217fcc2503d2436a153c45508b630e47ca8c3684db3cb430a42298b3616f209ec4d10c3a130c31e8c31250230cc1098c29034e04545c88285185a0a441148c3f0312)) (q (ReplayFast.packedGroup 6 0x1ac432886dc8fa30ad43e8811c821b45dc086833a9c3f0d5c1a481568e1b006c3864e158b4e472a708c56f1a1937ee2b785289bcb006c0aa912a9b733fe42fe44d787f6135a6d6c1fd0b0d35ee12e82e49ae32f045ff857d17f5357e255843a9ab714f423a4d55816a0b926a7c0c300fd35368d48d7a9a531a6c1db91e2952b44643a54a8d8c2a186c18291e2950f2a5454384e315192a5626f84e51529345635a8d148c9b193418c4d158a3a0ed2682c4830f3d33ee04b8d5e85f348cc00882f898cf02340498c6684c309848a24bc58122024c76c47478e8e48d42de44a389462f12666c11d09923602665c59b1ab531ee570917f1881315e15a82e09893164c1c34c47899246923f3c0990fcd251607f806705de12e4817493781b203b427b4935926a24dc4a24a7594ea3eaa621cd6313991e3e257878e835f15640d74c41807a03f40c1807c987f0244174904e8f57046c27b47a38f561e8a61ecba321d246ea61dc3931fd130e62648d3a986f1a947264c35873633f2619c147040a3fb2618c8c10a6a27a2617c1f7035930b604e8c7a9857285c5484c2984123fac2c1493f81f624fa4b4c91112d2051c5024c2782e204fa53ad16b2299254e296916f0a5524f60308a74926b24dc49a42498492094c01b4937927a254c1eb8936927f120c254893e984b243c4b3814714050c6e18d8920983f0f14768493d87920f1449e4c1d9e223b7c3368f149837345470a81771ae10b761408d1305b9306617b82f31d0d305e70b8e19178237ec70e8e3707f6013433d48ab91ce081c4554c1599f625e24a3c8a10412251a4cac1b51ea926464c889949823190c90f43b187920ec2607c573209106be09d81ae97e744647ec474d83b61d325ebc12d0e2d2efe0ee90ae977312bc87e4ba3896240725d0c48124e90d0e08d8342973712ac94445e38bc649ca012c11b00492e461cb8d28971703d48ed4b87807647b25a2c4c923652cb60bd91bc95c306d48dc460d839e1832318c1c30c612b063598bbe955f02348ec41b183ea06c2555c10f241903a622580e889bb048426e4a8180da3412538c4091b59288600f8ccc942312fc39e49fd82162f120c6c10b031926d602e8fe492c30b248f3443d897a10f22edc1f7025e072c2ed494f8aa63ed240ec3050c2234ba226c1ed0d9e2072144c28914e21154228844d18210a26144894f08b6115c60b494f9eb21174607428985123d6a46dd1231e49189e200842a861b0c34313867091a319bc4da858091871ab47ee48978aca1602437c61d21091f0e3648e1c8f7f1ad43d6ce59069e35522a2c18f0a890a261448f668f571eac5c3862d17151eae310862317091e8e5c48b8f0c3e2e32388cb9b17e51066046806701ea45021a1c4c30e210116110806b059a0114046874908321c0c37886e9224a0d0c12247a189b205d23cdc61b0c2a0c14333479980be10b2395c72b188e31223cbc35908151e36295812d0a4908ee15c823a8f073e842878d0c8eff38046ac817d17a50eae74383ab1d291dc61018fec8edb0da434986ca8e971d2c36f476ba2b626323b4c61d0cda1da23b1c763133d1da63e586e28ec714d445a475b808e107c4a780a2864f0c9c1fa475595fe106c594475182fa05fc5d1456b895615aa3a6c183237d19368f7864c8e970fcc1f8918f0db901d603a91668e6f017c416842c8e5702746238d4d059a3582010c021006205622d2c15502a61692394c05f20111c964b08909028e27f238dc64319fd1c5e8f781748dcf0f141eb8ac08db312f423a468b82461c6a33dc37309563ffa325c2a52251191e099868a8c7b0e840b0463b825e06aa31cc0571d5918c609781ef0355183608585e580ae02e21cac3951fd117868e782171c3d1776877869a8b9b190c18c456d8c360b8c2648d3e8a9700d415d82c1060a12622a0c2b505c5148e0aa8e3c8a3b190c36e451b8c8e40c223ed1c700ba0e421d7c29f075d10fe12884d487bb25940a38a0086cf12f424a8478866f026c2639090863725e40a38a10860735e468e817917f50bfe8c28e2885e307bc8f9428994e2116460c427fa4263baa139c1ef042909ae08d8f9e844f44146a7416d869a054c720413d8c3e19ba09cc71d0299047615a861a820b11bc30d40d786d20dbc098805703aa0562063c4ad03da1e72040c15b1cad01ce09791c280e3040c181406f9186236c1e783d711a10096180867b0675003624a8ea9004639fa002c4370cce132430d40039efe30cc00182eb052e30c2001c06f00e203cc5558b91000a009461c8003208e12b40398c41185a143413f4003800a2aac0638071023a003461d8c29004a30e40378c251722041461680030dea40cc8148f2d0b7e498c3d1400d80de309455584b509660032001cc29020a30b40378c2515562e440be80c700e204740408005004a30e4079807d01ae000c61b8f950b7e48dc8cb4105a4ce01bc6128aab172205f40638c3100e203cc85b86fd0eca041461787ab186904160408005004a30e42eb8084818f0014067806f184a01c40798aab1722046c08b8c3d185201cc0be8c2d228e30d2040c00506e2020461680c7095a31040128c39019e01bc612807101e62aac5c890150a1a417a063c06f184a01c45558b91187a411c08d8c290f4230c2040c371019e01bc612807101e62aac5c8923f1856) (q (ReplayFast.packedGroup 6 0x23e2757c93706863dbc31f48f391ee23cc47d8623118d2f6e654861a97ab2f545ed845b1d5d2f5622e845717a9234e2728b64918f234c463920711f5436e74c84531d3900160028616a1830c1415d50bf8c2e186404d870ca17b418c1b750bb884e236a782d1f11e093af6249910297bb3af45ee50b981ea03f463a4ebd9d62116475e50b79c9e323c1658e86a16300cc0118158a15f41141b750ad81b603ac10a4e6f884639ba848c4bf0f552c5601e803b00051df63be8b1491b7236c848913717f53e5e2778288873f0e7c5628d0d07e2045c7cb50ab8d2e104a58fc9671792243a58acb15163d429615289b8a147137c59e50978f5644c41fb5091a21e112c5fa508f86d20dac02e821ca0db0c04331502380be1e6401981589fe73f04898425d9fe60974710d02306dd2f26272897a8e871d0c58d49959c422f223d3c3e30f4e355a1d8c3b1132a421a832c5ed0d3f1a7c3604307860e1b726fdc5010d6637ea82fc34b209533de04c809519ee0b8282ec41b15713386670832123fa03c2825c69309f10c96192867ea09345a43625047853e367a81fc445207314ec2924c3790f233f2527ca5314b630dc52750319fae2a7257ecb57164e324457e48ff91fe05621eec3dd121940be3498fec9ee715d47b94fcb865a1cca5c1c3951605272e11e873385be0b94042873292a32e0c18889ca929b08244a848e3929a081c47145d9981e1762276c59909d916965e585a492c303d44b040c9819603222b5c0fd0ad5303e3598c0e96230e545884c67811e319a2b6c1d102b50e662b6861684ff0e6413f4295899a0a52687c1291a1d1e3e177878e8d4703ac351467b88a619ea345c1870d1503260648fca9fd7040c93043d983d20f627add1191eb5093e1278fea929b253410488a4a04b28841c5502380be411216ec05700a20b7414e4e2984a21f740b0834b1c524114059901d85ca40741714e299c52355480ec31d0585405621986e0a017106c47e50098866365a549c41b1525400e27b84a49ff3095c02f836e8e530d24804872904ae38f235ec6bd228535de6bb8fb8855f1edc5ca819d055e03c24cdc53f18f5263e4c7899a95372a6c5288b4f1362457c56548c99fd6095c12588c89fdb1a641a685249fd70da41b781551dd523266f28eeb06d521b643688c8889b12ec22647e786961f9a3ebc7d705bd3fa63b28018954f09e45534fe59cb605627ecc5051fb1193e3278cfe9ebf096426a425b869e3d7a126c25b049a00da27ac0db01de13d2324c4230c913f762cd8f4a9fb31aec8c54a75840e229a3ebc7d705c113b62ce8a7489d713b427580f09fa30ee425248ff9fae396a45cc8a511fe027c45c4a2d868e28b47eb8f4a847308e430c431f8ab60c7c8514fc981b203742bb4fab80ae0b924a0c207128119766bc817d17f5196e32e865b01e13e3e1cb86b89f130bb406346499dbe09822d2c39d1a0e0d247e4824b04ae19242d28f608c93191c3244a478a06291a7b0c3491f920e746bbc257077a341c615c12f02b12bbe8bc8aee951f080c3fd4a7b87ae2712521c6551601289e32a8a8f14820e545908abf144e25641eb8fde944f19541ca8b21151e29041eb86a71c9a35da50bc3290e662c6232acff5072a438c52146538ca6195407846e7942e289c50b86e714f5285e61583c5142e290a619d0c505810e3e640838e972f20dc7b0850f1865175620585d48e571cac0c08b969b5736ac36e4f7f863a0cac0784f738ae603c261ec53f187938de71b8f73090612046574f739e32121c6594e37996a3cac2428f1a9c2747bc7fb4baf975e384a437d0ab0e2518f633186e2872b0e5431e911910de39fa3f3c02106d918f631e85fb0c7a2c042f88e368037006c3f34cfb803633ea54ac01b1529098600d8260936b006c4da4249803609223a5c01b0e950c9600d8324866f006c19b46478036191a523c01b148d169600d85a48bbb006c2ee432780360c9a28dc01b0a35193600d864c9edf006c81f4f6580363d927b3c01b2389260600d89809bd3006c6f44f5b803644f27acc01b231d32a600d8ca89e5f006c8bd424f8036093a775c01b21dd3b7e00d905c8d0b006c3424ed980364442761c01b22393b0600d90e69d6f006c84b432180360c82603c01b180d3ab600d8f8881e3006c0784037803600da6bbc55b1611255632182b512a9267e3598d770abd25563a786da8c7b0e5457f8ab9133e39fc4aa8ab9040e23bc10b863d13d2056c0a387f119fa0e6c51c499f95fe39fc2ae8aef09c623bc104869c8c7b0d241018e030c7a267a619c3490d563cba34ec5850d3a19ba60fc55913d52bde1a491e91a19217e2d3918290bb1c346c04395872a21663598d768ca30c4476345458d26147227ccc790db90e563288e7f072a2a2447784f913d22bdc2ae8c3312a913e600d885f23210e5673f865108fe2bdc5448af9072a27a427c855d12a913e642c885d1a1a17cc2b08afb0a8a203c7a1804d048213e21cacab90ca22a2457b855d12aa063c9148c1f02820e5451c4ea98ac2365273fd143160138a605a82e29c2b47e433846519c5217ec328474f8e9e38548d54e5da04a0b8271bd15115f538a63288b0122a21ecc57d465195de194457b8afd15f2118c80586b18c3a0c62328caef0ca21ac457f486f80361aac1d1874a8d6321bc7ed46518bfa) (ReplayFast.packedGroup 6 0xccc2eb836b02b204bc84782590496439401c88c507220ef42f9825702b204cc0198239126b1ab43c648c582b204cc09785590066085c29d86ad17260ef411c852f1f323f2483a88db116f1b9c38888f28baf0d24775854b0bad0cce3be85fb066516ce3738f1286671df4217816504b213bc01c877d04ae02fc12590e5047a1ab446283331dd600dc1b58b93025e396c2c483bd126a1b9c2d98dd907ce22dc65645b395762adc82e85b2926b096412b80bf047a0a4c27788db1e5a16c471b8b24847311246d08f2d01de08e2199c2570066056449a829309de0cca49ac03904ae00cc0ac8d07017e096412590e505260b8627782171cae01bc4808f3b19820b8445c48c5842e07ec8478a210a1e144c34b834906ca3bac0ba897501b211cc83a86950dce31844ab89471c5d22de0db89468efb059412b853b0efa29b401c82170526089c146827d116d1df684786990d261a5c1a48eeb0efa3fb21c8c16504b2095c12585fd07223bac5c943918a060e442fe48bfa25a185245bca7d1a9a2312459c0eb01b20cea458c1fb07791f8634a84150b6a264234ac695126a2e62294ca7511c905961b783691f7204c434c8693069605942fd904500a240e4294832322e22a0a0b2ce2106de4114028802300723ee41b4834b0d2e1a4c34c8131042e059406d80d901ba0aec0ba87e10ab213bc4598449116201bc45f48b189de22c2459c03904523ee410b88b300de17cc45b48b3844e17cc29d47e1a226185c29d85f30ccd059611482170fc215642778165116601bc45b85f310f603bc22488bf973223ca45bc4ef144e14ec53689011ea122ce27782270a7617cc43d80ef089222c646d86e70e2121ee19d920a82cb05940ba47e182ca05d4889853b0fc203bc3f1c33b10f51f862bb80f10a5e45dc191844882cb03ac07682bb0676185c0b2829c8f4b3834718866d1c551df62048a8c8c371acc32b89aa8baf1a5c23e8eea8b4b0aec00245718b4e42fc117866688fb11b430d4447949e27145a1439f916222cc45b8a7b117d0e7683a8fa300a20dba01cc39d00720a4c01c836f20c647aa1c8c0330d6e40fa19ac1d11a0d00e65f7828d00710cce577830311dd035e4e380d714d10b863aa841b09ca0c0c47e4295883626a201cc39d00723d341b740d796fe2a9c5bd4039873a00e435680d7238e0d1c2b840d7807217ec14a8559073a035c1708b311c41035e12880d716310b861ce803905c20a541cf8f610fc21ab46819097158a42b433383f106660a3475b9099042a0dbc1b487e71ffa1a6434b9171094a3e7429742e18be600e601c834708fa0e448e3839d17e101d604a809b01aa038c8014039873a00e41fb87a9052900e619a80750efa01d401c8a3f073a1114223836f06d60d343424039813202545e582e10071111e51f8075073a0c8c02e83650496172c52343238bae0a7203aca3f052a0e7484885a506460dbc1b5908b069a01d425284090d090c8e14a8a3f2122169422383228b4b007404a809b179600e425287e314cd0c8e7968323065235242d2825904ae299c25289370f491696796839d06d22b3c03a8fd0888f28fc22387ab073a0c8c1948d49166a169414a8a3f0d6e0e7434c869700ea478c25285d10ab23e7251fd2030fc228fc6dc869918092b3e1ce8e6f0bf928fe35b839d159e092c12b8b9f147e0daa5cfc6b70c8e14ec3c64acf8d6e0e741b48a3f8d322e7a14ac39d19ea0a522b8d08f159d0a5614a85711d5a0e741b790450046340c82d4a37947e19d451f84e3146d15c62b88ead873a2cc614683f08ae30e7414a920306de4114011801d06d21a5c34c87e71f7217cc1f8832306660ca415d839f0d5a340c078800508ee157c2b8852f03f6155a294c53b208a008c8b58449217a14a214acb31051a0a5475687e124060e741b4869700ea16f42fe4ead852a2cc43f09203073a0a342fe83691d5a30163498b9f869a40e214acb3124060e745cf83230b4a1adc19484ef051a17b42e5829506d2290c34c91e30a7629b430b86bd1cda234c7b88edd1ed218045b04b9fa40613bc1ce85ed084e43a2598d20316621df63be82590bf91df61ce8369053a0d2c3be4b318fc2480c277839d16620dbc1b58b9f04ae109c5218eeb088a236a598c7e1166201741b2824b0c8e14ec6024b318d6e0e741b4829d0d32175c1fb853b16613bde7e083f68efb1df413b4d039f822b1203acff900e92f767368a831e592f565ea8bdc9a03010433d4cf5a38e0e4423e834717e3087435d8ace97df0e741f84be997e22fa422d845d1ded2fa65f7845717d12fc67828bf092e725cc019847a98c73d4422c8f3c980b1adc7e2878c97332e64601cc05089e11647a24b999e76300c2298f3697271684523469597322e4c2278c6300061a540db8cf4948f33a4523803690df3cb46d08df08d2b34042278d028b3b1a5434b868f0b3a13b41b6886f0f1942f60768712a04300cc2164c7f89da16f2629d21b21792ede6cd9021176d1d46629875118fd2bce58e84e315e543c62ae8426981323dc27188ec980b30142258c08a1b7436c5e950ef82f235d2874c8db1485439e46d83948efb42b41f747438efa1d0a480c4df09ca240247cc8fb1bda23e20c0ce9f03023562872c427085a100c24c80330b4e186c18282bb02b2341a86fd27b219603d465a50dd8caa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11e40d785e701de03745cc887b047a19a63dc880c8823100c2088087072200e48248c4b09de08bc3d18f491ea63d042258af28723021c2d38615072217cc20187e30cd220bc149876c905f13bc01c82890fc1204649a836e8cd30e4427785f308061f8c239840f007200cc36385e7035e2e643f045e7873a03647e48efc8723100c3f180870bfa100c2d3822f89de00e42f68a270d6e179c143853b0511021e05f855d017e021c2ea8391119200b404c801d0056368c0c9855b1b5219a4824822f0be622544488867102221046b2882e8cd3026407084cd208619042244391817e021c2ea8035081a0e4441d85fb006a31e450f80392092312c01a8c790802008c26685f7144e1ef479c8ecb088a420c3348edb01760c0479d8cbd1dde120c16489ac9077190445f82511f950e4604380bf0722174421b4391881a175426683908fc7096411445d581361024464457195522e0453585d51391152e2d3839f8a9611f2043c0870aba02fa043c0870bf60e7a117c8c9045e0384334439f810e17e421380870be60e7c2b880be8b67036c06e86668ae310dc2d9836906d6092c12b81530ae22f7c3f188c88ae310dc386860f01c215c22d9c6990d2e104c5ef88c8810f14ec043902f02c1021e05f853b0b66021a332c5a7117d16ce01c86770bee29b42138a270512227c1ce836f06d2036c06c81530d321a4c8f181751075021e01c80bf0a760e7c53684ef0b6622a4149839d06de0da406a80db010e19940a986990d2e0d2c46482bb17b6104a454c03902ca22768248c4a873f0e7c05f809b119200d42ef8a1f0fba09445a285a583aa0b8a1cfc88b017e026c46485a519d60da412c84030072227435b853b073e19dc44fca2705260a221cfc4c90cce10dc0758473073e41ec293489d88061f8a2d2c6930b4a3fb241dc83b108b19dc277483b80720a247e78c5305320a1c1498a7d1a9a32244c345a58b4a1a4c05f809b1192103c01984c920720ccc2f98667086e03ac239907a8b4b1a4c05f809b1192103c01980350992222c297855b02ea11e40759039066617cc2d2482796ce36245b1480d96162c3c5888a3b22b62aea3f1c6ad165d1f8657d8aff17062ae48ad8a388fb730347a084591ea51f3e91182de8f7b17845a947b9a19a16c42c58b568f63433457e47a5954628a41e483cf14311e365a4818f12cd06be3738991035e263a388c4e51e21111e2d787551ac6111a34ad0490f462e24572860714dd19562f08f4320e22e122f0c41b1655175613c8b7c8a4b139457945118b16111e2238b5c88631d0c78a439f944205d2191c655157e29041e78b2085c3144c46d42dd8a1214442ea41af8b1616bc6488a93148a0f1456141659ea2302c2298f46817f00e410b80bf01aa2f2c1ce81651c8a368c07180df042e15dc0d787111afa209c41d8844835f1ee43ed87bd14f61f3a0b2cda3012a025c72b806f18c21ec205fc039209202fc0b086930692059436582e082cb02fc3ee8251208a015c0b083490efa23140b28e2909de09747108039042e14ec2f981af1172236c2188f2d05ba0c24191806f120238ac33a88aa86471c4471b8991131e162c5518c9f165106be289843709de236c3d240bf817e0d246bb40bf82ca02fc0d7836b0d2600e4365904905c106be3c68039209206bc2fd82e194da3c4c77885e0835f00e48248217035e089c03782e10bf217cc191825702b23f5c3568e5a86470da482286990d260d34011852485c322f446c88cd21b2247a0d7c0210072423c389869306ca3fb406c87e2817f0594191836f06d60a4c12b834d047a0ccc29d85f90072085c05f81af0ab20e7c05b908b01b2199408781751cae01bc17090cd12150e7e1998217073e395c0ba89370d290e7e10b806f073e318445788a9113e09e444e4695866614ec2898175231a22cc2f986950f4b1d0c3738f148d2b085c34a87e1082a16d4170c8e30f4a035a05fc53b0bf20ccc01c8427017e203417088b8901b13bc01c821703f6144c0ba8695231a1b9c2f98c610e86251c718432386461e36028829320890c8e0b2832304ae14ec2fc81590d5a3f942f98fd6864700e4199853b0bf21e3445c802105821ab41b48e21208a1a640118057101a22dc463852f0772424419148c784d63e7c14e80db188922e610b86e70e22231c47b88f50c4223ea45bc5f312ad2036199853b042e13bc4a0880d00de24047388cc11d9e3cec45c82cb05292036277894111b639b43888e37132223ac2f9898f1652203459347e381d622cc191887a8f1b008401c908f0e260d9407580d90fc509b610388dc82cb00e410b816502c209443ee86990d261a5c1a683490efa23148228e2104ba008c02b82e305ca0ac4195826d0f1a089c45b8a430be623ca45bc217044e01bc3498699116e1496292916b239122de2f98eaf14da135a3c6c7130f1a03b449b84490be629b45fe8a2689af318c605426d8072085c29d84d704da17cc4d58957116d26ae7cf83b90a5d255e2528f2d11b509b629d84ef1282236c2f9867904d92506373871111dd135e18480390a261c4c49b8941094a184414088db0dce39847858e951e1a135c78a49418e2624dc289829f042e236c51b8ab91eea250460b48c584a217c47e5477d873a3f3c08982e4872311143cd416582ca17ec3be43338bf614ea0b2c16504ae) (ReplayFast.packedGroup 6 0x289a0e8c06f189614dc6f68f79144907267bc8a3482cb00b41d08a6d005a0e840e4803901ae05941c881d1073a0a94100c3450d4e0f9c36983e50412082c10091cd05de1f643ea910d06f6343c768439d9fc223621c8ca3315da1a9c726855b15b90a967f08922848b15740b241d194663f844664165854a035c01c80c9005a0e8451381d10392312c5368285053614ec1228f471d5605942e186771ead091648e839d1711072601683a1054a29b435f40d781ae091412880c9065a0d241728e3d03920ef2122c0d704a238f4064832d05ca015c22340d781ae0ed412240d7805a0e8453683af005a0e8401c853b0722187406b43af854a1afa1c8c245005a0a44152834911622f2c71e852302a61c341c84245805a0e8401c829705220a6c10b90491c7a0d244588a6d0a760ef4615805704890abe1de82af0c750e4630a8c9d1e5a149a157c0eb057a0eea152c5f1019105b647482a5133103261d7802d074200e40b6904901922bac5c78a770f46181a064c039005a0e840b69049055e032412c83af0722104401c82af005a0e840b690491896128a1c8d049189611141c842af82da412401683a1075e0abc5c48b8d172a0a7c89442af82da00e4824802d07420ebc3d1840f0692133415783cf077629bc14f848a899b00b40b680390742128e1d784459ac61a52207c03902da412401683a115d20ebc572859115da0d241ecc3bb053e2b9a1d7c5ed019105b60648259007200b41d087e3052e0f640b6840f15d629dc5c78c4b15620d141d789cf24420a7c77243af875e0a7c6388e8f200d0ebe1a28ee482db00e41ec802d052e0e842078c4b02da2ad45768a79068a41bc4e883af244105b601c802d07420f6420780c90bda1f8c12c829709ae312c2cd8323088a128c6bd816d1aaa3a3c05784291be21e6c20280ed099e05d40ea84cc894741bc621444589ae312c2228d7b1d1e37c42d984a289fb2a849008a58888b41bc4e684451251135e6258d6315c913368ac8e4087b300b41d083d916ca103e83280c887b303242f6802d07421a7c5b4802d074203242f683d90d3e13342078eb5005a0e8406485ed07b21a7c266876b1399103e311840e899b00e401683a1019217b434f8ad2888f0d2461583bc888b456c466898d0863080c7014411956a2bb49008a78881f29bc4ce89cc87b30d246a9439d95ca25dc5478a6e8723412455a8aed14f245547ba4335840624a2191cf2d1ca61852157cae9079e29ca152c75117a20b345d74245921e2f443a88baf059a26344948999151e2742064c02d074217f4016829b005a0e8401c829705220a1415285bf048a157410b8e3d20460d2429d8a6d0ab2032445883bd1816360c716812f035605f449b84d721b9032610b902311620e9c29d8a6d06460ef4615812f0bb606ac02b81d9126e2fa45ea8bb705d62e9c1ba83d9019213f41f18e4b095a391a122ca6d0a760d6c2ae82170f4a3aac77a8e2d1ce6302c1758221007e44543a49029008a1bc437a8cc3048a31048fb82c51a4605f47fe87131b050a9601683a109de29b429d842714861b14113c8d30f7a3d720e8cf2d047200d433241af95520a944e440bf94da2c7a043c391152d00b60168349017e2f2c46488b102c20ed42d38087035e185464e84090666149a0d7c02d017e0d240b083b5179623242d381af0a06383a0d7c02d1f7209645e58349017e092c12b88c902c20ed42d38a470bf9035e5698b690c0e2962043c0bf0aba02fc01680870bf63ee412c84270be616cc5e588c9069205841da85a707760abc5a284cd12e9021e05f802d069229b429d88b11f7209645e588c90526021c33b855d066a109c1138bfd11f1021e2fe85d10b9215742028f97148500b605f80d7119200e42ae8da9013200740158087217e412444285f901c60354278842901c2026c01685fb0be606bc19d844904ee1f840e8839d18050e465638a4b135a457c59d40d7817e157406b88c50072021c1c885f70bf6289c2f890490ae21784407883f17090e460118033006a126433290bf08e20aec8b880db09e219fa14acb61214a2a82117c8271b6e351a0e8cf411e6e3b2c79c8eef1d4a18042e1895115c5035e05f855d017e021c11785d50802111401c8391082217e406b81af03a209443be85f909de156c14a8b11161a2bc4587909d16090a563ed8b4d16aa188c5a841d1807202fc1178401010e17542228391082217e406b82510efa06bc2ad843109de1f6c2888447104d035e05f8087045e1754222839101ae00e404384110bf21db411e87b11535035e05f8087045e1754200844500720e4420885f909de1b1c286840b067a06bc3f081d1047a0a3427781af0f72307406b41d186de074414a871101ad0a5614a8f3b1e7e15f471242959526106c14a90c7164d0e462068614845f0e4404380bf045e10442fc90f10722021c11784110bf213bc20780390bce0da42d1823d05260a2433445e78d3242aa2d1c0bf010e0e4411784110d8e17e427780390066156c0d787e117320a4c3da85e6882300e48248c4b0f4614ec5368f56845f17cc2d1822f0bda109a207c0bf072210440b08693081e156c4b9441189de10442f985f90806103c01c880d0dce1f844088b988dcf00e4373828910230a4c408480d882217e41c8803509de17cc05f8403081e00e401986c70ab6)) (q (ReplayFast.packedGroup 6 0x324043802d087e13546a58f5f0d7a103c213853b14da0a547694087848a104c064808704a205843ee834b20961692043c4130192021c2fc85fb1f421aac1ca84ef21e2054c1a384d504fa0a4c170838a82a7021c2fc84130bf643c40648fa109de0e540a9829302aa0d9446d85d91309055604385f908260914878855b227203247d0803906d60d3470981551c1623220aac5e70a1a34320a9c0870bf2104c12285fb21e2156c89c80c91f420dbc1b4815502a61a6434b834b06c60e4406a8fa2810f021c26a823d0d7a30ec12280c9068e1ad46248f5f202a103c536853b1da60ebc0d74087848a1af401c8259010e0e5212cc5f70d7a0db4122c0c9048a00b4105c20b09a909162e684130192091421f825102c21a5c6d488c904f21ccc8f78f7e848b03242098245072a109c277825902a60554157824b06ca0a4c42f8db511b50abe21a841304b2054c01c855b01923e842988245072a055435983690d321a5c5468411217e18741578335121a39f459444358d7a03242098245044d09660648413048a1acc1b5836f0d321a5c2ad8a8d0c3611d469d8409052613bc8734227884e0e542778a6d0a76089a122c259048a1f8a218c27d005a0d1c847838a882703244cf802d0416267c06484d50059103e3de8b0084bb09742fe43af8caa0e521cfc05106c50e4635980370826143436f43638d6605b414e86df0ae641b436e4087810e0d8a1b6cb6116b60a548948b6486c72b7c5be8aa914d6457c4e441af835e2df2157c2af15a10cd675a866f060f268c4d442af89c22b0a152d04105650a16282903084ef0a945b2424f93722cac04f8966827f04fc28786de82db0c1c13b40eb8d1e46aa064c24f0192075407582911b09032612780c901d60a441c9806f0d660a5c0b68fab11fd05b6127829107260e848c985bd0a761672075c0c9052e0a441c9806f07421af407585f7072a1acc0b684270f7a14ec53683b51cee3be44dc8323058e3b4a0b6c0eb072601bc35985f7049e2f5c35e80c907420d8c0a0829b052e0a4401c91f50fce42c42d58a9d0a020abc19183af121e1cac29d8c88810f021c4198c910b1a2e12075c24f01920e4c03786b302da1c4c096819101d603b431e416d874217f41c9806f0d66093c1b1829102da055421a853b18fd05b635e80c90742093c1b1814105360a5c148839300de00e48fa87e709de14ec53682171bf605b41578335050a0e7c2728c231b3605f42c343359242240c45e4285963a256421889a4849f0324148839300de38f41278285143e417c1b64285872601bc12785f701920e8419a82850a7637ea142c39300de0a4471e86bd07420a6c2fb83950f7a1acc1918ac1084e19ac142829708f20db429d8a6d1fda349c6098eb11cee3be47698bc51b0e28540248067044203fc235812107f23fa219ac6b307220cd41a69030866b064436f43239f0a1b72159c8ad066a3f7a127c3930522093c1b6806f1c7a032414b834b20964882127c2911c7a03241c9806f07421af401c836d069a1c5c127829b056614ec5368bac85670a4472485fd0d2e1a4c34c90391f2616f2127c8d9117a2334474915f123d032614b839300de093c67692210566103c191836301910c8e127829705220b9420780ab072601bc1b686970646190c30a8ebd0cfd0c8e1d083230bf9103e14b8291049e0b941c9806f088a18e46798445081e0e842fe4445888a0e4c42c806e888b0a44127836d0d2e0a5c172839300de0e8419185fd06e7190c33f91b10c290c8e148836d069a1a5c191424f86e6156c1c9824f06e601bc1d0840f182217f2207d1930fc50a9620782a486471a4c34c8322849f0a4471e839300de0db42a28693049d0dce1428291072601bc1b98bcb069238f42af852302a61c3411d80c8854b41bc15283e686470e4c1d087e3064640e21b9c39300de0dcc28e824f8742093c2fe440f888a103a1cfc979156224841cf8aea888b082419a441193ba1b72127c7e30b360c8c12783632011093e2cd82910fc60e4c03783a106da0d2c1a6824e881f0f9c7018993078a26321d7c999132622f4494877113850e7e3b88b78873b185c30c85a708e90e4628c86de86f706b40fb86de86e70e4c359806e866b23641e288cc854b0cd445e427988e2195c30a42719202302201fc03f06e5093e12786b30c2e185415d903901de4602127cfd322ca1acc32c86570576401c8c09038848b166c913824f06d2100c20286931519082e13e834709b10806386839f006d074635a8271070d072613281658b16171a06bc3fb1a01032642f8de480df03242fb802d0742035c0379049019205940e48201053e287c8aa41c982ca00e401683a101ae412462580c90392074450f829f1fc23dd446641d182ca00e401683a101ae41246258fe1005a0e8403790490392247c45e8279119907260b28039005a0e8406b904918960e720b2c039005a0e8406b806f209203245748a3315da2a140b28999208e287a0b2cc4b14664364542406f805a0e8401c80d7113a00b41d080d702ca03240378a1f053e00e40e4820103a20e747ba88cd0a6a289a100cab51eea29e20e8c39d1fc2080446641c994662bb46cf8a8482cb00b41d0803901ae05942998a2682cb37b47bc8ccf119d01be01683a10072035c1228165189601bc29b8ded039207441e28a4d0d0e) (ReplayFast.packedGroup 6 0x3804101850583c2077475084eb8a1e3562101c4fd1d3212e408d8e8b05de04545e98067021e323c01d808d0232380407980d901aa324c84f879d20d21c0c3ae90b318821dfc27582031a16142c28a81711c9e08b47b283651ef513f608d8e8b05de04545e9810f191e00ec04681191c0203cc27e850d0a263a843bf84bb03c242ca27ec4011f2a046c74582ef022a2f4c0878c8f0076023408c8e011d3e062427e851f1ab2141425a8e9b09223e2c126853d1b7e13bc44685e90dc2342a282c1dd01e642ca27ec1191c023a7c2bd8ea089f32f4c74e90db08b23e4c74b44eb9c022f4c3bf81830e26342a270c207114510fe21f88aa888b111429444d98cde2bfa26bcedf09b11106367858486a308f4900430f8dbe1b742b0861d0b0a0f8c33942cfa0ee08f476b40059aa60ad434b8004854335fc302426f8b76109a126c5532395074638384b3012603dc376910d041a08fc150830f059d01be03785f7244e0e5c01086bd03a101be2fc9227072e08447ee85f704de0934037426f872e1aec1a8826f070d01be35e853b14da01ba193d03b08823c842e18e96850339ac77682cd197508461cb83f1050241620d7c327042203c20acc9cb1e8504162cd8b37056a08a40d7810502b1135610b8cfc899b0e6c35c44a38d823fd43508b1688fb276c4f041678242059a238cb1500fd11b6797817488d71a6c116813b1ecd113603680930962413a223c2eb22c1080e08182cd224a080c18a4445840a229a21fc20512990afe1da82be886b2fe45ff853f1775098e115802104c50abe30f8e1484bf166c15a825f055d10c607c8c3e884b17e41ca442383e63432122c3951622091457a4413803e4082208cceb08e90ebe06d9060808b0bac022434386863f6a1d0c1e921950e7e261866680df0dcc0374045808a45821c1ce99096e3a821b4c3dd12d2405c392425787ba25a43118724841f108c21280370b6e3d2a0e8c39f065209542fc8d5103a217b42778373142e09bc1d0820f015e156c29d825706d237a41c18260874317e45368c250a76056c699439f9aa202cc12a83291aaa17e40e885ed142e09bc5368c25208a14ec1cf859b0c92332a17fc6bb05fd0dae1a9836a873f1e8c21b8d3487332e348aa848b171109362a58037049a109411443938846109476f43918b4e067c3868249015e15021c7c2eb19450e2e49481471179063e0c78a0a85ff0d4c8c4417382e607cc17f427f869e09fa1bdc259101d0dce29290a316390dbe1a78d5286db139480b4239869e08e21b5c505184d0da635d82572226140c01b436388362b0a1a6c05508590cd62368036864b426c5c342e198ae0a342a042b38b660682157c2511eb50a9615a854104a202cc7ad4279806606aa13bc7690cdd054e0a9901c84eb1acc54a425d8b16188c2e34259a01623ba122c5ad0489095e0198fd884a3169c23e424b85f61132122c41b170508ee32791ef01e1054e02b8152847309bc11d42279cb61d1a107c20f07dd082e35d91631c35074635a874a835f0ad41cc4161a43a41aa0acd22500b615020aac6b319162a720a9c7cf0bca036c161413f871e0ef2075d1af1be20aec0778d3a81930ad40758954817f196432b80f080df13bc798402d823613c2010c0210be6008435b802d07260d1c13a8386805b01bc01086bd0be217b401685ed0be202fc5b2402d8aba089a010c02d0aba0324010813f172e1ab41d084311f7104fe01080c90d5a0d245e583a11f72092c68382570c8e1a6c2fc806f1f422bdc1ca82930e5214c42ec87130a5e158446d84d10b01008609f802101921ab41d08430827f054c010c0c90d5a0e842fc813f004210fc1a3815504ae09f4812815882ab1354010c0c9074204fc85885f920460e5435685fb004208f41288257052623fc7f282390b123f6c30e88db09a219bc2d88b50804303241d0813f216217e4811839500421ccc18c8299068619e446d402181920e8409f80210d5a17ec2fc8155073e23fa0aac0c9074204fc01086ad02da42c42fc9023072a17ec11c815500a20a7436f826b11b5055606483a1215d04fe06483a100723e8410b85310bf20e5435685fb02aa08f4149813f1a1a143c2868dab1cae036c7cf88db082a24342da88e31a8104fe0aa8257049603241d087dd1f421ab42fd85f9005a152c2ac90e506f601d434285d70a0a04fa0aacebb01930554016855d019201bc0d7802d02c203241488d06835f00b40648e3d02c315643db812f23de06aa064c02d0aba03240a9806f07261aec21841558726082a0a9c4d500dd03260168153019205541288161143e0cb42ac86930d2e0d2c27c837305c9055601680c902a605541a381d123de2b040d78a2d0bee03220d7c64321ae13ac1924155819200e42e686bd1542296456982951ee903260a9825d035e1af4064823d02a9032626a80c8817f02fc1ca41af9ebe03220aacb531e862d6a0a9c03902a609441c986bd09fa2b4a0a9c29100721af456980390d7a0e4c0a989b90a761acc0d782b3041229b410b81551bfe0b1c70441af8a3a0c8a0aac2a515a5054e1c980c98d7a00e413b8ad2810f14d45e4402d882603240438fb904ae092c1a48161179623240a9802d04c2169c1da415388260324043834902c22f2c464885f0769021e0648087005a0d1c26a81530d5e09f41c34153848a))) (q (q (ReplayFast.packedGroup 6 0x34a4743403f83321a5c34986990496046474e80dd01b6035474a82ab191e044c70081111d6e2f4c74582ed04063a7c16e81e503d236fc6ac851f1d32050c5c586f50ef6357c8dd83f91d360934235847f007d050e0c381fb1a160d3c0a142dd97a600ec046824b01e6432a101ce9501aa037406d81131c023adc74582ed0556323c0888bd30076023412580f30a1e0e846ac41139d2a066412580f303be080c5e981131d160bb42368e9f0a1a143c74c8d5905f205dc685802102623dea101c11904063a72155c1191d3a04240858bd31c02080e10182638afe3a7a101c50d08623a620ccc1191d3a080c74f8199191e042c193419987da2f4c1018e9f05ba046474e82631d2e0aac0c0819906f90aae1318e970a0a035406e82dd01b611dc7008eb71d160fb45e982031d3e092c08c8e9d1716434c37a86ff058a0b3416487870f2a393c74382ab1a5e3a8c2ff861117423a6a131c50501aa037416e80db08ee380475b8e8b07da2f4c125843304c6434a219c50501aa037416e80db08ee380475b83ed17a6080c74f81191d3a06040c38d0b025a148428f8519086626d401f8e988a0b0b7408c8e9d09063a6c24391e11d2d11de1018e9f08db04642bf8e9c87db080c74f811907da3a72192c51f1ab1080e1928e9908da323c23b82031d2e07fe03681191d3a12ac2438e95022238040898e8b011a3fac38081fe840711dc19282031d3111de1928e9905ba11dc29886c2807f3a2c727803f2136313a23bcbd3023210c474e446d82323a7416e83251d3204245e9810b1c0210c6287856b1ab10c9628682dd82323a7406e8ea10af23a7c17482dd1d310ba606c80db01ba046474e8ea10afa38046038c8f02222f4c01d81171d16092c2188e9b064a138c1748ea305de1f0474e84871d2e3a2c131c2c5059a0b247278e8700c2098a192c4311d36036406d80dd02323a742be8e01180e323c046811117a6019c08b8e8b095a092c19282c5059a0b247278e87103a34bc75185ff05de19b43c78c8d0ad23ae43c9432581b2036c06e81191d3a15f47008c07191e04445e9824b064a1e7a218c1191d3a15f470081171d16036406d80dd180e323c0888bd3095a092c1ff84311a0a0ddc382443182323a74241824b01b60b1416682c91c9e3a1c69785ff08ce13e43c542e9822e3a2c0888bd3011a01b408c8e9d095a092c07980dd01b2035423f84870a0a222c74b8e87080634ec17484770bfe10c43ab9055215241a484f8cef007e079c6ac80611b7e04d4236443185920ba403682a91ec6087c7278f6709f210c40f381eb1b7e04d46ac450588fe121c62384031d2d098e2dd8262807f2f4c01f8e4e89f341a45c343ef8a263a7a125c1191d3a092c74f845d17a60fb608883278afe3802125c3ed02323a7406e824b0ba2143427c83271d41092e1f681191d3a03742828ea10a223a5c7c985bf0a2635641258e8b022e0c52125c0691d423a8c08c8e9d01e60c243368517191e042c70083ef1d2a3704556824a8a2f046474e8ea30cda3a8403480f3011a092c74a45118a0a3a8408c8e9d08b20c9c5e945058a1a0fb608c8e9d21b63a642258e970407044c745806d02323a7425581111c020424647808d04061444380432782220c562be8e00840701540ff847f090639ec74d41ff989e0a4c7274119821e04546478bd3040641ac10181ff1d4604545e981191c02043c647811b1d16134407980dd01b61bd437b87870e060c9c1f684fd062a342c2828ea10a2e04dc74b86770ba219e4796866307f23a6c2ff84850966119a28bcbd300ce02341c185108a0b2f4c01d85050fda017c33b84ef08fe313c0528e4f058a0b242dd851584c63a1a282c4fd0a1a3a7a27ec45b08aa3a5c26cc1371d310fb60f081dd0a0a3a846ac8e9f08aa0df628f8e98864f07fc75184d10cee136218ac6fb0e821bdc38186f500ce06ec1f686ed041a258472782c506163a1c40e8581004e3a6a101c11517a6019c0878c8f0076023408c8e0102363a2c0c4877f1d3e144c2878383040614541be4203822a2f4c08c8e0103123a7c3bf81831a16144c09687ed00423dea0ffc11517a6043c647803b023203cc10183151d3e0c9c75084fd0fda07fc03f84b98a1e1dfa0ffc4fd1d3212e41938ea102363a2c177811517a6019c0878c8f011a046470080f30dea07fc3ce81db1b7d13f618a8e9f064e14347504327862a3a7c101811b1d160bbc30e811517a6019c0878c8f0076023408c8e0101e612ec0f08c93209a41a419387ed2166045408c85130efd0c9e5e98b8b0efe144c1938e98862b080c74b811b1d160bbc08a8bd300ce043c647803b011a046470080f308b61a4437a83151d4212ec0f0879c862b03cc08d8115021e323c08c8e0104063a5c5e9803b08b61a4437d874103123a2c0ff8dbf036e076c10683e31d2907fe37a811b1d1604545e98067021e323c04681191c021444079811b022a043c64781191c02080c74b81ff0dee1c0c06e80d5097212d474c8e9b0812328423f8bb31e5a3efc68585170b96396c4da41ff8dfa1d9437b870320d23a2c1778bd300ce393c1f68c4f224a0b346858485036606dc18a8e9b1b7e07fc0978c9301ce12ec750420382363a2c08a8bd300ce043c647803b011a046470084fd1d3212e41018e9f08aa1a4428ac6f50a233fac74a42038232) (ReplayFast.packedGroup 6 0x35c700803f001608540f88d5902f2342c10b80390ad9002e00580e91d3901460058e9d01ae380401f8051014203a629d85fb01bf157427740a1842a0ccc49b405180163a7402892311a15014674f800b1d3a446c74b80d71c0200fc0bd8d591f4e15740288ebd1d35014674f8051191e121429b842f1655014606b8e0103a6035c700803f042a3f3c0508bd28017035c700800b00a2037c5e983ad20f21ea4194821681bf014406b8e01007e0854028800b0143035c70081f11ab2085c0bc83f105b6342a028c00b01ae011e0e98e008017011c74b800b1ab2028406f80ed02862f4c0c081791a16017c02884010f323efc22485090b32177472d8f7a80a3011c74b814301ae380405081ef1b7e3a540f98ea100a2037c07480ed191e03ec2688e9921b6044c74d8403216a17fc5408e870c223a8c6e086cf1605050e023812b9d2e045e01f807a8227120c61e40a1808e3a5c0058d5901ae380401f807b17a605e46858a1b01ae38040058d59007e011c74b807b17a605e46858f4d0429002e06b8e0103e200fc00581750e26007c68580a10a263a7c0c38fa317a5028664780d71c0207c400587131a16010c0fd8dbf037201440ba802b01d2007c07d84d1007e3a6403680a11d36235c7d190da8143035c70081f10e26342c02181fb1b7e06e40ba811f0066007c0188e9503ca331c74382fd1d860282005cc8f008e3a5c028800b022606cc685804301f60234268803f00f62f4c03381871d3e144c285850f1d32436c750838311ae3a6c04d8403022e3a5426b81ed183201843ce90b72031045e0d98c8f1a16010c35d82fd218a3a543e381ed0141044e06b8e0103e24382005c2ff01ae38040f880471d2e323c01f805f00f6045c08980970132026c6df8e871d36002c0d98157068e1e82005cbd3007603ec268903500161c14751904d026e3a6486d91ba822f2f4c01d805f09a21014203840308023c1c74d8e9921b648647e3411380be135a084c12d1ef501460238e97007e01ec028405381f642540514051808e3a5c14e85bb00c22f4c0288021191e035c700803f0e6e342c0bc8d5903e2014c23f8483021210aa029c03b24aa1bdc38180fb21da028a028c4d1007e01ec86d893d0539011e64780fb007e121c023844b08b23a645e982931f460a6472780231d160b3462786790e123a8c3b282ef24d1011e6478487008e014c0898051022e026c74d83fd083d045e1848bd300ce121c07d808d01ae380407482a70dee1bfc83487030f2a2fac27481b321c2076474a907d0ce101460298bd3191e1de4028411380a62f4c7458c8f09f2121c382878b0f221e7c6278bb9058a0b247278ea31d0e08ac40e8305057a3a6c2ff927480a7323c085802300a6393c24382991d16313c382870b209a1e545dc8ea30cf22e6c74c410b807e3e8a074c4af095a3a8c7ac8ea081af00fc06b8bd301d235640bb90931a1503ce243875a81d3035c5e9810b026a044c74e80e91d3e06140798d0a81d300fc03d8e970a260a4c14c8e991f9e393c7458c8f059a03a2089c0d717a60a4c9188fcf0532393c6858c8f1d1606ec089410b81ae2f4c08581168233007c7d141179a1600fc6df81b520ea3f3c7278c8f05323a2c089c3a91d29042e06b8bd3025a03ce010815c81af07f403b81890efe3a7c289807703fa062474f84b907063a640c18d0b0efe04b407e80211ef63a5c3f680410eb240ea050c08d0576177c1628ea301420bec82840518dfe2e1a01fc03f1d4201447008119014b15f474e4051807e3a840cc80dd01b2036c6038117191e3a2c0858d0b02261cd402882c50592035c7438dbf03ce08dc15d81b902463952028c1130e0a036406d80dd180e323c0888bd30076014408c8e9d01e604ac68280a51d2e3a6c23f8d3a8227042c68580d901b603746038c8f02222f4c01f824b20d22e2c0bc81871ab23a7c28982e91d31042e028803f1d4218c46df81e701b2036c06e8c07191e02340888bd30076045c74581191d3a00fc75084ad0496437c06ac2ed1d29014629e814300a236fc06a8c8f036e06e47008d0b0222045c085805d0539042e0cc853d028601446df80d5191e06e468581311a61035601f81990d3214f402885590aae36fc0a181b301aa042c70081b51a1604c402b91f502be0d941a48eeb069611cc0a9405182323a7401f8ea100a2044c64740518332050c0d9813b01b206a41db8e8701223a5460c803f1d4207b40ff8bd3022238040dd8d0b00a2387a0ffc1191d3a00fc75084ad049600ec93d414382323a7401f8ea1049603cc0a18c8f011a07fc7008111022e2f4c7458067007615e41748e9f1d32080c2898d5904c647946df80d701423a547c4870084c713e439a4203807e0ba474c8ea102323a742bc8e9f03d6144c6ac41ff82323a7401f817f8afa3a820a1c1191d3a00fc750811382160c52084c4031d35035e0cc86970d261a6406d82c50592044a01fc1191d3a00fc74b80d702122f4c8cc86f50ef640cc3c38b9b1d32143428f8e9f1ab2357474a8dbf2412342c2bf8e010c6214f42a984651d35042608c8e9d022204247008e990a1a098a06bc0d7022238040848e990a1a147c74f817f1ab1042601f8e97021207fc64740d7807e3a5c08c8e9d17a6050c06b8e988287143428f8180807f046474e803f095e12ac26c8ea28227)) (q (ReplayFast.packedGroup 6 0x3d40038d0b03721a2c0d48e9683a3074474c81db9d3e002c01f8fa300aa48bc74b41d19d3e3cb42f98a6c839f00fc24a8eda832b03f4081813997a6045e14c8e8a81f73a6c079ce9f014215e474e40a1807e3af203dd0f500fd014e07a8e80802b03ec74580f317a601ec00a8061000e342c02981211ab2002c2dd80a1177a0b14164851481f70a3400ac0f3002a2f4c0058660802b03ac5e980071a16014c0908d59024636fc0fa801500f63a7407d8043013a002c01f90b71d8201f437a86f70ef61c0c81a8e9b032a13146af8e9880a7001c685804300163a7403d81171d3e04e40e780f317a6014402984e315fd073e22881a91d3104e674e80fb000e342c021800b1d36120c7ea41179d3a03ec0038d0b0086002c0798bd3022e3a6c5f29034822f031c03d40f3822e01ee74e800b1d2e2ed45e9807b0896115c74c81db1d3d01ee74e8e970016001c6858beb0e0a1c7407d8faf002a03ca029ce9d01f6001c6858043001601ec74f80531d2e115c5f580f30e0a005409c405380f63a7c74e8053080217c42bc916b1d41014e74e807b1d3e014c2bc8ea080a719ac74f8e990956001c685804308a2014c24191e11d3501ee3358e9d000e342c021803f039e076c74c81d100f63a5a0e8c4ab03a1076e07d80071a16010c2868ea102621c9c3818beb01463a5c23f805521850746243844b00a5073e74e80071a16010c0058bd3176a3a5c0e780510906031c74d41cf9d3a002c5e98bb51d2e03ec86d81a90a1a3a6c7509035036f1c1481e8131800e342c00585130261065601f81a921b619f421e40eb97a6393c0058b331d15031e0d480c71d3a12440af40c7818e045c5e940c781f606dc74c84ab000e342c021800b190a01fc81686f50dee1dec381843b002a073c6ac850f1d42031c6df81e7037234e40518bbd032a14f423f82c5074e39e48b28427187203aa063ce99036e03ec00580071a16010c03f86f5039e35640fa850f1d4201b4046809b007e074426480f105ce031c74a41d19d32002c0038d0b008603ec03f86f500da02347518e9505f6031a0e7c00b190a3eec0038d0b0387482474a41b789a200fc03d90da8353125c796803f1db6109c74e85eb0d7a17a41b9419b800e342c0dc81230dea449c0cb81e51d2906662ae8c80830f07740038d0b024201a40dd80430126002c01f87390e4e40f47dd8703201e1cfc5d9814b08fe121474b805508523fc41fc8ea103a21bba0c0c7391ab105ee0038c411a15057e25e803f09e105560038d0b036a048c0058e9f02aa3ebc5e9815f1d2d058e01f84bd000e342c39a873102c63a2c76083aa82c7076c00581331d29057e2018055074905560038d0b0afe3a740a180fd0af61a2c7508e970a3e3e2c74c853d08aa1d320a1c1db000e342c0918d5902862f4c07e84dd0d161cd474b819702a714f47c54143800e356468581230016446c74b8faf1efa1c62099c10321f504c68de8d58825f11fc241842900b6323a020c0410d21044e2f68a6681cb12fc2798f950bd2189a050ce9d17a611741f790da80bf3a8c1778e8a80a32e2c07a8752806319ac33e86771d163a8c1779036800f002c01f80071d2e00c48498bd300be38040288e9d23321bd43bd903317363a642898d591aba36fc0e1827280a30144018805f1c02001c74b803f21262f4c02081131d32028437a877b207646ec25380e51d35028600580a0822712fc19984f680a3017c700803f2126001c74b81130fda014474e867d0f523b6a02fc03f2126017c0038e97025e04c408987ed00a23a742f790b1077104c6005812f026200e413688a08263056c097c03f21262f4c0038e97001606cc0978e9d03aa2ed4647412fa4622f4c07e81d5000e3a5c9188bd3008206cc005803f191e042c051870520d22e2c3f6855d1db5042e01f847f090a364c1d78f6f1d35017e29d803080a3001c74b803f02261fb47c88e9c806310bc5368e9e800f001c0188427001614ec2fa84ef04e23a72018c12f00be4522003c12f00623a64005803f1d3e042c5e984550262054c7dd80511d3a12ac2bf81011c02001c3c286ff171615e46478ea1039e48e40f980390431001e23f812f00623a6402f800b007e46ec21d8e9b07f2001c7478ca90f3201fc647859f0dee050c3818dbf014635740d9821d1ab10146005849f0922323c0288e9a826300c474c800b007e365c2018e9b00a2323c3068e010af63a842bf8ff11d39042e02f810a825f00c474c800b026604b40978fd3082635646df81e305fe357481e8fbb0e7e04c474f84ed0a4e055429585610d5a374c518815317a6418c700857f1d3a127c64781b701ee211c10641538df6002c22a8c8517163a7424f8c8e8263104c29d86ad0b6e396a018c05f14ce1004214847f02a636fc0af81630062047c098812d1ab205ec2cc8ce882f7078c200800b1e5a11248b58e5310de3a6c07784a71d42357429f8727204e1e240cd8469074e0b0c3f24163804248d20afc05f080243520abc7e511e9054e02f8a67012e04bc6f484010852157402f8a6700421d1a0a1c12f038633c401c8746822700fc22c909317a5035e727800b17a619f474582cd02c102865c5807f191e03fc0b18e8a80a311541ff84b11ffe2e2a005c03f01ae38040288bd300163a7c0c0818703e2342c781821b1fce29b2005c05117a6) (q (ReplayFast.packedGroup 6 0x144c74c87ed00f502865e98e970016017e74f845b11dd016606a811680a3033417380171d36009474b83fd000e342c025800909660784049800b02421ce477987270f1201445e98187191e017c745804700b1017e027821f002e3a6c1458e4f04463a1c16b90a1057a11fc2ff846680b300fc17781a11d4501467dd86fb02f5011e33e867700bd00960038d0b004a356439c8fbb0df6011c6208bd2808f00946ac8047002e3a6c01f8187191e127c5ec84ef09e20cb4261805e808f00240128d59000e342c09080171d3612cc0f0809300163dac01480fd0271009600b8e9b001212cc0f08093000e342c005911b17a600f407e80251b7e07d48598097007e0b9c07884c31d460bec74a40418af60022012cbd3000e342c00b8e9b1336002600b8e9b000e342c75080471d3e002425884b51d323a8c012804117a600f434886f52066147c0c040419d42005c74d800909623a642548e9d22363a5c28f80071a16005c74d800b1ab2048402840259d3e00fc27e8bd3253219e2004c0471d3e0024751802509fa01645e9402580123a8c74a81df008e3a7c75080171d36024c0038d0b007e01645e9803d01fa1a4402086f70df60bb460c87030e823a2c00d802503ee323c2bf8dbf05ae3a740da868b17b23a5a02cce9500b202dc05082ed022d02de750806d1d3201a419240a19d42002475184cf1d2a077c00b8e9b0126001c685803f213e1c543ce87030eca1cec0128c8f012a013c05081b3036a02dc6df82c503ee03c41808fc31d1502860ef80171d36024c3ce873b001604cc08b402583be001c685800b037602843768133041a0b1474583e10049002674a81df008e3a7c00b8e9b0126001c68582fb00123a5c05d8c8f008603dc05080bd0082446c5e9404180ce010205ec0071a1602ec64780f71d2a0bec0ef80471d3e3a8400b8e9b012602f45e9806708aa413c74c84dd064902f6004812a8177002474b80471d3e02ec05e8fcf17a502f602d803f08ba115474e8e99093e039205dce9505f6077c0238e9f002e3a6c04980071a163f3c5e98067007a03f4020d0010d21002674a82fb03be011c74f80171d36024c0038d0b001601045e980bb0012014602884851a4902ee00b8e9b0126011c74f8e9503be0bec0208bd3000e342c7e78c8f01ee1214907909e80b3040c08b404180ce116c07e90010081011e750850d008e0164050805121b5016675080171d36143474c84b100da024c0038d0b007e130427884f708fe016433e86771d163a8c08182ef213e1c0c5d984a1191d011e0238ea08143001c68581bb002901660ee84ea808f143474c80171d36001c685850f237602ec6ac4017802e323c0238e01000e342c0dd80a10029005e24d8016806718447c2401782be3a740238e0100663a5c00b80071a160164286850f1d323564255844b207602ee7de873880b3011c700815f02fe3a72023c047191e016425e84950e79016674e80331d2e002c05d86f5233201645e940bb80663a5c00b877b20662e6c74c850d02623a8202cc04700a33f3c6474047802e001c685804700a200540d981b905e236fa028c4bd066644c2023c09d011a005c0038d0b001600fc5e980f5008e06e46df8051098a1024286851319f63a846ac82e7024207ac7b584bb0cf23a8a028cbd300663a5c00b80071a16002c74c87ed08e21bd43bd90332076033c1c1816909d5011e5e980f5000e342c0198e970096002c00a80470fda042c0284047802a001c68580331d2e012c00b8a110a1a11fc75081b7014500ce00b8e8f018e323a00bc01701e63a8200bc0fb191e126c26380071a16005c6df812301f6323c74f800b007e00cc74b8047017a02ec6d381b300462f4c7d7868b08ea1c64061853d1f99011e0038d0b00663a5c02584c7002e36fc091808f01f6323c74f800b007e0b140238023009e016423a916d17a6393c29e85ff00ce116c3a68e01066e0b9c1588e8704460aa43ab90690dd646641fd8e9d039e3a62023c0331d2e03ec647803f017206cc02380071a163a7c00b8dbf0246002c7d7871d0afe3a740a981f9028500ce07d8e8f191d005e07d8c8f007e058c750855303ee005c0d980e7035a007c019813b016e354c4a7401782aa3a7474f80fb191e058c75084c70aa634fc74b8457000e342c02581f7007e026c078800b032235640908faf0e321c8c839877b0ef2373474c852d248e11fc20f8017033230bc0e28326833317fc17383a7056e0ab4743419182c63a842a98135036241640c8416382aa3a742bc8e9e82ab153c01f80fb191e05547508e9f236207142bd8e0082ab125404d855303ee09341b380330046169c7fb80bb1b0202fc83d40fb800e342c005803f01f638040dd80f3002a3a8425e81551b7e154c0fb8f6f02c635640908d2508fe134c359895282c7154c25e8199036211e415b84d30e9e13d20aac0fb1c0203cc75080071a1606ec00a8e9f028607e40a9871d02a9054e39f816281f73a7c0038d0b001607445e980f503523a6422a8b8b01f636fc0dc868b033600540a98e9681f707445e9800b1d3e06a474c845517161bec3ba86f50ef6118407d8ea10aa607947c58e970f5e454429c41e588c203ec7508553035207cc2638015036609a48db8fb6835311840e880fb1d4200fc5e98e9f035236fc92381f30136134c05f83188353) (ReplayFast.packedGroup 6 0x3d4049809119ce21da074c55b110e03a443540f99a4221a207ac2b5077d03ce047809110a222641d9883c81e329c423d40eb992a337c2e18cd081cf0fa443a8ff681c30384073888281d3023c0498dee81cf21ac049808f0a8e37bc2b086ad0dbe221a070c8830f920384010827f103220a43f8855b0fd10386010883901c2156c44087df1182021c40b40e39a862062070c5fb107a0084440881e8137188c3f940998132026c07080e31799011e010804681cb3d6c13c83be81af063c4ef40d581360cd2067c67d09dd03361c985b904c1031e7718f0d07c63862062c56f063e4682061d08d1c3502f606d90a6817701ac8ee400b9196002c49c40b78846474a053c4e111bd02960f084bb00e10286560823a8107468c03fc5f915f101461e7848d07ce0c4c028407b80722302036c5a90471017e0a38e3280b317e473f405595f217e458085ed0945014619f8607108e39d41bc84bb03c23a22025c55b07390126121831105a60d840dd8e02808f0d6442f40419a3a1b24699403f884e3082018c2d506b9009605f885c8037282c4b887f114c900666168cf8802f0d3c09f40158ca643aa005c14713a9002639b85f90a75001e00a8bd30036005c74d8093000e342c005803f00123a5c00c8ea10966009422d84591d3e3a7428984bf1ab213dc09081eb008e19f47b580ff1d15009600588ee8033002474b801517a6006c005850d00bd00260038d0b002a2f4c01e801b0016006474e8101004a006474e801517a63a7c22e80090036100400b8e9b001604bc4764009802a2f4c00c8e9d0202005c00d81371d4610040038d0b007a0024700800b007e11fc0188e9f08ba01fc37f879517723a2c2bc8ea103e6132c8b58ec10c7e055a018c01517a63a7408080071a1600f400d800b004b143475084390261006600d803f1db600fc00d8019191e12fc23f893d09ee005406b4019893e3b6a00ac019001238040038d0b007e3f3c64780150372117c6df40198036006419986f88033006c00c8f9500aa044a00cc0091c02009400c8fa71ab1006674f8e97001238041498e4f003201446474019800e342c0908069002e3a6c1fe804b00123804049804100321ba43b287270061010600b8e9b07fa12140038d0b009601242108121001238040058241029e1c6402087208093001c68580091c021ddc3b980418eca40cc018cb2d1d4200c437940259d2e005c74d800b1f9e323c242855d11f9006e74c801b004a010407481da808300945e980410fda12740048e01003600945e980410fda074c64781b309de19f413780ea8083001c685803d002e3a6c74c800b0105009600d80091c0206cc00a81d3191d006e0048e01003607c401f82148037010401280071a16356409080171d363a641ff84b100da0024700809300f61c9c3c487031746119c29e85ff00363a8429f8dbf009206cc0e28c8f0086028c07c80a70dd23a2c162821f054643fc7434049801238040f781ab003e3e9200dce99002e3a6c1ff84b11ab2009402c844300f61c9c3c484670b222e8c29e872d0ede1c0c81380091c0200fc0f9804900363a1c05080a51d2a02dc6df81ab1e3a30ba05bc3e10c3a321c35485c68143002470081f3007e006c74380071a1604840d980a11b7e415c74a40a18366002470080071a16025c0e28f59191e3a2c02180f90145012674c80171d360ffc2588d59004a0164221807b0e4e1e24233859117461cb43b78041000e342c090806d01263a8c31785c10c5a0a4c72780490dd2089405091171b7d02960048e0103e600fc10c40a180da005c74d8093000e342c09083ff00921ba40048e0103e61e245d1853d007e3a540f480a10432001c6858049201e1c0c0048e01001606cc0e2814b191e08fc05340a187c20f6c1d3811921e501ee6ac80071a16002c0e14059800e342c00587811f76070a020cd591d32005c74d80071a16002c5e9803d008201ec8dd40418082001c6858bd3007a00946ac8121002e3a6c74c83ff096201b40048e010126002c86d82131d46016475081eb09b63bcc393872f043e1e243c28467088617fc3f2862f1ed603fc07a8e8b191e0b5c87f4059807e12747f84041800e342c5e98d59002e3a6c74c84b10016028474b4025800e342c6ac80171d363a64258800b004a3a740208e97090a323c02c8bd301431fb4025903b00f71e043c28fbb0dfe353c0b4405980123804028c04f1f6101066ac80251d3a11fc74c80091c020144647804101ea001c6858121002e3a6c2588093001600fc2778ff11d4207ac0238f6a80a335640128e9d001238040e98aaa804b11fc00b8e9b0012380401f84830902323c74b805b13fa43240c681b31b7e0094080804181a62f4a012c1e3000e342c0908e990012380400b8e9b004a1c9c81e9027089a065c173853f1d4207cc60384cf1d460bbc17a8e8b05ae3a1a012c1e3000e342c0058168801300240528041004a3a5c00480171d36001c6858051191e12145d987050e0640f402c81311d31014601280511d3201ec7e787ec80a3010402880171d36002425981e1012600fc28981311ab23eec034910d01fa38145e9407b80a200240f080171d3606541bb844c80b3014400b8e9b001212cc0f0809300da065484f404180823a7a028c0c5000e342c0128e970096005c74d800b00a2356402c8bd30142))))) (q (q (q (ReplayFast.packedGroup 6 0xf2c0b3808f011a02740498e911ada13fc1c08611010a3c042df802e81270b14387809308fe022c4228d6a813b02740eb8d3d1b7a0e04436408f813e023c2898d3c813f3a446b682310702064a047c70f011e024e3d3809183ea04d4141408f8e1e164c1db8984811b3a346b38dcf01170e040fd4073800207840dd8c4100860f3483480670976029420c82fb07c9015e2bd8f3118821bd48939033037619840f08043079a0b142b081fd00e60c2c703805707c901ce000857b1e62310437a903301ee010c0f090b3096e3c9439c85131af1015e17b83cb078e0bcc17d800702ce1cc47648f3509fe08c46bc8de122e2183c1db908c809f2d048248b49074617cc5a191a3135e0ca40ac404b8772045494c4037896612dc6cc8f2d1b2100d60d681ab003e0392019c5ed16b500464fb8931013e260a000c0010d8a28bc000c0e11096346c000400f9cb2153441b40018fd20004441400d8aba0322000c0e10002008440c8829001e212c0468091100a362c16888710bee21f2000c00d069e1abc000800f076a00cc309839b01861b2a000c093011a03a40e6808f012600d4025800d069e1abc2ad800103ae157472484108003015c006834f0d5e33ac2ad800f076a00cc15c808b006e013c058852d0db20e6c0088001011e2eec6ee867b1bc1015e025800d033e0daa025c00d0ab6012c1cd808f012602346ef8cb3033a01ca025c00f001a0ed401982b9069e1abc2ad808b011e023467586131cb600dc02b839b18be18c410580c318ea32e42bd8cb6806700341cd834f0782023404881cd192d0036019800d0736023c049808d196607346ef40358736377a019c00d015a023c049808d006600d44218821079e012a01ac0ad001a00cc0478093011a00d441883c50097378c0e68cbe806b02b4019808f01220eca019c08f106a214c8408824801b003c0108033001a1fe444087f6806720d44408814801b00d400685610bf600cc41e831120821eea01ac00f015a214c409808d012217ec168889880673d3c35280e2801b00340e6800d006600d40468091193202fc02580b4817f0f3c1eb8834816b20941e488208097023404880ca806b02b40e6884310a602340488c99078a032c4184033801a003c01980e70aaa1ab46194033801a073400780ad006600d402585fb001a02346628cdf19b6030427284e30cda32ac17e88b30ebe156442b404b806a184c00780330b26003404684bd017e012c2f788731e5a03aa025c00f126e13bc02584f6806b003c00680350bf624dc32f8613006602d48998f6d1c1d02d632f861309ea1ab469440358bf602d401a8613001e00340769171116608dc32f8e0e81db003c056808d01da15f4078865f01e619b40e38c7281e7023406086ad18ee3eb48f140f1811a07bc079866d18e503b60468ca719821b3c06088530622204a05ac1cd001900d600681cd001a02340078033006a071c6414035806602342bd803519b9012e06d91330ebd00d604686c919750036007800d0066003c006804b057e0b0407780352169012e00680ad001e023c0468613009631b46fc80bf1bea17ec0868dd50cda03ca025c00d001e164c025808f011a02d405f8c5501da15ec63540ed811e02343648c5e817f12f424a810f09e102d6047808d016a17bc0e988731e5a316463785c318c902d625e91308097023c046804b18d202d40e98db0816b023c2bd8df30d923782025c00d0c26003c056804b0bf603ca025c4e30096390c42988490aca44cc426404b9002204c8998565101100360478091155e372c05f800d009602d46e4404b892a12f402540b5955e023c04880b481c717cc439400d811e0244557800f001a02d46e440bf811e02446e58aaf011e02440e98da50afa372433b9214816b15f40e98da4815b34347ed80e3001e02d40768aaf226a1aac010808b1c2247bc07880ad0c560d647da40ad817e011c056847481e30244047839b1b8903b635583230c223f6a071c0b5226a1aac686855303ee3db42ae841081970e6c64b40b5801e02d43558021011e024c0488fdb0196371c6f1832321821c3c28e822b03a604346dd8daf1ba20f8c3fe8815048617e442740cb801e073405ac6ab012602340488c9b18ce0c8c6868fdb0aa21c3c546400f816a15742ad800f01c603b4065913881db003c2ad80e301e2032c23d847901da29c2065c08b18ae0ad48cd8aaf0992032a078c08f011a02445d584d3056a316a071c00f011a038c001855b0126024464d82b5197e03ec0788e4918fa221c07f8cd701f21f2207fc093011a1b3c66c84c30afa334a078c00f011a024c6338091193632fc0ce82b50ab6022c2bb80f119ae0c8444381c7194a31f41f18565109903ee6338093011a02446868fdb0c3a071c63e80f90f9a1f147c087d281f3024c0468177030a31442878cd481c7003c07181cb18cd03c604680930122326c672857719b2335c36780f9113103a61cd8cb281c7156c00780e301da131c078808b056a33341c88aae81c7022c23c8c57056a2abc065c19d1efd03064288899079220f2007c00f016b0084047809101c620e2007c0e9039a02d416280c1001e0004065808f0126024407a855b2272371c16c82d701f636ec2f58dd10b5a21cc12387450ec20c5c8948d2110c903ee0e6855b01ea023c049809101f622242a4889281f7) (ReplayFast.packedGroup 6 0x25aa02cc1151f3d015608a81a680a30f24167400581ca2bec032800523fe39fa002c00501d616fc0718aff0e86016414f848b00aa01440028a3d22b62af202cc06501d600142df874315fe39fc2fc8af91e863b14338405580a200140718aff00b22af44fa8a8b069e03ac00285bf0e8639fc35780510d4a0e6c02a81c9070d016607580050b7e038c3a18aff06e2014435285910c0a1b4436982f303da01540b290cd202e19c403586e5201a02fa028c0eb00aa03ac0028b1b00ca39fc2fd82af15fd001600280eb00b22be4032880f00a215741224051804227c404888ee800b038c57f8e7f000a230c01c853100fe01442ad855d13d6023c44b4051807239fc4618531125601ec1028eb31cce307c4f3400581c62bfc31186a50da6020c071806501d616fc002805107922a22028c0511cfd00160028d5323360c0419e80308107038c57f86230d4a019401089e122b61b4c4e9836f08f901fe07180e715fe188c3528065058a3d0c80b86d30da209040f681650ce201ac17b80a5017e0004806826680cb016457c80eb010601948d189a680cb2be404d87ff010601fc73f80290bf62bfc07486230ce2358c186831301820f4c806809280531a942c580650c0e208c1e78dfd07ce123409386370c6a05dc014409b95f2468c041c07f004203ac4f8897f1cfe17ec76a8afe80ff03ac73f80ed007201fc4f883a30bf6026c57f407f81da39fc064807f15fe020c3ff80eb134e029631186a50da619bc36881ed02ca19c417b80a48107020c73f40ed932e016457c802123462782075c4251cfd03a62c586230d4a171425b910a81cf016457c40e58be639fa071c5fb1cfd00068ad80008067192c01940af8fe2243a055c395120e14d435e8b53015617ec5a840ab8d663fba04ac09512c6242c10286bd16c2230c29885ad072a02ac6a08b5e81571af42fd8b60812b025401080c30d7a2d844b1820702b6422410b8c34812b00844ff8a552112208a012c0f5056a0254171825318ae0cac04b8024812b025405580af01ea00960cf819d004900362ad800c8143193c0508ac123de0cc40558e5d19c103863498d5281a3162c2c88b7c819f14cc5a440cb888219ba04fc607108e12ec1e7833f07ca0f9c73a83790206078404f40c98746201a061c08700a301442f98acc817f041c256809280a3021c05f8ad500a21ad405d8ad1157221842988fee817f02fc55c40c18d4a188c2c58f43088e171a05fc0bb15a2188c05d8c5d15a1014602880bf159a0304565858b157216bc2ae836280a302ec0288ad081830f0c2fc8ad2817f17cc8248ad2817717ec043c6bd15a5014646f8ab9010e252201ac051006a2b4c01086b314060b1405d8b61076a2a841a09077218e090c5a985f716022d94272830e817700d4359851d16ca2b4c1889041121d01464b3805116c200d456989670d6614743288b6480a300d456982070ca22d941f583190f6618745ad848b058e014201ac0bb0b9a02ec1628b61006a2a840108a03110a193406c80db1582397c42c81af0f1900d63598d9521ee21641da86a30aea06ac787803481772d9418c8b01016b187462e40518bee3d0c5a9400180020142058c001128901c60008070815b000480f40a58002401204fc0011d1100a60008028813b0004374409380021c52048c95b028e0d7c843833d1aa62a42047d13b13dd02369028b5a811727a420d89f2811307dc68640858d9a01ce2fd803680cf17e450340578bf2244a027c0370bf22dba01bcb47006e24143018026806f00dc01089f9135e17cc8d18b42806f00dc56485ad1722013a01bc02113f100be7638adc8037006c487402d9d7e19c2013cb4b084a2c241ca91510bda2c1a009c1830376010c3308c410dee403c01380670596004a013c001004e01cc0f081bb01ee31042be86f70e062ecc23f866100860f3437a841906160f94017897d017600b402b80cf1dd900b614b808a8027310437b870303c206ec5d9866100860f3401380730afa11fc2bd900f0dea40a48198767094e03442b385630e7231ec0a681511a86004c093808507ca0f7c1b8808f011a44542df8089006e1624049802d1bae0244784409383f637da047c1bb0cc2310437b900f0e062ecc2be8085094e009c039847f00ae00b4776408d811600b46fb81fb1b39022e6eb8d6f01163a4a042c1bb00860212013c1bb18821bdc80786610086009c042c2cd00cf05340a8812506b9009e620857d0dee1c0c5d9847f004e211402b4027808606ec0f083cd07ca0a5c01781e1037603dc620857d0dee1c0c5d9847f0af61bd48198043079a41a40fe802700ce12dc2598739010a34f40478db2810b021477f8d6d1e02222c29681fb06fe218a042c0850122222c2898efa810b35ac6b48d6717ba13ba033c0012066019c20c80bb24be0f2c7428dc302ce022c6b0402f800207840dd80f718821bd48938043079a1cc457083c70ac642ca013c00103761984162870f18821bdc3818bb308fe15ec0f080f70dea019c01782f701762f8c01384b7011a0214048808f8a26373a042ceff010a3c02046cd691ace02162048c46805f07840dd8c410af61bd48198661058a010c1e6802f096e1ce4046809f011e0dc431285131aad00be0f081bb188215f437b8703176611fc2bd86f520661dec33082c500860f340fe81410832)) (q (ReplayFast.packedGroup 6 0x17c42fd8136809f36542e686b3009e055c00780ad11e22fca027c5cd0bee003c05681f703560d5c2f88284801f33fc2f886b50e36055c2fb800f15821124206850301360312007ccff02ae17dc2f891ef0e361ad4027800f02663964062c61d0bf604dc05280d102561812007c6b5001e0312027c85908c22b0438d81570bee1ad401084e7067a0d3c2fd80a5028a013c766813106bd055e2e686b30bee17ec0aac32d014a051436e861d233904ee70c86c91c7d04ce0d5826902760ce206bc02101ad038e3cb844881af475c21640cf846605b205dc7971b4102b62fd80ad0b9a0292056c0bb004202b407180ff01f60d142ff81330be204dc2c885f7028a1acc0aa80050ade033c648810c819f008407f855d019e035c42a40ad82ae17dc0a287eb0159055e07980bb8bee051401c85f1026e16442d880f701ce0d4405d40e986820cfc07440ad815a03a20aac6db02a71874302415189be0012097c0c31fbe032a03cd0bb000900e619785f707c204fc29d8a6d007206cc2ae812f084e01e40e981d5039a3f3c5f64079865e3be4403800507c20b146f38cc9051e09ec6098eb100f20e3a01cc807072e00e409280f9029f208c07b414d8052045a0a5c5f70fde05120a3c5ed026d021635e8084828b1af45a9404f8d7a013a017c6bd005d034635e80d0806b1af401a40338d7a00ca008c6bd0021050e35e824e827f1af448740d78d7a035a09cc6bd063504de35e8b5a826b1af41cc41338d7a283a098c6bd071504be35e840e82571af414a41278d7a3052092c6bd1849048e35e87a2823b1af457541198d7a2caa08bc6bd1495044e35e89ac821b1af44fb410b8d7a2b1a083c6bd1679040e35e897881ff1af44ef40fb8d7a276207cc6bd140503de35e8a5881e71af44dc40f18d7a273a076c6bd14f103ae35e8b6881d31af451140e78d7a2a82072c6bd1425038e35e8982819f1af449840cb8d7a259a060c6bd16c902fe35e887e816b0db400240af8d7a02ba056c6bd067e12245a940a58d7a2d8204fc56f002d026e1a7869a81271a6c666811d22de047415a895e81230944124408f9d060702046c391023902160108a0c81073c7c78c853f1bb501ce144800480cf21e40058d8b1249013e4ff8a0d141e339a01fc565006f156c00b40278aca006e2ac8017803617e400d8017004e019c00284e5002e009c01b804f15b500de00b802715ae006c01b85f315b100de3358036802f005c23f801b118614c400284df009e13bc03985ad083600fa039c01b0bf22d0200bc017164501ae46d8004806f006c80b803680cf17ec56d4027804e006c0278b470be600141b68b4280af14d40024027803601cc01380571225009e00d8b4b0d56009c29a8c2880af17e400d404f8bf6006a018c41b091d00b6245829f005900be30e86230119005e2ae8016805300a404f4017803617ec00b401b8d7a2d2200bcb470036005c010802f14fe252c4f2804f210d00be00b80311286015c1e4806712e217cc01740679fea015e00b8031004e015c8a9897080af2d2c00b80850063081c0188067004e139403585870a6a015a035c4e5040e033c2c34067840e3d5454c4031840e00c401b806587ce001427280ca8063081c0188f550d7a2a92018c2071696009c27286bd154a434401886b514c900c610382770ce9005e032801700ce006c010806b00622792035c01b0062208c027c14711c100c61038fdf079e2d2c013804f1a1a13943e5401780ce019400b801b0042275c5158a63040e00c4530865107d6262c1848019053e44a42f98a5e80330eec1df833d031600641ae40318042275c00d8a2b14c6081c328898b1aa60fac19e83090061019e00b90491691019600b893b00ca438c4b84065802e24ec010892f0036252c4b78001006e019200bc6bd002e25c435780830f5900be6b1896c802f006c35e801701222b7200bc0930d7a005c03580671696006c1a782070136023c6a98fdf07a60f441de83bb03160a7c048888f16ee188430281bd005e1a042ca85970292051418986290159023e4e185ad011d026e5a5809b138626f4357839b099a1f1c4df82650d4a097204dcb4b069e0dbc04d83bd0776062c14f805f1342245a04dcb7116da096c2668b6a8127008435e8a0b01231abc1a783bd19020e6c1c4406780360084033865113c9019e00d80910fde194403340918ca22b72035c021141201ac4e080910fde2dba048c6bd20fd01ae35e8b7907361ae435e8b790736006c56d896f040e005c5a58b7306de2dd421b862d042e388a00bc6bd0d9a005c0278b78802f1af400b806a811f17e44de4085810a019200bc6cd004e139400b808f040e25c48be8926811f1b3401384e51c0616148b989c2802f1b3401384e50d6a39641b780170f7e320404182070b0e161429885611c6a178c2934083873625c2035c01b15ba0214033c5f915ad006e03386bd0035019e03589048037019c5c8801a80cf006c03389bb16f1019e0338b4b004e006c05a8cfe80cf270c0108a0b0036019c5b8806f16ee17b45ad864b04b62a92033c2431e8641dc5ad8f8f1549006e01080670d7a006a03fcc910009019e033806b92ba081400288c30a6235040648b4680cf019c46180050be60ccc48a836d1231019e5a5808500ae2d2c042802100ce2d2c04280650bf21fc452e40658bf2) (q (ReplayFast.packedGroup 6 0xb401280e71a6e00b400783291632074c1fa402d806e00b401c804f0072029402880310cd600dc01980f0809f17b4018866b026e048c80b81348073014401b800f00de00c4075809301ed00de0828145048603ca018c00f018200e4027802d006203cc04b80e6806300c4007802101f6013c016802101fe030400680e514f600da027c021024a008407c80c1001e00e401a80e900630304403800f801e013c018805f009f003c075808f01ce0084061804f01960ec407c408f811e00d2018c0210061014601680e6801f030c010800f005a039c07c805101e6025e2fb809680a3003402880ea801f003c010800d01d6032c07c83b10151003e010800d001e03e407580e70762032a02fc13f004202bc09280cb210e039c02f818b1cb2053a057c55d001a030408c86b1210902a601a80e6813f1acc04f86de813305648778d18812326545e381631785021e0b2843502b201b67938ddd0a7e3c8a021c4ef08fe1eac08d80ef06760b140b04017802e2fd40ac8f16802f00140ab8bf68023059c68b400f8042010c055806d0122023c02180eb004a032c0a280a501f2163400780c3005200448ab400f9dd2029407c858d0052021c2b08235001e005a043c2070b0a004610380f9058a02fc07b834f1cb200441f583e70776062c0a482ed07a60a7c0df893f0c11010e07580af010e0d3c1dd829f004a01b40a28091014a02640c5841d0c6611fc16280c3019602fc054812f19f2081c1e980430d1a3ea2057c087069e0eec14f809903160244052915d0231021e01080868153032c69580c2810f01b40438144813301b40a287b71cb2021e07c80f7010e00a40754091811e446401282b50fa2466c6a983bf06ae026405480d901220cb43eb40a9a336191488c851b064202a462b40998c8a0ad416f82a50a820cc405780c4811f009404782e1002b0ad41dd835506ae466c3e884c9077e02640548015021a02bc05980d4815f02e40118d5a802b0ad41dd835723361f4426483bf002a477c7cd81130fad02a615a83bb06ae0efc3e880d90152477c0688ed8811f023c06080a500da05142c680eb069e0f62046c12506bd01b60c0806d011a0294075825b028d01b604680a50bee01b2046c35b0bee0dbc07c808f04be0232047c0a500db030406180eb22ea03da01ac02d030202bc01a818106b601b4098814b027101b610880f3006a060403685f701e901b6081811d024e023a01ac0f3006a06041ad8125029a06041b080f302160d3c35d818106b608f4121806d028a489c2cd8229044e0984107805b0286000a0a6c0f30cd606041ad80a5024a39440a2817f06c23fec150410b830202be06580af01ed041e0aa866e81db1a2419e833f07b203b2082c71f028903c60aa80f081eb39440a240e19e362fec0af8f24815b05542c340978fd60512049cd9f240e0a7c017408d81c2166c0498ea70209013e04b8185011a061404b802d006e039c06180eb0792013a046c00d027e030c06082092359013e36a804f0daa1a0c0464097806e3aa42b280ea811b3e1c2a186d70c3a47ec052402d805a025c09b402d811a030401680eb0d4a02b2046c02501e6008407c802d01d600dc2fb81450aca02344f68488812f03d401283b50b4200b407580370aca00941da809708c2185430e86d111761a9c0c58e5901ed025e016803701d615942a184fb0d06393404d80f7012e0f3c06140f5805a03ac01280f3006e0ed42fb8641028a11842b281810486182c2a140ad806e00b407585652211025e2ae8037005a03ac06081190aca46b40fe9100811b00940798e27091100b6012803501e500960468319005a0514012858d012e0a7c0a94097805a0514012858d011a0efc1dd80ad0d26025c40186dd0c3a206c08c4097811a00341dd8693077e02b40ce9119005a0514012831d06563dcc371865b026e15740bd82af020d009604680250149023601b808d01ea157404680eb005a0514052809700721edc72c80f9030e118c0a6810a830f16345d24097818203ac0468097014a1884016814510560efa04bc0f5011b06140c5809701d637bc4f18461011a02920c2c55d0231060601080f882ff17b4091402d805a00da0b2c1651e5500b60a385f7166e0294016846310160302016cb37014a17dc2ae81070c3e00b20bdcf731b1a48aa016c55d0bee041c2f68255005a04da074c39701d20d7a0bbcf2102be3ca20b4c259120d059e5d4815f1a3103ee1cb80fa82cb3ccc29f8de081371aec04d4005889600120b1c4510009057e227800482b3114c002415788b200120aac4e5000904ce22e8004825714f40d641178a7a3fda00bc557002d044e2378016821b069400b40d188e6005a062c54f002d02b60d180168157140400b40a1943a021200ac7f5002902160558b54809f1a9409b403194020014359914b1fdd00464d98e58801f062c02f813e801b17ec007855d001a17dc0a280210be204dc008810d2346044a008c5f7028a17c403f8136801b003405686b50a3a0084007800d0bee33dc05080ac801b003c35980110bee00340aa4011804200442fb814501f203dc6c580f280233454007c04f0ab2003c018808500220012042c5fb0bee0212018c0210bf60432008c021001e013c2ac8157006217ec008400f8bee055c007804f0ab217ec0a280c500fe044c6c58116818b) (ReplayFast.packedGroup 6 0xc401f88468003002c01088c1002e0004465400b814e005c01280b30a620824005801d0b05002e05382090082005c05985310042002c01f85828083029c00a8017004a008435383cf0daa00fc00e8031016a1c92017c0d519f9007601080ad0ac200fc2b280a502b602ac040885b009614ba00bc091001a01040538017003a0554018855d02a22ca200ec0b300420034298804f09de0164028855d0062020409e801d09420b8404a891a803b19d418891571135005e048800d0106013c05480250166008400e80d3016e47bc05f86df01a236ac0718507008e005c0678f830539007605380910106013c01080a9004a007414c806f00b600bc044cc0f0891019e0aa8030805f031c002802e80b702a40068023008e3e8c06d8daa803b0244041804f013e02a40128021063202ec00b8737084e395c460804f0152008418c80bb002e00d4916841301ae05b400e806100b60a7403380890aea021e24b808680cf02a436f81170ae6075c7bf80668107027c04880a9001a0104053802501660084277893700b2020c36f87ab226213dc283810f019e0a7411e80d91cae1574095858f1e86229206cc55d02b5027e04f809080b3003402c80551b8101e627780788123005403680a7122208242ae802102b625a4024406d89de01b40274041804a24240128b5d001a029c0128b5904120102018c021006100be7858ee107c6385a007c57d012204cc0ac800e804f009c0174043804e010a007c13b001d0246048800e81ab009c22240898112003a069c0271f5902de01380b7001d034601390108197009c8c340c9804e238a062c783001d030e610800e8183009c69640bf804e392205cc02720cd02ce217800e815f1abc00740ad8d5a003a054c6ab001d029e01380c2814b009c10b40a1804e239a04bc02711c9006600c8964812700644514053803224b2027c00f085e009c0498217001e17e4029804f012e3c6a029c093014234740698bfb007a003c0698bfb0366013c2fc842708fe074c0298cb48127009c70e804f014e024c78d800f009e15742fc81688143003c01080091e36013c2fc815b012f15740b4407b801e424c2f980dd00bf20b4224404f8042017c70e807b009e15b4181407b80f6015c798407b80f6013c28980e1012700dc878405f8042013c5fd8189030619747988d1d0212017a03dc0270042013c5fd821702b638740c18d1c809f01ec70e8fcf040a082465a828705260a640278006811f04b40ae407b80f6022e143800680f7009c6968d7923a63c4472481111f5a33ec6f0812903b201ec83a8e6880f70dd41c6928480db055459f4065801e14c4364813b132a057c70b4049804e135200cc00f004e012400c80c3006e294404285fb16a2055432889b10be62d348298d63169e0dbc05040498032012401b8027001e030c04283cf0be6358c5a64049801e17ec00785f916a100ce1cd800e8033009c00c80c3040e00cc013800f0042281410b815b12d233f41cd882314b500ce01380330186081c020c00f02aa1a72019c019004200cc00785fb008100ce0198a0114ae0f744114033801a281452d833f12d20d7a00cc021002a009c061820700661fec00c403380660122018c027006101260078041804e0e6c018c3dd006100ce01380c3040e019200cc0270186081c52b89d500920ec44c483eb14320c2400c829f056a268452a4027801e0e8c00780210082230c199806d07ba009c019882314ad01be8eb834c804f003c13f808b0bf601bc02088c30a6200840ad808f1a3a05544b2807b11aa2a1c5598205004e160a03dc07b011f003c2fd802500de0104010872512d202d41ee408d800a3462045c08b002a01047f9408b801e0324277849d23d6022c84883f6811724dc27780410926006c1fb812b04d600b2041c417001d01be0108041001a01bc1ee800d00de09d454f807ba10e00ca037c155001e1aac461853111a10106020806d87e607f40364041801e0fcc0fe8041118614c42ae8b2922f2161a036c00f118614c4056405f8a2601aa020c0c9001d00e604589fa806f17e40074033801e008401981550bf6280201acba902b23462019c00f0042230c29880350a2617e42fd83a3006e00cc02f815b007224dc03780408073003c01088c300f600d428985f90bf60e8c01b805f02b600cc2878531007201b403780411a3e33f42778205004e24ca037c00f004217cc2fd836880db438402fc55d21e213bc0704039801e230c2988dad00710146277855d1fe500e6524800e8067003c461850f0a2620dc8f78dc102ea104c070803304260fda01bc00f00f60e8c143800711860a4c14c8fcf0a620f8401b8cb51dce39a44bd83d4806f003c14c83a30bf6045427784f70aba3bda01ac00f006a01ec46185fb074600e41fb829901be00da027ce6907aa3b9a01cc00f03fa230c2988586806f003c3e186c90cb900d6007807b074600840ad8037006a395a01bc00f0042056c461803506060ccc7f9403585320fc2019c343001d00b601680828063008410b843f02b633f2017c0c30412029a016c43502be01b2012c5f3001d00562fd800f830200b4012800f006a2e44018866b00be00cc15a80eb01ee00bc35386d1004e046400a84e3219e315a019c05f004a003c01a8b9106b600c405280ed011900b6073802506b60494843402580be)))) (q (q (ReplayFast.packedGroup 5 0x6cc00f8e651cc6008e00280df009d007e1758fcf00020dc48b087490e0644946588caf000a173c02780551975000e00083711a22000c0228d08803b006c013804880370054018802104ae041a009c0130166144c000919f050e02cc20683b9089202fc286801c802702cc284800f0002026c00f801300362f3a00fc0b30a1a144c00084bf017e0e14143801d801e35c200dc0b30a12000404d8f2d0a1a144c00a800f06e200847c9805f08920fe40098bf517622ffc5d4804d00d207ac090816f0e4e02741108223000e2f843cd8d12802702cc22480230042017c7c98f2d0a2600547e7804b1f4a1294027827100da2a1c60d83c9014d003e00a8001015e003c05980130772102c1a78021105a12fc28980772122014427780bd09ee395c23f839f021e230446a849920ee08f4117801a802702cc00785130042013c0ab801d1ae6004c00a8271227e05e405f805f1a2d004e00a8013009d0076059804f001e144c7c980bf005a005413880138aba019a007c07701660084007803d0026013c03580090069004e00a803b007a13bc24e807700222c4c00f400f80ee00840078159009e004c00e8183008e00440ad802f8aba0102016c077016600840048e56803b00b403b80b3008e0192009c0b3001e0564027802d02be01dc010801509de02f423f839f005e01f437a86f720661c0c009803f003a0194711849f021231d467e80a30366095a00ec0b3001e057c0ac804f005a0054277802f00fa1bdc38186f52066004c01f850f017a0e7c02d81771e3e078400e80b100863b8202dc00f02b2013c023c015093a13ba01fc47f016600846a28d730012127c6718bb3189900be03b80b3217203f424f8064802701dc059800106e2008490b8bbf02d6019467e811f1ef5003e00083710166003c2878d75002600b470c80fd177e05f421c4013800235d403b80b306e20084027806b0202002468c80992025003e01b80011b1e3c9c03b8021001e00b470c802f1e2e0104009801f1fc600fc008401380ee008400980d902cd010600a84ee807f3c5c0098183003e12840b4402f805a38640108737084e127c68c8013196100b600081730171003e7938077009e01ac213855d014a003a00fccaf02be32c200ec15f225d006e65d828102c1005e40780a500421c940174001802a02cc01b800103f6143c2898017003a05d4209806b09de006c249802c803b02cc01b800103f6143c2898017126e01ac21380870035005e00081fb0042023c7e780c103ae00c400b8155009d005e49b8f8d003e05d2005c0c9186d000601b800b002a005c0128001012e02d405040018016005c00a88cb0002) (ReplayFast.packedGroup 4 0x2cc0098008800b02cc0008005050e144c1c2400585260a647e7808b001201640278011000a003a008c00900b2013c00680671cc63b840d9801e801f00041b88ee31cca0114658400380120004010800f00b2013c001801102ba0a1c17f4011811a345a001c29305323f3c010807b050e000a007c0b30012003c00880138a1a3652007c021105a004c01b800e8027002405980890ba214346e0400f8042056c004800d0045001e2b984c31b81000e0018006801700840ad80a500150026012800905260054007802100262ea4016800f0002004c5d4801501660dc400d85130a1a3cb45d88bff17f201a409081eb02de12cc81e801d2122014405e839f17ce2f040388c00803b003c00080b30012004c065801b015e1424116801d17ea0dc45d48513176204842868bff03d605bc39387030f123cb45fc81b3009e11945f58435173a07146b8401d8802018481580cd1f05006e004802f00d61574137401380020024010882d2036017401581711301002600e8013002a02cc010801b02b6002406f806a805b00c412b815518020acc027401b801e00745d48013002a00dc00d80238aba01e200ec02100020a1c17f815d000e3f3c14c803700060074213855d003500760008287000e008417f815d0532004c00a801d005a3b8c0118ee0805b)) (q (ReplayFast.packedGroup 3 0x243200bc0130016003c00a8009006e029c0aa8f770b0e082401388b51aaa109c27781691eb9004e00880150026015c4864013806e02d404291a3006e0214005800f00ae1d8c0498d5506f5004600a8c31006e014c500855d02aa109c27780390185000614d8000801f0a5c000400b85220002004cfb30001001e62b82b51c76301a002c0330001000e0008fb300e5000601b8001004a008439b8427082a157400b800a80030024006800302820014007806b09de02f400387ab09ee043c03a80110012003400080af0166365418c850f0a0e174c13e83890466198c0318353069e0b941004011801200040628384801f) (q (ReplayFast.packedGroup 2 0x294a001c001014e00345ac81551212015c6f54001800a005400b8a57002e002c0078015006e00440008b511b1600646aa89b68003005c00a803716a2029c0088d8b001200dc2138013002a005c3aa801b0002003c05680050b7e13bc10480c3000638e441f807f060e034c05f8b39000e038a00dc017002a) (ReplayFast.packedGroup 0 0x108037004a000c0008b5d169a029c00880050052)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32759 : (runProg 6 (evenMask 217) (s32759,get4 s32759 0) p32759).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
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
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h42 h46 h48 h54 h58 h61 h64 h76 h84 h94 h95 h100 h106 h107 h110 h112 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s32759 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4211,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u48 Z768 48),(R (R Z5379 u42 42) u106 106),(R u48 Z768 48),(R u48 Z768 48)⟩,⟨(R u65 Z1689 65),(R Z6847 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2735,(R Z7413 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R Z164 u20 20),(R (R Z4582 u42 42) u106 106),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5515,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1925,Z6943,Z1925,Z1925⟩,⟨(R u57 Z2939 57),Z7557,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4856 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1165 71),(R (R (R Z5670 u42 42) u100 100) u106 106),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7074,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3372,Z7719,Z3372,Z3372⟩⟩,⟨⟨Z555,(R (R Z5198 u42 42) u106 106),Z555,Z555⟩,⟨Z1375,Z5862,Z1375,Z1375⟩,⟨(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176),(R Z7259 u95 95),(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4315,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z814 1),Z5427,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1737 u42 42),Z6873,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2827,(R Z7450 u28 28),Z2827,Z2827⟩⟩,⟨⟨Z268,(R (R Z4739 u76 76) u100 100),Z268,Z268⟩,⟨Z1024,(R (R Z5549 u42 42) u106 106),Z1024,Z1024⟩,⟨(R u110 Z1965 110),(R Z6983 u95 95),(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R u57 Z3020 57),(R Z7594 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4901 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1212,(R Z5707 u100 100),Z1212,Z1212⟩,⟨(R u107 Z2234 107),(R Z7139 u95 95),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3418,(R Z7747 u28 28),Z3418,Z3418⟩⟩,⟨⟨Z632,(R Z5254 u100 100),Z632,Z632⟩,⟨(R u84 Z1435 84),Z6725,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u121 Z2544 121),Z7293,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4416,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z873,(R Z5452 u100 100),Z873,Z873⟩,⟨(R Z1790 u43 43),Z6898,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2852,Z7474,Z2852,Z2852⟩⟩,⟨⟨(R u7 Z302 7),(R (R (R Z4789 u42 42) u76 76) u106 106),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1074,(R Z5597 u100 100),Z1074,Z1074⟩,⟨(R u71 Z2012 71),(R Z7004 u95 95),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),Z7637,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z440,(R Z4967 u100 100),Z440,Z440⟩,⟨(R u57 Z1242 57),(R (R Z5762 u42 42) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2313,Z7181,Z2313,Z2313⟩,⟨Z3472,(R Z7775 u95 95),Z3472,Z3472⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5289,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z6783 u28 28),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2630,Z7326,Z2630,Z2630⟩,(R (R Z4002 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4516 u42 42) u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z910,Z5484,Z910,Z910⟩,⟨Z1871,(R Z6923 u95 95),Z1871,Z1871⟩,⟨Z2873,(R (R Z7522 u28 28) u95 95),Z2873,Z2873⟩⟩,⟨⟨(R u71 Z325 71),(R Z4830 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5642,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2042,Z7037,Z2042,Z2042⟩,⟨(R (R (R Z3261 u95 95) u125 125) u128 128),(R Z7689 u28 28),(R (R (R Z3261 u95 95) u125 125) u128 128),(R (R (R Z3261 u95 95) u125 125) u128 128)⟩⟩,⟨⟨(R (R Z492 u76 76) u106 106),(R (R Z5016 u42 42) u106 106),(R (R Z492 u76 76) u106 106),(R (R Z492 u76 76) u106 106)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R Z5784 u42 42) u106 106),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2401,Z7227,Z2401,Z2401⟩,⟨Z3547,Z7819,Z3547,Z3547⟩⟩,⟨⟨(R u7 Z714 7),(R Z5340 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1606,(R Z6819 u28 28),Z1606,Z1606⟩,⟨Z2657,(R Z7357 u28 28),Z2657,Z2657⟩,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4223,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u48 Z777 48),Z5394,(R u48 Z777 48),(R u48 Z777 48)⟩,⟨(R u65 Z1698 65),(R Z6851 u95 95),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z7430,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z4627,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u84 Z1007 84),(R (R (R Z5522 u42 42) u100 100) u106 106),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6955,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2946 57),Z7572,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4863 u42 42) u76 76) u106 106),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1182,(R Z5685 u100 100),Z1182,Z1182⟩,⟨(R u107 Z2217 107),(R Z7085 u28 28),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z3378,Z7729,Z3378,Z3378⟩⟩,⟨⟨Z564,(R (R Z5212 u42 42) u106 106),Z564,Z564⟩,⟨(R Z1390 u95 95),Z5868,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2507,Z7272,Z2507,Z2507⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4331 u42 42) u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z840 65),(R (R Z5433 u42 42) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1760 u100 100) u106 106),Z6886,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨Z2833,(R Z7455 u95 95),Z2833,Z2833⟩⟩,⟨⟨Z285,(R Z4747 u76 76),Z285,Z285⟩,⟨Z1046,Z5575,Z1046,Z1046⟩,⟨(R u7 Z1981 7),Z6988,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3033 57),(R Z7599 u95 95),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4935,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1219 84),(R (R Z5714 u42 42) u106 106),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u107 Z2238 107),Z7152,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3425,(R Z7753 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z646,(R (R Z5258 u42 42) u106 106),Z646,Z646⟩,⟨Z1459,(R Z6738 u28 28),Z1459,Z1459⟩,⟨(R u121 Z2551 121),(R Z7298 u95 95),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4427,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z891 84),Z5460,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1814 u100 100),Z6905,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2856,Z7480,Z2856,Z2856⟩⟩,⟨⟨(R u7 Z308 7),(R Z4802 u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1079,(R (R Z5609 u42 42) u106 106),Z1079,Z1079⟩,⟨(R u71 Z2019 71),Z7012,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u116 Z3117 116),(R Z7647 u28 28),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z457,(R (R Z4981 u42 42) u106 106),Z457,Z457⟩,⟨(R u121 Z1268 121),(R (R Z5766 u42 42) u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z7196,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3500,(R Z7781 u95 95),Z3500,Z3500⟩⟩,⟨⟨Z683,Z5301,Z683,Z683⟩,⟨Z1557,Z6789,Z1557,Z1557⟩,⟨(R u116 Z2640 116),Z7338,(R u116 Z2640 116),(R u116 Z2640 116)⟩,(R (R (R Z4011 u42 42) u76 76) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4551,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z940 u20 20),Z5496,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1895,Z6927,Z1895,Z1895⟩,⟨Z2877,(R Z7526 u28 28),Z2877,Z2877⟩⟩,⟨⟨(R u71 Z329 71),(R Z4836 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1132 7),Z5648,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2053,Z7049,Z2053,Z2053⟩,⟨Z3319,(R Z7693 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z5020 u42 42) u106 106),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R Z1336 u94 94) u122 122),(R (R Z5788 u42 42) u106 106),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R u48 Z2411 48),Z7242,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3608,Z7833,Z3608,Z3608⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5353 u42 42) u100 100) u106 106),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z6831,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R u116 Z2693 116),Z7377,(R u116 Z2693 116),(R u116 Z2693 116)⟩,(R (R Z4083 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4248,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z798,Z5415,Z798,Z798⟩,⟨(R u65 Z1704 65),Z6858,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2761,Z7438,Z2761,Z2761⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4644,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5531 u100 100),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1951,Z6964,Z1951,Z1951⟩,⟨(R u121 Z2956 121),Z7584,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4867 u42 42) u76 76) u106 106),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1197,(R Z5697 u100 100),Z1197,Z1197⟩,⟨(R u107 Z2223 107),(R Z7118 u28 28),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨Z3385,(R (R Z7736 u28 28) u95 95),Z3385,Z3385⟩⟩,⟨⟨Z611,Z5222,Z611,Z611⟩,⟨Z1421,Z6713,Z1421,Z1421⟩,⟨(R u57 Z2518 57),Z7277,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4367,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z849 65),Z5439,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1765,Z6890,Z1765,Z1765⟩,⟨Z2839,(R Z7460 u95 95),Z2839,Z2839⟩⟩,⟨⟨Z291,(R Z4769 u76 76),Z291,Z291⟩,⟨Z1053,Z5584,Z1053,Z1053⟩,⟨(R u7 Z1990 7),(R Z6994 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3055 121),Z7608,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4950,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1224,Z5729,Z1224,Z1224⟩,⟨Z2242,Z7162,Z2242,Z2242⟩,⟨Z3441,(R Z7759 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z651,(R (R Z5271 u42 42) u106 106),Z651,Z651⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z6754 u28 28),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),Z7302,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩,(R Z3976 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4459,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z901 84),(R (R Z5467 u42 42) u106 106),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1823,Z6911,Z1823,Z1823⟩,⟨Z2862,Z7494,Z2862,Z2862⟩⟩,⟨⟨(R u7 Z316 7),(R Z4813 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R Z5614 u42 42) u106 106),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z2030,Z7019,Z2030,Z2030⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),Z7661,(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R Z466 u42 42),Z4988,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R u121 Z1276 121),(R (R Z5776 u42 42) u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2334,Z7208,Z2334,Z2334⟩,⟨Z3506,(R Z7787 u95 95),Z3506,Z3506⟩⟩,⟨⟨(R u110 Z691 110),Z5312,(R u110 Z691 110),(R u110 Z691 110)⟩,⟨Z1562,Z6802,Z1562,Z1562⟩,⟨(R u116 Z2645 116),Z7347,(R u116 Z2645 116),(R u116 Z2645 116)⟩,(R Z4030 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4567 u42 42) u106 106),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z948 84),Z5502,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1909,Z6934,Z1909,Z1909⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R Z7534 u95 95),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4843 u76 76) u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1141 7),(R Z5657 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2078 u100 100) u112 112),(R Z7058 u28 28),(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨Z3325,(R Z7698 u95 95),Z3325,Z3325⟩⟩,⟨⟨(R u107 Z535 107),Z5034,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1341,Z5826,Z1341,Z1341⟩,⟨(R u107 Z2440 107),(R (R Z7248 u28 28) u95 95),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3613,Z7845,Z3613,Z3613⟩⟩,⟨⟨(R u71 Z736 71),(R Z5362 u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1654 u94 94) u95 95) u128 128),Z6835,(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R (R Z1654 u94 94) u95 95) u128 128)⟩,⟨(R u116 (R u84 Z2699 84) 116),Z7387,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4275 u42 42) u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z808 u112 112),(R (R Z5421 u42 42) u106 106),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1718,Z6865,Z1718,Z1718⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7446 u28 28),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4727,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R Z5543 u42 42) u106 106),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1957,(R Z6973 u95 95),Z1957,Z1957⟩,⟨(R u121 Z2963 121),(R Z7590 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4880 u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1206,(R Z5702 u100 100),Z1206,Z1206⟩,⟨(R u107 Z2228 107),(R Z7130 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3412,(R Z7742 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z623,Z5245,Z623,Z623⟩,⟨Z1427,Z6719,Z1427,Z1427⟩,⟨(R u121 Z2535 121),Z7282,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3754⟩⟩,⟨⟨⟨Z35,(R (R Z4383 u42 42) u106 106),Z35,Z35⟩,⟨(R u65 Z856 65),(R (R (R Z5444 u42 42) u100 100) u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1777,Z6894,Z1777,Z1777⟩,⟨Z2848,Z7464,Z2848,Z2848⟩⟩,⟨⟨Z295,(R Z4778 u76 76),Z295,Z295⟩,⟨Z1067,(R (R (R Z5588 u42 42) u100 100) u106 106),Z1067,Z1067⟩,⟨(R u7 Z1996 7),(R Z6998 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3059 121),Z7618,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4956 u42 42) u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1228,Z5747,Z1228,Z1228⟩,⟨(R (R Z2266 u42 42) u43 43),Z7174,(R (R Z2266 u42 42) u43 43),(R (R Z2266 u42 42) u43 43)⟩,⟨Z3447,(R Z7770 u95 95),Z3447,Z3447⟩⟩,⟨⟨Z657,(R (R Z5275 u42 42) u106 106),Z657,Z657⟩,⟨(R (R Z1494 u94 94) u95 95),Z6764,(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨Z2596,(R Z7310 u28 28),Z2596,Z2596⟩,(R Z3992 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4473 u42 42) u100 100) u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z905 84),(R (R Z5471 u42 42) u106 106),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1831,Z6919,Z1831,Z1831⟩,⟨Z2866,(R Z7513 u95 95),Z2866,Z2866⟩⟩,⟨⟨(R u71 Z320 71),(R Z4824 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1108,Z5627,Z1108,Z1108⟩,⟨(R u48 Z2035 48),Z7026,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3254,Z7674,Z3254,Z3254⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z5000 u100 100),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨Z1282,(R (R Z5780 u42 42) u106 106),Z1282,Z1282⟩,⟨(R u126 (R u110 Z2382 110) 126),(R Z7217 u28 28),(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,⟨Z3522,Z7798,Z3522,Z3522⟩⟩,⟨⟨Z705,Z5325,Z705,Z705⟩,⟨Z1574,Z6812,Z1574,Z1574⟩,⟨Z2651,(R (R Z7353 u28 28) u95 95),Z2651,Z2651⟩,(R Z4043 u76 76)⟩⟩,⟨⟨⟨Z156,(R (R Z4576 u42 42) u106 106),Z156,Z156⟩,⟨(R u84 Z997 84),Z5508,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1921,Z6938,Z1921,Z1921⟩,⟨(R u116 Z2911 116),Z7543,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4847 u76 76) u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1148 7),(R (R (R Z5666 u42 42) u100 100) u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2082 u100 100) u112 112),Z7062,(R (R Z2082 u100 100) u112 112),(R (R Z2082 u100 100) u112 112)⟩,⟨Z3353,Z7708,Z3353,Z3353⟩⟩,⟨⟨Z548,Z5054,Z548,Z548⟩,⟨(R (R Z1363 u28 28) u155 155),Z5835,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R u48 Z2459 48),(R Z7252 u28 28),(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3641⟩,⟨⟨(R u71 Z749 71),(R (R Z5374 u42 42) u106 106),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1659,(R Z6842 u28 28),Z1659,Z1659⟩,⟨(R u116 (R u84 Z2707 84) 116),Z7396,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,Z4199⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4212,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z770,(R (R Z5380 u42 42) u106 106),Z770,Z770⟩,⟨(R u65 Z1692 65),(R Z6848 u95 95),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z7416,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R Z165 u20 20),(R (R Z4583 u42 42) u106 106),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1004 84),Z5516,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1928,Z6945,Z1928,Z1928⟩,⟨(R u57 Z2940 57),Z7558,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4857 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1167 71),(R (R (R Z5671 u42 42) u100 100) u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7075,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3373,Z7720,Z3373,Z3373⟩⟩,⟨⟨Z557,Z5206,Z557,Z557⟩,⟨Z1381,Z5863,Z1381,Z1381⟩,⟨(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176),(R Z7261 u95 95),(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4316,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z817 1),Z5429,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1744,Z6874,Z1744,Z1744⟩,⟨Z2830,(R Z7452 u28 28),Z2830,Z2830⟩⟩,⟨⟨Z269,(R (R (R Z4741 u42 42) u76 76) u106 106),Z269,Z269⟩,⟨Z1030,(R (R Z5550 u42 42) u106 106),Z1030,Z1030⟩,⟨(R u110 Z1968 110),Z6985,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u57 Z3022 57),(R Z7596 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4903 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1213 84),(R (R Z5709 u42 42) u106 106),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u107 Z2235 107),(R Z7141 u95 95),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3420,(R Z7748 u28 28),Z3420,Z3420⟩⟩,⟨⟨Z635,(R Z5255 u100 100),Z635,Z635⟩,⟨(R u84 Z1438 84),Z6727,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u121 Z2547 121),Z7294,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4419,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z882,(R Z5453 u100 100),Z882,Z882⟩,⟨(R Z1791 u43 43),Z6900,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2853,Z7475,Z2853,Z2853⟩⟩,⟨⟨(R u7 Z304 7),(R Z4799 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1075,(R (R Z5598 u42 42) u106 106),Z1075,Z1075⟩,⟨(R u71 Z2013 71),(R Z7005 u95 95),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z7639,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z441,Z4971,Z441,Z441⟩,⟨(R u57 Z1245 57),(R (R Z5763 u42 42) u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z7182,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3489,(R Z7776 u95 95),Z3489,Z3489⟩⟩,⟨⟨Z679,Z5290,Z679,Z679⟩,⟨(R (R Z1499 u95 95) u125 125),Z6786,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨Z2632,Z7332,Z2632,Z2632⟩,(R Z4006 u76 76)⟩⟩,⟨⟨⟨Z87,Z4524,Z87,Z87⟩,⟨Z915,Z5485,Z915,Z915⟩,⟨Z1879,Z6924,Z1879,Z1879⟩,⟨Z2874,(R Z7523 u28 28),Z2874,Z2874⟩⟩,⟨⟨(R u71 Z326 71),(R Z4832 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5643,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u48 Z2044 48),(R Z7043 u28 28),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z3263 u95 95) u125 125),(R Z7690 u28 28),(R (R Z3263 u95 95) u125 125),(R (R Z3263 u95 95) u125 125)⟩⟩,⟨⟨Z493,(R (R Z5017 u42 42) u106 106),Z493,Z493⟩,⟨Z1317,(R (R Z5785 u42 42) u106 106),Z1317,Z1317⟩,⟨(R u48 Z2403 48),Z7231,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3548,Z7820,Z3548,Z3548⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5342 u42 42) u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1614,Z6822,Z1614,Z1614⟩,⟨Z2658,(R Z7364 u95 95),Z2658,Z2658⟩,(R Z4076 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4224,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u48 Z778 48),Z5395,(R u48 Z778 48),(R u48 Z778 48)⟩,⟨(R u65 Z1700 65),(R Z6852 u95 95),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2745 u61 61) u181 181),(R Z7434 u28 28),(R (R Z2745 u61 61) u181 181),(R (R Z2745 u61 61) u181 181)⟩⟩,⟨⟨Z194,Z4636,Z194,Z194⟩,⟨(R u84 Z1008 84),(R Z5528 u100 100),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6956,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2947 57),(R Z7578 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4864 u42 42) u76 76) u106 106),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1184,(R Z5693 u100 100),Z1184,Z1184⟩,⟨(R u107 Z2219 107),(R Z7097 u28 28),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3380,(R (R Z7733 u28 28) u95 95),Z3380,Z3380⟩⟩,⟨⟨Z599,Z5214,Z599,Z599⟩,⟨Z1391,Z5869,Z1391,Z1391⟩,⟨(R u57 Z2509 57),Z7273,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4332 u42 42) u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z843 65),Z5435,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1761 u100 100),Z6887,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2834,(R Z7456 u95 95),Z2834,Z2834⟩⟩,⟨⟨Z287,(R Z4748 u76 76),Z287,Z287⟩,⟨Z1047,Z5576,Z1047,Z1047⟩,⟨(R u7 Z1984 7),Z6989,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3045 121),(R Z7601 u95 95),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4940 u100 100),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u84 Z1220 84),(R (R Z5715 u42 42) u106 106),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u107 Z2239 107),Z7154,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3427,(R Z7754 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z647,Z5264,Z647,Z647⟩,⟨Z1461,Z6742,Z1461,Z1461⟩,⟨Z2556,Z7299,Z2556,Z2556⟩,(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4431 u42 42) u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z892 84),Z5462,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1819,Z6906,Z1819,Z1819⟩,⟨Z2858,Z7483,Z2858,Z2858⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4803 u42 42) u76 76) u106 106),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1082,(R (R Z5611 u42 42) u106 106),Z1082,Z1082⟩,⟨(R u71 Z2021 71),Z7016,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3120 u122 122) u128 128),(R Z7652 u95 95),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨Z461,Z4983,Z461,Z461⟩,⟨(R u121 Z1270 121),(R (R Z5767 u42 42) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u110 Z2323 110),Z7198,(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨Z3501,(R Z7782 u95 95),Z3501,Z3501⟩⟩,⟨⟨(R u110 Z685 110),Z5303,(R u110 Z685 110),(R u110 Z685 110)⟩,⟨Z1558,Z6794,Z1558,Z1558⟩,⟨(R u116 Z2642 116),Z7340,(R u116 Z2642 116),(R u116 Z2642 116)⟩,(R (R (R Z4012 u42 42) u76 76) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4559 u42 42) u106 106),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z942 u20 20),Z5497,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1897,Z6928,Z1897,Z1897⟩,⟨Z2878,(R Z7530 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z330 71),(R Z4837 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1135 7),Z5650,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2059,Z7054,Z2059,Z2059⟩,⟨Z3321,(R Z7694 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R Z517 u43 43),Z5030,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R (R Z1337 u94 94) u122 122),Z5823,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2415,Z7243,Z2415,Z2415⟩,⟨Z3609,Z7834,Z3609,Z3609⟩⟩,⟨⟨(R u7 Z723 7),(R Z5355 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6832,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u116 Z2694 116),Z7383,(R u116 Z2694 116),(R u116 Z2694 116)⟩,(R (R Z4084 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4251,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z805 u76 76),Z5417,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1706,Z6859,Z1706,Z1706⟩,⟨Z2764,Z7440,Z2764,Z2764⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4679,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5532 u42 42) u106 106),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u110 Z1952 110),Z6965,(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R u121 Z2957 121),Z7587,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4877 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1202,(R Z5698 u100 100),Z1202,Z1202⟩,⟨(R u107 Z2224 107),Z7122,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3386,(R (R Z7737 u28 28) u95 95),Z3386,Z3386⟩⟩,⟨⟨Z615,Z5233,Z615,Z615⟩,⟨(R u84 Z1422 84),Z6715,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u57 Z2521 57),Z7278,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4368,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z851 65),Z5441,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1766,(R Z6891 u28 28),Z1766,Z1766⟩,⟨Z2840,Z7461,Z2840,Z2840⟩⟩,⟨⟨Z292,(R Z4770 u76 76),Z292,Z292⟩,⟨Z1056,Z5585,Z1056,Z1056⟩,⟨(R u7 Z1992 7),(R Z6995 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7612,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4951,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1225 84),Z5738,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u48 Z2259 48),Z7163,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3443,(R Z7760 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z652,(R (R Z5272 u42 42) u106 106),Z652,Z652⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z6757,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z7303,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,(R Z3984 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4467,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z902 84),(R (R Z5468 u42 42) u106 106),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1825,Z6913,Z1825,Z1825⟩,⟨Z2863,Z7495,Z2863,Z2863⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4814 u76 76) u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R Z5615 u42 42) u106 106),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z2031,Z7022,Z2031,Z2031⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),Z7663,(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z472,Z4990,Z472,Z472⟩,⟨(R u121 Z1277 121),(R (R Z5777 u42 42) u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2336,Z7209,Z2336,Z2336⟩,⟨Z3517,(R Z7790 u95 95),Z3517,Z3517⟩⟩,⟨⟨(R u110 Z693 110),(R Z5315 u100 100),(R u110 Z693 110),(R u110 Z693 110)⟩,⟨Z1563,(R Z6808 u28 28),Z1563,Z1563⟩,⟨(R u116 Z2646 116),Z7349,(R u116 Z2646 116),(R u116 Z2646 116)⟩,(R Z4035 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4571 u42 42) u106 106),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z950 84),Z5504,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1914,Z6935,Z1914,Z1914⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z7535 u95 95),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z334,(R (R Z4844 u76 76) u100 100),Z334,Z334⟩,⟨(R u7 Z1143 7),(R Z5661 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2079 u100 100),(R Z7059 u95 95),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3326,(R Z7699 u95 95),Z3326,Z3326⟩⟩,⟨⟨(R u107 Z538 107),Z5046,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1352,Z5829,Z1352,Z1352⟩,⟨(R u107 Z2444 107),(R Z7249 u28 28),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3632⟩,⟨⟨(R u71 Z740 71),(R (R Z5363 u42 42) u106 106),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R Z6839 u28 28) u95 95),(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R (R Z1655 u94 94) u95 95) u128 128)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z7388,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4276 u42 42) u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z809 u76 76) u112 112),Z5423,(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨Z1724,Z6866,Z1724,Z1724⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7447 u28 28),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4734 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R Z5545 u42 42) u106 106),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u110 Z1959 110),Z6976,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7591 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4890 u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1207 u20 20),(R Z5704 u100 100),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u107 Z2230 107),(R Z7131 u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3413,(R Z7743 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z625,Z5246,Z625,Z625⟩,⟨(R u84 Z1429 84),Z6720,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u121 Z2538 121),Z7283,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4392,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z859,(R Z5448 u100 100),Z859,Z859⟩,⟨(R Z1787 u43 43),Z6895,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2849,Z7465,Z2849,Z2849⟩⟩,⟨⟨Z296,(R Z4780 u76 76),Z296,Z296⟩,⟨Z1070,(R Z5592 u100 100),Z1070,Z1070⟩,⟨(R u7 Z1997 7),(R Z7000 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7620,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4958,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1232,Z5748,Z1232,Z1232⟩,⟨(R (R (R (R Z2294 u76 76) u100 100) u106 106) u112 112),Z7176,(R (R (R (R Z2294 u76 76) u100 100) u106 106) u112 112),(R (R (R (R Z2294 u76 76) u100 100) u106 106) u112 112)⟩,⟨Z3469,(R Z7771 u95 95),Z3469,Z3469⟩⟩,⟨⟨Z663,(R (R Z5276 u42 42) u106 106),Z663,Z663⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),(R Z6769 u28 28),(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,⟨(R u116 Z2602 116),Z7314,(R u116 Z2602 116),(R u116 Z2602 116)⟩,(R Z3995 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4474 u42 42) u100 100) u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z906 84),(R (R Z5472 u42 42) u106 106),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1833,Z6920,Z1833,Z1833⟩,⟨Z2868,Z7515,Z2868,Z2868⟩⟩,⟨⟨(R u71 Z321 71),(R Z4825 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1114,Z5629,Z1114,Z1114⟩,⟨Z2036,Z7028,Z2036,Z2036⟩,⟨(R (R Z3258 u125 125) u128 128),Z7675,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z489 u76 76) u106 106),(R Z5001 u100 100),(R (R Z489 u76 76) u106 106),(R (R Z489 u76 76) u106 106)⟩,⟨Z1288,(R (R Z5781 u42 42) u106 106),Z1288,Z1288⟩,⟨(R u126 (R u110 Z2384 110) 126),Z7220,(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,⟨Z3524,Z7799,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z707 7),(R Z5328 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1577,Z6813,Z1577,Z1577⟩,⟨Z2652,(R Z7354 u28 28),Z2652,Z2652⟩,(R Z4048 u76 76)⟩⟩,⟨⟨⟨Z159,(R (R Z4578 u42 42) u106 106),Z159,Z159⟩,⟨(R u84 Z998 84),(R Z5509 u100 100),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1922,Z6939,Z1922,Z1922⟩,⟨Z2914,Z7546,Z2914,Z2914⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4848 u76 76) u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1149 7),(R (R (R Z5667 u42 42) u100 100) u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2083,Z7070,Z2083,Z2083⟩,⟨Z3355,Z7712,Z3355,Z3355⟩⟩,⟨⟨Z550,Z5055,Z550,Z550⟩,⟨(R (R Z1364 u28 28) u155 155),Z5857,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R u48 Z2461 48),(R Z7253 u28 28),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3642⟩,⟨⟨(R Z754 u95 95),(R (R Z5376 u42 42) u106 106),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R u1 Z1663 1),(R Z6843 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z7401 u28 28),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,Z4200⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4215 u42 42) u106 106),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u48 Z771 48),(R (R Z5381 u42 42) u106 106),(R u48 Z771 48),(R u48 Z771 48)⟩,⟨(R u65 Z1694 65),(R Z6849 u95 95),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z7417,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R Z166 u20 20),(R (R Z4584 u42 42) u106 106),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z5519,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1931,(R Z6950 u95 95),Z1931,Z1931⟩,⟨(R u57 Z2941 57),Z7567,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4860 u42 42) u76 76) u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1171 71),(R Z5681 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7076,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3375,Z7723,Z3375,Z3375⟩⟩,⟨⟨Z559,Z5208,Z559,Z559⟩,⟨(R Z1388 u95 95),Z5864,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176),Z7265,(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4319,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z819 1),Z5430,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1757,Z6884,Z1757,Z1757⟩,⟨Z2831,(R Z7453 u95 95),Z2831,Z2831⟩⟩,⟨⟨Z270,(R Z4745 u76 76),Z270,Z270⟩,⟨Z1032,Z5564,Z1032,Z1032⟩,⟨(R Z1973 u118 118),Z6986,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z3029 57),(R Z7597 u95 95),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4927 u42 42) u106 106),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u84 Z1215 84),(R (R Z5711 u42 42) u106 106),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u107 Z2236 107),Z7145,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3422,(R Z7749 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z641,(R Z5256 u100 100),Z641,Z641⟩,⟨(R Z1443 u76 76),Z6732,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u121 Z2548 121),Z7295,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4420,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z885 u20 20),(R (R Z5454 u42 42) u106 106),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u107 Z1805 107),Z6901,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2854,Z7476,Z2854,Z2854⟩⟩,⟨⟨(R u7 Z305 7),(R Z4800 u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1076,Z5605,Z1076,Z1076⟩,⟨(R u71 Z2016 71),(R Z7006 u95 95),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R Z7644 u28 28),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z446,Z4978,Z446,Z446⟩,⟨(R u57 Z1248 57),(R (R Z5764 u42 42) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z7192 u28 28),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3491,(R Z7777 u95 95),Z3491,Z3491⟩⟩,⟨⟨Z680,Z5299,Z680,Z680⟩,⟨Z1554,Z6787,Z1554,Z1554⟩,⟨(R (R Z2634 u52 52) u179 179),(R Z7333 u28 28),(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩,(R Z4007 u76 76)⟩⟩,⟨⟨⟨Z88,Z4539,Z88,Z88⟩,⟨Z917,Z5486,Z917,Z917⟩,⟨Z1893,Z6925,Z1893,Z1893⟩,⟨Z2875,(R Z7524 u28 28),Z2875,Z2875⟩⟩,⟨⟨(R u71 Z327 71),(R Z4833 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5645,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u48 Z2047 48),Z7045,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3317,(R Z7691 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z499,(R (R Z5018 u42 42) u106 106),Z499,Z499⟩,⟨Z1322,(R (R Z5786 u42 42) u106 106),Z1322,Z1322⟩,⟨(R u48 Z2404 48),Z7232,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3550,Z7822,Z3550,Z3550⟩⟩,⟨⟨(R u7 Z719 7),Z5344,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6823,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2659,Z7370,Z2659,Z2659⟩,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4240,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z779,Z5406,Z779,Z779⟩,⟨(R u65 Z1701 65),(R Z6855 u95 95),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2757,(R Z7435 u95 95),Z2757,Z2757⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4640,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5529 u100 100),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6959,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z7581,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4865 u42 42) u76 76) u106 106),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1191,(R Z5694 u100 100),Z1191,Z1191⟩,⟨(R u107 Z2220 107),Z7101,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3382,(R (R Z7734 u28 28) u95 95),Z3382,Z3382⟩⟩,⟨⟨Z602,Z5220,Z602,Z602⟩,⟨(R Z1392 u95 95),Z5871,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u57 Z2512 57),Z7274,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4352,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z845 65),Z5437,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1762 u100 100) u106 106),Z6888,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2836,(R Z7457 u95 95),Z2836,Z2836⟩⟩,⟨⟨Z288,(R Z4749 u76 76),Z288,Z288⟩,⟨Z1049,Z5578,Z1049,Z1049⟩,⟨(R u7 Z1986 7),(R (R Z6992 u28 28) u95 95),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7605,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4942 u42 42) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1221 84),(R (R Z5716 u42 42) u106 106),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u107 Z2240 107),Z7158,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3428,(R Z7755 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z649,Z5266,Z649,Z649⟩,⟨Z1464,Z6744,Z1464,Z1464⟩,⟨Z2560,Z7300,Z2560,Z2560⟩,(R Z3927 u100 100)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4439,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z894 84),Z5463,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1820,(R Z6907 u28 28),Z1820,Z1820⟩,⟨Z2859,Z7487,Z2859,Z2859⟩⟩,⟨⟨(R u7 Z312 7),(R Z4811 u76 76),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1088,(R (R Z5612 u42 42) u106 106),Z1088,Z1088⟩,⟨(R u71 Z2022 71),Z7017,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3211,(R Z7654 u95 95),Z3211,Z3211⟩⟩,⟨⟨(R Z462 u42 42),Z4985,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u121 Z1271 121),(R (R Z5774 u42 42) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u110 Z2325 110),Z7203,(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨Z3503,(R Z7783 u95 95),Z3503,Z3503⟩⟩,⟨⟨(R u110 Z687 110),Z5305,(R u110 Z687 110),(R u110 Z687 110)⟩,⟨Z1559,Z6795,Z1559,Z1559⟩,⟨(R u116 Z2643 116),(R Z7343 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩,(R Z4019 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4560 u42 42) u106 106),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z943,Z5498,Z943,Z943⟩,⟨Z1903,Z6929,Z1903,Z1903⟩,⟨Z2888,(R Z7532 u95 95),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4838 u76 76) u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1137 7),Z5652,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2072,Z7055,Z2072,Z2072⟩,⟨Z3322,(R Z7696 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R Z518 u43 43),Z5031,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R (R Z1339 u94 94) u122 122),Z5824,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R Z2427 u43 43),Z7244,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3610,Z7837,Z3610,Z3610⟩⟩,⟨⟨(R u7 Z725 7),(R Z5359 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1649,Z6833,Z1649,Z1649⟩,⟨(R u116 (R u84 Z2696 84) 116),Z7384,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4263,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z806 u76 76) u112 112),Z5418,(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1712,Z6863,Z1712,Z1712⟩,⟨(R (R Z2766 u118 118) u125 125),(R (R Z7444 u28 28) u95 95),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4716,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1013 84),Z5539,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1954,Z6968,Z1954,Z1954⟩,⟨(R u121 Z2961 121),(R (R Z7588 u28 28) u95 95),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4878 u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1203 u20 20),(R Z5699 u100 100),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u107 Z2225 107),(R (R Z7128 u28 28) u95 95),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3388,(R (R Z7740 u28 28) u95 95),Z3388,Z3388⟩⟩,⟨⟨Z620,Z5234,Z620,Z620⟩,⟨Z1424,Z6716,Z1424,Z1424⟩,⟨(R u57 Z2524 57),Z7279,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4371,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z853 65),Z5442,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1768,(R Z6892 u95 95),Z1768,Z1768⟩,⟨Z2842,Z7462,Z2842,Z2842⟩⟩,⟨⟨Z293,(R (R (R Z4774 u42 42) u76 76) u106 106),Z293,Z293⟩,⟨Z1058,Z5586,Z1058,Z1058⟩,⟨(R u7 Z1993 7),(R Z6996 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3057 121),Z7613,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4952,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1226 84),Z5739,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u48 Z2260 48),Z7169,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3445,(R Z7762 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z653,(R (R Z5273 u42 42) u106 106),Z653,Z653⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6758,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),Z7308,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩,(R Z3988 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4468,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z903 84),(R (R Z5469 u42 42) u106 106),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1827,Z6917,Z1827,Z1827⟩,⟨Z2864,Z7506,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4816 u42 42) u76 76) u106 106),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1103,(R (R Z5616 u42 42) u106 106),Z1103,Z1103⟩,⟨(R u48 Z2032 48),Z7023,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),Z7667,(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z483,(R (R (R Z4992 u42 42) u100 100) u106 106),Z483,Z483⟩,⟨(R u121 Z1279 121),(R (R Z5778 u42 42) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2339,Z7211,Z2339,Z2339⟩,⟨Z3519,(R Z7791 u95 95),Z3519,Z3519⟩⟩,⟨⟨(R u110 Z696 110),(R (R Z5317 u42 42) u106 106),(R u110 Z696 110),(R u110 Z696 110)⟩,⟨Z1565,Z6810,Z1565,Z1565⟩,⟨(R u116 Z2647 116),Z7350,(R u116 Z2647 116),(R u116 Z2647 116)⟩,(R Z4041 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4573 u42 42) u106 106),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z952 84),Z5505,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1919,(R Z6936 u28 28),Z1919,Z1919⟩,⟨(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),Z7540,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4845 u76 76) u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1145 7),(R Z5662 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2080 u112 112),Z7060,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨Z3351,(R Z7701 u95 95),Z3351,Z3351⟩⟩,⟨⟨(R Z540 u76 76),Z5048,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1358,Z5832,Z1358,Z1358⟩,⟨(R u107 Z2446 107),(R Z7250 u28 28),(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3633⟩,⟨⟨(R u71 Z742 71),Z5370,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),(R Z6840 u28 28),(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨(R u116 Z2703 116),Z7389,(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4300,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z810 u76 76) u112 112),Z5425,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1725,Z6869,Z1725,Z1725⟩,⟨Z2825,(R Z7448 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z247,(R Z4736 u76 76),Z247,Z247⟩,⟨(R u84 Z1017 84),(R (R Z5547 u42 42) u106 106),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u110 Z1961 110),Z6978,(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨Z3018,(R Z7592 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z386,(R Z4896 u76 76),Z386,Z386⟩,⟨(R u84 Z1209 84),(R Z5705 u100 100),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u107 Z2232 107),(R Z7132 u28 28),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3415,(R Z7744 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z628,(R Z5247 u100 100),Z628,Z628⟩,⟨(R u84 Z1431 84),(R Z6721 u28 28),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u121 Z2541 121),Z7286,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4411,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z864,(R Z5450 u100 100),Z864,Z864⟩,⟨Z1788,Z6896,Z1788,Z1788⟩,⟨Z2850,Z7468,Z2850,Z2850⟩⟩,⟨⟨Z297,(R Z4782 u76 76),Z297,Z297⟩,⟨Z1072,(R Z5594 u100 100),Z1072,Z1072⟩,⟨(R u71 Z2007 71),(R Z7001 u95 95),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3071,Z7623,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z431 65),Z4965,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1235,Z5750,Z1235,Z1235⟩,⟨Z2295,Z7177,Z2295,Z2295⟩,⟨Z3470,(R Z7772 u95 95),Z3470,Z3470⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5286,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),Z6772,(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7321,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,(R Z3996 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4475 u42 42) u100 100) u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z908,Z5482,Z908,Z908⟩,⟨Z1836,Z6921,Z1836,Z1836⟩,⟨Z2869,Z7516,Z2869,Z2869⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4826 u76 76) u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1123 u94 94),Z5630,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u48 Z2038 48),Z7033,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R (R Z3259 u95 95) u125 125) u128 128),Z7678,(R (R (R Z3259 u95 95) u125 125) u128 128),(R (R (R Z3259 u95 95) u125 125) u128 128)⟩⟩,⟨⟨(R (R Z490 u76 76) u106 106),(R (R Z5013 u42 42) u106 106),(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R Z5782 u42 42) u106 106),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u126 (R u110 Z2394 110) 126),Z7221,(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,⟨Z3545,Z7808,Z3545,Z3545⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5330 u42 42) u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1578,Z6814,Z1578,Z1578⟩,⟨Z2655,(R Z7355 u28 28),Z2655,Z2655⟩,Z4056⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4579 u42 42) u106 106),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5511 u42 42) u106 106),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1923,Z6940,Z1923,Z1923⟩,⟨(R u116 Z2923 116),Z7547,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4849 u42 42) u76 76) u106 106),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1158 71),(R (R (R Z5668 u42 42) u100 100) u106 106),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2100 57),(R Z7072 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3357,Z7713,Z3357,Z3357⟩⟩,⟨⟨Z551,Z5194,Z551,Z551⟩,⟨Z1369,Z5858,Z1369,Z1369⟩,⟨(R u48 Z2463 48),(R Z7254 u28 28),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3644⟩,⟨⟨Z758,(R (R Z5377 u42 42) u106 106),Z758,Z758⟩,⟨(R u1 Z1666 1),(R Z6844 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 (R Z2713 u100 100) 116),Z7405,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,Z4203⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4216 u42 42) u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u48 Z774 48),Z5391,(R u48 Z774 48),(R u48 Z774 48)⟩,⟨(R u65 Z1695 65),(R Z6850 u95 95),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z7428,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u84 Z179 84),(R (R Z4587 u42 42) u106 106),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5521 u100 100),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1937,Z6953,Z1937,Z1937⟩,⟨(R u57 Z2945 57),(R Z7568 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4862 u42 42) u76 76) u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1174 71),(R Z5682 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2216 107),Z7078,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨Z3376,Z7727,Z3376,Z3376⟩⟩,⟨⟨Z561,Z5209,Z561,Z561⟩,⟨(R Z1389 u95 95),Z5866,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176),Z7268,(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4320,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z823 1),(R Z5431 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1759 u100 100) u106 106),Z6885,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨Z2832,(R Z7454 u95 95),Z2832,Z2832⟩⟩,⟨⟨Z272,(R Z4746 u76 76),Z272,Z272⟩,⟨Z1044,Z5574,Z1044,Z1044⟩,⟨Z1977,Z6987,Z1977,Z1977⟩,⟨(R u57 Z3031 57),(R Z7598 u95 95),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u1 Z396 1),Z4929,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1217,(R (R Z5713 u42 42) u106 106),Z1217,Z1217⟩,⟨(R u107 Z2237 107),Z7148,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3424,(R Z7751 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z644,(R Z5257 u100 100),Z644,Z644⟩,⟨Z1447,Z6733,Z1447,Z1447⟩,⟨(R u121 Z2550 121),(R Z7297 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4422 u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z887 u20 20),Z5458,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u107 Z1808 107),Z6903,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2855,Z7479,Z2855,Z2855⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4801 u76 76) u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1077,Z5606,Z1077,Z1077⟩,⟨(R u71 Z2018 71),Z7010,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u116 Z3105 116),(R Z7646 u28 28),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z452,(R Z4979 u100 100),Z452,Z452⟩,⟨(R u121 Z1265 121),(R (R Z5765 u42 42) u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z7195,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3498,(R Z7778 u95 95),Z3498,Z3498⟩⟩,⟨⟨(R u110 Z682 110),Z5300,(R u110 Z682 110),(R u110 Z682 110)⟩,⟨Z1555,Z6788,Z1555,Z1555⟩,⟨(R (R Z2635 u52 52) u179 179),Z7337,(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩,(R (R (R Z4010 u42 42) u76 76) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4548,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z938 u20 20),Z5487,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1894,Z6926,Z1894,Z1894⟩,⟨Z2876,(R Z7525 u28 28),Z2876,Z2876⟩⟩,⟨⟨(R u71 Z328 71),(R Z4835 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1129,Z5646,Z1129,Z1129⟩,⟨(R u48 Z2050 48),Z7047,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3318,(R Z7692 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z514,(R (R Z5019 u42 42) u106 106),Z514,Z514⟩,⟨Z1328,(R (R Z5787 u42 42) u106 106),Z1328,Z1328⟩,⟨(R u48 Z2409 48),Z7241,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3606,Z7823,Z3606,Z3606⟩⟩,⟨⟨(R u7 Z720 7),(R Z5352 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z6829 u28 28),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2665,Z7373,Z2665,Z2665⟩,(R (R Z4082 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4244,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z787,Z5413,Z787,Z787⟩,⟨(R u65 Z1703 65),Z6856,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2758,Z7437,Z2758,Z2758⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4641,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1010 84),(R Z5530 u100 100),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z6961 u28 28),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2955 121),Z7582,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4866 u42 42) u76 76) u106 106),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1196,(R Z5695 u100 100),Z1196,Z1196⟩,⟨(R u107 Z2222 107),Z7112,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3384,(R (R Z7735 u28 28) u95 95),Z3384,Z3384⟩⟩,⟨⟨Z609,Z5221,Z609,Z609⟩,⟨(R Z1393 u95 95),Z5872,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u57 Z2515 57),Z7275,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4364,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z847 65),Z5438,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1764 u100 100) u106 106),Z6889,(R (R Z1764 u100 100) u106 106),(R (R Z1764 u100 100) u106 106)⟩,⟨Z2838,(R Z7458 u95 95),Z2838,Z2838⟩⟩,⟨⟨Z290,(R Z4750 u76 76),Z290,Z290⟩,⟨Z1051,Z5580,Z1051,Z1051⟩,⟨(R u7 Z1987 7),(R Z6993 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3048 121),Z7607,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4944,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1223,Z5726,Z1223,Z1223⟩,⟨(R u107 Z2241 107),Z7160,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3430,(R Z7756 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z650,(R (R Z5269 u42 42) u106 106),Z650,Z650⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6753,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),Z7301,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩,Z3931⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4447,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z899,(R (R Z5465 u42 42) u106 106),Z899,Z899⟩,⟨Z1822,Z6910,Z1822,Z1822⟩,⟨Z2860,(R Z7491 u28 28),Z2860,Z2860⟩⟩,⟨⟨(R u7 Z315 7),(R Z4812 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R Z5613 u42 42) u106 106),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2023 71),Z7018,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3231,(R Z7655 u95 95),Z3231,Z3231⟩⟩,⟨⟨(R Z464 u42 42),Z4986,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u121 Z1274 121),(R (R Z5775 u42 42) u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u110 Z2330 110),Z7204,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3505,(R Z7784 u95 95),Z3505,Z3505⟩⟩,⟨⟨Z689,Z5310,Z689,Z689⟩,⟨Z1560,(R Z6796 u28 28),Z1560,Z1560⟩,⟨(R u116 Z2644 116),Z7346,(R u116 Z2644 116),(R u116 Z2644 116)⟩,(R Z4020 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4565 u42 42) u106 106),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z945 84),Z5501,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1905,Z6931,Z1905,Z1905⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R Z7533 u95 95),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R (R Z4839 u42 42) u76 76) u100 100) u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1139 7),(R (R (R Z5653 u42 42) u100 100) u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2077 u100 100) u112 112),Z7056,(R (R Z2077 u100 100) u112 112),(R (R Z2077 u100 100) u112 112)⟩,⟨Z3323,(R Z7697 u95 95),Z3323,Z3323⟩⟩,⟨⟨(R Z519 u43 43),Z5033,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R Z1340 u94 94) u122 122),Z5825,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R u107 Z2439 107),Z7247,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3611,Z7841,Z3611,Z3611⟩⟩,⟨⟨(R u71 Z733 71),(R Z5360 u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1653 u94 94) u95 95),Z6834,(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,⟨(R u116 Z2697 116),Z7385,(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4267 u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z807 u76 76) u112 112),(R Z5419 u100 100),(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨Z1713,Z6864,Z1713,Z1713⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7445 u28 28),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4722,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5540,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u110 Z1955 110),(R Z6972 u28 28),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R u121 Z2962 121),(R Z7589 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4879 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1205 u20 20),(R Z5701 u100 100),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u107 Z2226 107),(R Z7129 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3390,(R Z7741 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z621,(R Z5235 u100 100),Z621,Z621⟩,⟨(R u84 Z1425 84),Z6717,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u57 Z2525 57),Z7280,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4376 u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z854 65),(R Z5443 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1771,Z6893,Z1771,Z1771⟩,⟨Z2843,Z7463,Z2843,Z2843⟩⟩,⟨⟨Z294,(R Z4776 u76 76),Z294,Z294⟩,⟨Z1064,(R Z5587 u100 100),Z1064,Z1064⟩,⟨(R u7 Z1995 7),(R Z6997 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7614,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4953,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1227 84),Z5740,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u48 Z2261 48),Z7173,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3446,(R Z7769 u95 95),Z3446,Z3446⟩⟩,⟨⟨Z654,(R (R Z5274 u42 42) u106 106),Z654,Z654⟩,⟨Z1490,Z6760,Z1490,Z1490⟩,⟨(R u116 Z2589 116),Z7309,(R u116 Z2589 116),(R u116 Z2589 116)⟩,(R Z3990 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4471 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z904 84),(R (R Z5470 u42 42) u106 106),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1829,Z6918,Z1829,Z1829⟩,⟨Z2865,Z7508,Z2865,Z2865⟩⟩,⟨⟨(R u71 Z319 71),(R Z4822 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1105,Z5626,Z1105,Z1105⟩,⟨Z2033,Z7024,Z2033,Z2033⟩,⟨(R (R (R Z3235 u61 61) u64 64) u191 191),Z7673,(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R Z487 u76 76),(R Z4994 u100 100),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u121 Z1280 121),(R (R Z5779 u42 42) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2347 u125 125),Z7216,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3521,(R Z7793 u95 95),Z3521,Z3521⟩⟩,⟨⟨(R Z699 u94 94),Z5319,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1566,Z6811,Z1566,Z1566⟩,⟨(R u116 Z2649 116),Z7352,(R u116 Z2649 116),(R u116 Z2649 116)⟩,(R Z4042 u76 76)⟩⟩,⟨⟨⟨Z141,(R (R Z4575 u42 42) u106 106),Z141,Z141⟩,⟨Z969,Z5506,Z969,Z969⟩,⟨Z1920,(R Z6937 u95 95),Z1920,Z1920⟩,⟨(R u116 Z2910 116),Z7542,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4846 u76 76) u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1146 7),(R (R (R Z5664 u42 42) u100 100) u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2081 u100 100) u112 112),Z7061,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨Z3352,Z7707,Z3352,Z3352⟩⟩,⟨⟨Z547,Z5049,Z547,Z547⟩,⟨Z1359,Z5833,Z1359,Z1359⟩,⟨(R Z2451 u112 112),(R Z7251 u28 28),(R Z2451 u112 112),(R Z2451 u112 112)⟩,Z3639⟩,⟨⟨(R u71 Z746 71),Z5371,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z6841 u28 28),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u116 (R u84 Z2705 84) 116),Z7391,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,Z4191⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4303,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z811,Z5426,Z811,Z811⟩,⟨(R Z1734 u42 42),Z6871,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2826,(R Z7449 u28 28),Z2826,Z2826⟩⟩,⟨⟨Z267,(R Z4737 u76 76),Z267,Z267⟩,⟨Z1023,(R (R Z5548 u42 42) u106 106),Z1023,Z1023⟩,⟨Z1963,(R Z6982 u28 28),Z1963,Z1963⟩,⟨(R u57 Z3019 57),(R Z7593 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z387,(R Z4899 u76 76),Z387,Z387⟩,⟨Z1210,(R Z5706 u100 100),Z1210,Z1210⟩,⟨(R u107 Z2233 107),(R Z7134 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3417,(R Z7745 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z631,(R (R (R Z5248 u42 42) u100 100) u106 106),Z631,Z631⟩,⟨Z1433,Z6724,Z1433,Z1433⟩,⟨(R u121 Z2542 121),Z7289,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4412,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z869,(R Z5451 u100 100),Z869,Z869⟩,⟨(R Z1789 u43 43),Z6897,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2851,Z7470,Z2851,Z2851⟩⟩,⟨⟨Z298,(R Z4783 u76 76),Z298,Z298⟩,⟨Z1073,(R Z5596 u100 100),Z1073,Z1073⟩,⟨(R u71 Z2010 71),(R Z7003 u95 95),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R Z7634 u95 95),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z436,Z4966,Z436,Z436⟩,⟨(R u57 Z1239 57),Z5751,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2310,(R Z7178 u28 28),Z2310,Z2310⟩,⟨Z3471,(R Z7773 u95 95),Z3471,Z3471⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5287,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),Z6773,(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,⟨Z2613,(R Z7322 u28 28),Z2613,Z2613⟩,(R Z3998 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4476 u42 42) u100 100) u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z909,Z5483,Z909,Z909⟩,⟨(R (R Z1839 u52 52) u164 164),(R Z6922 u28 28),(R (R Z1839 u52 52) u164 164),(R (R Z1839 u52 52) u164 164)⟩,⟨Z2872,Z7518,Z2872,Z2872⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4828 u42 42) u76 76) u106 106),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5641,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u48 Z2041 48),Z7035,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R (R Z3260 u95 95) u125 125) u128 128),(R (R Z7688 u28 28) u95 95),(R (R (R Z3260 u95 95) u125 125) u128 128),(R (R (R Z3260 u95 95) u125 125) u128 128)⟩⟩,⟨⟨(R Z491 u106 106),(R (R Z5015 u42 42) u106 106),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R Z5783 u42 42) u106 106),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R u110 (R Z2396 u106 106) 110) u112 112),Z7223,(R (R u110 (R Z2396 u106 106) 110) u112 112),(R (R u110 (R Z2396 u106 106) 110) u112 112)⟩,⟨Z3546,Z7818,Z3546,Z3546⟩⟩,⟨⟨(R u7 Z713 7),Z5338,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1579,Z6818,Z1579,Z1579⟩,⟨Z2656,(R Z7356 u28 28),Z2656,Z2656⟩,Z4059⟩⟩,⟨⟨⟨Z163,(R (R Z4581 u42 42) u106 106),Z163,Z163⟩,⟨(R u84 Z1001 84),Z5513,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1924,Z6942,Z1924,Z1924⟩,⟨(R (R Z2928 u118 118) u128 128),Z7548,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4853 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1161 71),(R (R (R Z5669 u42 42) u100 100) u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2102 57),(R Z7073 u95 95),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3359,Z7714,Z3359,Z3359⟩⟩,⟨⟨Z553,(R Z5196 u100 100),Z553,Z553⟩,⟨Z1370,Z5861,Z1370,Z1370⟩,⟨(R u48 Z2472 48),(R Z7258 u95 95),(R u48 Z2472 48),(R u48 Z2472 48)⟩,Z3645⟩,⟨⟨Z761,(R (R Z5378 u42 42) u106 106),Z761,Z761⟩,⟨(R u1 Z1672 1),(R Z6845 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2719,Z7407,Z2719,Z2719⟩,(R Z4205 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32759 ok32759)
