import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s25598 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8855419025868775440412) (lf 90117) (lf 90117)) (node (lf 101166211170440) (lf 8855473093253559795784) (lf 101166211170440) (lf 101166211170440)) (node (lf 47834326425623) (lf 999900282413105174) (lf 47834326425623) (lf 47834326425623)) (lf 3244337)) (node (node (lf 112161730035853) (lf 819754092523339828) (lf 112161730035853) (lf 112161730035853)) (node (lf 1482805) (lf 9150639022727563657306) (lf 1482805) (lf 1482805)) (node (lf 15504007363) (lf 936836688792551456) (lf 15504007363) (lf 15504007363)) (lf 1080963973643681803)) (node (node (lf 13745439023113) (lf 837769592020877366) (lf 13745439023113) (lf 13745439023113)) (node (lf 97926090784102505085681668) (lf 7969930263337716285448) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1957999) (lf 104465013997610) (lf 1957999) (lf 1957999)) (lf 94563771711512)) (node (node (lf 1335331) (lf 1053944574500323386) (lf 1335331) (lf 1335331)) (node (lf 44535388921869) (lf 972854491232108556) (lf 44535388921869) (lf 44535388921869)) (node (lf 8121139304) (lf 999917877283504216) (lf 8121139304) (lf 8121139304)) (lf 1117012562409111576))) (node (node (node (lf 1597603) (lf 8855247897879028072492) (lf 1597603) (lf 1597603)) (node (lf 128655344099490) (lf 9150611993433217990732) (lf 128655344099490) (lf 128655344099490)) (node (lf 5973286937) (lf 8191120065332397817882) (lf 5973286937) (lf 5973286937)) (lf 3211601)) (node (node (lf 5435957257) (lf 918833285130879028) (lf 5435957257) (lf 5435957257)) (node (lf 105015777091763) (lf 7969660047360073564168) (lf 105015777091763) (lf 105015777091763)) (node (lf 15369781412) (lf 8781650066171335786528) (lf 15369781412) (lf 15369781412)) (lf 128649974513675)) (node (node (lf 10537361555) (lf 9150485880549023481910) (lf 10537361555) (lf 10537361555)) (node (lf 1646665) (lf 7305577262904345001996) (lf 1646665) (lf 1646665)) (node (lf 16108085478) (lf 111063426596938) (lf 16108085478) (lf 16108085478)) (lf 100061329932312)) (node (node (lf 1351717) (lf 1080976068271767616) (lf 1351717) (lf 1351717)) (node (lf 5302214727) (lf 855771900062990356) (lf 5302214727) (lf 5302214727)) (node (lf 3195139) (lf 118754235842628) (lf 3195139) (lf 3195139)) (lf 810733699129049116))) (node (node (node (lf 11074117765) (lf 7527172396562072010796) (lf 11074117765) (lf 11074117765)) (node (lf 95119165653132) (lf 8486529211176512684116) (lf 95119165653132) (lf 95119165653132)) (node (lf 122610245001371) (lf 8781650062872800903194) (lf 122610245001371) (lf 122610245001371)) (lf 126450682494987)) (node (node (lf 12013756563) (lf 918833285802065972) (lf 12013756563) (lf 12013756563)) (node (lf 3959832618) (lf 8191075019440519381000) (lf 3959832618) (lf 3959832618)) (node (lf 1108016365720846502) (lf 972867685371641892) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 125351037157387)) (node (node (lf 17594132414476) (lf 1080963973643943990) (lf 17594132414476) (lf 17594132414476)) (node (lf 57729259970569) (lf 828750301761896460) (lf 57729259970569) (lf 57729259970569)) (node (lf 974947) (lf 1071965575314260038) (lf 974947) (lf 974947)) (lf 5771886616)) (node (node (lf 15369347237) (lf 1053962166686400576) (lf 15369347237) (lf 15369347237)) (node (lf 16107839692) (lf 101165002424340) (lf 16107839692) (lf 16107839692)) (node (lf 3162383) (lf 8781650096957661364312) (lf 3162383) (lf 3162383)) (lf 8412553052910864777244))) (node (node (node (lf 221195) (lf 9150539918246993887276) (lf 221195) (lf 221195)) (node (lf 1466419) (lf 1053967664244621398) (lf 1466419) (lf 1466419)) (node (lf 6376071201) (lf 792721502327144480) (lf 6376071201) (lf 6376071201)) (lf 94563771711499)) (node (node (lf 117110136348821) (lf 1116991671688151092) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362469408) (lf 936853185225162760) (lf 4362469408) (lf 4362469408)) (node (lf 13282160193960349040712) (lf 972881984257458214) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 85766202163224)) (node (node (lf 1269911) (lf 1080966172667019322) (lf 1269911) (lf 1269911)) (node (lf 58829040083011) (lf 8191120057635816423436) (lf 58829040083011) (lf 58829040083011)) (node (lf 8121147495) (lf 118760007204932) (lf 8121147495) (lf 8121147495)) (lf 1035940071326973976)) (node (node (lf 15503646887) (lf 8412670170690432434248) (lf 15503646887) (lf 15503646887)) (node (lf 46734814781461) (lf 8191327227616722354196) (lf 46734814781461) (lf 46734814781461)) (lf 3277083) (lf 8633995046589074866204)))) (node (node (node (node (lf 155659) (lf 8855473069064303984668) (lf 155659) (lf 155659)) (node (lf 58827026571307) (lf 9150666034429723279432) (lf 58827026571307) (lf 58827026571307)) (node (lf 5973401685) (lf 972881983183716374) (lf 5973401685) (lf 5973401685)) (lf 3227973)) (node (node (lf 647185) (lf 819754093999734836) (lf 647185) (lf 647185)) (node (lf 3557064724) (lf 9150621013826612281444) (lf 3557064724) (lf 3557064724)) (node (lf 8634112179769926238370) (lf 7969885240535582031904) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 102260353220619)) (node (node (lf 48929945346057) (lf 954863182198341686) (lf 48929945346057) (lf 48929945346057)) (node (lf 1630279) (lf 972852293282758664) (lf 1630279) (lf 1630279)) (node (lf 7584211047) (lf 8191327239711350259754) (lf 7584211047) (lf 7584211047)) (lf 1053936877918584856)) (node (node (lf 6644080675) (lf 8855464078357723643962) (lf 6644080675) (lf 6644080675)) (node (lf 43985633099788) (lf 909804097522712588) (lf 43985633099788) (lf 43985633099788)) (node (lf 16712130745) (lf 1071978769856446558) (lf 16712130745) (lf 16712130745)) (lf 1117018059967332376))) (node (node (node (lf 1409359877) (lf 819749695953223724) (lf 1409359877) (lf 1409359877)) (node (lf 24741897609229) (lf 9150639015030982262860) (lf 24741897609229) (lf 24741897609229)) (node (lf 136354006204616) (lf 909828290133966874) (lf 136354006204616) (lf 136354006204616)) (lf 3309929)) (node (node (lf 1204243) (lf 1035926877187342388) (lf 1204243) (lf 1204243)) (node (lf 7010591510958326464662) (lf 855766401699463176) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 61029942616103) (lf 828755800930730020) (lf 61029942616103) (lf 61029942616103)) (lf 1026930672914726923)) (node (node (lf 120407060603027) (lf 8855355989767643299894) (lf 120407060603027) (lf 120407060603027)) (node (lf 40136939708425) (lf 8191020978444014092300) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856913457) (lf 12752191592) (lf 62129856913457) (lf 62129856913457)) (lf 1080963973643681816)) (node (node (lf 10773132750418740527108) (lf 1035944469373550656) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 7449731143) (lf 7969714097152671875092) (lf 7449731143) (lf 7449731143)) (node (lf 3326211) (lf 936857581124190278) (lf 3326211) (lf 3326211)) (lf 810733700605444124))) (node (node (node (lf 188423) (lf 918828887755554860) (lf 188423) (lf 188423)) (node (lf 7449485359) (lf 8634112170965712289876) (lf 7449485359) (lf 7449485359)) (node (lf 122060489179290) (lf 8191093047033168429088) (lf 122060489179290) (lf 122060489179290)) (lf 774704900767711243)) (node (node (lf 29139004465171) (lf 9150503893848021368884) (lf 29139004465171) (lf 29139004465171)) (node (lf 105015911276715) (lf 7969741112153366380552) (lf 105015911276715) (lf 105015911276715)) (node (lf 9076870067985174806694) (lf 828759099599880230) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 1026940568519524363)) (node (node (lf 88521223397517) (lf 8486529194683838267446) (lf 88521223397517) (lf 88521223397517)) (node (lf 57730333745161) (lf 8191075021639542636556) (lf 57730333745161) (lf 57730333745161)) (node (lf 811059) (lf 972891881070067792) (lf 811059) (lf 811059)) (lf 131948912050200)) (node (node (lf 99517413499013) (lf 1080989262411497536) (lf 99517413499013) (lf 99517413499013)) (node (lf 6107603027) (lf 999900282278887444) (lf 6107603027) (lf 6107603027)) (lf 3293455) (lf 900805692213428252))) (node (node (node (lf 42333143932933) (lf 1053936877918928940) (lf 42333143932933) (lf 42333143932933)) (node (lf 3557187603) (lf 1080990361923141718) (lf 3557187603) (lf 3557187603)) (node (lf 6308954144) (lf 891813892027105312) (lf 6308954144) (lf 6308954144)) (lf 1080958476085460999)) (node (node (lf 954862087519248530) (lf 9150566944242804670516) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 5033746499) (lf 891787497708224520) (lf 5033746499) (lf 5033746499)) (node (lf 61030076604459) (lf 7969885243834116915238) (lf 61030076604459) (lf 61030076604459)) (lf 85767678558232)) (node (node (lf 1826967) (lf 8855337977568157040698) (lf 1826967) (lf 1826967)) (node (lf 99740291233317385788735498) (lf 101164465553420) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974935) (lf 936857586895552582) (lf 974935) (lf 974935)) (lf 1026937269984591896)) (node (node (lf 12416508069) (lf 9150539933640156676168) (lf 12416508069) (lf 12416508069)) (node (lf 46734747664404) (lf 855771900197208086) (lf 46734747664404) (lf 46734747664404)) (lf 3195173) (lf 8412670146501176623132)))) (node (node (node (node (lf 548883) (lf 810742495222071340) (lf 548883) (lf 548883)) (node (lf 102815948431523) (lf 8634031101774372962380) (lf 102815948431523) (lf 102815948431523)) (node (lf 8120901719) (lf 7969930271034297679894) (lf 8120901719) (lf 8120901719)) (lf 3227975)) (node (node (lf 647215) (lf 8633895980591412068404) (lf 647215) (lf 647215)) (node (lf 101167217918100) (lf 9150639029324633423974) (lf 101167217918100) (lf 101167217918100)) (node (lf 57731139018789) (lf 8191264183819008819232) (lf 57731139018789) (lf 57731139018789)) (lf 1053944574500093963)) (node (node (lf 48930482233353) (lf 1035927976698970166) (lf 48930482233353) (lf 48930482233353)) (node (lf 98531217785703672605851654) (lf 5903624713299868942348) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449960495) (lf 909831590145245232) (lf 7449960495) (lf 7449960495)) (lf 1026919677798285336)) (node (node (lf 12013838499) (lf 9150620990736868098106) (lf 12013838499) (lf 12013838499)) (node (lf 114362968260748) (lf 7674521155976508391444) (lf 114362968260748) (lf 114362968260748)) (node (lf 7919747166) (lf 108858631045188) (lf 7919747166) (lf 7919747166)) (lf 1080992560946429976))) (node (node (node (lf 2483134469) (lf 837764094462738476) (lf 2483134469) (lf 2483134469)) (node (lf 24741830492172) (lf 1035944469373567060) (lf 24741830492172) (lf 24741830492172)) (node (lf 16644776136) (lf 936853186433122330) (lf 16644776136) (lf 16644776136)) (lf 3309935)) (node (node (lf 1812127763) (lf 7527172400960118521908) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651826838) (lf 7674539163777948139528) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 131407143526599) (lf 972878685588357156) (lf 131407143526599) (lf 131407143526599)) (lf 1053954470104891403)) (node (node (lf 120409073868947) (lf 8412670160794827784246) (lf 120409073868947) (lf 120409073868947)) (node (lf 57730333745223) (lf 6125012663782550487052) (lf 57730333745223) (lf 57730333745223)) (node (lf 62129789796400) (lf 114361557975108) (lf 62129789796400) (lf 62129789796400)) (lf 1026922976333217816)) (node (node (lf 10773348927599370608644) (lf 119852807929920) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 62127843418185) (lf 855774099086278676) (lf 62127843418185) (lf 62127843418185)) (node (lf 3260681) (lf 8781650087062056714310) (lf 3260681) (lf 3260681)) (lf 9150395794262824747036))) (node (node (node (lf 9739988966106397196292) (lf 8855355984270085161004) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1450033) (lf 9150639019429028773972) (lf 1450033) (lf 1450033)) (node (lf 6376087639) (lf 8191102054232423186464) (lf 6376087639) (lf 6376087639)) (lf 918820090991050763)) (node (node (lf 46732801187861) (lf 8634031088580233429044) (lf 46732801187861) (lf 46732801187861)) (node (lf 104466155454618) (lf 101164197117960) (lf 104466155454618) (lf 104466155454618)) (node (lf 66528037642343) (lf 909828290939273254) (lf 66528037642343) (lf 66528037642343)) (lf 1080989262411497483)) (node (node (lf 87971467575444) (lf 8855473083357955145782) (lf 87971467575444) (lf 87971467575444)) (node (lf 119311039013001) (lf 855775198061051916) (lf 119311039013001) (lf 119311039013001)) (node (lf 2023635) (lf 999917876880851032) (lf 2023635) (lf 2023635)) (lf 109956934729752)) (node (node (lf 8412526040113556504708) (lf 1080992560946430016) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14698586323) (lf 104463537602580) (lf 14698586323) (lf 14698586323)) (lf 3162391) (lf 1035913683047809052))) (node (node (node (lf 81000834017446539126980612) (lf 9150566939844758159404) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12148170915) (lf 1117024657037197398) (lf 12148170915) (lf 12148170915)) (node (lf 6913040483) (lf 101165808025632) (lf 6913040483) (lf 6913040483)) (lf 900818886352863239)) (node (node (lf 1237015) (lf 9150611980239078457396) (lf 1237015) (lf 1237015)) (node (lf 14161633475) (lf 999873890375729160) (lf 14161633475) (lf 14161633475)) (node (lf 58830449360938) (lf 999890383721447462) (lf 58830449360938) (lf 58830449360938)) (lf 1053928081825431576)) (node (node (lf 35736342732825) (lf 9150503897146556252218) (lf 35736342732825) (lf 35736342732825)) (node (lf 129207314768067) (lf 999900281742016524) (lf 129207314768067) (lf 129207314768067)) (node (lf 7986667575) (lf 1071965575716913222) (lf 7986667575) (lf 7986667575)) (lf 119852807929880)) (node (node (lf 12416508041) (lf 1053952271081717832) (lf 12416508041) (lf 12416508041)) (node (lf 118761551708308) (lf 828752501456273430) (lf 118761551708308) (lf 118761551708308)) (lf 3211559) (lf 9150539909450900865052)))) (node (node (node (node (lf 1335429) (lf 810742496698466348) (lf 1335429) (lf 1335429)) (node (lf 102266125508770) (lf 1035940071327055948) (lf 102266125508770) (lf 102266125508770)) (node (lf 8120901717) (lf 8191075029336124031002) (lf 8120901717) (lf 8120901717)) (lf 3162443)) (node (node (lf 3288473613) (lf 8412553066105004310580) (lf 3288473613) (lf 3288473613)) (node (lf 30239925518358) (lf 5903588682303826657288) (lf 30239925518358) (lf 30239925518358)) (node (lf 57181383196708) (lf 8191327234213792120864) (lf 57181383196708) (lf 57181383196708)) (lf 5771886603)) (node (node (lf 50031738724379) (lf 7822320307239519846454) (lf 50031738724379) (lf 50031738724379)) (node (lf 126457260597442) (lf 6493920523659648335884) (lf 126457260597442) (lf 126457260597442)) (node (lf 132507192090855) (lf 8191291214212866113584) (lf 132507192090855) (lf 132507192090855)) (lf 837769590141796376)) (node (node (lf 15235080355) (lf 109956934729792) (lf 15235080355) (lf 15235080355)) (node (lf 5436465227) (lf 7674539170375017906196) (lf 5436465227) (lf 5436465227)) (node (lf 2040049) (lf 972891874627551300) (lf 2040049) (lf 2040049)) (lf 774704902110019612))) (node (node (node (lf 9463472261) (lf 981879282807078956) (lf 9463472261) (lf 9463472261)) (node (lf 95119232770189) (lf 8412697198885266473044) (lf 95119232770189) (lf 95119232770189)) (node (lf 51683154083914) (lf 7969930273233320935450) (lf 51683154083914) (lf 51683154083914)) (lf 3219847)) (node (node (lf 12013707411) (lf 8633977045384704884788) (lf 12013707411) (lf 12013707411)) (node (lf 16711622839) (lf 828750301493461000) (lf 16711622839) (lf 16711622839)) (node (lf 135805726941351) (lf 972881984123240484) (lf 135805726941351) (lf 135805726941351)) (lf 1026937269984591883)) (node (node (lf 18143888236557) (lf 981884780365398070) (lf 18143888236557) (lf 18143888236557)) (node (lf 57729796874309) (lf 7453178237092054122508) (lf 57729796874309) (lf 57729796874309)) (node (lf 16175194289) (lf 936857586492899398) (lf 16175194289) (lf 16175194289)) (lf 1116994970222805016)) (node (node (lf 99517413499043) (lf 131948912230464) (lf 99517413499043) (lf 99517413499043)) (node (lf 132505178579145) (lf 7674593213570546450452) (lf 132505178579145) (lf 132505178579145)) (node (lf 3195149) (lf 972891875701358672) (lf 3195149) (lf 3195149)) (lf 8855256896282189807644))) (node (node (node (lf 9740205143287027277830) (lf 8412670155297269645356) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11216124826914795126800) (lf 1053962166686400598) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 778319) (lf 8191120068630932701216) (lf 778319) (lf 778319)) (lf 1080949679992307723)) (node (node (lf 117108525670547) (lf 1026919677798563892) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819316918) (lf 999900281473581064) (lf 12819316918) (lf 12819316918)) (node (lf 62129454227529) (lf 101166210678822) (lf 62129454227529) (lf 62129454227529)) (lf 1080992560946429963)) (node (node (lf 1319067) (lf 954865381221597242) (lf 1319067) (lf 1319067)) (node (lf 118760746303624) (lf 8781397853597086302220) (lf 118760746303624) (lf 118760746303624)) (node (lf 1728691) (lf 1071978769453793374) (lf 1728691) (lf 1728691)) (lf 1117002666804314136)) (node (node (lf 10847144907794593103878) (lf 8633995070778330677320) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14698569875) (lf 8191246162823429537812) (lf 14698569875) (lf 14698569875)) (lf 3326231) (lf 7822320292945868685340))) (node (node (node (lf 112711552966797) (lf 8855473077860397006892) (lf 112711552966797) (lf 112711552966797)) (node (lf 12282388627) (lf 9150612001129799385178) (lf 12282388627) (lf 12282388627)) (node (lf 15772459235) (lf 972881983854805024) (lf 15772459235) (lf 15772459235)) (lf 1080962874132037639)) (node (node (lf 10256777044238822162438) (lf 8855491096656953032756) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 55530505183301) (lf 8191246156226359771144) (lf 55530505183301) (lf 55530505183301)) (node (lf 129207851638955) (lf 999900283755282474) (lf 129207851638955) (lf 129207851638955)) (lf 837764092583575576)) (node (node (lf 4362346521) (lf 8634031091878768312378) (lf 4362346521) (lf 4362346521)) (node (lf 1053962173263995074) (lf 936853185493598220) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 136356019617974) (lf 972891881472720976) (lf 136356019617974) (lf 136356019617974)) (lf 131948912230424)) (node (node (lf 12416589961) (lf 8486529204579442917448) (lf 12416589961) (lf 12416589961)) (node (lf 52232775721031) (lf 104465953898518) (lf 52232775721031) (lf 52232775721031)) (lf 3195179) (lf 1116978477548617756))))) (node (node (node (node (node (lf 155653) (lf 8634103132980131954716) (lf 155653) (lf 155653)) (node (lf 101166882275464) (lf 9150620998433449492552) (lf 101166882275464) (lf 101166882275464)) (node (lf 52232641372183) (lf 101165136936982) (lf 52232641372183) (lf 52232641372183)) (lf 3350935)) (node (node (lf 918828892453707908) (lf 7379517383576880857140) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3557179428) (lf 9150666044325327929434) (lf 3557179428) (lf 3557179428)) (node (lf 15504007331) (lf 972865486348386336) (lf 15504007331) (lf 15504007331)) (lf 102258876825611)) (node (node (lf 48929945346069) (lf 8855274924974350483510) (lf 48929945346069) (lf 48929945346069)) (node (lf 97926681079912863791333380) (lf 8191291192222633558024) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129856929895) (lf 1071961176328224810) (lf 62129856929895) (lf 62129856929895)) (lf 981879282806915096)) (node (node (lf 2617548835) (lf 1116994970223034426) (lf 2617548835) (lf 2617548835)) (node (lf 42336231399437) (lf 7453376395475658784780) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121139288) (lf 118760007336024) (lf 8121139288) (lf 8121139288)) (lf 1035953265466703896))) (node (node (node (lf 106663500726404) (lf 9150395803058917769260) (lf 106663500726404) (lf 106663500726404)) (node (lf 1417261) (lf 8634112166567665778764) (lf 1417261) (lf 1417261)) (node (lf 8120901657) (lf 7674638252865355120666) (lf 8120901657) (lf 8120901657)) (lf 3244369)) (node (node (lf 3288604689) (lf 954862082686713908) (lf 3288604689) (lf 3288604689)) (node (lf 100617327796375) (lf 6051207670890045292552) (lf 100617327796375) (lf 100617327796375)) (node (lf 1876132) (lf 1071944679627227168) (lf 1876132) (lf 1876132)) (lf 131948912050187)) (node (node (lf 12550643867) (lf 7822338321638029361206) (lf 12550643867) (lf 12550643867)) (node (lf 44535120453701) (lf 7453151215494289850380) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040935654) (lf 114361961480272) (lf 16040935654) (lf 16040935654)) (lf 1026920777309929496)) (node (node (lf 55528894275619) (lf 1117004865827602496) (lf 55528894275619) (lf 55528894275619)) (node (lf 6375989323) (lf 720657308803399700) (lf 6375989323) (lf 6375989323)) (node (lf 3227907) (lf 122052770775108) (lf 3227907) (lf 3227907)) (lf 7379508363183486566428))) (node (node (node (lf 11074183301) (lf 900814489246040108) (lf 11074183301) (lf 11074183301)) (node (lf 96768634421388) (lf 8634103163766457532500) (lf 96768634421388) (lf 96768634421388)) (node (lf 120410684874907) (lf 828752502127362080) (lf 120410684874907) (lf 120410684874907)) (lf 131948911722507)) (node (node (lf 14161240211) (lf 8412634130898297126964) (lf 14161240211) (lf 14161240211)) (node (lf 3959832602) (lf 828752500516749320) (lf 3959832602) (lf 3959832602)) (node (lf 1071983720075411622) (lf 8191327236412815376420) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 126450683002891)) (node (node (lf 15944663597068) (lf 1116992771199778870) (lf 15944663597068) (lf 15944663597068)) (node (lf 57730333810761) (lf 855771899526119436) (lf 57730333810761) (lf 57730333810761)) (node (lf 974931) (lf 936859785516154954) (lf 974931) (lf 974931)) (lf 125351036977176)) (node (node (lf 12148056197) (lf 1080983764853276736) (lf 12148056197) (lf 12148056197)) (node (lf 16107839688) (lf 891813891221798932) (lf 16107839688) (lf 16107839688)) (node (lf 3211535) (lf 1071978764487688286) (lf 3211535) (lf 3211535)) (lf 8633913981795782049820))) (node (node (node (lf 352267) (lf 981879282807259180) (lf 352267) (lf 352267)) (node (lf 3691421747) (lf 1080989262411497558) (lf 3691421747) (lf 3691421747)) (node (lf 6376005665) (lf 8781442900588476366880) (lf 6376005665) (lf 6376005665)) (lf 981879282806915083)) (node (node (lf 117110136283269) (lf 8412697181293080428596) (lf 117110136283269) (lf 117110136283269)) (node (lf 1597507) (lf 972881982244192264) (lf 1597507) (lf 1597507)) (node (lf 13282196222757368004680) (lf 999903582021730342) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 900805692213133336)) (node (node (lf 1564827) (lf 1116994970222854202) (lf 1564827) (lf 1564827)) (node (lf 58829979623499) (lf 765688909446594572) (lf 58829979623499) (lf 58829979623499)) (node (lf 8121147479) (lf 122058542137412) (lf 8121147479) (lf 8121147479)) (lf 1080976068271767576)) (node (node (lf 127005875298467) (lf 8486457146985404858440) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933972254741) (lf 8781650059574266019860) (lf 48933972254741) (lf 48933972254741)) (lf 3326235) (lf 8855355975473992138780)))) (node (node (node (node (lf 286731) (lf 9150620974244193681436) (lf 286731) (lf 286731)) (node (lf 58827831877675) (lf 954875276960628812) (lf 58827831877675) (lf 58827831877675)) (node (lf 66526426882133) (lf 999903580947988502) (lf 66526426882133) (lf 66526426882133)) (lf 3342661)) (node (node (lf 385035) (lf 8043600170231632674868) (lf 385035) (lf 385035)) (node (lf 99517816152213) (lf 8855491123045232099428) (lf 99517816152213) (lf 99517816152213)) (node (lf 1876069) (lf 8191246169420499304480) (lf 1876069) (lf 1876069)) (lf 981886979388424203)) (node (node (lf 18143619751945) (lf 100061330014262) (lf 18143619751945) (lf 18143619751945)) (node (lf 56630687899719) (lf 999873891047030792) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129856897071) (lf 936849889374634032) (lf 62129856897071) (lf 62129856897071)) (lf 1080958476085461016)) (node (node (lf 2886000675) (lf 9150611983537613340730) (lf 2886000675) (lf 2886000675)) (node (lf 42336164282380) (lf 1071933684510949388) (lf 42336164282380) (lf 42336164282380)) (node (lf 16711884985) (lf 130854635290728) (lf 16711884985) (lf 16711884985)) (lf 1053968763756265496))) (node (node (node (lf 2483101701) (lf 8855256905078282829868) (lf 2483101701) (lf 2483101701)) (node (lf 26941055082509) (lf 9150666036628746534988) (lf 26941055082509) (lf 26941055082509)) (node (lf 14564360392) (lf 936849887898239002) (lf 14564360392) (lf 14564360392)) (lf 3342697)) (node (node (lf 1543675923) (lf 1053941275965259828) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925158) (lf 7674521149379438624776) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 57731273252903) (lf 828759099465662500) (lf 57731273252903) (lf 57731273252903)) (lf 112155958018059)) (node (node (lf 120409073885339) (lf 9150503894947532996662) (lf 120409073885339) (lf 120409073885339)) (node (lf 48933703852103) (lf 666609717644263436) (lf 48933703852103) (lf 48933703852103)) (node (lf 62129856716849) (lf 130854635896942) (lf 62129856716849) (lf 62129856716849)) (lf 1116992771199516696)) (node (node (lf 10773348927599370608674) (lf 1053958868151468096) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 7449862223) (lf 8191075026037589147668) (lf 7449862223) (lf 7449862223)) (node (lf 3178761) (lf 8191327255104513048646) (lf 3178761) (lf 3178761)) (lf 8412526031313100505116))) (node (node (node (lf 319495) (lf 8412634126500250615852) (lf 319495) (lf 319495)) (node (lf 3154468903) (lf 8855473099850629562452) (lf 3154468903) (lf 3154468903)) (node (lf 120410617757850) (lf 828753601639006240) (lf 120410617757850) (lf 120410617757850)) (lf 810733698323546123)) (node (node (lf 29139004497941) (lf 954862082821095476) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015911211163) (lf 7969759126551875895304) (lf 105015911211163) (lf 105015911211163)) (node (lf 62129454243941) (lf 104465954029606) (lf 62129454243941) (lf 62129454243941)) (lf 1035947767908483083)) (node (node (lf 86322065875085) (lf 8855464076158700388406) (lf 86322065875085) (lf 86322065875085)) (node (lf 119311039013063) (lf 828752500785184780) (lf 119311039013063) (lf 119311039013063)) (node (lf 679987) (lf 999913478834339920) (lf 679987) (lf 679987)) (lf 136347495432216)) (node (node (lf 125906229502117) (lf 1117018059967332416) (lf 125906229502117) (lf 125906229502117)) (node (lf 5704933395) (lf 104463537307668) (lf 5704933395) (lf 5704933395)) (lf 3178773) (lf 954848888547180572))) (node (node (node (lf 42334217805837) (lf 1080958476085805100) (lf 42334217805837) (lf 42334217805837)) (node (lf 3959873587) (lf 1117019159478976598) (lf 3959873587) (lf 3959873587)) (node (lf 6308888608) (lf 936849888300892192) (lf 6308888608) (lf 6308888608)) (lf 1080958476085461003)) (node (node (lf 954862087049461892) (lf 8486529193584326639668) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 13624729795) (lf 909801896486141960) (lf 13624729795) (lf 13624729795)) (node (lf 60480320979018) (lf 8191246172719034187814) (lf 60480320979018) (lf 60480320979018)) (lf 981870486713761816)) (node (node (lf 1827007) (lf 9150485882748046737466) (lf 1827007) (lf 1827007)) (node (lf 120410282221763) (lf 909828289194442764) (lf 120410282221763) (lf 120410282221763)) (node (lf 974903) (lf 972886383914582086) (lf 974903) (lf 974903)) (lf 1053958868151468056)) (node (node (lf 11208532105) (lf 981894675970048072) (lf 11208532105) (lf 11208532105)) (node (lf 48384216432660) (lf 7674566193072293806102) (lf 48384216432660) (lf 48384216432660)) (lf 3227941) (lf 8486457122796149047324)))) (node (node (node (node (lf 548899) (lf 7379508371979579588652) (lf 548899) (lf 548899)) (node (lf 129204227498147) (lf 8855392030659290234956) (lf 129204227498147) (lf 129204227498147)) (node (lf 5973401625) (lf 8191327228716233981974) (lf 5973401625) (lf 5973401625)) (lf 3260743)) (node (node (lf 9961593105863934033926) (lf 8855256909476329340980) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 99517749035156) (lf 9150666050922397696102) (lf 99517749035156) (lf 99517749035156)) (node (lf 57181383442500) (lf 8191291205416773091360) (lf 57181383442500) (lf 57181383442500)) (lf 1080966172666970119)) (node (node (lf 396330512580509704) (lf 1080963973643763766) (lf 396330512580509704) (lf 396330512580509704)) (node (lf 98531217821735768159698950) (lf 6051198665889813790732) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449927759) (lf 972881984928546864) (lf 7449927759) (lf 7449927759)) (lf 1035926877187244056)) (node (node (lf 15235063971) (lf 9150639005135377612858) (lf 15235063971) (lf 15235063971)) (node (lf 114362968260748) (lf 7969669061156398088212) (lf 114362968260748) (lf 114362968260748)) (node (lf 966766) (lf 936859778536783940) (lf 966766) (lf 966766)) (lf 1117021358502264856))) (node (node (node (lf 4630618117) (lf 900814488306450476) (lf 4630618117) (lf 4630618117)) (node (lf 26391299260428) (lf 1053958868151484500) (lf 26391299260428) (lf 26391299260428)) (node (lf 136354006204616) (lf 936833390257668122) (lf 136354006204616) (lf 136354006204616)) (lf 3342703)) (node (node (lf 5570224147) (lf 7822320306140008218676) (lf 5570224147) (lf 5570224147)) (node (lf 9076653868811560468630) (lf 7969687068957837836296) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 131407143526567) (lf 999900283352629284) (lf 131407143526567) (lf 131407143526567)) (lf 1080976068271767563)) (node (node (lf 981886983818403986) (lf 8486457137089800208438) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 48933166964745) (lf 6272586616372495335436) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129789599792) (lf 118759604551748) (lf 62129789599792) (lf 62129789599792)) (lf 1035930175722176536)) (node (node (lf 11611185315) (lf 125351037157440) (lf 11611185315) (lf 11611185315)) (node (lf 7583965261) (lf 7674584206371291693076) (lf 7583965261) (lf 7583965261)) (node (lf 3293449) (lf 936859780147445834) (lf 3293449) (lf 3293449)) (lf 7822239228152575868956))) (node (node (node (lf 79791760533807327459983364) (lf 9150503889449974857772) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 35737416622125) (lf 9150666041026793046100) (lf 35737416622125) (lf 35737416622125)) (node (lf 6376087631) (lf 747685506053357600) (lf 6376087631) (lf 6376087631)) (lf 981870486713761803)) (node (node (lf 83417800140907063963435012) (lf 8855392017465150701620) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 104466155389082) (lf 891813890416492552) (lf 104466155389082) (lf 104466155389082)) (node (lf 62129454243913) (lf 936849888703545382) (lf 62129454243913) (lf 62129454243913)) (lf 1053968763756265483)) (node (node (lf 87971467575436) (lf 9150620988537844842550) (lf 87971467575436) (lf 87971467575436)) (node (lf 118761216090310) (lf 7305658327697637818380) (lf 118761216090310) (lf 118761216090310)) (node (lf 2023603) (lf 118759604682840) (lf 2023603) (lf 2023603)) (lf 1026930672914726936)) (node (node (lf 1368103) (lf 1117021358502264896) (lf 1368103) (lf 1368103)) (node (lf 14295916739) (lf 936830091722784788) (lf 14295916739) (lf 14295916739)) (lf 3211543) (lf 1053928081825726492))) (node (node (node (lf 95118293049477) (lf 8486529189186280128556) (lf 95118293049477) (lf 95118293049477)) (node (lf 12148170899) (lf 8486529214475047567450) (lf 12148170899) (lf 12148170899)) (node (lf 7181475939) (lf 1071957877122252832) (lf 7181475939) (lf 7181475939)) (lf 900818886352863243)) (node (node (lf 47832447000599) (lf 8634112153373526245428) (lf 47832447000599) (lf 47832447000599)) (node (lf 15235375299) (lf 74773770567688) (lf 15235375299) (lf 15235375299)) (node (lf 131407411962059) (lf 8781650069469870669862) (lf 131407411962059) (lf 131407411962059)) (lf 1080949679992307736)) (node (node (lf 2214830105) (lf 954865381355978810) (lf 2214830105) (lf 2214830105)) (node (lf 119860459299010) (lf 104463000436748) (lf 119860459299010) (lf 119860459299010)) (node (lf 16712130791) (lf 936859785918808138) (lf 16712130791) (lf 16712130791)) (lf 125351037157400)) (node (node (lf 12416589989) (lf 1080973869248593992) (lf 12416589989) (lf 12416589989)) (node (lf 118761551708308) (lf 7969732112650693017622) (lf 118761551708308) (lf 118761551708308)) (lf 3227943) (lf 1026906483659030556)))) (node (node (node (node (lf 1597573) (lf 8043591158634331406380) (lf 1597573) (lf 1597573)) (node (lf 128654404575394) (lf 1080976068271849548) (lf 128654404575394) (lf 128654404575394)) (node (lf 5973385241) (lf 828753601236353050) (lf 5973385241) (lf 5973385241)) (lf 3195211)) (node (node (lf 5435957261) (lf 8633913994989921583156) (lf 5435957261) (lf 5435957261)) (node (lf 64874877435942) (lf 7969624018563054534664) (lf 64874877435942) (lf 64874877435942)) (node (lf 1876194) (lf 972865487422292000) (lf 1876194) (lf 1876194)) (lf 119852807749643)) (node (node (lf 10404224881745549475850) (lf 900819986804178998) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 126457260597442) (lf 828743704692031500) (lf 126457260597442) (lf 126457260597442)) (node (lf 131957436268774) (lf 999895881279586352) (lf 131957436268774) (lf 131957436268774)) (lf 100059853537304)) (node (node (lf 12013887651) (lf 1053952271081603136) (lf 12013887651) (lf 12013887651)) (node (lf 5436465223) (lf 6125039689778361270292) (lf 5436465223) (lf 5436465223)) (node (lf 2031856) (lf 999913472794427460) (lf 2031856) (lf 2031856)) (lf 8633850931400998748188))) (node (node (node (lf 10000343173) (lf 1035922479140831276) (lf 10000343173) (lf 10000343173)) (node (lf 96768634470564) (lf 8486484175180238897236) (lf 96768634470564) (lf 96768634470564)) (node (lf 51683154083866) (lf 8191291202118238208026) (lf 51683154083866) (lf 51683154083866)) (lf 94560952975371)) (node (node (lf 14161191059) (lf 8855337974269622157364) (lf 14161191059) (lf 14161191059)) (node (lf 16711622837) (lf 855771899257683976) (lf 16711622837) (lf 16711622837)) (node (lf 131407143297191) (lf 999903581887512612) (lf 131407143297191) (lf 131407143297191)) (lf 1053958868151468043)) (node (node (lf 15944730714125) (lf 1026920777310191670) (lf 15944730714125) (lf 15944730714125)) (node (lf 44535120437257) (lf 8191048000041778364428) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507191877809) (lf 972886383511928902) (lf 132507191877809) (lf 132507191877809)) (lf 109955995140120)) (node (node (lf 125905692565667) (lf 136347495612480) (lf 125905692565667) (lf 125905692565667)) (node (lf 131955422757064) (lf 855777397621211156) (lf 131955422757064) (lf 131955422757064)) (node (lf 3244301) (lf 999913473465630800) (lf 3244301) (lf 3244301)) (lf 9150404801462079504412))) (node (node (node (lf 13490004101) (lf 8486457131592242069548) (lf 13490004101) (lf 13490004101)) (node (lf 11216124835161333678096) (lf 1080983764853276758) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 6376087639) (lf 828759099197227040) (lf 6376087639) (lf 6376087639)) (lf 810742494416699403)) (node (node (lf 117110136283283) (lf 1035926877187522612) (lf 117110136283283) (lf 117110136283283)) (node (lf 532528) (lf 101164197412872) (lf 532528) (lf 532528)) (node (lf 66527500738633) (lf 1071957877524906022) (lf 66527500738633) (lf 66527500738633)) (lf 774704900767711256)) (node (node (lf 1319063) (lf 1026922976333267002) (lf 1319063) (lf 1319063)) (node (lf 972891882211819656) (lf 828755799320117260) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 135255098540210) (lf 130854232637544) (lf 135255098540210) (lf 135255098540210)) (lf 954875276826345496)) (node (node (lf 10847144912192639614982) (lf 8855355999663247949896) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 981901281160872082) (lf 7969930269934786052116) (lf 981901281160872082) (lf 981901281160872082)) (lf 3162395) (lf 8412616103305648078876))) (node (node (node (lf 94568470126724) (lf 9150620983040286703660) (lf 94568470126724) (lf 94568470126724)) (node (lf 12550824099) (lf 8855473103149164445786) (lf 12550824099) (lf 12550824099)) (node (lf 15369789635) (lf 999903581619077152) (lf 15369789635) (lf 15369789635)) (lf 1080962874132037643)) (node (node (lf 12282159251) (lf 9150639001836842729524) (lf 12282159251) (lf 12282159251)) (node (lf 55531042054213) (lf 891787499989942280) (lf 55531042054213) (lf 55531042054213)) (node (lf 130857656139978) (lf 104465013702698) (lf 130857656139978) (lf 130857656139978)) (lf 94562295316504)) (node (node (lf 4362346513) (lf 8855392020763685584954) (lf 4362346513) (lf 4362346513)) (node (lf 128657491845314) (lf 999903580276899852) (lf 128657491845314) (lf 128657491845314)) (node (lf 2039929) (lf 999913479236993104) (lf 2039929) (lf 2039929)) (lf 136347495612440)) (node (node (lf 828759099600830600) (lf 8855464086054305038408) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 52232775720983) (lf 101165136642070) (lf 52232775720983) (lf 52232775720983)) (lf 3244331) (lf 8412697168098940895260))))) (node (node (node (node (node (lf 286725) (lf 8855464061865049227292) (lf 286725) (lf 286725)) (node (lf 101166882259080) (lf 8855491107652069310536) (lf 101166882259080) (lf 101166882259080)) (node (lf 4353854988144777773078) (lf 1071957876451164182) (lf 4353854988144777773078) (lf 4353854988144777773078)) (lf 3178821)) (node (node (lf 139275) (lf 7527091336166825705524) (lf 139275) (lf 139275)) (node (lf 3557179412) (lf 8634112179761805312100) (lf 3557179412) (lf 3557179412)) (node (lf 15772442819) (lf 999887084515262496) (lf 15772442819) (lf 15772442819)) (lf 918836583665713163)) (node (node (lf 18143619768329) (lf 9150422830154240180278) (lf 18143619768329) (lf 18143619768329)) (node (lf 97926681115941660810297348) (lf 936823496263729160) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7584211051) (lf 972870983906525226) (lf 7584211051) (lf 7584211051)) (lf 1026915279751708696)) (node (node (lf 2885984291) (lf 9150566947541339553850) (lf 2885984291) (lf 2885984291)) (node (lf 44535388872717) (lf 891789699013197836) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121024600) (lf 1071975471321563224) (lf 8121024600) (lf 8121024600)) (lf 1053967664244621336))) (node (node (node (lf 1089541) (lf 7527091331768779194412) (lf 1089541) (lf 1089541)) (node (lf 26941055131685) (lf 8855473095452583051340) (lf 26941055131685) (lf 26941055131685)) (node (lf 66526426767385) (lf 8191147086930162090010) (lf 66526426767385) (lf 66526426767385)) (lf 3342673)) (node (node (lf 5436088337) (lf 98961818386484) (lf 5436088337) (lf 5436088337)) (node (lf 105015642742935) (lf 6493929528659879837704) (lf 105015642742935) (lf 105015642742935)) (node (lf 1892455) (lf 828753601907441700) (lf 1892455) (lf 1892455)) (lf 136347495432199)) (node (node (lf 14698127515) (lf 918834385313693750) (lf 14698127515) (lf 14698127515)) (node (lf 48933166964805) (lf 7674512144379207122956) (lf 48933166964805) (lf 48933166964805)) (node (lf 1974385) (lf 118760007991384) (lf 1974385) (lf 1974385)) (lf 1035927976698888216)) (node (node (lf 29140078338053) (lf 116554004594752) (lf 29140078338053) (lf 29140078338053)) (node (lf 7449731147) (lf 7305631310497920057364) (lf 7449731147) (lf 7449731147)) (node (lf 3260675) (lf 1071978764487606340) (lf 3260675) (lf 3260675)) (lf 7527082315773431414812))) (node (node (node (lf 738671712145571973) (lf 9150485875051465343020) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 3288719403) (lf 8855464092651374805076) (lf 3288719403) (lf 3288719403)) (node (lf 122060489244874) (lf 855774099891585056) (lf 122060489244874) (lf 122060489244874)) (lf 136347495104519)) (node (node (lf 7748434236364146507923) (lf 8633995059783214399540) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959767066) (lf 7969732104954111623176) (lf 3959767066) (lf 3959767066)) (node (lf 1108012517094375590) (lf 8781650068370359042084) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 128649974693899)) (node (node (lf 17594132365324) (lf 8486484158687564480566) (lf 17594132365324) (lf 17594132365324)) (node (lf 48933703852041) (lf 7453205258689818394636) (lf 48933703852041) (lf 48933703852041)) (node (lf 974899) (lf 972888582535184458) (lf 974899) (lf 974899)) (lf 126450682822680)) (node (node (lf 15369412773) (lf 1117012562409111616) (lf 15369412773) (lf 15369412773)) (node (lf 1728595) (lf 936849887495585812) (lf 1728595) (lf 1728595)) (lf 3244303) (lf 8855274910680699322396))) (node (node (node (lf 614411) (lf 1026915279752052780) (lf 614411) (lf 614411)) (node (lf 3959857203) (lf 1117018059967332438) (lf 3959857203) (lf 3959857203)) (node (lf 5973352481) (lf 104465953980448) (lf 5973352481) (lf 5973352481)) (lf 1026915279751708683)) (node (node (lf 810733704834072708) (lf 8634058110177997701172) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4765294659) (lf 999903580008464392) (lf 4765294659) (lf 4765294659)) (node (lf 13282196226605860028488) (lf 104464745562150) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 918820090991050776)) (node (node (lf 1826971) (lf 7527172404258653405242) (lf 1826971) (lf 1826971)) (node (lf 99739700883462732043010058) (lf 828759097855049740) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8121147447) (lf 12751536196) (lf 8121147447) (lf 8121147447)) (lf 1117004865827602456)) (node (node (lf 126456052375714) (lf 8634031099575349706824) (lf 126456052375714) (lf 126456052375714)) (node (lf 48384216547396) (lf 6051252714582900473878) (lf 48384216547396) (lf 48384216547396)) (lf 3244321) (lf 9150503880653881835548)))) (node (node (node (node (lf 548875) (lf 9150638988642703196188) (lf 548875) (lf 548875)) (node (lf 90067113590792198824411146) (lf 8412670172889455689804) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 48934106603545) (lf 104463671820310) (lf 48934106603545) (lf 48934106603545)) (lf 3162439)) (node (node (lf 647179) (lf 8412535051706494795828) (lf 647179) (lf 647179)) (node (lf 101716973625493) (lf 9150639028225121796196) (lf 101716973625493) (lf 101716973625493)) (node (lf 57731139264581) (lf 891800694129475616) (lf 57731139264581) (lf 57731139264581)) (lf 1026922976333217803)) (node (node (lf 48930482233365) (lf 981884780365217846) (lf 48930482233365) (lf 48930482233365)) (node (lf 56630687948871) (lf 5534689831825006821388) (lf 56630687948871) (lf 56630687948871)) (node (lf 7449960551) (lf 972878686393663536) (lf 7449960551) (lf 7449960551)) (lf 1116987273641295896)) (node (node (lf 11208532131) (lf 8634112156672061128762) (lf 11208532131) (lf 11208532131)) (node (lf 114912724082829) (lf 5903633724897170210836) (lf 114912724082829) (lf 114912724082829)) (node (lf 136905708208312) (lf 936857579513495620) (lf 136905708208312) (lf 136905708208312)) (lf 1080990361923141656))) (node (node (node (lf 4630585349) (lf 9150404810258172526636) (lf 4630585349) (lf 4630585349)) (node (lf 26391299309604) (lf 981901273039814740) (lf 26391299309604) (lf 26391299309604)) (node (lf 16644776148) (lf 972878684917268506) (lf 16644776148) (lf 16644776148)) (lf 3244399)) (node (node (lf 1812111379) (lf 1080962874132135988) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651925142) (lf 7969669054559328321544) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 61029808365607) (lf 104465954013220) (lf 61029808365607) (lf 61029808365607)) (lf 981896874993221643)) (node (node (lf 12550627475) (lf 954863182332723254) (lf 12550627475) (lf 12550627475)) (node (lf 57729796874311) (lf 8781316788803793485836) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129454063665) (lf 108863999754308) (lf 62129454063665) (lf 62129454063665)) (lf 102258876825624)) (node (node (lf 10773348923200854310916) (lf 1080980466318344256) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1712209) (lf 720657311219318804) (lf 1712209) (lf 1712209)) (node (lf 3211529) (lf 972886378143219782) (lf 3211529) (lf 3211529)) (lf 8633886960198017777692))) (node (node (node (lf 581639) (lf 8486421102795223040044) (lf 581639) (lf 581639)) (node (lf 7449468971) (lf 9150621005030519259220) (lf 7449468971) (lf 7449468971)) (node (lf 999919527894007962) (lf 855775199403229216) (lf 999919527894007962) (lf 999919527894007962)) (lf 837755296490422283)) (node (node (lf 46731190542357) (lf 8412670159695316156468) (lf 46731190542357) (lf 46731190542357)) (node (lf 102816351084699) (lf 7969786148149640167432) (lf 102816351084699) (lf 102816351084699)) (node (lf 66527500755045) (lf 101166210383910) (lf 66527500755045) (lf 66527500755045)) (lf 1053962166686400523)) (node (node (lf 88521223348365) (lf 9150611981338590085174) (lf 88521223348365) (lf 88521223348365)) (node (lf 114912455614601) (lf 6272640659568023879692) (lf 114912455614601) (lf 114912455614601)) (node (lf 64877763379250) (lf 114361558171728) (lf 64877763379250) (lf 64877763379250)) (lf 918844280247222296)) (node (node (lf 125905692565637) (lf 1080990361923141696) (lf 125905692565637) (lf 125905692565637)) (node (lf 6107619411) (lf 936853186030469140) (lf 6107619411) (lf 6107619411)) (lf 3195157) (lf 85767678853148))) (node (node (node (lf 80999653353768227677749252) (lf 1116987273641639980) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12282405043) (lf 1080992560946430038) (lf 12282405043) (lf 12282405043)) (node (lf 5906235424) (lf 972878685319921696) (lf 5906235424) (lf 5906235424)) (lf 1116987273641295879)) (node (node (lf 7822230220957683957892) (lf 8634103146174271488052) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 14161600707) (lf 936823494653018120) (lf 14161600707) (lf 14161600707)) (node (lf 60480320978986) (lf 7969930279830390702118) (lf 60480320978986) (lf 60480320978986)) (lf 1026906483658555416)) (node (node (lf 999903581619568790) (lf 8412634134196832010298) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 129206375243971) (lf 936849886958714892) (lf 129206375243971) (lf 129206375243971)) (node (lf 7986798679) (lf 999907981678854214) (lf 7986798679) (lf 7986798679)) (lf 1080980466318344216)) (node (node (lf 12416589991) (lf 1026930672914841672) (lf 12416589991) (lf 12416589991)) (node (lf 119311307530389) (lf 7969714098252183502870) (lf 119311307530389) (lf 119311307530389)) (lf 3326245) (lf 8634031075386093895708)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7527082324569524437036) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 129205167038635) (lf 9150539935839179931724) (lf 129205167038635) (lf 129205167038635)) (node (lf 66526426882073) (lf 6272613645666841002010) (lf 66526426882073) (lf 66526426882073)) (lf 3293511)) (node (node (lf 1140957193) (lf 9150404814656219037748) (lf 1140957193) (lf 1140957193)) (node (lf 101167217803412) (lf 9150666053121420951658) (lf 101167217803412) (lf 101167217803412)) (node (lf 57181383442468) (lf 936836690403262496) (lf 57181383442468) (lf 57181383442468)) (lf 1080966172666970123)) (node (node (lf 396334361072533512) (lf 1116992771199598646) (lf 396334361072533512) (lf 396334361072533512)) (node (lf 127007083520195) (lf 6124985642184786214924) (lf 127007083520195) (lf 127007083520195)) (node (lf 7449927727) (lf 972874282441408560) (lf 7449927727) (lf 7449927727)) (lf 1080962874132037656)) (node (node (lf 11476983971) (lf 9150666026733141884986) (lf 11476983971) (lf 11476983971)) (node (lf 13758972044) (lf 8191029990041315360788) (lf 13758972044) (lf 13758972044)) (node (lf 966750) (lf 972888576092618820) (lf 966750) (lf 966750)) (lf 1117024657037197336))) (node (node (node (lf 4630683653) (lf 954857684640202796) (lf 4630683653) (lf 4630683653)) (node (lf 97318390292645) (lf 1080980466318360660) (lf 97318390292645) (lf 97318390292645)) (node (lf 1794139) (lf 84669375217690) (lf 1794139) (lf 1794139)) (lf 3252619)) (node (node (lf 10134659219) (lf 900818887292551220) (lf 10134659219) (lf 10134659219)) (node (lf 12416639157) (lf 693629116385280008) (lf 12416639157) (lf 12416639157)) (node (lf 127008828350631) (lf 104464611049508) (lf 127008828350631) (lf 127008828350631)) (lf 1117004865827602439)) (node (node (lf 1286173) (lf 8855392018564662329398) (lf 1286173) (lf 1286173)) (node (lf 57729259986953) (lf 6493947545257412608012) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129386946608) (lf 122058139484228) (lf 62129386946608) (lf 62129386946608)) (lf 1053944574500093976)) (node (node (lf 12148056227) (lf 126450683002944) (lf 12148056227) (lf 12148056227)) (node (lf 7583965257) (lf 828753600833699860) (lf 7583965257) (lf 7583965257)) (node (lf 3326217) (lf 8191327257303536304202) (lf 3326217) (lf 3326217)) (lf 8412535038512355262492))) (node (node (node (lf 9740205138888510980100) (lf 954857684774584364) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 62126769446957) (lf 1026940568519524438) (lf 62126769446957) (lf 62126769446957)) (node (lf 778331) (lf 8781397864592202580000) (lf 778331) (lf 778331)) (lf 1035913683047514123)) (node (node (lf 83418980732527781374738436) (lf 9150539922645040398388) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 102816283967642) (lf 936849886690279432) (lf 102816283967642) (lf 102816283967642)) (node (lf 66527500755017) (lf 972878685722574886) (lf 66527500755017) (lf 66527500755017)) (lf 1080990361923141643)) (node (node (lf 86321998758028) (lf 9150639002936354357302) (lf 86321998758028) (lf 86321998758028)) (node (lf 972891882211819656) (lf 7453232280287582666764) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1859795) (lf 1071975470918910040) (lf 1859795) (lf 1859795)) (lf 1035937872303685656)) (node (node (lf 30239724199971) (lf 1117024657037197376) (lf 30239724199971) (lf 30239724199971)) (node (lf 14295916691) (lf 999880487445495828) (lf 14295916691) (lf 14295916691)) (lf 3227927) (lf 1080949679992602652))) (node (node (node (lf 112710479093893) (lf 8855464070661142249516) (lf 112710479093893) (lf 112710479093893)) (node (lf 12550856883) (lf 8634103167064992415834) (lf 12550856883) (lf 12550856883)) (node (lf 7181492323) (lf 891817190561988640) (lf 7181492323) (lf 7181492323)) (lf 918833285130780679)) (node (node (lf 10256632912558071889926) (lf 8855473082258443518004) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1017928978064261315) (lf 7674737322161552801800) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 131407411962027) (lf 828759099868315690) (lf 131407411962027) (lf 131407411962027)) (lf 1116978477548142616)) (node (node (lf 35736342732817) (lf 8412670162993851039802) (lf 35736342732817) (lf 35736342732817)) (node (lf 128656552321218) (lf 891817189219811340) (lf 128656552321218) (lf 128656552321218)) (node (lf 16712130743) (lf 972888582937837642) (lf 16712130743) (lf 16712130743)) (lf 126450683002904)) (node (node (lf 11879620745) (lf 1117002666804428872) (lf 11879620745) (lf 11879620745)) (node (lf 14295908500) (lf 828753600967917590) (lf 14295908500) (lf 14295908500)) (lf 3309863) (lf 1053928081825906716)))) (node (node (node (node (lf 1335443) (lf 8412526040109193527340) (lf 1335443) (lf 1335443)) (node (lf 128655344107691) (lf 1117004865827684428) (lf 128655344107691) (lf 128655344107691)) (node (lf 66526426865689) (lf 855777398023864346) (lf 66526426865689) (lf 66526426865689)) (lf 3293515)) (node (node (lf 2214731785) (lf 8855274923874838855732) (lf 2214731785) (lf 2214731785)) (node (lf 64874877435926) (lf 828743704423596040) (lf 64874877435926) (lf 64874877435926)) (node (lf 15369781412) (lf 8781623044573571514400) (lf 15369781412) (lf 15369781412)) (lf 125351036977163)) (node (node (lf 10404368996933625331722) (lf 8043681236124437119030) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 15436677319) (lf 855765302456254476) (lf 15436677319) (lf 15436677319)) (node (lf 131957436268774) (lf 8781650074967428808752) (lf 131957436268774) (lf 131957436268774)) (lf 900819985864507416)) (node (node (lf 15235113123) (lf 1117002666804314176) (lf 15235113123) (lf 15235113123)) (node (lf 6376005711) (lf 6493974571253223391252) (lf 6376005711) (lf 6376005711)) (node (lf 3162371) (lf 114356189265988) (lf 3162371) (lf 3162371)) (lf 8855211860285916020764))) (node (node (node (lf 11074084997) (lf 1080958476085624876) (lf 11074084997) (lf 11074084997)) (node (lf 792728653582860428) (lf 8634058127770183745620) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 51683154018330) (lf 936833391868379162) (lf 51683154018330) (lf 51683154018330)) (lf 102258473893899)) (node (node (lf 12013723795) (lf 9150485879449511854132) (lf 12013723795) (lf 12013723795)) (node (lf 136351858475188) (lf 7674566185375712411656) (lf 136351858475188) (lf 136351858475188)) (node (lf 135805189808295) (lf 104464611344420) (lf 135805189808295) (lf 135805189808295)) (lf 1080980466318344203)) (node (node (lf 18143888187405) (lf 1035927976699150390) (lf 18143888187405) (lf 18143888187405)) (node (lf 57730333745221) (lf 693631315408535564) (lf 57730333745221) (lf 57730333745221)) (node (lf 16174948529) (lf 999907981276201030) (lf 16174948529) (lf 16174948529)) (lf 112155286831128)) (node (node (lf 12148121765) (lf 1026940568519524416) (lf 12148121765) (lf 12148121765)) (node (lf 14027423944) (lf 7674638249566820237332) (lf 14027423944) (lf 14027423944)) (node (lf 3260685) (lf 8781650092559614853200) (lf 3260685) (lf 3260685)) (lf 837755298369716252))) (node (node (node (lf 13422895236) (lf 8634031084182186917932) (lf 13422895236) (lf 13422895236)) (node (lf 16174686381) (lf 1117012562409111638) (lf 16174686381) (lf 16174686381)) (node (lf 1827034) (lf 7674638256163890004000) (lf 1827034) (lf 1827034)) (lf 837764092583575563)) (node (node (lf 99516339626117) (lf 1053941275965440052) (lf 99516339626117) (lf 99516339626117)) (node (lf 532512) (lf 104462732001288) (lf 532512) (lf 532512)) (node (lf 66528037642313) (lf 104464745267238) (lf 66528037642313) (lf 66528037642313)) (lf 810733698323546136)) (node (node (lf 1564833) (lf 1035930175722225722) (lf 1564833) (lf 1564833)) (node (lf 118761216090248) (lf 7305676342096147333132) (lf 118761216090248) (lf 118761216090248)) (node (lf 2023543) (lf 108864402407492) (lf 2023543) (lf 2023543)) (lf 112155958018072)) (node (node (lf 12282290339) (lf 9150503904843137646664) (lf 12282290339) (lf 12282290339)) (node (lf 1744981) (lf 8191291198819703324692) (lf 1744981) (lf 1744981)) (lf 3195163) (lf 8633977032190565351452))) (node (node (node (lf 112160656171140) (lf 9150638997438796218412) (lf 112160656171140) (lf 112160656171140)) (node (lf 12550824083) (lf 9150621008329054142554) (lf 12550824083) (lf 12550824083)) (node (lf 15369789603) (lf 104464342908960) (lf 15369789603) (lf 15369789603)) (lf 100059853537291)) (node (node (lf 12215050386) (lf 9150666023434607001652) (lf 12215050386) (lf 12215050386)) (node (lf 55531042086981) (lf 7674755336560062316552) (lf 55531042086981) (lf 55531042086981)) (node (lf 130857656139946) (lf 972881984525893674) (lf 130857656139946) (lf 130857656139946)) (lf 918828887084204056)) (node (node (lf 10625612834976674545680) (lf 9150539925943575281722) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 1679437) (lf 104463000731660) (lf 1679437) (lf 1679437)) (node (lf 66528440295513) (lf 114361960824912) (lf 66528440295513) (lf 66528440295513)) (lf 1053962166686400536)) (node (node (lf 101166882275492) (lf 9150611991234194735176) (lf 101166882275492) (lf 101166882275492)) (node (lf 48934106488855) (lf 936849887629803542) (lf 48934106488855) (lf 48934106488855)) (lf 3178801) (lf 8486484144393913319452))))) (node (node (node (node (node (lf 548869) (lf 9150611967044938924060) (lf 548869) (lf 548869)) (node (lf 1400875) (lf 9150639012831959007304) (lf 1400875) (lf 1400875)) (node (lf 1777753) (lf 891817189890899990) (lf 1777753) (lf 1777753)) (lf 3195205)) (node (node (lf 385041) (lf 7822239241346715402292) (lf 385041) (lf 385041)) (node (lf 29140413874196) (lf 8855473108646722584676) (lf 29140413874196) (lf 29140413874196)) (node (lf 15772442787) (lf 87967910101024) (lf 15772442787) (lf 15772442787)) (lf 954865381221548043)) (node (node (lf 48930482233367) (lf 900819985864589366) (lf 48930482233367) (lf 48930482233367)) (node (lf 97926681115943860034904068) (lf 8191327221019652587528) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 62129856929839) (lf 7969885246033140170794) (lf 62129856929839) (lf 62129856929839)) (lf 1035922479140667416)) (node (node (lf 3422855203) (lf 8486529196882861523002) (lf 3422855203) (lf 3422855203)) (node (lf 43985633099844) (lf 8781541968785162420236) (lf 43985633099844) (lf 43985633099844)) (node (lf 16712130777) (lf 122058542219358) (lf 16712130777) (lf 16712130777)) (lf 1080989262411497496))) (node (node (node (lf 872488965) (lf 7822239236948668891180) (lf 872488965) (lf 872488965)) (node (lf 26941055131661) (lf 9150621000632472748108) (lf 26941055131661) (lf 26941055131661)) (node (lf 136903762026697) (lf 101165405077530) (lf 136903762026697) (lf 136903762026697)) (lf 3318163)) (node (node (lf 5436219409) (lf 1026919677798383668) (lf 5436219409) (lf 5436219409)) (node (lf 135801968320663) (lf 828744803935240200) (lf 135801968320663) (lf 135801968320663)) (node (lf 61029942616135) (lf 855775199671664676) (lf 61029942616135) (lf 61029942616135)) (lf 136347495432203)) (node (node (lf 102814874558611) (lf 8412634131997808754742) (lf 102814874558611) (lf 102814874558611)) (node (lf 57729259987013) (lf 7969660049559096819724) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129856913489) (lf 122058542874718) (lf 62129856913489) (lf 62129856913489)) (lf 1053942375476805656)) (node (node (lf 55528894341157) (lf 1026937269984591936) (lf 55528894341157) (lf 55528894341157)) (node (lf 6375989319) (lf 7674566191972782178324) (lf 6375989319) (lf 6375989319)) (node (lf 3318163) (lf 7969930297422576746566) (lf 3318163) (lf 3318163)) (lf 7822230220953321111580))) (node (node (node (lf 73735) (lf 7822338316140471222316) (lf 73735) (lf 73735)) (node (lf 3288719399) (lf 9150611997831264501844) (lf 3288719399) (lf 3288719399)) (node (lf 122060489244826) (lf 7969732118148251156512) (lf 122060489244826) (lf 122060489244826)) (lf 136347495104523)) (node (node (lf 1220629) (lf 8855355988668131672116) (lf 1220629) (lf 1220629)) (node (lf 32438948806682) (lf 828753600028393480) (lf 32438948806682) (lf 32438948806682)) (node (lf 1108016365720617126) (lf 828755801064947750) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 131948912230411)) (node (node (lf 88521223397525) (lf 9150566945342316298294) (lf 88521223397525) (lf 88521223397525)) (node (lf 57729796874249) (lf 7969714092754625363980) (lf 57729796874249) (lf 57729796874249)) (node (lf 811091) (lf 999910180299456586) (lf 811091) (lf 811091)) (lf 128649974513688)) (node (node (lf 15369281669) (lf 1053967664244621376) (lf 15369281669) (lf 15369281669)) (node (lf 5839167571) (lf 972878684514615316) (lf 5839167571) (lf 5839167571)) (lf 3260687) (lf 9150422815860589019164))) (node (node (node (lf 1155085) (lf 1035922479141011500) (lf 1155085) (lf 1155085)) (node (lf 3557187619) (lf 1053968763756265558) (lf 3557187619) (lf 3557187619)) (node (lf 6308954192) (lf 101165807730720) (lf 6308954192) (lf 6308954192)) (lf 1035922479140667403)) (node (node (lf 954848892909928580) (lf 8855419039062914973748) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 5033730115) (lf 104462732296200) (lf 5033730115) (lf 5033730115)) (node (lf 1925227) (lf 1071961176059789350) (lf 1925227) (lf 1925227)) (lf 954848888546885656)) (node (node (lf 1564823) (lf 8043681238323460374586) (lf 1564823) (lf 1564823)) (node (lf 99740291179273090748661770) (lf 7674638245168773726220) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974951) (lf 130854635290692) (lf 974951) (lf 974951)) (lf 116554004594712)) (node (node (lf 11879637157) (lf 8855392028460266979400) (lf 11879637157) (lf 11879637157)) (node (lf 48384216547348) (lf 828750302432985110) (lf 48384216547348) (lf 48384216547348)) (lf 3178789) (lf 954848888681562140)))) (node (node (node (node (lf 286739) (lf 9150666010240467468316) (lf 286739) (lf 286739)) (node (lf 90068884478223274941366282) (lf 8486457149184428113996) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5973401673) (lf 8191246163922941165590) (lf 5973401673) (lf 5973401673)) (lf 3211591)) (node (node (lf 385031) (lf 8486322028001467220020) (lf 385031) (lf 385031)) (node (lf 101167217918116) (lf 9150666049822886068324) (lf 101167217918116) (lf 101167217918116)) (node (lf 57731139264549) (lf 8781541979780278698016) (lf 57731139264549) (lf 57731139264549)) (lf 1035930175722176523)) (node (node (lf 48929945329673) (lf 1026920777310011446) (lf 48929945329673) (lf 48929945329673)) (node (lf 98530627489893313900199942) (lf 5682263784414951669772) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449960527) (lf 999900284157935664) (lf 7449960527) (lf 7449960527)) (lf 98961818288152)) (node (node (lf 11476967587) (lf 8855473085556978401338) (lf 11476967587) (lf 11476967587)) (node (lf 13960323274) (lf 828744804740546580) (lf 13960323274) (lf 13960323274)) (node (lf 7986864223) (lf 972886377069330500) (lf 7986864223) (lf 7986864223)) (lf 1117019159478976536))) (node (node (node (lf 1409392645) (lf 837764092986343468) (lf 1409392645) (lf 1409392645)) (node (lf 26391299309580) (lf 1026937269984608340) (lf 26391299309580) (lf 26391299309580)) (node (lf 136354006204616) (lf 999900282681540634) (lf 136354006204616) (lf 136354006204616)) (lf 3285391)) (node (node (lf 5570207763) (lf 1116991671687970868) (lf 5570207763) (lf 5570207763)) (node (lf 9076626847213796245654) (lf 693629113969360904) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 61029808136231) (lf 936849888569327652) (lf 61029808136231) (lf 61029808136231)) (lf 1035940071326973963)) (node (node (lf 14698373275) (lf 8043735279319965663286) (lf 14698373275) (lf 14698373275)) (node (lf 44535120453641) (lf 7969669056758351577100) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129789796432) (lf 111063023042628) (lf 62129789796432) (lf 62129789796432)) (lf 102260353220632)) (node (node (lf 10773348927598900822020) (lf 1117009263874179136) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 5436448841) (lf 8781370836397368541204) (lf 5436448841) (lf 5436448841)) (node (lf 3227913) (lf 999907975907491910) (lf 3227913) (lf 3227913)) (lf 8855247889082935050268))) (node (node (node (lf 1122313) (lf 8633995055385167888428) (lf 1122313) (lf 1122313)) (node (lf 7449468967) (lf 8855491114249139077204) (lf 7449468967) (lf 7449468967)) (node (lf 1826911) (lf 7969741125347505913888) (lf 1826911) (lf 1826911)) (lf 85766202163211)) (node (node (lf 46732801155093) (lf 8486457135990288580660) (lf 46732801155093) (lf 46732801155093)) (node (lf 104466155454634) (lf 104465953783816) (lf 104466155454634) (lf 104466155454634)) (node (lf 57731273498697) (lf 891813892429758502) (lf 57731273498697) (lf 57731273498697)) (lf 1080983764853276683)) (node (node (lf 720662262378037388) (lf 8634112154473037873206) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 119310502125705) (lf 828753600296828940) (lf 119310502125705) (lf 119310502125705)) (node (lf 2023651) (lf 1071971072872398928) (lf 2023651) (lf 2023651)) (lf 954873077803057176)) (node (node (lf 125906229436549) (lf 1117019159478976576) (lf 125906229436549) (lf 125906229436549)) (node (lf 5839151171) (lf 972881983049498644) (lf 5839151171) (lf 5839151171)) (lf 3227925) (lf 1026906483658850332))) (node (node (node (lf 81000833945388945089052676) (lf 8855419034664868462636) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12550840499) (lf 1117021358502264918) (lf 12550840499) (lf 12550840499)) (node (lf 1859683) (lf 999900283084193824) (lf 1859683) (lf 1859683)) (lf 98960341893131)) (node (node (lf 954862087519248516) (lf 8855464075059188760628) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 15235342531) (lf 972852292208853000) (lf 15235342531) (lf 15235342531)) (node (lf 60480320782378) (lf 8191327237512327004198) (lf 60480320782378) (lf 60480320782378)) (lf 1035913683047514136)) (node (node (lf 1318945) (lf 8855355991966666555450) (lf 1318945) (lf 1318945)) (node (lf 129207314784459) (lf 972878683977744396) (lf 129207314784459) (lf 129207314784459)) (node (lf 7986798647) (lf 108864402686022) (lf 7986798647) (lf 7986798647)) (lf 1117009263874179096)) (node (node (lf 11879637129) (lf 1035937872303800392) (lf 11879637129) (lf 11879637129)) (node (lf 14497259730) (lf 8191075027137100775446) (lf 14497259730) (lf 14497259730)) (lf 3162407) (lf 8855392004271011168284)))) (node (node (node (node (lf 1204357) (lf 7822230229749414133804) (lf 1204357) (lf 1204357)) (node (lf 129205167022243) (lf 1026932871938097228) (lf 129205167022243) (lf 129205167022243)) (node (lf 5973385289) (lf 855771900465643546) (lf 5973385289) (lf 5973385289)) (lf 3342663)) (node (node (lf 2214731789) (lf 7379535397975390371892) (lf 2214731789) (lf 2214731789)) (node (lf 1499191) (lf 5460866824533992112136) (lf 1499191) (lf 1499191)) (node (lf 55531914428452) (lf 8781587015776552484896) (lf 55531914428452) (lf 55531914428452)) (lf 112155286831115)) (node (node (lf 1269787) (lf 7527172402059630149686) (lf 1269787) (lf 1269787)) (node (lf 13423403202) (lf 6272559594774731063308) (lf 13423403202) (lf 13423403202)) (node (lf 110620845065368920025317422) (lf 7969930285327948841008) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 1116991671687872536)) (node (node (lf 12013854883) (lf 954873077803057216) (lf 12013854883) (lf 12013854883)) (node (lf 13960323212) (lf 855768601528057876) (lf 13960323212) (lf 13960323212)) (node (lf 901214) (lf 111057654333508) (lf 901214) (lf 901214)) (lf 6641602571436743295004))) (node (node (node (lf 4630814725) (lf 94563771875372) (lf 4630814725) (lf 4630814725)) (node (lf 97318390292621) (lf 1117009263874195540) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232909840411) (lf 7674755346455666966554) (lf 52232909840411) (lf 52232909840411)) (lf 3187075)) (node (node (lf 10403094675) (lf 8486403092794760036404) (lf 10403094675) (lf 10403094675)) (node (lf 136901614297269) (lf 6051252706886319079432) (lf 136901614297269) (lf 136901614297269)) (node (lf 135805726941383) (lf 891817190830424100) (lf 135805726941383) (lf 135805726941383)) (lf 116554004594699)) (node (node (lf 18143888236565) (lf 9150539923744552026166) (lf 18143888236565) (lf 18143888236565)) (node (lf 48933703852101) (lf 855768600991186956) (lf 48933703852101) (lf 48933703852101)) (node (lf 16175194321) (lf 12348883012) (lf 16175194321) (lf 16175194321)) (lf 1080966172666970136)) (node (node (lf 15369281699) (lf 128649974693952) (lf 15369281699) (lf 15369281699)) (node (lf 101553901283135817486237712) (lf 855775198597922836) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3178765) (lf 8191327260602071187536) (lf 3178765) (lf 3178765)) (lf 8633895967397272535068))) (node (node (node (lf 9740205143286557491204) (lf 8043735273822407524396) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 62126769446929) (lf 1035947767908483158) (lf 62126769446929) (lf 62126769446929)) (node (lf 778327) (lf 855777398426517536) (lf 778327) (lf 778327)) (lf 1053928081825431563)) (node (node (lf 99516339626131) (lf 981883680853770292) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819325111) (lf 972878683709308936) (lf 12819325111) (lf 12819325111)) (node (lf 66528037642341) (lf 999900283486847014) (lf 66528037642341) (lf 66528037642341)) (lf 1117019159478976523)) (node (node (lf 87971467526284) (lf 9150666024534118629430) (lf 87971467526284) (lf 87971467526284)) (node (lf 114362699792520) (lf 747674510937079820) (lf 114362699792520) (lf 114362699792520)) (node (lf 1859763) (lf 122058139566174) (lf 1859763) (lf 1859763)) (lf 1080973869248479256)) (node (node (lf 56628540137507) (lf 8412634141893413404744) (lf 56628540137507) (lf 56628540137507)) (node (lf 14698569923) (lf 7674737328758622568468) (lf 14698569923) (lf 14698569923)) (lf 3277079) (lf 1116978477548437532))) (node (node (node (lf 112711552835717) (lf 9150611975841031946284) (lf 112711552835717) (lf 112711552835717)) (node (lf 12282388643) (lf 8855464095949909688410) (lf 12282388643) (lf 12282388643)) (node (lf 15504023779) (lf 936853186835775520) (lf 15504023779) (lf 15504023779)) (lf 1026919677798285323)) (node (node (lf 10256777027746147745798) (lf 9150620987438333214772) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 46734412161093) (lf 7969885227341442498568) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407411765419) (lf 104465954062378) (lf 131407411765419) (lf 131407411765419)) (lf 819749693805658136)) (node (node (lf 4362346525) (lf 8486457139288823463994) (lf 4362346525) (lf 4362346525)) (node (lf 128657491853515) (lf 909831587729326092) (lf 128657491853515) (lf 128657491853515)) (node (lf 16577781943) (lf 111063425941578) (lf 16577781943) (lf 16577781943)) (lf 128649974693912)) (node (node (lf 12416491657) (lf 9150566955237920948296) (lf 12416491657) (lf 12416491657)) (node (lf 14497259668) (lf 7969786155846221561878) (lf 14497259668) (lf 14497259668)) (lf 3326247) (lf 1080949679992782876)))) (node (node (node (node (lf 1597587) (lf 8633886968994110799916) (lf 1597587) (lf 1597587)) (node (lf 1053944578930204834) (lf 8634103159368411021388) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 8120901705) (lf 7674611231267590848538) (lf 8120901705) (lf 8120901705)) (lf 3178833)) (node (node (lf 3288473609) (lf 900818886352961588) (lf 3288473609) (lf 3288473609)) (node (lf 64874877337622) (lf 7674512142180183867400) (lf 64874877337622) (lf 64874877337622)) (node (lf 15369781412) (lf 999887085186564128) (lf 15369781412) (lf 15369781412)) (lf 126450682822667)) (node (node (lf 10404369013426299748362) (lf 8855337975369133785142) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 15436669122) (lf 666609715228344332) (lf 15436669122) (lf 15436669122)) (node (lf 16108085482) (lf 12752191556) (lf 16108085482) (lf 16108085482)) (lf 918834384642424856)) (node (node (lf 8338730055520019054755) (lf 112155958018112) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7449747535) (lf 828750302298767380) (lf 7449747535) (lf 7449747535)) (node (lf 3187075) (lf 999917870841004100) (lf 3187075) (lf 3187075)) (lf 9150359765465805717532))) (node (node (node (lf 10000375941) (lf 1116987273641459756) (lf 10000375941) (lf 10000375941)) (node (lf 96768634470540) (lf 9150566961834990714964) (lf 96768634470540) (lf 96768634470540)) (node (lf 50033282596890) (lf 8781587012478017601562) (lf 50033282596890) (lf 50033282596890)) (lf 4295163915)) (node (node (lf 14161207443) (lf 7822338320538517733428) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 7969714090555602108424) (lf 1531963) (lf 1531963)) (node (lf 1108016365720846534) (lf 1071961175925571620) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 119852807929867)) (node (node (lf 17594132414484) (lf 1053942375477067830) (lf 17594132414484) (lf 17594132414484)) (node (lf 48933166948361) (lf 8781343810401557757964) (lf 48933166948361) (lf 48933166948361)) (node (lf 132507124760752) (lf 108864000032838) (lf 132507124760752) (lf 132507124760752)) (lf 116553870213144)) (node (node (lf 11611185285) (lf 1035947767908483136) (lf 11611185285) (lf 11611185285)) (node (lf 131955422757064) (lf 104465953882132) (lf 131955422757064) (lf 131955422757064)) (node (lf 3326221) (lf 999917871512141912) (lf 3326221) (lf 3326221)) (lf 8043618171436002656284))) (node (node (node (lf 106507) (lf 8855392013067104190508) (lf 106507) (lf 106507)) (node (lf 16107577516) (lf 1035953265466703958) (lf 16107577516) (lf 16107577516)) (node (lf 6376071249) (lf 7969786161343779700768) (lf 6376071249) (lf 6376071249)) (lf 918828887084204043)) (node (node (lf 117108525670533) (lf 1080962874132316212) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362469408) (lf 891817188951375880) (lf 4362469408) (lf 4362469408)) (node (lf 13282196226605860044900) (lf 891817190964641830) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 819740897712504856)) (node (node (lf 1826977) (lf 1053944574500143162) (lf 1826977) (lf 1826977)) (node (lf 1663051) (lf 7453250294686092181516) (lf 1663051) (lf 1663051)) (node (lf 991351) (lf 114361960628292) (lf 991351) (lf 991351)) (lf 1026932871938015256)) (node (node (lf 15503515811) (lf 954873077937373256) (lf 15503515811) (lf 15503515811)) (node (lf 48933972369429) (lf 936830093333495828) (lf 48933972369429) (lf 48933972369429)) (lf 3244315) (lf 9150485866255372320796))) (node (node (node (lf 112161729912964) (lf 9150666019036560490540) (lf 112161729912964) (lf 112161729912964)) (node (lf 6863008549520194945170) (lf 8855491117547673960538) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 15772475619) (lf 909815090625675296) (lf 15772475619) (lf 15772475619)) (lf 100061329932299)) (node (node (lf 18143619768341) (lf 837769590544482358) (lf 18143619768341) (lf 18143619768341)) (node (lf 46734412128261) (lf 909801898499457032) (lf 46734412128261) (lf 46734412128261)) (node (lf 129207784521898) (lf 999903582290165802) (lf 129207784521898) (lf 129207784521898)) (lf 954857684640038936)) (node (node (lf 1319068) (lf 1026922976333447226) (lf 1319068) (lf 1319068)) (node (lf 44535388921925) (lf 1071961174314958860) (lf 44535388921925) (lf 44535388921925)) (node (lf 66528373178456) (lf 1071971073275052112) (lf 66528373178456) (lf 66528373178456)) (lf 1080983764853276696)) (node (node (lf 96768164659336) (lf 8634112164368642523208) (lf 96768164659336) (lf 96768164659336)) (node (lf 52232641470487) (lf 972878684648833046) (lf 52232641470487) (lf 52232641470487)) (lf 3211569) (lf 8634058096983858167836))))))
set_option maxRecDepth 524288 in
private def p25598 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3c1e2ab84a09e0b11542344f0387a20fc2780c3d107e93bfe02f8063045d072e0e582929daf01e476b4efd8abe3b4277dc26305393be62aa849a9def085416a4ef5889e111a779c50509dd3bc623c84fa9ddf0dbc2224eed8256111a775c26105093ba622a843c9dcf157c2c14ee587ce150c2c14ee382f211b2770c0df07e93b7e23e847b00451b0e3618edd8ac63b6e20885829db30eb42334ed782ae0e5c0b783ad08d93b561e884449da7158c2c14ed1880e160a767c0e105253b36333822f84aa08ba765c0d102853b260e2828e9d8f085427e4ec588f21272761c215059d3b0613282c69d7f019402f8eba9d7b01940318eb49d770ecc1c44eb980c2017c75bc17702813ad623984f09c770f2421f4615809618543088e3b0b8a002c0ec4b678142025404f8b669d670c4473780549d6300b404f8eaf86820152756c47f09f531fe7378052968b2d141c28c7e9d5700e403e4ea98a761472753c55b0326008c23d81d0841f08940c2820e9d031484740851e9cf7121c73d4ea5886a1172751c01f017202ec18f84b1896212dc2ad4ea185de0bb42ad4e9f9c7a076274ec3c908713a6e136828e9d330d3c02e4e97804e0cec1c28e9580a63a4e731806e9d2314e412f4e8f88f2126a746c471092d3a2e21a811e9d13039c07780b9051d3a1e290851f08fe13fa742c2e5061d180e30185f69d07091c25485290a2d3a0623f84c497130e140374b83970612ac5c445a581ee175c2d24e6784ca0b026fac247095214a46fa81d89c9f100c07c461f8c56187a726c3e301a938de15f811a8bf30b94188420f848a17e410740bd803a02f414881d09be704d42d34dc780a238fc740499984c60a0a2fdc1a90bd617ea1c3c3b1070d0ac60828e8085530aa42a982b08c73393c188407180be01c231bc04b1c6d167e026859e86270e8c18946359332371a319c24b1c9918c61a28df280ab011c02a4051808e014202bc04700ad014e02380528237018408d420f80c6083a08ec0610239047e030811e86230134188406d80be01b21b3c06506cd0c3e026830e83b7012c0ed40f9809203e207bc04901ed0d96032836480df017c037436980ca0da22d1c6350b4517ae31a85ea8b9f18d42e7462b8c6e399a2cec6370b39186631b86188c07180c31946298c0618aa312c6030c49182e301860a8c4f189c31846078c4e18a22d0c6390b4117a631c86068b5318e42f440158b5200522d2c5a50029168e2d180148b43168400a459d8b3a00520bec09d008e05f2740c0b101eb012407a4dff808637fa73fc2eb062d39f62b7854c82fb05f40284e7b890a008a73cc0b501f939de22b88629ceb0ee41c745db8c6e176a739c2650a99171e2b4859283b3012c0ec40938b8e024a738c3cd1bbd17961e3854c80e317940384e6f8c1a16aa736c5dd0c1d186e31c861a8b83011c04985c10c6e16ac02a80051c6d39260498e4901ed39ae2b8854c8c3f187c1db4e69808e041407b4e678b82024a71bce3703b1016602380589ccb011c3174e41808e00b41a080528c2f00540498e410b41182631a86088beb180c30b45e58bea024a2e1c5c3012505f62f2817c9cc716bc2dd4e61879a114421d420d80c6083272fc6250c0616fa3b5c76b0196033c3f6476b8ed6034437845c98b92024a72ec0ff0509396e13282849cb315a472bc4570b2939562668580858709ac16145cd8b9a18e42d64e5384ca0b0a716ce2d10e1392e13282828be718d42f945e58bca16be31a85ae8bf317e472582589ca300ec02e45b98c7216e271ace3504b13936031804b0316393410785f10c7217e2722c04b1c9917d62e086370b6d17be04c822b04b1169e01c807a8b3f17bc2fa859f0b4e16ac30a8e448b8b17140494e459c8a0152308c6350c21393e2fa86270c2939360c581d886270ba420183129c9718e42ff4e479c8e024a2eac6350ba939262ea86350b89391e2e385d701e9391600383108ba318dc2e84e33809200ac04e81050c5f01440498e330b55178631785e09c7b38f42f74e438c6e17ba2eec6390bb9183631b860c9c8318e42e14e3f8ba238f631b85aa9c77169c2fa4e3988e613aa71bc5f50126169c2e44e35812617f4719c6370b8138c601f807a9c5f157c2c94e2d88b621b2715c5670b2538a61d6838e9c4f157c2c04199832e06642ad4e2582e611a2711c119027d38862af85949c3f094416d4e1d84da0a4270dc193004538662b585949c2f05e416e4e1582ee0b72709c0f30539384616882d304f6086a707c55b1c1b007400f84889c17067410d44058ae2104c07984049c130dbc1c74e078ad60a6a68ac3c707c92e065c0822b1a2938160c8818f05a9380e16a8e01831e086a6ffc28b017203926fec2eb06e537ee175837a9bf302d40724df79bee2c041968af69bef37cc582833115e937d612c85ef0c6e17f26f9c34306562bea2ebc62f0bad37c6137828e832706440c9855a97b302ec1ed4b9597c22e541fe8bd89bdf15cc2c64ded88aa11aa6f5c0b501cd37a60e284a29bcf0d3418c4de5869a0c5a6f1c5651bc3108c2c14ddf86c610e26eec1950431376e05d80c302a137662b184150b05375e2b285829bab0f4c1ea80229ba7160c2a282829ba3095429a4dcf84d60b026e6c19503c9372e2288dc9879a10e24ccc411083e26626e3c9bb081e26726e2c2550459) (q (ReplayFast.packedGroup 6 0xf8c811cbdd08c22e9a810c41908361c5a80fcfd502c6179428f8599085940760bb846c8bcb008c0cd82110aba148c25b857706a6406c17d8883112e22e445a826b08e6179280dc8d908ae10246c04fd582c6357a30ec3a50c3902f605a80bc8ac313342b040078142001a584c3ad16113f1e0568fd495db0cd457643499f8e0d227b8c5051ee13c8e0158f229e33133478c4b8981362e2274bc09b1d2d0c4e02683129faf00bc7eb4a99813e2a6280cc4cb0ca9382e27a8e0aa02f404403f501580820742346d0070d19404e0fc853ea023006410d459f895e167a807c547087d40360958448a01704ac804c4470ab20b52803c06100c63b02802c47509e11b1603286c51b961b32801c1a7046140060958ff29fff135c2c24ffd8aae13127fdc559055d3ace13782d08b3f3acc2cf4ff985fa3c4a7e2c7870ec60bf43b64df78caa12542398a2289bb136426984dd15112c261978fc093ff142428289fe868b0d146fb4631868a2c143188b08868b3f141a24ff7949a0bf45134a038996136426b8a029e2f27f478b89f89c9b009c7264ff5842609027f9c3d1088d3fc624180229fdf065410d4e4d812a39340284fed806e0ce424883029fd712141b684fa8daf00a436b42a7854e0a8c0cc855b05e6008a7f4c409082226ba0c6c18d03c93f9e10a823a8ac315842c04fe584c615327c8c4af1f213f8e1e483e49fc314642614fdf81461b4a7eec40301ed3f6e12a82e09f833f0419d83411b513f661ee842a9faf04f404b806e9fab00bc09d80d48bbf173c2ef4fd3870601ba7e8c55507e93f3e77c83f495db0cb45764fcd8b5601427e0cfc11b193f2e2848e2a9f930f0c696c59908650cce1998ad3067e34b2199c333064a2b427dfc331067a2ba21a4cfbf1b1e0d246c84fbf867e3efa7e3c329066a0ccc6d04fc586660cd41978db89c8b092c72245ff8b5217fa7e1cafb064a2bca577caf715de0c9c5844fc1868e36427dfc3411b593ef62a28284868b3ef41a283471b593ef66d383491b512bb61938aec898f11dc24e44c3898e153c2614fbb8a7a080a7dcc55f0b213ede1b784fa9f6b01e41cb4f9d83063e727d9c40708d13ace00980051d653ec61318f589f5f0c0c2f485ac9f5b15a42ca4fab97e62b140828c469f53159c28485909f4f2b5c0838aa69b6303fc5534daf9b5e04140858b8e9b5f2e7c0808be695572aac07f8a9e99e704146374cf195b230040808bc899d736bc6788ceb094e33ca6d7cfa71b5e12a46d84fa7895612bc6e14fa5825605427d1c10502162e42783cf07051d3e860678666800f16c4309832f061e001c0294f9f89ee13e425f4f9d848e18da2cfc59f03b13e6e2aa8559033d3e661108f9784ea0b427cac2e5064a0c3a7c9c1831f23093c0ec4f8f807201727c6c01b0042189e6ea83f28c3b0d9c28b86270c393e2e21b811e81f302c407c4f8985e6156a7c3c4411bf917262e485169f0b010c25044f389e63e0e17983749f033e047c186ed019e1fa27c1c0cb01a21da27c0c7110f5603344664f7f8e4a13343914f7d80d605122bfc5610afd3dee26b8e269ef30c7c1ac4f77884e0fba7bac2f909b6124a7b9c4d70a8312542a085809ee33d9c2a384ea9edf157c2bf43e18a8e0f8424b4f6d86de0e527b5c47709353da613980db05253d9e22a84389ecb140c23a84ea9ec701e411f4f61958e33341948cce9ebf06f414a4e9f9d3e01527aec41f0b053d6e0668f3e9eb315bc23a854c9eaf09ac7944b5b84562d6a1d8c3b10a5d3d561d984669ea709441194f5189ae16027a7c2fd09253d360e2849c9e9715942c04f4984c63d127a3c26305093d1606582848b93189c2e44f43834e392a7a0c47309293b9620c8ee49c27106c79945718ae2384a79fc3c7081a0f9a79ec155018e0a1279dc36309e13ce61e8844a982f07cc11f4b97982e2e5a798c5650539305e7988ba102762d0a5cbcb97182d3cde22a843a9e6b09ac1424f3387920f9a5cbcb97027a2cda798c13702722c72797ce411e5b38fc07a4f2b8a1a38aa794c20b0581066e0cd819d0ab53c9e05886d29e4b01941d1862a953302640518a989e47060c0d44f219e42117c2328c849e43367c2318c829e3f08dc03f4f1d846a3c6e0c78218807b00f402e4f1989b6135c5004f1789a2135426689fa9e2b0f2421d4f1388e6125a787c25505b531fe63f830e853f2c9c0848b0c85330a642a2829e9e1310dc1b24ecd808603aa731c4bb03c916f62f085bd00dd046e058811a9c9b398c0364e49806a393236bc09f00a1173619f83e30b9a014a36ac0ab01622c3a2e6c5cd01a91b4e0248e48841b0614114820c8d9712042bb855a8d870ea425383108d3f01e40ab4667878e10241f3465588e21252077c1bd051d03a6077801701d1190628285928283199c32a806100be19040a0466780ca01843338ee90d951a3e77c83ee8ccf1a7c78986d500be018c766806100c61a3c0958f130daa199c030806500be018c7878b33042a3bcc36946af87a20fba333c6c30dae3c2403080630cce0554095868f858a1a3a333cf150cce01e43574f159dfe1a7a787c06500c6052c78786d31e263bcc36a4f138d86166436b4f0f8d861b5c2cc8f0f06de112c2aa8f118a4213ea787c6d50d5f019402f8ebb0d5d19060b986409e1b0bac18c4f0b80f2090a784c5990da9) (ReplayFast.packedGroup 6 0xb26163820706be090c03382c902de0e743db8eb50ff61ffe51c8dcb17951ede8258ba30ffd0e7682c8b9c85930d7c1638dfb06f60bc4179801f003603b44bc859904860e34103837d174a0b2416b90490f6e40f475a839d147224c4448c4551c310e76292855b073a373425c853e8f6f3204448904f101a41543db504f81a205dc72c8bab08aa2962824d04f2091415645b8dd6a09f081c82c504991a223943d688ab116e11547eac17708d12e96108820705a23e640b6826101e22e947ea903d1d6a3cc43f4905b14713cc607882bd1e6140f64de88b7203940de1e48f66a03b3ad44878dd713953f566408fd5147a416c3f64fd581e20af480e4c819356274c20c8c80974b2e9475a8fd4974b23943d6905b11551fee75a8ba30ff6372c3f94ba381a205123ffc7ff1b961fd25cec8e51b9623721cec8b7073a2e6e8248806873b03440bb8bab174a2e8c5ce8b9b174e0e740268323048e029c30f4f31a06e201c79887b4a03b40dc4068f310f6d3f564788f31111925e612e8978940f1dac81e8be0937b2f544d54979858e045c4bc8243140e0704103835f0b3226f475a8397075a0ee47ea8ee914713f56827901d1fa93cde45b8be0937b081c1af89bd17ab3ad44d349bd9d6a38ec4de4a07a0aa090c08b81c106f6007c00d80ed06be0e5c1d683b90b32281c7748a3c940f266c503901d1e6d266e3e989c7135627044cd80d108aa0bec5ea505586f6045c179820706be415424d9058a0b711540bb8c7aa0b33ad482bc8e31b96236282ac35f11a238ec4724979858e0dec08b82f3040e0d7c0338239094222e44bc8a059d6a281482a8eb70fd141567658fd59c761fea502cee9137925e62cc8979140a3adc3f64f379c761ffa502cecb0ffe0f247ea49799dd2270245cc20711723c8475a889b11c522e646888e511370f2479b42c7858e01e444d812502aa111c1ec8221003203aa44dc0790256054c22385590f87057416842c7840e0d7c16384470aaa25643e1889b12f222e4103835f140a41424bcc8d11de6234a44dc20706be226c4bc8599140a3ad45e58edd148d2f2e75a8a2e92f3081c45cce6712f1226e103835f140a3c823e1c2c712b240e422383d90aaa15441e2835f0f86226c45c851f140a2f2a7dcc5051f712f2e1038eb509823bcc8028a8691732814103835f1d6a16645e5489b86d6081c1af88b91136321c01148b99d6a22e23e1c2c712b21f0c44c4a05990e08823e1c2070f8527fe20c8ffe930327fc50247c393021f0c06886669dcb034477247c39cce1f0a4c0ce671301321e0c7849c92b3111c1ec85590aaa0f141688c8712b140ae7bd8a42a04f102c7694c878422081c815836b06be321c813905720a1321e815836b06be321c82a90579136008a82aceb520aa199c0688ef31009415675a8ef314c5321e64380d105ae199c49fcf47127d412e3f68e15135541266eb87b4a08b03447a3502b8b320dac1af8023113640ac75a8bcb1cb228ba5e5d031179639643f950319cb22992815cfd5204f39645194fd592b62f2c643ce590fe92f2e20c895f81a20f9a4adce5914dd23be75a84ef0a0a23ba4acc44704220f642aa820711320dac1af8eb50046226c45cce5911b1226e0e684a09133396446e48978a920a122f2c1a105110b1e2f282c68f83034414442c7a0a604bc819903102c60e5c1d68117040e0d7c16383c30a7a16640ac824303421f04790895911223ad470a87e8912338543f647c186be40bc44888971d6a226472587c091334074760895a912f412444c901d112e0bec4e348999c961f0a44bc0d11795224681588911d6a40743d5489191da22e464384db11f50b1e08b82070772409c81c8161022e081c1638891022e081c75a904501a2081c08b903f2095224608b8fd501a2045c7ea903f12bd0b1e44b889b058e09841358891056615d48108898a0a7070425150519d6a3bcc522504f882e10644fe504d882e106475a89fc940f105c20c8a06a0973ad477989c8a0931f7480e899a990f1eb445588ed117205dc17d8c86a04f3c848138eb51d8225d2823c1c10939411676087c0a08705cc3a15041978a2e7c2318bc8a07f05dc09f503da07a3ad4517840f13c140f64f2840f146525667608958a077105c20488b48dbb05e436e502b913e229c45784db20552e5622b8b94a0730654110495f9d82257a81bc0d102ee2e7a81ac34b098540ce00c8220a06302dc076502f882e106420489f4a05b105c2048750a05310443b345e586d60e3403b823900ce17942518117040e0d7c8148eb50fd23adc4d350298fda3adc4d550279d8225e2790c8cd1d6a23422f2c239094617925f0cba917b6118c5f045e580ce3c842f2502587ce406e2a582849fab3b043e14f21822e081c1af812f1d963b043e18eb50f81320677389d28bcb110c2f2801d0262088245bc407116e117c2328f2107c62eaa45bd0251b3611846404899a05a157c817489789e2152423982c71131179611b81631faa179429f8023033608440ac859b0aea161c2b98f2120360c7c17d8353117222dc45a88972052220a2f2c15902c6147c2cc9027085a1792813c42d1e41407e20b841911793f5607682371faa407c0ac820706be40948138023033615742c3853f205f160c816c8fd1de623ea815cf6f115d40a613583c71eb1409e0b18d78a04b))) (q (q (ReplayFast.packedGroup 6 0x3fa416f89ae9fd30b7c2af85831fd2269216fc2df04c20a0c0d0823b212b0944849c17705c1228e70a88a2911f097411d488d84a208ea2bfc88d111e13342bf509183c21312838cba50d7241c2847c1a109451ae612e86b885bf05dc16a811705be3ada846c17708d2115c460508b85fa42260689078a0e322dc51c908911f22a3483888faa1132e9445b8a3906be23e4845880721121f92845d08b139642244d1508b82ee422c068814505bf019c16f823ea11723c4464908985fa0e2c8448f1285bf094416f50898342019c12050879eba278a842c1a10505420e10290819d56090a83fc9ff06e941f61ec8131088d41ee033824291d723b480288eaa0f3406c1f45077946641dc2089074a0ef15a42c190758b322942838c80d145229bc06882fd078e0fa246ed0710f5a22ac46e817720e7102483650719d6a229c46c840920e141a61e382fd07c92e965d2812f20d141c675a87ab11b241be0bb906d88ae11a2835c2eb06e941a62238f998ab20b425d2c8b7059622e251cc12b1173111c1788374916f04ec805839c8d73070411d439d8b321ae41ce88b88c970f342a6439d827622dc35c837b0c96007c00d80ed06be0e7245bc15902ba0b4a1cec59912b222dc81b8e59073a375c49c4a059cb226c24acc27505ae0b3a445cdd7111522e645c88e58ffe388245cce59146d1b3672c88a48d77058c16746b982761a1e09790088c970e3429e823e858f01dc11f413b858e2e5409d82c711ca192a09dc2c702760d7c3438a39174a3e6435c46878d9a2e9435d464b827622e410380610c9628144ac8ec10d0d28160308ec10c992566030805f1d95192e3258eb90cdd22e682989590276018402f820706be22e450286cd206e1aea4acc12f12b1419e1f783d307a20dea832c5790ab5415602e81fe9e7b3cf482a902b042241447da8dd520c6166c7bb83c2a0c71664830c3b90861417e06c8022a0bb05dc468505b8ad2416622d8594a0ab084479e8c81a056375464050519baa0fba827c57505721632826c17308d9412e22a8e20a087410c3e75049883e40f621187529903320400f837aa06705dc378502d88ae2952815c01b06f53cf61e88447024a0f442238f3d016e0fd279ec3d1088e04bc8198c809e6310446eb4c8181ca0fd2540c1171d8129de5408dcb14dd29ce64088fa947b1434539413b82760b1c79888e5972a28f44728079040e0d7c53b84f10a922e8c08b8f3ca03b152c21f4a3d91ca0d7c51e8f3788aa3d9c76bc5430b2929660b782dc947b28f452c8ed7018e409252cc40914b13cc6163820706be2e547988a391e6e2e947cc855f0b06403e2088a2e9f33081c75a4f378b320d7c5d28eb5148d28e65ca820706be3cdc47c8eb514713cde2cc835f1d6a29e2798c2c7027601e4472835f1e623ba47b381170a963cf2798c599147a343e47c8a809a1709741214c878ad6164a640ceb511e12f8e00f801b01d523965ca88e497b30bcc1bd48e5840e0d7c790835f040e40dc4728eb511c504ee163813b0ed52f2e1e38a5a94ef3ad47798a76974b0d7c81b4ba3a01e13c25cac37b13ff0bcc24d48f3833a321a3b5c221046b00841bd413b827608d43b5820706be23cc5ca8ba31de627fc7b58a4897473bcc5284b95840e0d7c52790051ed6292a479c13b046a1dac47c88f293ff134471348f988323b9a479c20706be23cc7798fcb1ed62a42479c35f152a40147b58a9291df068425048d188a211a23b5c23502760b1c103835f0ed51fd620587f48ed72344479876b149e40ac528476b8ed623bc40689ff100523be06888ef08323ccc7ff8a7491df40dc54048d191de23ec47688f913fe234253fcfbd0b01281e08b903e937b05dc0a248f3a0a23bcc75a903714ed201623884cb09251dae81b8a7e85930f241f442a7937a293a11ac2c7027637ec103835f06f6147c00f801b05e603b4153838d046a126c4778b9b100908d61d6837b003e006c07682f305e2147c1088dfb05922e6c5038235078623cc3b5855b0b1a09d41a881e50405281e1e188f3140e1dae2c385750ed603f45ca893e940f156c2c6827506a228060f2820091e7162c5038358859322ac47287ad08aa05dc23542a786f6007c00d80ed05e6147c6fd820706be0e5c11c84a1173628046fd851f06f60bcc1af82f1003e006c0768239046e12845cd820711e60b240fe8dcd054e09d42ba82d705590b262c5817f06a60b22479c8ed11e623e44728509099611546e14b9d840608d41004b9b8ae612fa503c1f703f2090a500c8ef100b3ad48288ef314ee2a1c40284550a1a03445f149bd8a1229224cdcd0b18b6118c68749798a0a143450048f58a0a143452547ff88aa115c51647fb883640b23eec5050a1a23d23dbcbd90ab518c612e853e868b0d14318439d9cb2297209dc25d02750b263b58f37140d04ee163837b05e6126c163859912f20b2411c813b06be081c0b78397075a0ee41ce8eb50ffe4134236439da09640bc236413b84720dec00d8599003e03b41af839707720e743db87dd06be081c75a837b003e006c07687fb0fd228e40bb84551692306409d8baa8ff70d7c1038eb5209a1fec16b8e1517351fee10882d11f3205b41308f308fbb081c4de8207209a1f7416b901c8fbb08441038f9920391ede4cd8e15101a200c3ee84db1c4d0e761af82070739) (ReplayFast.packedGroup 6 0x130a4cbc06b1d6d23662bb81e105651c463888dd911b1256e06383f491f723ac77348f3818e3baa478c0c71e0523967a388e51bad23b62c188eb880e0fba472c0c7080e0fc246ec13b07a204bc22348cd80860fd209dc5990275231613a85750ab50826479821a827704ec104835f11ca28fc6e58a369187104451848bf87920f1c52e48b98aa612fa09dc599027522de17e82fb13b104ee09d820906be40dc687413b8b3208245ca813a9157045c10382d490bb1434413c5670b21163e17b84171fc504ee09d820906be22ac45b83c911f221742398e391d6a081c21c8e3b0b1e045c413854c916f37ec1af88f910e221740d38e390a02143453e8999098607844a348aba06e23e447448a3834e374a09dc20902760dda1cec3b91f6904ee1ce813b04ba3d8a42ed03714f1209e13082d48feb154c2ab84be8fdb115465047d9875a22823e5c403165115fe22b859085bf098c73e420d9bae15fa104c20920fa0b7c10687ed0f961fd441387d90b3220d43f847cb8b320d7c10687ed10ba26ac3e5900b040e2f5242ec20d0fda08243f3812b088e1564168815d05ae054c1c682db04a22174450c5010a7d21762c98c870abe24da3f6c5990fda08341af885d14a211b47b58a4c90bb0b7c104907d0fea157c42e8f5d13c921f622b8a3290bb0b7c104907d0fea2172406c2e1101a08ca42ec35f0abe11b424d8477210d20d62af8f5c8fdb16643f6480d827a0a223f6c2df0412083470a880d106a21744d7835f116e403c0d38f4109b61fb44cb485d9dce26ba3f6c3b9134e069c71c85010fda14fa406c8a3041b166410646878ad6395a106c2df0d0e209c10688f906be20342368f6b1015209e09584470aaa156470184a0903f155c701481784ea13be2bb82ae841b0b7c104868720fa1fd447c881701a213bc1af859913a6267420b83e708da152c4e7820d050d13be40b868701a20b7c104907d0fea16648178177027e13bc1f3481d878a111a40bc68706be205c455846d1ed622a240bc2df041223e483e86870fea40ec0bb846908ae166447047f58772126c2ab87f4900715dc84847f5872e126c25185550a9e0104753468791f21a1c2cc895a8fdb0e5c128806704651a1e47c87ed06be3ad410386868fdb166481847eb834e1f023f4c66714c91ece75a820712b113262b78e5488eb069c746438b834e20a2104c4c9201608241c587a708ea41fc3f4447586be1fb423687eb20d638e428084c303a607843d587b2871741fc16f820908ea2174508806b20d60d7c521838b07120be41d689e520ea157c2c1840706a511d683f820905be11d23f0c041010511d61af906b08ea1f841af87f51006069c71c8501102e01ac1c4879b0465205e2cc8a149007166452347f58b3221823f0c59911a911d623a855f08da1f843fa806b07160e241d68803034e38e411986758a0219d2401c5830b02101c19e835313c11fd65068a0f034e38e4141850104c6130c0f089228fc311b442c885b1c72140426181d303c2209c3d5c2631c0d1e96280879b875a19d6128853e88eb205c45f88cd00d611cc71c85010a1a233c1c48f75075a22cc29f84c303de0d5a104c4c920160b7c104867508ea1f843cd87a520fe200a3d2c1a705fa1e942cc880c8f4b125c2a387f507c911d683f82df0992402c10488f90f4a0d7c3d584750b32201a3d6c501190d1eae2cc87e48f4b16643cf4797834e266233ac79720fe0d7c3d687a50f5611d617e8eb5071608a47fc420989920b7c10484750b323b94514867510f920561788f8888eb0d7c40f88c50b3211d447d481188da21ea33ac06b1d96045c80445fb8986079c29f420d8342131a104c20909920b7c10644ef878a045c223420d9dca083406885992012045c765806b207e268a106c0d10b324024503883e8413132416f8209041a1664464882309de22ba106c20d08eb0d7c23a806b07120eb424d84a309e606847a9853e88eb228420c908c841b0834408446d88ea1434275420d883205dc23484571031082610482df06be083423682fd071601ac2cc882288db1664464420d8b3223c2104c4c905be0d7c7f482bf103a082417e8e39049a0e2c7fc806b00d206142fd820c841320741af8fe900c6205445082091c72143c33a85252012045c20c817708da3adc7b7809b09b6187a40ec8a711862074277c06b2012045c75b44c985be41fc26484ef20ee081c1af8eb5202e1fa44d3812b14b2054a277c4c905be41fc10388dd11723fbc103906b06be13ba46ec35f040e41fc2648f20917321745089071148513be75a900509de290428084c289930b7c83f90171fde081c835835f0b3222e447c84c9101a28a4546812b02aa0bf422380c7078a0fa2264ceb509e213bc403846f08ea14040958a890992154422348b98b3241fc103835f11ba22e44e98eb5139522e616f88dd0b3223b4808813501da41fc103906b06be23ac45c887d145241c454648b982ee0d7c1038eb501a2405c45c81590b322c4443b806b144123ae53988c51d6a13bc27888eb0a0211bc5cd5071834e01ac11848dda0fe3b94103813506be23727f4c1351fd123b600e821a918b207c47688c505fa01ac1c54fe99dca23725d2c04100f90b7e2cc82de9473098c84248b7882228ca16fc8b7147241c416f87e78fe2157c2c184110fcd0b7e8388ba51146)) (q (ReplayFast.packedGroup 6 0x42fc384877c8a87150c21d477d9042270452d8fad136d1c2685f877d08aa3c3c49f884f10d21c241d98cc4927f11547b883630dfa36f4424477d927e28fc3be4cc58826119a52dc4551df121be20d80cf204920e622a85969027033c14447dd857616321edc3db022e166485f881310721f744358e6110dd1f763ee893f1cc23be4434493f8fba1c0c6de8862907320dc730883890270f6c08b90bf0b3224fc6628d1d10261dfc52d8dbd82f2369620984689a3b115422b8a5a998b28fc3be88139dae10ea3bec25521621dc4409877c947f09548588864927f166449f88211382398421d89b70a8642e24e0c9b11026270249fc9b91cc2270a479c5690ad624ea409c56921711f7622a8e7687b7204c1ed88f30fb9219622a84570ee1208622a8eb6902742fc1ed826f0fba09f42ac881307de42940754813a17e0f6c137827d0b32219444c845d04be0f0c28f8a3f198a204c49f8820998b421c83a850504aa347251fc8ad113e24fe1da8dbc8fbb1f740a84865884e43543eec15d1c210f6e51f82d50b320f6c12f8fef0032380c86b909f1eee41521edd057217e28fc010801d07b615442cc80e1018e0b4416a819d1fde081c701881f0a3e0b5c0ae84c102a6019c3ee820d1f5a21923eec7dd1132396449f47dd8b321f748018e5910d63f2c43347dd88ba421c3ee8da5198a12446e150bfa1b243a41e890bea1d304ac5ea8eec9fc7105c17d8fe2a1cf11cc27650d984de04ac86c509fa13e28fa68ac4091a2921964d988651e1e298a872c1a70505438e26786549e7304ac79c50e1819e3d1a86fc12b20ad437613183cd1cd5436e750831ea1b3380c86bc2bb1be143560a8815313bf00fc07547678ece277c209874ea1a739644dd50d188c60e22867c0bf01f9433612a90b09c530d7c71450cb82f211a23b3c40f08421d9a0e7c0dd039e0a4a4f5c45713d5432600c801d01d542fe09590be880b0f342288404a18f1414643481f8246207a862c56713dd430e28190c184aa14c284fc019003a427a85fc55907b228fc00c909ea17b154422550bb8a0a15ac2c850b98a0a164285bce5914e142d60ef84c49137045c44d50b38822282a858c17905c142be0678758a15b01fc0aa452f8a0a14ba855c363174542a620c85830a860f92853c1c70945429600d80751ee5428e20b8920a143098c2b2829aa13f03ac82b501f94a23cac52648b3916622f420b88d49167407c20f88b2993736e464d84631b7d42767f482cea05f40bc63d876f082628da84dc3170985426623d849aa12f0f0c1c748b187660ed445848d791d2104446b509388a2119a848c51f097d4236213868e9b7b14146de908788ae115446b507fa0c63b9a83bd0631edd41d672c88dea0c7108c208870ea0c30f041ab505f91be376438a505785a240ee0ae8150a05b126c2aa847d08f640ae1fa80d901be008a80ecfe905a1406e386841310d9405e3c0841314b931ee2118411083e1d4263bcc771af6119463d4c7788c2117c63b501188c6345a804cc791af2118c6c04fe984f609f40114fbd8b063e262b2856312153dd62288dde9ee70dec1ca4f6785ea008a7aed00102562f527a9c3631e6d3cf61b18f709e43406c21d4ef98a0a165a775c4230ee13b962bb81e108ee1302765c40707ed3ade22b89b09cfb0d8c2364d8da0be0fd240fc49b103e128a687c0c70bc93286203868e99030c5c2624bd582d638425cac1eb0985203612a880c94ef05bc0a84a599cb229b2503c06b1379279612a9092934f115c233453384aa14ca43eca4910fa3ea24a3c4571c4923ee11582888aff159c284857e91bb069c7b94209841204ec46e859906be29dc4f288fa91c710c41f747b38a4614fa104c59904110a1e0d38286841b1154816420991ba0ddc106820911ba23a41af8dcb11c108263d982091f6a04ec830906684131ecc09d820d11ba27941af8209172a20444718a11050e069c448882c91c7251c3cb8870902329e4448894c84130d7c13a8a59140e082445c88e31d6a081c40882d5034e045c143901d08da29f2471c46d151122e62bb84830ab5082610483f5072e052c16a47b38276083446e835f11721ecc79e89e507ea031c4ac8f3711c51ece4f287b307de0fd406388e3134e38c41cb49a7880e0eb422a846691c73d1c4a347b386be1eca45cc20d11ba0d7c5ca8a791b962992106c8dd041a0de400d8021027608d677e9050841b237411a820c910711542ca420d82762374106902b110601e48289063072d220e09d88dd1901083609d89a711ba220c5ca8a5917aa238c5398dd520a2101c2398b9511720832471d04b11c52f561dc853d06f6006c0e882bd00ba081245ccee11bf60d7c1cb83f501b2052c01182f31172140427548b9917228fa52cc275140e28fc52c8dd514e701d41cb4a59872e052c1fa4a3f84360b52503d06320cd220e09d89a711ba28fc4f2835f02762e5482b8a0720ce0ee42038f6f09b6375c4414a3f86be269c46e8b950f66415a519c3af08cd28462a58f66941f058c16a4a0d941a0b4a476c55f11d9269e46e813b13ca269a476cef911d9283610384f0940f0e5c71883f493cb0f4c1bd49a787de0fd420380c7134d0cf61a1833d066236324f0c557059d26ae1cb85a706ad0a1e4ad8286836f11f40db849c934f3ef42c141bb88fa06ec24e499d9cfe) (ReplayFast.packedGroup 6 0xf02890c4670a4e164288fc4371835447625784a91a7d163e01480ad026e027408e858f00a5446e1fd8bec85d30e84174830ea23302b408e4e95867e0e0c74a5117871a020403e801b00823f9c1ba45cd8052173288ac4f70a3d444e23c84fc97e704145f9511188fe3b1a679cc0119e62b6231cc3a9030618e2887c35f09f544362ae8594a2170ca46ce51098aae153c15740038806000a883c26b0535441603e8242a20715dc4598557056543fe763821513c13e4607f8bec9c8f01e41ca4c7f8092391a31cc4af0c723e42003c33b005a014a001c105000e0cbc2eb8e690022000c63f48fb91f60b8287cc25d037a08126c6c1c1098d2f661328f448c3b0f2406683e68bc711dc7a6441f978e2b5c0808bfe824304840e2849d0aae073c85a4121883e048403c81c11a15048685381b70242426424d85551b19048621990f3214e06dc251849b0aae153c23d8121205e008c0948169220605ac87f4121883e3dac24d847b063243cc0db8479043e128c853837d0a4a122c7b9802302422f642198f8f205e2bbc22e80a9026a18746998ad71a7635446a28c2d005a0b9421b811d0606182c2f14aef86922bba30ec1e908ba40bc219852321f218725ecc49b08f22f62881c2bd22030b6469250f9a05e43e230ecd0919de092c30e50ff855a07a415950fd8b06246287dc1eb055d18766848dab1b8236fc6778db509560ba430e50f99dce246220fd053083d3a9e2bb81e11901107e0db841f214e3754251849b07ea155c2a780d91d4d43d62ab854f055943ae0ee819e883f3a3c7b590eb0936153c2ab84a303ce07cc834849b08f6128c0d08f6b214e06dc8798e8f083d163e2ee85ac883f107c2c790e50045163e87a855f0b1d2e062af8b80a1ef12e42ad50f58b06163a459c5770989107e4598999083d43ce747813aa1b331ec77347fb9fd2436220fc41f0ff543c60ae816302a5436686c8022a1df146411050ed82ae054c05b8ecca1d70ef43d9501182ba053a7aec023024e40726d8cf2914dd36be105822c99eb36bc55c8db1153932a61e983f491d3146427e458f8b1e23a25adccf516b632a2735c16502d60b42094c1291cd5370e6588b6f045634325d4d01118bd2e260198b889727063c10f4a5d84de0a4250bca5d142e29ba550c37908f6127a438c87117522a840828b9297db02ac07b487190e22ab40858bec90e303fc0808abe8b1f163c22a8f5d0b2a15142b38f291521163e42988710b1e21824c2c2f106e5246622a8dc291d323a47258984883f107c48c458f8b1e21125c0c56917013bee2b58efa9e4f100c79350e986d60e3a872c3d902520dd422550d981b2049c82b49199232106449050d78aee427c2ad50d388ae260a30ec4e90c3902fe15780bf0ab52b4e196834715a542fe10c84fea16b12742ab847b08fa0a4c852c0d70045428e13882730045427e13b8279004541fe691846518c941a61558167055d26464c9850d13211076205841ca0ab375401180d907e1411e03c8392a01f156415547fba14624da3b3c7fb0ecd3ee6092844a9ebb25f44c289710b1e25aa7a9c0b90176156a298c55f0a61105e1d784169cd70f6422348bb918e0ebc45d441785ee105c6cc4cc188f2411a20eccc1135d102e735840b1cd610743a04f3787ae0dd2735c9a5082a1cfa660c9bb081a1d2a5e5c55907dd2e062b38a6a94b7080c01e81fc94ab133c5494a1786c628724eec3c91795140e17e850291472e04660481f94de41a451445318ad215ac4a1450385f627721edc4cb0a0614c209dc13b07b6207c50b8a8d114610445304a3f8822296a50bca3f1eba39ac09d881f1dba295422a8f371ea63b9c7dc835f142e107c5318e7513d9296e211877291af1064807481b9dba24ec6f18772850f114452d8e608277235c40d8e6b027609d41308559050d235e09d826f20fe39aa143c287145a235a40dd0551cd604ec13a826121ca206c46b50559cd604ec13783db1117222c773502780fe054a810c55507a632027f8c4811fe1400e24190b49db704ac168413b9cd6412c09d4a2d88461044380443b8506045c2a5843a91af3b4c6eb882891473b9c735488b88224084465413b82763d747358eeb1dcd04ee735855f0276218c2c18411083228b2431c12b10af0b5c168481b8822106442a413b903639ac8018edb103639ac801813b1146215c8138862903739ac80183db10363d7446b888a903739ac80183db103604ee1ed812b17aa112409d859a9db73d7482a88a31db6218a451c8a308221e5c49c481b9036235c4515075834e256e4ad8288a007400c51fce6b11f228fa82ac5630aca24e2775c4111dd5400e0708293038606d477ccdd507e93b5e0da81c300453ade2bb81e109020c542624a3f9cd628fc7734e7786be10e2735c3db1cb2434c70b877a9c2339644a14dc388ae29726d2c4550f01228e451888a94ef18642db45319e8214c411290e694b7045c53b8468947f108c81449db85fa0bec4ed4869856e21a24e0c2631cd51df622785948ebb0d8c75a4709881241a21edc3db0e121df43ae8f531cb227023aec75d147e3d4c72c89b6947f11547d6899e8efb1c2485f877d0ee3396470b877093831664536475d88aa27047d6875c938311540bc84690826166450d493f88a23692434c0e10521213e2288dbc8efb16644e1470987b6)))) (q (q (ReplayFast.packedGroup 6 0x76404884a50317379c59040599622028c04f8b15048e096c58e817102c6053c3ed400f8a4a2cac736809f162a2c4c0c1825103fa000454b91bf1622028c1238b2b163e062c01b8327162e2c8402e80190036379c25281d90be217dc2d48629035a06bc26f8223050215ec58e821905ae0af2000cb2b000202743e5400180022c8419a8b1d001e0e6471f80588003000458e800f82ba059c58881051619000612580011646019404f8b15236a2ca40078637165a0ac47208b1e8563027c58a804b0b563c941238b19053f14ec1e1424ba36a2ca4190834b164e0a7c02c85ab0ba22c740b38163161a0fec36a80f68003027c58a91b5001e39fc190834b053e2c7c02c802d0b5616b42d985db0bd2181c0008b2d093e092c1238b17163213dc1588ea8893f0a7c04f8b15009618bc0308b0f02c62c72000c24f00010ac62528b1f06962c9c190906b1bf60df4158818f1cda138c20c8306856310d411082bf025e2c3c223811f0ab202c416881671619093623f84f70981003e8e0824d165a02248da8b29074e2c8400785ab07462c8c02c84e1053d09361d591b681230e9c8db400f9c86176c2e88091013e2c5412684a51c8a076458b8181001e0ac45868b1d02ba05ac5888b291cd20e8c1fd8b231cfe0d2c59342b182c205a45878b2907462c8c17584f704420dec15f8e8a849b2c740b58b2907460c44591409f8f9612d404f8105161a059c58e409f963a0ac42e8809f02ce058c1cc8b0d0daa2c8412680f7165a17fc731439982ce058c0b58b0d0daa3f7459442b18b5612d4595849f1d622c7a04fd1af1626127c1cc8a9700560a5c04f80510b56174458e815d02ce058c58882b116190a7e593829f0222056c58847cba37e2c42270c34b1cfd093658e815d1622093408284b587322a5a24fc49f163109361cc816b16520eac0b18b0f152e02743e5824d16550ac61588b0e893f07b458d424d952e021c1268249162e2c7458c819502ba059c0b1816b16222c3458786d5165204140f38b13005601446e385ab0b660a5c2e8860703ca39a47ee84a507f62c8459384b5163e127c73683410ea613841a5852716491f2e03091bd1cc918de023824f095218dc31580051f9917fe3e584bb0bfd1f2e010831f0bff1f2c590439983e22c6a12cc52d0731062e0c5824b163e2c4c7368037044a09642ff81aca3830d0458f51bf82ba2c7271ece3d00a937961758de4a37b00b458f51bb8b3210c23e5c16b0f9546e60508054a36f2ca48dac16b163946ce0fc8b1aa36312ac0ec45c189ee148a12cc22504b1000625480010b813a7e0fb8b1a800300040058e9e8c07180c0ec51af83d22c6a8d6c28f1c3a010c073517184ba45c28d5c18d040946a66368ab902122f9a8d3c9af0fae034445751a59fee2a22076c03f01d90e661bf83988b83093c2e045e18bae178407b84510239468e17e8a189cbf397c1db51a19cd608228cfc12f1d6544ae28c912a861f0044187519d8d760b528cdc25d233306847f350c58ad24312579c32f06462bca8cbc3391b4d46560f08202a32705c416e5191856a38728c7c5011c5d463618f8352a317108c773518982f241ca764c2b504da3b228c3c59904bd3ff6632810517f13f0619a8fc09f17154c7fe4e6d9626124458f42ab8aee0784262855705550c4e1898e6d1f15461621383f6a307008400f827ea30307fc8bfcf8f048545f67e884a0a2f70f5c8ac5179846e283a8bbcf7707a63dca8bac023026240728b9c21500fa09028b8c1bd047509a626c83b0819309a40648284a2df0ecc3b241db8306076a8b6c549050545ae0c1824703b139be7378056a2d30c441c751678b7201ba003c0a1000d45962688786a2c71c5c0d38788a2c31fc406787b0a2bf2384067877a91ef1e3c06788f6a2bb11fc27e488d840e22328adcf5300454566225915782ca11128aac21105a9454e1908c7aa01b0dbc8065151857a07f2133c2670509453e01080192139453601c807ea297010c6ff80e502620b42474c47f11d145261c6803f00fd451e05b80bb088d451615a8e9aa2871464756514194d61e3c2068a4ca01f1544807459f8752167a7d7c3fd1f213e9e01682e707063ebc5fb4967841625941b1896697ef025402a454388aa150c2c84bf385f2124a562cfa7022204145ff4aa5954a04440828bf6954b2b145524aa3954604445f94ac5820e2b32551cac5020e2a8a89fc01d01c944f605880f6a2773d4c07251398162047289bc19b043144d628f84c0a267009c029512187fa1d42804c35f08893e4e035870c996f018c0308b32994f182c2df47d1994e12ac65b84911ab91bbe37781790fa1329e653849119b931de63b900890a3056c0a8484d807637e230ac03b01d50c46175831e802712a47c985f70c521382006c6150622003400986369093115c423c84702f205dc37448478e8205cc3e645a387560e7c23343cf8baa168c1e78bec904b0dbc22546fd904a214c37e8ed310911bf642488250dfa214a1ccc399076d209642488470d0e2092423c2b90b322144423884109b2134c4258f6b1099211e2cc88492242211c898c4270b1a44be2a883eea243115c2b4885108124482783c2bb038a3c1a37ec4150df93e0e2aa8f83089521a61368868a25b07842bb912b88fe1302894c2071ccd449e1b88444a24b37340fe5123871a) (q (ReplayFast.packedGroup 6 0x365e17e8804986b368c6cb843718693bb60b58eee93c308544f085fc961304ac8068eed01ba2c228fcc36f02c611228fbc9e90a0627f2893cc8d224e008a806c39904de04ac8068b251dee42b28dece7b0ab52c5658a91f29d5b39fc75651b3a37a46ca8fac16902c23fca8f9d00b1dda084464651f182b2055a076d05101d9429606e90a4a3df08542fe8557233947b61728300a3d70f1c1f351e3a3c60a4a8f4c0e11d9e15641f851e781c20fd28f2c43506e5478e2ac83f4a3b306f47674d71838a3b12673cd8b19ce12ac6b84c0ba3b2302a71fce3f22793b6e1378edaa3c303848efc3f523bb15641485137880e375a885d1d918112c262ac8c8d160b085c16a4afb842a05ac169496992d22c148858da895e744dc27f496f86be372a4b4cb0915e62bea4b2c96f12ca0ecc4b4496f875e0ed44b74d019b1635dc2748d008007355c69f83a71a7e31c46a68c0300062b6a8cbd039047536e664f84651b752d2e1128b4a9b5b0c9c8cb4da19b4236b41918db8a3b731c42968c5a9673017c0328b38985f31bc5b88139185d31fe05580ff0c8631fa504cb0d14113c9e0308f26a3b3476420183fb1ad547666b683fd1b01475e18a87f4a3ab156c646c3d907ae008a629cca3191a12bc629519984a246628e9c45714c5474621886aea39f121c10984fca39b085411f51cb82620f640624259814e0ce412c51b1830646c28e4c3fb2279471e1048ed4a38b471464a845f1935456e01d915aa38b118464d511d9ab6447466c51c394ba387416c471596221bcc0688714a3830b6469140518052027408580509cdf0ca473751bf885a0d4a8decc7b08261d62737ce85005a39ba5aec06300be2d728dbc215222546d62ac83d307aa3b5c76751b398f61dec21089f4980f0fe41fd8c06a35f154c2ab84c0a1d7084c24390eaa357084c0cf51a987aa03928bdc567110545b620d861ca2c316742f381ac992f1f5445680cb0e91318e08c82c2839b126c76f81cd09452fee1df8d528e2f06cc0df8022819b1c5c8b080cd0196235238bc76f0dea034438b4bf198062fc42488bfa98bb318c62e8529192d318e296852718c5455e5df8c6501fe2fe23e4c74902ee1bca371c6e302f21f22899c13705b93bd608b8ef4a237154c2ac819b04414466060813295e70cb4579451d86d645ea007c39b001d12ee25d851c97ef02548994027804e2fda081c1032235441e09b9118a1ef053452a50ed86a2394265bc05f196d3c9e1d38f26817f09e405f50178ae61302775ceeb202d02f600b80bc917309dc45c509ba356080a70dc0431c3541fe35780e8a067091c8d85029803e03f2220c44106f5404627b8e009ff715447fd4e2981be03647f847d39c5205cc0bc87d29c5340cc3a342cd88ce38a421c42c7859a0b1c7f44ffd884e1aba7e6c26b0ae13e7e0f0851c9ecf43b41214f4f899e11c45f94f2fa20e18cc6e74a939e5e2a4c2868a949e5f14142848a909e333ff45674f1780d608ca784c01b062d3ac623f848304413aa61b7915907b2039c01f8f6c9d3f41fc6924e9ba3063a8274cc217033d3a2e6258bf5020a2b1a15bc2b71d3539b62388f4e9c8b38847738e4388c20b72720c39b076d329e0198301194e01ba71ed16d0929379e2fc85551049284e1af8ed48333078425c8059033209fa4ebc33913ad276e4ed89e705f2284a6e3c0df1ecd35ce08281071535163e085858e9a37155c24d4d1996261224706801901c9342e8ab8132844f019c1138b5a971f3a8418b4b2d8032007407349d7870a12444eb4b2b870a0e0c6b945cd815a1732594c3a31e112c9e0a9803f02a12c96021804102a92a1e15d80ee94ab00fc03e44dd856e387226acea106350efe1df84dd14aa136c26a8a8694ab1374547848b09ba2952591c021043116f60198097027216f408e4a75842a090251eca3d14e92c5606e8b14964306fc6854b1fa28623a46fe8f9e963b126c8538ede963714648884b1987720e5a58bc1bd22892c560e483989627007c00d80e496232c4406680cf0f5d2c463f780cb11a52c362118b0c918710644614b0f901e032c47e4b0d8826106c51b4ac597fa2f140808ad4954f2a9c6dd85291a312a9e293852b1a352a7622b8a56941328243b784090ef52a5e04e8f2e883f107c54b8b8f021e2a9a54bc10902062a72504c4192051280e2a8855905591f2e56291a8839709cc06b81ca8dab09d42ff46a984c642147624637853a0fec70c462f86be391a2ffce6b1dd917f610a84fe8bf30dbc27f453b8392038c14944df80f60e52125c0a3049512d601d8e98893f058c80843bf9e2e3c645018a0880070274001439984de0a4a158c0610285096e0ed802b1c79092e12485c4835f0bb41fa418b87360c8c2fc409f888e0dea048c2d10441016625990f6801b027408880528003000459291bf16222c740b5800c801f0c8c742400d88c62ca2000c00d163200048d98a96801b2cac0008a97237e2c4404f8b15048e028c0078321069a2c8425580910019003e00783bf013e2c541238b2b00022a5c02e803d1cda128c00c801b004a2c4c0c1805903b217c42d481ad0446089458b821b072a13dc596909b0a522a1a02cc4a50956062a007c001152e46fc58880a3013e2c541238b2b0096149474f8b13001e060c02e8e6d0946006c354875300b218042fe85f30c56) (ReplayFast.packedGroup 6 0x160a372c5650b0601f442f86e48f0b431c3c2485f9ed6217c89b868e90bf01f426888c31bad1ece527885f1eae25ea03ec07d0dd21ecc41ad18b0e511ece2b2807d21f51dfe631877e8a7714ec6ea4305883210444964015802a182c18244159276105439146e589ae28fa2bec411128114ee1089202846b2fe40848ace81c31ba449a84d7126101f62be9243046a01f40708ab680fb1ba441a857d00fa08d412e908107721eca11ac57d04ba15ec374807d239606cc92181bf046908fe2bc8f52825b0b640bf816c80fb20d403e92430abe3b4468d407d8afa097403e918f0a7d01f62be883500fa2da42be857b00fa097492186e9025a2c8485a855f03663b44828412d8dd201f42be8835248615ec09681bf174a06cc6ea825d047e2bb481c903507dd04b612e90b480fb15f412e9243025a06f4137853b0486476403e412d8afa20d4921812d164238a429b86e5042206cc0ef827b033d1b963fd8dd5062a0bd43fa91a0825b1ba42bd8835248615f412e8a9d24722bb4096815d02d6082415e82cb1fe62e94773842310ca30bc6a386e50dd60d8c378412d837e375409687171fe20c5417a837722963c0291cc25d0dd215ec15e9082a46f048c7594b6984ba06f48b88b6920720d3429b84c2a39745448cbcdcd04752e561a68b94a20b1f2c920431381620c4a590c0731641420612e908122e142d68cb9150a10337340de9080a0c704bc91b4e73825e39cc22485591cd539ce097844a96d3465c0ff423f84ba090c11f81b321dd2a7600c81b3220904b600f8017025a40724bac209089123e61a582f490b313343b947319412160a388c9751262290c7ab88588afb1cc42be902d2485073e0e781c521691c1e22a8a9c8afb1cc45b4857d1dce101c47c91e30e0e1c4491c4707899a39cc21187069ce71e5c6ec4b698afa20c477349c787720e3c8748dfb06ad1cc69218ee7080e1a3c773857d11f21ba44e384cd0e62143464349c79356108c3a249aba47e0b72388c4230e222da43c248f98dd2108c7bf48d7877226ac73a48319186133446b47b584fa472a398c7b515ea271a2bec8f924863b9c20391e324863b9c47c8f6b0276101c2be86e920c61cc472d8e4b018e3c0c1f883c51ce6123c91a47318e62496c3cb82630df215c4418525b88222402396c72d0e35496692a81c3036a493a92bc57b14114956147829501ba428a927d0a521460a4247cc57b11f21ba477384071412494c70c86af249d494e8c586de91f3385437488f9121215942c18e19080e1abc4104909a3161c6a47cc8f90aca102c2c148f991f2242262bc20b18ad1cb63a386fb1eae1cb2928c26f1be249440b18e02a4a309bc6f88e01059d493e6f18864a3f709c48fd524d8aca160c76e8af51149492e76e8888a303098c2b288e58506123c472854c9f833b744144d1b877239d43578d1a9eb345c40de825d1b9a460276fc5830ac6159449e4e4395ea3b9a5b4c2631eb223961e288e495db3b7c11d483596d2159441a8aed0b052da641a86e916d12bd67218e1895db15ec8d94ae99f822bb4574833915e92b4e5698ad5066a34e2487c90f1c2e1c8a3dac90f1c2a1ed2784cf0900b926267ab8988a4933fc42605081a10207fa923cf5301cd4916020804302ad48f628285c6a1f7488c2c1500988da113c8044d1b9bf60d4a374c6e9036e2c7400b92431baa346c86cc0d907e9346e92186e9163a005c0db8dd51a3637a491e8efd07e5346e86c86e91a362c7400f8f6b1dfa128c7bc81f70936128c7bc854f21f5490e2bd8a091dcd49064328d50a47f05dc377523d816a039402184a29dbf2e9411f497f9dbe126a3afce0d1ea51cc64bf84150e6101ae376875f00d61c124d5c311135537663898dd911b5047e056811e8dd31ba490f523b84ba3f9a91cc41114bd1ba626686e91dce108c2088774a46f32342264a4194be199c5205235841a165268ccd19227548ce1e89158a46318541ae522f87a2156a714c5551c520fd2916cdd521ad48ae1ae803b07ed48860719220a01b059422547bf8aaa38a41f847bd8f7a116c3df4eeb84ea403416848b98a7207fa374c6e91dba220e8c587408dd3436475b8ee70afa3b74211857b1412220c70a86e89107101c2bd88b911063baa914c0b70265489e1888356a44b1564770909ea447108c2088778a443036c01148b987a23c0445c80df20a9078e0f188b2a43f28fc773521d9dba26ca90dc0b5055d257e1e3895ea433070c90bce0314ba485605b80e6a15f0db426f4edb889e386258acedb02d62c5245ed0af1179248690989210ad6395c4fa521396d246cc6eb51e381c2478a908c07902a5483e70c844f0586045c7f952079c4e483c26b9206a41f1d4c6ec89eca3c746d41f84c4798122b8c0828c788337066c10f4be5818e3b2a5b5c0f318052da638e8dd912352ade1fa91e307aa0f4c0e481b900452a8e5518ab7188e04245f24ab795462ada1c0d20f16d60e041bf8b6896d734bc1c28b6aa41f2db46a183831a6148361228cc6a3e347c40aa520b88620fda81ed03d13f948260708a5c954b2a9462f52079dba27ca902d09f055d25ae4b58e5b1179480e0ef8f9aa3fb47f445e520180ba0802428c16110a147fe0709190a3fb069c422503b82c640ea8fdcb2d052536561b18d94a01b05841564eef834e38f26d1c0790481))) (q (q (ReplayFast.packedGroup 6 0x30e23a9c6e50e1a1bd43ca89e50e951cee0e480bc8e3b05dc39d413385b205fc78c87510d0e1c7205ec25f040902e616c8f18813305fc04c80ef037a3d7c13781c921f202e4744801b085639e43e580bd124237bc54d40bd82fe1f2c16c80bd06362b4c3b3916d1d520eea05ecdef078640bc57f8ae281730264077827304de15641388f5f01c630e4793813301fa3f0a04cc0990b3246cc21580b9038602f4371829101ce02ec05b882514ce05fc817845d007a441204cc0b9038602f437182912366039c05d80b7104a007c53381b502fe10ac3a98def2432079473583c304be38c401e83190ece1f2c04c4753817207140e191b3017a1b8c1488a670856039c00f817f078600f43e589eb15651b8e13790a31646292205ec6e30b321b8c8d980b9038a070c0d0817f077630b46f780bd0ece470c18d803d0f960d143a952198ece4402616d1b308551b8e05c81c3010606d48d9817f086640bc8e190a300460a4405b921916de31b461681390dc5486621983bd007a27aa8e1c01f01ce470a8eed02f0866470e8e18d24817b02f407e51b3839246ca824d0490f1146ce8ee85990172070c0da8c39215e12146ea91b304de156c2bc91430a320bac1de85faa36747742cc80b9036a070c61c801f1baa05fc79380fd2365477605c81b5038630e42428dd523ba09bc2ad81c91baa097c4718573213547760e281c91952007c07e848502fe0a2c7a0855b0aba46cc8ee88650b2947762b9845d19e6290c54151b385b2260421887cb22d945f60b0816705a11d6e91f874481730a541478df10ab2154c2ab82d901723a2401d875b15e616644908433205e39fc6b08ae3065235aa3adc0b91d8a0a54744803b1be20b640bf8e7908561d9c3e58d6118f23024376916d1d520eec3ad874d1af145b622e88651b0102e61478295017237c413892211e8204cc73c8fc388ba04b245fc8bf07cd3d061b892329493155c6a290a28a3b147401144999e8212646fb865505fa2922521ca431a393efe28485929e4f0dc48ac4a8b91862a2a6dbc5310b29369e5048d73885a294e22e8a529a8b0db427f4a539232354225ec203097a0d6251dc2fd14a524be497889114752bde2d390ed072d2b6e72c8774952b2a0c57b4a8b94fa3ccc5264a8395b631c40828c0294871c1c265820c943f34746798e590ef126564078a53150645b43ca496d862a0bbc83249579b5633bc31c8cc29297086491c49278622247e1e0835290ff21fc54a89951eae255a381c6f711221c0a0e4c03d00ba00ec14a41b9a4aa06e40e4924e909725b44938a1f1eae212a43ac875123e252a4c4ca4305ee287a48fc9891515245e48f83b3122d2bfe6bc833b1ac12bbe21b8afe86932bbc1a48fbf1f852d1e77386f4965f2cbc6b98b469a8314f4102474d8eae0ecc3a64d178ab20f4c910829299db3c7467643139aa22ffc69d8d551a8a0c4c6164b0197f6260658091b292f325e44c04c39a14645f25b3c3af076a1d8a580cc7b24050fce8ee83f295ef21946ab4acd876a3472564c55105e91d4e3aa875720321d4a199c3331eb52ace9038758955b2ab425484ab1a812ab666784a719b52a6e3ab87550a124902197ce7f15a50c4e2578312813348645648b01065e2acc57b8a9b159a2ab45838099048e3c9a197c32f1a752c0668b8b011822369c61c8db7048e2d9c7934417876a28ac20b8a52a483321c38e52398a4213f290cc9871aa133b62908ce99cf613f2564cac919d20cbc6765213803e006c07351339d120a5285dc6df21761bca574c26f23a927ae18b8344930f11544f5496995d225a2439c4d309b225244398f57130d3f0e1a48fc29a6f44cc69b834706722b4269bcadb067634da901c421081e1dea8f3c4031a81427e1378a5d236a427a8e5c55705e946d62ab8481090645f691082909eb745f469947df93ea1f7c4f48f5b0eb146b63bd81730ff137ae105886094cf0a3c14880431bd5253e3c5894f01e6299a204c87d08123f2c533517d95ae0ca469d4ad395a634fa899cd4d15aa0d04698509f87da156a826c3b5209906ee8be8ca91ee6010477c81bb00f540fe28e909e8d971b2c7f890d69ca7394c8998e5aa07740ec7ae4ef59faa3bd481f47858f0a1e1a8d0c2071b9d463e75c8658a2ef3e045cf514b926a3f2c499492f926645ec497504395163f2c5424b118ebe039a38ac71516221db24bbc85b1eae25da0e5c1cb03993f368da91e68dbb05dc36e4f9b9baa08447cd498d94ce1e2c7e6898c8fab05e43ea46ed8dda05dc821513786360bb41f750e59ffa45da2e6c0950b993dfe3748f7ea16b15ec9094dc7803e439259cc061167118de1f68dc6879f15a431b40b381660f3a74ac26d2359178605885e08b9b00cc74a422784a2089a087c10f0b99230e46191408b3f093c2cf47cf9cf22142376c7cf02f21bb269fcd371a7e0c8c6a64edf824e3b5a505c2f50aa213123adc2fb05f2248c3ad80f3141538a66b78ae706523592650c221048130be1108da296d30dd4919497b92f616123d9c7b31269189e0da81c3051a189a567d2211dae0a5255bc1e120d12a7690c8df092f73d2c18249318af628242c2485fa28a036c76b46e580fa389a2b1c58100fb1ba4372807d082b0c14773407d80fa134437485631dbe3dac20a456399421056374807d09ae1b9449d8563082a) (ReplayFast.packedGroup 6 0xa3c65a8261091e00c41148185045a19b441681a90ad6179c2a683cb0b391c0e43e8a4e8df32a3c7e58a8887b71b945498e2b07b51bc6404898f14f6318c4a846eb890237ec84846e388ba12445218d6287b71b945498c8712a50efe40f8a50862724646db42f79bba130a15fc2f705f62882139c2f905f6285211acf57151908c64c18db110d908b61df88608267041c16e412d8dca146c09940b9846a349204cc753013202e40de81c3057e04b4139826f14ba48547358e0305a20b542cc81c5037a297406383132426070c39d831f040e06841ed91f907820d4c203822d046201ac371901904aa1d12371cfc507d61db21edc73b07b6157447943db8e762b3a139c12d057e02e40e181bd0e4e0a442cc86e3038a06f40da821f04e6155c2a9855905b2070c0bf86eb0a3a45643f0906b21221c943c286f1022e0b0c39b87350df20f6c39946f1888e2e5c22790bb0de11bae381877d0e311b8e2ab85530ab20b640bf8af321461b8c1b887e122322e5c36f88910dd51c9e05c812d037a0afc0e181b50ea6039c42d821f0b321c9c392899306263d5c4c68fcb0f211c9e4c98def080e02ec0638703228e113c70c872d1dea1b7a381c2d908ba2194381877d19fe082c393485b8172070c3a980e7025a0afc39d85990e4a1df476d91468efb219470c473b8ae611fc923412d8172070c0de8753025a1cec13792168e7704b44aa82bf017205fc3a982d90e760a4413980fd22ad1cee2cc81c50386039c70680bb242a0a2c0da873b23aa15743be84468e770b6439d412d92aa0afc04c80b9038607140de81b503421d4c096826f14ba079490a8e6b05a20b542cc8a5d01ce216c3ee855d20fa23ce4798595153611c438349499aa6290c6a8485b8a4213a412f820714ba484c18f80c702fe101c1a88b9520c647e427c92470aba216c376894918a631748e985949293297c343894890b7216c556865490b7216c1f58f3f2345216e525885b1b8a26a25cac407018e23cc54d854708e20f9c4974acfa48e11bc54d88f391e648d254dc49514862a6a096c955057e02e40e181c5037a0b6409682910ab2154c2ab859921462bcc1b8873a825b255405c875303864854096473b88ba1cea096ce79025a113c54dc5950ad215ac2b3893c92ab0afc04c80b9038606f40bf87530ae637bc4aa8acf051648547018a9a959f0a4413980fd19ea07ac1a78f8a953706f40e19215248e39e416c817f15fe3e0c57b8f1892ab11fc923829104e6428c07e831519ea07ac7c542bf8172070c3a9895504de29740738e6b057e2a6a418c8310b012a6e2168a091aa241f443243139cb21c0215fc95504de1d4c05c81c314ba48542cd81bd1c060b54735917d057e02640da817f153607942168a0902fe1f2c90a92130af20c7c8ad84f509f20c4c66a4a9b8a3210b43e581f5172a14fa4b6cee71c321caa4aac2d90ea625b44aa420589961e5205cc75301320a541478df12266098401f805b040a39e4120820701720b044c9ce590e5d25b63a9842c840b155c7a68df105b2154c0bf82050fba282465c8d6118f2360c24886ec840b016c1029187085925565048d248ea7264c3a98099159e264c0e181bd036a109c4aa826f14ba375406d896d06a207d429f92511cf61464832496d92aa29744c981c3036a3754910826f22fa02642138407159e06f44b68357075a14f410181e5213e46d42ae82f524a20dc47358a9b10ca119a5e5c17f0dda01ac5a44a9b82fe43f46794955a3be264c04c8427080e2b3c0e281b507da2a6c1a881f50a7e14049108aff22b23d041af86e512a92bfe73c92291f852a6e04c8e7907da264c14580db084e2b3c0da92210132070c0de896d06ae14f41018ddd153614dc6744a9b85b205fc78c8a9a959f264c0e181b51baa2b3c1f74ab382ee1d2a4c9c28f17960a3c13885571be20a5404c84271e9a264c2cd825d22e207f4841922120720db473a49938132264c1a88d410179264e6f882950132109c203828f04e2155c2ac80e31ed22acc2d3834f159e0e5c57f8ddd03de14fc28081e511d21b9491082f506be0ddc4aacc2d1c72264c9078954985b1bb48368a6495ff0a3c1388df11f1607f410c853919d20b643728d29155a2b8c572c45714d52b8e70c8952959f0264213859a9567026414782711ed20d5c10081e5062a2b3a54ec3231ac927ae19683271abd1c963948fcb0e4913a612f909a87e735d467e84e91b090efe5288f2912f904ce5498d2a81330264077855304de04cc559842b026702647af80ef04e2488413781c905b209cc07e8133077e2b4c175923308ba0fcc4328d7b1ac60cec57243f381de09bc13980fd01710efe0e490f9078502e60bf80b8813302641df83f304de2a721f9c3bf01320fcc4f582910aa62ace2c68a4893d707244f58599149340bc88049eb85b21b940bf8e790f9629246f7851b0ece31e46c287d30a0a1f221f9c42b077f026492889eb07e6036c1df89eb0b3202640bf8a9b01fa07243e54a9b8dca292639c872b04d61b9438687391e521e4a4f5d1bb077f026492881c9077d1cee6948a431a4d0efe39d83bf0ea706d40e19050877f1cec0da81c3187232a439d81c5036a070c4f580990ea629242c383be949315cc21847538e760a2c0da81c313d604cc61c8ea107862b4a1dfc17f0ea60efc54149eba052)) (q (ReplayFast.packedGroup 6 0x21d20f3c00501320b64009909903ce11741488d871ac612442468a9a852334747e587068517426416c8d8b03ce290c22e8d8883cf0dac1eb8fb8839329446f5897c8363141482141ab91ea0a9a096c1bd185d004e13980990902004c18a82f317360caa009c273000a178c04c8feb0dca0b640098921025a13cc72391e1205e10a443f823509b2360a096c4c30fea0a3c0f392030862344c6c28d830a5242da009c481173613cc84b4005804209cc16c8099000a13cc17781b1035613ec00981bd039204b2009c00505de3d340d881ab013209cc27984fb05b2004c43a884b076613a41a6914d1abe2cac5bc401385b200141778021036206ac04c827309e613ec8f0821f003e0a2c1ed81c903420afc3ee85530aba0a4407e80c705da004c17a82fd066e132c3208a22866f199c50d42f58e061ecc863914a85db0fcc6048a590996253a15fc34f09d107260e4828e85171b948f084f305b235946bb8d8b15260a2c3ee8553051e068424c428b869e0d2c5008d7d03420dfc6fb41c98aa628041a787dc835706c400282ef1e9a02648f084f305da0084139828b035606f40e441ab87760b6410f82bf12f206ac6bf844b122e045c1618964857f0afc17a887509a621cc54242f5877613642678a2513b60ebc6af42bf9aca362c6808989116e0a9a145c00505de0264279827309f506c600282ef01324784279827305b20c541dd84fb0dca0a04490902f085206c2140c3150ea506c620b8d7880273c4c2048a58800b02648f08005002609cc0d8828f038a0bcc140828b057e1f72145c099000a06c4147828b01de09cc17984e903d6004c8f081c50522031c0d08407066e0bd423783510a16111422783a910ea3d5442543a9892a0b6424b8d2b075212f625484a719bd0ea61d482fd23d628621d4c93312ee1c0a19bc02100360f1464683e7125e1c4480c87b285e7120456484be851700140098273013247840d8828f038a0a2c140842b0b1a0afe2a8854f05e90a2e2408b9b057d0a063728a9305b206c46b380ef234a3f2c43f41b18ab2472a0d5c2d9077625e41d48d7f1ace340c392872d116e0dfc4b38840800b004c37282e3004209cc16c828105e60cdc5cd84bd0642418448f83510516088c0de81e5052a18e46958cad09ca06ac00281b089cb179c2f6860d0c521b0c27285271ad118e63158cad0922357431c8cdc8c57359c2488cbe852b362c6b78cbd0c723392145c337097a41848a680990036161c40a82950516055c0ac90ac852b0b6419b8f070042004c10f809923c20d7c13982f3173612f4203906106a2453414a80c70dc618ac6b38d5d16e6357c6b28cfb196a149c253822910f11b8e43a871114823d948f58a608c570b646948491195912f613982f3066e2e6c783809923c2004c25e41c98392280225ec3bb06be0b643be83a985b225e4392872d1c72359c17e89d8866f026400982730e6a0f6c195d1e105e6130c8eb84bf051e10b40f581e70979004e139848509f61214139873b17360cdc493809904e6121439d8b9b066e0cac1b8845d064235c400d801f05b204d41a8850b037a33a46e681fd046e0ea45218d7b1b1232ec67185270dc6004a285c45d05b204d48a683a9148635b46bd8d631b122dec2538527070a28921d4c45d1b1635bc6be8d6516fa361c02683a900be026c5c487071a3a16dc285862a8657008450081bd06550cde13984850e762e6c0e483368efb1df44f58d5d067235a23becd6f153a35f219bc021140206f4274432b890a00844a542bf88520cda139c09924b2026419584f300420bbc7318273057e166437282ed22b20c4a15fd0bf037a09740fe427386560264139851f05de13cc15f831d0ea74784258c42b1bdd09ce04c832b23c20bb427982d909621b9428d831522b209ca258cd7106560bbc258866d862a19b2258c099065647840108e6305da006c219902f24022fec8ee828b096113ce175925886570cac279875307cb14dc1c742359316253411a887687c30fac1f083e48ea7026419584f30b361d4c28d85730a36496424090908ea7391c399d259090a1bae5918d4489e70cac279859901320cac8f084f30dd60ee48df46eb85b210cc81789211ac235ac19183270a6e35f2279c09924b20db41b5851b0b3615cc375432b89e6166419580990efa0a3c14881c301ae1ccc3a9855101de1e163c284c51e22146a3c2cddd09fe147a399cff11cf6146a19bc3bb066d13ce27980ef037a09c42cd825d22e243bc89244f38e660264279832b23c61e140da81eb141237a48f1925905b2202440f86e51ad635846c18ce10956469240fc485217d20262408a0a8f0b0a3c3bec5590aae1d4e17a92588e670264279873b0e6614dc1ad473b89e6247c04c873589e61cce8f18a4889e702648f0842c82db05340a5816c8657026492c832b102a0cf62ae85010b250cde1a9832512410cae195833706a614dc1e0433781320cac8f09218865702648f084f30a0210b42cc8521013249642a991e106be42441b885c7190e24b481b8938864b0cdc19e83251b3a0cac6c8472d93f23f2c4fd4337866e3682393c51924a10cde6d68d99065a363a192c337064a36a2392c9e31f96279a38cc37105e919b61758f1087970bac3fa42bf862a3c42139c429205e117448c8d80845b09cc15f8a4683531b9402f82d90502) (ReplayFast.packedGroup 6 0x93a189cdcd233901ee002807b052307dc728839880f70a04061800504de0aec189828d036a070c0f981e900f63be40bf917d205e10cc4388433205e14fc0bf8b47077a3fac18c83490e3a0a42189c0050576030c137839906263da40718ce91cf6085c27d9221067b15e440a43138732001415d80c3242640bc219831b06923b9c3ef424f86f6093a148cabf18be32746278c8919062a64194859e825f1d2c0b987d68187001415d812f0dca030c1488b1506250a46061812f0275030e14085e3025e001415d826f0522030c0de825d22e20e641218207007e0cf428084090a763da47f8855b0aba164a204c17f0dca484c2168a09242a039c05d8e6b013e113448c88111932439c3e9433d8a7e0ee452a40c385220a04097826f000a0aec20480c3233a380410d8399067a008425c83751ce61b9418944b99a362bdc45c40c385220a04137812f0812130c18a86e5000a45f415d84b9051a07cc7018ed70a7e1ed406183ad07ea282431544b9800a0aec09786e505220a04137840909860c541cc833d1ed2038c924807b0aba39ac58c83751daa12ce48c8594874b25343438a64867b09bc8fd82be85230a041378291067a06f412e824307323e3c01f81ff09720164259853b248d0cf6137812f08120a448ce821b0042382c19e8c80852304bc3728281000a09bc15d8291037a09746c682430a7e445c7358e73130210c448c8dbf1986367c2488810857f086c8ce429184de04bc204800505760a442188627000a0aec218899d025e1b94137839901c61abc127c431130205fc8be845d123233bc6da8dc11932330c609805d049e01941d28e33160d0a46002817f057609bc097840909861b948be902f08661f7c15f81a1051a07dc438876f038a0a441e542bf8732484c18b412f8502001415d88e92286146410b82bf0bf60e642f3812f24420c541b884c303da07c429f8359075a101c315c91908cd04be00282812286146415f85fb0c56179c1cc80c7057609bc50492130c72387c29f83b906e639ac195812f103a0f9a31cc74b0fae251c4dd462b800a0a048a18519057e17ec1cc826f05763b3c24c842d062a130c0f883588bf709bc0f981e90a7e130c1dc831506e639ac83e8ed68bcf0a0428c82bf0abe001447482170732179c9108315098607c476883588bcf157c00282bb0e610afe2fd800505760a0428c9143133a07b4474821703d2179c29f8399163645241d681f11ae209bc8be82bf09323fac1de42bf886640bc0bf862b0c72228c15f86c385221d6231ccee30e1918ae3a582bf107d17ee00282bb050214648a1899d11d2085c0f485e70bdb40bc77345e79a2e238a299c2110a651206240878e8a6709bc8ce450b93a63cac4e7449984de126485244e584de12c610a919c8933085c8ce43a98752160a249c26f01b6038c73d919d042e10a2246c9cf0903464c40544299baa419220bc6ed05ba272a088ce01233904260848111020e2aa2084cabb02122fa2204cfef23390fce3e387392326258a022c07700890f6e23f84fd1bba13021e5c3e10f110ea69118f7b147d0cde1f5832b8fe226bc8c9876e85eb2f4460680ff18f90bce23f81df23550bbe12181ed04990bb63c48a4714f2187440342bf965e3eac1158aa4854f1e5414acf0f0e950a463c482fb0edd0a3e55986f485170fc42a890208503001415d859a846b08d471442739e1a0c64010881e846b08d456e83351ab908d61a0832715bd079e40a80228363262c1058876825b1e4c3b287891ff21dba04ccc8d088d004e6a98c71020e300a002c099000a09bc6f8925901de04ec24280131fd604b427d8815036216642bc41b185d62e6c2fd832b077904b604c800524b209bc077813b002637c40e29209025a06c40e4845d1fd612144a48767124e13ea0e4c12b07ae0dc422541b1825a37bc2cd412d800a026413780ef027649640098485241210b409681b102d62c240e4848509f50726148910d102906c60029237013104b61408b9a802704b42cc8521002604b42808099000a496413780ef0276121452e917d018e37c40e181b5241215cc18a8def15d2156c40a84c5080e0f140f58357075a0f041ca814d07ce11740d887ff19e506c63b686ff0a661cfa096c013000a026413780ef1be2166c09182d5202239d4002826f01de37c404c8123246e05740e190268173321c49b40138132001490480130b3212c42904013800a09bc0778df1036a166c39381e50a72296a002c09924b209cc0028013025a079c0028de90b3202e20d4c2fd07c102e604c8273000a004c09686e523c208d416c8021043e02e419082e3003606a41dc89c70a7e0e3c0fa81ef05d60a5431587d1039226420d4c2d9046a01fc145899103620724238828f05fa124c67d849716e606840d4428f9256214c7ab8a288517359c7158ff681731b948f0801f062a475c19584c3051e07ac50480fd085a02e2096c01b003e0084674821901de06f412e91d703ca07f2009c00504e6004c09681e781de446c8b8412d813200141398013025902e605c83f30f2504b6010821f0dca0b648f08de90b32248411a902f085235840968cfc8027121400984fb01de0f2c7ac41c990f62a447ab8952836329442868a4c825b0bec0e440138036007c010821919d1001613980051fd60264010812d2132004c14581e70362))))) (q (q (q (ReplayFast.packedGroup 6 0xc2c4f44273a3a205ea135c00504da299c157417b817200140bd842904d63c1c2ba82731622005c74a427382f602e4002826b0b3215d41369069039e07ac827842721b60eec4b4898712f243142c8426b818624645c08594845b08b48fb417b81720014136817b04e609ac2cc8575056e299c15781eb21b64182135c2730172001458b817b0852073c0da826d2426299c13581eb08990fa637c83e9234a4064204427382f602e40028273069310ac82742738852073c0bd80b9000a2c5c13980c3000a2c5c0da826d2426299c217844d03d60d244fa905b13ed1136157854f06e642fa0bdc0c301720014136842901c6036c73d817b0aea157425944298172109670e8004882f29ac5268709144d102651d8a2a87d3125c2a3847107d229320d8c1b11519093e127802287e72da440a923285db29943c482ed081a291a1f2c7e9148d0f864dd8f3f135d0f2e7d18aaa874b406c468439187221d2a1ccc80b0996201a1c8c70d0eca281c37a433d907e1f5c4d1812f1ef90cde0f68242865745cc01f8a7486332d9c3a643139c623dca17acec50dc90a7e2bb81e122550a6e24487b6850313dc29f426b885a3de41ac881f09e6484a127cc8d0e3108fe16b919e846b39ec3758022836f058c0b584468187073c0e181b5018606dc6ea88ea841f1ba42c041cfa28a01aa0e4c1c924b106f60da8c8d1e4e3b5a0dbd257018506a673d817b8ab641a40ee8dd4818701ac374858481030b0c0408dce81730ad4035407b81c642bc910406b80f6414c035407b80d6071424e8557039e001415d806b036e01ec0e28ec5043e1b9416c80b91c2e05fc41f89d312c604bc62b40b98dca024e0bd874a80d7024c00282bb00d61b9414080b9018645c41038e171b9e1caa061c0931c2e001415d806b0dca02e43c9870d1eae1caa05cc093000a0aec03d806b0dca06f2049c005057601ec03586e50502274c48a8963012620fc8d09170812724547ab896280d7001415d807b01720a040359171040e030c04981bd1b9e1cac2098942812706a409a80928353385c0bdce150de9030e48a8dcf12c502e6773842308221d0421184071c2a2bd418291e30dbd01ae0358005057602e400282bb018601ec03581350352024e70881bd04d615ac16e85930b2a0b6c0bc817b0b460924323864501260a742f082c2837b385c39c41a9922a15ac72b89ba818701ac00282bb1dce02e620391e31411020610381171bcd01ae2738005057601ec16c82810a4a02e4035841707e6384413582c1040e23a411f84710ade0a6c04082dd05b6028c107859309521252040c17f025e164c2548c7c80d7030c2af82d91dce02040358581099a26ac8c5874480d705fc3768b43084601aa061d1430a3223a46ee84c31bfa09342ae8583080e1abc50440b981720a0446b80b900f60b6400282bb124209cc061824f06de0e940de817f046a10cc8fa81a91daa113c571896d099e0bd2148c179025d093e00282bb130201ec00282bb1242030c40880b905b210c411a423f891a1e3a11ac17f18f2360c09784cf247d06f6919902e8187001415d89210186454c26d807b000a0aec16c84311b0506a672882348187093c6eb890e81730a0403d88e9228614646ee836f235e3c6c57f829280f701ec829807b09ca1b94061828122e237340de825d073214cc002826f057602e458a91d9214a0b8c735852303520c840ff853f21da0d34504891912ae370205cc07b0502030c840807b0a6606f41cc80b92442030c1378281000a0aec0d4833d1ce906a603d828101863d6205cc07b037a0e64140825d048600fc29984e50186001415d921301ce122411f407b80f604ec03d80b900f606a41cc81c300fe127c91b41a980f6037403f9237024605740a940b9817209bc140919d09ee0f9205cc26f1fd612641cc8edf20ad01ee061807b0a4635c403d826f233a13d40d480b8849f40f42129048835309bc8ce82170186001415d83130732070c21440b980f61404061800505760a441cc81a1053e06a418c80b92282093c20b847105fa125a18cc55f106106a61488399053e001415d81a100f6140477380b9049e06a420b429f85220e640e1807b04de467427b84de8523001406382bb00f61404061831901720a44127841705fa0cdc7159140852300141468281052201ec137919d09ee030c6e683b90a720a7a18cc0c306310a7e0ff85a707250a46137807b0a0200148be82bb02fe40bc2198291073207dc43885ed190e1caa148c005057640bc03d826f233a13dc0618dcd0a02031c14682910bda02e420b8503066d0a4672881ff053e38c41c8407b9bd2030c00282bb00f61b9428584811e561f4c16e407b80f6030c002828105760a440d0828d036a070c0f9853f07723be418c832b082e093c17e83e11d1a450218cc55f1062160a148c00505760a0403d826f07320c4c148805b2026485407383ad017639ac2238a090a62160c31543138186001415d849285230e640638005050201ec15d8e310522101c58c8ee70656105c12782fd066d0a4603d80c30732484c7bc424f8fca38544d1407b84de01ec0e28ec5036e0afa03dc005057601ec372829104de45f412781a1051a06d40e18ef902fe40bc219832b10e21b0c1e5424f800a0aec03d80c304de0afc8fd8313233a06740108019049e15e4917424f8dca) (q (ReplayFast.packedGroup 6 0xbd44df41199c4e046492542ed81ba389c08c856509b642d426b86e501c20bb43e28081100241643fb42ed899a0bd417688e9040e373c3de8e1885db22443fe411989ae494c08c890317b21ca208cc0e1099a136c85a92530dca0ee473a836f02320bb428c90950a7d0bb68258944823323fc48681191cc2242a06ec0e11c4e492c17686e509b642d406e90871c31037626b80dd05eb0dbc73a42ed9dba1ea216fc27d0e2d037644e808101ba0b0a163c2151fce29d411880771fd245e484e42bf842a08c487f8ec305a614e416342bb88e20b7a15bc21721390ad626b84cd0de109ce1b785fd13c21554776423586de0f4476a81651049038613982b501c206842a084d71ba608d40d086e52286374c20389990512031c1828f031f1a0dca15ac0e1034215844cc829a84db374c11ac9990af9038676e82f501c208d470a87f2846b0bd4070921c838b09ec11a40e1800a071407082b50dd209b215ac0e10dd224c2156c47f21ad07160e280e084db29fc5f28584838b1ba483b40e1800a0714070826d09ae24a446387e304c63d143b1426d81c23d2c15640e1838a0014713826d056a460417a826d0aca038215ac4d7106909b626b905e838b09b471380050af60ab415a82630f2e1bf412e81c503a6381a15acedd11810ab676e892484db389c13982ad04c63b9c3cb8999034609b416d8e07190e0b740518df484db1594136840a855b389c13986e51dce242415688e9040e494c729925b247641c47e042ad899a0a6e76e893c84e70014926924a84930b7416d81751c5e388412483ab0b91038626b8ee704e626b407087ef0d7a0b6c70c82631e923bec64380c905ba0f3c12483ab1fbd09ce17e907921120f7c3dc8fe5091e2662136c26311c909ae2af83a8847f1ba47134235890e3a62118c4851a89079e1e983ee8393036431b4199800a06620e2c00522a102ce02480b281db00fc07641c3889e47120dec1591fe506ee10a91730656006c78081bb0aae1aec77b41bb86e617f20dac3b1070e140488741a981be47c2071c2170ff5037608c88e681b73b1403e40d78826251a061ca2d203502e63c083630ec901ee4d189d306c62712035cf010375001600280b900d609b42bb8ab6800b01ec15d800504de2a1c03585750186072492c400580f60aec7838005018601ac58b88690b3215d48c882b7018e03740d081b50e6649642c6851b080e08fc06b81ab23d60f9c1e489dd147a406452b40d788ba356c5218d588187035c03580c301b601ec2ba826d05763c1c1a483eb03cd036e03d857504da2c5c15d800501b6038c83481dd0379035e03d82bb1e0e00140358b1704da166406b81a907d6413c22e817f1c3a299c57b8a95148633cc2ca856715b506a606b806b069201ea0bdc427209d035e03d806b0aea09b415d80c301b6038c0d440c380f61374035407b81ae01ac15a8e1d162e09bc002859b00f6496409d8feb06da14dc1c9814b10ad01ee03580d7162e45140da826f057e01ac15a8005162e45140da8e1d00f6282406181c301ce10b490a80bb104a294a06bc231000a05ec061806b162e0ad48c89145018e037406b81b5046a282492c81c5047f32341b58fb884633f340bdc17b00d62c5c061823f0852031c504901f07ce47ac2a58230847f05ec03582b5000a030c2148a091d5235ca0e7c30b0eb105ee00281cf036a070c21480db0a3a01ac58b817b000a235c03582b5018626042188a5282f7030c0bd8a931702164a0bdc00500d62c5c0618429047e37a40638ea9132a05ec5458fa90a12369471690c107c108fe002806b162e036c0718235036a45120f3d213165a0a6a0dec1e709bd05ee17683990996293453e88c30c3a1e3a096c25120f503be210904c800b02e40bd812d04de496407781bd000a15d40e4c8150b3204ec2428f10837b02e4096826f01de05ec09d80b902f604b490480c30392369a096c17b0172001458b826d23220374096857500fe43c4156816102b6054a096c17b017200148ff8ec9037a030c8a281a1025a06d48c880dd018e2c340e28c8d07ca105c1df900910b9071645f901e837b05ec05c80c3037a001458b826d1d9246448a280c701ba035c0d081b51cf649640e28599103e2824216831106e2117448c88bf1b5629345238a370caa129c2e341c58342031c1f48575102a436c3c284fa837b3f340bdc0b902f606f411f8004837b02e40bd8df1037a29740da81c304de03bc15f8273000a11742ba85990fc207140d08a6704d605fc0f58a1f152a290c6798bcb20322b6a139c0db1baa39ec462806a837b030c05c817b04de03bc52e80c702fe0e4422e8919067a05e4637417b817205ec13981bd07d700141368575209e109c5338e9507d638720dec42902f602e4002826d037a11341f981cf038a10ba226c1bd085205ec2a8844d2426073c0d0854f085205ec2a891591e9a0c442ae80c30172001458b80c70d5e06dc0bf8391080e0cf40bc8c2d18ea164c2ca8ae5094e1952226c37522b10fae8a3816b055906f605c817b08520fac0e781c3037a451c2168a09084b05ac692440982d2111a139c0b9000a09cc2ba8f0702f609b4204842507e6073c217c1c31621102605c800504e605ec214834907d700141e88f2710bd09ce0618273205e10bc6f4822d0852031c909831b1b1e0fac157ca37149a) (ReplayFast.packedGroup 6 0x80e7288f8f23e1073e0fd84310aea000c0e7884d00762c4c90241fb800610c418e85750b3210ac0fd824f01be03648348275040647d41f342038406080467683c3099d093e20c83f483f7000c2188575049e2c4c0fd82010e2e37fc90d41fb8aea0bd42cc839904be07ea0e7c1cf0861093e2188003039f10642494003800604be2bd843118f61272001c003025e09741f485990862260412e8d0d14a607840ee81cf00aa2c8464681b71a4901564c0843100aa2c4c18d8d3a839f294c7818bc7083e0332097c0030b32260421881e1025e07bc0f58f8f1aa6370c1ef8876825f000c2cc81e103ba04ba05ecf03178e02f4157412f930210c418e8d3b00aa0f9415780bd178e0e646588f5b23fa27f205ec8bd11ee0c2c8af4055930210c40bf8c6d025e46b40bc81cf247d000e05e849f03c21374827842b0aea000c1dd822303ba0a9409a83eb07da037c06c8d3700aa0c74127851b12f206dc695405587761174259848f130e46f456c8d351a960a8c01680a100aa33cc2d690f70b7201b45b843eb83c21374827842b10a23c0425c42a589ba413c21584070aea0eec1528b131a6e0fac24091f50986122438b44c382fe2a0c52a84c30dda2fc40828ac309222b42240c17f08ba12044c386ed1aae34d46798491016a1c5c65942a582fe0eec15291f5063a33d45698319134e1d42152c3bb1a6e0a92267cad3091d12e61dd845d09662b146788acd130d12262448f5280070114001849f83de0fa60f5917e808b0f0c7da400383c21374827842b008a0fb41e183cf063605fc26e8575052e2b4c1cb803f01ca02a405a8f53093e43d41f4816b0902261c0018ad91a6a30046798a96808b078426e904f0856077402281bf1df101160f081dd09ba413c2158493008a3752249c3f508550a960bf845d0902261c56c8bc902160faa05ec1e109ba12e4827842b017a3e3c15291f101be0172152c42b1ca205fc7c781eb09ba15d41dd8f0107ea117424085590dda135415289871aae32cc5b88d3513ae352a152cd3f0926133c26c923f192d02f60f084dd209e10ac05e81dd09b60a92261cc431682319c4eb8c6a854b05fc0f084dd209e10ac2ba83bb03ba3c0469b83f50966123c2aa8cf512960a9477543eb87d61d5225cc4c31f1e12e2240cc71148631ba05ec4810179107e428841e89bb10c458044db873202f2261c1dd017a405425cc3c3072d12ce22e83bb063221946a5449f84f2383a24ec6e91aa512668b1870c882f154420b441f97fe2b5c14b841f178e1b5c0558f2c892f3ffc68e4495999e0e9c66b4493978a2f041918bc2891f117428d8979130e3562246cc5d192a328c2958c60879345bc3ca423d8e2e08f2166c3c9059912262aa91f5036e43d2240c57505ea074480a81a8889b15dc834442f834e204a216c96f1c8d10a631784ea884309d4258440983c200141f08ecd0c2a08021e7cb13195106f60af81bc84ef09dc1e743f383c20fcc0b08409083315d420bc55920d1102e1f98161000a21441f0815b21a90fce0f083e787ce0aa2127cf0101be036473d824e87d71d442bf875687d30f0c70440bf8aea16640f08def08fe22cc05f83e91d6e0d3c8ca82010e2e097a1f4c1e108fe130483482750ab222cc7538e7f00362bcc7439201007a2e721f3cffb036d0f960f3905501be0fda1f0c279016a0ec21efc845099e21ea1edce7f07290f3e0d990ea877f1c5c7cd43b183c213ba1d4c41921650e6602181d08727084c17b43918422453a1c3c07303510bd613b81dd20d10a061f791a907ed09ae12e91cc81c70204071807904d61b942bd800504ba473416c8281077242d426d82bd1a510a06071826b01021b9412e8f630502411a071c26b01c60ee471384db2169038e002826b0dca02042bd924314e60d2471384db099a038c85a8235057a0e1c23f88e90a320bd41ed8f1b1bba1544100834f07dd0e1e22e82d90e0e349a1a4c36d071d038e7f480e323390cf6913838e865f0cbc1c7432b824e0b520e4c1c9060b0db4011426b891609aa17bc129224d0bd617b84fc85db0dbc73942b7856e3d7215ac0df1e010206002808084932d5c2578b8481c335bc2578ce48103389c15a80810dca139c07082ed060a0bd41248a39058d092626684d706561e5c334866b04910cae3cb879c85eb0bb471384d7056a133417a86e4860b389c15a84d701021b94070924b060a0464415430589ae09b60d3826c85eb139c33d87af0cf20922176ce27056a020426b86e501c222b44898797023220f215ac0810dca038415a851922862c6c17683b90a7e094416d86e5056a020458d8909249a1e5c798883685db1b94070847f1f6e389c26684db09ae139c4ce81d305da0bd43d587a30ce219cc12442f5a0962472176c89f120e1e5c41942b58102389c24582b51c86157c6f08f7e856b133437280e1122222a43cb883b0233085416380dd896208c416f408185ea037408c8e2709ae1b9427380e105da0ad423f830501020cac5ec84d70efd0cae26684d70d261a54124408181023d2439b430592c2318c4e191290bf10ad617a81191c4e133426b86e501c2263c04082b485eb037408c8e2709b642d437280e107720bb417a851908fe14fc7db825105b61e5c1828c631dba26c2182c25d105d0bd60708e2709b642d437282ed02323914266895d18c6))) (q (q (ReplayFast.packedGroup 6 0x2941a78ac719b2028401680070b5616b42da85db0bd21894199838506fe2d3c6688a551bfa04d40a5843518363fcc0b484ee866702943b28307073e01f426684d719b61d8428c8762863303f466980a50862166418c40fd81fa1abc22640fd81fa0fb4226900d1da903f607e80a5077a0f041998cd50696109c1ef8cd9199e13141b983751fc2140c29dd1f517ea14de201853389aa335a262c33319aa029407e83bd19b2109c1af84c500fa1e4c3bd84270b8e11b42809035091d13161b8844d814a11744328cd6866703f420386af130a0fba17fc4611895046e89e8c1a81fb0df408d8c4b05fe33540528ccd07de1abc2a885550ab202ec20b80fd17ea0ccc2268ac700760d344bf8cd90b1a333c26283fd0a071dd442c877a889b0c8466a837d07ba00b400685ab0b5a17442f48301002239a41fd845d19ad0cce66a80a51ca22e3c667833322410bfe1ee90ed158e333426d809d05fe00b40528053076f16b42f491ed0602333c171831685ff00b405283210696014c66782198b5a17a48f6411b86fa0f740528219064233340ad8bf502360d441a58ac7199e00b48f68605021209660af8cd68237056c5fa80c7014a33541f7841702be056466b8c1b07f644f439080050ba605fc38785dd026a3cd408d42199ca23eec1e140a5814a06260788c4a830f026c72f806e82730ce466c41078c16140a078c15d199502962998ac701e22fd408380ff19aa2ed425a803b21da333c6668cd305ca0c8c00280a519b2113460d80b103122d3c09c83851712053c2de818708c616fc74e8cc90c4a09620c4c0f117ea03fc5da8533158e00ec0838cd5199a43b466984b5199e0b941918005014a113460d80b100c20e6c0248015030e08640978df2830f03c45fa80ff176a14cc563803b020e335466690ed19a612d466782e506460014052844d183602c40308cd9009207d465280371fda1814306859d001e062c0c381890ada10042a6401599b20df403f8223025e07d478f8015194a331c17e82ff030a4582097ccd9199207f4296812f0472483200ac1f51e3e329466380370922061400a421980c2336466481fd0a5a04bc1db82450c42331c2ee818f047238dc10c444d816e0394075813502960f745a7814f870a329a078c1610a662b1c0788bb5021a33540b4809f813e005c02e8351022713cc669409f82d2335c04f835109e9027e0b48cd7176a333401a8c1b026e05bc01e8f8f00ba2d3c0a7801b012e11346688cd9194a05a4666849101fa39fc20b8ccf013e0c9c76287da81e302d42998ac7000a185406380f102ce03f480783ef080e044a299c04f02de13ec745451d800a03a2285c00501d5140e2da802689f7059c66544f588c6334a279c46319ad13be08e80b117e90fae2c78c1a873f0e7c1f544e5983613760b08bf489b70d0466c44d582d6332a214c4730851133e0aa82071501127e0958215093d0fce15c83f289870bb409d44bf83660bda1c9c243047601cc1c944b988fe200a157c2af0f910c6e18d875a825b05dc170812d137912ce47d8144893f2bec805449d85ba0b6c0b782510d3e343c78544939c96068416d888d1ccd123e72c8a6a8913225c27644819ab2479c60244798f76034449b40bf817e442a23bc71f07661ca2226c2e707062ca453b806e818b15542ab80c4883f229c26588ac832f065c8ce4419915205e43894019803244fa1f5c527076d0fa606f8dd487c3396400141d3819605cc7114003800627bc1f0850d13e2074c74789ec87c3000c1f043e788f223bc72543e1a18a164a0e9c003218a27bc0e98e5513e9074e2cc89f300063f2c4f7400387c215ec7b581d31236001415c800283a71eb40e943e19ed60fa40e985190b320f820e9c3e712420fac4f9829f03a50fae1f389f5000a22d41f58843083223744f644199dca0f9c4fa8005116a246c205c2631c4e421406d43eb9b1a14941f383e9a40e27d21f3c1d308fe3ab45cd41d383a60f8637289f483a727c400281d30b3227cc1f090c712350f8615c802483a715cc00288b508ee3b94260891b03a61eaa15ed1f102fd0a8615082bc81eb02ac07a43df893611ec23c8374874f013403283a10b890e6626583028653055c0a980b70c290c6e0b986ee855f05cc3ea40c3855e01f4374847f11d2450c28c80c3225612fc0ca82eb0636038c58f431b87a240aa061c55d055e030c2c1430f82760872157c6e51ede101c28c82af11d1030e203857b00fa1ba4474851901c60c3c82891cf031e06548f4912b0aa2108c20880c320ea1c3a187c0df07de3c0c2a88b1e855f0f9400c801d032a44bc92442a5800a0af2090c5990242093c922815916490a8e09d8b92849f063c00281d083f73bdc2ab85fc83b71c341058738839f0c8c720412f814e38d430f822306fa4532084c5d10c1a100c1d3830f1fb904060848c46817f301c60540bd9596341c1948d0480ab2e9c55e810117d50096097800380060a5c05f8055094a37bc4c08cd514a6105c05e83e120fe04d447180eb1d9a277c699802519622dbc116837d039e185456b41cf83b602548b385f0817b37bc4c08a531e062f1c20580cc80ab02fc00180bd018e073c4c0805514a6105c18e86d512d639447ad41cf817e413a05ed04f1302294c05e831d1a7502fe00184310b32073c05f844d0a3e46ba0e7c1fb039e) (ReplayFast.packedGroup 6 0x333417385330746019405286d30b86186c2288364805333542308532802b177c883401180222b1c2998029002a00e47848cce807314cc227800d07f201bc201809f19a900561a68351199e0fe466a4011810e00345da8ccd006a14cc052801500220c8402985ab00a2333c084803880a30c840068bb506963354081803980fe2fd2008cccd09b6013c028800d199a14cc01c8011199d00e6052800d176a00d404380530b56042401c407f800e33440b0911f014d01465638ccd001a2ed40528cd507c60cfc1fb874e805300a401cc4fb17e900a6047800719a23334173800d176a00d429983a300ca02940558f910b4a174c30d8015158e02245a78051007233241228029198e07f411c81210b4d00e601c8181000e33440fa8ca5030a331c11b8f1f04360df4273836680a300345da80ab000e33441d180a506420d3404d8cce805314cc23083c306a2335200ac5d70b620142008c3c3062e06bc6964007801a2ed403f80f11896001c5a7813d002213840038b4f01e2312c0068bb5027a0044666803500fe029400a837d00522b1c7b0812e800f1354003400f89ee0872003c007071a334c07884f31895001e07380b119a603c4625807f001a2ed40698007199e37f473f8f87086a0d3c60d858f158d001e0038ac71d56039c078800d02ca0542003c0b119a63334073844f01e2312c0068bb506be029400385ab0c1a176c0078165183602b409b8dc90239039e0788c4b0162044a04fc09f17e9034e6668321064639fc66740b181e2312c03f84e10029026e7ee84030bb217d4742407f813600345da80b1183601fc09b80d280ff01fc069c15f189501fe66a80b11836119403f8cd28163059404dc09b19ad01fe0b4807e814f00345da815b02c20fac625409b99aa03c417f404da19e111a008ccd3199a04e46698ccd171216ec2e780a51d2e2b1c0068bb5005e02c466a801107ba026c069804d199e0d3c215404d971216ec30486110b6e0e1402f804d014e0b940c583030b3a068c80c409b801a2ed405580ad09c900465c485bb0b9e026c017814f00220352058cb890b76173c04d83e31c9200440a740a787360e141918186811300345da8f910ba616e47eb8383199900a61c68089169e16ec2e785d5014e306c6f28028814f00345da8351014a3f647e3402982ca333c0068bb5014a335c0378bed09b9005600a802880a300340288bb48053333c0538ac7013a00345da802918360d7c05283bd0642014c2c78ccd0b56372c30685d1227a3a145fa81690929029e1a883bc811300345da837d071a3f5c5a7407f801a2ed403f8ac7013a043c666407f801a2fd45da80ad014a333472485cb0ba23ebc6f28cce80df100c26e401582c6332a006c0a5002a01fc19080a7199a0034058813501ce0df41c68b4f006604bc56390ed069a03f466a8ccf17ea0ff4044806f0b7616dc2ea8109227a335c0b28c1a811301fc05380a5064202c409a80e706fa00341c68b4f199a00cc0978ac7069a333c8768cd5002a03f45fa83fd0112025c7ca8c4b0c26051c2eb811a825f2fdc04a8e9281cf029c1e0801501ce04bc66a40e7a1da3eea006cccd00fe0c8400a8cd1001a02d407e8ac719b20734073803f0086073c5a741cd999a005400680fd158e00b4668807f0642029409a81cd169e2fdc04a83831d25073600680b5002a00144ef400d97ea3344666807f064233640e68cd5001a00fc01d8043169e2b1c0e7cca509223e9a0e6cccd014e01fc05290ed06962b1c66783a11cde029c03f834b0a6e333a006cbf5014e01fc00a800d07f60ff466b8ccf069a07342039213141237bc18f41cd958e101c6688ccd002a029409a85cd169e052c504845d217a1632006cbf519a23334053807f06420294006834d199e0ba430786130b72175c89e8c1b039a04d40a3814b18962d3c01980971fa50736052807f0642029c1a68ccf05d2184c2eb913d1836005490a400d97ea3344666807f064200540528ac7005a00340e685ab0ba244f490a8c1a839b2b1c0528056801b3334016807f0642029409a85cd169e05340a58c4b183638fc006412f8b322822053c0a719aa334c2328c4b04b2334c053845f19a903f605a803b0a15029e66980a71896118c29940b1802a1472053ccd3199a01fc190801501622b1c25a8ccf19b20014172839b01d204d40a68b4f00660e145c48187014e16ec0c58609073102c60bf80a5026a053474b8b4e80ff01fc00a876719a901fe2158015802a335407e8cd308ca117c12c8c4a802b0f7407e8cd307da3334058801506fa01fc56384b519b2333c053800f0a761132053c2e50c1e18442f486231fda32940fa8cc9014e14b40e740a1814245943c440a1899a081203fc07f014a028401680070b5a16d42f4862523da0c041838ccf05c60b9c6688cd906220e7c2488cdb194a3a8c25b8e1a816302c41be8318816303f46698ccd00fe0f740528e51158e00b41db800680ff0c8c19d8ccf096a2b1a00ac015080e02942138ee70ef5005620380fd19a6029418c8427002a3b4c3b24015999a0ccc66782e5073601342138321014a0e141bf8b4f21ee00fc52a807f189604d40a580d9183601842008ac7002a04bc66c81cd016207d45fa8ca51cf2124437487888803029400385ab0bb6118c66b816917ea100421c91388667109c1908ccd07ba)) (q (ReplayFast.packedGroup 6 0x21403c83c1024e1acc0e583e1075e06620e5c08500f20f04093806100c60c0404280790782049c0398065093e371c7c186d9049211b40a08573062a42420ccc079078201cc0308c31060a05ac8f9412780f201840328063024e066461b8c1f186208e411b816b036e0e4c79b419980c2018c1d982c50d0905962948c3c824f127c03280631d7e0be2042c1250109046e030806305890216042811380c2018c05e82c50d1502f603080651dd102160428073024e02f4060ce7b0bf902f62cc807905fe018403280631d7e1b645d186ce810b166403c808506ee0bfc030806302560c0a042c08502ca01cc25f80851982052c039807904ae37f411c81650b32448c03180c1028215cc8ae8ef90b323a040f583570179030677c85671cae0a4a042c123039633040b28149029601cc03c80c1010a084c17b8372810b05942cc91230042007c242811305e23be40b08199046e166488a811306e21214042808d01162e6c08d81410b160a4c0fe8dcd052e266c8208481043630046378aa718fd086e68e8a430a563532060c1cb1982166403980790182007c24282f105d6066411b91151736086c2ba82b2843700140a08371003e052c0108ef905d60bc40b29123237a0a4c8c182b907c20c2c69f8a431a7906662cc8ce9247215cc0cc8e808183072c0b2814b00e601e4060821305ee37f477c80630179084e03c8125043503060a48073042608dc27c80231bb603042ad85750ae60ace2c49124839716640a5807900c2019403182ff05663afc36c86951d823ad433d81cb0da10ace0958aa105d20acc15a86c4860b018403183039d7e0c06162869485ff019403186b305f33bcc35840bd8ece3e3c21580bd130e3422174c3f51e020f4c1bc42938d821aac3638d970d6d09c65c9821f04e20a4a171c05f00c6199434e822f0da10ad675e86c8856701840328e3b1b961ada073c14100be018c07382b5169a2d4c2e084a716b1039e0a082b300be018c5b185c101cd0ad602f84a909562e1c27b8b5c8567019402f8b8316a90a6e03280631de509b60bc8f0481870f541e883d304ae0e1c0114081818610440408fbc818702047c480c281c7001445240c39bc21d02040c6e50102083c2bd80e304da030c76e8829054a1c848f0842302f2222417091991ba5030e76e85650102038c245857b1ea243ec0618dd70846140c7a5426d8af63b7413689011bc60542136cedd04da385c390426d8dca139c107856509923cba071c0e312f609b41d48ee684db135c2668edd04da083c14d897310aa001424988ca84db09b414dc2fd215109b6372820f1dba28c451a8b1b10a9083e2af826d041e0202136c0051c4e1ba426684d7056a0acc14d80c304d90a6e3cb829a856b389c26b84cd0566417c0618dd8856700142bd888b047e1e5c20a4291871e0e5c03a8304851f1f940bb89a2850f24540bc872a80ab0f2c02a425985b2319212bc0210437121c109821a8493008c7f49154848b319c63884911885086e1b984fe82e71b740b987a0840b18c42cd41e385220a3a0e8c9d5137a203a0c8c3910275063e0c8818f0d7638120e7c3f700760a020e6ce4b1325070e0288e5b132506d600288da835f3b2c23341a391ae0ee4318418b85c21e6c23540a181421e343c184d7091d06260c486db02ee1bea0c4c17902e61e620c3c0cf20f1061600288ce830308c40b1909c82a31ce476e872e829f023c218406b802e0f3c189806a827305ec012413789260142097c2db04ae0422058c0b106e9048624181e2823b417c47e411b86da249a089c4850cd9043e84787c08213098c6438e191332381c1d58f9c82072fcc17c846f036903f62c8844f142613aa078c1a71019039e1248b8a81ab260c39c80f3120901f603e848e81a7139c3c080a51b95023e2138efd011e1bd43bd840720de1d2a047c4271dfa1dec069808f08ae101c12e85c70fb2119a047cefd084e40b43c4800500a21dec203870d011e1e0483a83ed050d023e2138efd000a40b40288499056a392c39c90011e7204ac09d8371011d034e77e842701a61d943ca840701aa3d52069c0d31dfa109c073902d0f11039e21380d3000a014477e877b080e122c0738781085a126414480c7050d039e0568793247a1e5206acefd084e115c3bd40d39dfa109c3bd84571dfa109c20386f51faa1d2a05ccefd084e1dec1e68451080e10e4233835f075a0e3c1e440b1802e0dea056cf6d07a23c040298824814f06dc15940a581721e4a04dc4791129006e3b28f930de9005e1768e730136005c0028209003611045ea409b800a005c261809b09bd027e556911c813708241b7836b0882023e0b5901c802f39cc12e801706d61c5c044c243047601dc1088022802f02241b5801d002e05ac8ba40899ce609cc0028208810f1414214407f9cf2433c1fa406f882641b2029c03f016e052c07240519cb21c3a026c079099e368a024c0210036074201cc16102d20132014ca2f08361dca00ac1c31b72326a003c007031100461658220800f14cc27a800719a200345da80a5199a00d40088029002a0c841a8834b158e333c04e80530b5e0e9a00ac01507ba3f240144015801a2ed466680350a66001c66880a50072306c0568137086e005406a4039878605841de8bf50072028c29e8cc8807300345da80ab00920df4008800719a2) (ReplayFast.packedGroup 6 0x10c402d8ef8801f355c2558d3c80171d2c00280510022003c00d8093093a002a00dd053001f01843ca80110f2601140078765014a01ac04286f500360e241d6808d00be078c0bf8b45214e020a046c70d000a1e2424c8e390cea3c5a042c06b002204ea035c011008a003c0528793000a01444c981db010a392c80287890342131c247400f80221e4c386800500a2003c09d899304ca3ca2007c00500a200440308795001e1e2437a810f0ede01ac7e780c70385003e008870d000a01440d3808502761bd43f582890ede031c00740858e1a001402881a7039901860088793000a01440308789011a0214386849904aa03c46d786f502760542046c0610022002a042c085018e001404680cd001f003c905408d800a022e24e8050810b001402880110f260a142a2864080c3414c14a870c802301143c0801100c20544042808b0142330404640a1891e1d9400287950f1202847a790191cda1d640d084990ede02e40dd80c307dd022e23f8045002202143ca806102a2022c6fe85fd011b0a9c386408b801211fc252800500a204bc401872a810b01840a8800500a2021458d870d1ed61e243cb829f0e550216247806102a200140288085247606844cc84210e5502160088e8f0e1a001402887650f1212647a7847505121d6417e80c7001e1dba030c00500a201847258493093100460428011132502160228781000a024c7478085042a12640458275008a1e0400280511b4a0a24063843b20ad022e448872a810b024c0228085011a022c27e408d8f0215542ab8ee105aa1dbc08b8da51e29022e02280650f0102161188fe923390196280883880c714942cd4061800a0f9c028404d818e0132022c59b0022054400280170eca0114030870d21e61bd400d81e3132e051408b80cd07a20f7c2254061a0a601160088151002e1d9400280510f12011438680610dea422c3b783d112b6466c0054061802e127c00540458f1200440a8800500a2069c141828904c2031c86f800500a2069c06683d112b50046008870d000a01441328f290f26392c0d08ec5093100460028136801f023c1fb400b8eca1e24007800b0edd003e3c9877b029e1abc069400b8e121dea004c00f047e003c00585650b02002406d81a100c601840088c870a0246dc4cc80448013018c004800f001615942c084d10282135c03080110cca1eb4888406380c63bfc004c0090017003c76e867e80130044007857b0aca16046438e190a02002425284a900ca444c6e682a5000d0026031800f1bae0044273800b0012023404585170c5a17542f981d905320fec09980f680cb003c2b285810ac212a4850806480c300440428e8f00c10216040800e80c300140304065800a19da030c68d0ced017e4ff80b080231b94007c0110c7e0014337805f001e032c1584045800a196a008ceb9001f003c32780450c9200442cc8eff0cb10116022800f00c201940428ee90ca5021675c804500c20194774869a808b0114031ce590d31011675c8045001e019402f806304e619440428ebb0cb102162cc801080c7003c0308063058a1932022c01100ca018c2cc80450d423bcc35140458022003c2cc804505363ae432b4045a31e003e00780118d4e385c323400f801e02f472c86be801f003c022800f002204ec17680850b32039c32f8ebf0cd5039e2cc806500be018c11786810d6615ac2ca90d105b90216008800f027602f434d82ed0d2e166475f86a2808b09d4431400f808a003c15c806100ca30a40b18d20808b003c008806505b2011408d865d0b321a5412a825f1a2101160308683058619f2007c00f089e00440028085008a039a042c683200e19ba022c59902361a5412a90b10c79003e031800f010a011402f8b610292316408d868302f218f2073c5950ad21982042c11b08ae1a22007c0450022017c6ee800f02c602143b58443033615cc188814101ce2dfc5a884af16e9039e008821f033a0a8c03280630296166413884a105c63ad40dc40858022003c6ee84f9010a405c0a0831119d50216008808509f2003c6ee90171bba0c4407340858022003c022814b029205942cc825f010a05242468112810b003c2cc825f1bba118c2308161024a2ea45f08c1101fe0212092c58b0b0e09340a08311013d021631d863f04aa190a022c011008a003c0088045043a0044030805f010a2cec62081651876166412f8c250a5616542b486c6810b01140088ddd010a461c273812502cb1664891412580160234045806100be2cc459f8b3d166a3a0c2548602810b00440308085187e1664089825f02ca308a042c04509f200442cc80850227115c36340858766021477f869708aa3edc34d40858cbe3edc22a8662808b01840318c21196e16648918c1f00c2018c2318c1502ba3072008c011024a044a008c125010a072c2cc801100c2017c0318123166648440aa821502ba0dec7598be321ca0112008c06500be018c5af8b3923de08440088b7683970214032805f00c6072c5af8b3905962dda0e5c125010a0ddc10a8123196d06e603080630d223b0444c4125810a018402f812521e22cda0ccc24123e23b3414681b8824f054c0af8ff2810b16640938113010a049c0cc807900c2018c0e581fb042a448c60f82d302ba05ac60a84631841072e0328ebf0d5a3dc4358419980c2019477486ce824f)))) (q (q (q (ReplayFast.packedGroup 6 0xa042aa8f84804f101c01a812500720164005802708a2372c1af8ed9071d01d60058059007200d40928e7506be372c0134033806a049401c80590016004403a84070066009c71284050f7501d602c800b002201fc0e782a50109013e0088039006a11740274059807200d4008845d205a013e02782d900b1013e027891880b30a94693404f8102083201cc0350072013c65480591df201d403c813b056e058c082407582ae3dcc0ae82b680b301d40918154809f00e401a80d901be00fc1f283e9004604f403c813b06da0d2473d88f8807f037c010803f1ee6085c0c08104807f01e40a58105027500e601a845d002200e448c82a503c605fc63740398abe158c00880811d1e206a01ac235002200e42cd8017037a00d201cc1410b361abc261808f1e0208d400880391632053437282a505b209645fc8287061e03540798cf714de082c43640358dca0a9406d40339232125c106402791c21fe40e98982802308fc0028059002202b40bd8027071e29cc1a492250066123c18f835708ba246401a855521b239ea01ac03507ea036414881dd19d613dc0cf81f701cd00d62a88dd503ba0bd467581f709ee067a019c35f024a05ec1568919078a10e2013c02700b20d2c25c802706960d441dc800500b20044056817b00163a3c01983f50aaa00d477c81dd04ee097c0ff824f247100d603a81a88067031c06c80df1cf60724092800503ba09dc12f8032804f001402c8011015a05ec00583ef07ee0f941e28555018e09dc01383b904be00d409289191cee3c4201ac1dd024a0014090834d006704dc0ff402780b205ec013829f0b35009e0f3918c8023016400280ad00b211740bd829709ce002c0088033006a123c0f1817f1232001401381cf069e07c46458c9f09563142013cc8507ba0df41908ac1005a009c029803f18320a046fc810701e22fbc17291ed0c0a182c2e886190b6a03e48dc830d19260d9c1c68c90804f3214016837d072a2d2418880270432322a01ac00500b200cc00c83cf02f60a5c19084a508fe15dc0f0922d22b6117448c8043007e078c0bf8ac118a231245a4809504b500ce0bd83f7080e078c03e4011824a05ec00583dd06fa0c8401983f707ea078c0bf8551082e319c5cf82f503c200d4008810719ea31a40b491ed18de181422984510c1a3a12019c17b000a01641e7800b07ba0df419080c70162101c1f681e302fe319c019803f01ca0ab405480b5020e31a4053804f0229041e1a59168814f2ae40168be7052e47b430285d11c9e1174679403398ce0f741be8321072e2d041a8834b00662ae40538c68816300141e783ef039e105c0f08f78814f041c8f64059827205ec02c891903c6029c7d983f6814f001409c817b00b2078c1e78f73007e0a04203807d923211a202cc13902f601642bb85230346166a02cc005027205fc0bd81e307a23c0405891f50d5e0f3c099905300b2029c1cb834b028a06dc03e414583c240e47cf8a930ebe08f40f68c7280fb440c247851b1526314c647807d18a9029e00291f500a600fc7f9903f1a3205ac46c4059a0a600148fa83d11e020ee458c825d007e14fc81f8d1900b2029a099c13902f6078c78081331c622c62099c17b000a04ca09cc139077229cc58c81451e020f448fa90e901b2052c91280231fe61b2c0ee816b0a460cf480982a8828b05ec09c83b91f6a40b40028e750162117448c8dfb06ae051410e8cf91aae34d40d88491196601241bd414592320ee4809850106f63adc413848e827305ec2cd413783420a2409c40b182f604dc058814180f204f658c859a816300140bd83cf0162166a09bc17b026e0494002813b079e3dcc033813d016302c473a413d83c6002c09e81411fb62c3c0e84141874a21b209ec93f137504e6470884f115d04de0bd8005002e04ec0f181338266208c08e88af13ca1ec2099c17b0d5e3c04063840707a204dc09989d511f6074209bc83f1dea1e7a099c17b20ea3f6c4e585e5094504be16d8225058104963b88a048237134c1f041138276264a081c4d90205043e17d83e08127024c051410b9d1e1b9207fc1771faa0d0c2354087810e04ea03ec4ab00f902be1f18e5a8127159c2388fe5190e3d1c77d8e1905ba0b6c05785150a2603fc1ff809282133f2c004410584f62c12022cb5b008a2d2c5b240f7817e000c069c0d319cd03c657c8c0f020a322a073c00f000d036e0f18258817305643e140038172297c25180b914be070400140b98172036c11f848e81b71dd406d8a31000a21bc46d40db8172001424582b9027102e64da893d000a236c051c2db05ba028c05c4003836a039c534886701b6297c46e848f01e224f477784d9000605ec3ba842f146103c606d8a5f0f2e219a073c59901b6297c433820f091d036e06d877510ce166453490cd1369036e247800501b6236a070c23f0101036e11f840b1279034e25e80e0819b39644d240bd817a001446a81a1019a0a2205ec1c10342001446a8e4b21e625f2004c009025d02e600481088167002412540a5801202ca050c0090c2d024e0048fde811b00242d0408582fe1f2a041c8b1117501ae3478f6b20a640b446b843080c3396450e405f83223d72022cb5b044e08a4655402f805a3aba00dc10b001204f404b8e4d005e05f400d825308b2399200dc02f027a0b6c0be401187ee) (ReplayFast.packedGroup 6 0xcfc1f041b986620f820dbc33907c106d619383e083630d041f0419f876a0f820cec4d907c104962238124832f11240924195889604920c0c36f024905b6221812482af0dc4092413182620492095c12b024904b61eb812482530f6409240ff8ad2192a064c195032d02f62cc80bc80d7166403540a7865e0f82050cf6b0335025e7b5819f02da2e042c84069801a0a1414480c904ce152413081a105a20b3c761812d022e081c0788157027e050c24484f1012e01a4287851106c2028203dc129021604840ce84b28073040c0bb80e6802f0d4c19283e0801f001400e400d802e0034002807701fe3eb401c400d85ae01ec00b80a704d6003c24f91ef001a0dca007cba503750036474831102d615e40cd802107a60dc440a81e507ea060413782a1001e0032053c8e9033600441f082c70342414c87180ac802f01ec00b888e81330ebc1f0401780f6005c474819b0ace16542c9844f0a0245ec7638125090a41f438b4017802e06840789053013201ec053816b2015029e0b1807b014e0b520c8c27d0655026605680991ff2063a053c275030236da00bc00502ba005c0b19210802f005c1dc80a702d608241c740a7858e01ec11882df141d005e03d80170d7202b200bc3e1002e06c4092407b84ba0854078820720a602b403d81251d6a0d7c739407b842a06d40029053015a01ec0788207086a0ddc0db80350322002c81784331b2a029a0dbc75d013106d603d83e1042a0b2c0ae9211000a005c0929053003a02b40d8cfe3031f0334062ce150fcd02660ce82dd024101ee002821501e2081c82980ad08e601ec1dc80c480f708540789053015a11cc1658207013203c4278816b12ea049403d8363033a0b7204ccb21042a03c482980ad08e60844165820702d602640928f3b00c1031645084ec814f04e443781288113031473d4077a0a603c40568035003a03fc23980a707c20224207807681ff113c8e38180814f03c482980ad003a018423980a70d5e04941bb845d1e760d8c1038d4712b20a92053c4072196023a044c1230072035407f8bf280ef11a4519819c803b005c22e8209072a01dc1c7853d014e0074010818f0111029e0088dd511c500d6053803501df005c22e82091c8d00d605380ef00220f8401a8149081e06c48e88124836309b40054035806a05ee72c814481df03f401a8140814f029c07781279cb20062077ce59028a124c0a440a7814e414c05680ef024e04a40a5c093026d049e07780a720a602b409381450126052a093c1272002113c6de800a824f03c409281811ce103be053853101e2414c056847301fa03bc00c8263024e192c092412782564004093816b02d2002c15282d301e608e45f840a7a0a603c405684731cb203c409181450072124c0a48275014e04940c0817b1e7622ac21e41a9894602b2078ce5901e1068e0bb84b2815b02b481840bd815a02f20cfc0ad21a501860568060813702b404d400b815a002a0cec0ad051d066e056848e80f702b403d4191815a08b20c0c0ad123105f605691a682f702b450b416d815a26420b2c0ad09c5055e05686a482a302b451b414f815a29c20a5c0ad128505260568982828b02b44704141815a258a09ec0ad13a904e60568a14826f02b44954133815a214a094c0ad1191048e0568a1c824302b44d14115815a28aa086c0ad0d69042e05687e4820f02b44074103815a1e7a07ec0ad115d03e605688d481e302b453740ef815a2452076c0ad10c1039e056883e81cb02b44b840e3815a25f2070c0ad0fad037605687c681b702b443640d5815a1fe2065c129024902c61e88124815b042c070921e81533c0409240a787a217fa042c2310e2d0206222812480ff3fcc092407d82e2032c25940759f4a049202ccd351a5e10dc613404f955e10dc575404d868a0d541f0404392d20f82013c079042a037453a4019803226e42cc80388033001445280431366009c1f084d900323bbc41b4019804e0f841da80431366136400288a50032267c29a8e3d04a2068478587cd01de1d02013c019133e00440668005114a21bc3a0401981c6010c4d98019136e040c1f08027019a0bf40c38740804f0ecc01c842702f6009c4858f47018e3c0c0928741021a37b200cc3b3007211cc2828f3d0a5e09a409284cb07c2000c00c890b0e8215ac87080fd0199010e7b580031d1e3cac4db4039910626ea01ace4b1cb600ce0d0804c804f109c7aa817b12163d1c478882080330014452817b209e0334203874107e6033c79981248023001401384271eee15440088019007200d416c807f0b323ff422e8555078a461406383e50086077c8019017009e0d3401983951c8e053474881ff03420b64144810100a100ce1d681df06be419c1c68033034201640b7846b0512421a02cc153022e10fc092404f8022009c03f918502da0e5a021c027084e3ddc01a801100fe3ff422e83d30b323de40f88521007e0d348b4403f85b203da01cd131004d00d6013918501be3ddc1e98ffd007e1fea00cc027230a3ddc2a885552276010c1ea8427003203b40e7801100fe16641e983c5018e3ff4092908d21ca0e541af8f791bde00cc0f68243006a219421c403582fe04945518035210e10e201ac1251e8e372c1c5893a806709340ff824104bd009e01388ed009d009e00280750066009c02c83ef07ee)) (q (ReplayFast.packedGroup 6 0x11a029c02d1a9600e4002807f008e032c86a401b8136006c1ab404782fe2124635401b803600b60b58d228037002c04d803906ba161c04b8ad51a6200b402b85b30c0e16ac2ed8427000a01446a68d4b008e0c4417584a502ca12446578e4b1326014c0928193026204ac0118ecd02fe01045e28c6b00362db2029c00b0136109c01c8005025205b47668c2b023e2f12023c00b1a96166404d809715aa00e41ae8d31005a015c2d586190ba216b42138047000a350c1c7819701020b9c1d181610aaa0d941b48bfd09360e042738fc500a605645e28c6b015603d404e8f25011a141c0ea8d4f0976001a04dc09b1a92028469c81b91a99028618e800b1bde026e215809b015200e622a80388137026c6a68d31036212d456a409b9a7235340da8d30812f025c6358179024d025e0ae8d22811f0ae400540859c2a0332035c71500d501f60668a35125a0424465407b8b32002a03bc5670ad2000a027c07700f6013c03e81b1026e2ac203ecd93086e30ca027c1c3036e013a03dc07b038606dc578407b960606c46cd4077839a30d40e4815680d700140bf82af01d22e7a034c8df0d0e224a033ce17139901866028d5907f6355201bcd5508c2356200ec3e3177d003e22b8002801b051c0bf400b801a414c005400d800a00340078121003a018401b813d0022006431a819f21250186006801d001e019c090403780160034007806b0241003e00e800b06fa40b4030800e801b00340348077001f0074058800b09363a3c251847d08f63f44466800f006d01de00e902d001501a6006801d00cf02c403483ee80c3018403e8084801b00340338077003a1154082807b028a03540d18be51fa901ee006810500ce01dc03e801d010a01ec0858be520b902160cd80851cfa03c2042ce8f001501f67b5800a80ef002c06d8133079a116c2b485910872377c280835f039d019e006810500ee019c081801d01b6002c347840720b901de005806b80d60072033c00d00ce041403b810680cf002c03e80670342131c762819b218603c203ec01d0022002c08d80a080cf09541198dd100ce0eb41cb400d801600340a48569079a116c2c884390a020d7c7788096801b002c00e905b028a394c81680d48017002c70b801d0032115c03e800d0282001407e85c70a02396c06381af075a081203ec00501ce03f4056801d20ea007400c905b016101de00581711fb601f408e4069803a004421840399d4a352a007c0230262003a01bc0b100d100762cd800502f600e400e8085006e09947258077025e03b203bce4b04ca345409780da803b00740828076803b00e401b801d0fce05440bb856908ae164423587a505c10076844801c810b00dc091800d0072124c0714039800a03f40668123006f001401c80fd019a00dc00c4039800a00e4082808501c603e424980ed01c604b405e84a2810b074401c8105010a026c04782fd20a602b204dd053073a043a047c49301c9021601c80851cb2036a042c105010a06840d381a8810b392c03bce59029100e604280c500ee00e483980da80ef00140bd807700390216002800d02f602140718e530fcd0216006800502f6021406e866702910216002849302f501de06881a280e304540ca8129004501a60a5800e806f3e84005403598e231cc2948c5a801f0dd40ca400d800a166c0068035001e007672c80d4801f05ec0078e150031003e22b85c70a02003c20e81770315003e7ea895f019900362cd800d010a00d4058800502f6007403b806101c2006403480d7018e0fc4203808f0132269a006c0370b360034042800e806f00d40c7889b01dd00362cd800d013609d4167820701de045c82980ad010a03c401a822321560484873850f0a2200140bd8077021a042c0c38139059204fc0a18289006e05d4038409b800a03bc08b9053015a00d40bd80ff0136115479040ff82f6414c056808501e211cc2cd801d01fe01dc00c40ef810a03c42cd800d20a602b47598f9705a605ec103817d003a03ba0bec59b006a414c056800d1d663e5c0bd82d104c20a1404dc09b012605f2042c59b001a00d410a90ff1d8609f40e9808504ba2bb20e9c2150a7208ea0e8c00502f506f60c0838e830f04e4068810a82af30f46dd84371b65053e54f8bdf037a2f5a0a5c0b706ea342a09bcafd086e2c0a096cf430159037606e80d101c5048e0c3800a820b041422a8db7006a04ec091810508aa44b428085968247066c8bd8105825600d409d8115020a048c5938f5d004605ac065412382be05747cc8124822b04b40ab819481ff0f347ba89c1026d03be2398eb506c604dc86e812280cb0b740664063819604940968248806b414c056806301e211cc01a812b0b3600341688559032a0d7c5064063806a04ac10a82d3001a166a01ac03500c63bdc2ab80651d8d018e0e8803520a602b40788063001a3acc7cb817b01de0d8c0a5812081df11cc506406381e20744031811506c6414c0568473142203ba01ac0350b3503be07f814e806b045c07781d308aa076401a8f15027100d6002803483b300340ec41d3801a074c07881d9a1fe14042a141d386c63ba20e8c59b01df166400692370b32003415f80ee839f3bc4078410f821e02b20e6cb0b15de2ad202bc32100ad0596190816483970cb41f041c986760f820e1c34707c106f619a83e08377) (ReplayFast.packedGroup 6 0x5fc0ae801b00f60f0c1e0801100f205640aa800521922f8c01282431b4607b47239115049a46bc0484025800601540f981bf0e2e3d8c0298eb11ea5006e003807b024e385c00786870ef23c3c380400b9e1e2062004c20302fd001e0478003800e000c03d800903c24654100800b0762205c13c91af1f163c7412f8e8705d61c5a005c009000607840038201232a01ec004800502ce03ec12f8f6b05561c5c18a8024800f000c005802f0012001c018834f0812078440188512211002e001807b000e001401a8f6b00620d440bf806b0036002c01b8e59108d00de8ed81f50489002e00280e902fe002a01ac003005f00240028f6b0049000e72c8077000601ec0178fbf0ef100be00c817905ba0062004c009219e05a401a400b8dda45da004c009005e07040d080051d1e00e42ab800b00a2392c088899280170014004807b001600bc00380370062071c7b58e8f007a01147d0803f083201ba022c07b0a36001c01884070356432c0bc8c73089e11444bf80cb02fd00fe005800500f63e842bf8068807b03341e3803d1f4201a42bf88a8807b014438d87451f621d1a01cc49b001100de0048f6b001200bc0e0807b09d200f4017c4a30011002e00c80091ed6000c03d8fcb1c2e1de2004c0091c2e049a004c0090016003e72c8720801701ec005802f001e1a1c3b9402f8d0e1de2007c4cb0a1214846ad400b800a014405187448013002470b8009000e003c018807b000a006406684570b8e00bc0058fa11101002e0058527198900be00c8fa100d100260178007001e00c403d84a5080e00dc1d68009003203343a4856908ae42e416681bd0e8d002600280511cb2002201bc00700360d2c002805100f612940038407006e269c004c77900121c8201bc0190e9248f42e387470a0211fc03f402f801e001c00284a500f600c400e83c10035007600e83b3005e1cf4028800908ed00be1d9802f006e21bc4914037801200647d080cc805f23043438884803b01a400e8913128211dc8c48934803b028c00c80cd1f421d22007c07b094a00741dd800f003602640cf89a1014624a200ec01d00f60f0c539805d014d007603d8037033e05fc1578c710396070c6348ab91f1e0f6a009c0e902fe0b647c086ed1741003e00283bb0106006a005cb6b0031001e00780131aa2354c005805f00f600742908059000d00760078d24800f001c04e8d5480271094007c061005e154c002841b00a2003c0b58e6b132602bc68f400f800a017c03083dd005e15440078311063e02045f184551a6a0f8c5e4400f8092002c017855100f6017c030841b006a0f74009801d001e0d6201ac16102ce049422a8d26801f006c0028039001e115404083c1224600fc0c083290a3601ac04f81eb03de02f40228189006900e66008d3d07fa00e2030c02f0aa2002c03d800500c20fbc03e40618016028402f807b000a018403380cd126606140848a4a80cf03342bf893511a6024c5224061a25e00ba024c013006f006c00ac07b0785004e03d800b075a004c024801d00be005463b852100b2001c254803718e5016616c80c903c901261d6816b003a3a7a009c07b0016007402f80670092004c0b585211a52149c69540498f9e059c18d8c64802701ec02f80670006004c29080608027007402f807b0092149c0094049875a1e342938014807f373488a809e80430f541e983bf0275007602f807b000a002c01080ab0a42056c0bf815f003a0f0c1e08159002201e40aa90c917c60794054401d80be007418e8016803b017c017855102be02b4005815b00f614840558553004201242a7800506ba056405c8f11017a00fc046831f00b22f8c69581ab003a349205ec1eb03de465a05cc311002d02b60ac81248157002c017855300920564168404981720b62010c05f001601ec12f8005014214840ad815f005e154c0ae815905a201240fe81e500420c7c0b782dd017e0062024c049031a02a618f803e814300bc2a7849a813b12a4007406780ce1e3204dc0831c962592026c04d07de15645c7409785b2357c16c8d7903762b82046c1e7063d02160bc841b0199002e827800a80ff2e6c005405f9bde002a02dc589001501562b9800a8063109c005402f8b1a002a014c58b001500065ef801b005e2f5c01881f700022ecc1a783f717a6128c2488bdb0052104c333876880632a7c01881b117a500c6005801b0b160d72017c309005e017c0a7402f805e2ef400d81f103ee00045dc8bb3048e12ac8d885f70c5205942488bd28003006c0f88bb903ee2ecc0c1802f177a091c5ef8f8f000200c48b59033094a0c745eb4031806208ac2f885f30b5218040d6819d0bdd00be017807f00b500be00d81f9179a00bc0ae8054805f002c00d802f0b5617445c88bcd0b162f6c0b58bdd02c647245cc402f810a006c0fc8a9f17be00bc5e94085803607e454f809d174e05745e6405f8016017c1ad407f8016017e2c5801a80b72f6c0ad81692045015e04286e680a70adc02f4047810a1e9a01cc7791f52000a016c16b0249006e04d80050072006c02d802d02b605fc0ac815f02ba032c03f80eb024a15645019057238100b6005801b013600e4002809700a235340168d4b00a6015c4c991c1209e0d3c0238d311a72032c58e808d02c2100c5fe408d8ee61244725405780a600b46a580390256))) (q (q (ReplayFast.packedGroup 5 0xc401a8007000a000416c801b01d602d400f81008037001c002801700020b640058cc109ce088c5e88ba1176e2eec0bc841f0c65004e00182d901d2004c0bf8bb117a22e845db8bbb09220abc40286328003000c0058005000e085400d802f09620b1c53a855704fa48e44ef84a507820074000401b80163f9c01491cd0082085401181910e2e030417591230035008e10a811915d900860028007110203cc00c400b800a000c00580cd1e7e0062005c003002e001c00588891e7e221a005c021002e1a1c0054021800a005c70b88ac802f385c0018019019a103481240158256054a008c0570007007c00a801100f6000c1e0922a8007007c1f783d307aa001400a82810046010c1ae80290006005c0e28020802f007c02183ef002e02c47528559000e00dc16c90db001231da021c015002201ec1e04017803e0054008807b0782005a00ac07b002a0f0c0214015802a000c00f91371ca20a2a021c01f002d005600a8037003e013201ec07b007a001c2848e59128100fe003871a807b00f4284800500f60a5c034403d807e098c2b3829d003200f41ff8594807b0aec01e403f812600f6284803d007e00f4284850d00f61aa44e8403d85b600f42b385130f5626640d2804b095a075c77d82630a9a3d1c16e8e5d014a02ca01fc07b139100f6284850d007a098c286850900f600fc0218cc10ae21c2a021c5710f0d00fe2b88790807b01ec536886b1982298a01cc0770b21000e0f88002806f016c001403583f2000a018c1ed000500be0f98002805307dc001402583d2000a00fc0290005006e1ab8042801b003400d81b703922b9a00dcae1036235f2006cd5f15ba070c6b24009800600a402a817f003601ec00f87bf00120fc415e83d300e601e482a80c303be44d2004c01f02fe006c0a680df01b2002400680230e2e3fd2006c01f02fe037c006815f006100260bf801f01be00340a6815f0f7e001400d807b0a3e002401c401f8006006c002802502fe001c0ae807b005e007c0a6800d21922f8c01a80370a3e00e42ab87c30122305c6504039800601547a984c10e2e0cda01bc0172192015423f89e11ea609fc9188b8e806b000c0028be300aa0dd423f8f530e2e0bbc0cc401f8036001c012802f02fe007c0ac815f02aa01cc01a803723ca0dd406581250046156417940378036001c0ae8025005e05640af8197000a01ec252801d08aa35ea01ac17f003601cc018c0050013009402a817f000e006c00b83151d360bac004804f00c5007e001800500aa01ec0d081f703d206fc0d9835d002e00c481d801f05d64924060851e8063026c04b402f9f6a05fa012c00300aa) (ReplayFast.packedGroup 4 0x42400386de8003001400180090002033c70b80cc8013385c3664001802e0014015800b00020024003851f02ba0b6400b800511320034034801302d614143f6401380060b640ae8015025600b405d89de801b01d40b584551755002e0018009000e059c000851f02ba005c00280e9008e106c0b98bad175e2e34034800b0041002600f80088017149c7714009800600140098be32192001c73c800b001214840f2831f02be03da005c003000e004c0058001002e001400e8e7917c643240808035005200ec7ae822104750006003800105b20034009c013003e2f3a009c00308360214032400d8006002c002801321922f8c00680290c2a00ec11d80b7006e456c27c80711c2e384c066400d8002001c16c801b001a007c1e0835c801b0eec006401b8006005c002800700020b6400e801300163c2c03c80251ece002400d852101a63fac18f401d800603a40bf81731741004e005802f006200d40038005002e000416c8223002608dc00e8023005705e43664023800631345d08abb16863114074802b012a3c8c09a85eb0b7601b200ec00305b200240bf852123e22f8c00d831f01a5006e004816f05ba22a2009c005005e00c400580070002330427382230026368c1208073003600240ad815921ee022491c401b8006002c017824100e6)) (q (ReplayFast.packedGroup 3 0x48f400c4003800200140048051007e000c37d80cd208a266437081a11d8a1d1c7ab8112801300040028051001e1d0c00486fb034e266401f40098002003c0068009000a014401f800b13263d1c0198e4a8017002c000800f0e8600340048027010e1d1a007c00f0012003400280010115003e0058001000a014478787050126001c37b400d800a0004028800b001a001c084800e801b000c06687430e7a0bf468a80188017000400280510016001c394400b8f0e024c3a440098002001400480070006004402880d101d2002c7a3872280170044068908902fe1f047a384910e3605dc5d6400980021bcc370800500a2) (ReplayFast.packedGroup 2 0xf6001c000800b0006002400280510e521aa43c88f2b0145002e0018001000a0144005800702123c3c37b400b800a000402880030012002c2828109000e363439084570071002e00480011b1a33043c58777007a171a001c00900021d240018cc10e8e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25598 : (runProg 6 (evenMask 217) (s25598,get4 s25598 0) p25598).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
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
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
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
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h31 h46 h48 h54 h58 h61 h63 h64 h76 h79 h84 h96 h98 h107 h112 h116 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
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
  have u20 := (R u84 Z970 84)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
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
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s25598 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5033,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5699,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z2204,(R Z7254 u28 28),Z2204,Z2204⟩,Z3547⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R Z5314 u96 96),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1288,Z5833,Z1288,Z1288⟩,⟨(R u121 Z2547 121),(R Z7463 u98 98),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4359⟩,⟨⟨Z548,(R Z5422 u107 107),Z548,Z548⟩,⟨Z1734,Z6874,Z1734,Z1734⟩,⟨Z2825,(R (R Z7658 u31 31) u116 116),Z2825,Z2825⟩,(R (R Z4775 u76 76) u107 107)⟩,⟨⟨Z811,(R Z5555 u107 107),Z811,Z811⟩,⟨Z1928,(R Z7012 u98 98),Z1928,Z1928⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z7791 u31 31),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,(R Z4881 u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5205,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1075 u69 69) u87 87),Z5741,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R u48 Z2260 48),Z7340,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3690⟩,⟨⟨(R u7 Z341 7),(R Z5341 u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1368,Z6744,Z1368,Z1368⟩,⟨(R (R (R Z2611 u98 98) u118 118) u122 122),Z7487,(R (R (R Z2611 u98 98) u118 118) u122 122),(R (R (R Z2611 u98 98) u118 118) u122 122)⟩,(R Z4455 u96 96)⟩,⟨⟨(R u79 Z626 79),Z5452,(R u79 Z626 79),(R u79 Z626 79)⟩,⟨Z1818,Z6894,Z1818,Z1818⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R Z7735 u28 28) u31 31),(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩,(R (R Z4804 u76 76) u107 107)⟩,⟨⟨Z864,(R Z5605 u96 96),Z864,Z864⟩,⟨(R u7 Z1990 7),(R Z7073 u31 31),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3319,(R (R Z7813 u98 98) u116 116),Z3319,Z3319⟩,(R Z4939 u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5247,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5774,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2336,Z7396,Z2336,Z2336⟩,(R Z4031 u76 76)⟩,⟨⟨(R u65 Z430 65),(R Z5364 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157),Z6790,(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157)⟩,⟨(R Z2661 u116 116),(R Z7542 u98 98),(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R Z4599 u107 107)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5478 u107 107),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1834,(R Z6936 u28 28),Z1834,Z1834⟩,⟨(R u57 Z2939 57),(R Z7753 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R (R Z4829 u76 76) u96 96) u107 107)⟩,⟨⟨(R u84 Z903 84),(R Z5628 u96 96),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u112 112),(R (R Z7129 u28 28) u98 98),(R (R (R Z2080 u72 72) u103 103) u112 112),(R (R (R Z2080 u72 72) u103 103) u112 112)⟩,⟨Z3382,Z7850,Z3382,Z3382⟩,Z4973⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5275,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1235,(R Z5803 u107 107),Z1235,Z1235⟩,⟨(R u48 Z2461 48),(R Z7442 u116 116),(R u48 Z2461 48),(R u48 Z2461 48)⟩,(R Z4219 u107 107)⟩,⟨⟨Z485,(R Z5388 u107 107),Z485,Z485⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z6851 u31 31),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2689 u20 20),(R Z7601 u31 31),(R Z2689 u20 20),(R Z2689 u20 20)⟩,(R (R Z4738 u76 76) u96 96)⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R Z5518 u96 96),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1877,Z6979,Z1877,Z1877⟩,⟨(R u57 Z3020 57),(R (R Z7772 u31 31) u98 98),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4854 u76 76)⟩,⟨⟨(R u84 Z952 84),Z5666,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2145,Z7167,Z2145,Z2145⟩,Z3446,Z5008⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5048,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1027,Z5705,Z1027,Z1027⟩,⟨(R u48 Z2243 48),(R Z7261 u31 31),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3635⟩,⟨⟨(R u7 Z306 7),(R Z5318 u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5855,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2556,Z7470,Z2556,Z2556⟩,(R Z4387 u107 107)⟩,⟨⟨Z555,(R Z5433 u96 96),Z555,Z555⟩,⟨Z1765,(R Z6879 u116 116),Z1765,Z1765⟩,⟨(R u63 Z2830 63),Z7682,(R u63 Z2830 63),(R u63 Z2830 63)⟩,(R Z4780 u76 76)⟩,⟨⟨(R u1 Z821 1),Z5574,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z7025 u116 116),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u128 Z3104 128),(R Z7795 u31 31),(R u128 Z3104 128),(R u128 Z3104 128)⟩,(R Z4892 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5213 u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1082,Z5748,Z1082,Z1082⟩,⟨(R (R Z2289 u107 107) u112 112),(R Z7356 u28 28),(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,Z3799⟩,⟨⟨Z387,(R Z5347 u96 96),Z387,Z387⟩,⟨Z1388,(R Z6755 u31 31),Z1388,Z1388⟩,⟨Z2620,(R Z7502 u28 28),Z2620,Z2620⟩,Z4491⟩,⟨⟨Z632,Z5461,Z632,Z632⟩,⟨Z1822,Z6898,Z1822,Z1822⟩,⟨Z2885,(R (R (R Z7739 u28 28) u31 31) u116 116),Z2885,Z2885⟩,(R Z4810 u76 76)⟩,⟨⟨(R Z885 u20 20),(R Z5612 u96 96),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u7 Z1996 7),Z7078,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3327,(R Z7825 u116 116),Z3327,Z3327⟩,(R Z4943 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5259 u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1139 7),Z5779,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7408,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z4055⟩,⟨⟨Z446,Z5371,Z446,Z446⟩,⟨Z1484,Z6814,Z1484,Z1484⟩,⟨Z2665,(R Z7578 u28 28),Z2665,Z2665⟩,Z4627⟩,⟨⟨Z680,Z5494,Z680,Z680⟩,⟨Z1838,Z6943,Z1838,Z1838⟩,⟨(R u57 Z2946 57),(R Z7759 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4835 u76 76) u96 96)⟩,⟨⟨Z907,(R Z5640 u96 96),Z907,Z907⟩,⟨(R u57 Z2089 57),(R Z7134 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3388,(R Z4979 u96 96)⟩⟩,⟨⟨⟨Z265,(R Z5281 u107 107),Z265,Z265⟩,⟨(R u57 Z1245 57),(R Z5808 u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176),(R Z7446 u28 28),(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176)⟩,Z4241⟩,⟨⟨(R Z489 u76 76),Z5395,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u1 Z1672 1),(R Z6856 u98 98),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2735,Z7614,Z2735,Z2735⟩,(R (R Z4742 u76 76) u107 107)⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z5529,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1897,(R (R Z6993 u28 28) u98 98),Z1897,Z1897⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7777 u31 31),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,(R Z4862 u76 76)⟩,⟨⟨(R u84 Z998 84),Z5670,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z7193 u31 31),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3489,Z5015⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5195 u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1054,Z5713,Z1054,Z1054⟩,⟨(R u48 Z2248 48),Z7283,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3645⟩,⟨⟨(R u7 Z316 7),Z5323,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1337 u94 94) u122 122),Z5864,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2576,Z7476,Z2576,Z2576⟩,Z4407⟩,⟨⟨Z564,(R Z5438 u96 96),Z564,Z564⟩,⟨Z1788,Z6886,Z1788,Z1788⟩,⟨(R u63 Z2840 63),(R Z7699 u31 31),(R u63 Z2840 63),(R u63 Z2840 63)⟩,(R Z4793 u76 76)⟩,⟨⟨(R u65 Z845 65),Z5579,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1973 u98 98) u118 118),Z7048,(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R Z7801 u98 98) u116 116),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩,(R Z4898 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5226 u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5756 u107 107),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),(R Z7365 u31 31),(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,Z3824⟩,⟨⟨(R u1 Z398 1),Z5352,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1392,Z6774,Z1392,Z1392⟩,⟨Z2651,(R Z7527 u28 28),Z2651,Z2651⟩,Z4539⟩,⟨⟨Z644,Z5467,Z644,Z644⟩,⟨Z1826,Z6919,Z1826,Z1826⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R Z7743 u28 28) u98 98),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,(R Z4820 u76 76)⟩,⟨⟨(R Z890 u20 20),(R (R Z5617 u96 96) u107 107),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨Z2042,(R Z7086 u31 31),Z2042,Z2042⟩,⟨Z3355,Z7831,Z3355,Z3355⟩,Z4950⟩⟩,⟨⟨⟨(R Z162 u20 20),Z5265,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1182,Z5784,Z1182,Z1182⟩,⟨(R u48 Z2402 48),Z7420,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z4079⟩,⟨⟨Z459,Z5378,Z459,Z459⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z6840 u28 28) u98 98),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2671,(R Z7591 u28 28),Z2671,Z2671⟩,Z4683⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5500,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1862,(R Z6962 u31 31),Z1862,Z1862⟩,⟨(R u121 Z2956 121),(R Z7763 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4840 u76 76) u107 107)⟩,⟨⟨Z915,(R Z5647 u96 96),Z915,Z915⟩,⟨(R u121 Z2115 121),(R (R Z7143 u31 31) u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3422,(R Z4986 u96 96)⟩⟩,⟨⟨⟨Z270,Z5290,Z270,Z270⟩,⟨(R u121 Z1270 121),(R Z5814 u107 107),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2509 57),(R (R Z7451 u28 28) u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4265⟩,⟨⟨Z493,Z5406,Z493,Z493⟩,⟨(R u65 Z1703 65),(R Z6860 u98 98),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7630 u116 116),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,(R Z4747 u76 76)⟩,⟨⟨Z770,Z5540,Z770,Z770⟩,⟨Z1914,(R Z6998 u28 28),Z1914,Z1914⟩,⟨(R u57 Z3034 57),(R Z7781 u31 31),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R Z4868 u76 76) u107 107)⟩,⟨⟨(R u84 Z1004 84),(R Z5676 u107 107),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z7205 u28 28),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3500,Z5019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5199 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1070 u69 69) u87 87),(R Z5720 u107 107),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u48 Z2254 48),Z7304,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3661⟩,⟨⟨(R u7 Z337 7),Z5334,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1362 u28 28) u31 31) u155 155),Z6716,(R (R (R Z1362 u28 28) u31 31) u155 155),(R (R (R Z1362 u28 28) u31 31) u155 155)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z7483,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,(R (R Z4435 u96 96) u107 107)⟩,⟨⟨Z609,Z5444,Z609,Z609⟩,⟨(R (R Z1814 u67 67) u103 103),Z6890,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨Z2852,Z7724,Z2852,Z2852⟩,(R Z4799 u76 76)⟩,⟨⟨(R u65 Z853 65),(R (R Z5589 u96 96) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1981 7),Z7063,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u128 (R u126 Z3301 126) 128),(R Z7808 u98 98),(R u128 (R u126 Z3301 126) 128),(R u128 (R u126 Z3301 126) 128)⟩,(R Z4924 u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5239 u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1108,Z5762,Z1108,Z1108⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z7388,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3868⟩,⟨⟨(R u65 Z421 65),Z5359,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1429 84),(R Z6783 u28 28),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2657,(R Z7535 u31 31),Z2657,Z2657⟩,Z4567⟩,⟨⟨Z654,(R Z5473 u107 107),Z654,Z654⟩,⟨Z1830,Z6926,Z1830,Z1830⟩,⟨(R u128 Z2913 128),(R Z7749 u28 28),(R u128 Z2913 128),(R u128 Z2913 128)⟩,(R Z4824 u76 76)⟩,⟨⟨Z895,(R (R Z5622 u96 96) u107 107),Z895,Z895⟩,⟨Z2068,Z7102,Z2068,Z2068⟩,⟨Z3373,(R Z7844 u116 116),Z3373,Z3373⟩,Z4963⟩⟩,⟨⟨⟨(R Z166 u20 20),Z5271,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z1205 u20 20),(R Z5792 u107 107),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u63 (R u48 Z2409 48) 63),Z7431,(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,Z4111⟩,⟨⟨Z473,(R Z5384 u107 107),Z473,Z473⟩,⟨(R (R (R Z1601 u87 87) u96 96) u127 127),(R Z6845 u28 28),(R (R (R Z1601 u87 87) u96 96) u127 127),(R (R (R Z1601 u87 87) u96 96) u127 127)⟩,⟨Z2678,(R (R Z7595 u28 28) u116 116),Z2678,Z2678⟩,Z4711⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R Z5511 u96 96),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R (R Z1868 u98 98) u116 116),Z6970,(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨(R u121 Z2963 121),(R Z7767 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4847 u76 76)⟩,⟨⟨(R Z940 u20 20),Z5659,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u121 Z2128 121),Z7155,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3430,Z4992⟩⟩,⟨⟨⟨Z293,Z5304,Z293,Z293⟩,⟨(R u121 Z1277 121),Z5826,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2538 121),(R Z7457 u31 31),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z4301⟩,⟨⟨(R Z519 u15 15),Z5412,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1724,Z6866,Z1724,Z1724⟩,⟨Z2764,(R Z7649 u28 28),Z2764,Z2764⟩,(R Z4770 u76 76)⟩,⟨⟨(R u48 Z777 48),Z5547,(R u48 Z777 48),(R u48 Z777 48)⟩,⟨(R Z1922 u69 69),(R Z7004 u31 31),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z7787 u31 31),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩,(R (R Z4873 u76 76) u107 107)⟩,⟨⟨(R u84 Z1013 84),Z5693,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z2194,(R (R Z7248 u28 28) u31 31),Z2194,Z2194⟩,Z3519,(R Z5027 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5043,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5700,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z2207,(R (R Z7255 u28 28) u116 116),Z2207,Z2207⟩,Z3613⟩,⟨⟨(R Z298 u69 69),Z5315,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5835,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u121 Z2548 121),(R Z7464 u98 98),(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z4371 u96 96)⟩,⟨⟨Z550,Z5428,Z550,Z550⟩,⟨Z1735,Z6875,Z1735,Z1735⟩,⟨Z2826,(R Z7659 u31 31),Z2826,Z2826⟩,(R Z4776 u76 76)⟩,⟨⟨(R u1 Z814 1),(R Z5557 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1931,Z7016,Z1931,Z1931⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R Z7792 u31 31) u116 116),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,(R Z4889 u76 76)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5206,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1076,Z5743,Z1076,Z1076⟩,⟨(R u48 Z2261 48),Z7348,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3691⟩,⟨⟨(R u7 Z342 7),(R Z5342 u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1381,Z6750,Z1381,Z1381⟩,⟨(R (R (R (R Z2612 u98 98) u116 116) u118 118) u122 122),(R Z7488 u116 116),(R (R (R (R Z2612 u98 98) u116 116) u118 118) u122 122),(R (R (R (R Z2612 u98 98) u116 116) u118 118) u122 122)⟩,(R Z4459 u96 96)⟩,⟨⟨(R u79 Z628 79),Z5454,(R u79 Z628 79),(R u79 Z628 79)⟩,⟨Z1819,Z6895,Z1819,Z1819⟩,⟨(R (R (R Z2877 u87 87) u103 103) u127 127),(R (R Z7736 u28 28) u31 31),(R (R (R Z2877 u87 87) u103 103) u127 127),(R (R (R Z2877 u87 87) u103 103) u127 127)⟩,(R Z4807 u76 76)⟩,⟨⟨Z873,(R Z5606 u96 96),Z873,Z873⟩,⟨(R u7 Z1992 7),(R Z7074 u98 98),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3321,(R (R Z7815 u98 98) u116 116),Z3321,Z3321⟩,Z4940⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5249 u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5775,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2339,(R Z7401 u28 28),Z2339,Z2339⟩,(R Z4039 u76 76)⟩,⟨⟨(R u65 Z431 65),Z5367,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157),(R Z6796 u28 28),(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157)⟩,⟨(R Z2662 u116 116),Z7561,(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R Z4603 u107 107)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5479 u107 107),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1835,(R Z6937 u31 31),Z1835,Z1835⟩,⟨(R u57 Z2940 57),(R Z7754 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4832 u76 76) u96 96)⟩,⟨⟨(R u84 Z904 84),(R Z5629 u96 96),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u112 112),(R Z7130 u28 28),(R (R (R Z2081 u72 72) u103 103) u112 112),(R (R (R Z2081 u72 72) u103 103) u112 112)⟩,⟨Z3384,(R Z7852 u116 116),Z3384,Z3384⟩,Z4975⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5277 u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1239 57),(R Z5804 u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u48 Z2463 48),Z7443,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z4223⟩,⟨⟨Z486,Z5391,Z486,Z486⟩,⟨Z1659,(R Z6852 u31 31),Z1659,Z1659⟩,⟨(R Z2690 u20 20),(R Z7602 u31 31),(R Z2690 u20 20),(R Z2690 u20 20)⟩,(R Z4739 u76 76)⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R Z5519 u96 96),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1879,(R Z6980 u116 116),Z1879,Z1879⟩,⟨(R u57 Z3021 57),(R (R Z7773 u31 31) u98 98),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4856 u76 76)⟩,⟨⟨Z958,Z5667,Z958,Z958⟩,⟨Z2151,Z7171,Z2151,Z2151⟩,Z3449,Z5009⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z5049,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1032,(R Z5708 u107 107),Z1032,Z1032⟩,⟨Z2245,(R Z7262 u31 31),Z2245,Z2245⟩,Z3641⟩,⟨⟨(R u7 Z309 7),Z5319,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1322,Z5857,Z1322,Z1322⟩,⟨Z2560,Z7471,Z2560,Z2560⟩,Z4391⟩,⟨⟨Z557,(R (R Z5434 u96 96) u107 107),Z557,Z557⟩,⟨Z1773,(R Z6881 u116 116),Z1773,Z1773⟩,⟨Z2832,(R Z7692 u28 28),Z2832,Z2832⟩,(R Z4781 u76 76)⟩,⟨⟨(R u1 Z823 1),Z5575,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z7036 u116 116),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u128 Z3116 128),(R (R Z7796 u31 31) u116 116),(R u128 Z3116 128),(R u128 Z3116 128)⟩,(R Z4894 u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5219,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1088,Z5750,Z1088,Z1088⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),(R Z7357 u28 28),(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,Z3800⟩,⟨⟨(R u1 Z389 1),(R Z5348 u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1389,Z6759,Z1389,Z1389⟩,⟨Z2623,(R Z7512 u28 28),Z2623,Z2623⟩,(R Z4519 u107 107)⟩,⟨⟨Z635,Z5462,Z635,Z635⟩,⟨Z1823,(R Z6899 u116 116),Z1823,Z1823⟩,⟨Z2888,(R (R Z7740 u28 28) u31 31),Z2888,Z2888⟩,(R Z4811 u76 76)⟩,⟨⟨(R Z886 u20 20),(R Z5613 u96 96),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u7 Z1997 7),Z7079,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3351,Z7827,Z3351,Z3351⟩,Z4946⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5262,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1141 7),Z5780,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7413 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z4059⟩,⟨⟨Z452,(R Z5373 u107 107),Z452,Z452⟩,⟨Z1487,Z6825,Z1487,Z1487⟩,⟨Z2667,(R (R Z7588 u28 28) u31 31),Z2667,Z2667⟩,Z4631⟩,⟨⟨Z683,Z5496,Z683,Z683⟩,⟨Z1849,(R Z6949 u28 28),Z1849,Z1849⟩,⟨(R u57 Z2947 57),(R Z7760 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4836 u76 76) u96 96)⟩,⟨⟨Z908,(R Z5641 u96 96),Z908,Z908⟩,⟨(R u57 Z2093 57),(R (R Z7137 u31 31) u98 98),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3412,(R Z4981 u96 96)⟩⟩,⟨⟨⟨Z267,(R Z5282 u107 107),Z267,Z267⟩,⟨(R u57 Z1248 57),(R Z5809 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176),(R Z7448 u28 28),(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176)⟩,Z4243⟩,⟨⟨(R Z490 u76 76),Z5403,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u65 Z1698 65),(R Z6857 u98 98),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z7615,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,(R Z4743 u76 76)⟩,⟨⟨(R u79 (R u71 Z751 71) 79),Z5530,(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1902,(R Z6995 u28 28),Z1902,Z1902⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7778 u31 31),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,(R Z4864 u76 76)⟩,⟨⟨(R u84 Z999 84),(R Z5672 u107 107),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z7197,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3491,Z5016⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5196,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1056,Z5714,Z1056,Z1056⟩,⟨(R u48 Z2249 48),Z7287,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3647⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z5324,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R (R Z1339 u94 94) u122 122),Z5866,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z7480,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,Z4409⟩,⟨⟨(R (R Z570 u28 28) u140 140),(R Z5440 u96 96),(R (R Z570 u28 28) u140 140),(R (R Z570 u28 28) u140 140)⟩,⟨Z1791,Z6887,Z1791,Z1791⟩,⟨(R u63 Z2842 63),(R Z7701 u31 31),(R u63 Z2842 63),(R u63 Z2842 63)⟩,(R Z4794 u76 76)⟩,⟨⟨(R u65 Z847 65),Z5582,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1974 u110 110) u118 118),Z7049,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R (R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64) u191 191),(R Z7803 u98 98),(R (R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64) u191 191)⟩,(R Z4899 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5235 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5757 u107 107),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R (R Z2294 u76 76) u112 112),(R Z7372 u98 98),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,Z3825⟩,⟨⟨(R u1 Z402 1),Z5353,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1393,Z6775,Z1393,Z1393⟩,⟨Z2652,(R Z7528 u28 28),Z2652,Z2652⟩,Z4543⟩,⟨⟨(R Z650 u69 69),Z5468,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1827,Z6920,Z1827,Z1827⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R Z7744 u28 28) u98 98),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,(R Z4821 u76 76)⟩,⟨⟨(R u84 Z891 84),(R (R Z5619 u96 96) u107 107),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u48 Z2044 48),Z7090,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3357,(R Z7835 u116 116),Z3357,Z3357⟩,Z4956⟩⟩,⟨⟨⟨Z163,Z5266,Z163,Z163⟩,⟨Z1184,Z5786,Z1184,Z1184⟩,⟨(R u48 Z2403 48),(R Z7421 u116 116),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z4091⟩,⟨⟨Z461,Z5379,Z461,Z461⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z6841 u28 28),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2672,(R Z7592 u28 28),Z2672,Z2672⟩,Z4695⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5501,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R Z1865 u98 98) u116 116),Z6964,(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨(R u121 Z2957 121),(R (R Z7764 u28 28) u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4843 u76 76)⟩,⟨⟨Z917,(R Z5648 u96 96),Z917,Z917⟩,⟨(R u121 Z2117 121),(R Z7147 u98 98),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3424,(R Z4987 u96 96)⟩⟩,⟨⟨⟨Z290,Z5298,Z290,Z290⟩,⟨(R u121 Z1271 121),Z5823,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2512 57),(R Z7452 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z4267⟩,⟨⟨Z503,Z5408,Z503,Z503⟩,⟨(R u65 Z1704 65),(R (R Z6861 u98 98) u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2757,Z7631,Z2757,Z2757⟩,(R Z4748 u76 76)⟩,⟨⟨(R u48 Z771 48),(R Z5542 u107 107),(R u48 Z771 48),(R u48 Z771 48)⟩,⟨(R (R Z1919 u69 69) u103 103),(R (R Z7001 u31 31) u98 98),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u121 Z3046 121),(R Z7782 u31 31),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4870 u76 76) u107 107)⟩,⟨⟨(R u84 Z1007 84),(R Z5677 u107 107),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z2186 u98 98) u122 122),Z7211,(R (R Z2186 u98 98) u122 122),(R (R Z2186 u98 98) u122 122)⟩,Z3501,(R Z5023 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5200,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1072 u69 69) u87 87),(R Z5722 u107 107),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R u48 Z2255 48),(R Z7322 u28 28),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3663⟩,⟨⟨(R u7 Z338 7),Z5336,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1363 u28 28) u31 31) u155 155),Z6727,(R (R (R Z1363 u28 28) u31 31) u155 155),(R (R (R Z1363 u28 28) u31 31) u155 155)⟩,⟨(R (R (R (R Z2607 u98 98) u116 116) u118 118) u122 122),(R Z7484 u116 116),(R (R (R (R Z2607 u98 98) u116 116) u118 118) u122 122),(R (R (R (R Z2607 u98 98) u116 116) u118 118) u122 122)⟩,(R Z4439 u96 96)⟩,⟨⟨(R Z620 u15 15),(R Z5445 u107 107),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R (R Z1815 u67 67) u107 107),(R Z6891 u28 28),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨(R (R Z2872 u103 103) u127 127),(R Z7730 u116 116),(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩,(R (R Z4800 u76 76) u96 96)⟩,⟨⟨(R u65 Z854 65),(R Z5594 u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1984 7),Z7069,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u128 (R (R (R Z3315 u96 96) u112 112) u127 127) 128),(R Z7809 u98 98),(R u128 (R (R (R Z3315 u96 96) u112 112) u127 127) 128),(R u128 (R (R (R Z3315 u96 96) u112 112) u127 127) 128)⟩,Z4933⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5242 u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5763,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z7389,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,(R Z3983 u76 76)⟩,⟨⟨(R u65 Z422 65),Z5360,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1435 84),(R Z6784 u31 31),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2658,(R Z7536 u31 31),Z2658,Z2658⟩,Z4575⟩,⟨⟨Z657,(R Z5475 u107 107),Z657,Z657⟩,⟨Z1831,Z6929,Z1831,Z1831⟩,⟨Z2914,(R Z7750 u28 28),Z2914,Z2914⟩,(R (R Z4826 u76 76) u96 96)⟩,⟨⟨Z897,(R (R Z5623 u96 96) u107 107),Z897,Z897⟩,⟨(R (R Z2077 u103 103) u112 112),(R Z7109 u31 31),(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨Z3375,(R Z7846 u116 116),Z3375,Z3375⟩,Z4964⟩⟩,⟨⟨⟨(R u84 Z183 84),Z5272,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1207 u20 20),(R Z5793 u107 107),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u63 Z2413 63),(R Z7434 u28 28),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z4191⟩,⟨⟨Z476,(R Z5385 u107 107),Z476,Z476⟩,⟨(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),(R (R Z6846 u28 28) u116 116),(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160)⟩,⟨Z2680,(R Z7596 u28 28),Z2680,Z2680⟩,(R Z4734 u76 76)⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R Z5515 u96 96),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R Z1869 u116 116),(R Z6972 u28 28),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z7768 u28 28) u116 116),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R Z4849 u76 76)⟩,⟨⟨(R Z941 u20 20),Z5660,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2131 u107 107),Z7163,(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3441,Z4996⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5305,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u121 Z1279 121),Z5829,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2541 121),(R Z7458 u31 31),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4303⟩,⟨⟨(R u79 Z531 79),Z5413,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1726,(R Z6867 u116 116),Z1726,Z1726⟩,⟨(R (R Z2766 u118 118) u125 125),(R (R Z7652 u31 31) u98 98),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,(R (R Z4771 u76 76) u96 96)⟩,⟨⟨(R u48 Z778 48),Z5548,(R u48 Z778 48),(R u48 Z778 48)⟩,⟨(R (R Z1923 u69 69) u103 103),(R Z7006 u31 31),(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨Z3071,(R Z7788 u31 31),Z3071,Z3071⟩,(R (R Z4874 u76 76) u107 107)⟩,⟨⟨(R u84 Z1017 84),Z5695,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z2196,(R (R Z7249 u28 28) u98 98),Z2196,Z2196⟩,Z3521,Z5030⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5044,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5702,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R Z2212 u171 171),(R Z7256 u28 28),(R Z2212 u171 171),(R Z2212 u171 171)⟩,Z3632⟩,⟨⟨(R u7 Z302 7),Z5316,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5853,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u121 Z2550 121),(R Z7465 u98 98),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z4379⟩,⟨⟨Z551,Z5429,Z551,Z551⟩,⟨Z1736,(R Z6876 u116 116),Z1736,Z1736⟩,⟨(R u63 Z2827 63),(R Z7663 u98 98),(R u63 Z2827 63),(R u63 Z2827 63)⟩,(R Z4778 u76 76)⟩,⟨⟨(R u1 Z817 1),Z5564,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1937,(R Z7020 u116 116),Z1937,Z1937⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z7793 u31 31),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,(R Z4890 u76 76)⟩⟩,⟨⟨⟨Z35,Z5211,Z35,Z35⟩,⟨Z1077,Z5744,Z1077,Z1077⟩,⟨Z2262,Z7350,Z2262,Z2262⟩,Z3696⟩,⟨⟨(R u7 Z343 7),(R (R Z5343 u96 96) u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1384,Z6753,Z1384,Z1384⟩,⟨Z2613,(R Z7491 u28 28),Z2613,Z2613⟩,(R Z4461 u96 96)⟩,⟨⟨(R u79 Z629 79),(R Z5455 u107 107),(R u79 Z629 79),(R u79 Z629 79)⟩,⟨Z1820,Z6896,Z1820,Z1820⟩,⟨Z2878,(R (R Z7737 u28 28) u31 31),Z2878,Z2878⟩,(R Z4808 u76 76)⟩,⟨⟨Z881,(R (R Z5608 u96 96) u107 107),Z881,Z881⟩,⟨(R u7 Z1993 7),Z7075,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3323,(R Z7816 u98 98),Z3323,Z3323⟩,Z4941⟩⟩,⟨⟨⟨(R Z87 u98 98),Z5256,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u7 Z1132 7),Z5776,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7402 u31 31),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,(R Z4041 u76 76)⟩,⟨⟨Z436,Z5369,Z436,Z436⟩,⟨(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157),Z6802,(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157)⟩,⟨(R Z2663 u116 116),Z7565,(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R Z4607 u107 107)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5483,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1836,Z6940,Z1836,Z1836⟩,⟨(R u57 Z2941 57),(R Z7755 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4833 u76 76) u96 96)⟩,⟨⟨(R u84 Z905 84),(R Z5630 u96 96),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z2083,(R Z7132 u28 28),Z2083,Z2083⟩,Z3385,Z4976⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5279 u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1242 57),(R Z5805 u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u48 Z2472 48),(R (R Z7444 u28 28) u31 31),(R u48 Z2472 48),(R u48 Z2472 48)⟩,Z4231⟩,⟨⟨(R Z487 u76 76),Z5393,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u1 Z1663 1),(R Z6853 u31 31),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2692 u20 20),(R (R Z7603 u31 31) u116 116),(R Z2692 u20 20),(R Z2692 u20 20)⟩,(R Z4740 u76 76)⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z5521,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1893,(R Z6982 u28 28),Z1893,Z1893⟩,⟨(R u57 Z3022 57),(R (R (R Z7774 u31 31) u98 98) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4857 u76 76)⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z5668,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z7188,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3471,Z5010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5052,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1044,Z5711,Z1044,Z1044⟩,⟨Z2246,(R (R Z7263 u31 31) u116 116),Z2246,Z2246⟩,Z3642⟩,⟨⟨(R u7 Z310 7),Z5321,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1328,Z5858,Z1328,Z1328⟩,⟨Z2563,(R Z7472 u116 116),Z2563,Z2563⟩,Z4399⟩,⟨⟨Z559,(R Z5435 u96 96),Z559,Z559⟩,⟨Z1782,Z6884,Z1782,Z1782⟩,⟨(R u63 Z2836 63),(R Z7693 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R Z4782 u76 76)⟩,⟨⟨(R u65 Z840 65),Z5577,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1954,Z7038,Z1954,Z1954⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z7798 u98 98),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩,(R Z4895 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5220,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5753 u107 107),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),(R Z7358 u28 28),(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,Z3821⟩,⟨⟨(R u1 Z392 1),(R Z5349 u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1390,Z6760,Z1390,Z1390⟩,⟨Z2626,(R (R Z7522 u28 28) u31 31),Z2626,Z2626⟩,Z4523⟩,⟨⟨(R u79 Z637 79),(R Z5464 u107 107),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1824,Z6900,Z1824,Z1824⟩,⟨Z2897,(R (R Z7741 u28 28) u98 98),Z2897,Z2897⟩,(R (R Z4813 u76 76) u96 96)⟩,⟨⟨(R Z887 u20 20),(R Z5614 u96 96),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2030,(R Z7080 u116 116),Z2030,Z2030⟩,⟨Z3352,(R Z7828 u116 116),Z3352,Z3352⟩,Z4948⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5263,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1145 7),Z5781,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2347 u125 125),(R Z7414 u31 31),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z4067⟩,⟨⟨Z453,Z5376,Z453,Z453⟩,⟨Z1490,Z6835,Z1490,Z1490⟩,⟨Z2668,(R (R Z7589 u28 28) u98 98),Z2668,Z2668⟩,Z4635⟩,⟨⟨Z689,Z5497,Z689,Z689⟩,⟨Z1851,Z6959,Z1851,Z1851⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R Z7761 u28 28) u116 116),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,(R Z4838 u76 76)⟩,⟨⟨Z909,(R Z5644 u96 96),Z909,Z909⟩,⟨(R u57 Z2095 57),(R Z7140 u31 31),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3413,(R (R Z4982 u96 96) u107 107)⟩⟩,⟨⟨⟨Z268,(R Z5283 u107 107),Z268,Z268⟩,⟨(R u121 Z1265 121),(R Z5811 u107 107),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176),(R Z7449 u28 28),(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176)⟩,Z4245⟩,⟨⟨Z491,Z5404,Z491,Z491⟩,⟨(R u65 Z1700 65),(R Z6858 u98 98),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z7623,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,(R Z4745 u76 76)⟩,⟨⟨(R u79 Z754 79),Z5536,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1903,(R Z6996 u28 28),Z1903,Z1903⟩,⟨(R u57 Z3032 57),(R Z7779 u31 31),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4865 u76 76)⟩,⟨⟨(R u84 Z1001 84),(R Z5674 u107 107),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z2166,Z7198,Z2166,Z2166⟩,Z3496,Z5017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5197,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1058,Z5715,Z1058,Z1058⟩,⟨Z2252,Z7295,Z2252,Z2252⟩,Z3649⟩,⟨⟨(R u7 Z335 7),Z5325,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1340 u94 94) u122 122),Z5869,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z7481 u116 116),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,Z4411⟩,⟨⟨(R (R Z572 u28 28) u140 140),(R Z5441 u96 96),(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,⟨Z1794,Z6888,Z1794,Z1794⟩,⟨(R u63 Z2843 63),(R Z7708 u98 98),(R u63 Z2843 63),(R u63 Z2843 63)⟩,(R Z4796 u76 76)⟩,⟨⟨(R u65 Z849 65),Z5584,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R Z1975 u98 98) u110 110) u118 118),Z7050,(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R Z1975 u98 98) u110 110) u118 118)⟩,⟨(R (R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64) u191 191),(R Z7804 u98 98),(R (R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64) u191 191)⟩,(R Z4901 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5237 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1103,(R Z5758 u107 107),Z1103,Z1103⟩,⟨Z2295,(R (R Z7375 u98 98) u116 116),Z2295,Z2295⟩,Z3854⟩,⟨⟨(R u65 Z415 65),(R Z5354 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1422 84),(R Z6777 u116 116),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2655,(R (R Z7531 u31 31) u98 98),Z2655,Z2655⟩,Z4545⟩,⟨⟨Z652,Z5470,Z652,Z652⟩,⟨Z1828,Z6921,Z1828,Z1828⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R Z7745 u28 28) u98 98),(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,(R Z4822 u76 76)⟩,⟨⟨(R u84 Z892 84),(R (R Z5620 u96 96) u107 107),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u48 Z2047 48),(R Z7097 u28 28),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3359,Z7837,Z3359,Z3359⟩,Z4960⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5268 u107 107),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1197,(R Z5790 u107 107),Z1197,Z1197⟩,⟨(R u63 (R u48 Z2404 48) 63),Z7422,(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,Z4103⟩,⟨⟨Z462,Z5380,Z462,Z462⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z6843 u28 28),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2674,(R Z7593 u28 28),Z2674,Z2674⟩,Z4699⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5504,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R Z1866 u98 98),Z6965,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u121 Z2961 121),(R Z7765 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4844 u76 76)⟩,⟨⟨Z928,(R Z5650 u96 96),Z928,Z928⟩,⟨(R u121 Z2119 121),(R Z7149 u98 98),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3425,(R Z4988 u96 96)⟩⟩,⟨⟨⟨Z291,Z5300,Z291,Z291⟩,⟨(R u121 Z1274 121),Z5824,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2518 57),(R Z7454 u31 31),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4269⟩,⟨⟨(R Z514 u15 15),Z5409,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R Z1706 u98 98),Z6864,(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2758,(R Z7633 u28 28),Z2758,Z2758⟩,(R Z4749 u76 76)⟩,⟨⟨Z772,Z5545,Z772,Z772⟩,⟨(R (R Z1920 u69 69) u103 103),(R Z7002 u31 31),(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨(R u121 Z3048 121),(R Z7783 u31 31),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R Z4871 u76 76) u107 107)⟩,⟨⟨(R u84 Z1008 84),(R Z5678 u107 107),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R (R Z2187 u98 98) u110 110) u122 122),(R Z7217 u28 28),(R (R (R Z2187 u98 98) u110 110) u122 122),(R (R (R Z2187 u98 98) u110 110) u122 122)⟩,Z3505,(R Z5025 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5202,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1073 u69 69) u87 87),(R Z5723 u107 107),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨Z2258,(R Z7334 u31 31),Z2258,Z2258⟩,Z3668⟩,⟨⟨(R u7 Z339 7),Z5337,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1364 u28 28) u31 31) u155 155),(R Z6738 u28 28),(R (R (R Z1364 u28 28) u31 31) u155 155),(R (R (R Z1364 u28 28) u31 31) u155 155)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z7485,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,(R Z4447 u96 96)⟩,⟨⟨(R Z621 u15 15),Z5446,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R (R (R Z1816 u67 67) u103 103) u107 107),(R Z6892 u31 31),(R (R (R Z1816 u67 67) u103 103) u107 107),(R (R (R Z1816 u67 67) u103 103) u107 107)⟩,⟨(R (R Z2874 u87 87) u103 103),Z7731,(R (R Z2874 u87 87) u103 103),(R (R Z2874 u87 87) u103 103)⟩,(R Z4801 u76 76)⟩,⟨⟨(R u65 Z856 65),(R Z5596 u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1986 7),Z7071,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3317,(R (R Z7810 u98 98) u116 116),Z3317,Z3317⟩,Z4934⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5244 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1125 u118 118),Z5764,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z7390 u116 116),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,(R Z3995 u76 76)⟩,⟨⟨(R u65 Z427 65),Z5361,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1443 u76 76) u96 96),Z6788,(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨Z2659,(R (R Z7537 u31 31) u116 116),Z2659,Z2659⟩,Z4579⟩,⟨⟨Z663,(R Z5476 u107 107),Z663,Z663⟩,⟨Z1832,(R Z6930 u116 116),Z1832,Z1832⟩,⟨(R u128 Z2924 128),(R Z7751 u28 28),(R u128 Z2924 128),(R u128 Z2924 128)⟩,(R (R Z4827 u76 76) u96 96)⟩,⟨⟨(R u84 Z901 84),(R Z5626 u96 96),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R (R Z2078 u72 72) u103 103) u112 112),Z7123,(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R (R Z2078 u72 72) u103 103) u112 112)⟩,⟨Z3376,Z7847,Z3376,Z3376⟩,(R Z4970 u107 107)⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),Z5273,(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨(R u84 Z1221 84),(R Z5794 u107 107),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R (R (R Z2448 u103 103) u107 107) u112 112) u127 127),Z7439,(R (R (R (R Z2448 u103 103) u107 107) u112 112) u127 127),(R (R (R (R Z2448 u103 103) u107 107) u112 112) u127 127)⟩,Z4199⟩,⟨⟨Z483,(R Z5386 u107 107),Z483,Z483⟩,⟨(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),(R (R Z6848 u31 31) u98 98),(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160)⟩,⟨Z2683,(R (R Z7597 u31 31) u98 98),Z2683,Z2683⟩,(R Z4735 u76 76)⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R Z5516 u96 96),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R (R Z1870 u98 98) u116 116),Z6975,(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,⟨Z3018,(R (R Z7769 u31 31) u98 98),Z3018,Z3018⟩,(R (R Z4850 u76 76) u107 107)⟩,⟨⟨(R u84 Z945 84),Z5661,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z2136,Z7164,Z2136,Z2136⟩,Z3443,Z4998⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z5308,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u121 Z1280 121),Z5830,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2542 121),(R (R Z7459 u31 31) u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R Z4319 u96 96)⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),Z5415,(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨Z1729,Z6869,Z1729,Z1729⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7656 u31 31),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,(R Z4773 u76 76)⟩,⟨⟨(R Z779 u15 15),Z5549,(R Z779 u15 15),(R Z779 u15 15)⟩,⟨Z1924,(R (R Z7007 u31 31) u116 116),Z1924,Z1924⟩,⟨Z3079,(R (R Z7789 u31 31) u116 116),Z3079,Z3079⟩,(R Z4879 u76 76)⟩,⟨⟨(R (R u84 Z1018 84) u116 116),Z5696,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z2198,(R Z7252 u28 28),Z2198,Z2198⟩,Z3545,Z5031⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5045,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1023,Z5703,Z1023,Z1023⟩,⟨Z2242,(R Z7258 u31 31),Z2242,Z2242⟩,Z3633⟩,⟨⟨(R u7 Z305 7),Z5317,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5854,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u121 Z2551 121),(R (R Z7466 u98 98) u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z4383⟩,⟨⟨Z553,(R Z5431 u96 96),Z553,Z553⟩,⟨Z1738,Z6878,Z1738,Z1738⟩,⟨Z2829,Z7669,Z2829,Z2829⟩,(R Z4779 u76 76)⟩,⟨⟨(R u1 Z819 1),Z5572,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z7021,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u128 Z3103 128),(R (R Z7794 u31 31) u116 116),(R u128 Z3103 128),(R u128 Z3103 128)⟩,(R Z4891 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5212,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1079,Z5745,Z1079,Z1079⟩,⟨Z2282,(R (R Z7354 u28 28) u98 98),Z2282,Z2282⟩,Z3756⟩,⟨⟨(R u7 Z344 7),(R Z5346 u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1387,(R Z6754 u28 28),Z1387,Z1387⟩,⟨Z2619,(R Z7492 u31 31),Z2619,Z2619⟩,(R Z4463 u96 96)⟩,⟨⟨Z631,Z5458,Z631,Z631⟩,⟨Z1821,Z6897,Z1821,Z1821⟩,⟨Z2884,(R (R Z7738 u28 28) u31 31),Z2884,Z2884⟩,(R Z4809 u76 76)⟩,⟨⟨Z882,(R Z5611 u96 96),Z882,Z882⟩,⟨(R u7 Z1995 7),Z7077,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3326,Z7823,Z3326,Z3326⟩,Z4942⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5258,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1135 7),Z5777,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7407,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,(R Z4043 u76 76)⟩,⟨⟨Z440,Z5370,Z440,Z440⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z6808 u28 28),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R Z2664 u116 116),(R Z7568 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R Z4611 u107 107)⟩,⟨⟨Z679,Z5486,Z679,Z679⟩,⟨Z1837,Z6942,Z1837,Z1837⟩,⟨(R u57 Z2945 57),(R Z7756 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4834 u76 76) u96 96)⟩,⟨⟨(R u84 Z906 84),(R Z5639 u96 96),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u57 Z2086 57),(R Z7133 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3386,Z4977⟩⟩,⟨⟨⟨Z247,(R Z5280 u107 107),Z247,Z247⟩,⟨(R u57 Z1244 57),(R Z5807 u107 107),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176),(R (R Z7445 u28 28) u98 98),(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176)⟩,Z4235⟩,⟨⟨(R Z488 u76 76),Z5394,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u1 Z1666 1),(R (R Z6854 u31 31) u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2719,(R Z7604 u31 31),Z2719,Z2719⟩,(R Z4741 u76 76)⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z5524,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1894,Z6987,Z1894,Z1894⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z7775 u31 31) u98 98),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,(R (R Z4859 u76 76) u107 107)⟩,⟨⟨(R u84 Z997 84),Z5669,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z7192 u28 28),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3488,(R Z5012 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5054,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1046,Z5712,Z1046,Z1046⟩,⟨(R u48 Z2247 48),Z7275,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3644⟩,⟨⟨(R u7 Z312 7),Z5322,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R Z1336 u94 94) u122 122),Z5860,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2564,Z7473,Z2564,Z2564⟩,Z4403⟩,⟨⟨Z561,(R Z5437 u96 96),Z561,Z561⟩,⟨Z1787,Z6885,Z1787,Z1787⟩,⟨(R u63 Z2839 63),(R Z7694 u28 28),(R u63 Z2839 63),(R u63 Z2839 63)⟩,(R (R Z4790 u76 76) u107 107)⟩,⟨⟨(R u65 Z843 65),Z5578,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z1971 u98 98) u110 110) u118 118),(R Z7043 u28 28),(R (R (R Z1971 u98 98) u110 110) u118 118),(R (R (R Z1971 u98 98) u110 110) u118 118)⟩,⟨(R u63 Z3228 63),(R Z7799 u98 98),(R u63 Z3228 63),(R u63 Z3228 63)⟩,(R Z4896 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5222 u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5755 u107 107),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z7359 u28 28),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3823⟩,⟨⟨(R u1 Z396 1),(R Z5350 u96 96),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1391,(R Z6771 u98 98),Z1391,Z1391⟩,⟨Z2632,(R Z7526 u28 28),Z2632,Z2632⟩,Z4535⟩,⟨⟨(R u79 Z641 79),Z5465,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1825,Z6913,Z1825,Z1825⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R Z7742 u28 28) u98 98),(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩,(R (R Z4817 u76 76) u107 107)⟩,⟨⟨(R Z888 u20 20),(R Z5615 u96 96),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u48 Z2041 48),Z7081,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3353,(R Z7830 u116 116),Z3353,Z3353⟩,Z4949⟩⟩,⟨⟨⟨Z141,Z5264,Z141,Z141⟩,⟨(R u7 Z1148 7),Z5783,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2401,Z7419,Z2401,Z2401⟩,(R Z4071 u96 96)⟩,⟨⟨Z456,Z5377,Z456,Z456⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z6839 u28 28) u31 31),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2669,(R Z7590 u28 28),Z2669,Z2669⟩,Z4639⟩,⟨⟨(R Z700 u110 110),Z5499,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1853,(R Z6961 u28 28),Z1853,Z1853⟩,⟨(R u121 Z2955 121),(R Z7762 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4839 u76 76)⟩,⟨⟨Z910,(R Z5645 u96 96),Z910,Z910⟩,⟨(R u57 Z2097 57),(R Z7141 u31 31),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3415,(R Z4985 u96 96)⟩⟩,⟨⟨⟨Z269,Z5289,Z269,Z269⟩,⟨(R u121 Z1268 121),(R Z5812 u107 107),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2507,(R Z7450 u28 28),Z2507,Z2507⟩,(R Z4263 u96 96)⟩,⟨⟨(R Z492 u76 76),Z5405,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u65 Z1701 65),(R Z6859 u98 98),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z7627,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,(R Z4746 u76 76)⟩,⟨⟨Z758,Z5539,Z758,Z758⟩,⟨Z1905,(R Z6997 u28 28),Z1905,Z1905⟩,⟨(R u57 Z3033 57),(R (R Z7780 u31 31) u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4866 u76 76)⟩,⟨⟨(R u84 Z1002 84),(R Z5675 u107 107),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R (R Z2183 u98 98) u110 110) u122 122),Z7199,(R (R (R Z2183 u98 98) u110 110) u122 122),(R (R (R Z2183 u98 98) u110 110) u122 122)⟩,Z3498,Z5018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5198,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1067,(R Z5719 u107 107),Z1067,Z1067⟩,⟨(R u48 Z2253 48),(R Z7298 u31 31),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3651⟩,⟨⟨(R u7 Z336 7),Z5328,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1341,Z6713,Z1341,Z1341⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z7482,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,(R Z4427 u96 96)⟩,⟨⟨Z599,Z5443,Z599,Z599⟩,⟨(R (R (R Z1813 u67 67) u103 103) u107 107),Z6889,(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R (R Z1813 u67 67) u103 103) u107 107)⟩,⟨Z2848,Z7723,Z2848,Z2848⟩,(R Z4797 u76 76)⟩,⟨⟨(R u65 Z851 65),(R Z5588 u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R Z1976 u98 98) u110 110) u118 118),(R Z7059 u31 31),(R (R (R Z1976 u98 98) u110 110) u118 118),(R (R (R Z1976 u98 98) u110 110) u118 118)⟩,⟨(R (R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64) u191 191),(R (R Z7806 u98 98) u116 116),(R (R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64) u191 191)⟩,Z4921⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5238 u96 96) u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1105,(R Z5759 u107 107),Z1105,Z1105⟩,⟨Z2310,Z7383,Z2310,Z2310⟩,Z3866⟩,⟨⟨(R u65 Z418 65),Z5358,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1424,Z6779,Z1424,Z1424⟩,⟨Z2656,(R Z7532 u31 31),Z2656,Z2656⟩,(R Z4555 u107 107)⟩,⟨⟨Z653,Z5471,Z653,Z653⟩,⟨Z1829,(R Z6923 u31 31),Z1829,Z1829⟩,⟨(R u128 Z2912 128),(R (R (R Z7746 u28 28) u98 98) u116 116),(R u128 Z2912 128),(R u128 Z2912 128)⟩,(R Z4823 u76 76)⟩,⟨⟨(R u84 Z894 84),(R (R Z5621 u96 96) u107 107),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z2053,(R Z7098 u31 31),Z2053,Z2053⟩,⟨Z3372,Z7843,Z3372,Z3372⟩,Z4962⟩⟩,⟨⟨⟨(R Z165 u20 20),Z5269,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1202,(R Z5791 u107 107),Z1202,Z1202⟩,⟨(R u63 (R u48 Z2407 48) 63),(R Z7425 u31 31),(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,Z4107⟩,⟨⟨Z472,(R Z5382 u107 107),Z472,Z472⟩,⟨(R u79 Z1591 79),(R Z6844 u28 28),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2677,(R Z7594 u28 28),Z2677,Z2677⟩,Z4703⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5506,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R (R Z1867 u98 98) u116 116),(R Z6969 u116 116),(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,⟨(R u121 Z2962 121),(R (R Z7766 u28 28) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4846 u76 76)⟩,⟨⟨Z932,Z5657,Z932,Z932⟩,⟨(R u121 Z2126 121),Z7153,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3427,(R Z4989 u96 96)⟩⟩,⟨⟨⟨Z292,Z5301,Z292,Z292⟩,⟨(R u121 Z1276 121),Z5825,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2535 121),(R Z7456 u31 31),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4291⟩,⟨⟨(R Z515 u15 15),Z5410,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1723,Z6865,Z1723,Z1723⟩,⟨Z2761,(R (R Z7643 u28 28) u31 31),Z2761,Z2761⟩,(R Z4769 u76 76)⟩,⟨⟨(R u48 Z774 48),Z5546,(R u48 Z774 48),(R u48 Z774 48)⟩,⟨(R (R Z1921 u69 69) u103 103),(R Z7003 u31 31),(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨(R u121 Z3059 121),(R (R Z7785 u31 31) u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R Z4872 u76 76) u107 107)⟩,⟨⟨(R u84 Z1010 84),Z5685,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R (R Z2188 u98 98) u110 110) u122 122),Z7244,(R (R (R Z2188 u98 98) u110 110) u122 122),(R (R (R Z2188 u98 98) u110 110) u122 122)⟩,Z3506,(R Z5026 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5204,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1074 u69 69),Z5739,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u48 Z2259 48),Z7338,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3689⟩,⟨⟨(R u7 Z340 7),(R Z5340 u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1366 u28 28) u31 31) u155 155),Z6743,(R (R (R Z1366 u28 28) u31 31) u155 155),(R (R (R Z1366 u28 28) u31 31) u155 155)⟩,⟨(R (R (R Z2610 u98 98) u116 116) u122 122),(R Z7486 u116 116),(R (R (R Z2610 u98 98) u116 116) u122 122),(R (R (R Z2610 u98 98) u116 116) u122 122)⟩,(R Z4451 u96 96)⟩,⟨⟨(R Z625 u15 15),Z5451,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),(R Z6893 u98 98),(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,⟨(R (R (R Z2875 u87 87) u103 103) u127 127),(R (R (R Z7733 u28 28) u31 31) u98 98),(R (R (R Z2875 u87 87) u103 103) u127 127),(R (R (R Z2875 u87 87) u103 103) u127 127)⟩,(R Z4802 u76 76)⟩,⟨⟨Z859,(R (R Z5599 u96 96) u107 107),Z859,Z859⟩,⟨(R u7 Z1987 7),(R Z7072 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3318,(R Z7812 u98 98),Z3318,Z3318⟩,Z4935⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5245 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5766,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z7391,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,(R (R Z3999 u76 76) u96 96)⟩,⟨⟨(R u65 Z428 65),Z5363,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1447,Z6789,Z1447,Z1447⟩,⟨(R Z2660 u116 116),(R Z7538 u31 31),(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R Z4591 u107 107)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z5477 u107 107),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1833,Z6931,Z1833,Z1833⟩,⟨(R (R Z2927 u116 116) u118 118),(R (R Z7752 u28 28) u116 116),(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩,(R (R Z4828 u76 76) u96 96)⟩,⟨⟨(R u84 Z902 84),(R Z5627 u96 96),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z2079 u72 72) u103 103),(R (R Z7128 u28 28) u31 31),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z3380,(R Z7849 u116 116),Z3380,Z3380⟩,Z4971⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5274,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1232 u72 72) u87 87) u96 96),(R Z5802 u107 107),(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R (R Z1232 u72 72) u87 87) u96 96)⟩,⟨(R u48 Z2459 48),Z7440,(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z4211⟩,⟨⟨Z484,(R Z5387 u107 107),Z484,Z484⟩,⟨(R (R (R (R Z1630 u30 30) u31 31) u64 64) u160 160),(R Z6849 u31 31),(R (R (R (R Z1630 u30 30) u31 31) u64 64) u160 160),(R (R (R (R Z1630 u30 30) u31 31) u64 64) u160 160)⟩,⟨(R Z2688 u20 20),(R Z7598 u31 31),(R Z2688 u20 20),(R Z2688 u20 20)⟩,(R Z4736 u76 76)⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R Z5517 u96 96),(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨Z1871,Z6976,Z1871,Z1871⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z7771 u31 31) u98 98),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R Z4853 u76 76)⟩,⟨⟨(R u84 Z947 84),(R Z5663 u107 107),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z2140,(R Z7165 u116 116),Z2140,Z2140⟩,Z3445,Z5000⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z5310,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1282,Z5832,Z1282,Z1282⟩,⟨(R u121 Z2544 121),(R Z7462 u98 98),(R u121 Z2544 121),(R u121 Z2544 121)⟩,(R Z4335 u107 107)⟩,⟨⟨Z547,(R Z5418 u96 96),Z547,Z547⟩,⟨Z1730,(R Z6872 u116 116),Z1730,Z1730⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7657 u31 31),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,(R Z4774 u76 76)⟩,⟨⟨(R (R (R (R Z810 u72 72) u76 76) u96 96) u112 112),(R Z5553 u107 107),(R (R (R (R Z810 u72 72) u76 76) u96 96) u112 112),(R (R (R (R Z810 u72 72) u76 76) u96 96) u112 112)⟩,⟨Z1925,(R Z7008 u31 31),Z1925,Z1925⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z7790 u31 31),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,(R Z4880 u76 76)⟩,⟨⟨(R (R u84 Z1019 84) u116 116),Z5698,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z2202,(R Z7253 u28 28),Z2202,Z2202⟩,Z3546,Z5032⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25598 ok25598)
