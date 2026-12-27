import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s30239 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1026930675263766600) (lf 909835983359918150) (lf 57349)) (node (lf 15235080355) (lf 1026930672914726966) (lf 15235080355) (lf 15235080355)) (node (lf 119310502125765) (lf 16845176858) (lf 119310502125765) (lf 119310502125765)) (node (lf 8121147447) (lf 828752500785184780) (lf 8121147447) (lf 8121147447))) (node (node (lf 1138699) (lf 864776894657396764) (lf 1138699) (lf 1138699)) (node (lf 24741830492172) (lf 8486403099391829803072) (lf 24741830492172) (lf 24741830492172)) (node (lf 48384216432660) (lf 1130534359763107882) (lf 48384216432660) (lf 48384216432660)) (node (lf 3178773) (lf 891794097059708948) (lf 3178773) (lf 3178773))) (node (node (lf 12013723795) (lf 94563771711528) (lf 12013723795) (lf 12013723795)) (node (lf 34088820293658) (lf 1026940568519524438) (lf 34088820293658) (lf 34088820293658)) (node (lf 123710025195679) (lf 999876092217098248) (lf 123710025195679) (lf 123710025195679)) (node (lf 3219847) (lf 891813892027105312) (lf 3219847) (lf 3219847))) (node (node (lf 18143888187405) (lf 1026915279751790636) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235326147) (lf 1130496974353940492) (lf 15235326147) (lf 15235326147)) (node (lf 66527500754985) (lf 8781505937789120135176) (lf 66527500754985) (lf 66527500754985)) (node (lf 1008900883859898412) (lf 999907980068044838) (lf 1008900883859898412) (lf 1008900883859898412)))) (node (node (node (lf 1597573) (lf 1117009264881107028) (lf 1597573) (lf 1597573)) (node (lf 125355869642914) (lf 1008926169741606966) (lf 125355869642914) (lf 125355869642914)) (node (lf 58829979607107) (lf 134705073881120) (lf 58829979607107) (lf 58829979607107)) (node (lf 1121531563521802424) (lf 7453277316283856453644) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 6346382602072256233604) (lf 837755296490635292) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8707709974640019669132) (lf 981890278997311552) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 531473140380483606) (lf 134704671424600) (lf 531473140380483606) (lf 531473140380483606)) (node (lf 3211553) (lf 101165136740374) (lf 3211553) (lf 3211553))) (node (node (lf 14295408773) (lf 7113981992) (lf 14295408773) (lf 14295408773)) (node (lf 864795044787617948) (lf 9150612001129799385178) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 123709958095064) (lf 882780298318921736) (lf 123709958095064) (lf 123709958095064)) (node (lf 954848892238331932) (lf 747687705076613156) (lf 954848892238331932) (lf 954848892238331932))) (node (node (lf 8117414157133615890572) (lf 900814490588217388) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 125908377182403) (lf 137998641610772) (lf 125908377182403) (lf 125908377182403)) (node (lf 1941733) (lf 999917873659576328) (lf 1941733) (lf 1941733)) (node (lf 119856096297014) (lf 909820590197129258) (lf 119856096297014) (lf 119856096297014)))) (node (node (node (lf 4630585349) (lf 1008926169741606923) (lf 4630585349) (lf 4630585349)) (node (lf 15436406918) (lf 864793388808405050) (lf 15436406918) (lf 15436406918)) (node (lf 5436465223) (lf 1130514568150859812) (lf 5436465223) (lf 5436465223)) (node (lf 7919747134) (lf 101165002080276) (lf 7919747134) (lf 7919747134))) (node (node (lf 1695889) (lf 7822320292945868685340) (lf 1695889) (lf 1695889)) (node (lf 91880723694654925561987088) (lf 1026930672914841672) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 15101272277) (lf 134703328395332) (lf 15101272277) (lf 15101272277)) (node (lf 3309867) (lf 882793492458504218) (lf 3309867) (lf 3309867))) (node (node (lf 12416376969) (lf 1008916274136809512) (lf 12416376969) (lf 12416376969)) (node (lf 105565935583390) (lf 1103469878763061256) (lf 105565935583390) (lf 105565935583390)) (node (lf 57181383442468) (lf 6494001586253917896712) (lf 57181383442468) (lf 57181383442468)) (node (lf 9060139048) (lf 122058140057636) (lf 9060139048) (lf 9060139048))) (node (node (lf 53330676293663) (lf 8486484153190006341676) (lf 53330676293663) (lf 53330676293663)) (node (lf 98530627489893313900199942) (lf 1103472078725873686) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1949872) (lf 7969660049559096819724) (lf 1949872) (lf 1949872)) (node (lf 981886979388424203) (lf 909835988728627270) (lf 981886979388424203) (lf 981886979388424203)))) (node (node (node (lf 73735) (lf 1035953265466703883) (lf 73735) (lf 73735)) (node (lf 90068884532267570048622602) (lf 102261695627322) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5839167571) (lf 1130514568285077542) (lf 5839167571) (lf 5839167571)) (node (lf 3227913) (lf 720657309608706068) (lf 3227913) (lf 3227913))) (node (node (lf 5436088337) (lf 8265123215508996046876) (lf 5436088337) (lf 5436088337)) (node (lf 12550824083) (lf 116555346788436) (lf 12550824083) (lf 12550824083)) (node (lf 122610379350219) (lf 16443490384) (lf 122610379350219) (lf 122610379350219)) (node (lf 3342663) (lf 909820588183601178) (lf 3342663) (lf 3342663))) (node (node (lf 972878684649324680) (lf 136347495612456) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 106115557171377) (lf 137997836746760) (lf 106115557171377) (lf 106115557171377)) (node (lf 131407143526599) (lf 999895883426693128) (lf 131407143526599) (lf 131407143526599)) (node (lf 125351036780555) (lf 999892586905026598) (lf 125351036780555) (lf 125351036780555))) (node (node (lf 123708011454621) (lf 1026922976333217846) (lf 123708011454621) (lf 123708011454621)) (node (lf 44535120453641) (lf 134700912082970) (lf 44535120453641) (lf 44535120453641)) (node (lf 2023635) (lf 909804095509053452) (lf 2023635) (lf 2023635)) (node (lf 954868679756480523) (lf 7969885257028256448574) (lf 954868679756480523) (lf 954868679756480523))))) (node (node (node (node (lf 548869) (lf 1117002668079775816) (lf 108858631127110) (lf 548869)) (node (lf 55528357404707) (lf 116554004594742) (lf 55528357404707) (lf 55528357404707)) (node (lf 118760746303684) (lf 1130494776672829472) (lf 118760746303684) (lf 118760746303684)) (node (lf 7986798679) (lf 999889286625263628) (lf 7986798679) (lf 7986798679))) (node (node (lf 614411) (lf 981870486713860124) (lf 614411) (lf 614411)) (node (lf 103915460059301) (lf 8265096213702441074752) (lf 103915460059301) (lf 103915460059301)) (node (lf 121510330671253) (lf 138000521101360) (lf 121510330671253) (lf 121510330671253)) (node (lf 3162391) (lf 765694402843852822) (lf 3162391) (lf 3162391))) (node (node (lf 1946329107) (lf 1035922479140667432) (lf 1946329107) (lf 1946329107)) (node (lf 105015911276715) (lf 123152416637014) (lf 105015911276715) (lf 105015911276715)) (node (lf 1008928926708908190) (lf 828743704423596040) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 85764591550475) (lf 7305793446681575456800) (lf 85764591550475) (lf 85764591550475))) (node (node (lf 17594132365324) (lf 9150422824656682041388) (lf 17594132365324) (lf 17594132365324)) (node (lf 14161633475) (lf 1103489670241091596) (lf 14161633475) (lf 14161633475)) (node (lf 57731139051561) (lf 999906878543134728) (lf 57731139051561) (lf 57731139051561)) (node (lf 1035922481624170540) (lf 91266445082662) (lf 1035922481624170540) (lf 1035922481624170540)))) (node (node (node (lf 1597575) (lf 119856096297046) (lf 1597575) (lf 1597575)) (node (lf 125355869642884) (lf 1117012562409111606) (lf 125355869642884) (lf 125355869642884)) (node (lf 119860392116362) (lf 1103473179177041956) (lf 119860392116362) (lf 119860392116362)) (node (lf 2056429) (lf 101164465651724) (lf 2056429) (lf 2056429))) (node (node (lf 774704907278172292) (lf 85767678771228) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 4228259887) (lf 9150593972437638709312) (lf 4228259887) (lf 4228259887)) (node (lf 48934106603593) (lf 1130511271360757822) (lf 48934106603593) (lf 48934106603593)) (node (lf 3195173) (lf 891795194960723990) (lf 3195173) (lf 3195173))) (node (node (lf 47832447049751) (lf 1008908577555300392) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362592315) (lf 1026943867457142880) (lf 4362592315) (lf 4362592315)) (node (lf 123709823844512) (lf 999887087333539848) (lf 123709823844512) (lf 123709823844512)) (node (lf 981870490002604060) (lf 7231889378995314442276) (lf 981870490002604060) (lf 981870490002604060))) (node (node (lf 4228128799) (lf 8265096202707324796972) (lf 4228128799) (lf 4228128799)) (node (lf 125908377182341) (lf 1130494775867523092) (lf 125908377182341) (lf 125908377182341)) (node (lf 7449960551) (lf 666609712409772044) (lf 7449960551) (lf 7449960551)) (node (lf 7113981959) (lf 101166881767472) (lf 7113981959) (lf 7113981959)))) (node (node (node (lf 4630683653) (lf 1035947767908483083) (lf 4630683653) (lf 4630683653)) (node (lf 26940786663433) (lf 8486367067296275890234) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449731143) (lf 134705073913892) (lf 7449731143) (lf 7449731143)) (node (lf 3162371) (lf 909808493555564564) (lf 3162371) (lf 3162371))) (node (node (lf 1695879) (lf 9150485866255372320796) (lf 1695879) (lf 1695879)) (node (lf 12953460909) (lf 8265123239698251857992) (lf 12953460909) (lf 12953460909)) (node (lf 136904298930377) (lf 1130514570432561222) (lf 136904298930377) (lf 136904298930377)) (node (lf 3244337) (lf 765702099425329178) (lf 3244337) (lf 3244337))) (node (node (lf 12416458901) (lf 116554004594728) (lf 12416458901) (lf 12416458901)) (node (lf 12819316894) (lf 1130496974085505032) (lf 12819316894) (lf 12819316894)) (node (lf 1099008066820260036) (lf 7453232278088559411208) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 105557411561483) (lf 999906880422182948) (lf 105557411561483) (lf 105557411561483))) (node (node (lf 10625756950164884652048) (lf 9150593961442522431532) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 927851487757353094) (lf 1130500273559961622) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 974899) (lf 675616911664529420) (lf 974899) (lf 974899)) (node (lf 1026922976333217803) (lf 108864000032838) (lf 1026922976333217803) (lf 1026922976333217803)))) (node (node (node (lf 1122439) (lf 1117018059967332359) (lf 1122439) (lf 1122439)) (node (lf 94569476931722) (lf 9150566947541339553850) (lf 94569476931722) (lf 94569476931722)) (node (lf 6107619411) (lf 1130534359494672422) (lf 6107619411) (lf 6107619411)) (node (lf 3178765) (lf 999890386673778708) (lf 3178765) (lf 3178765))) (node (node (lf 11879456909) (lf 1008892085552283676) (lf 11879456909) (lf 11879456909)) (node (lf 3355738132) (lf 8486484175180238897236) (lf 3355738132) (lf 3355738132)) (node (lf 1126021967399051474) (lf 138004682096720) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3293521) (lf 14899675162) (lf 3293521) (lf 3293521))) (node (node (lf 50029725442067) (lf 1035951066443415592) (lf 50029725442067) (lf 50029725442067)) (node (lf 869299194305118384) (lf 138003608567816) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 131407143297191) (lf 891813890416492552) (lf 131407143297191) (lf 131407143297191)) (node (lf 9329000488) (lf 855785095410728998) (lf 9329000488) (lf 9329000488))) (node (node (lf 1335331) (lf 900825483422728246) (lf 1335331) (lf 1335331)) (node (lf 48933703852101) (lf 137999849668634) (lf 48933703852101) (lf 48933703852101)) (node (lf 2056371) (lf 6051252709085342334988) (lf 2056371) (lf 2056371)) (node (lf 981890277923356683) (lf 122058542022718) (lf 981890277923356683) (lf 981890277923356683))))) (node (node (node (node (lf 286739) (lf 981901273039798283) (lf 1071978770393317446) (lf 286739)) (node (lf 6778331173) (lf 1035944469373550646) (lf 6778331173) (lf 6778331173)) (node (lf 118760746287240) (lf 138001058627616) (lf 118760746287240) (lf 118760746287240)) (node (lf 16645021926) (lf 999890386136907788) (lf 16645021926) (lf 16645021926))) (node (node (lf 1155085) (lf 85769020833820) (lf 1155085) (lf 1155085)) (node (lf 97318390243469) (lf 981890277923536960) (lf 97318390243469) (lf 97318390243469)) (node (lf 9003002017000365523092) (lf 134702926594110) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3293463) (lf 7010483406417541988374) (lf 3293463) (lf 3293463))) (node (node (lf 5704491029) (lf 105557411676200) (lf 5704491029) (lf 5704491029)) (node (lf 1126003273486450858) (lf 1117018059967332438) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 53332287299617) (lf 666607518621007880) (lf 53332287299617) (lf 53332287299617)) (node (lf 85771235541020) (lf 87967910199328) (lf 85771235541020) (lf 85771235541020))) (node (node (lf 121506840682637) (lf 8412580083304722071596) (lf 121506840682637) (lf 121506840682637)) (node (lf 6778560579) (lf 134699570298892) (lf 6778560579) (lf 6778560579)) (node (lf 61030076801099) (lf 7969885227341442498568) (lf 61030076801099) (lf 61030076801099)) (node (lf 1116987274916986924) (lf 7010555475006696325162) (lf 1116987274916986924) (lf 1116987274916986924)))) (node (node (node (lf 1335443) (lf 125353386082390) (lf 1335443) (lf 1335443)) (node (lf 56628540153895) (lf 1117015860944044086) (lf 56628540153895) (lf 56628540153895)) (node (lf 5033730061) (lf 1130500274499485732) (lf 5033730061) (lf 5033730061)) (node (lf 2007261) (lf 909804097522712588) (lf 2007261) (lf 2007261))) (node (node (lf 647179) (lf 85769020948508) (lf 647179) (lf 647179)) (node (lf 7449468971) (lf 9150620994035402981440) (lf 7449468971) (lf 7449468971)) (node (lf 66526426882121) (lf 1130522266477199422) (lf 66526426882121) (lf 66526426882121)) (node (lf 3227943) (lf 999917874599100438) (lf 3227943) (lf 3227943))) (node (node (lf 86871553228934) (lf 954868679756480552) (lf 86871553228934) (lf 86871553228934)) (node (lf 4362592287) (lf 9150621013826612281444) (lf 4362592287) (lf 4362592287)) (node (lf 6778806307) (lf 828752500516749320) (lf 6778806307) (lf 6778806307)) (node (lf 1035913683047514123) (lf 828759099465662500) (lf 1035913683047514123) (lf 1035913683047514123))) (node (node (lf 10805829783) (lf 9150539918246993887276) (lf 10805829783) (lf 10805829783)) (node (lf 8412670170696942895236) (lf 1103489670777962516) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449927759) (lf 6272559594774731063308) (lf 7449927759) (lf 7449927759)) (node (lf 136347495350283) (lf 104465953325118) (lf 136347495350283) (lf 136347495350283)))) (node (node (node (lf 13221568645) (lf 1117012562409111563) (lf 13221568645) (lf 13221568645)) (node (lf 57727649128485) (lf 900822185827434554) (lf 57727649128485) (lf 57727649128485)) (node (lf 14966972615) (lf 1103512761596231716) (lf 14966972615) (lf 14966972615)) (node (lf 3252619) (lf 6051252713483388846100) (lf 3252619) (lf 3252619))) (node (node (lf 1140957193) (lf 8486457122796149047324) (lf 1140957193) (lf 1140957193)) (node (lf 1466419) (lf 8486511190180933402696) (lf 1466419) (lf 1466419)) (node (lf 1117015867454554312) (lf 138001997692998) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3244351) (lf 101166210138138) (lf 3244351) (lf 3244351))) (node (node (lf 14564139157) (lf 1035944469373550632) (lf 14564139157) (lf 14564139157)) (node (lf 4362584096) (lf 1130507969201946632) (lf 4362584096) (lf 4362584096)) (node (lf 1099008066820014244) (lf 8781397851398063046664) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 116557561364520) (lf 999910178957115428) (lf 116557561364520) (lf 116557561364520))) (node (node (lf 123705863954589) (lf 1035922479409578028) (lf 123705863954589) (lf 123705863954589)) (node (lf 1035941177349128326) (lf 1130512368188047382) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 64877763379250) (lf 738667307118837772) (lf 64877763379250) (lf 64877763379250)) (node (lf 102261695397895) (lf 118759604551760) (lf 102261695397895) (lf 102261695397895)))) (node (node (node (lf 1122313) (lf 126453166194790) (lf 1122313) (lf 1122313)) (node (lf 1417261) (lf 9150611983537613340730) (lf 1417261) (lf 1417261)) (node (lf 14698569923) (lf 1130507971483648042) (lf 14698569923) (lf 14698569923)) (node (lf 3293453) (lf 891813891221798932) (lf 3293453) (lf 3293453))) (node (node (lf 792721505079361672) (lf 9150611967044938924060) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 65425170161687) (lf 1008922871877861460) (lf 65425170161687) (lf 65425170161687)) (node (lf 15101305051) (lf 16846143592) (lf 15101305051) (lf 15101305051)) (node (lf 3277145) (lf 6272631663363885400096) (lf 3277145) (lf 3277145))) (node (node (lf 85231410240267290920763402) (lf 1117018059967332392) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1597507) (lf 1130484879725854732) (lf 1597507) (lf 1597507)) (node (lf 1071983720075411622) (lf 101164197412872) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 94567328563244) (lf 101166210482214) (lf 94567328563244) (lf 94567328563244))) (node (node (lf 3422904355) (lf 1008911876090232886) (lf 3422904355) (lf 3422904355)) (node (lf 48933166948361) (lf 16845832218) (lf 48933166948361) (lf 48933166948361)) (node (lf 9224480056518695862450) (lf 7010483400919983849484) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 1116998269764829248) (lf 891820483728162884) (lf 1116998269764829248) (lf 1116998269764829248))))) (node (node (node (node (lf 1106053) (lf 1026937272601968724) (lf 14899019856) (lf 1106053)) (node (lf 88255274378863047984037892) (lf 125351037157430) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6107521091) (lf 1130512368859136032) (lf 6107521091) (lf 6107521091)) (node (lf 8121139288) (lf 765688907835981836) (lf 8121139288) (lf 8121139288))) (node (node (lf 3020005381) (lf 8412490002516081475612) (lf 3020005381) (lf 3020005381)) (node (lf 6936768500368374268044) (lf 1116998268757917760) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 48934106488855) (lf 138001998348358) (lf 48934106488855) (lf 48934106488855)) (node (lf 3244315) (lf 999890386807996438) (lf 3244315) (lf 3244315))) (node (node (lf 14295408787) (lf 119852807667752) (lf 14295408787) (lf 14295408787)) (node (lf 12685107357) (lf 1008926170412744794) (lf 12685107357) (lf 12685107357)) (node (lf 123710025212121) (lf 999881589775319048) (lf 123710025212121) (lf 123710025212121)) (node (lf 864776899690758172) (lf 828753601907441700) (lf 864776899690758172) (lf 864776899690758172))) (node (node (lf 990879889489035404) (lf 900814489246040108) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 6778691653) (lf 137998105378828) (lf 6778691653) (lf 6778691653)) (node (lf 60480320979018) (lf 999910177078067208) (lf 60480320979018) (lf 60480320979018)) (node (lf 109960223064118) (lf 101166478917674) (lf 109960223064118) (lf 109960223064118)))) (node (node (node (lf 1089541) (lf 7114244107) (lf 1089541) (lf 1089541)) (node (lf 88859811120685952419553286) (lf 126450951569462) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 4966613004) (lf 1103489671851704356) (lf 4966613004) (lf 4966613004)) (node (lf 1810621) (lf 675621309711040532) (lf 1810621) (lf 1810621))) (node (node (lf 81605370723245044590002182) (lf 9150422815860589019164) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1450033) (lf 8412670170690432434248) (lf 1450033) (lf 1450033)) (node (lf 66526963769417) (lf 1130534361105285182) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162411) (lf 747685501624123418) (lf 3162411) (lf 3162411))) (node (node (lf 14563860629) (lf 1035933474257109032) (lf 14563860629) (lf 14563860629)) (node (lf 4228341807) (lf 1103463281693196296) (lf 4228341807) (lf 4228341807)) (node (lf 15369789603) (lf 738665111048454152) (lf 15369789603) (lf 15369789603)) (node (lf 1116978477548142603) (lf 792723701350400036) (lf 1116978477548142603) (lf 1116978477548142603))) (node (node (lf 14966579351) (lf 1035922479141011500) (lf 14966579351) (lf 14966579351)) (node (lf 47833655337027) (lf 138003608666132) (lf 47833655337027) (lf 47833655337027)) (node (lf 16040960177) (lf 7231790286609372577804) (lf 16040960177) (lf 16040960177)) (node (lf 900822189384204346) (lf 891820490707484740) (lf 900822189384204346) (lf 900822189384204346)))) (node (node (node (lf 11074183301) (lf 123154631311456) (lf 11074183301) (lf 11074183301)) (node (lf 32438613270563) (lf 9150485882748046737466) (lf 32438613270563) (lf 32438613270563)) (node (lf 6510223433) (lf 134702523793446) (lf 6510223433) (lf 6510223433)) (node (lf 3318163) (lf 7010483405318030360596) (lf 3318163) (lf 3318163))) (node (node (lf 2214731785) (lf 1008892084881113116) (lf 2214731785) (lf 2214731785)) (node (lf 417811) (lf 981901273039814740) (lf 417811) (lf 417811)) (node (lf 6107578394) (lf 138003609108554) (lf 6107578394) (lf 6107578394)) (node (lf 3211591) (lf 101166478606362) (lf 3211591) (lf 3211591))) (node (node (lf 14564139145) (lf 123151745466408) (lf 14564139145) (lf 14564139145)) (node (lf 106115691421857) (lf 1130512367248523272) (lf 106115691421857) (lf 106115691421857)) (node (lf 61029942616103) (lf 7453250292487068925960) (lf 61029942616103) (lf 61029942616103)) (node (lf 123154362794024) (lf 122056797388836) (lf 123154362794024) (lf 123154362794024))) (node (node (lf 12953329821) (lf 900822184887795766) (lf 12953329821) (lf 12953329821)) (node (lf 57729259987013) (lf 138003608682518) (lf 57729259987013) (lf 57729259987013)) (node (lf 2007251) (lf 101164465209356) (lf 2007251) (lf 2007251)) (node (lf 1116994970222805003) (lf 118759604682840) (lf 1116994970222805003) (lf 1116994970222805003)))) (node (node (node (lf 9740205152083120300038) (lf 136348770959466) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 26941055082509) (lf 900825484362317888) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933972254741) (lf 138000118448170) (lf 48933972254741) (lf 48933972254741)) (node (lf 3244303) (lf 882786896194338836) (lf 3244303) (lf 3244303))) (node (node (lf 1812127763) (lf 94561624227880) (lf 1812127763) (lf 1812127763)) (node (lf 16644571321) (lf 9150611997831264501844) (lf 16644571321) (lf 16644571321)) (node (lf 15101304989) (lf 5903588682303826657288) (lf 15101304989) (lf 15101304989)) (node (lf 3285391) (lf 7305658338692754096160) (lf 3285391) (lf 3285391))) (node (node (lf 1286173) (lf 954857684640120876) (lf 1286173) (lf 1286173)) (node (lf 5033746499) (lf 1103469879031496716) (lf 5033746499) (lf 5033746499)) (node (lf 66527500755045) (lf 855758701360300040) (lf 66527500755045) (lf 66527500755045)) (node (lf 900814492534374444) (lf 1071957877524906022) (lf 900814492534374444) (lf 900814492534374444))) (node (node (lf 12013838499) (lf 1116998268757737526) (lf 12013838499) (lf 12013838499)) (node (lf 57729796874249) (lf 138002265882650) (lf 57729796874249) (lf 57729796874249)) (node (lf 2023543) (lf 720652911562194956) (lf 2023543) (lf 2023543)) (node (lf 109960223178824) (lf 122058944675908) (lf 109960223178824) (lf 109960223178824)))))) (node (node (node (node (node (lf 90117) (lf 1026930675532202056) (lf 8781560015069509140550) (lf 90117)) (node (lf 15235113123) (lf 1035937872303685686) (lf 15235113123) (lf 15235113123)) (node (lf 110514274869385) (lf 138004682096666) (lf 110514274869385) (lf 110514274869385)) (node (lf 974951) (lf 7010501415318493364236) (lf 974951) (lf 974951))) (node (node (lf 106507) (lf 900805692213231644) (lf 106507) (lf 106507)) (node (lf 26391299260428) (lf 9150485886046581620800) (lf 26391299260428) (lf 26391299260428)) (node (lf 119311307530437) (lf 1130507971886301232) (lf 119311307530437) (lf 119311307530437)) (node (lf 3195157) (lf 909808493958610964) (lf 3195157) (lf 3195157))) (node (node (lf 14161207443) (lf 981879282806915112) (lf 14161207443) (lf 14161207443)) (node (lf 34088820228122) (lf 1117012562409111638) (lf 34088820228122) (lf 34088820228122)) (node (lf 123160269373646) (lf 630578721601978376) (lf 123160269373646) (lf 123160269373646)) (node (lf 85771235328007) (lf 101165807829024) (lf 85771235328007) (lf 85771235328007))) (node (node (lf 17594132414484) (lf 94565113970732) (lf 17594132414484) (lf 17594132414484)) (node (lf 13624729795) (lf 1130500272888872972) (lf 13624729795) (lf 13624729795)) (node (lf 57731273269289) (lf 7305793433487435923464) (lf 57731273269289) (lf 57731273269289)) (node (lf 1026915279751708683) (lf 891803992664358950) (lf 1026915279751708683) (lf 1026915279751708683)))) (node (node (node (lf 1138823) (lf 1117009263874179083) (lf 1138823) (lf 1138823)) (node (lf 1026915284114751620) (lf 1026940568519524406) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99740291233317385788735498) (lf 138003608764448) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136905573990584) (lf 855785093665898508) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 702640716170477700) (lf 864776894657511452) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 8707709976289488437388) (lf 9150566950839874437184) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 531472590289027094) (lf 16443490488) (lf 531472590289027094) (lf 531472590289027094)) (node (lf 3244321) (lf 122058139942934) (lf 3244321) (lf 3244321))) (node (node (lf 117108525670533) (lf 136347495350312) (lf 117108525670533) (lf 117108525670533)) (node (lf 1564735) (lf 1035947768177016922) (lf 1564735) (lf 1564735)) (node (lf 1013431976714764448) (lf 891787497707880456) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 85767678558219) (lf 8781397866791225835556) (lf 85767678558219) (lf 85767678558219))) (node (node (lf 1302559) (lf 9150485875051465343020) (lf 1302559) (lf 1302559)) (node (lf 125908377215173) (lf 1103469879568367636) (lf 125908377215173) (lf 125908377215173)) (node (lf 1941677) (lf 972852293282758664) (lf 1941677) (lf 1941677)) (node (lf 123154362794038) (lf 882806693846089776) (lf 123154362794038) (lf 123154362794038)))) (node (node (node (lf 1409392645) (lf 1008926172627337306) (lf 1409392645) (lf 1409392645)) (node (lf 26940786663461) (lf 8043645209526441345082) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449747535) (lf 134701180911652) (lf 7449747535) (lf 7449747535)) (node (lf 966718) (lf 855765297221812244) (lf 966718) (lf 966718))) (node (node (lf 1302667) (lf 900805693153017884) (lf 1302667) (lf 1302667)) (node (lf 11215841098488869093392) (lf 1035937872303800392) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 136903762026697) (lf 1103500669115629636) (lf 136903762026697) (lf 136903762026697)) (node (lf 3326251) (lf 891800691847462938) (lf 3326251) (lf 3326251))) (node (node (lf 14563860617) (lf 1026930672914726952) (lf 14563860617) (lf 14563860617)) (node (lf 12886466746) (lf 1130491476527284232) (lf 12886466746) (lf 12886466746)) (node (lf 55531914428452) (lf 828753600028393480) (lf 55531914428452) (lf 55531914428452)) (node (lf 9328574504) (lf 101166076461092) (lf 9328574504) (lf 9328574504))) (node (node (lf 53328528777233) (lf 9150566939844758159404) (lf 53328528777233) (lf 53328528777233)) (node (lf 98531217785703672605851654) (lf 1130493676490096662) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1933488) (lf 999880490532110348) (lf 1933488) (lf 1933488)) (node (lf 981886982677020730) (lf 108863999836230) (lf 981886982677020730) (lf 981886982677020730)))) (node (node (node (lf 188423) (lf 1035953267949748324) (lf 188423) (lf 188423)) (node (lf 90068884532267569981440010) (lf 1116994970223034426) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6107603027) (lf 137999850012710) (lf 6107603027) (lf 6107603027)) (node (lf 3260681) (lf 7969714097152671875092) (lf 3260681) (lf 3260681))) (node (node (lf 5436219409) (lf 8412697168098940895260) (lf 5436219409) (lf 5436219409)) (node (lf 102266595197074) (lf 1117009263874195540) (lf 102266595197074) (lf 102266595197074)) (node (lf 121510733439179) (lf 16846143568) (lf 121510733439179) (lf 121510733439179)) (node (lf 3195211) (lf 93463857414170) (lf 3195211) (lf 3195211))) (node (node (lf 972878685320429704) (lf 1026940568519524392) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 106115557171361) (lf 1103500665089097736) (lf 106115557171361) (lf 106115557171361)) (node (lf 131407143526567) (lf 792708308187611144) (lf 131407143526567) (lf 131407143526567)) (node (lf 125353654517800) (lf 828759099599880230) (lf 125353654517800) (lf 125353654517800))) (node (node (lf 15100813457) (lf 1035930175722176566) (lf 15100813457) (lf 15100813457)) (node (lf 57730333745223) (lf 137999446966298) (lf 57730333745223) (lf 57730333745223)) (node (lf 2023603) (lf 76971182866444) (lf 2023603) (lf 2023603)) (node (lf 954868683447631936) (lf 999907981678657598) (lf 954868683447631936) (lf 954868683447631936))))) (node (node (node (node (lf 155659) (lf 116557292945492) (lf 999917877820325958) (lf 155659)) (node (lf 6778298403) (lf 981901273039798326) (lf 6778298403) (lf 6778298403)) (node (lf 972888033719779464) (lf 1130496975696117792) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7986798647) (lf 6272640659568023879692) (lf 7986798647) (lf 7986798647))) (node (node (lf 1155211) (lf 1008892084880736284) (lf 1155211) (lf 1155211)) (node (lf 95119232770189) (lf 8412670166292385923136) (lf 95119232770189) (lf 95119232770189)) (node (lf 9003002018649834406084) (lf 138003608895536) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3211543) (lf 101165136298006) (lf 3211543) (lf 3211543))) (node (node (lf 46731190509587) (lf 94565113888808) (lf 46731190509587) (lf 46731190509587)) (node (lf 9224227824150620029098) (lf 1117015860944044118) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123160269275294) (lf 7305577260705321746440) (lf 123160269275294) (lf 123160269275294)) (node (lf 85771235426332) (lf 882793494874718240) (lf 85771235426332) (lf 85771235426332))) (node (node (lf 88521223348365) (lf 7379562415175108132908) (lf 88521223348365) (lf 88521223348365)) (node (lf 15235375299) (lf 1130512367516958732) (lf 15235375299) (lf 15235375299)) (node (lf 66527500509225) (lf 882780300735184904) (lf 66527500509225) (lf 66527500509225)) (node (lf 94565113888779) (lf 999917875672842278) (lf 94565113888779) (lf 94565113888779)))) (node (node (node (lf 1204363) (lf 123154362794070) (lf 1204363) (lf 1204363)) (node (lf 1368103) (lf 1026943867054456886) (lf 1368103) (lf 1368103)) (node (lf 981897982089117834) (lf 1130494776941264932) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2056413) (lf 101164465848332) (lf 2056413) (lf 2056413))) (node (node (lf 139275) (lf 981870486713974812) (lf 139275) (lf 139275)) (node (lf 7449485359) (lf 8486529200181396406336) (lf 7449485359) (lf 7449485359)) (node (lf 66526426882133) (lf 1130512370872401982) (lf 66526426882133) (lf 66526426882133)) (node (lf 3309861) (lf 999907978994302998) (lf 3309861) (lf 3309861))) (node (node (lf 10256632915856606773254) (lf 102261695397928) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 35738356211759) (lf 9150612004428334268512) (lf 35738356211759) (lf 35738356211759)) (node (lf 1859683) (lf 6125057697579801018376) (lf 1859683) (lf 1859683)) (node (lf 1008892084880637963) (lf 7453250307880231714852) (lf 1008892084880637963) (lf 1008892084880637963))) (node (node (lf 2080595991) (lf 8412670155297269645356) (lf 2080595991) (lf 2080595991)) (node (lf 1026937276696404162) (lf 1130496974890811412) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 61030076833871) (lf 5903624713299868942348) (lf 61030076833871) (lf 61030076833871)) (node (lf 7113981963) (lf 96764003221552) (lf 7113981963) (lf 7113981963)))) (node (node (node (lf 9463472261) (lf 1035947770391609434) (lf 9463472261) (lf 9463472261)) (node (lf 57727649128487) (lf 864793390150582330) (lf 57727649128487) (lf 57727649128487)) (node (lf 13893198023) (lf 138003608797220) (lf 13893198023) (lf 13893198023)) (node (lf 3187075) (lf 81369229377556) (lf 3187075) (lf 3187075))) (node (node (lf 1695903) (lf 954848888681562140) (lf 1695903) (lf 1695903)) (node (lf 11879686289) (lf 8412697192288196706376) (lf 11879686289) (lf 11879686289)) (node (lf 15101272265) (lf 134703462613062) (lf 15101272265) (lf 15101272265)) (node (lf 3260721) (lf 792723697592205338) (lf 3260721) (lf 3260721))) (node (node (lf 14563942549) (lf 981901273039798312) (lf 14563942549) (lf 14563942549)) (node (lf 1581121) (lf 1130500272620437512) (lf 1581121) (lf 1581121)) (node (lf 1099008066820260004) (lf 747672310303211528) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 105562444922920) (lf 882795693897973796) (lf 105562444922920) (lf 105562444922920))) (node (node (lf 87046201075363972919820304) (lf 8486529189186280128556) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 8486430125394151096454) (lf 134702523662358) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 811091) (lf 6051207673089068548108) (lf 811091) (lf 811091)) (node (lf 1026922978950807610) (lf 1071965575314260038) (lf 1026922978950807610) (lf 1026922978950807610)))) (node (node (node (lf 1237127) (lf 1117018059967332363) (lf 1237127) (lf 1237127)) (node (lf 102266125508746) (lf 8412724206189379584058) (lf 102266125508746) (lf 102266125508746)) (node (lf 14698586323) (lf 1130500274902138922) (lf 14698586323) (lf 14698586323)) (node (lf 3195149) (lf 7010528441314304147476) (lf 3195149) (lf 3195149))) (node (node (lf 10805715081) (lf 9150593952646429409308) (lf 10805715081) (lf 10805715081)) (node (lf 294932) (lf 9150566961834990714964) (lf 294932) (lf 294932)) (node (lf 1126021967399051466) (lf 134705074339928) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3342673) (lf 107759119400986) (lf 3342673) (lf 3342673))) (node (node (lf 50031738724379) (lf 1117015860944044072) (lf 50031738724379) (lf 50031738724379)) (node (lf 869299194305118368) (lf 134699302060040) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 135805189808295) (lf 101164197216264) (lf 135805189808295) (lf 135805189808295)) (node (lf 136347495235595) (lf 882806693175001126) (lf 136347495235595) (lf 136347495235595))) (node (node (lf 2617548835) (lf 954868679756480566) (lf 2617548835) (lf 2617548835)) (node (lf 57729796874309) (lf 138000118136858) (lf 57729796874309) (lf 57729796874309)) (node (lf 1859795) (lf 6125039685380314759180) (lf 1859795) (lf 1859795)) (node (lf 1026926277485690944) (lf 104460584615998) (lf 1026926277485690944) (lf 1026926277485690944))))) (node (node (node (node (lf 548883) (lf 981901276328181844) (lf 122059347525706) (lf 548883)) (node (lf 6778363941) (lf 116555346772022) (lf 6778363941) (lf 6778363941)) (node (lf 1663051) (lf 1130507970812559392) (lf 1663051) (lf 1663051)) (node (lf 2039929) (lf 828755799320117260) (lf 2039929) (lf 2039929))) (node (node (lf 24740957921293) (lf 1116978477548240924) (lf 24740957921293) (lf 24740957921293)) (node (lf 103915728511117) (lf 1026926274868330560) (lf 103915728511117) (lf 103915728511117)) (node (lf 9003002018649834291348) (lf 138001461477438) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3326231) (lf 7305631311597431685142) (lf 3326231) (lf 3326231))) (node (node (lf 5704425477) (lf 109955995058216) (lf 5704425477) (lf 5704425477)) (node (lf 1126004372998078634) (lf 1117019159478976598) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6510280784) (lf 7305586267904576503816) (lf 6510280784) (lf 6510280784)) (node (lf 837755296490422283) (lf 122056528953376) (lf 837755296490422283) (lf 837755296490422283))) (node (node (lf 103914386137229) (lf 864785693569187884) (lf 103914386137229) (lf 103914386137229)) (node (lf 5704851525) (lf 137998105182220) (lf 5704851525) (lf 5704851525)) (node (lf 61030076801067) (lf 999907978054778888) (lf 61030076801067) (lf 61030076801067)) (node (lf 102258474139659) (lf 7453277332776530870314) (lf 102258474139659) (lf 102258474139659)))) (node (node (node (lf 1597587) (lf 125353654517846) (lf 1597587) (lf 1597587)) (node (lf 88858040197222780681601030) (lf 1035953265466703926) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5436383245) (lf 134702523777060) (lf 5436383245) (lf 5436383245)) (node (lf 2007229) (lf 122055186579468) (lf 2007229) (lf 2007229))) (node (node (lf 385055) (lf 1116978477548355612) (lf 385055) (lf 385055)) (node (lf 4228243495) (lf 1116998268758081600) (lf 4228243495) (lf 4228243495)) (node (lf 53332287332425) (lf 138003609010238) (lf 53332287332425) (lf 53332287332425)) (node (lf 3260711) (lf 972859989864153110) (lf 3260711) (lf 3260711))) (node (node (lf 10805764245) (lf 105558888153128) (lf 10805764245) (lf 10805764245)) (node (lf 34638576148527) (lf 1117018059967381604) (lf 34638576148527) (lf 34638576148527)) (node (lf 7181492323) (lf 7010501413119470108680) (lf 7181492323) (lf 7181492323)) (node (lf 1035913685531148316) (lf 7010555471708161441828) (lf 1035913685531148316) (lf 1035913685531148316))) (node (node (lf 12819112095) (lf 981879282807259180) (lf 12819112095) (lf 12819112095)) (node (lf 1026937276495052932) (lf 1130512368053829652) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13503516619794991923246) (lf 6493920523659648335884) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 136348770959414) (lf 122058542874686) (lf 136348770959414) (lf 136348770959414)))) (node (node (node (lf 10000375941) (lf 1117012563684425818) (lf 10000375941) (lf 10000375941)) (node (lf 57727112224777) (lf 8265042167208377647162) (lf 57727112224777) (lf 57727112224777)) (node (lf 16040714439) (lf 1130534359360454692) (lf 16040714439) (lf 16040714439)) (node (lf 3260675) (lf 6125039689778361270292) (lf 3260675) (lf 3260675))) (node (node (lf 2214731789) (lf 954848890023739420) (lf 2214731789) (lf 2214731789)) (node (lf 450611) (lf 9150593976835685220424) (lf 450611) (lf 450611)) (node (lf 1794139) (lf 1130534361642156102) (lf 1794139) (lf 1794139)) (node (lf 3277119) (lf 909818389160312858) (lf 3277119) (lf 3277119))) (node (node (lf 12416458889) (lf 116555346772008) (lf 12416458889) (lf 12416458889)) (node (lf 4362469408) (lf 1103489669972656136) (lf 4362469408) (lf 4362469408)) (node (lf 1892455) (lf 7010528434717234380808) (lf 1892455) (lf 1892455)) (node (lf 9060401192) (lf 122056797192228) (lf 9060401192) (lf 9060401192))) (node (node (lf 12953329823) (lf 9150620983040286703660) (lf 12953329823) (lf 12953329823)) (node (lf 1646665) (lf 1130514567211335702) (lf 1646665) (lf 1646665)) (node (lf 2023669) (lf 747674506507796492) (lf 2023669) (lf 2023669)) (node (lf 102263641948218) (lf 14899675216) (lf 102263641948218) (lf 102263641948218)))) (node (node (node (lf 9740061023700435124228) (lf 1117019159478976523) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 26941055131685) (lf 9150620990736868098106) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698569875) (lf 1130511270018580522) (lf 14698569875) (lf 14698569875)) (node (lf 3326221) (lf 101165002522644) (lf 3326221) (lf 3326221))) (node (node (lf 1204243) (lf 1035913683316555804) (lf 1204243) (lf 1204243)) (node (lf 531458844581576742) (lf 9150593983432754987092) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 14832853205) (lf 138004683014254) (lf 14832853205) (lf 14832853205)) (node (lf 3318163) (lf 7305649331493499338784) (lf 3318163) (lf 3318163))) (node (node (lf 85232590831888008332066826) (lf 1117019159478976552) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4765294659) (lf 1130485979237498892) (lf 4765294659) (lf 4765294659)) (node (lf 1108012517094375590) (lf 7231979435594699227144) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 837764092583575559) (lf 972878685722574886) (lf 837764092583575559) (lf 837764092583575559))) (node (node (lf 6644129827) (lf 1026926274868150326) (lf 6644129827) (lf 6644129827)) (node (lf 57729259970569) (lf 138001460477978) (lf 57729259970569) (lf 57729259970569)) (node (lf 2040053) (lf 7231844329804901122060) (lf 2040053) (lf 2040053)) (node (lf 1116998268757737483) (lf 7969885260326791331908) (lf 1116998268757737483) (lf 1116998268757737483))))) (node (node (node (node (lf 1138821) (lf 1035944469373550603) (lf 122060287049816) (lf 1138821)) (node (lf 125905692565667) (lf 126450683002934) (lf 125905692565667) (lf 125905692565667)) (node (lf 7181262915) (lf 1130514567882424352) (lf 7181262915) (lf 7181262915)) (node (lf 136905775325369) (lf 7969759128750899150860) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3020136461) (lf 8486276978811053899804) (lf 3020136461) (lf 3020136461)) (node (lf 8707709976289488486564) (lf 8265123235300205346880) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 47834326425623) (lf 134703731900490) (lf 47834326425623) (lf 47834326425623)) (node (lf 3277083) (lf 828755799991205910) (lf 3277083) (lf 3277083))) (node (node (lf 117108525670547) (lf 123151745204264) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953559213) (lf 9150593986731289870426) (lf 12953559213) (lf 12953559213)) (node (lf 123710025212065) (lf 675614717875765256) (lf 123710025212065) (lf 123710025212065)) (node (lf 900805692213133323) (lf 7010510435711887654948) (lf 900805692213133323) (lf 900805692213133323))) (node (node (lf 990895282853224596) (lf 8043681230626878980140) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 6778560517) (lf 1130534357749841932) (lf 6778560517) (lf 6778560517)) (node (lf 60480320978986) (lf 972852292208951304) (lf 60480320978986) (lf 60480320978986)) (node (lf 116557561364534) (lf 101166479114282) (lf 116557561364534) (lf 116557561364534)))) (node (node (node (lf 872488965) (lf 9329000534) (lf 872488965) (lf 872488965)) (node (lf 88859811120685952352403462) (lf 1117019159478976566) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5369266188) (lf 1103490771363348516) (lf 5369266188) (lf 5369266188)) (node (lf 1126034063100707004) (lf 738671705165348884) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 1187979) (lf 8412580074508629049372) (lf 1187979) (lf 1187979)) (node (lf 35737416622121) (lf 8486457146985404858440) (lf 35737416622121) (lf 35737416622121)) (node (lf 12691792317210438565960) (lf 1103490773510832196) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3195179) (lf 765699900402040858) (lf 3195179) (lf 3195179))) (node (node (lf 10805764233) (lf 1116998268757737512) (lf 10805764233) (lf 10805764233)) (node (lf 4228341791) (lf 1103464381204840456) (lf 4228341791) (lf 4228341791)) (node (lf 1876069) (lf 999889286356828168) (lf 1876069) (lf 1876069)) (node (lf 1116978478823964700) (lf 882806693040783396) (lf 1116978478823964700) (lf 1116978478823964700))) (node (node (lf 14966841503) (lf 94565114232876) (lf 14966841503) (lf 14966841503)) (node (lf 56629748359235) (lf 1130534358286712852) (lf 56629748359235) (lf 56629748359235)) (node (lf 1949932) (lf 7305577262904345001996) (lf 1949932) (lf 1949932)) (node (lf 954865384912748602) (lf 909834889216999492) (lf 954865384912748602) (lf 954865384912748602)))) (node (node (node (lf 13221666949) (lf 1117015861950873696) (lf 13221666949) (lf 13221666949)) (node (lf 58827831877675) (lf 954865382698156090) (lf 58827831877675) (lf 58827831877675)) (node (lf 6510223377) (lf 138001058676774) (lf 6510223377) (lf 6510223377)) (node (lf 3350935) (lf 7231844334202947633172) (lf 3350935) (lf 3350935))) (node (node (lf 3288473609) (lf 1026906483659030556) (lf 3288473609) (lf 3288473609)) (node (lf 3959873587) (lf 1008922871206690900) (lf 3959873587) (lf 3959873587)) (node (lf 6107512858) (lf 138002266128458) (lf 6107512858) (lf 6107512858)) (node (lf 3227975) (lf 855777391849848858) (lf 3227975) (lf 3227975))) (node (node (lf 828750302433935496) (lf 125351037157416) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 106115691389105) (lf 1103492968507588616) (lf 106115691389105) (lf 106115691389105)) (node (lf 57731273252903) (lf 999892584891760648) (lf 57731273252903) (lf 57731273252903)) (node (lf 123151745089547) (lf 828755801064947750) (lf 123151745089547) (lf 123151745089547))) (node (node (lf 15100813469) (lf 102260353220662) (lf 15100813469) (lf 15100813469)) (node (lf 40136939708425) (lf 134700241584150) (lf 40136939708425) (lf 40136939708425)) (node (lf 2007219) (lf 855760899175301132) (lf 2007219) (lf 2007219)) (node (lf 1116994971498381370) (lf 14899675240) (lf 1116994971498381370) (lf 1116994971498381370)))) (node (node (node (lf 9731907717) (lf 774704900767809564) (lf 9731907717) (lf 9731907717)) (node (lf 216197523944275980) (lf 8043681241621995257920) (lf 216197523944275980) (lf 216197523944275980)) (node (lf 48384216547396) (lf 1130522265135022122) (lf 48384216547396) (lf 48384216547396)) (node (lf 3260687) (lf 7969876226739257507860) (lf 3260687) (lf 3260687))) (node (node (lf 10134659219) (lf 864785690750451752) (lf 10134659219) (lf 10134659219)) (node (lf 1531963) (lf 9150621005030519259220) (lf 1531963) (lf 1531963)) (node (lf 14832803997) (lf 6272523563778688778248) (lf 14832803997) (lf 14832803997)) (node (lf 3309935) (lf 7305703374689027883040) (lf 3309935) (lf 3309935))) (node (node (lf 18143888236565) (lf 94563771793452) (lf 18143888236565) (lf 18143888236565)) (node (lf 13356277955) (lf 1130491476795719692) (lf 13356277955) (lf 13356277955)) (node (lf 57731273498697) (lf 7969849198544423469064) (lf 57731273498697) (lf 57731273498697)) (node (lf 954857688331354156) (lf 999903582021468198) (lf 954857688331354156) (lf 954857688331354156))) (node (node (lf 15235063971) (lf 954873077803057206) (lf 15235063971) (lf 15235063971)) (node (lf 57730333745161) (lf 16442327066) (lf 57730333745161) (lf 57730333745161)) (node (lf 991351) (lf 7969714092754625363980) (lf 991351) (lf 991351)) (node (lf 981894675969933323) (lf 107759119499332) (lf 981894675969933323) (lf 981894675969933323)))))) (node (node (node (node (node (lf 155653) (lf 1035937874518523976) (lf 972886377069412422) (lf 155653)) (node (lf 1351717) (lf 109958276907062) (lf 1351717) (lf 1351717)) (node (lf 119310502125705) (lf 1103472079396962336) (lf 119310502125705) (lf 119310502125705)) (node (lf 974935) (lf 7453223273088327909388) (lf 974935) (lf 974935))) (node (node (lf 221195) (lf 954848888546983964) (lf 221195) (lf 221195)) (node (lf 97318390292645) (lf 954868679890862144) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510599237829) (lf 1130512369932877872) (lf 121510599237829) (lf 121510599237829)) (node (lf 3227925) (lf 81370840432660) (lf 3227925) (lf 3227925))) (node (node (lf 945853788350218387) (lf 1008900880973791272) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 32438948806682) (lf 1026943867054456918) (lf 32438948806682) (lf 32438948806682)) (node (lf 1008928926708908190) (lf 666607513386516488) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 9328574471) (lf 101165808025632) (lf 9328574471) (lf 9328574471))) (node (node (lf 17594132414476) (lf 1116987273641377836) (lf 17594132414476) (lf 17594132414476)) (node (lf 14161600707) (lf 134702523580428) (lf 14161600707) (lf 14161600707)) (node (lf 66527500738633) (lf 882780299124572168) (lf 66527500738633) (lf 66527500738633)) (node (lf 1026915282369413164) (lf 909818391173873702) (lf 1026915282369413164) (lf 1026915282369413164)))) (node (node (node (lf 1204359) (lf 1117009265149542484) (lf 1204359) (lf 1204359)) (node (lf 125355399856260) (lf 1035947767908483126) (lf 125355399856260) (lf 125355399856260)) (node (lf 113263322349706) (lf 137999447556128) (lf 113263322349706) (lf 113263322349706)) (node (lf 2056411) (lf 882806691430170636) (lf 2056411) (lf 2056411))) (node (node (lf 774698310208405636) (lf 900805692213346332) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3288719403) (lf 8412724209487914467392) (lf 3288719403) (lf 3288719403)) (node (lf 1777753) (lf 16846143672) (lf 1777753) (lf 1777753)) (node (lf 3277089) (lf 101165136936982) (lf 3277089) (lf 3277089))) (node (node (lf 954848892909928580) (lf 864793387331960872) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 35738356244535) (lf 1117012562409242714) (lf 35738356244535) (lf 35738356244535)) (node (lf 123709958095008) (lf 909801896485797896) (lf 123709958095008) (lf 123709958095008)) (node (lf 85771235803164) (lf 6494019616045590200356) (lf 85771235803164) (lf 85771235803164))) (node (node (lf 2214846491) (lf 954857684774584364) (lf 2214846491) (lf 2214846491)) (node (lf 117111478853765) (lf 1130491477332590612) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676909) (lf 122054918340616) (lf 15906676909) (lf 15906676909)) (node (lf 123154631229494) (lf 101166881570864) (lf 123154631229494) (lf 123154631229494)))) (node (node (node (lf 2483134469) (lf 1026940568519524363) (lf 2483134469) (lf 2483134469)) (node (lf 22542605918217) (lf 8265006138411358617658) (lf 22542605918217) (lf 22542605918217)) (node (lf 5302214727) (lf 137999715794980) (lf 5302214727) (lf 5302214727)) (node (lf 901182) (lf 882786895388688404) (lf 901182) (lf 901182))) (node (node (lf 1695883) (lf 8412616103305648078876) (lf 1695883) (lf 1695883)) (node (lf 11215908654132681342992) (lf 109958277021768) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14564368585) (lf 138003609059396) (lf 14564368585) (lf 14564368585)) (node (lf 3178801) (lf 87966299193370) (lf 3178801) (lf 3178801))) (node (node (lf 14564139159) (lf 1035937872303685672) (lf 14564139159) (lf 14564139159)) (node (lf 105565935583390) (lf 1130493675550572552) (lf 105565935583390) (lf 105565935583390)) (node (lf 57181383196708) (lf 7010510420318724866056) (lf 57181383196708) (lf 57181383196708)) (node (lf 102258474024967) (lf 7305793448880598712356) (lf 102258474024967) (lf 102258474024967))) (node (node (lf 53330676293661) (lf 8412724198492798189612) (lf 53330676293661) (lf 53330676293661)) (node (lf 98531217821735768226848774) (lf 1130494776001740822) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 974947) (lf 666609717644263436) (lf 974947) (lf 974947)) (node (lf 1008908580441292858) (lf 972886383511928902) (lf 1008908580441292858) (lf 1008908580441292858)))) (node (node (node (lf 319495) (lf 125351439925259) (lf 319495) (lf 319495)) (node (lf 102815948431523) (lf 8486484160886587736122) (lf 102815948431523) (lf 102815948431523)) (node (lf 5704933443) (lf 138003608813606) (lf 5704933443) (lf 5704933443)) (node (lf 3293449) (lf 8781370836397368541204) (lf 3293449) (lf 3293449))) (node (node (lf 9731940489) (lf 9150566931048665137180) (lf 9731940489) (lf 9731940489)) (node (lf 409636) (lf 8265123246295321624660) (lf 409636) (lf 409636)) (node (lf 122610245066955) (lf 16442523728) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178833) (lf 104465953177626) (lf 3178833) (lf 3178833))) (node (node (lf 972878685320413320) (lf 1117012562409111592) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 106115557105825) (lf 1130522262853320712) (lf 106115557105825) (lf 106115557105825)) (node (lf 135805726941383) (lf 855785093397463048) (lf 135805726941383) (lf 135805726941383)) (node (lf 126452897726504) (lf 999895885439959078) (lf 126452897726504) (lf 126452897726504))) (node (node (lf 15101075617) (lf 102261695397942) (lf 15101075617) (lf 15101075617)) (node (lf 48933166964745) (lf 134701180551194) (lf 48933166964745) (lf 48933166964745)) (node (lf 2056419) (lf 972854491231764492) (lf 2056419) (lf 2056419)) (node (lf 105562176667712) (lf 891817186803892286) (lf 105562176667712) (lf 105562176667712))))) (node (node (node (node (lf 286731) (lf 116554004594699) (lf 972886378143219782) (lf 286731)) (node (lf 3020234789) (lf 1008922871206674486) (lf 3020234789) (lf 3020234789)) (node (lf 110514207752328) (lf 1130500274231050272) (lf 110514207752328) (lf 110514207752328)) (node (lf 7986667575) (lf 828753600296828940) (lf 7986667575) (lf 7986667575))) (node (node (lf 1400971) (lf 1026906483658653724) (lf 1400971) (lf 1400971)) (node (lf 130303739125901) (lf 954868681233039424) (lf 130303739125901) (lf 130303739125901)) (node (lf 9003002018649834406036) (lf 134701986414640) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3227927) (lf 855766396733440022) (lf 3227927) (lf 3227927))) (node (node (lf 1946329093) (lf 1116987273641295912) (lf 1946329093) (lf 1946329093)) (node (lf 1126004373065261234) (lf 1035953265466703958) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 122610177917086) (lf 666607517010395144) (lf 122610177917086) (lf 122610177917086)) (node (lf 774704900767711243) (lf 891800692518862880) (lf 774704900767711243) (lf 774704900767711243))) (node (node (lf 121506840682645) (lf 7822284272944942678060) (lf 121506840682645) (lf 121506840682645)) (node (lf 1613893) (lf 1103492968776024076) (lf 1613893) (lf 1613893)) (node (lf 13282128667113555558440) (lf 7453376393276635529224) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 94567328989228) (lf 122056931606566) (lf 94567328989228) (lf 94567328989228)))) (node (node (node (lf 1335435) (lf 123151745466379) (lf 1335435) (lf 1335435)) (node (lf 30239321546787) (lf 1035951066443415606) (lf 30239321546787) (lf 30239321546787)) (node (lf 5436432453) (lf 1103475378200330276) (lf 5436432453) (lf 5436432453)) (node (lf 2056381) (lf 882782499758440460) (lf 2056381) (lf 2056381))) (node (node (lf 253969) (lf 1026906483658768412) (lf 253969) (lf 253969)) (node (lf 3154468903) (lf 1026926275271098432) (lf 3154468903) (lf 3154468903)) (node (lf 53332287348809) (lf 1130514569895690302) (lf 53332287348809) (lf 53332287348809)) (node (lf 3162407) (lf 891795196571336726) (lf 3162407) (lf 3162407))) (node (node (lf 10256777031044682629126) (lf 1116994970222805032) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4362592311) (lf 9150621011627589025888) (lf 4362592311) (lf 4362592311)) (node (lf 6913040483) (lf 6272631650169745866760) (lf 6913040483) (lf 6913040483)) (node (lf 1008892087766876188) (lf 999892586770808868) (lf 1008892087766876188) (lf 1008892087766876188))) (node (node (lf 4228112411) (lf 8486457131592242069548) (lf 4228112411) (lf 4228112411)) (node (lf 954873085387358340) (lf 134702523645972) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7449960527) (lf 6051198665889813790732) (lf 7449960527) (lf 7449960527)) (node (lf 9329000502) (lf 882809992917844030) (lf 9329000502) (lf 9329000502)))) (node (node (node (lf 10000343173) (lf 119853881704459) (lf 10000343173) (lf 10000343173)) (node (lf 57727112241161) (lf 9150449853951027707962) (lf 57727112241161) (lf 57727112241161)) (node (lf 14966972619) (lf 134701181108260) (lf 14966972619) (lf 14966972619)) (node (lf 3195139) (lf 972858889278275604) (lf 3195139) (lf 3195139))) (node (node (lf 927828394321723526) (lf 8265096193911231774748) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 12953460881) (lf 9150566955237920948296) (lf 12953460881) (lf 12953460881)) (node (lf 16711950553) (lf 138001997496390) (lf 16711950553) (lf 16711950553)) (node (lf 3309873) (lf 909817289648668698) (lf 3309873) (lf 3309873))) (node (node (lf 12416360585) (lf 1008922871206674472) (lf 12416360585) (lf 12416360585)) (node (lf 35738356162593) (lf 134702523547656) (lf 35738356162593) (lf 35738356162593)) (node (lf 1099004218327990436) (lf 999890385868472328) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 109960223064104) (lf 8781532974780047196196) (lf 109960223064104) (lf 109960223064104))) (node (node (lf 10625756967207516225552) (lf 1026915280154820652) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1035937878814244998) (lf 138001058545686) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 811059) (lf 6272568601973985820684) (lf 811059) (lf 811059)) (node (lf 1035930175722176523) (lf 111063023091786) (lf 1035930175722176523) (lf 1035930175722176523)))) (node (node (node (lf 1368199) (lf 1117018061242564708) (lf 1368199) (lf 1368199)) (node (lf 837764100167843978) (lf 8486511182484352008250) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14295916739) (lf 134702523826218) (lf 14295916739) (lf 14295916739)) (node (lf 3244301) (lf 7969759133148945661972) (lf 3244301) (lf 3244301))) (node (node (lf 11879456905) (lf 8486529180390187106332) (lf 11879456905) (lf 11879456905)) (node (lf 34638307680279) (lf 8412724220483030745172) (lf 34638307680279) (lf 34638307680279)) (node (lf 1126020867820241098) (lf 138003609223256) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3178841) (lf 108857020432410) (lf 3178841) (lf 3178841))) (node (node (lf 50031738740763) (lf 1035953265466703912) (lf 50031738740763) (lf 50031738740763)) (node (lf 869299194305052832) (lf 137997836943368) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1108016365720846534) (lf 972878683709308936) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 136348770959400) (lf 891813892429758502) (lf 136348770959400) (lf 136348770959400))) (node (node (lf 2885984291) (lf 105558888153142) (lf 2885984291) (lf 2885984291)) (node (lf 44535120437257) (lf 138000520839194) (lf 44535120437257) (lf 44535120437257)) (node (lf 1859763) (lf 6272613637970259607564) (lf 1859763) (lf 1859763)) (node (lf 1035933476740448320) (lf 999917877283455038) (lf 1035933476740448320) (lf 1035933476740448320))))) (node (node (node (node (lf 548899) (lf 1008922874092453972) (lf 1071967769371410506) (lf 548899)) (node (lf 55528357404677) (lf 1117009263874179126) (lf 55528357404677) (lf 55528357404677)) (node (lf 6107553867) (lf 1103489671583268896) (lf 6107553867) (lf 6107553867)) (node (lf 66528373178456) (lf 7010528436916257636364) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 3020038157) (lf 7822194192156302082076) (lf 3020038157) (lf 3020038157)) (node (lf 130304007577741) (lf 1035933474257289280) (lf 130304007577741) (lf 130304007577741)) (node (lf 48934106587207) (lf 134703329247300) (lf 48934106587207) (lf 48934106587207)) (node (lf 3162395) (lf 6272631657866327261206) (lf 3162395) (lf 3162395))) (node (node (lf 10182981046450943836164) (lf 116553870131240) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12953559227) (lf 136347495776342) (lf 12953559227) (lf 12953559227)) (node (lf 6510280736) (lf 7453160220494521352200) (lf 6510280736) (lf 6510280736)) (node (lf 837755301926486044) (lf 6272640672762163413028) (lf 837755301926486044) (lf 837755301926486044))) (node (node (lf 121506572181645) (lf 9150449846254446313516) (lf 121506572181645) (lf 121506572181645)) (node (lf 6778593349) (lf 134705073717260) (lf 6778593349) (lf 6778593349)) (node (lf 61030076604459) (lf 891787499989942280) (lf 61030076604459) (lf 61030076604459)) (node (lf 102263909990454) (lf 855785095679164458) (lf 102263909990454) (lf 102263909990454)))) (node (node (node (lf 1597603) (lf 126452897726550) (lf 1597603) (lf 1597603)) (node (lf 88859811084653856798556166) (lf 125351439925302) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5369315396) (lf 1103486373316771876) (lf 5369315396) (lf 5369315396)) (node (lf 1941725) (lf 76972793921548) (lf 1941725) (lf 1941725))) (node (node (lf 647199) (lf 8264979100320919928860) (lf 647199) (lf 647199)) (node (lf 7449468967) (lf 954873077937373256) (lf 7449468967) (lf 7449468967)) (node (lf 66526963769429) (lf 134702925938750) (lf 66526963769429) (lf 66526963769429)) (node (lf 3309863) (lf 122055857864726) (lf 3309863) (lf 3309863))) (node (node (lf 10134659209) (lf 981890277923356712) (lf 10134659209) (lf 10134659209)) (node (lf 34638576148511) (lf 1103458883646619656) (lf 34638576148511) (lf 34638576148511)) (node (lf 15504023779) (lf 7305649318299359805448) (lf 15504023779) (lf 15504023779)) (node (lf 85771235967004) (lf 7453277329477995986980) (lf 85771235967004) (lf 85771235967004))) (node (node (lf 14966595743) (lf 1008900880974135340) (lf 14966595743) (lf 14966595743)) (node (lf 1026937276696404100) (lf 1130514567077117972) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 16040911055) (lf 828743704692031500) (lf 16040911055) (lf 16040911055)) (node (lf 864793387331960843) (lf 104465953521726) (lf 864793387331960843) (lf 864793387331960843)))) (node (node (node (lf 11074117765) (lf 1035951068658057312) (lf 11074117765) (lf 11074117765)) (node (lf 57727649128457) (lf 8412616119798322495546) (lf 57727649128457) (lf 57727649128457)) (node (lf 16040845519) (lf 1130496976098770982) (lf 16040845519) (lf 16040845519)) (node (lf 3285391) (lf 6272613642368306118676) (lf 3285391) (lf 3285391))) (node (node (lf 3288473613) (lf 9150539909450900865052) (lf 3288473613) (lf 3288473613)) (node (lf 483379) (lf 8486529204579442917448) (lf 483379) (lf 483379)) (node (lf 50033349713947) (lf 134703731048522) (lf 50033349713947) (lf 50033349713947)) (node (lf 3350935) (lf 122056931065882) (lf 3350935) (lf 3350935))) (node (node (lf 14563942537) (lf 1117009263874179112) (lf 14563942537) (lf 14563942537)) (node (lf 106115691421881) (lf 1130511267736879112) (lf 106115691421881) (lf 106115691421881)) (node (lf 57731273482311) (lf 7231889363602151653384) (lf 57731273482311) (lf 57731273482311)) (node (lf 9328836648) (lf 90166933454884) (lf 9328836648) (lf 9328836648))) (node (node (lf 15100813471) (lf 1116987273641803820) (lf 15100813471) (lf 15100813471)) (node (lf 44535120453701) (lf 134700241387542) (lf 44535120453701) (lf 44535120453701)) (node (lf 2056437) (lf 765688905285713932) (lf 2056437) (lf 2056437)) (node (lf 102261695397899) (lf 12348883024) (lf 102261695397899) (lf 102261695397899)))) (node (node (node (lf 9740205138888510980100) (lf 1117019160754192486) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26941055131661) (lf 1116994970223198266) (lf 26941055131661) (lf 26941055131661)) (node (lf 981901281160872082) (lf 1130512369530224682) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3162383) (lf 101165002719252) (lf 3162383) (lf 3162383))) (node (node (lf 1543675923) (lf 9150620974244193681436) (lf 1543675923) (lf 1543675923)) (node (lf 531458844581576726) (lf 8486529211176512684116) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 14832853149) (lf 5460866824533992112136) (lf 14832853149) (lf 14832853149)) (node (lf 3228009) (lf 999889287967440928) (lf 3228009) (lf 3228009))) (node (node (lf 85232590957989897477251082) (lf 136347495776296) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 5033730115) (lf 134699569856524) (lf 5033730115) (lf 5033730115)) (node (lf 1108016365720617126) (lf 7305766411889671651336) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 837764098019508268) (lf 122058140074022) (lf 837764098019508268) (lf 837764098019508268))) (node (node (lf 11208532131) (lf 1035933474257109046) (lf 11208532131) (lf 11208532131)) (node (lf 57730333810761) (lf 138001997414426) (lf 57730333810761) (lf 57730333810761)) (node (lf 2007269) (lf 7305631306099873546252) (lf 2007269) (lf 2007269)) (node (lf 1116998270033264704) (lf 891820485338775620) (lf 1116998270033264704) (lf 1116998270033264704))))) (node (node (node (node (lf 1204357) (lf 1035944471856726100) (lf 130856782774376) (lf 1204357)) (node (lf 125905692565637) (lf 7114244150) (lf 125905692565637) (lf 125905692565637)) (node (lf 7181393995) (lf 134700912476192) (lf 7181393995) (lf 7181393995)) (node (lf 136905708437720) (lf 828759097855049740) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 80999653353768227677749252) (lf 774704904928591900) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707655931444491223180) (lf 8412697187890150195264) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 65426780905495) (lf 16443179088) (lf 65426780905495) (lf 65426780905495)) (node (lf 3293467) (lf 7453250300183650320406) (lf 3293467) (lf 3293467))) (node (node (lf 10537312389) (lf 125351036895272) (lf 10537312389) (lf 10537312389)) (node (lf 12953559197) (lf 8486529214475047567450) (lf 12953559197) (lf 12953559197)) (node (lf 123710025179297) (lf 720650709317664776) (lf 123710025179297) (lf 123710025179297)) (node (lf 900805696709787676) (lf 747687703466000420) (lf 900805696709787676) (lf 900805696709787676))) (node (node (lf 990895282853224588) (lf 8412616112101741101100) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 117111478853827) (lf 1130485979774369812) (lf 117111478853827) (lf 117111478853827)) (node (lf 60480320782378) (lf 122054918144008) (lf 60480320782378) (lf 60480320782378)) (node (lf 9060401206) (lf 7453340383171314171946) (lf 9060401206) (lf 9060401206)))) (node (node (node (lf 1409359877) (lf 136348502523990) (lf 1409359877) (lf 1409359877)) (node (lf 11208507526) (lf 136347495776310) (lf 11208507526) (lf 11208507526)) (node (lf 1695823) (lf 1130512369127571492) (lf 1695823) (lf 1695823)) (node (lf 7986864191) (lf 747678904554307604) (lf 7986864191) (lf 7986864191))) (node (node (lf 1187975) (lf 8486367050803601473564) (lf 1187975) (lf 1187975)) (node (lf 35737416605737) (lf 9150539933640156676168) (lf 35737416605737) (lf 35737416605737)) (node (lf 123709622493385) (lf 1130512371275055172) (lf 123709622493385) (lf 123709622493385)) (node (lf 3244331) (lf 101165807435802) (lf 3244331) (lf 3244331))) (node (node (lf 12416458903) (lf 954873077803057192) (lf 12416458903) (lf 12416458903)) (node (lf 96111964126363120197550110) (lf 1130485978969063432) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 57731139018789) (lf 738665112659066888) (lf 57731139018789) (lf 57731139018789)) (node (lf 94560953106443) (lf 891813892295540772) (lf 94560953106443) (lf 94560953106443))) (node (node (lf 999903581619609750) (lf 1116987273641639980) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 47834058006599) (lf 137998775828502) (lf 47834058006599) (lf 47834058006599)) (node (lf 15973843120) (lf 7453151215494289850380) (lf 15973843120) (lf 15973843120)) (node (lf 102263910219834) (lf 107764488208452) (lf 102263910219834) (lf 102263910219834)))) (node (node (node (lf 13221798021) (lf 1117015860944044043) (lf 13221798021) (lf 13221798021)) (node (lf 90067113590792198824411146) (lf 9150539925943575281722) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12396644407632502259728) (lf 1130507971215212582) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3178761) (lf 7305631310497920057364) (lf 3178761) (lf 3178761))) (node (node (lf 5435957257) (lf 85769021210652) (lf 5435957257) (lf 5435957257)) (node (lf 3691405347) (lf 1026937269984608340) (lf 3691405347) (lf 3691405347)) (node (lf 50033282596890) (lf 1130534361910591562) (lf 50033282596890) (lf 50033282596890)) (node (lf 3260743) (lf 882798990016725018) (lf 3260743) (lf 3260743))) (node (node (lf 972865490509791368) (lf 126450683002920) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 106115691389089) (lf 1130514566271811592) (lf 106115691389089) (lf 106115691389089)) (node (lf 61029808136231) (lf 828759097586614280) (lf 61029808136231) (lf 61029808136231)) (node (lf 123154631229480) (lf 7010528451209908797478) (lf 123154631229480) (lf 123154631229480))) (node (node (lf 106113677893777) (lf 981886979388424246) (lf 106113677893777) (lf 106113677893777)) (node (lf 48933703852103) (lf 137998776467478) (lf 48933703852103) (lf 48933703852103)) (node (lf 2056439) (lf 882782497342177292) (lf 2056439) (lf 2056439)) (node (lf 900825487650652224) (lf 130856783380590) (lf 900825487650652224) (lf 900825487650652224)))) (node (node (node (lf 13490069641) (lf 85765531172892) (lf 13490069641) (lf 13490069641)) (node (lf 26391299309604) (lf 8265042170506912530496) (lf 26391299309604) (lf 26391299309604)) (node (lf 48384216547348) (lf 138003608846378) (lf 48384216547348) (lf 48384216547348)) (node (lf 3293455) (lf 891794095449096212) (lf 3293455) (lf 3293455))) (node (node (lf 12013707411) (lf 900814488306286632) (lf 12013707411) (lf 12013707411)) (node (lf 34638576050203) (lf 1117009263874359380) (lf 34638576050203) (lf 34638576050203)) (node (lf 1008927827197329564) (lf 7010393326728413020168) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3252619) (lf 855785095008075808) (lf 3252619) (lf 3252619))) (node (node (lf 18143888236557) (lf 981879282806997036) (lf 18143888236557) (lf 18143888236557)) (node (lf 13624713411) (lf 1103472078054785036) (lf 13624713411) (lf 13624713411)) (node (lf 57731273498665) (lf 999903580008202248) (lf 57731273498665) (lf 57731273498665)) (node (lf 981879286095626284) (lf 7453376409769309945894) (lf 981879286095626284) (lf 981879286095626284))) (node (node (lf 11476983971) (lf 109956934729782) (lf 11476983971) (lf 11476983971)) (node (lf 3837319128084159971396) (lf 16844980250) (lf 3837319128084159971396) (lf 3837319128084159971396)) (node (lf 8121147495) (lf 6125057699778824273932) (lf 8121147495) (lf 8121147495)) (node (lf 981894679258415176) (lf 1071964470836330564) (lf 981894679258415176) (lf 981894679258415176)))))) (node (node (node (node (node (lf 286725) (lf 1117002667811340360) (lf 122059078893638) (lf 286725)) (node (lf 3020202019) (lf 1117002666804314166) (lf 3020202019) (lf 3020202019)) (node (lf 119310502109321) (lf 1130493677161185312) (lf 119310502109321) (lf 119310502109321)) (node (lf 974903) (lf 7969732107153134878732) (lf 974903) (lf 974903))) (node (node (lf 352267) (lf 85767678656540) (lf 352267) (lf 352267)) (node (lf 97318390292621) (lf 8043735284817523802176) (lf 97318390292621) (lf 97318390292621)) (node (lf 119311307415701) (lf 1130514568956166192) (lf 119311307415701) (lf 119311307415701)) (node (lf 3293461) (lf 720658405899059222) (lf 3293461) (lf 3293461))) (node (node (lf 1220629) (lf 1026915279751708712) (lf 1220629) (lf 1220629)) (node (lf 105016045559979) (lf 1035951066443415638) (lf 105016045559979) (lf 105016045559979)) (node (lf 123160269373598) (lf 5903624711100845686792) (lf 123160269373598) (lf 123160269373598)) (node (lf 102263909990407) (lf 999903581618815008) (lf 102263909990407) (lf 102263909990407))) (node (node (lf 15944663597068) (lf 8264979109117012951084) (lf 15944663597068) (lf 15944663597068)) (node (lf 15235342531) (lf 1130507969470382092) (lf 15235342531) (lf 15235342531)) (node (lf 66527500738601) (lf 7969876220142187741192) (lf 66527500738601) (lf 66527500738601)) (node (lf 1035922479140667399) (lf 8781559997477323096102) (lf 1035922479140667399) (lf 1035922479140667399)))) (node (node (node (lf 1335431) (lf 119852807929867) (lf 1335431) (lf 1335431)) (node (lf 1026915284114751620) (lf 119853881704502) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119860593516682) (lf 1130534359092019232) (lf 119860593516682) (lf 119860593516682)) (node (lf 2056379) (lf 909828289194442764) (lf 2056379) (lf 2056379))) (node (node (lf 774704907479523466) (lf 954848888547098652) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 3288719399) (lf 8486511185782886891584) (lf 3288719399) (lf 3288719399)) (node (lf 53332287348821) (lf 16443179112) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326241) (lf 999903580947726358) (lf 3326241) (lf 3326241))) (node (node (lf 1237015) (lf 900822184887795752) (lf 1237015) (lf 1237015)) (node (lf 35738356244527) (lf 8486529217773582450784) (lf 35738356244527) (lf 35738356244527)) (node (lf 123709958062240) (lf 122054917701640) (lf 123709958062240) (lf 123709958062240)) (node (lf 981870486713761803) (lf 7010528450110397169700) (lf 981870486713761803) (lf 981870486713761803))) (node (node (lf 2214846487) (lf 8043735273822407524396) (lf 2214846487) (lf 2214846487)) (node (lf 125907571875973) (lf 1103472078591655956) (lf 125907571875973) (lf 125907571875973)) (node (lf 1957999) (lf 5534689831825006821388) (lf 1957999) (lf 1957999)) (node (lf 126453166161974) (lf 122058140155952) (lf 126453166161974) (lf 126453166161974)))) (node (node (node (lf 2483200005) (lf 1026940571136852058) (lf 2483200005) (lf 2483200005)) (node (lf 57727112241189) (lf 8412580091001303466042) (lf 57727112241189) (lf 57727112241189)) (node (lf 7449731147) (lf 1103500666968145956) (lf 7449731147) (lf 7449731147)) (node (lf 7919747134) (lf 891794094777647124) (lf 7919747134) (lf 7919747134))) (node (node (lf 1302663) (lf 8486403079600620503068) (lf 1302663) (lf 1302663)) (node (lf 11215908654132681310224) (lf 1117002666804428872) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 16711885013) (lf 134703328591940) (lf 16711885013) (lf 16711885013)) (node (lf 3211569) (lf 972865486348091418) (lf 3211569) (lf 3211569))) (node (node (lf 10805747849) (lf 1117002666804314152) (lf 10805747849) (lf 10805747849)) (node (lf 12886466718) (lf 1130494775062216712) (lf 12886466718) (lf 12886466718)) (node (lf 125909316706469) (lf 7305658325498614562824) (lf 125909316706469) (lf 125909316706469)) (node (lf 102263909990440) (lf 882795692287361060) (lf 102263909990440) (lf 102263909990440))) (node (node (lf 10625612834976808796176) (lf 1008900881645305900) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 127007486189767) (lf 1130496975025029142) (lf 127007486189767) (lf 127007486189767)) (node (lf 974931) (lf 8781316788803793485836) (lf 974931) (lf 974931)) (node (lf 1026922976333217799) (lf 122059079745606) (lf 1026922976333217799) (lf 1026922976333217799)))) (node (node (node (lf 581639) (lf 125353654567012) (lf 581639) (lf 581639)) (node (lf 837764100167843978) (lf 981886980462428218) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5704933395) (lf 137999850209318) (lf 5704933395) (lf 5704933395)) (node (lf 3326217) (lf 828753600833699860) (lf 3326217) (lf 3326217))) (node (node (lf 10805715085) (lf 8412724189696705167388) (lf 10805715085) (lf 10805715085)) (node (lf 409620) (lf 8412697198885266473044) (lf 409620) (lf 409620)) (node (lf 9224371956933029675210) (lf 16845176912) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3244369) (lf 12348686362) (lf 3244369) (lf 3244369))) (node (node (lf 50029859676187) (lf 1026943867054456872) (lf 50029859676187) (lf 50029859676187)) (node (lf 106115288670369) (lf 134705073684488) (lf 106115288670369) (lf 106115288670369)) (node (lf 135805726941351) (lf 882806691161735176) (lf 135805726941351) (lf 135805726941351)) (node (lf 126453166161960) (lf 792724800862027814) (lf 126453166161960) (lf 126453166161960))) (node (node (lf 8265006124671624773776) (lf 1116994970222805046) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 57729259986953) (lf 137999715434522) (lf 57729259986953) (lf 57729259986953)) (node (lf 2056403) (lf 122055186137100) (lf 2056403) (lf 2056403)) (node (lf 105562445103168) (lf 972881979022901310) (lf 105562445103168) (lf 105562445103168))))) (node (node (node (node (lf 548875) (lf 116557561380948) (lf 122059079090246) (lf 548875)) (node (lf 55528357437477) (lf 1026937269984591926) (lf 55528357437477) (lf 55528357437477)) (node (lf 118760746303624) (lf 134702523744288) (lf 118760746303624) (lf 118760746303624)) (node (lf 16712130791) (lf 7453232280287582666764) (lf 16712130791) (lf 16712130791))) (node (node (lf 1663115) (lf 1035913683047612444) (lf 1663115) (lf 1663115)) (node (lf 103915728511141) (lf 9150539929242110165056) (lf 103915728511141) (lf 103915728511141)) (node (lf 9002984002601856041108) (lf 1130534360165761072) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3277079) (lf 6125039690877872898070) (lf 3277079) (lf 3277079))) (node (node (lf 46731190509573) (lf 102258474139688) (lf 46731190509573) (lf 46731190509573)) (node (lf 1126004373065261226) (lf 125351439925334) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 1843297) (lf 999880490263674888) (lf 1843297) (lf 1843297)) (node (lf 774704907143184412) (lf 891800694129475616) (lf 774704907143184412) (lf 774704907143184412))) (node (node (lf 103914654638221) (lf 8043645201829859950636) (lf 103914654638221) (lf 103914654638221)) (node (lf 4899512387) (lf 1130514566540247052) (lf 4899512387) (lf 4899512387)) (node (lf 13282196222757367775272) (lf 891787498379329544) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 1116987273641295883) (lf 1071978768245833766) (lf 1116987273641295883) (lf 1116987273641295883)))) (node (node (node (lf 1597579) (lf 123154631229526) (lf 1597579) (lf 1597579)) (node (lf 30239724216359) (lf 123152416636982) (lf 30239724216359) (lf 30239724216359)) (node (lf 5436432397) (lf 1130496975964553252) (lf 5436432397) (lf 5436432397)) (node (lf 2007277) (lf 891789699013197836) (lf 2007277) (lf 2007277))) (node (node (lf 647185) (lf 1035913683047727132) (lf 647185) (lf 647185)) (node (lf 4228243499) (lf 9150611986836148224064) (lf 4228243499) (lf 4228243499)) (node (lf 66526963769431) (lf 138001460625470) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211559) (lf 82470352060438) (lf 3211559) (lf 3211559))) (node (node (lf 10671546515) (lf 900825483422728232) (lf 10671546515) (lf 10671546515)) (node (lf 4362592303) (lf 1117015860944126048) (lf 4362592303) (lf 4362592303)) (node (lf 7181475939) (lf 6493992579054663139336) (lf 7181475939) (lf 7181475939)) (node (lf 1026906486276390940) (lf 765702103586127908) (lf 1026906486276390940) (lf 1026906486276390940))) (node (node (lf 4228112407) (lf 954857686116761644) (lf 4228112407) (lf 4228112407)) (node (lf 1026930679425286276) (lf 1130507970007253012) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449960495) (lf 6124985642184786214924) (lf 7449960495) (lf 7449960495)) (node (lf 136348502523958) (lf 891817192172601406) (lf 136348502523958) (lf 136348502523958)))) (node (node (node (lf 11074084997) (lf 119856096428122) (lf 11074084997) (lf 11074084997)) (node (lf 26940786647049) (lf 7822320309438543102010) (lf 26940786647049) (lf 26940786647049)) (node (lf 16040714443) (lf 137999715991588) (lf 16040714443) (lf 16040714443)) (node (lf 3227907) (lf 1071938082556821524) (lf 3227907) (lf 3227907))) (node (node (lf 1187857) (lf 8412670146501176623132) (lf 1187857) (lf 1187857)) (node (lf 105564995944592) (lf 8412724213885960978504) (lf 105564995944592) (lf 105564995944592)) (node (lf 16711885001) (lf 138003609075782) (lf 16711885001) (lf 16711885001)) (node (lf 3326257) (lf 765703198936973338) (lf 3326257) (lf 3326257))) (node (node (lf 14563844233) (lf 1026937269984591912) (lf 14563844233) (lf 14563844233)) (node (lf 4362584112) (lf 138001058430984) (lf 4362584112) (lf 4362584112)) (node (lf 9003074083391570215076) (lf 747672311913824264) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 116553870016523) (lf 909817290051633188) (lf 116553870016523) (lf 116553870016523))) (node (node (lf 10805829789) (lf 9150611975841031946284) (lf 10805829789) (lf 10805829789)) (node (lf 1035941177416278150) (lf 1130507970141470742) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 679987) (lf 828744804203675660) (lf 679987) (lf 679987)) (node (lf 1035930178205564986) (lf 111063023288394) (lf 1035930178205564986) (lf 1035930178205564986)))) (node (node (node (lf 1630343) (lf 126450951569419) (lf 1630343) (lf 1630343)) (node (lf 102266058326154) (lf 9150593969139103825978) (lf 102266058326154) (lf 102266058326154)) (node (lf 14295916691) (lf 138001058709546) (lf 14295916691) (lf 14295916691)) (node (lf 3260685) (lf 855785094202769428) (lf 3260685) (lf 3260685))) (node (node (lf 11879587985) (lf 1026906484061798428) (lf 11879587985) (lf 11879587985)) (node (lf 34638307581975) (lf 8486511196778003169364) (lf 34638307581975) (lf 34638307581975)) (node (lf 1126021967331868874) (lf 134704670769240) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3227993) (lf 6979977242) (lf 3227993) (lf 3227993))) (node (node (lf 50031738707987) (lf 125351439925288) (lf 50031738707987) (lf 50031738707987)) (node (lf 869298094524989600) (lf 1103463281961631756) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1108016365720846502) (lf 122058139828232) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 94561624227851) (lf 909828290939273254) (lf 94561624227851) (lf 94561624227851))) (node (node (lf 2886000675) (lf 981890277923356726) (lf 2886000675) (lf 2886000675)) (node (lf 57730333745221) (lf 16443179034) (lf 57730333745221) (lf 57730333745221)) (node (lf 1728691) (lf 828750301761896460) (lf 1728691) (lf 1728691)) (node (lf 105560230330379) (lf 122058542219326) (lf 105560230330379) (lf 105560230330379))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026937269984591883) (lf 118754235842640) (lf 77978150488493595035746308)) (node (lf 6778298373) (lf 123151745466422) (lf 6778298373) (lf 6778298373)) (node (lf 7181295691) (lf 1103490771094913056) (lf 7181295691) (lf 7181295691)) (node (lf 8121139304) (lf 7453250294686092181516) (lf 8121139304) (lf 8121139304))) (node (node (lf 1946263557) (lf 774704903586414620) (lf 1946263557) (lf 1946263557)) (node (lf 130303739076749) (lf 105560230510656) (lf 130303739076749) (lf 130303739076749)) (node (lf 48934106587159) (lf 134703463465030) (lf 48934106587159) (lf 48934106587159)) (node (lf 3195163) (lf 828753600967917590) (lf 3195163) (lf 3195163))) (node (node (lf 10537312403) (lf 5771804712) (lf 10537312403) (lf 10537312403)) (node (lf 12685107373) (lf 8412724223781565628506) (lf 12685107373) (lf 12685107373)) (node (lf 6510215200) (lf 675614716265152520) (lf 6510215200) (lf 6510215200)) (node (lf 864776894657298443) (lf 6494001601647080685604) (lf 864776894657298443) (lf 864776894657298443))) (node (node (lf 846764701413179532) (lf 7822320301741961707564) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 55531042054213) (lf 138003608600588) (lf 55531042054213) (lf 55531042054213)) (node (lf 58830516477995) (lf 8781541966586139164680) (lf 58830516477995) (lf 58830516477995)) (node (lf 105557411676171) (lf 909828291207708714) (lf 105557411676171) (lf 105557411676171)))) (node (node (node (lf 7158066364012550996100) (lf 126450683002891) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811120682653817520134) (lf 1117018059967332406) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5369315340) (lf 1130507971080994852) (lf 5369315340) (lf 5369315340)) (node (lf 1941693) (lf 972854492306014220) (lf 1941693) (lf 1941693))) (node (node (lf 647215) (lf 837755299711893532) (lf 647215) (lf 647215)) (node (lf 7449600047) (lf 8265096218100487585864) (lf 7449600047) (lf 7449600047)) (node (lf 66526426865737) (lf 138001460822078) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326247) (lf 738678302235164698) (lf 3326247) (lf 3326247))) (node (node (lf 12416376981) (lf 1026926274868150312) (lf 12416376981) (lf 12416376981)) (node (lf 4228341815) (lf 1130480481410842632) (lf 4228341815) (lf 4228341815)) (node (lf 15369789635) (lf 7453223270889304653832) (lf 15369789635) (lf 15369789635)) (node (lf 1116978478555529244) (lf 792723699739787300) (lf 1116978478555529244) (lf 1116978478555529244))) (node (node (lf 12819095703) (lf 1026915279752052780) (lf 12819095703) (lf 12819095703)) (node (lf 1630279) (lf 134700107169812) (lf 1630279) (lf 1630279)) (node (lf 16040902862) (lf 7010429357724455305228) (lf 16040902862) (lf 16040902862)) (node (lf 864793392365174842) (lf 1071961177267748926) (lf 864793392365174842) (lf 864793392365174842)))) (node (node (node (lf 13221601413) (lf 1035951066443415563) (lf 13221601413) (lf 13221601413)) (node (lf 1400875) (lf 8486403096093294919738) (lf 1400875) (lf 1400875)) (node (lf 6510223439) (lf 1130500274633703462) (lf 6510223439) (lf 6510223439)) (node (lf 3293443) (lf 828750302298767380) (lf 3293443) (lf 3293443))) (node (node (lf 5435957261) (lf 981870486714236956) (lf 5435957261) (lf 5435957261)) (node (lf 417827) (lf 9150611991234194735176) (lf 417827) (lf 417827)) (node (lf 6107578442) (lf 138002265931850) (lf 6107578442) (lf 6107578442)) (node (lf 3162439) (lf 792726996127137818) (lf 3162439) (lf 3162439))) (node (node (lf 14564139169) (lf 119852807929896) (lf 14564139169) (lf 14564139169)) (node (lf 106115691421873) (lf 1103490769484300296) (lf 106115691421873) (lf 106115691421873)) (node (lf 61029942616135) (lf 7305676339897124077576) (lf 61029942616135) (lf 61029942616135)) (node (lf 119856096297000) (lf 999917875538624548) (lf 119856096297000) (lf 119856096297000))) (node (node (lf 10805813393) (lf 864793387331960886) (lf 10805813393) (lf 10805813393)) (node (lf 48933166964805) (lf 137998776270870) (lf 48933166964805) (lf 48933166964805)) (node (lf 2007267) (lf 792710503452590092) (lf 2007267) (lf 2007267)) (node (lf 102263910383674) (lf 122060287705176) (lf 102263910383674) (lf 102263910383674)))) (node (node (node (lf 79791760605864921497911300) (lf 136347495776267) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 24741897609229) (lf 7822320312737077985344) (lf 24741897609229) (lf 24741897609229)) (node (lf 1744981) (lf 1130514568553513002) (lf 1744981) (lf 1744981)) (node (lf 3211535) (lf 7453367392674450538516) (lf 3211535) (lf 3211535))) (node (node (lf 1812111379) (lf 1116978477548781596) (lf 1812111379) (lf 1812111379)) (node (lf 16711688377) (lf 1026937270387376212) (lf 16711688377) (lf 16711688377)) (node (lf 15101305045) (lf 630578716367486984) (lf 15101305045) (lf 15101305045)) (node (lf 3309929) (lf 828753601639006240) (lf 3309929) (lf 3309929))) (node (node (lf 85232590957989897410068490) (lf 900814488306368556) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5570601027) (lf 137998104739852) (lf 5570601027) (lf 5570601027)) (node (lf 9076870067985174806694) (lf 7453340364479616499720) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 864785690750451723) (lf 101166210678822) (lf 864785690750451723) (lf 864785690750451723))) (node (node (lf 11476967587) (lf 105560230330422) (lf 11476967587) (lf 11476967587)) (node (lf 48933703852041) (lf 134703730999322) (lf 48933703852041) (lf 48933703852041)) (node (lf 2007253) (lf 7453205258689818394636) (lf 2007253) (lf 2007253)) (node (lf 954873081225707592) (lf 972885277557784644) (lf 954873081225707592) (lf 954873081225707592))))) (node (node (node (node (lf 1335429) (lf 116557561544788) (lf 1335429) (lf 1335429)) (node (lf 94569074278532) (lf 136347495612470) (lf 94569074278532) (lf 94569074278532)) (node (lf 58829979639883) (lf 137999447359520) (lf 58829979639883) (lf 58829979639883)) (node (lf 136905708437688) (lf 7010555458514021908492) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 95118293082253) (lf 9150359765465805717532) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707709976289488486540) (lf 8486484164185122619456) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 531473140380483654) (lf 16845832272) (lf 531473140380483654) (lf 531473140380483654)) (node (lf 3178785) (lf 882806692101259286) (lf 3178785) (lf 3178785))) (node (node (lf 14295474325) (lf 126450682740776) (lf 14295474325) (lf 14295474325)) (node (lf 12684992669) (lf 1026940568922259546) (lf 12684992669) (lf 12684992669)) (node (lf 123709890961569) (lf 765686706262458376) (lf 123709890961569) (lf 123709890961569)) (node (lf 954848888546885643) (lf 999890387747520548) (lf 954848888546885643) (lf 954848888546885643))) (node (node (lf 990895282651824268) (lf 8486403088396713525292) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 125907571876035) (lf 134700106727444) (lf 125907571876035) (lf 125907571876035)) (node (lf 58830449360938) (lf 74773770665992) (lf 58830449360938) (lf 58830449360938)) (node (lf 9328836662) (lf 999910179359768618) (lf 9328836662) (lf 9328836662)))) (node (node (node (lf 2483101701) (lf 136348770959446) (lf 2483101701) (lf 2483101701)) (node (lf 126455045701766) (lf 7379562422871689527354) (lf 126455045701766) (lf 126455045701766)) (node (lf 5436465227) (lf 1103492970386636836) (lf 5436465227) (lf 5436465227)) (node (lf 966766) (lf 765693303332225044) (lf 966766) (lf 966766))) (node (node (lf 1302673) (lf 9150449837458353291292) (lf 1302673) (lf 1302673)) (node (lf 35737416605713) (lf 1008916274136924232) (lf 35737416605713) (lf 35737416605713)) (node (lf 136904298930389) (lf 1103492972534120516) (lf 136904298930389) (lf 136904298930389)) (node (lf 3260715) (lf 855771894291628058) (lf 3260715) (lf 3260715))) (node (node (lf 14563942551) (lf 109956934729768) (lf 14563942551) (lf 14563942551)) (node (lf 106115691405471) (lf 137997836304392) (lf 106115691405471) (lf 106115691405471)) (node (lf 57181383442500) (lf 6272640657369000624136) (lf 57181383442500) (lf 57181383442500)) (node (lf 94567328481320) (lf 101166076264484) (lf 94567328481320) (lf 94567328481320))) (node (node (lf 1318945) (lf 8265123224305089069100) (lf 1318945) (lf 1318945)) (node (lf 56630687899719) (lf 1130491477466808342) (lf 56630687899719) (lf 56630687899719)) (node (lf 15973843120) (lf 666609716033650700) (lf 15973843120) (lf 15973843120)) (node (lf 981886982408585274) (lf 107764488405060) (lf 981886982408585274) (lf 981886982408585274)))) (node (node (node (lf 1105927) (lf 1117015862219309152) (lf 1105927) (lf 1105927)) (node (lf 90068884478223274941366282) (lf 1008908577555529786) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1728595) (lf 1130512369261789222) (lf 1728595) (lf 1728595)) (node (lf 3211529) (lf 7453205263087864905748) (lf 3211529) (lf 3211529))) (node (node (lf 3288604689) (lf 1116978477548617756) (lf 3288604689) (lf 3288604689)) (node (lf 12550824099) (lf 1035944469373567060) (lf 12550824099) (lf 12550824099)) (node (lf 50033282596890) (lf 134704670638160) (lf 50033282596890) (lf 50033282596890)) (node (lf 3293511) (lf 891806189405683738) (lf 3293511) (lf 3293511))) (node (node (lf 972878685320429716) (lf 7114244136) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 106115691323553) (lf 134699301863432) (lf 106115691323553) (lf 106115691323553)) (node (lf 4353900032388126785574) (lf 7453277314084833198088) (lf 4353900032388126785574) (lf 4353900032388126785574)) (node (lf 125351036780551) (lf 7453250308979743342630) (lf 125351036780551) (lf 125351036780551))) (node (node (lf 123705863938193) (lf 1008908577555300406) (lf 123705863938193) (lf 123705863938193)) (node (lf 57729796874311) (lf 1130534358420930582) (lf 57729796874311) (lf 57729796874311)) (node (lf 2023651) (lf 891789696731136012) (lf 2023651) (lf 2023651)) (node (lf 900825487919087680) (lf 891817185193279550) (lf 900825487919087680) (lf 900825487919087680)))) (node (node (node (lf 900799099506311300) (lf 837755296490520604) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26391299309580) (lf 8412616123096857378880) (lf 26391299309580) (lf 26391299309580)) (node (lf 46734747664404) (lf 138000118644778) (lf 46734747664404) (lf 46734747664404)) (node (lf 3326223) (lf 999907978860085268) (lf 3326223) (lf 3326223))) (node (node (lf 14161191059) (lf 954857684640038952) (lf 14161191059) (lf 14161191059)) (node (lf 34088820293674) (lf 1008926169741606998) (lf 34088820293674) (lf 34088820293674)) (node (lf 123710025195727) (lf 7305541231908302716936) (lf 123710025195727) (lf 123710025195727)) (node (lf 3187075) (lf 882806692772347936) (lf 3187075) (lf 3187075))) (node (node (lf 15944730714125) (lf 1008900880973873196) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161584323) (lf 1130494775330652172) (lf 14161584323) (lf 14161584323)) (node (lf 66527500755017) (lf 855758702970912776) (lf 66527500755017) (lf 66527500755017)) (node (lf 1008900880973791243) (lf 891803991053746214) (lf 1008900880973791243) (lf 1008900880973791243))) (node (node (lf 12013854883) (lf 1008916274136809526) (lf 12013854883) (lf 12013854883)) (node (lf 3246987285079943315464) (lf 16846143514) (lf 3246987285079943315464) (lf 3246987285079943315464)) (node (lf 8121147479) (lf 6272631652368769122316) (lf 8121147479) (lf 8121147479)) (node (lf 1008916276754251848) (lf 972885278631592004) (lf 1008916276754251848) (lf 1008916276754251848)))))))
set_option maxRecDepth 524288 in
private def p30239 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18943d487ab06720cec5f1913903a607945d0803d17fe142421e845117fa2fd406e83e10172426403a5139967e296c3e989f7149618ac2ea85e703b20554458848d17420444509415d8c5a1f4c4fb8a4b06460dac52d807105ee057451e8ba5894a29862fd861894b7041c89588b78fa627dc525832314c22ef445b862d026e04cc1b548b78fa627dc525862517422ffc28186270c5617542f388b714b6130424648b78c5a18ac31381e50336044445b4a618c4e279430387d313ee292c5d28bf105ee29d489c8a5b14c2186289cc62b0baa179c2469133894a18625d2c7d30c4e2794176895e94c3189c2558a6092bf041c17347d38fa62fca495c1db0a511f4e3139133068624ac3eb87d3174a1894313862d0c5617542f38bf117420d740cd88b70222296c24684c112bd2e96316862917e2432c5f6913917ce08341218ba517d2433c14d5139a1962fb48458be90492053459f513785aa44d610682e4a2670b5418051318c02185c179824b069d44be15c85a70b7944b619481bf06a1257e2818bfe9257189c495895f066e24824afd12512bd44ae16a82e6a25309bc63849f78696189c4fb91289497189c52589f7866e0ca44fb5129865a2792892c6050c85448665684471971443616d833706011a0e34187010cbd431e5f5859517f142be31485c2a08b0a941538c5499db0de400b4ba5a08a422485783230c5a18ac88690a303762e940cd811f02a2047429190c711fe243448284b519d9431e0a690c72242093c5b6512198ce428c063823d03ea313a863c25104aa2d1c5a281f5043d2e962d38ba5113e17ec3204ba5817e030c5d29095172e2ffc0be8c22a12b02fc0619094974b029c5d290c716e205ec5bb50c7830205f45d04ba5974a2f8c0bf8b7aa08b18b431585d50bce44848579129218e05640a6848d221a428c05f819b21c644ac82280d501be2dea851c627069141163139045048644948938988a08b428c39e88ff208a04445d5512b90f6227c892c24b20f9443631382f70685431e8519121225242bc31390df0692443489281bb214631f4822c2a700ca431c21e85b70aa6411487851298c4e068c1a4512785aa0b92892c24904962db22d8c0650cf61acc05c85b10475448e05c90b70d751ae637f86b8a2430ae4868511f8c4a31dc8248c74a23b1bf4358511b8d46446637e8660a22f18945ae904916b144260328249221144563128447089231848248c5ea227032c1a451118c4a443e0478426a21b037c06d8b42a217022c05246c78d761b1c1615109807a01ca883c62703660d22335c7010cd5426e84d82c2a20b015405046af8d5e440e38086baa1cb4394358510180ca43c287fc45121dd43f602b80a4a1c7022c02580a08cb7111c2248cc88cb31b8405c865b0cfd192e35686b50c96196432e86df21c543ee33c80b88ca302e433a86790c96194432e86db21c7438c03b50f981720f0c33c90f78dfa1b6a87ac06500ce317a879c1e904dd43c60f78234a1df18942864c858c4a111c2248c8720923212876d049199d43ae039800502551b1e38086c68cab195405c50e98dfa1a32873c68d21cb1bf433c46558caa19ea366c6590d99438e00483c2a1c316545e950df810a021c5f550dd8dfe1a2286dc063007e036486cc07321af02e484cd0990cb94356036823ca1a71be434d50d18c5216fa867c62703fa09ba866c2111609432e313835b0685432635986558caa1a3c09550c7854e0194313909d06960d0a862c08b014542a685486aca18706ac09550c18dfe1ab285fc7010d2d42f60fb826ea1771bfc36b50b98d2e42de3808676a16b06cc31390b386be0d1284bc69f03912e6e84b817d01162e6a858c0bf059d42be31381b306ba0d12856c68f0df21aca855c12b00e61a24854c6ff0cb9429e35090a58e021a0a851c627011a09aa850c6590d6908a635a80b90cb219f2110c221003e08a284fc1ef04654276160909b81721b1484cc6ff0ce9425e0bc817b02fa2eec5cd909580a60282849ccd320923372848c627211f02fc1a4508d80da422e0fa823ca11318a42dd508780de0dec1e650858042420e01a821ea103180c320507f88a2143283ec5fb0c2d07fe0ff82010be141ee2f982f70c3d41e626385f305ee188230ec5f30986187283bc5fb0c8541d615c834ea0e718241df849ea0e307ec01b506f8c0e190a836c4cf20bd41ae31a85baa0d307141a8506783ae047c0cd5065895e26da831c4590a25418607782cea0bf17cc30e505d8c4e0c3418782df04d1416e16680cca0b3080c1345057863a18ea82ac5f50a9218d424550538c0e0cb417950518952413e230847aa09b007401983aca0974104144c08d03ee09a2133c1f70512099a824c08f08960e0c2155047a08e366c1ef8d90a08f40ec6cf83e31b1d411616190438d5a1bfc36243118c4e0c5c18850418c4e0c4281fc4510372141281ec31b0c7540ee1fa83dd1b2940e603783c880030024002800108820f7424c83c1025a1b7481bc6f90d1d40d606280c9006d07ee0fc81fb0be140ce037844b079140c6037861d0c1e0f42817c5bb205b115406646238992188a815c5f30c45141e03480ed00fd140e28380cb0a0540a620e84d6a04f107426e50258bd6178411e8572a047180430c446f88da11bc01b502185b60c9417f501f88d2135a1fec3bf07f9) (ReplayFast.packedGroup 6 0x9ac5f54c2f82f206ec0bd817d19162e5c5dc82a7058209c484a4baf83761a268658ca486730184122803f00e508de19380d90346018419c8baf18a608dc5f98c8301f2453489f868902f205f437f9045170e197403a87ab007e30da11bc1a306722ebc19380d9037e030c030862d0c4e0acc8558245049a315c1358c0101f2453489f868d02f205f437e82370da20db419e82fd17021eac6174c57975e0ce40df862d046e30ae164836c975f0ce40df8127037a0c9c06c81a300c22fa462e80f9229a2ebc89f868d16fe05e40bd86fd17521b4484a8c2b18aa0abc618c2fd06790ce60df8127037a0c9c19c8be918ba0bb4618817b05cd30ae138806122be0a2c62b8c2b0552093c01f82c100e644643644c31975e2dfc5f4832701b2068c0618627038e296c352833305fa1be462a86cb04de09ac8af81f704e2315c615824f05812ebe5f48085064e03640d180c30c4e05f40e38a5b0d4a0bf437c8c550cde09ac138803b0139296e07c808518ce05c219cc1bf01b2068c06580c700c218b431582ef17e62ebc04280f914b605e40cd819d190a071c029836d0d461a948af86fd0df231c432786610d1a19ec156812d01720ce403a801707a60ef41b883c919550ce605f80c3007e0ce461b4a5b85de296a193c62706960c9c1a18c3105de321452d4c8f97e603e404281bf024e06f406c80cb018e030c030862b0c4a01d432e86ff0c92005c1b8842b0a0632b4294837506f232a465584010791296e82281bf024e06f43128c8f0a06143c52d4c8f817e030c01c803b01462e1a52dcbf301b2068c03080750cc21bf43518a5b03912ebe061862703d207bc8944a5b817e030c0bd817d175e296c5c34c858c4e0d0c17780d9034605e464781c90d461bf43308c85208b32bc1e980cb018e0f841f68cab220a32a2647c1bf0c4e0d0c09381bd0c4a1ea2642c62d0c5606fc0ce81790c4e0d0c1778bf3024e0364030807500f200fc12490b722c1319e31286970e021a84627c7a9039130c61a58627064e0d0c1968c5c94b7014c0514327869603640d18061064e08dc5f48085229a1a2434786ff0df219a432e867b14b602e46188c2b007e01cc1298c669863036405f80c300c230c4039803900762dfc3d580a118ae0a2c8224c3197d202141a580d9017e0aec62b87ab059e2dfc1388b838076321252dc0cb0c4a17942ee911518d231942db81bb18ba45b44fb841f18c241242b9423781b2068c6298a5b17da08dc5f3915517d60ab4855824d180108de06c81a30196018412281eb215643ac15a86f318061ad411b4a5b8346314c52d80d900c202148a686890d1e1bfc37c865d0cf61acc6278b83186200ec122807298a7036412482a72155313e03081a3229a1a3c37c86b30d121bfc32e80d90196313c64790ab00e60ad4003803f18a608de11b90bd8aa616da647c245049a45a2642c17d0139314e640915518a5313e03081a3229a1a3c37c86bf0d6619ec04280d9019602fc0f782ad017208ec2a982cf0b6e09c412f825d217a16ac17e81bb1971296e06c81a300c2296c042914d0d121a3c37f86f90cba19ec3599183049209141268c31116e313a618c1a3019630c40f782ad017208ec64285530b6e323a193c34b037e18b4315819d064e296c042862d0c5606fc0ce80610346296c8a686890dfe197434786f90d66460c12282490d1a1bf434c80f902f205c485b8c311916095c0dd9158a16f457c45b8c4b185e06ec85b8c36a30703640d180cb00c242ac03982a7055a0ad4003803f186208dc8af85530b6e320252dc0d90346296c85582a7055a2fb48af8bea94b709241228a5b17d90c9e0bc80d90346032c06180610c4a2fa404280f9229a1a3c34686f90dfa19ec34c817102e60c9c2138c60864f02140d18c65037631744fb8327083e02e28c0c0cb088a111c6678cf322ff15a42db517d8b2a33628bdc2b7190145e61a682c6a2ef30bc86d825318fd45d62b48c3d04a63342879c3db0785427e0618627213e08cc8798bc6a2e7092464551718186189c84f823321e6302a855c06121d61bcc35a82330022001c855516fa1e631f2875c0610cca1a4487550e5a1ca08e28b6c6250c4e0ca44ee516b9836412460c5169989e455463f516798164554603516581b230928b1c0b90cea1bfc36282c6a2c3320c1778bc8a17b0ab40f780870cf61acc05c823b0aa616ac2db8cf2a16f03e40d5808705fa0bbc0b8914d21d21a62635c017017242dc32646c18de61b02618c627186231ac04690bca2ab07dc8aa46e18daa1b828afc08b0c4e0a1c135515d83ee087a8adc677017142e617e80b9217205c28accc6b05fa320a8abc08d219d4556313808d050a09b28a9d11b038d454617e8170a29f0184068809d00ea4464336514d81f204aa8a5c2fd04b9452623484d8a28f021c12e51458b6a42228a1c2bd06a54506194834ea27f018406c81a7038e04ac87486a2a27b1be435f513b8a52140a89cc6db078544161bd83c8a1331b045d0c6f30ce1296e5f388b781d20a4416747d385aa0ca418047ab811603a4148910483a70794294415d916e1f4c19b862d03a606fc3158a5b03362e843e989f714960c8c1b585d50bce22c40888a13091a05140ac815d167d1ea6287850286771b0400b86f30cad0ce614880a483a71f4c45b833714b622dc3e989f71496)) (q (ReplayFast.packedGroup 6 0x7cc63e81b719660abc17e90df0346018431280b90cee1c0435d8bc9199e33cc611904902f605f466c8bb9172e165484a827104c12f763129092979307cc11b80cb178745fc66741f383e642225dfcc71056232e25d5d0df175605dc07c8bd897570bf463e4ba1981605ec5d54b83978e2dcc5e19095149707b46414a4380c204b24ebc23722ae1ea60ae90c71805108e2ca84228da702fc06180a28d1308dc8ab8beb0346018434446d1846e455c6058beb034601845c0817d18fa1a260dc8bc7229a296c19281c68b570abc8bd41f38196030c31281f3088a11042138cd683e7032c2db8553046e455c86f81a30186018431281f30b5631fc67382af07c202e433c86fd0db6109c1e1837919b516ae03080c30196068c11b915721be16dc2a981f307ce1a2436881b518fa16ac67146d18da2018406180cb034608dc8ab90df0b6e154c0f983e70d12302c60f85ab855e117405c850f0cfe1b842d546d180c2030c06581a3046e455c86f85b70aa607cc1f386890c4a1b4422e850f0b561b6c37e867901720abc2818c7c8b57018431283c306f2140c2d546d187ce07cc85780cb0b6e154c11b915721be068c6718c7917fa06e417e82af17ae19441298a5b188a05e40be87ab17251a2631286e70dd61bf436a86db0cfe0f0c05c837106f20abc2158c7683e707cc65b81bb19e107ce88383e7019616dc2a980610c4a07cc0dd833d195e1a241e18c530dad1ab63d4845c8d13002400a8c8e83e742bc3448cb283e307cc0f885d088430abc17e8013002a05dc21082628d1f4444664465180c21942178c44705e116ae06580c300c2189466c90490856333c1b8837d0b550bc6312868e85db0bc417685d08d1f275c22481b50cf9196e8248cd88b63196c669844519b90cf665981b9179d08e633a80b8846f08e463285b101960cf42db8553046e06c411c806117fe308c04280d90d5a1a3c35ac0cb0b6e18942f285dd0ae6338c824843f19b11ab611c86b28d1f068c05c86790dfa1ac40618627045243c48b745b1846e06dc11c85b1056632ca2d8c23918c90cf611b81b7067a107e20f82b5056e317220fcc69056632e219ec23919e60cf411b81b7047218946328cb317fe107c63e82fd0b62111c224867da1da33622d8c41f18fa07bc5ff80850346032c06180610c4a02e433b86790e021bf435d86db04c6165466c90490856333c1b8837d0aba16ae8798cc4883f2ffc04281a30196031c06180610c4a189c137803503d207dc2158c4b19b2091401f8447045202e42a9855d0cea333c37f865d22290cf611b81b1047203646114237847208dc5ec4229845208d211cc23703722f1411c824d17b908e611b81b9178a06ec5e781b5177e08e44fb83270b622ef404282b301b2068c0658061067a1ad4379867d0172107c8888bd2867b0acc1968232847308dc0dc8bc50b622ef404281bb179e0acc0da8bbf01b2068c06580610c4a08e411a85530b5616dc5e48bdf0aba2f448248bd3088e02e433a86770dfe1c0433486bb067a2f1c17e859504c516ae2d88bbd010a2efc06c8bcf0346018431682b906da292c89f8bdf0b5645622d8c0c30c4e07a40f7826f178d08e60308237037206ec5e78bbd178a06d45df80d904720acc35686ff0d8a16c416391608b6306e411b81b5177e03645de8085178a06ec5e782b30346018435a86f30cfa02e435886fd0d7a19c406586250bca177419e8bc703de0bf413185ad17be16dc2b98bd7209210fc5e9433d83722ef404281b5177e0364061862704d6457c1388b8316e508e604282b30346032c06186250c4e427c35a86b10de61bf433e86d101720cf417e8bc704de00d42158bd3087e2f5a11bc1a300c208dc521910522520acc17785b1185e08e45d080d10da606d4347917116f61ac48af86fd18161b4461846d385de049c3694ba183460bbc15985b12155275e3128447089245aa369c3230c4e06f46528c8b06ce0b045d089d6847308dc521910522520bbc2d88c2f0566018415c80db04721a3c3698cf28d1f30bc191862d036a0db434746d3810a0acc31386d318fa0bf448746d38346032c06186250c4e09bc135803504e210ac84e844719b108e606585b70aa6410c11c45b1849a3004126824504920bbc15981a3019601840429163181a45948b381ef05fa0cf436886d30dfa1be435885b1047642f46135163836a1aca8acc2b500c2036c8b1513f854e032c2db8553046a410e82182c6a25308dc883d13f220d441611b9105225244fe0da81bb182544a611b9105220d44561e583d300ed441e6599107184544161a58a43046e0bbc617868f0d6643aa5d0c0850566030c030862705fa05ac63e826f04d6457c0f48271172e08cc068803b013a2e8435a50eb8c4e42de194890e8d670934678468f810a0bbc15981a3017e01840da914d0d1e1be435986bf22e209241228c0d22ce0b3c642c1ef05fa320e138825c98af02e433a8c538dfe140c3728c378a1e1172617cbff036a2f8a521c237181206d463249db865a276a193c32d22d90b06312862713de0cdc5214237846e06ec1938c6503762ebc16086a50df21b2c8b98c8b01b20a9c16342c1834603640e38179058206ec05f80c317fe05f45cb8c4b00aa028a160c627175e03640d180c3048a0ce433086fd0d461b240e38c2f17da0a9c160827104e6) (ReplayFast.packedGroup 6 0x446c0e646d180c21b425cdc45519d11ab68ab86250d592e3e0b490ee8d5b31e41f086ac97070adc04281ad00c202e433c86fd0db605a43128c7718aa2e0c83f8c74970715740b68c7894b70bbc85549f793ee3324525c43f199927de222844119ad165e22a850c83e707cc04281ad05fa189482489f719e6333c22482b100c202e433a86ff0cba19e437e86db149601b433b87010d76338c2cb887f0aa608fc0f485a904c5165e04786250b2d292e6798ccf08920184632855d0da20f0a4fbc6252092333c1f08ce282cf059c84449d782d2189c52583448d1b16442e846898d1210aa2cbc3710851059e312859719b2338c21f81690c4e275c0b38c7d13ee06b434649f799b205a4313863d0d1905b621f806106f205b231ec5b70aa610fc06e808500c20abc05c86770cf21c0437e86970d761b6c358842110fe333c8bf8c650c7a33c243fc06102db0f841e1416799c603740b6808502d2018431686290c4e0234867826b04de3194138802703ee033462582cb048a322c15182a72136027c0b3887e93af336467189d713ee32ca525c35b194927de0b490a293af114c66783e10182031421f80dd02da021403081ad05da31f415780b90cee1c0435d841d085a10bc1308cc5172e09c487e42ed80c2189c867826f18ca07dc15982ed189508de11b80b88c7b0934878416f800a01d20b6c16d02de05a4313863d0d1b0d24659468980520332330d15f0cb710bc5cb463d810a189c17e8c7d011a433c2d8826f18ca33640f481f70566312c122803f19c6018406e843f045202e42a986770b6e1c04229864d19da333a2d8c627011a09bc01a8625089e10aa178c0610c4e31dc66b808d219e037417845ad8ae616da2cbc08f089e109a178c26f07c231840fb82b318820bb605c8245007e08de33c911900ed05d68bf8ccc82d305d40b481b503e70374671417582d2036406e8c1e82d308dc065862503e605a45fa904922fe275a0b4c1f3046e455c86f81a3019601840b48175036206cc0da86890cb602e433b87010d2e1aec37182f122fe1894178904918fa0bb434680f902ee105617e8cb285db2f7c1768cb885e32f4463a8cab05db03e417e817682eb05a40f9823722ae437c0d180cb00c21894313863d037606e4344859705e20bb4824841502ea1a5c380867701722e0c89082fd14ce296c2d68c2682eb05cc0ba80f905fa2f3a20ac0cb046e07cc0dd868922ae437c0d1806113ee105405c42f18b2e18f40dd816903e6032c312862702f2198417885b12092448417e8a670b5a105c5ee45b1a22216c2178c1790cc2165c065823703e618f40dd8689037205a4857915721be068c05f80610c4a02e433a86770dfe1c0432e86970d761b8c178867f20921a3407c817705fa32b482284230da3002403a468d979e2f4c21084228cff32ac17e8a4a8cc3165c065823703e618f40dd86890372455c4fb86d08b2f032c11b81f30c7a06ec344915722fe31d41768cab05fa165a31ecbc921110bc66138cb917360bf41388177002209720f8c67f017105a60f9823722ae437c0d180cb00c218940b481b3036a32cc3448c7d0cb602e433b87010d760bc4667904919e6336417e859509aa098c31e81f085e308dc06581f302d206d45e1416983e608dc0d180cb0c4a2ee40dd81b902d21a24330868d05da41248bf912105fa2e0c52d82f097072f7c2238bd285db06e40dd81f3046e455c86f81a31832319c176468da2ae31d48bf89f68d131a2415782b1195645fc65c4689a2ae31c463a917f0b5519860b48bb9037206ec0f9823722ae437c0d180cb00c2189405c86770e021a5c35d82ed209245fc20a866102e2004407c826321c22f7a330cbb902d2105433a86ff0d3e06ec0d1862505fa313c60944158cf21bf434686750dfe1a7c0dd823722ae31c43448c0a85db2f4463a8cab01f245420b4c16b05da02dc2cb816905e30bc46134169846e455c0f989f7016e05a40b58179215e437c06580c700c205ec0be8415088e44445da8b8f19921eac84a8c4104e200fc0f6825d0d7a1bf43278661002e01d41b883d30791105620a8bdc93ef447c2238c808b2f05e40f990af046e455c86f80cb00c216dc8bf8cd1183231d466683f902fa292c5c586bd0f561bf48ba8c0c85db2ee40dc81bb046e455c61782ed0b2716ac5df42ed977206ec0dc8c2f02d605e40f990af046e455c86f81a3017e030c0308625017219d433b86790dfe1c0437e865d0d3e1aec34686d1149641241768c2718361654130809b04e2029c5bd42ed82d205ac0bc81b9037607cc857823722ae437c0d180610c4a05ec0be8b831486453423485030a1e07342cb89f70b2616541768cac93ef08dc8ab90df00c2098c4fb8007208a01d22cbccb917ba27dc2cb82ec97072e745b987ab1705292e0bc8c1902f605f45d98b8b0f5642545258c3c8da308dc8ab90df0346018405c86790dfa1a3433a86ff0d3e42bc6388c0b178e1b443d59176985f05e40f990af046e455c86f81a3019616dc8bf8c1917a231d4655817d055e2e2c3d5917521b630f25dccbb9211242bc11b81bd219607cc065917f193130363308078977308dc0f9865b22ae31f486f81a300c218940db8cb305fa0abc05c8bb90cee1c0434b86bb179205c40088263199e33cc824917c8cb7189466791810cb52ee60bc823722ae))) (q (q (ReplayFast.packedGroup 6 0x302403180f9009610fc07080b90cee1c0434b81f302e12cf60da81670c56189445182ef167a2f345a1c15922752cde0da80bf018e059c31586251692012c281807f14cf132c29448a194ce0bf445185ad05de2282591c42718fa0bf434788a38c4a189c4514a6798f210bc5c049e5829a066a19ec1270679275e0dc8cd8884f09740dc84269147279420e89dc91432dfc63147bf885e2ff212ec25d21111ab623490288cb70bbc2d6463d8c4e228419488a284bb097432d84530c79196e313808d04de009c5d0463d84ba18f466c863d22be196c67145ad97ae10bc5b9442382ce2d842178b3684bb097484485ad08462ffa2d6ca65084743fc31e425da112059c12e8b3f17fa01a407685ad08a6108a2d6c63d17fd097612e85ad0d5a01bc22990ff0dc603b4066808b0f7e32b45c38cae8f7f189431382fd0f2a1f0c3eb8bd9083a0bbc63046ad8c7a32cc31e82fd0d5a33643138bd918ca0bbc20e89e48d5b189431389dd0d1f31941778bd88b5b059c3128b4918e231dc62a8bc700d203b417785ad08a603343d6841d0f4116b631e8c7c84bb422412e86ad0b5a43fc34746e382ce2da2356c45504ba1a3e0b3813b16d1108e21180cc84bb09742d690ff084f059c5b48141194909761e4845504ba308c07084268cfb335c0708c1a8cc332bc0708c12882b059c5a180e116c10f261e482af055a31721e4c3c918e1097622a90df18fa198412e815d17e62fe420e82c084bb10f422990f5017219dc38086bb08aa03041678271082a09740f78c648cc31154316836b02ce05045b4463d88aa16b22c9c43d088a45fc65542f184e20b0a0b3d08902ce0bc2211c08b011e2ddc2178bf887930acc62a416782ce0c9e22a8bfe85e3059c5c78bfe82df42ec32e416998ee4554620416782de036c06e8c8902ce05bc06c866082cf059c0b780db01a203740b486250c4e32246578ce917660bf45338ce30b2a335c226842282d305bc06e80d101b6033c0b381690c4a189c6448caf17262ecc17e808b0f7e109c06642c1864e0b020f9c179014505be857816f03e610f417883c905e210f42228423a222335a178c43d0882110c21f8bdd22fe1a3a0f9c16905e207cc0d68bdf181907ce0b48627069207ca1e4c175211107ce0f982f102de455c0b383c902ea275c65743c99772108c1e48cae8847114c66641f385e207cc8658c9e83e70bc40b79157010a01840f984230b2602e431e8cae884701842db8c790aa632bc6138ce7055e0f9c87c41f385e205bc8ab808500c2109c2c980b9195e19dc38086e305e2109c0b7915702ce021435681f3089a2e6c2118cd6884f115467142f182d218941788427035a303485a850d14c9109e21382f10cf9275e8ab816702d2189428683c98c4a189c6678c7d19e641241e4442785e2109c844463d8cee1c04371816f22ae05a4312850d03e7059c0428cf318fa07cc2118cd8884f05bc8ab8b8f1966059c312862718fa18f417e8cd90f86109a178c2f12111108e1bc842285e30bc486589d685e30bc484446ada2ae31f433a86ff0dca1ab2178c45508a629941788cce94cb06b465949d788aa3292178c44f08aa05bc8ab808500c20bc405c8cb30d670abc63e42f182de01b4178855304810bc633c86fd0db619dc380869702da21fc6178cac82df0bc40b7867d82d243bc4eb466182d2189c1a2835b216a3042178c2f12111107e87280b885e311544eb816f82de32bc0b781690c4a0bc421e850d19c50bc6178816f171e059c31285e50bba189c062845108aa11345cd8bb918c6335c2bb855d164629942ca832917062a7c164826a87930bf48be8a6685e3338c0b7c16f02d218945df850c85db0234066416f85da0bc40b78cb285e3189421f867c82df0bc417686b3083e333c3129049010a06b403080b90cee1c04371816702de0f243308ba919e50f261e9806f06e20f220b7c6770e021a5c33a86ff0cba06b40b3808500c22e6417e816f02ed2ea62118cd89733189482486608d6705a431285ad0b6e01bc8248553174231940d68167010a05a4312862705661acc1fc8cdb18fe10bc17e8b990f8603a406646b38d66018405c86750dfe197403b800704512e86313808d04d62e2e16580cc85e30bc46594b87885e2e1a330ccd90cc231f2178c2ed00c242240d6843d010a113c2298cc918be0acc05c86770e021aec15980c1018a0214216842f197a2e2c8af805718ea321405242ed99660edc17685ad083e11040428061035a02e41db85ad0cf21bf436d86750dfe197467983e108821b4443f855d18c90bb665983e10882021403081ad05e2107c05c86750cee19e437f87010dfa197434b86db05da2e840998075001200f443f8bbb0aba2ea25d0c0c902ce05a45d0813085db02140d68061017219dc3808697018a059c1768baa85e3113c0d68441010a018461880b9055e0acc1788c5522be2dfe2178b7e9863113c22086770cf21c0437e86970db630bc43f8cf10ab631925d0c1ad018a0214313803101e603ec137817702e60bf45d04c2f835a059c042801306f205dc17e82f0979302e4873812c82cf059c312816917921432613c37106f22f3c66b4c0d8c4e06941a48c1297bf42d46574bcf8c4a10ae047842a9793059c5dfc45521112ee62288ccc976b01b40664bb39726457c63c45ad8bca17742d64b9d80f2) (ReplayFast.packedGroup 6 0x1aa200bc657002d194e32980168c9f193c00b464d8c9a005a324c649002d18f606c80610c791af607c806321851aee27d90668bcf06942f346b58c1e1872359c08d20b1099e04682668153022c054454b8bea152a212c08f084910a60478428847f01b411f424180da0902137c08d04dd09a6046826884db0234136430d8c4e0c32246c5f7091913a631284e889d7189427544ed8c4a13b2273c62509cd0f2e03783ca826301ac09840a181160282053c08b014d15262fa85488aa317d42a8454d8bea15322a7c5f50a9d124e2fb8492891f17dc247448b8bee122a248c5f7092101fe034807e8c3f17cc30f46218be61882189c62706250c3e313830e8617189c18544ef8c4a13ba1e6c06f07990f3e03783ce8793104c1e44175811a05d2358c167222d1a6e307905e8d2f0e0c8194507809e141a34ac16716c91a3e0b38b608cff059c5ae467d82ce2d6233dc16716a919e60b38b4a8cef059c5a4467582ce2d1a330c16716a1196e0b38b6c8c7b454c039462d84e2087a2f3c08501ee05ec0b845d58a220fdc5ce419981b644220cbc1990c72065a2d6c5ad02fa05ec6de45ad9bee05fc72f4423810e06b417e842302e116ae12182c2884f06b403282ef2299028e04580e701450296045827101490f4603783d088471054131441f836a142a20ad13d0d350f2605c8627175e0d2219ec6ff0d290c9e07a812a847b00cc1d941758c4e09ba0b4c167169d02e60b4817501720f245f98be317da0d34316836d00da422c5f6915717d618b43148be7053609cc47d8251180102e60ba8bf902d2455c3d4842717ea0de42228bf317d60abc0b38b3f21be2ff460083df017208f45f140b980ce06a407080b90cf21bf436d83c30aa60c9c2db4175882a324c20a833d02e91056857908902ea05a40b38415047a2d7220ac16902ea105420f823d80da108c00f823c8b2706c406644238bca1754314908d0a96109c077806d0c56179c03f8155028e08f42468409084300d41d9441f884e18f40b38b5908460de4213816716b22d845b683df00ce0abc077915721be107c16788b704e22d140f6914b0d7a1bf436d83c30aa616dc22a8b68883f059c1b38b4e882b05a40ba816722ae2d240a98c6e858307d41114261817e03042864175a15e422420f816900da059c22a84270b6e154c0ba8b51195a304c2c98caf0cc232ac65b80ed00ce0de41ef83c30dae1bfc372845d0a2210b46588421195105d60b4841f084e455c86f8625035a05d463b8cd70cfa332466d82af00ce11041ef8c5682eb06b40b4841f08aa16dc2a9842722ae437c20a80ed0c7a0b0416782710b560abc17e85ad04c205d460f8c19184a035c1bc83df16f60f0c45b86d9180e1c040f686bb229505d61578271084e18f407685b70aa601b407080d30cb605d433a804b06f207b403f914b07a61b0c37083c284c30bf415782710c7a06b405c86770e021a5c35d82608ceb31141488b928b5b109c22a862700c6019c3838bd103722ed22d5c63d22ae01b46058c7918fe31d407083df00ce0de41e186d70dfe1b9422e8511085a31ec639842180a2101c03f42c182d2109c31e915721be107c22a85b70aa606b420a862d0baa1794314834b06d60b24846854b0b560bf42d684210582196c60f80d716f5196e07080d317250b06076862d0c560b0231ec4451495108615781ad0172108433c8c1f1832309437e837907be44e22d6c62700ce1d143e38773041e30f2210c2af01da06b403680b90cea19dc33c86ff0e021bf434f86970d761b6c210823d003e00b403f8bb507a6071c1e1867e8b57109c8ab8c0b18f227dc63f8c7501c20f7c033837907861b5c37f86e508ba14440ac8c7a882b059c5a4841516c22d645b682af087e019c1bc83df21f1107e6598cd902d2107c532915721be42346718c2301c210fc2d58627189633cc63e82fd0b2a07b43e884d5a246098a20fc41f02d109868a58261002210740bb441fa2ae1acc31e842709aa16b420f463d887a11145e145ad99c6038461144d580ce333a213c45322fd107e532915721be338c05c86790dfa1b6c33b87010d761a5c8ab806d18fa33c421082410aa615a466783df07850f265f8816702a62cfa19ec16702a62d42160c9e521c509ae034804f00fd097626a85d082d305a485741f38cf602e20b4c25d02d22fcc5fc81f30f52457c3df8b7683e72fa4159806517f202240d180cb0186189c2db8c0117fa154c21f826b22aa457c1378be716ee07a412381f284d72fe45fe843f019616dc2a9808917d2059c59f81a304d6035c0708b7705822f8a135cbeb03de0acc0328167167e02e433c8bf10dfa1ac40a0823b05de2ef20f9c0d7045105a60b4825d02ce2d44315862503e606d45a18c9283e705a40f9825d04d606f2160c1cf00961b4a135c16716a2054c64941f382d20cf412e4169a11209740d180cb018616dc2a981f318c2336c03282b313ae2f4c07c82ef02d207bc864823a82d3189c63b816904d6091c16490eb122107ce12e80c302ce18b431586250c4e109c0f9915522be09ac16483c9036a0674160865b168e2d0c62d42c18582228c0b5863c8793032c2db8553010a068c62585ad172e1a3c35a8c6519c633c412380630566035c20f41f3884e097404281a3017e030c0b383c9164606d44508b3705fa2cf45e28b4718c6)) (q (ReplayFast.packedGroup 6 0x41c8954f1b811a083472c8f2705fa3c6c69982491e653c9e7938e9505de3c527cec47d08c61e827afc08f09e6390a70dce1b0fb53b2e08882e69d3b096c20e8e9d1f393aee0ec81969d3b3a741778f5e9cdb10742cf4e5f9baa09e476b4e59811602346e88ec904ea3b2a721c46b09d938fe0ec819c9c73096c20e8ee09c37386c89b876c9c37386c3c84df19be20bbc71c8e870302372270dc31b011602343b69127040a084415085a510d937ee061802b026137de0b58ee49be3022c75c8e3d0302374a6f1cbbf0541376e2d1829e99e7022c0468dd51d76060471f4cf1866e1eb2676c3370f412f162228bc499d30a8400d802d0449339e0b5884e996332c47724cbd811632e665c8cbc99c7022c04682fd1c3605fc7364cb9997239640bf8df0997b32f475f4cdd81163af46ec81811c81336e015801b0249336619b907699af00ac00d85f70249334e40984b51085334640f84b510b1333e0ec836a999b1e6c25a87a49993076c0ce4cc5830205ec6f14cbd9c8606046ed4cb982f605f46db4cb782fe37ea659cee51c4605fc7374cb19c4605f477e4caf83fa08fa656c94f072a24f2655c5a9210132a612d82fe994b07d411f4c9980ca07ac3244c9381de0d9c1674c8f81f22f22645c0e9050e442a644c0ef190b06d40664c8388a60f3a640c28503ee09b263fce2b008639d263ec52f0a8531ee217842d1b712eee5dd83c098f3039c6df425f8b2a097a63bc275013a42648a34c75835603e40b84c7388c640a243fc04910fd31c627a819e8d070fc423c868300e931be07a80f91b511a0e341811498d3193432f4bc980c62f22633c1ed04ee451a632c4490aae0f0a631c0c1047e007c03f4c618b8a18fa62fc29501d2442a62ec4cd205521be191886e90e7079427b8528909306fc28a48378a5a150240dc461094e11f23e6c4f70c751cc641b808501061f343988187020e022462e84db103630f4424483781061f343988085030e20dc43984c70222206a62ec7cd10ae1cc23e6c089010a1f3426d884890c311ac24547cd8f9a13d431288608f9b02140438319060a1f32430c83710e617cc430863a98af16842e14c558b4218ea629c5f3076b0c7c2d1863a87570eac01083b4989f01741da4c4b86fa0eb2622d05f0bbe152a620c2d305c930f6279846b09192fce235849086070ca41814857810a020c600483797e6215c2fd88370c312ffe25a861897e72fcc5d28bff12561cc2618c3a309252ffe5f98bfe985f03bc29081b5205d2ffe5ff8528984f16ec2d3863e97ff02140418bfe984b17ac2a5854900ba0dfc1d64c23895611f260fc4f509d130661d1905498270b441734c118a7214dc01b4837895e20da606c3170c75302e2ff861883bf077c0e880cc98131294603c11f09193006088818697ff06fc0c24bfd895618625f9c085011213c427b884917ba206a5f8c15103352fb616485be860b0b541824be78112021c5ef4be3810a020c0e2818490df06fc1b548618112021c2d0886110de2f7e297859e97bb118c26e4bd980ca1b7c87b90a1001b43ec006823497af0224223823897a7022c07380cc97a3007410f4bcd86f6100481c4b4b838e2d2c04e4bc780ae43125e2c37907ce05be1e1816f00ed2f0e0c0809c977f17d41124bbd8082036c12a83f300ed2eee0b780748b67155c2d94bb98996149a5d9c09d169607225d7c65d00ed2eae02b910a8b7316e431d4ba9806603f407f83d10ac315842b285f0974318dc2dd4b9d852618ea5cdc4fb0c752e661c383850be12e5e04382af2171135604382af05fa1352213c2ef084e42b4119438187020eb21b2c3650c752e4e23184d6971f07ac19c90a904652e1e03581b701992e0e1b0863a97030fdc03a866716ff1b5422e4b7b80a6442a5bbc1b706b60d022c9c06b0b252dce15890fa96db134c0bb4b69803243125b2c05321892d66074805516b12d8617e81ad02e12d7618f85a305412d66148910a96ab06ec8164b5186e60f025a7c0fb02612d2e33586a0969300ec0be863c968f08d400a83c2968b11441e84b4388a20f3a59fd0a502292cf61bd8b3788a240e2591c2d505fd299628881c8949704b4521d0370ca527de1bd903893cb0dec1d649d78be618ea451c6370b85228611c909690ff11e408a47d186f60f423e3d09901391efe013821e8f53114c1bd83ca8ee70dcc1e1474583164312383c04b21890a7622980cc85330a7431b82988e03039c88546ff813a19b488c80728d8f0dec1d8418f831e064431d438187020dfc2f8429780aa0a5c885425f854a09cc0f686c704bd028e029818b0145175603085d484530194114464b80ce192a37ec1a721b5108e15784228df7021c8a546f9855245e237bc083229d1bd62f99030864f069c19346f3834e290a378c44110fd1bbe02c821e8dd70fdc81d46238be6188a03bc06100ed01ce030807280eb018403a407980c201e20b8c08502e108ce032823284bf021c12f4173810a05ca0bbc08502ed0f0e03383c2813b020c04e43c180ce0f021e2c067078908ee032823a846b019411a412d80c604b2095c0630255098e04382628c9f1bf432746db8dfa1bd236bc6fd0ddd1a1637e868484731bfc11c46498dfe192236ac6d50dd51b4e37986fa8d871bcc37b46ab8de61aaa354c6f90de11a9637c86a48c9b1c0432646578e02) (ReplayFast.packedGroup 6 0x96604a82590f4a0c043d08f5f0f361e7c04584a708c214540df847d020e065c388817b19b90c06045877b0e220c74387879b08c640a43d6425981261ecc04a82590e061c440b58ccd0ee1096604a808f0f42043e278810b89da17842668620812702546fd808f0602024c5cf8bbf0e221e94668879b02161e8427884ed0f3e117c2f085eb0bfe12ac24f863f0c2a0edc2ab85a70ada1e9a085c79b0e0a022c040808d02d62f7404d84191baa37240c3818504b2043c0858a43064d33467af87a102d63336045809b1bb12efe1808ccd05b62efa666ccf120ed2efe19b8ca8973f1c0c5cf87a48f8b096c20e8f968127022c04987c5177e32f618e870e977f024c5df87c4991f084c8934bbf9ebe1ca439a86ad0e491f163e28b9f0f8a18045ff8720973f0b6c04581d912be065a3e2c50f01161c4418e87c5199a1e6c0ec819d032e13d40838f9c8f8b0c74045870f89f638fa049c70f01261e6c7af87a10ef705ac8a4879e866b12bc41440939bf602541808601011e022c040808d0c3212bc41d82db04b632a476c8e9b1c263e5c19a8333012605f4647843f0a2d1c3e25a9023096a18642ff879e860302543b883010ef61f143878601011600ac00d8bff0f02049408881e51cae39040be8db48f8b18043818bff0f010c063b880951bf6022c0168f5f0efa435418087c50ee237ec061816b1d163b4417783491dc90c067af877d05b613ec387816b1d163b4417783008f8b1c3c18e875c812b0bdc70d8095173e219c3b887c50e1e0b6c5df877b1ebe1df40b5910c977f3b2c38747c58ee2180418e87030f8a1e045ff877a882f2f8465e82fd082d2e7e04a877510cf0c6c045808d0592376a1aac2d305cd025617b8e1b1d3a37ec01680950f2a43541aa870306c11f1604584fb0ebb047c0cf4703863a022c8194363820e067a1aac35506c31f1481184af0f790d5638a860106aa1eec5fe87bc86ab1d1c138808b003600b42fb8f5f09ee1f0c381863b06aa0d8410f820d06c634b404d8dcb05de37f2381c74704e2023c045801b005a16843eb87cb0446083c04d841d1c090266728817d1b59025617b8e1b1bf6022c0469031012a02645cf870b0e062f8466d8f5f0eae05ac04d8dd48e071c2c01690d506ce0d740a9886702d61d5c27984f119b61d443ae81570e0612d46714b9f805a09c400d821f041a00b486a8271011a3c545cf8f2504963cba5cfc08d1d9200b486a835b192640ea1b1c08d1d922e7c1ae8f26813302546fd82f71c3640c401690d504e2096c04c835b19260d8a5bacb750ec615e43b34b758b02161c43143638f5a1cd41b18417020e026c0c34417811637c465e4099812a18e4061809906920db21b1c7ad19ce180427984f119a10266138808b003600b41ae809905fa105c10f8d2c813309c400d802d1e3502566fd82f71c3609c474e801b005a02541b3835d02a602644338dd71cb22efc1b14867805a43540468e891d9e3b5c76d8d1f05de219a04cd03103ca0262433c2490e851c0e045808d1cd63e447ae8e151aa605fc124870a882f09dc1398e1e86c70d8c31d801b005a1684111409986ba0d9c01690d51c06105c7998098882f44dc3a140998116023404d8e0b1b9a0bbc70a40959bf60bdc70d903104e23a7400d802d19e6087c8218e3910ce3ccc01690d5011e022c040808d16ea168472f8e551e4a2e7c7958dff1e2a3bc474a82a70e221c0c38584170836025404c81a701f208b463550439c72219c799802d21aa02341ad8b750b42395481dcf27173e1c42799c25b1cbf1eb467386011ebe3346668861890cf38e472f825b10cd3c6e6eb821f1cb1219e138808b003600b45ba85a10e6a1da4111904510cd397e047808b011a3754770842f1dc538e6045808d06c23c6c71c8e5f1baf022c13b82731bad38e61aa83611c0605ac81d8e3917c13c6e1aa83611c0609c400d802d043e39640b58b9f207638e617e8cbc9c0709c400d802d043e4354045808d0e221c2c1068e591e4e0bf4696ce0304ea3cca679cdfb206200b486a8271003634b41aa8361043e33cc388870b1e3605642944cf39a5a0d846fd90311c7233cc81dc271003600b410f836106aa435466d814d1ebe1e8478d87569c7309c400d802d043e38e272ac20d04261d8a6f6c52f0a8134b66fd82f71c3640c474e8b751a5a33cc66c871099e72f8412d80c3069233c465e4be1811a33cc5f0817d02fe39525f0ccf3011602346d8817b1bd92e7e045808d1bfe05f47784b75811e006c046802d0c76176466b8bbf09da2f845ba884f173e1d5a5f0c01b005a2efc046870b0e6a2e7e106825b18592dd6045816b16ea2e7c0c08be09d3b030c0478349017134b666d8f5f029a00b413886ef21aa022c69687110e861e840b5809b20863742696ccdb1ebe053401682710dde40ec74e8d2c9c73022c046816b013639646eb82731ba934b6047808d1a5a1c2c3ab876902d638e274ed03b005a09c43778cdb1ebe0d6c047808d20aa096c74e8f27041e1d5a82ac08b0e6a1da467390458136083c6e8503b805a09c4377814d19b63d7c047808d20760d6c2d088471d3a219a81dc36d0646022c81d825b0e6a1da4673809b1cb2410e6e9824519ed40ee16d82fe9a5b02341078e5919ce096c7928d2d04923c52673cce70e6940ce27c81e1033940c604581d9032e)))) (q (q (q (ReplayFast.packedGroup 6 0x1bc73f8ff307da401273ec5750e82216c73e8d0a9cff15d43a08e7f10b539f673e8e7f896220aa73ec3d3005200641d6848700de01a46c88d0d9a1a0fdc1fc900c9a1b40141fd90089a1701bc0348d0d1a1639f41fc8e809a1b34341f08e7e9c7f00a400c8d1189820eb2686c0691a2234322bac0690a1e11642ba8e3f1a19002e36e90f7206e43ec005812c9c7f143c71f4e9587b236126b1c5350a95353e6b18d4e9c7f15d422c874100d23a5471f8d9a9d2b01a422c8e8f82a235aa72fc2b314b5373e1f28dcf203515d62ba8e5f08b201bc7478e9507f605448024e958e8238fc037815120193a3e1f283e70aea397c22c8151202d15d622c85751cff0f9c74245758192031c037850b1cfd15c62ba85df0ae13a2e0d38da69cbf11647398e5f029611647e887411c7d397e035806902c60f4c3a084d1090e397a744ce6b07e60f6c7e44e6b9f720f9c7df4e5f80de116472ccfc31caf0f6c7de4e55890e13425b4c0bd16d1377e6ef8ec302fe37d26efc18102f6377a62ac5f518a939062fd863e9c7f12e4256883c9c3f1d042684d1d865241da683c0c900521092682c211224d33e667c8d0719ea05f46824cf99c3e33e40bf8d1c9c3f06040bd8cf69c0736846b44d1b80de01a46b483df1ae1344603780691a220f7c685416f802a001c0b747ff80de01ac0348d1b07be344a3b2c2cf0b851d063a087650ef3373c3ff47658eca133c26387990ff21d341698e0305ca0814108820d1002375c3bc4e038fee1184252838d08f537c618c8e1e9bc716842a44ddb86360b241b74da187c20fb47dc48358cba42ec1e047ff80de01a43d1900f07f2364a3d1c3e107be36923cec5a50c751d966e787650e8201bc03680691b423e2c80583e1106a01bc034879c8ecb01bc03487650eb21d4c256879d881e1d323b2c06f00d2103c3b2874100de01a401480190f3a378c1ee83f707d20ebc6c1479d80de01a43758799046220143078dcc8ecb1e740378069081e1d923cec06f00d2103c3a0879d0192031c037806d0ffe1fdc2888ddb1eda3e043d18ef89bb70324063806d00d61fe424c8e971d323a3c3d1c505029230f23cec06f00da01a41ee83f71a8d1d963b287ff095220aa3b2c4a709661fe23a0cdcf1bb60bdc3d1876500da3e2c0358eb10f3a1f9406388350e820bbc1a38fec906b093480d47658f461e7441a87649bc71e6434d8e028ecb01ac0378eab00da3a643f28eb50ab6093434d8764906b376c17b806d00de1e7424c8f810f461f9406388350e820bbc1a38fe2906b01b40378f81049a403a3f2c06f00d601a46d08d190932364a3cec7a31bb620d4063806d05ee1f941a3879d065a3dea6edc7a31b9e01ac037806d1fae3f1c7518f75093220d682f860f106a1e7411887529b9f0324063850a9b97372c7c68f810aae3e3a6e5cdcb201e15648084dcb8ab6157480e47a3894a01bc03684cf1bc6186c6e58ddb0f46373c2ba85a70c0e18fa6edc5531bb608c43d1c5130f45378e06380c90a1638fc252861f0c1e37c46f183bf1b9d378e26784a51bc538fe0378fc69c730cb48374d638486358a70fc4f50335386e31d84fb07593856037806d07ce09347bf4d2f849634ba709c285059d352e27a863a9a7301b40348e131a963c741268d389a9701b4034824704a6352a709c06d00d2367c7c482451ea9382e12482451e61380e11888049bb7373c6ed8df18a2620aa6edcddb1bc7144c3ff4ddb80de01b42c183bf1f05375e2d285509b9f144c42a4dcd80de01b46e44dcb8a261d626e4c5350ae534b63198de28da3198c36e83e10da20f02679c2a70451192e325823499e30c5c1864ced83d6339e15a823499c70084014802f006a11bc2474c7788a60f2a360c0c10b6d1a761be842a84eb07fc86a417185fa09d434e8171000a004463b469d8d3a434c360866f0df6001c04e4c77854a31da66ec05b075e0ecc243840e99b707f41344cd181ca01fa666c44f07161092625c627062a18ea5dfc52f0a7d2e7e2e3847c96f713e42924b498c6e18d40ce8a4396f6066a3e2c5350a911e962bd852d0a7d1e362a5854900ba312a3bac09b08750e9e1cf83a7006d08f600e823c8e2b083c15e82828c430cb41a84419898230f2054c05701510d8643380928217022c75d40938126042c3ed879506c2024c3ca802d21aa02543ba8dfb0186022c38187150136373c70682ef0692388a12ccf9b1c5609d47d442239ee2043e2168f6a8217024c04a810b0c3e031430783010a061f3c3eb85b70b523f72085c4cd012a40aa049c09504b2088c049810b099a18843c680c50186183c3c485b7069216a419b8fb68217025438180c3011a042c39a825b06920cdc7ca410b812a0314061810b09a605ac2868ee882170254085841904b6023c087884e821733b4278808f02151066061808d06923e52049c2230e06024c04a87910e76026c20c825b10f11066045808d1c25088e0498095011e023420c879104463d7c42987c510f1088e04a809308321e4404686150eda088c2d088790b86096c15c8f9b04fa091c7ad42238eda20943c8802f003600b443683b304460e641078f3a8f3f14b42e8477b811e1dc627a84ea8e1f06945a447058c1e187a20cc259012a031406184190a0a0d2419b8fb28c2b00b486a4419812a187c180c0c50186023c2f0850b09dd) (ReplayFast.packedGroup 6 0x347e3b082130e7902c60588d3704923cd2058c243048a357a055c5a10b4602ac0078003016202140448083010e1134212803500420df41c1822704d237547648edd1dbe442c62f80e51dc63b5c68f83d5049e01dc32e90bb078634e6299859e9a3715742bb87309a2f11445e6484d8b4616845f387828f17168c3c54839811220e480f884c9a23084c1404d0d820e0baa685c4bd0a4133ce0f08b7a99cf181431f4cb78afa083c41b46b380620074112464b861a0c4c18b86b2838317b42b94165969e05920b7c16f0c95029637382ab21f611740e080a50589305e22a81bb0a112e7602c812496d30e6463e4b4b96d232dc763482b89ee12323ffc0ef0a4d1de61f0838e8d571aac8234707a0820a1482546eb8d56367c3758da28dff2ae408888c48d573a246864575807615d2345c3f70a221172343c0e50e0d19b623584e88cd70d241a3862d862a41022bac0d10dfd0ef61de820d042222621dec87b042622321ddc5a3059d0ed627c83b4877317f430b432785a61742178c55d19cd00360358069001a0bc41938d17001a1ffa193c06b07c20f9c7574307830219b2133c46308f508be1ad85c282cf07ac679400d973a059c1e98029003234445ce800d02ce341c3bc83d300d2367471f8d6d0192031c282874109a2120c276422d860e099a0ccc21f0a9d059e0068e7e813b06040698b4a80bf020c0448e0e801b0bc41f383e10aea2e74355815700da20ac6858d1b013a3e2400683e707c20f6c01e80f507a63fec69c86871ea9003602f800d07a60f6c1f08c1707ce059c05e82971f560a4474d400d834e036407a819904920a9c32e911921ba430437983bf077a003204ec3e107ce0eec71a83e707c201b47c481810106036401e83d300be00640138d9100e608b4345866b0c5a0272116c1a701b200f407a83270de608bc11683b9077a31aa1ddc0d907ce0f8401e80f500da017c6f28f8907763d526f2c3e10192031c2858e329b23060470f43bb81060eea68dc3e107ce3c421ddc1eb07760ce41dc8c688d0f07ac34343bb83d6091404180d10672197486e90c1193204b41dd80b30469342e5ce83d31ada0bc41ed83e107ce3fea60bce59198120ae26083e707c20f6c1e9882b1ff52e7668582f096d306040bd8de4967f178482f46958d2a18ea3dfc1690c751aae59f80691a3635aa343c0bd005200641d7910b0f7e14ec13886870d56086259fc2f107ce0f847ea468580d60582178cd9100de0bc47e483f91f850bc617886851b211efe05e8029003243141d68179167d1a160378d0c8cdb09e404e42f182ae0bc21c7c38f07da0fcc804438f9fe20fe47fa42f19b2215d4037806d0d0a3c0477c82f11df60e3c336829505223bcc12280bd003243140378c1700d219f45ce84f90eb21164786466d817a0064885438f80de01ac74980f500da3be401e83d300be00a400c8df50106034470a8b690cda027413887bf1de60ce40f5865f0c9a42941c781151e1211dc1d64b6980de37d4068806d1df200f45b44e1580de377a5b4d11900e6093478742f18aea01bc3428d9116d2377c2ba8d910d0a01bc5b4817900da3be40cc86650d9a0a9c12480db017a006417880a096d301bc0358e9301ea01b477c81990cbe429401e83d3022a11dc41583931e112cfe23b81148d0b2cfc22c8d9107f20fb45b4857501b200f41e9806f0052006470a80f5034e07243518685022a11dc1d68ff49c2b01bc0358eac967f2da46c8857500d601bc75480f501b200f41e98029003240241f98e151fe201cc1d6865f08ee2cfa70fc1a701ea036401e865f0cc642943528115039211dc2878e1e96d315d4037817b1dda15d40bc8d9107f206040378b691c5d1efe00c87be9d3702f45c182ce9b2301a40378d8f1d361bac6c84e9b9d3613041e9802900320eb473f4e9b80de01a406480c71d2b142c6c9485b8e82216a73fc06f00d239fc6c18d8f07d6365273fce551b160f546cf4e5587be3a526e7c5a10f892e7605e8b83173a0b3a6b6c029003212141d64d6981b6092415382391792197400280729a1701bc0348e89208e342c1ee8d9e9a1701bc03490471b4515d61e98d0b1b9e35a473f83e107b60f942ba8e551fed15d66b48e7f07ca0f8468585751b9e35b47e84e9983de08a2747c2ad18cd3a261f283e707c2405a73fcd0b0aea373c6b483d300de3a241f883f71fe239fc7e14e8980de0f4c7e2900507da39fc7f94e81855a44025c7c245171d35a66e785751a160f4c03780691ad23a046c88d8f07d239fc6c14e819ad201a41e98e811b360f5473f8d869d0335a403483d307ba0f5c6c28e7f9caa35b60a485289ad301bc0348d691ada0f746b54e7d84f2426a735c3411ae933ce1218cf29cb300a400c85f70bea0ec272ac029003212241d64dcf9a1615d46e78e551cb2054426083d500d2359c1e9882a8cff0f2433f4e599a16373c0348e8e9cab373c7408d0a9b9f342c6e783ed071a01bc0a88e589b9f15d468583d300de05442608e6b105700a400c83ac8aeb342c73e857510561d040348dcf02a235c41ec8d669b9f0f4c72a482b8e820f4c03781511caa3a223f2c2451e7d15d673e857507ce373a2bac5750192031c415850b0fc939f674c8d0b1cfe39f403781511d113a666858e7f1d0301bc03481511ad139fe03780691d0239fc6c84e819cfa)) (q (ReplayFast.packedGroup 6 0xbaa6ffcefb0c3135b67808199806a00840cc4ae181823cba474c5330b521662458cf0d1dad02ae055808f1ada0c640ce80cb20ba07641a3478b8b8a3c9c57086270f1622c46ff88d309ea0c644eb88e89bff095c2098dff1df22f7c4674dff84ae104c5ef80ab011e233c54584f5063206740df835106464172458c78b0b8a3c9c57082571bfe336c12b8ee3082622c26ffc9af1e5a2bda458cbdf1a72167457a85a70ae11e2e2e28f2715c2095c77184130f1637fc77c8f551efe22744778213188222c27bfcef91efe2f7c2cf859d1a7214ac2d38e9b11d93dfe5ef88f09eab1e2c77c8dff0b8a3c9c57082571eaa2274477821304fa3d7615c85c29df313d477c4f5584ae104c77c84f109ea2f7c75588e69df3312c2ec84e89bff17147938ae11a6e02ac0bc81251bfe04447aa83991df137fe12b8413022237fa7aac9cd0136370a799c21316d11e2e2e2884d0f163cbe1678e329e5b084c795c09b05013c9e01882689c2b026c21c4ae19a6e2b8401a819987160df40cc4ae1884a07dc81a45c5862e38542e2830f208217b416f8ae111ba0d1a570c0bf01961094010837d218a0a842a48224919712bc46548e995fa17ec30c88e915c13c9619190769e3b41d42e14f1b840a154278ac3991e230444787c2e70b9e11fa786c5a70b753c262d48ed697ff1a6c2528d1a8b8b2ffc2e24f01884a399622785ba97ff170c142854b199a16ea5cfc111096a2e7c5ff4e4f9c9e39940be8dc69d5717ec5ff4e5986fa40d42124b0988e613a241bc211106d2bc625588da8b8b171446ec2c90b85171612b8ee30826171472c88dd17be38e450948e9894a12bc7848af091bb2bdc56e8d390c0a2bd42cf859d0a56169c74d8af90c3212942578f0915d9171612b8e15062e189c20985c513ae13c458484a50d363aac5ef83991df223a425388dc9df30444786835514393aae7558d39161e129c5944eab964e129c5864b0984ae2c245ef8f011dda2372584cb09155a2ca477488ee96132c2454988bb1c422a92584c257161238e44564b0982223aaa2e2c2571c2a104c2e28bdf1df22c2447b8b1502220e64786c46108fd2c262528b091e1313c42904ef997be3be4780c1110732120277cc8f7181623722e2ce15082617142788ef91df712942904ef99df204444788c0b11b53be67788b111c3f118423e45c59c3e095c2e28b091d873b0c5954e1f96662c3c70f88ee8b8b095c2e28ef31656388458845c58b8a239a779c1111de32e7c30c4eed88c20e6423d4ee9838a1452771c38308961092584c4b509562c245ef8b049c2b13d470a4edf85a611a42e84edd865a282a76dc4ab11b13b662fa8c0c9daf14bc2cc496d8b1615fc4b64c0d8c4e3032769c0cb068d3b3e00688068fbb00343ee4bf98bfe2fe2766c32305e53b262578adc9d8f12ac5824ec3894e2c4275dc5cf05c93ad6303832d0c813ac60e780cc9beb37d42cf420387160df42a441f7840607dc2a54eab9d56167a757c4ab11b93aae2e5847c8b8b2f7c2cf88f10b8a2ffa754c5351d353a8e0e281889d3b43542b84e9b8c1e15b2749c4cf08113a2625784b915691bae08883548d571aac3754e7f8b0e185a72cca8d17be2a2a70fc4611c3d395601082249c7f174c31d4e33889e16fa0b2c16502c538be1948a709c43044440d4e1f8222308a70ac4e90bb218946064e0fa24a2c42702c21d0a9d37fe2cf85cd05cd357e0af840702b534b60888480830707140c14ceb896612d42538ac6984333ac2888c209a3711f42e782e698070be46504bf9895e18620b8c2a902e12ece0698bb2972f06b45cb44d5835a13522eac0dd0ba91a2e06e868a860f037c1834bf58c5e34b2368c0dd0da11e961ca87a4858f038c16345b3889216ca213c2b3084d2ea62298ba88c9717b43254beb87ce39525e1c0431785137e23484de8df70abc37d46f981be1be237bc03b0ded19b6279866c97d306ec1a345b1810a18940448bf920922fd40438beb22ae2fa42d88c030bca177468d4cd18096334268fc5a30156347c060910b1bc200842144d1f8b4602ac6f0910e815721346af405f80be02ac04180890b46168468f82211c09347e2d085a31a3d3796887842508d60df42484d6da21e10941c484e8815702ac02f8083010e168c2d082211a3e37fa055c5a30156336c1348035084a113c2258089010e15c469c8730816315740b7405f80be35b46f280e90b4602240438f9f19b609a40fb80b09beb172c26e4de58b46168488580551a3e02140448ecc9adb017c6f280c1084a00d401085a3109a16841138d6c9bcb168c885801f00aa09a46b64de18c6e18d46c8c4e90bde41026b6c0870b423cb468fcd1f042208343c140ab8106021c0554865810a021c182484d81821e2e13480350849017e041808700be02ae3c585a11a22219202fc083010e02ac02f8d6d040a0a044264d6d8112021c0418e170b42168c7958d6d18be3e840258d5904a6347a6b6c08701123cac0418e170b42168c7c98d9101ca35b26c8c083010e022470b910b009635b66ac824f1a3d017e05585a10b4602240418cdb1b2209a40fb80b101d238c402f8e05048e347a058c5a10112020c058805f1ada3812058c5a1010a022407280b09b23168c0558d5f010a020c0448de09adb38841218d1e9abf442c69bc01f04d102c67698ecd0162) (ReplayFast.packedGroup 6 0x14c0504bed823e124a5c9c4c716530bdc8154b1f8b46303258cc213045d2c5e1969124920b084c1088904961328a41968aa29517084c108890c8aef26b42f18576935b09a48204097935a025c545910f089e2684214803504d20df41c4831520820b44227906b12be1242545c9ad221e113c2d78a8a95c316144974acb8426240a564c30f04ae167a546c323061d2a2e2148035221e09a406580c1042e18dc79743e387ea0fbc1f18ff093a30b4c117c2e9045e150a113c5fb06aa089c30c49cd89622c124e5c20d12cd26b633680969337071447983528c432e94246422f871a041c2484227820e12942464199838a188204bc0970852266c11385a10331089e1178227133626bc57b82131882284a4cdc097045e089c887844f0b462fb454685bf14260ae4196834e89c70af41a74227844e08bc04b899b2092443c214837d089e0e2c74d8e931342270420984e311d22bd44a885891575138e4748af509c626b24e0c5a10b75089e04b899b044e16848878429089e2fb40cc49bb8bc615ca113c99b045e025c8248413221e10a4227803500420e2c1be89a104d2089c57c8ed70b523a7457d4227889e03044d0910b044e270430082d3089e0c5420989bb0aee178c185832305e608ac2b849bb934226ec172821308c92706507897904263d4c7a484331c1126ee47489ac9343168c5f6499b812e443c060844f11df16ec469c3bb0b8122762348ae28f4b1184581478b8426084447d45af8b4616ea117c097045e18dc2d1910f085200d413486350b5e149406581e5042d16be11785a3012e443c214803504d200842d0822706fa0e2c1b8844f2092104c2d78e9b0f1622741cc88d313a21e9474989a091a7084c7a68f451e8e3ca42a283df056231942d986d30dbd22765c98b1e8f17025c11784290716443c22790490b5e3a6c2d185a106fa104c3c58e931efe2e4c4e087a513351e2e749878b08c623a45938ad5072612cc23d489783b206822d7c097082616bc5c988968b5f104c04b9049045e168c2d0842906fa16ba44dc52f064e25fa2bbd0d50aed16be5c985ae912f2c947558b188f172c5c565878b163922562d487c78c0618fa3c5c5a9072611647fe45af8f16270c7bf85ae8f17298457084b7096a2b223c3ce33221d16be5c98b2089c7084c6f6446784623c8a117c0971cca443a10bc347061d025e04b822f0b42347c2d18de1042e234c4d7809b15ee084c1108e08842f08bc2d18de1012e085c2d088cf0b4622541098c41114d085e10b822f0b46025c2d086370826119c7578ee30b42168c31b841313622f7c76b8d6d04ae169c74d85710bda08ac4bc830b05a6181c766446793562be44748af50c1e187c23382f71515119e7638465841a253a10bc097045e16842d18413042e3abc2d185a11f16085e7718413135617ec6094097845e16842d184131bc2025c10b88ef112e227210bc5a10b4618d410b84e3022226ea10bc9cd013604440c48b0f037e206c59440978826025c7bf82168677133c8154217845e16842d18de1042e22b416983bd05c9085e04b822f0b46378468f805f0c6e18d404d81111612104c6008437031213a46c881a501c20e2412b8cdb1a6e109469c827f0502049421e81671b5d025e04b833b05f6104c1cc8ed717be16bc5b48439086a085c63380d70f8d0cee78a8097845e168c6f080970c6a168444c811106762ffc4e7433b8f1617ec6ff409780be168c20989cb012e23a444d40978732168c17d8413022210e404b83991dae2f7c2d785a90f0e2da423f820b18ce1194233833a939716842d188e913953d7600f90d49eab183c83d4f27865a190a6f0c6350156378278dc0c1059e1702594c52516513c26169860b0ba13b1e17285cd05a2167c2cc82570b4e0c2c2e0832320e935b64d58f0913592afe7648aec8b9f173c1c68f1b05d1234625584b7157d22c617582e70b9e172423f853d0c2d1e2e0888b9f1d8e3bc22e2c5f31895138e04d8f268993132482f422f8f163d542e284e3045e234c771841311d2234445888cf033210942278f0c9163104c45888d2845f17146b685c509c608bc4d7809b15ee084c7ae828295c317ec30c84a5081108be2e28d6d09c61e2c2e284131dc63e3c4748f9115c208bc1098ed70b4e16f415c8f9381360a0a117c31515f22bd4307861f045e0c3a570c41311d23e447578ee315f22bd45458ae1084a0e2c74d8f89141d3e4620988b113553e3e2fd8f8f1827026c21c8c13071a186430b84a507de102455c4f8f93563e2e2fd86170b0e23fa757c09b1827084c76b828315e3169c479c2b90b81138e3c58f550b8a304c271889d112e35b4477489784260e6444b88f70a86172c296847b11e6129434d48978a86172c757847a89c717146b685c50f163d546098413112e3b8c313841315e23e2c18a8f7f11e223a42f989d711da138c30790410bda09d613a85729f173b8c2098f7f117623c44748ae111da1094307838b0ada22b47c4c5a71d692bc620988b11131225e7aa8af1112d3e061098c4095e33dfc5788a60912f3d542fd86190956225a7bfc39917be10e413b8b689eab13d418c8d909e5b129470f4f27873210e24ddc9cd073211fc23089ba9e1b358c846857098271e2c2e281111e1a18e460990409e1b3644274831507122b842124efb895612d45824ef98426))) (q (q (ReplayFast.packedGroup 6 0xc6460f84ed0a02023c7a6468d899a1a6a2c8c5911dda2c522c8c84d1e66270a12ecbf10a5102ae2c880ab0122078427c8319135a4104757819d003e322c1b781510a5102ae34680ab109a0972055c31901551a3618c8acb15c51646048859103c213e426685288b23024418c84f90c4e275c50e830c8aef18143038a1e85bf183c264425d9dda2c0a117c4631139024616f84a501223a2412e822f165615dc2f782d105ce041c77d8aed09f612322bbc0911d12097418c8acb16090b7e0488e8904ba08bc5958c0b16090976048822f1d12097459982df095e2c3a16fce89012209745878e89045e024412e8c0b1665097616f857704ba0244744831917f2382458042df84ba02447448a611df63b2212ece89012208bc18c82df0bde3f4412e42df8b22024634689b5012217bc16f84fb18122b9416f84fb0d1a024416885ef134a408c4bf42df951a0b7c3468aa1130626a44bf89bf0c02118c44d498393163e04506468d812217bc4d784fb181202443468aff05a20b94109898295ff26bc27d868d012217bc11785c913a926be34682df151a12d45098f81135d29ee82d836e945f11a448049a58a5e2c62346c68d09f62b94297809105a217bc58c89a5095e12e4517468d95ca02441688a7b0d1a2692550caa101212b96117852f01222b944c289bd0c1a2a8476f89c295cb02441688a7a95973ca4892498b8426262a546ca6105bd28be18c89990d7637fa4c1d02313052696605902312f51a3625784b51349024604883191e5d1726109859f85d60b9408385cd1fe21242048c2df09f608bc18c904104ae0c641868323224a190c4de85c9012115de2358fd085bf08bc7448319145e2be45998a8d0bde0b442f682df146e181c2bb8b2108c6167c3468c608aef28dc3038b33063213d427688950c7e2cc42d38ee30aed2a365178591845e3a24546425d9642167c630859104ba2c42546c319061a0c8c7074a2f845e0c645468a2f13aa270c297859f04ba26f2517c22f145e3e0451e4a2f9e6628ba546ca8d154317bc7e84a8d863226b400f830d064628bc27a819f020e0e6451cc6430b8e11fa517c22f144f26c41098c41142927462c38914938f15e42c38968931731f423c82ea845f08bc4c58e89145608bc4c58e89138a272c620422f931608bc4dac9c704263104517433f86464492117c33f0a5e262c4e886ad136a285c109860705a610742e88f7f08be2b6c27d822e93a314bc4df8aff1442084c30282d313a213ec51385d093a30b4c2e889d1144f11845724a1d86323e6a4d3c32d14411a260478688867f0cfc633498b9d12262c4d38fe906322a324e8c2d3199e117c11749a793162a8451389a69367084456549a7934e0c6451c8a1c934f0c6470489a713663ccc56c49a793a2269a6c8c4a7209d289e27d8a26999f0b4c30685d09543262c19fc5f306323f442f085ef061a410419f861e951b190c51cc323131d289e83c85e11fb92876892906f143927462538eec931f0bdc667498b98ce3a244c58319131e264c18c8e091c7228d24c9cb010c0a190c1968a22931f2ab47048a9c9317262c18c89931c1238e450e83190c0a4494546901f0c7e0c8c66d825d0b4e14ac296830d1472178c2b7425d8c0a44948a4898f04b9264e18c89d11c12264a4e8c3191c122a5c109912506463644186498f86460b44186498b98ce262c4c789b30c0a190c196897c931f38e45138f331416120e27d828109063f724c5caa1131e084c297889516d22a7c54389d10d6a262a546ca8d22493186630864506c6166a7f8c38d0a853fa630286071431024610980909fbb047c263848c9faf08446204c6786323f442f780aba08202ac6338f96815713d405584ea9fa313d418c8c1f09da319c763429d80de0a7253dc21305c9274622c8395086a31f42098213131a263c27d8e42931729ec53b898b13d213d4235821313a13f16620820d128521361cc82668ee3152402e821e867f13d419f835d18962d24060884d0a161dc27dcc44d221d3ede2f1907a984f0e4c259826697fb181461349a797fa269a7d5c4cf16513e862a585491f3f017484183ac9f3b3b1c2764f9b9f2e02fc0d98b489f2f0d1c1864f958c062b0a783c031006a11d25f8c15717e13a2618c8e890b423c1c2a582d1040a0b927c8c5a713813e3e71c8a209f1703042854f4d868e41727a4c44d08493d1e1c68de297fb282c16982e5041a252a2ffc5ff17f93d162d08d629e5f17ec3218f2986460c32380c5a10aa1067e0cd8701033d3c8e00f803507593c1e744904b0a953b5e17285c90c312aee55d857f0b0224f255dcabb0b162542744c5ed0a7226b2544ca89097229da633c0c318cd33ae0118eaa91a323446758e891dad2b4e732830a91a33c1c4688ad29e0f2b6c57984b1156d2b4e56984a916153b5e57184ad15791aee27d811f0d762eac0cf4ec7889a142a757c319135a066c0cf801f03ba442a755c30d061e02347324e9d811a0c3a74dcfe90a223c1a732c2df05c200da5c7c2b3171d38ce1be84249c1310742cf428189f60a026ffc4fb023e13142494de1883a23a26c8c2d105c935b62d089d689071784241905e9a6f15cc2b78d1f88a640e2633c1bb20b9167e26b85cb0b8e167c321836384ae2a32140c4c717d90246174828101220d8a609c20d18812ffe13c82ea8143) (ReplayFast.packedGroup 6 0xc7c84685730bc61c1a34ac5a10b86106418f8b2d113621244748cc90a0e106418f85a10d2923a62d085f5181a23a2424c2b9109232f427a84f9144e26bc8a08ae4935f168420c89af043a226c4248ecf063e15242f6853714e629624d7c701113721247678419063e16842fa904d1136087410d85071e5e19fc31d884908320c7c2d085f51136141c767821b209a0874797867f135e0eb41bd838d09ea13444688c26934b0be41a189a49137106418f8b2d0b4217d46408c0d1135269656589a4990313e427a862b0b420e3442485f50a9617b42ef85370702014426888d1079a309e3558c2697db06cc0cb46958bea134446886949093106418f8b2d109233245f64c07a21e02e25f6cb2d08320c7c4248bed1136086c2d085f509a22344603829f0a0e1a52603cc8112fd2fb6424841914fb168476c489b8b420a8444d854a934b26947da4a758a72407252cce650e0d26967118f691aca09342ba497f84de0a7a474c5a10542153c44dc53904dd212627c88d114c1191613782a0883319146e78849074216846b1805d0a6a10647bf821f03ea129444d8d3690933fa4322c645134a106235dc97f095612dc53c46458c8a1aec20c84a5023e30f235dc8d1083119160488cbd083212947bf86bb17da191235dc6bb0b4232f452c46bb812232f420c86bb0c8b29f47e788e9195110662d088491ac6373c3228f9f083232f44248dcf0b42358c02e821f0bea009c0168b2d1efe19146038ba10b6a29d2603c9af228a077c0ce4a5997423d342e14849997a191442485f50b42383c5308ca9083223a45598ab1149a3b7c55148498c8a32f42d085f51c1e29846548849180e2962707c627063226ba20cc11f083129d62d085c3216229d2544c107083129d60ef850d0a49296652e892d041a3aec544484990922932322c645197a3dfc2d08a591b9e358c1c682051e36390c0488a611d92383c81889c91346275422c841d086923a66038a75125a29a4106841d11d129660488cbd14c232a47648c0714b13c6e719844f1e35296652c906314dd40c68188c078652138c16a8c06a06329d45378a69083a296422c84349d9329344ca88499092449a704c20d125132ae12b8b2294e7023482048e9995623a48938a72995725d48188a74995326244ca89d313aa0ca46554c07925a25d41948ca89093083449d464594c232f47f480910b4221242a882050c8a449c60348498b4232f45308fe901223dfc596838d1f3e152c29b83ad00b619142d380911c122e847648849034140c619484e29c13382475d847aa03b16842a550118d821702797c08f1e5d402e0dd830c9ffb02ec1674ff18a1613aa7f4c5a11fd13f3e7e7907c9fd3373c7cf8d629eff3dfc62b4fd180ba15227e7cabb096a12dc7cdcad10b0225027bfccbd09f616847bf85bb1e9a3e7c6e74f7f8b42358c65e8f6593823d3636082ce9e5303041674cbd965a0c748198b2d197a3ca2799c31d03391dc62f681f90ee13ca60ec8f29165a3ccc7a6831d0b420b2414f821b04dd09f612d827c9e9b3ca42d08f4d023a087c01a8539075a1522182c25b06093d36596819697a300c45e84f338122168446e4f2f86fa00da794c1d91e513b7e12d8ede9e532cb42d0854b0aa214dc1d6805b032d3bb607a812c9dbf107469c4ec9939208344b54eaf91ba087a5e7cbcf0171383e8938a689597289c1968aca951311ec8938a88965b3abc02a8e0f165a373c2d0910b1abb03a46ae4eb186520d42707cb2d0b42383c2a84eaf965a1c0260fc4f508e6307c744cf4909d91e9611787a515d537362f18dcd1cc9386e4a3845912d538268938a5c965b16845968e089c1f0a442e14c27957a099c5664aff95fe309a705c32913b138265d580e90b85244649290b712212c0e5818d311c163c626b4ca8f065229726b0c1030be1357636085be9a0f403c3d19018999f13042944bf18372058a581cbf116052cb6596829118ad319e6338f6504aa3532633c24b049a3582492c32d066e2492322c63f0c8a180c5398329156131860328d68984f293419b89f898130eb429b854a96632cc42854b2d80ae2cb2603ca750b5229ca5f8c24f0486350a598c1cf03352cb618f85a10bea152c2f285371c352c666b88fa904923dda58ac117039e065a587c4fb08de00dc08d848c944f289c5544a8994ba0e4c52c49db8652276a53eca7d15062a3c2598aa894fb2a2425b84b514f90bfe19482fe96073d8c7058d5c95ff0cb419489e695cb29745348a6f184e2962565ca29142a281c6138a30954313e44eb40ff81fa03fc2f845778bf615da0ebc1d71d612a460d98344936b26d47b1824d1ab92a364a389550952258253dcfcf1c5610bc7ea47598eb2160442a4a778462414a513caa3151e309c5414a1d92d608c459649bf813e06724dac24b04aa350a280c501177126be27c863a934b129427c892a93071144207497f94ee12c454240ab812202ac0ed809109f214a24abc5e10915102e0a3840a913b02fc1a3489b8bc2301a055c091098202aa344c44f0d111646230895681572984055425d88c6118454840ab812202ac2f7889d113625fc2c884f909da341c12e497f8122208457e8a150a5e09745758ae3045e333a12ec70303c213e418c8c1f0a0213fc12e8a7a9137226c2c88a26913b024426685e320bd226e2f7809109f2)) (q (ReplayFast.packedGroup 6 0x6c69a82df1cc60ec42188d729a6b0314061850a9a47348c17c8d3399fe0d82691c86d003600b43d98d230fea33fc3ed876d044a0cdc1088d329a470cb46b24cff811a09da404c08d062e0c3a13bc315061d0256821809504ee21e2357c0c50186143213bc08f1b1a21b474a900320aa20241ca8d82812b183c30f860f0aa6023401690d50ae617b413b862d012909de01690d51a8e006c69a808d1aae091c13b86af1d0109de0468d5703de348c0458cff018609dc74786fb05f639aa821d04b208541662be876ca0ab00bc00d83b3083a3d7c4295003805e006c207900308193a5606280c31d29412e062802d0b6e08fc6cbcd970ab2351a821c767003600b411f8d47048e34d61128d349d57031434d85b69d5302346ab808f1b1a365c2ca88791d5221c2702c03500660b8a65ac5a313ad32362c3907c97b70c5c7554add8b4a0ea470249c5854203a4862483185b204241734479a0d614821aec3e1187507460e88ca708f2410c23c8153106227140e885f316d62f6c646803d01b601d432e90dd15ba32d41ae82f8a08717cc1b382f8906320c42f985f707a62342610caf904222552418c47903b620c40e8907c93970be465349c588f2074409e8ca6920b24144e589c488f3308423c81d10bea17cc82184b512c22c442a2c2110a89410e0e89042a08f43344ac5043a08612943188528a08717cc83e8b0aa02b17341724c2183a217cc2fb907d15c52cc62fa85f715da08444a64add835e3bb2379c0dd0de520f62f985f7157a044446448318be617dc571811111bd1b1e2fa85f70d8d1d560eb8f7c8ea73c842dd41d1894a18c42f9862f15ba20c43a989610eaa044425a888703a22562418c4a5020e18c42fa86330be618bc418883f162220f4088857d11be2c4c80a8b0b208616ec2da8b311842338280ac6310c5e074680a81d09063129431885f50c5e12d42c38b05106620c4617c5c3185e14a256ec5f30bee2b74571488b8222222a822c1111105410e31785bb0b6a075a56ec5f50bee2b742c38948a02b18c40f185288a0b18c42ec80c5135e14127b3cf771d4a0bbc7da43278a5e0c9a5cdc5f7063e2e6a1c4c38909ca10aa79cc5a50a953c8622a8c88995308c46544d4f8bea063c2d28baa9a7b3c846a78d3c9e433c8412482451e713c86790824f1ecd400e1d984bd075d344e030806300ce344a7c3c6350c6e0672798c035005a009c00f831915a53af62fb862509e618ea44dc04b11352f3e5e7837d017137667988ebd1bb13e1627d84909efb18cc318819a9e6306046ec4dd3830205ec6e94a499f5e156c7b449f594920cdc4fa40b1889202c2760c1a901c207c2121cec11e863ea41218f769d833b0412882471ec53b06798824b1e3114fe1ca853e9cc712fc82f4e539be63e14800855d202937ce6f98f7d0aae3e1a6f9c55b0ab2400a6eecddd02fe05ec6f94ddd9bba06047604e3d9c7a36ea6f7cdef1b5d39366e08e4d02fa398a723ce4502fa396a71ece5d02fa391a6f7ce3d02fa394a6eccdef02f6376275ec17f1d7940ee108820d1301185630a80cc9f3f00fc7cf503584aa01e2819c03f00e91b2e35286caa06303e40964fdd81f205ca7e7c44d0d39071e0d381c69d1b06a47464f9f849e01ca7bfc49909753c6e1bc8445078500ee01d80749dbf13dc6674ed9810e0a94139909c9d93013c112821f1d3716942a44a6581c22992734c6b30261388e74d8fec9a1707f486a4ceb88960e0c1e84bd997b20f0c0078015045130ae61584ed09d2153465ec37d1e91312e27b8d0a985717ac27484ed07163d221dcc62507712ebe18d8c2a974b168c6254855836642ca11bc061046d2086046808b05321cfa3f8c03d01ee05ec06c8173083201d23d7c44506f20f023a0c0f7034a05ca341c03d0d050d661ac863a877313d44eb412981b601da089c24510a903267648ba5197a3b2406480c70a16044c3a087af02a2129471191251db20bbc5d741139d920324063850b07721d042528ecf098a208428a811319d61fc2089ced9001a01b4034834b0f5e04a489282ef1a9a044c7344ed988c218142504e239c462082764cec914c23b241dc800d00de01a4257840f0ff13b263a08ecf1c8701bc034840e9c4713147674ceb9c721eba65ec741107932a616d82f28227044408981c781b2071c88d807499030f6c7fd4c698746378a5d7c06d1ee9216e16a85d090ab00fc64c8bae8eb331a403b43b990b632043ac83b910a93206037806d0ae2309e2d38e40981316845ffc3a30f892f0e2b4823e860f010c18342c785560b1a5ddc4fb1fb92cb60698bc28437169410d486189e62182052c6c90149195603186548017018c00546f387da010403a46d18da20f8481b86f3002600145dd4ae59c1e0242565cbff06a529f602d83ac94b313044154a278b6e16ea0e8c5210a52074481749af811e13b24d2c5e112ff178c08248e98632030c1a38cea9137039488548498a6e0e842a4417181aa05c23dfcc090aa11d7685a80b8883342fc32f429f853e13ec20c831f165a1d7234ac4290171086e29c821b0a9507de0fb826e853f1a542d084191ac6086c18f8cbd165a17d44248a7d04de0a7c28382f90f7d212634a85350b42373c20c8d63043a0eb41bd821b063e09c465e8b2d02f213d427c884912fe141c84685710b4e39044d248498b86) (q (ReplayFast.packedGroup 6 0x16842a58c570c760a3c1908f2506251c460458c708e171c2c25584b5105d1c2e40784af10290cd63858197037e1c4442183350a2a210a19ac33500451c4606280c3098213dc28685208e17204c385872902220d543d0470b832e076c0118cd314c116b604d81110311065e2d68023032e1c0e42385870ead065e2d680230e16065c41484b1095e1ff43818842832f022c0cb87290eda13044218bf910511c2e04581970e52213c39288128b9f15fc3fe45ad8e16022c0cb80230b5a1c84045819720461c422d6c5a11ebe008c2d690230f36044424085cf08f916b639a8f5f00461d442d68789103d1d46433801b005a044410b87508e4b04442d647219ebe1c8425587248f1312ac41d475180461d442c0881c8e6b008c04581971ebe184c39a87950f121c823cac08b0b5a0be46ec473580463d7c39a881f173e3bcc42c84a50f2313c429447898bfe1c92385c08b032e008c3858f5f00461e2408887908f133d7c01187890f2320642c387508f131e2445888328f1311846114313811e023418783130c7217bc27641d38046219c0e9476d969639323a5c4bd0a511c2e39785870e1516b62d68be1018a022c2ca8e4f05d608147a285b68b5b023c04585ad1c911c0e27b84bd186119ae89387468c97008c39f85870b021e147a287888adf022c0468b5c871f2dd40114217843e3d120e9c7eb0b0e1d2a011c21700463d7c4298879083a407c41f4023842e008c0e98825071e118441f44c9818a030c0478ff0871f217c41283b7107e129c302849e842f008c062802f07a2031401780232072183c83641d38046031401781d320720b7c1e841d3871e15bc26481d30c9602340618ba1042d192e3fa87db107e105e194912483a71e44046887901161c0c39d809b082e1f6c12d8dd502d6074c4294417805a18542f185ed082d074e381873b0136023c045808d1ebe13c44d78825107e17bc30a87db04b6386470b842d209e12940e94615862a29ca2b7c5af0993169c673883e882f43542b7438f8046031401783d086c3132c207409587ce0e3a011c0950046192a04cc0991c750c066f48eb702fe3942011c361018619ac180874b0e86132438580230e8e1db41a3832d011602341898cb90bc6055c82f402386c2030c17d83411bf60c043a5874309921c2c01180c5017618543b6912d082d1326264876d820e0d543a144c98e861d2c045802f0036065c0df88e9124a0d42180c0230186031405d861506c2006c016834706022024167821f0e650c061b080c300460314047802d0eda1abc18084c9204a1a6c27685190a1513263d38e390fd90c062a9857d0b061abc18080c50186142c2db84c91382200a3b6c3610046030c06280bb0c2a09340618347011a3d847bd87951da919ae01180c3018a02ec30a8361011a0d1c30f85e306020c4c286866b049a3dd2335c0c3018a14341a3874b0e861d1c1928fb286c30d84061808d19fe3edc3354733849a09541298f168c9702543b6825318821eca233c0c50b6e16f21abc205224d0b6e0bf8dea812b02541ab80c50186008c05d86151b92218c307864b0f661f6c68082db12bd0d5e3db809508ce02ec00d808d005a0b3c2d08d3306c20d5c820871d843e17b42a54467812a1edc233808d0e3a0d84404831106b61ccc2f1861f10e91c7604a87b708ce0314687871d0f5a16dc3998ea88e3b022c82f861f20da05440ab819719f21c72233c4670b4a03145134d0f8f6621d43b682f90c1608c468782d31d9a2022233c0bb003601fc23382ce9a1f030c1a0802d047e1ecc3fa87db10ea0c9452449bb9bbe38f2233c02d0036087c11f80c51f5616dc3d988790f2221d43b6820d0b52119a436d0d302ed218e061808d038219aa3dbcc5701291cce06285b7005a08fc6cb855b0f6d1c7638587330b061c7204ac09510c621b482c88750f66031406180230176023430a85710b4e07043358d331d6a1fd20e0c5e30381192e04683130c9626ea680c7b30186022c1a48dfb0fb634cc3fa8eb1037e065c20b873a90c702ec00d807f099e3eac755886299fb36b429e8db88603023c2f088ef060133ee28588ef89e213b2431c0bb11dd1b666978d2a812b1b6404a80c30f5a1edc2ad886310ea1e9c4388cfb19fa41ec1a34cfd90123e043c44cfb81860d2467d47d7818a16da3dbc0c50b6e1f5a3cac2fd0f6e0cb43ca47d7805a08fc0478d49011a34046a8855710e11eb62f1802d047e030c046866b062633ec3d688710fae156c19b8d4499f737ec016823f018a02342db8cfb19fa34042ad87a7066e1f3a680cd3f0b2a354267ecd530b2a360267dc02d047e023c6bb8d151a9237cc17787a68db3030c04686d919f6178c3354cfb8db2030c0468cfb0bda19aa67dc02d21aa15ca67bc17d03911b6604a8d231bf633dc36c8d1899ef33f406280c30d5e3d7c6808cf70a1602340478d59011633ec017801b05be0ec42188d5499ef1abc7af808f011600bc00d82fd19ee349469a82df076210c46904d018d5e0314061850b1ebe023c017801b011a0b7c27883b109da17bc5f583130f711b663828cfd035e154c033808f011602040468d991a02349c6ad844505fa0abc6a386d921ee42fc87d8c7501a605fc69481491a1d351e0478d9906f21114017801b07860f4c1ec83af1b1133f66be808f1aee022c67e860f005e) (ReplayFast.packedGroup 6 0x7c41588c51182e312211ecc3b0dc205b42a98c49047e305c11e4421887e197433390bb0daa1a2c6248c471a2e045c61d816d189a154c2ad823f18510ec61648041076210841488c4307da1acc2168c3e8d670a4462180fb1892113488784d317ca06942fb80750fe219743318ba7067a1a94029812502f229940b98c4701f204e45e0442185920ec42108b9116fa0a143928427972a3d242168b8c884303ec138842107da0f6c6658ee308623352210c4210866310a210c5f70dee05e40c08b9d08662eda1d8cc05183a22dc2198b78847b31346288c3b18520ad412680b0822f17d42fb801f0841044e2fa86330596168c5c582ed011633a207dc5f305920be4089823d003a0b2c07d80d901a2303c3a28b8481f7044c07d823d05920b2c2fa86b3186600fc213802500562e2c08b843d00e200cc00e85f30bee058c64e8769076232543b383ed0ed9045e21e81170296079c650872f8a1e1d5c64e4427822603ec5f785f50d6630cc11e8031084e06ec65144279796324486a8c59048a07ac21341138bb6176439985f50d6600940158b8b006600742fb81131886312422683b3187e10b461c4113847a044c012802b17161d8c21e85f30bee00fc39787690e3a01d43b6c6670daa30dc2684769847a01c4019801d0bea17dc2d1876907661032397c2cb0b461cbc670476988a616ea3b3c71d20651d8e06e80d9183a055c64e411382260b242e9c5f31805044e11e82c9094a17d43598025005618c42e9850f0a5214846448451089a10f4089813d0ec62e9c5db803f0ead1d8e01e81d10eae332c24c8bd48eaf03745c041138bea1acc079803121aa2fbc64e8c33192e326c62c808501ba0fdc1bc81128ba7174c2fa86b30bb61764082813d0e6b30cc5d687298e5207422e9c5f50d6617cc2e9872905f230ca394c5f50be61ca459884ab165608444b547298bea17cc2fb84a7095e30822e9c5f503a22e9c5db8ba30a22411a11ec2cb003a1cd403f82c90bea1acc2eb85d30be617dc11e87290eaa15cc201840505f230cc64a8ca118b214f4123894f12e212ac4ad47558062435211ec5a30b7600cc11e875188a60f4211ec2cb0e6a168c11e8159029e1cbc651423d8596007439a807f0bea17dc11e84088e8f2c4c2c3895c8e6b1cd45af473f89562b0239ac2cb0e7e1cd23a1c5f305f22d3239fc117006600742fa85f7076643145a9843316691cd62fa82cb003a00cc012802b0bee2d9c1d98b53085a10cc5ad8b35089a1d548624733825e0412397c0250056176c2ec902f03720412396d04512791c866578ca505411c76390871d07a617d42fb83ab19811c86164872107e61ca2390c71d0e422d7a394c5f313951c9601a802117e91c8638e83d3059601fc0288cc10e3a33941f78cdf02b2327238ec71d07d60fa41f68cef16d6056465346c780ae1b1a38ec3d30bea17dc1d58cc707f20fd45a98cc302b2325238cc5f50bee0eaa388cb8919763b8c2178cbe8e172f24005801307811c0e3818f431eee09146b847038e0609341238d308e073c641298d4283ab075429346d9936a2c62335c77104411426194832d13bd132628484c9019916b669e85ad0e661b62325c32d1c15173e3c589368b5b34f41288253048e35022ccc6051f2915be23385c289c30f841ea8d8a88cf03b41c7c05100fd090e1f59004842f1334281419789c23f3a0c6c01f006a0ec2085cd9d07ce401a011c0bb031a1684121802304e20b3c2338023031a09c400d802d042d008e0c681970486008c3b3873f1e8a08142b7866a8047008c0c681970486162c085838f0ade1ee43e78dcf074616b4530456f81860d1c404438f803600b410f864a821706340cb810b10e20c4e1ab8f448217042c011858b0486065c0c68c731a3a1fb43ef8c090fc5090e433818d0b42024c00d802d0e3a18520cbc0230b021da4085841d0a6600b42a9823f018a023c01785990b4e0f44729418d804606342c381970e7e008c0c685871f021d0a0e9c4f903b6299a0cbc1d30046168c138818d0b0e022c00d808d005a089441082a105720c5c8a08746831b1d8c0c688670126219c3c2861505a244d20c6c7eb00461d8c00d802d044a042c30980c30176022c04690d505f2090c16783bb0ade0a8439783170f960d041948df68217042c0c68197071e0c4a2d6c7bb09561ef21c7c01b0056049427a877b018a030c017838f2072299c285438f803600ac09284f5011e022c7c384ed0bd616b41c785e10ada169c72080228b5b006c0158125011613d404784ed0bd63e1c083802f07660cd42a5438f8a920e3a189c10b020e0cd4085810705d6065c0c6808b003600ac08581251f0e041c2b7877d0426211c2fa8ae50625065e0118f5f0e06042c0838197066b081417541978b423d7c0118f450aa2212c1d185ce831b042c0838023032e076c0c6811f0992334c7788812832f042c08380c3017600ac00d812519ae3d7c0cb88670b46079c27b8c0d062744ac3e141978e5206fc3be809b0311042e0cb8335004606fc7af83130e32042c3858515102a1cb42d6878082170c4c388863702161c6483085c28e33030c05d886703ce0c7c3884313837e008c04781e503b613c4275851d0626006c7af802f07660c843f187eb0fce1c641cc84ab022239ea190c3530572309c2e04313811e13b42f585d90c4a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ece01a80c107a11eb621f84411b7a33ac6dd47a7834e091472f8db50f4336dc3cdcdc30f2b0d6c5f44789857206fc03e80f08f0b40d46e24781888636fa3beccfb0a191dee03480ed01991dc60d482a904711db604382af21f51da61268dc48ecf31e4319c4411b7618cc6e14763834e369c0e78745828637023a1c55b1b8915362218dc6840308040fe8db1040a03040768db3053209cc3a184031b8a153467e8251120d1d0e01a90388e6b1014397d039018201fa394cb551b851c9606e80768e3b038c22e471987c20f7467a81551b811c4613985aa8e0f3d7403f430988060e3a116c309045a1c1a36fc0871d311b4e0a98db48d73092c6e243718aba112407186b919ea36d40ac81531b8236ac0e783dd0dce43dc1b883c28d8f37040ac8db48d73038c15a824907c202c2353c1b51b8519be0118dc48caf1564125816782ce09b60428da882cf0a9c032822902ce426c0f481ef1b5a09c46d8822d04da0c244d6463d9b5603c40d48b551b6d18ce0da845100de371401180cd036a11440f1850a8bb301e467a42c794b6369a004c5d9001218cc1634009801218ce12582510b6736bc160d08d1b5900561a68db68013155c1ef82ab01c61104033800907861b7c87b86c30da616342c785b317ce005487d40098556038c2ab83df0882019c0078009078a1b7c87b86c321f6163c00ac33120ed002600782ab01c61104033800921f61814198864280130dcc6dc801500120aac07185d9058609c42ab83df2232447436d8077046a163467a8daf0a7601441608dad04e6336c6d845d987be1b2487b8c6506e30dc41bc8dbd1e92370a2e9cdb50282051467a83e51b8114f62248ccd1b8d141609e84279b5610860d28da8882b05046da43b18a223bd21aece2f155d086610c89f3066e291a10cc32d065227820e8c9f5065a0ca44f1418b93e20cdc5224125951e044445f411398f639e207dc04b1d0610c46df404b8866010e2168dbc805300a4021804b1682044c0a48157027a2ce45b18b3b03a212645ab8b6700de03ea089c029169a012e02185f305920be4607804b02aa174a025c2c90be60be40218c0f02762f2c0258bad00d2074424c8c97194603ee0da84510225012e021814d028e303a021c02901f617cc2fb82cb05920be43a18043009a04d403f8125029e2f2c1e981790ba6069c64e80e10a22299435386d5039e117464b843f1dc6326a023c37318c9010e16485f305f22eb41388047170a2cb433786a5030200a43a181bf0c6217d464e80431796050c2e985290e6a29940d18e6880872cb433786a50302010c2f982f90bee069c5d98a650a1e174c26884070315011e16485f305f22eb4014874300d206fc31882cb0b460a1c1488cd1009631b46198a67010e07b439480470ba6050c20284071796086464e8c97192a018c0d380f5192203842208373055e31aa10cc159037e18c403f8a670b76328c5aa81bb0a09073e220851107ba11720d9c0210795062e2198c94822f03d432a4029876217dc07d81170366062c1438029059209c463681ed175a08640bc81cf17de03dc1a38c910df610545b042198366045c0458029007e0b2c1648219027e164c0d88ca1087a1cbc0f342198bee03ec08b81b303160b2c164807102c208640f381b51945086628e8ca28317062c38841b3805206cc1298ca68367303c06c8029022e0a1c63681ed007e0b2c15c827100e6197432f86b90cae08640d9817917de1bec0d2834f0c7906ce5e38c950a7a329a08bc2c9022e0d745c24117822e10cc21781b307630b241aec5f305f106ce31885d9192a326c1be835c822f1c742d186330052081415080fb0bee0b2c1648271022e06cc21081250042016c1d88b90884318c4319819c8367052c0a48133084206cc0bc86f7172106ce2fb81250032016c0d944219a162f2c5c28c9118b203441778b8e836718c40d982ed03ce2e44290844d0841045e5db871d04e22e4437b817f17f500a63638029022e0a1439287190bea17dc359842717111c663638029022e0a1439286310bb21d14217843306ba32fa363c029022e0a1439285f50bee1acc0148b910052045c142872507630ec4210ccd5086233021d8c6310bb20d767a484e90851045e621802916fa1c7413886f70bea17dc2178433187e30e41be83b300b62e9c0bf8be4805300a414881170b4601bc04586c70b7500a62108291022e01c407d85f718760f842d78c4d005210341ae83b1174e1c460298124876317d42fb883d0dfe161c396435d852230ec08b83b1084211041438c2d00c2176c0bc818b17ca0c445d380f7172e0d72014c291011617d42fb8057076600a4363cf21189110861488c4287630a4406e8c4286bb215461a41178592045c06c80d1180a22dc5bc41178762045c1e98421052230e462186c706b910861e9871919820f843884117876217d42fb82c9022e310c66088b7050a017439283b2822f0ec407d85f704e2045c2108763182a2e2437b817903022e745d84763850a1c943a2c5f50bee1ace02e83b2884317dc6028c3916fa1bdc0bc8181174e08f602d8124822f0ec42fa85f7052230e402b811706fa0eca08bc3b1052230e402b8287185a021c602806101f618c42fa85f70bb230fc21f842100ea001401e8ba7024a05e45f284ed172e0eac08b83b3034a30d4533837b047a) (ReplayFast.packedGroup 6 0x40dc331801519ea01dc6d781291b6615ac3c2423388861cd46e3412980620dc42234077802a33d42b290370cc61a4485083d30dfa04a403b8db3015e111a00ac5650d261b543698403080a36ac6df8db91b82012c00a8db3088e19bc2a6407787a61bf43b4823300ed04a612481290467001c11945658162369c2b28593835636a22b2c0b11b4e03cc09545058ad21702223c0b11b4e1bf4079802500560044066877b019e03bc6df8cf51b56069c0958655206e000c331856486e31e045e18dc684c70dc46df41ef80f20f4c81c40b1805607bc1318dc7016236ac2c98af11b6502c61318dc70f0236a40d280b10ba636f4223802b004a00440f780cd019e1d546d78065010a1bf40798033006207cc86986df0dba36c2058c0b11b76174c6de855319d502c61318dc7088e00ac012801103de033406787551b5e36a437e855d089202c46d581a50a0902c606786d318f21c640588cf48ba7104c00881ef02061df46e1426383de040c080803316e22dbc2db85530ac236ec13184470056009400881ef019a033c3aa8daf1b521bf42228505034a36ac3698c790e3205bc67a45058ba62f62223c02b03de1d546d7826f8f123712131c4251b7907be1318db70eaa36bc08080c10b2a09bc0f786b91b6636d45bb835b06220b3a0f7c1ef05e31ee46dd41ef9b7e1d546d7859504de36c431e81ef05e2157435b86e1088e10ae6e18379089a36f2137c26f0a0a36d2137c42b089a00c404b826e888f10f41e186f107ba1d1467a442b9b52021437e843d0eaa36bc03285d51b8e43ec87b8dbd1b8611446dd855d06f2174c1e1426384c6175435f90d304c616546d483230eaa36bc0818101005600c45b88b6f0df6154c2b08dbb1b8a1e2422381ad0dfa03cc01982fd0dbe05dc22284d3085636f23c4c011049609346d9877b19e91bee2db82628d7f098c2ca8da9035a1d546d78065010a040c08086fd16e22dbc0f98dbf088210fc6dd8dbd0ac233aa131c2630b2b10546df44478f1236c2131cdc70eaa36bc13185591b89098e6d481ad06461d546d7806502021bf401887891b6207bc17e84470df6098c6da82710b2a05046de8cf50d7e1b7c1228bd11b591afe019843d0849111e04286fd01e61afc88190d322b605dc224844709a636ec8248dbc8f1309bc67882688e6b00cc3d346fd8eaa00940158031002236bc15382ad1b6636c437e8b8b04d11bf66d782b50c7b371c2eac4551b85159603a83f91b8904a61248128802b105400a81cf1b7500566e1838307a614442528b7116de104438e84431b8e3334824801509ca36b43a8856503f63b2200ac1bf00de0ae46e280230baa18f400a45d59b8a0944011820507a601bc2018db919fa17546db878916a9175637c86c90db616342a987ca802b06fc15c8cf501e2093c5aa80150ba919be229823b802219bc3bd41bd81b201d2005c00b0781068e59b838306f603ec6dc402d8ca214a2013c01105561dec6d940119b7e00440de8dbb087e00b2008c7351b7e105437e87b3004e36bc0328dbf082a09b40d182b321f64474177823b0022195220ac0dd01c2105237ec553037a36ec37e8cf50f86100c6dc81bd1b761f2e67580fa8f8706f46dd80cb079d1ef663d8dbc8dfb1bf46e241bd837a1eca353c3d516a106f66df8441004e36bc0d186a71b5603846e181bb1b6e36a463782b305de06f23ddc6e708b91ece6e181b91b4d1cd63d98db68dfb009c6d7824d1b86009c6d781a3037206ec6d38e5f1b6d1b76137842b05f62db2328c6350b8515ae06f80db082b36ac3698cf48713036c7cf4127807e0b02013c0271b4e105409340279a1636c404390d5006a007c1208063017e049c369807f1b560f4c1c485690e6a009c6e38dc11b7e36dc158844301c214445bf8ec08713435400f80bf024e01fc1e982410aa6068c6dd8db502b2370424c8dbf08820f1436e903718de04b2093cdc51b8606e40dd81b51b4e049c6d541ff888236fa0dec0850ca9049e67a81bd024e371c67a80d901962dc45b7908d1b5a00fc12090d50aa6159c2b481ff1b762f146de83891b85049e67a80d91b521eec0d18cf5010a049c6dd855708920f9c32881bda1aa094c0fa8dac824f06fc09381bd010a1eec0658cf516e22dbc86a803503ea36b41e882530ad61bf40ff8447071236f23ddc2b10ec500b67718dbc804f00b401387b3019a1ee62288dc2846f037411b47b38376370a394c1fd1b6207d46d6802d004e0ac46e380b30e511e9e2b4875081670ac46e382a51b6602cc3d341b7836e04c23b1cd0b1b611b3e2268dc28b2703bc2c943cb87a60fcc1e5837b1b7102ce04385691b76019c6e280cf018202fc05d80b319ea03ac3bd8dbf1b5636cc22082a504e6094484d82c30d9e1b543b140b38ad236ec6e280cf007e0f9c12980770cba199405986cd1b661eb61528273058502ce6df80b30882110c6dd85691b8d02ce0778dab1b7e033c06080bf007e021c3d68dbb07c21c9433186a50f6602cc1578db71b862fa4285834b0a1e07323dbc131020235823d9c061084208e23d6c0ef1b5636fc060803f1b8a0fe43928553040a199433386c30daa371412983f90b1a1a2c67e8bcd1b811e9e6df87ad019e03b467a80ef1b561e9c6d787b71b761ecc11f47b781da33d46df80cf018202fc1f090331b86199c36a8c370a15)) (q (ReplayFast.packedGroup 6 0x42346d680b30ec5003e0078cf50012033c0128dad0672199c36a80071b7e02dc06080111b8a0fe40b3845c804b001c1538db3055a36c41428288800f00240038767001e00940788008804b001c05a80151b4e002406780c10176003c67a8dbf004a370c6d78db50f2a36dc1378e5e804b07fc6dd84431b86371c2b48076800f001c6d78031004a00542c98da6804b001c6d7826d0012033c0078cf500c2049c86c4007802a369c1368593004a36cc05780151b4e002406780c1001e33d4030823921f64364630865d223a001c03c823507a60efc2a983cf1b750096057826d002a369c00480ef1b56069c6df80cf0182003c67a80610472436432e804100f200940388db8815f002406080bb04dd01c61f08dc1179a36ea018c00f19ea42346d682531b8900961fb8078802b00540088130801300c46dd87b9006236ec0078cf5004a00246d78249002201bc1768db1054e15ac038865d0cca43043668e8105861c442a982711b5a42141e840719b7e00c46dd800f19ea00940048daf049215ac03880791b720f4c4fb407180820fb439240319b7e00940048daf054e003c67a82490ad60f84220874302dd00266df806d004a0ae40088dc50046033401880af1b76002431e40319b8a009415c80310a0a36ea018c553001e33d41fc80250ad600246e3844f1b7a05b43708667206900966d980251b89009e1f08724804b00942a980f3004a008c00885590ab6371c14e8dba804b36d4013879b001e33d40368daf049a01ac2ca8db705660092013c00f19ea009c12682530b65009e0138dc7001e33d40088031016236bc2b8807105da36c42ca8e812182197403c800f19ea0fcc1fd8db91b82345c6e140b1804600445da87b91b7636fc20a80b1058100c601880f3848236ba058c00f19ea00fc5e281ea8063009c6e3800f19ea004415a807105da36c42ca8e81218219740588dbb089200c2058c00f19ea0f2c00785d880e30ad40078cf5087a1654178803187ce05ba013c02300e1003e0bb8dc501da36cc0798daf001e0944160400f8346009c6e380f31b5e159c2b1801116e22dbc00787b71b4d003e0798daf1b8a03b46d98dbf006236ec1ef8441019e068c2a980670da636ac0348015034e06cc38e86e70dd21b9487b86cd078602c437c800f06f236e46db82391b7a01443948f2e8367030400881678a1e142c6e140f3806236ec6e28dbf07be11040768db3019e03040d1855300461b4c6d58789054e03cc0b341a3806236ec6e280230da636ac1208daf0ab605dc06080cf01da1e246d98dbf02ce0a9c22083df01e703cc7458bd882ef37140138dc7004601a4038c0110baa0332025c04f22b900c603880271b8e114c6e2802300d2004406640279b8a008c0348015004e15642ab8daf1b7636fc0258dad009e07d401880368097371401385571b7615646d785530096080411f404b9b8a009c2a985571b7636fc2ac8daf004600440bb84031b72012c2258bb482ef01fc63181b2804f009c6df4043855643ea013c6c700861cc40bb8dbb1b8a0f7c20a844900ce008c3698dab039e1b9c36a90f707860de46de8dc3084e113401381f0808705dc6dd8dc5001236cc07683df082a11242d380230da636ac0088571176a068c0218db9080e37040e786e721ee10ac1e141eb8d9e36f2021c1771b76169c2b88dc5004600440048db301da2ed46e1844d0085068e6e280091b6603b438341778f7237140118069002a05dc11d8db3049609446d78dad009e07d401b837b070e3b220bbcdc5004600440bb8daf15e236cc0768bb482ef1b4c6d584211b8a008c01386d31b5608ec6d9856b02ee1be46db87810cad05de0328dc5004601a400a86c90d8a44745eb823519da36f40f48dad0706013c01b4167854e11041ef855b0e3a1b9c87b911d168d002e22081a707ba1264005800f0e15002e1ee800a8253113c3bd40f38da636ac28887448017069c24c800a816311041ea8772815f36cc2b584530896371c6de823f03ea07f46d68db104a2097a03bc45107a200c61bd83830f7900966d381af058d00566d48dc302521d5405889a5002a36ec01284451b7a14f42b94025806236dc01580af1b660094008856b00ee03340588da70356021403186fd01e6456c85f834905f605dc2698260806302bc6d987551b5e02c46d382ef006102be3aa8daf0162369c0d58085002a36ec37e80f30b2a36fc2208db5015e195203bc0770c7904a603b8dc70baa004403b8dc70056009436080cc806315ac018801503fe36ea03bc595002a36ec3aa8daf00ee098c6d940778162369c3aa8daf00ee36d4057c2ef0f4101de00a8dbb089200c60588da7010a06ac07986fd0ca900560588da70b261d546d780af19ea1da40588da7002a0bbc6db86fd00ee154c01880111b6a04a46d9835b068236fc20a86df1b6236a4042822903d608b46d641298ad600c403b8553015e33d412480b11b4e005417781671b6d02be0578077004a00ac00883c700fa0332057c033003a1cba018c03119ea10f4012802b00220334038c07d0346370a018c071006243543b48dae80e301c4057843d006607ba038c071087a00540588da70cba43046df86331b8608cc6d78dc505de09340948db71b6a1e54078412980ee154c01280111d020bb46d8407780661ee41e840158f7200cc81c83d30aca) (ReplayFast.packedGroup 6 0xe1e1c384908e7712e42c289cc8e6f06ec0664735895e256a397d06914fd1ca6230811108f91c967e2899c80331c9466c80188a47130427b85228bf71cfc55c401994aa17ec00c472594023234489464b8c9627a43258337147d137620e846902d6137238cc2c701211c462c08ad48e1738ac7ea84331f7d05fe0bf86f68dfb1bf4383c707085e10b471247079f7610cc71346fd9c523f342188fbc8df7084c47e46f189f6130449545b381d2029a006c00d0b6511ce006847288e300342384387801a0e1a08cc00d02310e9e00683a68467003411940b1801a02c2004c00d00111ba60068bda8dbf003460844c9801a132236ec00d15a51b4e0068f2083af00340eb46d1801a2c3a367c00d1cc91b260068b8a8d8f00345e941df801a077a360c00d16a91afe006902e819b00340664037801a00da237c00d08dd1ade10985d28d0b129c23d45ad88f6171c30c453d8a5a3c22282c4cd125503262c38579128901a655e839915ad006673f8926801b003400c82f7003201a4064445b83ca0daa00cc0191d9e116c00c850488b7032427b800d03ca333a1b0c45b18d501a6266806880d70ed48854069801a01ac03481e502c5031e2798bf2817b398c25f85e1105501be2d28b9a80db0c7c14d401980de01a41b080c8801b031c006853d100e1d3405e806d00d2006434285ad07761adc10888010cb21efa35bc00d018e31043cc4685801a1e641028c408baf175c75340c7818e01bc03482f9099e103a29ec53d018f032406384cb1c86031a282c00d0ff2141460540c7818e3b3c00687990d7e1adc34246bf820e0d5235bc6012265141628284b70962202a282c7f909561fda063c6bf018e0d1c282806f00da00343cc832d0d6e187c3078a4910091afe31180c88d7313dc29046b780da01ac7b346a789ee1d2a282c7dd0192132c03485048d2707744df4447888e367c640900884eb17b42f185e90bde09d2342c0690d09111e3bc84471b291a4627d84928cdf177c2f084c3183119662d084c7188907d629c81f50a950c06026807e81330c0404c46578cae05fc0be8e608caf001c0bd8df88cab18d444b83ba86030c040c0817b1ba111d627884f708e918c6318852081ab035471480e31c39035606a80d71f4918f67898511203118ce201908684870f6412146179ffe40341ea9016814b110c05245fd862e0c2a2ecc0870106022470b45d79fc612647f645d588d22a1a239c6250be211c623984708a9f076c27c80b688e311c401b4421851e228a20cc529036a1482205c40b0a5108f65ce823d0a9d01ce210841900e506be2ea81ab034e06bc75f45d58baa06940d68e908bab3a3474345d382220baa2d9c08d205916564ff8a2d077e285a2c9c20d125915ae22a85be80e700f406c80728a9b021c15290fa874f16942a6821b074d0ffe31b8f4505db0a3c2e142c18c6e18e418f88df05da235418b88b907fe23c42c9856b11ea182423082d50581164e39b873b094a129c61788ea8ad70c7c1ff88f1062e0c7c45c863706ae358a1ffc31f0ad50bb618f88f7063e0c5c45c82ed07fe239435688de87ff2a2489542ed85da0c7c1ff88f10ad70c5c45c82d51126084417243ff863e23ac46f863717fe23241fec4ad20c50bb618f88f505da0c7c18b912b11710bb618f88eb062e22e446f8639020e0bb418f88df020e30f426288c9077e18e42358491071a1294138845908760ff41ff85830ae90bb630488eb05aa2394234856b11920bb43cf88f08ad712b4839456981d609aa2b3c5fd0b02185a2b2c8c70b02220a2a6c54d0a91158e2b185870b1629fa2b1cae1126d1536608821d0aa114f630982f88a0b01bc20787dc855f0acc1578f5a89c305ec758444b820206da090c3372249046608c8121006d0dc60d28370889306943f8400b81c2002a0e7c0e1039d111e1ef84e08857036c81a4171835a05c20bbc5d702ed109e22086a68253023c094403b81a200ea210c17b0e81006e017801a814b037c05244158b4619121e5c4c110e5006e00d88e8874b16144b6438b81ce2f1a1c3c05920e10dc60698cf686db06ac818436981aa39f219cc5a10b6a0f1c78643059c063f0a0bbc5df0bda17940bb42f192a6161c57b42ed898a30c2174c4c720bd0b1e2d18b9a8583174423d852b1e8d0ad63058ca881e3183c6e4908d1ac5027e03e809f01e10ab620887d1081d0a7609083a5091d09be0b584d884db17d43ce42638b4640f212fc5f70f99094e2c182311f0509462dd8455144d092631a8528815f0c6c057423b86320ee211ac10105c508ce3a985c2845b2f445ce4229863226b2100c21103ff40542a0404780ce011a004d05b001107f622086d083df069c0e441eb995a07ac1c9894283d70e64656404b850a012a0d9ca65214e21fa013c027088220d20d1c39908fd009618d802482ef2e641e6416f93b627b20b6c44f0d39059e10882ea808f011c2248658824f168c5a440f3871610a2077c0ef01e63c7c1268d3a81e7094c1238d4c81df3d646d282451f1902ee2d188dc816f0c7c0cd40b583c62ee2059c5a30b8502c6047844d190902be164836880ef0b54109830504b634440bf82e880e30e8c24785eb1bc5010e13880908063161c4ac40258b463af200ad00b1d8d00460dd850a801f037c0214009863a0db2003c00f1b5e00546d380070012))) (q (q (ReplayFast.packedGroup 6 0x1df425a88ca8213020c1b440c98baa2a12054c46904dd01de08380c680e30a1418840098012168c3b94031812e13aa016c5db04e900764dd855b003337bc6e982db1d71005e77d8abe8013005c00e80090b4201c42dd85c3144e11546798f4c8013007400c81d3003a005c0048091006241da004c019005a002400e4031843215e40e8402d803a00640e98030803b006400b8071003a315c2d085bb00ee3d3200ec0c9002e01c400c861305f202a453084a50eaa0074196802c8193006400b807100ef1c440f2863504a22ee2038c077002e006453084a500e20e92054c7470af2161c49c401d81920072038cc69074601c429c86ef0e0101de53084af002f006400b81d3003202a400b8c090212024403b9076821300640548017001302440118009063a13ec6ff811f03b22eac0d040b58b4217d482b40a9802e00640e987790061002605f80c103ba0d2400440779222161c10c40178032005c6048dcf1e8a02a4102822d00ee31044bc85ff12f501de03b8c130962229c2ff88a880ef310443e84ab1229005e00b801d00ee02d42c3899105a60cb489840b5803a180443d890712160c9c16986191d960b9c25280b480ef005c00e801900ee04242c3889905a63b2c4d58c4102c24194482410980ee129400b801d0c0221ec483890b05a614bc1738ecb0ba202d608388ff187a28bc4814077802e408c00ec9810b0e23e200bc61300ee0be400c801d094a1d540648c1300ee184c17c8019003a12943aa80c90442154c1e98119111a1d843af896f0b1a0b4c04d86c305ce3b2c7008107021204344a78207002e089c61e841b016a3ee4713411980ee184c17c8019003a12943aa8f810193088408c858720760324456411990fa247410980c98136380200ed0230032032400e4077823201dc6098019025e0584113cf810e6a259a0b0c1e50d4d04be09788910dd60bc2097c12f1f02253a097c98b0dd6223208cd02300ef007403b8587207622b479582e5224e095c168862d13c101de43e891d042601dc79582e5121e095c168862c8193088408c80c9098a1d540b0812f10f9058681d8ed6825f2474109809b1c0d046677983bd16d222b2064c9d1141d007651a8587124100660648119003204bc00e822709ee0582113cf9b003a408c5fc8ac30b021dea0b0c2270bd63104102901c8193006430980c90232008c19085a304da13dc0b0812e84db00643b1826c8643006419083f507de1e52190c01904db408c2bf858b123d0466136811881930a7c064411980322aec08c80190aca1bac00e426d8c260a7c097c0190191046600c8abb0032162c2bf84b72046247a00ec9130b02280a00cc019092209b427d812f0bee2c7a00cc119092209b427d812f0046006429a85a50436007479c8849040a1b442529023064109b6097826d0a6a124410d802315ba11bc2d28849075204bc13681190a6a3ce41028c4113fe2fe44fe4321a24e2762136c491023204bc19085a300320c5c313825f04da02ec09743218b46006418b862704be22944ff84b913d2071419044b9984e2682097c613025e0a7c08c8f45040a31044bb88a509633e4c15c8c5684db158c196826d0b0e2504834888284db23143978ace825f0464097826d0b0e304c4ce426d92863e0447e412f823228042c3879e8233124401184b10b46046427b812f02c3086c424801d0ed104be2c2858b0f421d0c81141198962168c2488023097214d410d884915ba16b40978dcd062e008c01b846f02321ccc7cb412f896212e42d6821b092214d456e80230b46212401b846f1e8a373c2d785b506862f3c30982f90b46212410d802302321884136848502c204bc1dd46218c72188204ac09517d6360c1f58d8e897316142c58967097229822d6c0bb09631de424884b10b5a1bc439d45ad8b0a12c41fa83ef0b16241c3ba888c8963408c2c287a08957026c0888006892312447a28205095629843d9858b096112ae24887a70b4216b425b84ab0b761aec7c489fc8b5b12446e7838d0b591e9e05d87a68f6731044fd44b1896225223d3cfe909211e8648e858b14011e7e489858512391e7618f826c8f3714d46e4837b1a6d1da623783a9823229621c3c3650a49007600e83a90ed221242fa80230a9217ac2f285df070d1e562c5857f12121dd444747899e52289a257c79b0f1212bc3ca479b896a12ac583858112b11e660a684108f2b2bbc2c0894c8f132b7c2c089488f0b16845134781880642346e4477d9db623323bdc93f095e25023b1c4b90ec51de62d08773984e16ea3b4c0230aa2152c1d486de8ecf141c62b416182c215a40af47638b1615fc4b441e78182032c0f347558152226c208447188e213ba3a3caab0b0224da388c1e514cd0e96388874717f20e92388c9c717f21c421d2c3a512cd1d4e06585b68e8f256c2c08b0c8e23184c2bc8746874b160459340c9874a03241d28711128500c60188a608e9b222c4a6474b94863cca3a2c0bf1f151d0e258895a8777008c36480b283af0eec35f409f83ae0334364809e816b132c05a85b508f100c601887430b0e2afa3a1c949095e2532018cefb095612d401840b58046132c05a81d5019917ee31785c28923298424887430b0e17ea3a1c93f095624f23a0c029216100b61a8834f037e0ae4016473f8ffe194632885208923162c2c284b7129d) (ReplayFast.packedGroup 6 0xb3c046817f0d920edc2da840f0e42054c62e86a71fb63dd41238f4082ff149c29084f900560e2c0ea800704ea13c431c8635011a0a8c36484530b6a103c390815318ba1a9c7e48f6d048e3cf2015c52703aa148400386390c6a10240f1845300560234066402b83c607943b240078a4213c41b0816d03aa0d8432887ff0a4213e43d586b90a4e143c015862302a6324c003840e8057075429381e506c219443ff852109f213c431c862b0d7218c428787ab20c2384c003840f02a6051c53d8009077616d402e8205068e18440fd8225073e046457f8cb30971001e13883d308a6100c06683bb00562e740bf80071c6238d471b8d03087e0c820bfc3a51d0a3bbc0bf8d9e874b10bc80943618ca2148427c87ab0a4e1024208845302a607940ea906107761c2a190c03d0ead04162f585ed020901b62d1806c85fb021c5b9425b8d4242fc07c81730457134c2814175951605764b8820d139d00be010802f074a05740ba80b90cfe42441b090d082eb18940108033006a412472c832082bb00841d281690a8200841d28627006a435433a815d124e08ac299415d80420e9401a854121aa19d431285e50bba189c2b390cb02ea19fc1e486610cee4124358864b05fa15cc2ad82c902ba096c4cf45678a8200841d28629005e16f433c824b12260cdc330909106c31b04371422b8bca1774115824b0ae60d8433c454180420e9432d453393b2249c1188a56874b189c03f80c1211e0e92193c4c71279097e29a860f211a34da053c93f0a66266410687350a66266410683271186166453c8541158216843998ac30c4e0c542b38ac713fa0904118873b04be26644618733014e026c003822d1bf9097e4cc88c30e663af412f80a70a06026c708473b8b3229e40888b931569159e3998567158514ce2cc80bb14f10c9e2cc8a790176150456085a10bea1ccc5618999158a2b9429985a9064e294213ec2bd04f916663998ac30e761ccc2cc8641065a27f239dc5a9158915063998ac30a5a24fc108857d0a811cce39985a713fa3ad453c82751eaa2b1a39ad12714a11cce49f89c113fa3f5c560427d841a09f2397c4c70d351ba610e86e88973449c45c410d821a12e238cc5a10b7633342278e331bc508d645c9141117d07e60fc82348e1f036403c470792760ca449646fb80ce022422290fa8b9f1e2c2e7820d13211bbe3c087c488cb11944d546df80ba015c322438584221bea0b5c31713ce0c6c17c82c1063e18e436f8697079e421c1c283cd018228a4010816b218a1c1c77346df943e28ec50383bf1246160c18d82f91f9107ee78381fa8b1b189c1a180b9082619842c686b08dbb0fe41ef8d748da33dec6be824d1fdd0fc627a83f08b0f2a342c346bb957a044c46a4587928e25542c389608747357c2a4411b8746046c2a446578cae3b1432b8cc51c9514368588f290a191a9e4b089650d5a25d21c2cb4319d60f341c284e68d2716a431f410b8216341a347c177210e152233ec06907563d2a33dc41d1ea119be47b811115f919b657d811111e9195608889548c5b26c4088889e8c4308446f644b3894e12cc49f46198c0a145443786428c2f084c2a043b18966413a1b5c3b11ea50d261a4836a81b7038c06d8d6a8c27177471f4601806a395225ec38d05e312f417845ff81361c522eac10714b1048e27981228b6719bc30e43d98c6e1952023c3d9008d11c606184708b5b402c28542f190c20bc2053c5b32022029a2cdc31d07ad046e2f5811b1f0916462d48533064d08f60f084f9063a1d2a07fc0ff047915ae2b5850a8b1b05bc32583bf03a1161e1c9904e8b0b051c207458196421074599457f8d0e02522bcc9b1137a129c4e4456588c61642275c4eb1429158e7618af889d713ac50f4509813626f2282cb2b11e2071455744eb894e28c2270c3bf04a512e647588d5094e237a25bc9830559111e5718afb077e2af2034c44700d112d65888af910362caa258cddd1c8e001a0c5c509031512be4d38a9a84ff026c13f44ab990616ea1f1c8c1073223120b2cbf102c90f5e3128d4a82df05bc19b89db1481042e08583f90f46364a121c24307c60f5c7fd83dd1fe9090e30b82431fee0f7c7f943d787d20f5c80444919afe3fac1f08fe488df271414d4447872a0e4c57c441b89d213bc31a8f0087f7118c0d143f19f3a13a21f7c7a90d550e963128c068133026467c4245874a09141fd83ef07ea3612089c9bb19f20f6c6ee800707e205f472240fb81f6044c73b43f19cb60f6c72e43a5848a0e941f883e91b3d0e966c583f71ff509161d2824507d60fb46d142459b360fcc80b40998132091400c43a98752350a20cc4190ab2156c7e544199eda155c7bc440b886638aa1d4cf6d07c23dc21d2cfff1fee0fe46c343699e163bac716870f1b150d8634b867e812b025422343218d1e19ec1ea867c860b0c141908e571ad50c9e12d859a864336841ea8d66862306ec1a442f189ee124c625840b083241fa091c46b02460df427642db8fa6138489542a187220d8213ac00920f90236046808b054109be1d3829e84bb037403a40c984ba0322091c46b1d1219b208dc12302361b7a136c3cd070a122a128c6270e31089e18d869283fb03640fe420789f214120eec033183d06860308758804f0f84013416181be1dc2097c0e71a9d046674e86dc821b)) (q (ReplayFast.packedGroup 6 0x1677b803f000a058a052c03b0cc61a941b8400582f2350c7ba803f1ee63dc406b83d31da2069453286a30d42446485f81bd000a05cc269903f081d01067ba80411dee051c01f82371ee101061c6803f01ae010474b8135082101067b88041027902860018b648083069c7b8803f1ee605e4532825b1da100fe7b880d707a6000c252814b029e04e477b8d431d2e018401f8f6d08023dac7bb86f30046199488c86cd1eea3b4404280411ec61b6421986f91c1a3da402980a50d823de2020c6f30cbe197486e802300823db40d3806101c2316462d808501f20db435e860d014208e4221843f1ef23dbc5d4838302ca19340f48037023a04f20b2c377093d0286379865d21ba1af4020800301423da47ba812788a21cda050c00306560abc0e3817902fa383414380a0807f052c77b81391d2e069c0a78d4300c23dc407080d707a611040fe849b1eea3ddc0118ed1010a01e434c90fb001e3d8c01f8e0d02fa3f7421784d6801f000c00782a91ef21b047b4403f829e350c0a58ef702723a5c7b880e101ae07f47ba81651da202141e980f91eee126c24e83b7024e1c3c32e90bb21ba1af45ac8f19007e064c7b7837d032e3f3c2728c2b19b9064e1bc8f1b0342155416e85d080f3350c88c807882cb053c1db840d01ad04f6001813c80f300ec03c8e0d0db2049e5ac870281af091c06b814b1ded035e06b800302ca2d947b581fb1ee1035e06b81651ed63dc40fd81bf0006316c0c98195024e275a06bc24701ae1342123c1651ed6000c7ba8f71060208de2168f6f089a0a320b2cf75048e3dcc11b8f6d1ee20f7405383fb09323a5c0998164848f035c26883ab1eea16844e084550e0a289a11bc0d700b627920bfc37b048d035e11b8f6d02fe0dec06b8247966e3dd211bc2371ee63dc41ee80d7014e12647ba8e9703722d3a074c03b0cc61a9407484991d2e04cc77b851106e103a601d86630d52197486e84bb0a223bdc09980e91d2d035e08f83d3046e3dcc7b884770006091c7b68409081e11045e38147026a383477b8e9701ae14447bf86d70f75091e08f8237048e1044430868720921bf2123c11f046e3dc40018bc70806383414b8ceb048d0a5e1e38f75051b107c0b24237890e05fe7b58f710006047c09ecb6503f503a61b68ed081cf051c77b40e58696350c06e808518b2316c072835906ca3da47b182a90db208da072c05700060a5c78c8bab18be0a347b18b031db23d6a013c4431ef21b4c7ba4011885e0df47b740039ee2009c7b6844102e238341908f7301ca350c0738ef701d23d8c7ba817f01820e940de8003027a3da41308791002104f6030816102790e967b880271eda11040b88e0d06423dcc0728d4301ce3bdc33386d50d15009e0138f6b01ca350c0b88e0d01d23d8c7ba817f06f62d142a98f770db210ac33286c30775009e19080e502e238347b8838d004e10b47b784110d2d05c61d28f7481cb3dc40728e0d02e20f2221cc6d5039d0fee24c83ef826a3a5a1e4c4331ed50c867ba83211c1a0e967b8842f1ede10cc65e8f6a86e30dc4768432182fe03940748d431ec60c847b88f75074a3db407280e71dee03a47b1844102fe033c06086650cce1b3436a845d0a1e1b6437c80111ed1009e0728d4300823db41b980e91ee21b6401385c10b4e339a1d2cf7502fe3dc468b8f6b1eee0e9470680e501d2350c36c8f63177a199421686c31ede33ac2a983bb8012163a1d2cf751a2e3dac1b3c4331ee10d862178e0c866b04cc74b432188563dda123c42f1edd05fe7b880c107a605fc7b983e907ba3dac4fb8f6c82ff05fc0608247179a3daa123cf7107da350c07281fb886638320eac42d1edd05fe7b883a91eda0f547b5817181ca38347b880c1085e38cc7b7413d8dca1a2a07dc13d01f501b68938205069e2c8c15c825700d904f609e8ab102e20cb451d4171827a2ac42d18f1c827b02ec07d411b82360a7a07dc9d31476304c4b9402b865a244a003c275000e149c07d802b0ad205c429086350a4e04f42e18367205505c634d83ef048904f634d85210c7218d4293873f0b86417c815813d0bc612ac0538e1303aa41041a381fa80571ae4003802b0a7601a407d82050a4213e40bf817116d219ba0d1c8b3022228520bfc1710346172c2a1417198fa2bf2015c6b9000e148427884f9005605c41c68dcf02fe091c3368de10cdd091e19a80fa82ff2bac1c98acc82e303ec29084f109f21ae40b88aeb11ca044419a41718d7203ec29084f90a4e06fc2d3833503ca04940bf811108c619bc20e902706a60d442ce8171087105fe27c81e5024a169c75a8a14805701a401540fb800e148427884f90d7205fc07d8069048e00ae4788b2115f2118c01542478d72148427c800702fe03ec12384f106421624108867c86432554449896502220fea123cad7128e232455e82110ba503ee00386b90756148427884f90c7218d429385a70d361cfc2e1905f2056178c1b3813d1926054c2558245014e07540a483470d12175c3259041050e091c37f80fa848f03ec3968211048e27a4064853d1501091e75a89fb0ba622920fdc64b0bad05fe2908635188a1ae4003852109e213e431a8f450b861c041c684670f521aac3d288c9157a00ae088847e800f148431a85c30a4e148427c802b0716078c0ea81e5000e09d427886390c6a) (ReplayFast.packedGroup 6 0x25ac5548b2f139209f4537400f8c7a406a006ca491f6900160618105006d000e0068ef700223dac001803b1ee201047b7842f1c1a0e2c62d837b00ae003c6a183d3000a399c01e80dd00ea197c85281791da203dc08a8477004500ee7b880411ede043c0bf8002801f000c03580b68007000c7b8800d1dee01047b7842d1ed610bc1c58e0c8007003477b8001027e000c0b88e0d1ee2015c0078f6a80073dd40018d43001a3bdc0ed8f6d1ee60f940068ef7000206c401d800102060014733803d00823dbc7b6837900ce02240b88e0d01163b447b880f701ba003c03a8f6b0cba0dfc32481e9006d00ee1f88502804704bc1d94003801a3bdc09d80019d2e3dc40028e6701ea01047b78f6d06f2019c0068ef70112000c217842d1c1a3dac1c58bab02f2064476881ab004603740718d431ec6055414382911ee63d6c78c8499000207b4525402383563db40068ef700823dbc01190e90df63dd40da86c708aa3de415582b11ec60a1c7ad40238356001473380411ede3db42228067001a3bdc0448eed09323dd47b981b502aa350c1d4803d00ea0394069865c801f01040ea400d80823dbc006843f1ee100360078f75004602947bc80791ed206a40078f731eea01047b78089000a399c00180a11a8600f406c81bd00c2198c15786a5001a00ec2888f70814302947bc80791ed2003c7ba81bf000a000c05880a101a20abc00681b902bd02867ba80411ede019c7b68f710142043a068c0791ed2003c7b980051cce03440bd8ed081a306a40208f6f011208e434f8a651ee1029606880a480c3018406b40d1801e3dd4068802380463dc2068c0791ed20adc0d480411ede02240028e6701a2350c030803d01b2035e86b81bc81a300447b580791ed20adc0078f731eea02847b680671ee206a40208f6f0112000c0708511114205e45e340b181c23dc203cc00f1ee63dc40018f7502e2383404586c11ef2008c03c8f6d00823dbc1bc8f7718ca43dc37381ce80f3000c045812680473dcc1e983e907ba3dac59e8f6c801f3dd40588023001e05c403c83a8819b1be40b086c480f33344706400f800a399c7ba80791a8600f406c80750cba0cf486e9119016e01047b780b11eda1114033808902e2383402b80cd1d2e03d40d3812b0472003c0dd8ed11ed20ccc2f340cd9eea02dc0b88e0d00ae02c47b680051cce01e46a1803d01b201d432e91190372003c0d28ed0801f022c0208f6f088a019c04480030472003c0668f6308aa3de417e8c8b1eb501e605b802300060e3a011c0b707a601047b780b11eda0de42228067000a399c00184071ee2350c7bb80e1007a01d401180790cba1a6485d90dd078610643608f6903521db47ad800d03723b4474b80f702f6179c0e39021025502de7b5801180820042058c0411ede345c11140ad89da140a020c041014b05c47064041808211347ba40419ee202b477b80a5000a399c05880411eda412434b84d3080a3b442248d42808301046a1889b0d0e02b400280b709ea443a020cf7100823dac0568ef7000a399c20986f30cba42ec19e84271da203dc0d2817b203e05ca058c0411ed60f4c1ea86971ed902b600180b11ee902967ba80a500423d22052ccbd1ed611340028e671da203dc0b88e0d1ee6000c862817910fe1a0419e80a51dee443c2698173015a06ac3418e970276350a052c0051cce3dcc76880f7034a06cc7b8406b80060c22029c05d081e0eb2020c37d1e923dd201fcc570a0e407201dc0051cce06e40da8e971dee3b440bd81ee802307547b84005808200147b5813d1ee100167b8803f1eda00447b98041000611041ee80050dce1b9488c8b651c1a00ec6a18135028e3a5c77b8499034e004a002c03f000a014c008806b081e29f2035c03f1eda00447b98147039e3bda029c04100060df47b78bc706c1001623b8f6d000a350c0088f7307ba014c0748e0c800b11dc7b680111ee60f7422080050a1e0fec05384bb0dda1b5c7bb90bb0dce1c743d783c51ec63dbc20c812902da051c280403f9ee2014c706842f007d014e001804116c900460358f7100a63dac24380531ed601040018bc714fa0044706406b89960012029c13d0083316c62c800500823834001805300d50106002850f06ce3dac0208d4301a23bdc05284f90a522dec68b83a881a301041b38f6b02f2001476883351a86143c7b880d11eed034e0d590dd067a08e435e8c7506660bec1a08f6881a306ac06883f9007610bc32e86671ede0cf436a8fdd09a61a7421e845c8083039c7b8800506ce3dac020814f1ee605e428781bf0a4e02847b683dd08820fbc0d381ef0932004c34f40a188062cf2020c0d303b63bda01fcee31edd009e54a857d1525002634f82bb0399001601f8f730012035c7b880050a22161477b40099ee2001401f8f730a223bdc0968f74800b01047b5803f1ee2035c00281331d2e0284220843f1eda3dbc201808f1eee009c36c902b001225aa050cf75000a00fc7b980a109323db4096c451083d0286002812d1eda02840d58ed0825b3dd40da800308a23ddc01180cc814300fc7b98f7101ae0f4c00080130cba028412e8d428143051c002c0411ed600fc7b98f7101ae0f4c77b8005080604d47b68e97093211040d380130dca073a009d0bb21ba0f04009812c800b3bdc06b83d31a86001405080a51c19)))) (q (q (q (ReplayFast.packedGroup 6 0x4447968102821f040c0788477064d040e59480f184ea251a073c5a101cd03a602085a101d2039c0538a03140a16a467340e984ea281a020ca010e4a2804303804114fe18fc2d389a08083280419686070b461904897834e801b1694020800d01cf373c7a280f106f6097a020c07520da177c087400d801a28b405d8aa700ea16947c485bd05724502006c5a50956039c020800d004603a4304860b142d03a603a85a5095603a4081852b021f0d5c80e41038206041615a89588207118442d40e980ea03a448d85950b06403a006c0750176003417c83570cb1039e03a804101ce03a64ff8941056a2b42073c0bb001a039c0208745011605641c7824281cf06ec1a04041817616940208dd71bc6087429b8323031603cc18b8118818b1d444e040418176003417c832303160c5c020901d0bda0c32020c18b062e0e3419185a5043a03cc2fe81190bc60e7c1d08023018a34b40c58267209e12bc11d88d8801b086c11f85a5000609d4073902b0c3e178c2ef901d0a9208140748041001a062c2fe80f3850a170a020c3431da616dc020400d801a310451640e988021a3a073ca1d146103962d285c2817312141d540998b42046a03ac9df00ea02647d58e391489026604c8c4113bd026605c820501ce03942d08099063e29d42a880578f7e015c20a40b98132008c52980b90952297a05cc099004622d408880b881cf38244c340b98132008c5298393013212040114099813229bc52989290b1641f204cc0e50b42212405c809881cb294c5358395125216242a2409981ca29ac04c892881cb29b44ef85a10b66294c3478a5f077e24a4120825281bb1a6c068c5a11b9e03c4200837b0173097c6b140999fae277a03ac27514dd014e28488de803308444b24001800200642788a670032168402a88ef0b42080c0294059936218b4787405588d63092029c01909e200047a48524808301c42de4019803216842ef8041098201d42a48f2301ae014c02c805480c316842ef8fa080a7010426084cd00ea168400c85df0a96152482680d7075a014c13a8f230bc60344000829f040a087c5ce815b026206dc67880bf09722bfc5e38cb880a70004030401980ea168402084c10032152406b8f2300b2014a030cddb2109014e020805300ab133417c40538b4200642a48041098201d406b83ad06f64134791878d0a96309426680d1000217d402980b90be20a7c5ce815b043e17d47028131005a2c7c3a9906a80a7168400c85490082130403a854b184a133403a904d01a200042fa8061173a05a40ad844b0be1006602084c100ea16842f2853900321efc02984f90f3a087a029c05500a5016626085a11d5e1efa02ac0750a6a05dc07982750082054408384c100ea133425287a508fa2bac57e8447083a3f02029c041098201d400c85e50bea17b41c0853502ee1334068800104ea014c55e88c90dd6281a029c57f02261aec46f803d8726414200cc0990002034402084cd0a7200f42d08551043a016429a823f00aa018407982690bb201d40bb80e500a618e422d8095144e051421e8d13035e006413a88c8803312c432b8cf9003232e437980dd0566435a029c05300021492072c5a101e6170c1ad86fc813300f42d08551043a14d43c485c280c301d414f403d8082133403a829f0082133429a805d04ea03ec02b853700ea130453e817701e614e40688001047e026444988f711ca232403085830079035e7e8854a8083014c02040d180ea014c00085a10bea03442a587010bca17b42ef80510a460e02068c76700eb014c0008bb880a71abc2d080d100ea014c7dc80010b4217d406581bb175e02e41da8c570572289c7a283ff16b20a14187827505f22bfc658823480eb1abc2d080d1019601d43a989c080eb168403a869a80a7014c2868c5680a7270413087790d5e3e442d085970d821d4c11e8f45051209dc06b805304d61bbc16f85f901ca22e452e86eb13cd03963238337143e28f451484dd1165014e2cb87531f721abc13086c1017208f406b85a10b863d146e781b90bea039428c866b17a2421423a856100a503967a280010b4217d45c1822d02b5035e0008ede81a3098435f4001800216842fa80d10a3e170c0729061051e2c7c31d8a9101ad03962d080d10b86147c28e85f506be0e1c06bc7190171034600085a10bea010428d82330b8616ec047875d06ca16e41478ffc8083168400385ba8003168400084cd188900062d085bb01a207940f181bf01ae001c265815502ae04fc2608f45190617d413a8a7501f6039458f823f008205a40008c55046205aa072c2cf14ea09d47a2823f1606161a068cf450b4227043eb82328133026406889ba81b31b2c16240d78a3e146c00340d393120ca44ca40d181f625841df8946818b129482f88d0816f40ec47c8213123902c63028461094e145470f85130c7e190c0d480e108860adc08b84a0814b032c06080c50d7d028606580c1018a075a045c4910dba3f7c1f38d7880f308c400140758a6a15245e680f080d701741d784c30d65018646f83bf1191010649d8eb1125900ee3e28d6301e201744f24023941a25340118fd715d9008e01182050081008e011803b1352168c506894d1ac640743808aef0482177c8368ab7210e138456d40419882283201ec41d200100ee4a68c131419008e13a8af28023) (ReplayFast.packedGroup 6 0x1342038c5ed0b4a0e9c07e8101074500f62f180bb007a41b417c403d8bda3a6c2f1801b007a417c26380cc807b02ec17c401b807a006a021c0010102270200dc001062e006c0388043038215c422a85ac80e30c5c00085a508a2142c2d680c30bc617b417083a71d361e6c347401b862e02ec2d2817b0a963a6c00d803d00861e6c2f1860f00e20dec68f85c1050a4102038c2f9000609d42b885a700e23f6c04f824b1f4d027e4918eb51275010e0bd85a50a960c5c02180f3061d010e05d8ed30f0900f610d90d4803705ec74d839f0b4a035c2a58097043602ec00d86e908e20d1a00dc01b02f600046348172803705ec01e85a50a960c5c74d839f01ae02ec00d86cf074e41041458b150672027a01ec17b1d360e7c2d280d70a960c5c05d803d00361b3c0799040807b05ec74d839f18d2169406b8097043602ec0728ed307a20d1c238803d0085039674d839f0b4a035c2a5831702320a140724117821e04d408b86eb110d05ee2f6817b19e105f600085b309f905ee05d8ed302f5010e2db8275047e010a0bdc5350b4a289a0bbcd5d178d05ce2fa84fd163d042e0858a951c72286a085c95d0176042c89a89b882170b4c50d40e984ea03ea03dc0a10f09017604a838d0b42040c045800100ba24441288319047641042f1905f094a045c2b2847a80bb025402e88b70b42040c045824102f214ec03d864b063208ec8208f310bc6087c82f827101d2085c1188e110dee353203dc5a10206160c32d81730b42040c03d800109ea140c08540958b42040c045807b0a9217942f681730c720c2c04a864a811701ec0bb808b005505de120800102ee13d428186d082ef19840b9c5a10f3a1e2201ec3170c4e00f465a4171842607fa0b5c93102d6263460989ea82d7168c5fe8a84826b043c48b4117821e2522081c50708ce154207fc5f501fd03368268f2305c500c601880cc816300c405840eb8062040a023c031008d039e0188c98819f00c4329409d80621922044c03103e1021e01881f2810b00c432740838062426a040c455083d01ee1e78c830956030446940798b4207da009ca23163a01e44b1400b86322a82004c00919a21a5c53d40099f92020c7ea844101d63c140768fa9019e334403d80811fb214441ee802b010a04d475284990016069c0098008810b3c147158e75010a2cb421c86728103020c03d80eb1e0a03b47d48cd102863a940d38fdb010a02041a5834d17d23ed2042cfa91c5609c413c825922ba3d0a041cfd5071e3efc668840a810333440a78e2b18fe027473a4077964e259c1188a2a80bf15f441b40439b9603ea01ec00109f900c613a804300621d2402180310f2e00f460987768087010c01e805f00ee2f8c3bf407780be00f400087830ede3f5c39e405f8086017c03b81bf038a1d6c021808501063b7c600874e80ef010c04280830309010e02180310e2e00f4386870900bf020c04382bd041a09ea01ec081007a01dc02f403d807a01dc41c8001010a02240438be71a7221143988bdd0c1e398c40b408180ee010c04280890102136c393408197c601dc01880850112136c3f4407780620214043807701021f5418187ee810301dc044808710ca02045ef87c8810301dc43280310f6a02040008be300e902060218031010a021c38983030e2d01de03b8317010200f402185b1010a020c65a84f109e61cac60080228103010c5f187230b462ff203bc317008600c404280830e2e168c75e8c010fc100f6021873900621fcc01e8be310b9010e03b80810f1e010c01887f30106000443587150ed5010e03b87b100ee010c3c7808180ee02040428089010e21dc5ef886b1bea21440ee826e808700c403b87f300861f6419284e30ed501de018820700ee024443280e680ef045c03b80850106379a08bc16b0a0501de03b85a3010a022404381171dc20a1c2e14077863e168c1dc8085010e01dc3f483030f81028e051852881cf1ed471c8792806300c4073816d899a2ca2073c031007b00f45f38876807b00044354031806200f44288077810a022426d403d80ee2ca42638811099e1fec01e882680ef2ca4263808501122f7480f880c80bf0214044884109be20b2018c085010600c42f98b2900ee131c011805f0b363004395407780ee2ca42f980e700be17142cd816d099e1c8c01e871a82db13d4279871e81cf0c5459484a500be3af442b82f70c32203203bc089010e21943ea8bdf0f921e4c3038fab01ce1a4c3984031806221943ec403180ee1ce427a831d010a02240488227174a00c42ed8bf7201611342644077810a020c0b8878f1802208c0c3816d00ed05c642b8025104505b61c680891c2905ae27a862518a505965038e39150505861968e2282bf24ec44981c512d50546234853c8297114437a4147879a421c6714129842204a209ec6ab210e091209dc24100f104ce18d8cb4825f0c744c7412d822222b2094c20d136d049e3f28d6a823712b428941178c4e314c04b84f51f710456296861682270d3c89382b9040a32ac14d410f8b422ff2003c00708f1040e22b82a08057040c0788483021e250449e84b3014e00ac493810301e2044c20b892e82270c7417b8618821f040c10380f08057029c8928103063203c4191802b131e24ba017c3430c4a00bc34a41039226040c71c892e8207029c441810f127a)) (q (ReplayFast.packedGroup 6 0x60a05fc029069614141a840a194e202fc014c0a10052025455740298052028605080c9012229c2050c1790141030e22c802a8053030c1a58a3705a609c40f084f90a1e05e401485a3175e0b2405083230f0e16043038c871836037c17a82f3034e0a9c06c81ca8193057489340c59be2004a04ac97109e2025403880c382ba310451b409594e20d2c1ae84e3139e189404a80bf85b623c2050c2c10b46028205ec393005502961ca802a804f2a5c05e8a93014a24cc0138200814b14bc053860f017e02942a140bf87320e540b5861d005502f600280a784ea2a62052c211126500a60148262814300a41eb409580520ed2049c029031d01e60148e0e80c300a431d405d83ea435201ec615012500668a0827305fd004e00c80050026018403c4013803200f418e80131726263c19f8ad880270254015839308ee006401e831d03b20bdc1b7805d07560b2438282210482004c4d98f3a813f0c14015409580ba00647d5809500c227bc00c803d099e41b434d85e1153e2eec064853c812b018400c8fab1539018671c806081170e64044406180c2006448c8211007a02241c683990502282a030ce3900c20062041c32902250176002801984ea0174590801900ba2c840418395011340542a14083964a0174590852f005600f41758b690a86041c575838d098a1a42040c38d072a0bc4015405d80ba006c534805d007a02ec551806d865201b202ec029007a16845728a6900ba0c4c07d405d938629a42c88b24807b0174000827501022c8403084cd0d362c743058f270079020601e80811c722462040c27501022394108805d010600ac59285d30a5e2bac25e8542810716241004081807a0174266869b00be38e4512403d80ba00f44f78001153a3f5c49a407b872e00aa038c029163d017603d8071000a264c02e88ab1fae222202ec07100f601740888f8f20d2066476e84c712321a6c02f8a2480bb01ec1aa8a21038a3a8c834912b05ce2b2c191805c80f700f4038800500f32a7449a8fd713dd01c601e807104ea2a8a038c07104ea2c6a038c27511ca00f4584906880df071477483f50a2d00f613a803d145202ec4e18c1312c900f659484cd000a01bc01e807116023884471407197260014573403d97260bdc0388a0b0e0a2ba401e894a80e301bc7d5802b165212941cb8d2d0762235a037cb9311c22884375802280c30014511405d85a22774678897c805300a42fd4057825a283a020c27502e9005e00b8562805300a41668040805309d402b8029059d015e02b805d0bea00a42f985f700c22c4457186b7137901863178bfc80bb17cc3178bfd11bd015e2fa85f3005205d40ec8d0d1ef901563708088808300a43a085f305f217d41108c330b9e02dc1a3832d192100ae0158bfd014d00f62a9813a8017189c0058090805718dc31a8629007a01540158057070a14ec11080410c6a08041759127020e3f5c17285cd05a2150c1cc806100ba3ca403782831f2610cc2188f4f084a379401a8a4f04520f8a037c05712ed01861cc838d00ae0104015825500c2265c15e816a80c3015c1c2853b044218d401e859f017a124c06385e10a06187c0ac8d3a80bb3cdc31a842d0866170479a8283089e37944cb4041808218dc31a8629007a00ac02e8061196a267c6098a0280c318dc31a8629007a15f402a405d9eaa00f2020c03d000a010431a862902660e1411082f71e85015e31b803d0c5218d465a40559ada010201ec275140e00f416989a3226a03c201ec0bb02c900ee071808280130564004402fa0522cca006c16b094e2a62002c00d172600147d582f700c2187a006c00518ae03747b24005803600342f2802f007600142d2855104360c7c0378056800b00342ef803b000a169462b8103005e086c29a823f20be131c0778116807700342ef906c805f003429a85370a8e00bc0628e92805f00340178c570a8e01e44e0853501761d4c1a28094805f00342f285df005e315c1478c5520be000426384fc805f00342d285eb000a00f2006c5a50a960bb4017800100e2017400d80bb0b4a3a6c006821b007641b41cf83430c1e08fc4e085a70ea2001451381e700aa101c0404055a0da103c30d8117000635bc1268fda807701543c6803b18ae01ec277402f80e2017400084fd0b4a02ec02e808b003600bc4eb408ba0da05f430940718b4a01c430982e880e33a6c2d9803f0b4a3af400d821b0176000424284890d36051c11f850306861aac015864b0da1017600d80011d3616941dc80bb001a140c1a180710d3640ac02e839f1382169c3a8840f02a602067118ce702dd017634d805c80e3133c068805d807e02ec1a185a50a9601e42e1805d03a2022a006c01b00020032021c0bb00360be413a800506862bfc7d9403d8836080c27740058036086c03880cb0186010c01e80010b4a140c31280811ada001410e8a270bea14d43078472810309d4000850300e2030c05d801b043600f42d285f5010214d406b84730bf22bfc321408180e216940658a2680e300042d280a50a1500160dc80bf0436169479c85510c8a14dc36f8bc7032a0012021c0bb000216940218f45144e032c050856a80871694176403d807a16942f684210a9500f60008d350086000428187450b4a17b42a58e9b0bc617a400d803d00e20e3c0fc800102c6056c24380ff0772) (ReplayFast.packedGroup 6 0x4ec00b80c984260222008c01101b204ec064816a81b3004406c8079033e060c89b80f081b30044138816b024a009c40d817f000200a602082ea802300a403c819f00220464194806d02b2138c06c4121824202c2008c01101930e640b78016802300a403c819f0192004400b807b03a606ea008c079033e0004008419f8632091a064c50f049a0e34064912701af097c0c740c9840a1c040204029871a067c06b80c904ae00a40d8881b01f906d6080822f05aa0062014c0290369097e58b80b08193032406b425782f6051c35b85d3002e081438040d7833e056406b825f004603640008257002d097e0e2914301b1067e006819f0232096e16d80d6833f003412d825d033e206c0c7425da256168c12e425b801a168c12d912b04bb044419481138332044a12dc19f00ea000400b82eb04b3084407f4255841e095212bc15902d617fc06b42478c4e315405142339c72058a014c111005108be893819f05d5073606381db098a122c1ce801281bb08347c98c1301b9029e1aa819080e33f4c6b782171f8d006e00d81fb043e35aa00dc2331ae1004e0f28f490025003600d8017048e029c0388025001a05ec78a8022801b091c006810301ae06d671c80b101c90036123800d036a3ba40b581251a3506d601380711c7206d2006cce70b4e07344cd800c839b3ba4394816a804b029c03880c703b600940e68107091a129426281d78186144a038c1d700e1029e06880a70036005c18b822e832715dc0c985d084ab31f4068421b9f5a086c7d74253802e08ee5df80d083c706ac11d416183c622b447381611175078e108887d1c7222020efc0c3028d067e0808111023101e60ee807918e6034203cc4fb0c6a01e40ee811902d60ca432185c7205203420cecebb09b1028e051824c811f023c0f240a389f2005c123831901561294129819d0bde004c0f28f490042067c0518cc8833b13e418c8a73135a007c0cf80a3033a077c0f1852084a7005c0688253063210741098bdf05ca095c168904084a7093412380d10002005c0208b690de2056203cc079049b091c048424ba03e009a123c01b002e0344297824703ba0c64053830d0bde07942098ac8848f006c00b831901a2029c117c41d0a5e2b2208fc11f0a9d07860f09126836708bc06c409d813a19a20bec1b302f9066e000816d0176066c1e581b1002e3e040d141e182b2083406c419b863a041c0f084f9033509162b680e88487076c017423d8422005a11dc0f30eea05f211cc211011108de06381db091908d611a80cd03f2247211ac91f03ee28ca119c2171fa908be6098158845b07b4774422987a60f0a113c3d30781088e1e983ba80570f54015421f87be00aa10ec3dd0055086e1ed802a842f0f84015420787ca00aa101c3ed005507f61fc802a83f70f9c01541f98b0600aa0fbc589005507d61f5802a83e70fcc01541f187ee00aa0f7c3bf005507b6256802a83cf134c214401389d2004a0f2c4ed0025078e27f801283bb13d400941db89e6004a0ebc4f1002507563128012839f06fc1b54099800a0262075c39b01d5073605382e705a233c20e5c175038a04ea0e3c10b120204544ad41c1800a25645828d0500e9033e81b80ce837b1024121802a837701d4482912682df0014021413d827a00aa096c2d505a604b2091c0c302f502ce05980228237084407840b382d641a406b40a781660ae419180bb069e449405340ef81de03fc09080fa80df046c015402580de03440bf802502de004a037c043002e01bc0c381bb08d613cc2cf821102b901be02180d1002e05941a5852f024600ac1fe806e82470344021801702ca14bc26281bd02462182037c0a7030e0394037853e837b034418b801302de06ec05380e51cda0d8c83441bb802605ce35680d082df1ab40c34165817609440b7816503060484013416f863e168c0b78083031d05be71c8417025900a60e2802881a303440b98e3902dd005e13a8016837309d42c941b784ea15e20dac27509d5003613a800c836709d432a415f84ea057a029c27500a5004613a801080b309d402c40d384ea034a0d8c2750c59068e13a81a2835f09d438341ab84ea386a0d0c2751515066613a82c0824b09d4092419784ea35a20c9c275045d064613a8a1e831f09d4531418784ea2c2a0c1c275149905fe13a8aa882fb09d4449417b84ea23aa0bac275113d05ce13a8ab282df09d451e416584ea27e20b1c2751429057613a896a82b309d44d8414784ea272209dc275132904d613a8a30826709d44c4412d84ea279a08cc27514b9045e13a8984820709d445f410184ea22e207fc275125903f613a89bc81f709d44b040f384ea2432078c275127503be13a892281cb09d446f40dd84ea22ca06cc27512a9035e13a88d481a302ec13a8a3d12ea09d460989d4819b15ec01540c984ea00041cc8016818f11ac00940bf88ca04441de40a1848a00aa04ac10700d3031c009402f89ce004a00bc01700262c44234802e80532b2c7514017805223c400b806915f2044425a4069802e2cac03484c51622021e1fe802a80d330f40838355146d005e00b8aaf079600a4478806909e2005c3888aae80d32be40348f10802f028404a82fb069600a447888691656141405f8331065e2c4430284d30a2a145c31f84a5002e110c1a98c3d1062038c083808710da))) (q (q (ReplayFast.packedGroup 6 0x11e000905f0c1e18d40238037895600dc00a404780022ca402380438002417c30786350085011e31a807d0ec9010e2dd840f08a60ab201fc2190afa244201bc6350ade06f2012c027154a27c40a88aa6803b1a6c000401380021a6c31a802902ee18e431a82a30052004c23380148027000431c8635002600a434d846f195e02340ed84f7045600142448b29073a00fc76985bb0ea2103c0a08043006e0994020800f004a388c0b0801d03a1010e000840f028225fc82f403f80021a6c01f404180022ca40c585d7038100fe31a8a2680630d5448e402da0560002014c001091e40ac82f860f0f32005e0a6813c80270a7400b848f009a004a012cef5039e3d5a00bc051002b000482f860f0279004e02d80a080230014000400d9102084445d40018002010c0064001802a0044013800d000205fc0b98013010d00460068001002e009400980290022031c0ed8031005a05ec04d843708260792016c01100de00b402980e5071a02547514029802e00940098011005201a41c68031004a005c00981e300da0bac15e914305060604091403181fa05d411681468053003408382eb040a3d1401440138022003463485370025009600b801103b6031c04780990019005e0b98e3903210036012804108d2181400a800d007e028c02e8031002e449420b84d709b20cb419880d303720bac25180f700b10106006803f0146005c07e8c8f031d00fe0068017007e0104023403f804a005c02a805d08d213643028031094603e480f803f06620cb402cc06304263be404482e500920dd416b80cf0255015602e800d002e03f4029871501f500fe01f800d802a00340338015001a0174012817300a9009600881cd004a01e400a801700b206ba03cc02500cf019c892818e80cf017416d803f0b46044a012c017004a084c0528088804b004401280a3002e0684023405d802a009c02e800d0306005c3028643224e08440d7405d802e005409d805d0146323c0c1405d802e0054081813b004e339c2d3821311e63e4a02ac329031d00ee0f6851480630154018803b02ca004202ac0310076047c008403b802e00c4051803b00aa00440c7821309f60edc2e48ce703fe17842f585a70aae091202ac03b191e005a01dc0150062028c09d8133082e03f2018c031002a003402a810303060b5400a8011004e0b9c054810703b6031c246803b094a13140eb817e80ab00c42d18015001a01540cc80830201015616d8031002a003400b8011031e03fc11e8173016500ee00882d50baa0b9a018c03f002a005c018813b065e0cc400a81750276019c0088831008e082c02a803b06a606fc0e58edf028d00ee1088067007610ec21a8445021100ee03384410075015600a80110102051c0e580eb0a2d011e00a801101fa02240598081203e051c21681cb0a2d00c601f8017002200c4072821301660b94064901f0d5a0b6416b8431033a108c6884031807e005403380170022026c018838d010202941c88047086e110402e8185031206b40838069203e092c213832f06a60afc02a4047802e0054008803101020e44052809b007e1114216805d030a06b428b817f030e0cbc1a982bf19ce011c0b8405d802a019c0d4815f0bfe32dc107817f04523cac7c981c321ee1532018c03f00ce005c02e81a904aa1dd470a844101c20de4018827f0eda43dc36d823b0882087c11382230aae339a02ec03f002e026c033801504aa1dd470a844106f206140c481ad01ee017410a8209010a01e41a980f080f30aa407186fa80bb1dd47958f930a8631f4071853109a900fe01f801500ba4494013405d89c6449407d403fa24a03f200ac01107960052016c06f00a610ea00ac011017600a401f80410442017418a80d1002a00b411581db018e02b2016c67b003100567718097005a005202ec0b5025a44d4077405983ee0294129403f805216840088c09053e373c29a803f109202d403c805d0f3616ec2f085b51c66029c115805918ce0ae406e40b5817603f408780bb002e03cc7eb81168167076c063859e814f076c0f2407981f605740d5806e80db08340ef405981a2079c115841d202500a6074889501a1006606382428027076c06380128023004405d80190052093402c81e1023101660148011017601640ea81dd016a034400b804116d1016600c8029049a004409680bb05ca0814020901d0a56064a014c029002202ec02c80a7103606cc0b140598032004405d815d028e304c09a4029802202ec0d881a3182605f200cc001002202ec0cd80288023036402c807900da004416a9127016600640ac40b3a24e0b54059904f003206da059c01901f901e606c8059016601e40cf80d7023102ce02c80d9002208cc78880e5021a413a036c0d900b201b4059800d01af035c03a40b380da097406c406d801a016406c8119032e01b4059405981b2016406f8159001a0464036825a81bf000400b80110191016606c8001002e016468282fb0a1e0044194811b147204440da80de8237000400b8d050a1e05e4893821301bf0b5475891410fa60bfc06f81a5054a0b0c36581c880b3000400b801100b20004051801701a214bc12c854280b3004478880890202084c006805881b303640c18125002e046c893412581b2060c078913702de04ea06cc16b00220034013846101b20004342817e81b3) (ReplayFast.packedGroup 6 0x20411b8019004600c480684971d5900c624d84951d6500b60368461003500ae014857d0056169c2d7805c80573e04014c2d30b5200a453b801100f900a671c801100dd009e1699052801b00340078051091900060a28000802f005c0004023826e000200fc14d0001004e0a98000801b0524000400b8002055c00e40099c7201b40458068800b38e40064001805a01240208001005a09040a180a30272016c00280110026002c026800903ba027411087028027004c0058001005a04fc09c8143018a019c0528d651dca39bc0398efc802700b402d8011094a009c03c8030801700b402c822b0002050c0208071000b0f341e78033019604c2001c1dd01390006020802d0092000c01e80010022001400f800b0046004c0f58f3b016e025458b80468027094403380a5002602ba011c011006e00b2005c01102d205e413885a3058e02741d581eb1ace008c0ca800a8047359c0b481790aea056c0498e24803f001401e8003002205a40bc802d0442180413885a3058e01ac0f58d67003e2d64005c5751c4900160018011000a1804005401f813e31dc2df400b805a00440358028800b000c1208702800700b402d8001007a01240a7815500220eac00280b30046007c06080ed012209041e7802b0006028403b80c5073202a4005401f805a016c000803d009205546688011075602cc011817904d601fc00f8039047e000c03b83991d3e3bfc7128f3b034e084c5d940b38186001201ec02d00b6004400080b901760d54018802102ce02cc05a8e21143100c601684a5004e00f401840bb8172010401684a50482002401380798222221c446805780f6413a004c003005a01e40108057046a01ec0048fbf189e1c0a03cc2311c7201e205cc049005902d61aa8a2a8167236c40d88e68027004c6b2402b9f5a00ac7d740af84363592056c00f091902a67d68fa3069a3bfa017c697168600ba053c0a9014e07c410e8d74815335e47ef82071fcd029e6bd82171fc101e6036811100f10096228800f07a21f44236848a8017002c012400d80160032000cc5d000101ae0358000814b002c48840a380161632050c00b031502766298000813716cc00040998016086204bc00b03a1025600585ce8123002c44e408fa0da0002046c61d0001021e0058f96810b417c00040838c1e0002040c4c3000101f60058aac80f3002c45e406f801624da036c00b02d501a600588ba80cf002c1a1406580162a92031c00b15550186005893880bb002c47d404f897e0002024c4cf0001011635a8000806f016c1d540358076233a013c03b1109008601d88a68037002c013400580020cec002801b1f8611447e9401b80420014060826b003500160008005000200d40018065004200b42638c4f0c0208847de903904e23f0c04f83730286053c6688155009e3a847398e291e06089407a8049165a07a404e4035800200843828ca48043000400280011e7e00b42668021120a00b4252851280433cfc016827100423e9401a8e2901aa0a6401b8d6b029e05547398f03060e19c468586cd00060a9c2d54037849e00da01ac27119a200046b583890cca1b3412780db0e0a1eb41618f99054e32bc0014021800200b464f80211c52334414a8293006e049c00180610e0a08fc05c80350051008600082711e7e00b40228705059601740a1814f02aa119c03f8ea11ce63c0c7de801f004203d4596823f079a19a40018fc306e6039a02ec001005a131c01b8127000608fc01a818d005100de000802d098e00da00cc00103b6031c245839d0d36052c675801880b7131c0004059899a0002029c00f210e09b2028cb3f0001012e39780008077012c029800b004605ac0e2803b001600040b58e39122a0014507906d0c1e014202ac68d0001014e005816b1c72000448a80050d1a283c028ca110afa002c0b58e3904022452025c00b02d638e4504404383ee080201fc6211425002e00082f70002014c02a800100a600fc7d58041001625440028043129e23fc06681148017000402880531f56002c002804a80a30164029805106a901660008053007e05b459484a500b2016c0288e1f0045016e02c8053001600fc48a8e2110f9012e0008b29094a012a02cc00100a6015601f8fab00162ca42528887129234b403d801112b5014e0008005000205b47d58041001600fc02a80bb00b2014c0fc810b11da2bd47108b2680b300040b6803f120a04a4232881b007e02fa02ac0550176088202ac00104223eac02a803f07563cea02ac0011f560292029c0bb04423d0a028c19b001600fc3a6404d9a1239c40fd8e748097413c710807b1119011e0e3895b019a042a01ec07b090100de1d581eb1f79002e000831d0176187c2f1803d02da04bc0ec836f059a02448898b87000205b4023812f063a07641b780bb059a02440028705048208840058703007e0c440f583ab0696056c08e910b006e0da2005c001063a07641b782cd025e02ec0238b2919a2053c5f683d900160d22023cfab0001010e19f80ae80831c14000403f9726000201bc03703fa07d46c440379b3a07cc7fc4029879a027a009d0871f5a080c7d8400f8002076c27b822b20be183c2f185e1205613ec31c8635165200140238029006e054c0a086330b86004c0259041068601040078e23007e074201bc0430002417c3078635006d)) (q (ReplayFast.packedGroup 4 0x178402d8084800300ac000800b001a0204287822b046e0114012801f081d0036005804501360004033800d0132025c02f80a4801b0204711400b80b6003c04285e10106005c24640018002028476f80010142013c006400180ce4494016802f0016042c000800b009e004a017d1251dbe01d450b804b020a042a016d125008a042c0168edf0003285c30380010c8100b6040800c8057016c006401380a6004c0534007800e00ac041801d011e129402d802d1c72006c02b806c805b00ac02a801d00b6020c04780071c72019400d806d017a3642015c0070056008c71c80628057001c011802b1c720182015cfd7000f008c003802994660154515801d00b628640588a0e800f008c2d380070106007402a808f00b6006600c8043122a02c448b40198086246a003c91f0422001c11a8200800f042c0038a2d01620224508838d0031001e02480070b76092400984b6804f015400e805b0106023c021890f122a246c0908916804700042d48023002224842be8a34804700042d48921000216a4008820114690066040808d001e255a000ce39004e15742ac86030aa641bc17780010946006a000c02d08be006c00c846903b600bc7568023000208da013c027005200ac066852d0c06006c0f7855e805700a4015853d0033006c234846100da) (q (ReplayFast.packedGroup 3 0x38e401340018002002c71c80188003002c0008e39002d000600581f71c720002004c00b001a002471c801a8013002c00380091d6a004a004c00b00f608e40074005801600240028015003e04440b3800e803f003471c88ae8003000401f401b8002284200cc001141d005e0008914800b000401d80050041005600480010016015471c80188013000401a80090dd6004e0068028801322b4002c001000a0022007c00d1c72247a005c0070015003601187c680070754001400b99ce006a000c04b0016000402d801f01590006000805b0029000600580010102003c042848b0bc60e74156840f01961d445d080868017) (ReplayFast.packedGroup 1 0x440008007011e17e431f4001802200040098e39001500060008009003a1294002800d109a000a006c009003a129400280ab0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30239 : (runProg 6 (evenMask 217) (s30239,get4 s30239 0) p30239).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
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
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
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
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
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
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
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
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h38 h46 h47 h54 h63 h64 h76 h77 h84 h87 h90 h91 h102 h104 h107 h116 h117 h120 h127 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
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
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s30239 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4490,(R Z7821 u116 116),(R u1 Z3 1)⟩,⟨(R u65 Z853 65),(R Z5448 u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1846,(R (R Z6288 u77 77) u116 116),Z1846,Z1846⟩,⟨(R u57 Z3022 57),(R Z6949 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z194,(R Z4908 u84 84),Z194,Z194⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5593,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6492,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3412,(R Z7156 u116 116),Z3412,Z3412⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5064 u84 84) u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z5790 u107 107),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2431,(R Z6728 u47 47),Z2431,Z2431⟩,⟨Z3868,(R Z7446 u28 28),Z3868,Z3868⟩⟩,⟨⟨Z663,(R Z5216 u91 91),Z663,Z663⟩,⟨(R u65 Z1695 65),Z6056,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2675,Z6855,Z2675,Z2675⟩,⟨Z4228,(R Z7615 u47 47),Z4228,Z4228⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4582,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5481 u91 91),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1888,(R Z6338 u47 47),Z1888,Z1888⟩,⟨(R Z3120 u128 128),Z6986,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z294,(R Z4952 u91 91),Z294,Z294⟩,⟨Z1127,(R Z5628 u117 117),Z1127,Z1127⟩,⟨(R (R Z2212 u47 47) u171 171),(R Z6554 u28 28),(R (R Z2212 u47 47) u171 171),(R (R Z2212 u47 47) u171 171)⟩,⟨Z3470,(R (R Z7252 u28 28) u104 104),Z3470,Z3470⟩⟩,⟨⟨(R u76 Z481 76),(R (R (R Z5098 u84 84) u91 91) u117 117),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1547 u90 90),Z5826,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R (R Z2501 u104 104) u128 128),(R Z6771 u77 77),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z4084,(R Z7499 u116 116),Z4084,Z4084⟩⟩,⟨⟨Z704,(R Z5254 u117 117),Z704,Z704⟩,⟨Z1746,(R Z6108 u77 77),Z1746,Z1746⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6878 u47 47),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨(R Z4340 u91 91),(R Z7676 u116 116),(R Z4340 u91 91),(R Z4340 u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4623,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z968 u84 84) u87 87) u91 91),(R Z5512 u107 107),(R (R (R Z968 u84 84) u87 87) u91 91),(R (R (R Z968 u84 84) u87 87) u91 91)⟩,⟨(R u7 Z1984 7),Z6380,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R Z7058 u28 28) u77 77),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u71 Z322 71),Z4992,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1203,(R Z5674 u107 107),Z1203,Z1203⟩,⟨(R u76 Z2281 76),(R Z6610 u104 104),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3524,(R Z7299 u77 77),Z3524,Z3524⟩⟩,⟨⟨(R u76 Z580 76),(R Z5131 u84 84),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R Z1600 u87 87) u91 91),Z5970,(R (R Z1600 u87 87) u91 91),(R (R Z1600 u87 87) u91 91)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z6807,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨(R (R Z4130 u84 84) u91 91),(R (R Z7528 u28 28) u47 47),(R (R Z4130 u84 84) u91 91),(R (R Z4130 u84 84) u91 91)⟩⟩,⟨⟨Z768,Z5287,Z768,Z768⟩,⟨Z1787,Z6178,Z1787,Z1787⟩,⟨(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),Z6897,(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128)⟩,⟨Z4391,(R Z7748 u28 28),Z4391,Z4391⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4675,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1047,(R (R Z5555 u107 107) u117 117),Z1047,Z1047⟩,⟨(R u57 Z2086 57),Z6428,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3353,(R Z7077 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z343 7),Z5029,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1280 121),(R (R Z5757 u107 107) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2323,(R (R Z6678 u47 47) u104 104),Z2323,Z2323⟩,⟨Z3651,(R Z7337 u77 77),Z3651,Z3651⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z5163 u84 84) u107 107),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1643,(R Z6012 u104 104),Z1643,Z1643⟩,⟨Z2651,(R Z6836 u47 47),Z2651,Z2651⟩,⟨(R Z4167 u84 84),(R Z7575 u47 47),(R Z4167 u84 84),(R Z4167 u84 84)⟩⟩,⟨⟨Z800,(R Z5425 u91 91),Z800,Z800⟩,⟨Z1825,(R Z6234 u77 77),Z1825,Z1825⟩,⟨(R u121 Z2956 121),(R Z6926 u77 77),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4431,Z7778,Z4431,Z4431⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4508,(R (R Z7825 u104 104) u116 116),(R u1 Z7 1)⟩,⟨Z871,(R (R Z5464 u91 91) u107 107),Z871,Z871⟩,⟨(R (R Z1865 u104 104) u116 116),Z6300,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u57 Z3032 57),(R Z6956 u47 47),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4913 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1107,Z5610,Z1107,Z1107⟩,⟨Z2180,(R Z6516 u104 104),Z2180,Z2180⟩,⟨Z3422,(R Z7176 u77 77),Z3422,Z3422⟩⟩,⟨⟨(R u26 Z446 26),(R Z5068 u84 84),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨Z1484,(R (R Z5798 u107 107) u117 117),Z1484,Z1484⟩,⟨(R Z2451 u127 127),(R Z6738 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨(R Z4051 u84 84),Z7461,(R Z4051 u84 84),(R Z4051 u84 84)⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5233,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1703 65),Z6070,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2682,(R Z6860 u47 47),Z2682,Z2682⟩,⟨Z4236,(R (R Z7625 u104 104) u116 116),Z4236,Z4236⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4592 u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5486 u91 91),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z1922 u102 102) u117 117),Z6350,(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R u126 Z3197 126),(R (R Z6996 u28 28) u104 104),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4957 u91 91) u107 107),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u7 Z1137 7),Z5636,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2244,Z6572,Z2244,Z2244⟩,⟨Z3489,(R Z7273 u104 104),Z3489,Z3489⟩⟩,⟨⟨Z512,(R Z5108 u84 84),Z512,Z512⟩,⟨(R u63 Z1557 63),(R Z5839 u117 117),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R Z2506 u104 104) u128 128),(R Z6790 u47 47),(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z4092,Z7504,Z4092,Z4092⟩⟩,⟨⟨(R u7 Z713 7),Z5270,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1758,Z6120,Z1758,Z1758⟩,⟨(R u63 Z2836 63),(R Z6885 u77 77),(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨(R (R Z4353 u91 91) u117 117),(R (R Z7695 u28 28) u116 116),(R (R Z4353 u91 91) u117 117),(R (R Z4353 u91 91) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4631,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z976,Z5516,Z976,Z976⟩,⟨(R u7 Z1996 7),(R Z6390 u47 47),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3317,(R Z7062 u77 77),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z329 71),Z5000,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u120 Z1223 120),Z5680,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2285,Z6632,Z2285,Z2285⟩,⟨Z3547,(R Z7308 u77 77),Z3547,Z3547⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z5148 u84 84) u107 107),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R (R (R Z1605 u87 87) u91 91) u127 127),Z5984,(R (R (R Z1605 u87 87) u91 91) u127 127),(R (R (R Z1605 u87 87) u91 91) u127 127)⟩,⟨(R Z2607 u116 116),Z6812,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨(R Z4139 u84 84),(R Z7543 u47 47),(R Z4139 u84 84),(R Z4139 u84 84)⟩⟩,⟨⟨(R Z780 u12 12),Z5296,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1813 u107 107),Z6192,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u57 Z2941 57),(R Z6901 u77 77),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4399,(R (R Z7752 u28 28) u116 116),Z4399,Z4399⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4685,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1072 u87 87) u117 117),Z5564,(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R u57 Z2095 57),Z6448,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3372,(R Z7104 u47 47),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z363 71),(R Z5038 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z5763,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154)⟩,⟨(R Z2344 u77 77),(R Z6688 u104 104),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3694,(R (R (R Z7359 u28 28) u47 47) u77 77),Z3694,Z3694⟩⟩,⟨⟨Z606,(R Z5173 u84 84),Z606,Z606⟩,⟨(R Z1654 u128 128),(R Z6020 u47 47),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2658,(R Z6841 u28 28),Z2658,Z2658⟩,⟨(R (R Z4176 u84 84) u117 117),(R Z7588 u28 28),(R (R Z4176 u84 84) u117 117),(R (R Z4176 u84 84) u117 117)⟩⟩,⟨⟨Z811,(R Z5431 u91 91),Z811,Z811⟩,⟨Z1829,(R Z6244 u77 77),Z1829,Z1829⟩,⟨(R u121 Z2960 121),Z6932,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨Z4439,(R (R Z7788 u47 47) u104 104),Z4439,Z4439⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4559,(R Z7831 u47 47),(R u1 Z15 1)⟩,⟨(R u26 Z879 26),(R Z5468 u91 91),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z6312 u28 28),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),(R Z6968 u47 47),(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨Z247,(R (R Z4917 u84 84) u117 117),Z247,Z247⟩,⟨Z1114,(R Z5617 u107 107),Z1114,Z1114⟩,⟨Z2187,(R Z6534 u28 28),Z2187,Z2187⟩,⟨Z3428,Z7193,Z3428,Z3428⟩⟩,⟨⟨(R u26 Z459 26),(R (R Z5089 u84 84) u91 91),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R Z1498 u77 77),(R Z5805 u107 107),(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨Z2472,(R Z6746 u116 116),Z2472,Z2472⟩,⟨(R Z4064 u91 91),(R (R Z7481 u104 104) u116 116),(R Z4064 u91 91),(R Z4064 u91 91)⟩⟩,⟨⟨Z693,Z5241,Z693,Z693⟩,⟨(R u38 Z1718 38),(R Z6082 u104 104),(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨Z2731,Z6865,Z2731,Z2731⟩,⟨Z4248,Z7634,Z4248,Z4248⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4598 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z926,(R Z5492 u91 91),Z926,Z926⟩,⟨(R u38 Z1931 38),Z6360,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u126 Z3205 126),(R Z7025 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4962 u91 91) u117 117),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1145 7),Z5645,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2250,Z6588,Z2250,Z2250⟩,⟨Z3501,(R Z7287 u47 47),Z3501,Z3501⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z5117 u84 84),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R u63 Z1563 63),Z5855,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u57 Z2516 57),(R Z6796 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z4103,(R Z7512 u28 28),Z4103,Z4103⟩⟩,⟨⟨(R u71 Z736 71),Z5275,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1762,Z6138,Z1762,Z1762⟩,⟨(R u63 Z2842 63),Z6889,(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨(R Z4363 u91 91),(R (R Z7736 u28 28) u104 104),(R Z4363 u91 91),(R Z4363 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4643,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z983,(R Z5523 u107 107),Z983,Z983⟩,⟨(R u71 Z2021 71),Z6398,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3322,Z7068,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z335 7),Z5016,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1235,Z5688,Z1235,Z1235⟩,⟨(R Z2289 u107 107),(R Z6648 u116 116),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3609,(R (R Z7322 u28 28) u77 77),Z3609,Z3609⟩⟩,⟨⟨(R u76 Z588 76),(R Z5152 u84 84),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5996,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2612 u116 116),Z6817,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨(R Z4152 u84 84),(R Z7554 u47 47),(R Z4152 u84 84),(R Z4152 u84 84)⟩⟩,⟨⟨Z788,(R Z5303 u117 117),Z788,Z788⟩,⟨(R Z1817 u107 107),Z6208,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z6918 u77 77),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨(R Z4405 u117 117),(R (R Z7759 u28 28) u104 104),(R Z4405 u117 117),(R Z4405 u117 117)⟩⟩⟩,⟨⟨⟨Z141,(R Z4696 u117 117),Z141,Z141⟩,⟨Z1076,Z5575,Z1076,Z1076⟩,⟨(R u121 Z2126 121),Z6460,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3378,(R Z7130 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R Z386 u104 104),Z5045,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1360,(R Z5770 u117 117),Z1360,Z1360⟩,⟨(R u126 Z2377 126),(R (R Z6704 u47 47) u116 116),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3729,Z7399,Z3729,Z3729⟩⟩,⟨⟨Z620,(R Z5181 u84 84),Z620,Z620⟩,⟨Z1659,Z6032,Z1659,Z1659⟩,⟨(R Z2662 u116 116),(R (R Z6846 u28 28) u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨(R Z4196 u91 91),(R (R Z7592 u28 28) u104 104),(R Z4196 u91 91),(R Z4196 u91 91)⟩⟩,⟨⟨(R u1 Z828 1),(R Z5436 u91 91),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1833,(R (R Z6256 u28 28) u77 77),Z1833,Z1833⟩,⟨(R u121 Z2964 121),Z6937,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨Z4462,(R Z7798 u104 104),Z4462,Z4462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4568,(R (R (R Z7846 u47 47) u104 104) u116 116),(R u65 Z19 65)⟩,⟨Z887,(R (R Z5475 u91 91) u107 107),Z887,Z887⟩,⟨(R u38 Z1876 38),Z6324,(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z6977 u104 104),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u38 Z266 38),Z4931,(R u38 Z266 38),(R u38 Z266 38)⟩,⟨Z1123,(R Z5623 u107 107),Z1123,Z1123⟩,⟨Z2198,(R Z6544 u28 28),Z2198,Z2198⟩,⟨Z3445,(R Z7224 u47 47),Z3445,Z3445⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z5094 u84 84) u91 91),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u126 Z1536 126),(R Z5819 u117 117),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2481,(R Z6761 u47 47),Z2481,Z2481⟩,⟨Z4072,(R Z7491 u28 28),Z4072,Z4072⟩⟩,⟨⟨(R Z700 u77 77),(R Z5249 u107 107),(R Z700 u77 77),(R Z700 u77 77)⟩,⟨(R u38 Z1729 38),(R Z6096 u116 116),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z6871 u47 47),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨(R Z4322 u91 91),(R (R Z7647 u28 28) u104 104),(R Z4322 u91 91),(R Z4322 u91 91)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4607 u107 107) u117 117),Z35,Z35⟩,⟨Z942,(R (R Z5499 u91 91) u117 117),Z942,Z942⟩,⟨(R (R (R (R u38 Z1949 38) u46 46) u54 54) u166 166),Z6370,(R (R (R (R u38 Z1949 38) u46 46) u54 54) u166 166),(R (R (R (R u38 Z1949 38) u46 46) u54 54) u166 166)⟩,⟨(R u126 Z3209 126),(R Z7037 u77 77),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z317 7),Z4977,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1182,Z5666,Z1182,Z1182⟩,⟨Z2259,Z6600,Z2259,Z2259⟩,⟨Z3517,(R Z7294 u77 77),Z3517,Z3517⟩⟩,⟨⟨(R u76 Z576 76),(R Z5122 u84 84),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u63 Z1568 63),Z5958,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u121 Z2542 121),(R Z6801 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z4115,(R Z7520 u116 116),Z4115,Z4115⟩⟩,⟨⟨(R u71 Z749 71),(R Z5280 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1767,(R Z6160 u47 47),Z1767,Z1767⟩,⟨(R u120 Z2908 120),Z6893,(R u120 Z2908 120),(R u120 Z2908 120)⟩,⟨Z4376,(R Z7741 u28 28),Z4376,Z4376⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4660 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1028,Z5530,Z1028,Z1028⟩,⟨(R u38 Z2041 38),(R Z6410 u28 28),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z3326,Z7073,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z339 7),(R Z5022 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5753 u107 107),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R (R (R (R Z2318 u46 46) u47 47) u61 61) u173 173),(R Z6664 u47 47),(R (R (R (R Z2318 u46 46) u47 47) u61 61) u173 173),(R (R (R (R Z2318 u46 46) u47 47) u61 61) u173 173)⟩,⟨Z3644,(R (R Z7333 u28 28) u77 77),Z3644,Z3644⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z5158 u84 84) u107 107),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1635,Z6004,Z1635,Z1635⟩,⟨Z2620,Z6823,Z2620,Z2620⟩,⟨(R Z4162 u84 84),(R (R Z7564 u47 47) u116 116),(R Z4162 u84 84),(R Z4162 u84 84)⟩⟩,⟨⟨(R u76 Z796 76),(R Z5419 u91 91),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1821,(R Z6224 u47 47),Z1821,Z1821⟩,⟨(R u121 Z2952 121),(R (R Z6922 u28 28) u77 77),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z4415,(R (R Z7764 u28 28) u116 116),Z4415,Z4415⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4716 u117 117),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1088,(R Z5589 u107 107),Z1088,Z1088⟩,⟨Z2151,(R Z6476 u104 104),Z2151,Z2151⟩,⟨Z3385,(R Z7147 u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5058 u84 84) u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z5777,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u126 Z2390 126),Z6716,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3823,Z7416,Z3823,Z3823⟩⟩,⟨⟨Z652,(R Z5212 u91 91),Z652,Z652⟩,⟨(R u1 Z1672 1),Z6042,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2668,(R Z6851 u104 104),Z2668,Z2668⟩,⟨Z4206,(R Z7596 u28 28),Z4206,Z4206⟩⟩,⟨⟨(R u65 Z845 65),(R Z5441 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1837,(R Z6272 u77 77),Z1837,Z1837⟩,⟨Z3018,(R Z6941 u104 104),Z3018,Z3018⟩,⟨(R Z4478 u107 107),(R (R Z7809 u47 47) u104 104),(R Z4478 u107 107),(R Z4478 u107 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4492,Z7822,(R u1 Z4 1)⟩,⟨(R u65 Z856 65),(R Z5449 u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1848,(R Z6292 u77 77),Z1848,Z1848⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6950,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4909 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5596,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z2164,Z6500,Z2164,Z2164⟩,⟨Z3413,(R Z7158 u104 104),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z428 65),(R Z5065 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z5794 u107 107),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z6729 u116 116),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3898,(R (R Z7448 u28 28) u104 104),Z3898,Z3898⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R (R Z5218 u91 91) u117 117),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1698 65),Z6060,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2676,Z6856,Z2676,Z2676⟩,⟨Z4231,(R Z7616 u116 116),Z4231,Z4231⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4583,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z913 u84 84),(R Z5482 u91 91),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1897,(R Z6340 u47 47),Z1897,Z1897⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z6992 u28 28),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4953 u91 91),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1128,Z5630,Z1128,Z1128⟩,⟨(R (R Z2215 u47 47) u171 171),(R (R Z6558 u28 28) u47 47),(R (R Z2215 u47 47) u171 171),(R (R Z2215 u47 47) u171 171)⟩,⟨Z3471,(R (R Z7254 u28 28) u47 47),Z3471,Z3471⟩⟩,⟨⟨Z484,(R (R Z5100 u84 84) u91 91),Z484,Z484⟩,⟨Z1553,(R Z5828 u117 117),Z1553,Z1553⟩,⟨(R Z2503 u128 128),(R Z6772 u77 77),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨(R Z4087 u107 107),Z7500,(R Z4087 u107 107),(R Z4087 u107 107)⟩⟩,⟨⟨Z705,Z5256,Z705,Z705⟩,⟨Z1752,Z6110,Z1752,Z1752⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6879 u116 116),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨(R Z4342 u91 91),(R Z7689 u28 28),(R Z4342 u91 91),(R Z4342 u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4624,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z971,Z5513,Z971,Z971⟩,⟨(R u7 Z1987 7),(R Z6382 u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64) u191 191),(R Z7059 u77 77),(R (R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4993 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1205 u56 56),(R Z5675 u107 107),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2282,Z6614,Z2282,Z2282⟩,⟨Z3525,(R Z7300 u77 77),Z3525,Z3525⟩⟩,⟨⟨(R u76 Z581 76),(R Z5132 u84 84),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R (R Z1601 u87 87) u91 91) u127 127),Z5972,(R (R (R Z1601 u87 87) u91 91) u127 127),(R (R (R Z1601 u87 87) u91 91) u127 127)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z6808 u28 28),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨(R (R Z4132 u84 84) u91 91),(R (R Z7529 u28 28) u116 116),(R (R Z4132 u84 84) u91 91),(R (R Z4132 u84 84) u91 91)⟩⟩,⟨⟨Z773,Z5290,Z773,Z773⟩,⟨Z1788,Z6180,Z1788,Z1788⟩,⟨(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R Z6898 u47 47),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128)⟩,⟨Z4392,(R (R Z7749 u28 28) u104 104),Z4392,Z4392⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4676,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1049,(R Z5557 u107 107),Z1049,Z1049⟩,⟨(R u57 Z2089 57),(R Z6432 u104 104),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3355,Z7078,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z344 7),Z5030,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5759 u107 107),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2326,(R (R Z6680 u47 47) u104 104),Z2326,Z2326⟩,⟨Z3663,(R (R Z7338 u77 77) u104 104),Z3663,Z3663⟩⟩,⟨⟨(R u76 Z597 76),(R Z5166 u84 84),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1644,Z6014,Z1644,Z1644⟩,⟨Z2652,(R Z6837 u116 116),Z2652,Z2652⟩,⟨(R Z4168 u84 84),(R Z7578 u28 28),(R Z4168 u84 84),(R Z4168 u84 84)⟩⟩,⟨⟨(R u76 Z802 76),(R Z5426 u91 91),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1826,(R Z6236 u77 77),Z1826,Z1826⟩,⟨(R u121 Z2957 121),(R (R Z6927 u77 77) u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4432,(R Z7779 u47 47),Z4432,Z4432⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4554 u107 107),(R Z7827 u47 47),(R u1 Z12 1)⟩,⟨(R u26 Z873 26),(R Z5465 u91 91),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R Z1866 u104 104),Z6304,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u57 Z3033 57),Z6959,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4914 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1108,Z5611,Z1108,Z1108⟩,⟨Z2183,(R Z6524 u47 47),Z2183,Z2183⟩,⟨Z3424,(R (R Z7178 u28 28) u77 77),Z3424,Z3424⟩⟩,⟨⟨Z447,(R (R Z5069 u84 84) u117 117),Z447,Z447⟩,⟨Z1495,(R Z5800 u107 107),Z1495,Z1495⟩,⟨(R (R Z2452 u107 107) u127 127),Z6741,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨(R Z4052 u84 84),(R Z7466 u116 116),(R Z4052 u84 84),(R Z4052 u84 84)⟩⟩,⟨⟨Z689,Z5235,Z689,Z689⟩,⟨(R u65 Z1704 65),Z6076,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2686,(R Z6861 u116 116),Z2686,Z2686⟩,⟨(R Z4239 u117 117),(R Z7627 u47 47),(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4594 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z917,(R Z5488 u91 91),Z917,Z917⟩,⟨(R Z1923 u117 117),Z6352,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 Z3198 126),(R (R Z6999 u28 28) u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4958 u91 91),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1139 7),Z5638,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2245,Z6576,Z2245,Z2245⟩,⟨Z3495,(R Z7275 u47 47),Z3495,Z3495⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z5111 u84 84) u117 117),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1558,Z5841,Z1558,Z1558⟩,⟨Z2507,Z6793,Z2507,Z2507⟩,⟨Z4095,Z7506,Z4095,Z4095⟩⟩,⟨⟨(R u7 Z716 7),Z5271,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1759 u102 102),Z6124,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2837,Z6886,Z2837,Z2837⟩,⟨(R (R Z4355 u91 91) u117 117),(R (R Z7725 u104 104) u116 116),(R (R Z4355 u91 91) u117 117),(R (R Z4355 u91 91) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4632,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z977,(R Z5517 u117 117),Z977,Z977⟩,⟨(R u71 Z2016 71),(R Z6392 u47 47),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3318,(R (R Z7063 u77 77) u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z331 71),(R Z5012 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u120 Z1224 120),Z5681,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u76 Z2286 76),(R Z6634 u104 104),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3548,(R Z7309 u77 77),Z3548,Z3548⟩⟩,⟨⟨(R u76 Z585 76),(R Z5149 u84 84),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1606,Z5988,Z1606,Z1606⟩,⟨(R Z2608 u116 116),(R Z6813 u104 104),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨(R Z4140 u84 84),(R Z7544 u116 116),(R Z4140 u84 84),(R Z4140 u84 84)⟩⟩,⟨⟨Z782,Z5298,Z782,Z782⟩,⟨Z1814,(R Z6194 u28 28),Z1814,Z1814⟩,⟨(R u57 Z2945 57),Z6903,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4400,(R Z7753 u28 28),Z4400,Z4400⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4687,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1073 u87 87) u117 117),Z5566,(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨(R u121 Z2115 121),Z6452,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3373,Z7109,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z365 71),Z5040,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),Z5766,(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2345 u77 77),(R Z6690 u47 47),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3696,(R (R Z7375 u77 77) u116 116),Z3696,Z3696⟩⟩,⟨⟨Z609,(R Z5176 u84 84),Z609,Z609⟩,⟨(R Z1655 u128 128),(R Z6022 u116 116),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2659,(R (R Z6843 u28 28) u104 104),Z2659,Z2659⟩,⟨(R Z4183 u84 84),(R Z7589 u28 28),(R Z4183 u84 84),(R Z4183 u84 84)⟩⟩,⟨⟨(R u1 Z814 1),(R Z5433 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1830,(R Z6248 u77 77),Z1830,Z1830⟩,⟨(R u121 Z2961 121),Z6933,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z4448,(R (R Z7789 u104 104) u116 116),Z4448,Z4448⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4560,(R (R Z7840 u47 47) u116 116),(R u1 Z16 1)⟩,⟨(R u26 Z882 26),(R (R Z5469 u91 91) u117 117),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1871,Z6316,Z1871,Z1871⟩,⟨Z3071,(R Z6972 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z261,(R Z4919 u84 84),Z261,Z261⟩,⟨Z1116,(R Z5619 u107 107),Z1116,Z1116⟩,⟨Z2188,(R Z6536 u28 28),Z2188,Z2188⟩,⟨Z3430,Z7195,Z3430,Z3430⟩⟩,⟨⟨(R u26 Z460 26),(R (R Z5090 u84 84) u91 91),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R Z1499 u77 77),(R Z5809 u107 107),(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨(R (R (R (R Z2475 u46 46) u47 47) u64 64) u176 176),Z6757,(R (R (R (R Z2475 u46 46) u47 47) u64 64) u176 176),(R (R (R (R Z2475 u46 46) u47 47) u64 64) u176 176)⟩,⟨Z4067,(R (R Z7486 u47 47) u116 116),Z4067,Z4067⟩⟩,⟨⟨Z695,(R Z5243 u117 117),Z695,Z695⟩,⟨(R u38 Z1723 38),(R Z6084 u104 104),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2732,(R Z6866 u47 47),Z2732,Z2732⟩,⟨(R Z4315 u91 91),Z7637,(R Z4315 u91 91),(R Z4315 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4600 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z938,(R Z5494 u91 91),Z938,Z938⟩,⟨(R u38 Z1937 38),(R Z6362 u28 28),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u126 Z3206 126),(R (R Z7028 u47 47) u104 104),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4964 u91 91),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1146 7),(R Z5648 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2253,(R Z6592 u47 47),Z2253,Z2253⟩,⟨Z3503,(R Z7288 u116 116),Z3503,Z3503⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z5118 u84 84) u107 107),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1564,(R Z5858 u117 117),Z1564,Z1564⟩,⟨(R u57 Z2518 57),Z6797,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z4104,Z7513,Z4104,Z4104⟩⟩,⟨⟨(R u71 Z739 71),(R Z5277 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1763 u102 102),Z6144,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2848 u56 56),Z6890,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨(R Z4364 u91 91),(R (R Z7738 u28 28) u47 47),(R Z4364 u91 91),(R Z4364 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4644,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z986,Z5525,Z986,Z986⟩,⟨(R u71 Z2022 71),Z6400,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3323,Z7069,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z336 7),(R Z5017 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5691,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2295,Z6652,Z2295,Z2295⟩,⟨Z3610,(R Z7326 u77 77),Z3610,Z3610⟩⟩,⟨⟨(R u76 Z589 76),(R (R Z5153 u84 84) u117 117),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5998,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2613,Z6820,Z2613,Z2613⟩,⟨(R (R Z4154 u84 84) u107 107),(R (R Z7558 u47 47) u104 104),(R (R Z4154 u84 84) u107 107),(R (R Z4154 u84 84) u107 107)⟩⟩,⟨⟨(R u76 Z790 76),Z5305,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1818,Z6212,Z1818,Z1818⟩,⟨(R u121 Z2949 121),(R Z6919 u77 77),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4406 u117 117),(R (R (R Z7760 u28 28) u47 47) u104 104),(R Z4406 u117 117),(R Z4406 u117 117)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4703,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1077,Z5579,Z1077,Z1077⟩,⟨(R u121 Z2128 121),Z6464,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3380,(R (R Z7132 u28 28) u104 104),Z3380,Z3380⟩⟩,⟨⟨Z387,(R Z5047 u117 117),Z387,Z387⟩,⟨(R (R Z1363 u28 28) u155 155),Z5772,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R u126 Z2380 126),(R Z6708 u47 47),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3756,Z7404,Z3756,Z3756⟩⟩,⟨⟨Z621,(R Z5185 u84 84),Z621,Z621⟩,⟨(R u1 Z1663 1),Z6036,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2663 u116 116),Z6848,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z4197,(R Z7593 u28 28),Z4197,Z4197⟩⟩,⟨⟨(R u1 Z830 1),(R Z5437 u91 91),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1834,(R Z6260 u77 77),Z1834,Z1834⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6938,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨Z4463,Z7799,Z4463,Z4463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4571,(R (R Z7849 u47 47) u116 116),(R u65 Z20 65)⟩,⟨Z897,(R (R Z5476 u91 91) u107 107),Z897,Z897⟩,⟨(R u38 Z1877 38),Z6328,(R u38 Z1877 38),(R u38 Z1877 38)⟩,⟨Z3107,Z6978,Z3107,Z3107⟩⟩,⟨⟨(R u38 Z267 38),Z4932,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1124,Z5625,Z1124,Z1124⟩,⟨Z2204,(R Z6546 u28 28),Z2204,Z2204⟩,⟨Z3446,(R Z7228 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z473,(R (R Z5095 u84 84) u91 91),Z473,Z473⟩,⟨(R u126 Z1541 126),Z5821,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2484,(R Z6762 u116 116),Z2484,Z2484⟩,⟨Z4075,Z7492,Z4075,Z4075⟩⟩,⟨⟨(R Z701 u77 77),Z5250,(R Z701 u77 77),(R Z701 u77 77)⟩,⟨(R u38 Z1731 38),Z6100,(R u38 Z1731 38),(R u38 Z1731 38)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z6874 u104 104),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨(R Z4332 u91 91),(R (R Z7650 u28 28) u116 116),(R Z4332 u91 91),(R Z4332 u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4608 u107 107) u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z943,(R Z5501 u91 91),Z943,Z943⟩,⟨(R (R (R (R u38 Z1950 38) u46 46) u54 54) u166 166),Z6374,(R (R (R (R u38 Z1950 38) u46 46) u54 54) u166 166),(R (R (R (R u38 Z1950 38) u46 46) u54 54) u166 166)⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z7054 u77 77),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u71 Z318 71),Z4985,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1187,Z5667,Z1187,Z1187⟩,⟨(R Z2264 u12 12),Z6602,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3519,(R Z7295 u77 77),Z3519,Z3519⟩⟩,⟨⟨(R u76 Z577 76),(R Z5125 u84 84),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u63 Z1569 63),Z5962,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2560,(R Z6803 u47 47),Z2560,Z2560⟩,⟨Z4116,(R Z7523 u28 28),Z4116,Z4116⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5281 u107 107) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1768,Z6168,Z1768,Z1768⟩,⟨(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),Z6894,(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128)⟩,⟨Z4384,(R Z7742 u28 28),Z4384,Z4384⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4666,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1032,(R Z5547 u117 117),Z1032,Z1032⟩,⟨(R u38 Z2045 38),(R Z6412 u28 28),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z3328,Z7074,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z340 7),(R Z5023 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1248 57),(R Z5754 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R (R Z2319 u46 46) u47 47) u61 61) u173 173),(R Z6668 u116 116),(R (R (R (R Z2319 u46 46) u47 47) u61 61) u173 173),(R (R (R (R Z2319 u46 46) u47 47) u61 61) u173 173)⟩,⟨Z3645,(R Z7334 u77 77),Z3645,Z3645⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z5159 u84 84) u107 107),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1637,Z6006,Z1637,Z1637⟩,⟨Z2623,(R Z6826 u47 47),Z2623,Z2623⟩,⟨(R Z4163 u84 84),(R Z7568 u28 28),(R Z4163 u84 84),(R Z4163 u84 84)⟩⟩,⟨⟨(R u76 Z797 76),(R (R Z5422 u91 91) u107 107),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1822,(R Z6226 u116 116),Z1822,Z1822⟩,⟨(R u121 Z2953 121),(R Z6923 u77 77),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z4416,(R (R (R Z7766 u28 28) u47 47) u116 116),Z4416,Z4416⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4904 u84 84),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R (R Z1097 u30 30) u150 150),Z5590,(R (R Z1097 u30 30) u150 150),(R (R Z1097 u30 30) u150 150)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6480,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3386,Z7148,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z415 65),(R Z5060 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1447,Z5781,Z1447,Z1447⟩,⟨(R u126 Z2393 126),Z6719,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3824,Z7437,Z3824,Z3824⟩⟩,⟨⟨Z653,(R (R Z5213 u91 91) u107 107),Z653,Z653⟩,⟨(R u65 Z1689 65),Z6044,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2669,Z6852,Z2669,Z2669⟩,⟨Z4216,(R Z7602 u47 47),Z4216,Z4216⟩⟩,⟨⟨(R u65 Z847 65),(R Z5444 u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1838,(R (R Z6274 u77 77) u104 104),Z1838,Z1838⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6942,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,⟨Z4483,(R (R Z7810 u104 104) u116 116),Z4483,Z4483⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4494,(R Z7823 u104 104),(R u1 Z5 1)⟩,⟨Z864,(R (R Z5450 u91 91) u117 117),Z864,Z864⟩,⟨Z1853,Z6294,Z1853,Z1853⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6953,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4911 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1103,(R Z5608 u107 107),Z1103,Z1103⟩,⟨Z2173,Z6508,Z2173,Z2173⟩,⟨Z3415,(R (R Z7165 u104 104) u116 116),Z3415,Z3415⟩⟩,⟨⟨(R Z436 u77 77),(R Z5066 u84 84),(R Z436 u77 77),(R Z436 u77 77)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5796 u107 107),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R Z2449 u107 107),(R Z6732 u77 77),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨(R Z3914 u91 91),(R (R Z7451 u28 28) u116 116),(R Z3914 u91 91),(R Z3914 u91 91)⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5220 u91 91),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1700 65),(R Z6062 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2680,(R Z6858 u104 104),Z2680,Z2680⟩,⟨Z4232,(R Z7621 u116 116),Z4232,Z4232⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4584,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5483 u91 91),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z1920 u102 102) u117 117),(R Z6344 u116 116),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6993 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4954 u91 91),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u7 Z1132 7),Z5632,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2242,(R (R Z6560 u28 28) u47 47),Z2242,Z2242⟩,⟨Z3472,(R (R Z7255 u28 28) u116 116),Z3472,Z3472⟩⟩,⟨⟨(R Z491 u90 90),(R Z5102 u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1554,(R Z5833 u117 117),Z1554,Z1554⟩,⟨(R (R Z2504 u104 104) u128 128),(R Z6773 u77 77),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨(R Z4088 u107 107),Z7501,(R Z4088 u107 107),(R Z4088 u107 107)⟩⟩,⟨⟨(R u7 Z707 7),(R Z5268 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1753,Z6112,Z1753,Z1753⟩,⟨(R u126 Z2816 126),(R (R Z6881 u47 47) u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R Z4344 u91 91),(R (R Z7692 u28 28) u104 104),(R Z4344 u91 91),(R Z4344 u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4627,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z973,Z5514,Z973,Z973⟩,⟨(R u7 Z1990 7),(R Z6384 u104 104),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64) u191 191),(R Z7060 u77 77),(R (R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u71 Z326 71),Z4996,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1206 u56 56),(R (R Z5676 u107 107) u117 117),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u76 Z2283 76),(R Z6620 u47 47),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3545,(R (R Z7302 u77 77) u104 104),Z3545,Z3545⟩⟩,⟨⟨(R u76 Z582 76),(R Z5133 u84 84),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R Z1603 u87 87) u127 127),Z5976,(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z6809,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨(R Z4133 u84 84),Z7539,(R Z4133 u84 84),(R Z4133 u84 84)⟩⟩,⟨⟨Z774,Z5292,Z774,Z774⟩,⟨Z1790,Z6184,Z1790,Z1790⟩,⟨(R u57 Z2939 57),(R Z6899 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4396,(R Z7750 u28 28),Z4396,Z4396⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4679 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1054,Z5561,Z1054,Z1054⟩,⟨(R u57 Z2091 57),(R Z6440 u47 47),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3357,Z7081,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z361 71),Z5034,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),Z5761,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2332,(R (R Z6682 u104 104) u116 116),Z2332,Z2332⟩,⟨Z3689,(R (R Z7353 u28 28) u77 77),Z3689,Z3689⟩⟩,⟨⟨(R u76 Z598 76),(R Z5170 u84 84),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1646,Z6016,Z1646,Z1646⟩,⟨Z2656,(R Z6839 u28 28),Z2656,Z2656⟩,⟨(R Z4170 u84 84),(R Z7585 u47 47),(R Z4170 u84 84),(R Z4170 u84 84)⟩⟩,⟨⟨(R u76 Z803 76),(R (R Z5427 u91 91) u117 117),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1827,(R Z6238 u77 77),Z1827,Z1827⟩,⟨(R u121 Z2958 121),(R Z6928 u77 77),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4434 u107 107),(R Z7780 u116 116),(R Z4434 u107 107),(R Z4434 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4555 u107 107),(R Z7828 u116 116),(R u1 Z13 1)⟩,⟨(R u26 Z875 26),(R Z5466 u91 91),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R (R Z1867 u104 104) u116 116),Z6308,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u57 Z3034 57),(R Z6961 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4915 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1112,(R Z5613 u117 117),Z1112,Z1112⟩,⟨Z2185,(R Z6526 u116 116),Z2185,Z2185⟩,⟨Z3425,(R Z7179 u77 77),Z3425,Z3425⟩⟩,⟨⟨(R u26 Z457 26),(R Z5071 u84 84),(R u26 Z457 26),(R u26 Z457 26)⟩,⟨(R Z1496 u77 77),(R Z5802 u107 107),(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6743 u104 104),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z4055,(R Z7469 u104 104),Z4055,Z4055⟩⟩,⟨⟨Z691,Z5237,Z691,Z691⟩,⟨Z1712,Z6078,Z1712,Z1712⟩,⟨(R Z2689 u56 56),Z6863,(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨(R Z4240 u117 117),(R (R Z7630 u47 47) u116 116),(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4595 u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z919,(R Z5489 u91 91),Z919,Z919⟩,⟨(R u38 Z1925 38),Z6354,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u126 Z3199 126),(R Z7014 u116 116),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4960 u91 91),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1141 7),(R Z5639 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2247,Z6580,Z2247,Z2247⟩,⟨Z3498,(R Z7276 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R Z515 u12 12),(R Z5113 u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u63 Z1560 63),Z5845,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u57 Z2509 57),Z6794,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z4096,(R Z7509 u47 47),Z4096,Z4096⟩⟩,⟨⟨(R u7 Z719 7),Z5272,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1760 u102 102),(R Z6130 u28 28),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u63 Z2839 63),Z6887,(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨(R (R Z4356 u91 91) u117 117),(R Z7733 u28 28),(R (R Z4356 u91 91) u117 117),(R (R Z4356 u91 91) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4635 u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z980,Z5519,Z980,Z980⟩,⟨(R u71 Z2018 71),(R Z6394 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3319,(R Z7064 u77 77),Z3319,Z3319⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z5014,(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R u120 Z1228 120),Z5685,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u76 Z2287 76),(R Z6636 u104 104),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3550,(R Z7314 u77 77),Z3550,Z3550⟩⟩,⟨⟨(R u76 Z586 76),(R Z5150 u84 84),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1614,(R Z5990 u28 28),Z1614,Z1614⟩,⟨(R Z2610 u116 116),(R Z6815 u47 47),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨(R Z4142 u84 84),Z7545,(R Z4142 u84 84),(R Z4142 u84 84)⟩⟩,⟨⟨(R Z783 u12 12),(R Z5299 u117 117),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1815 u107 107),(R Z6196 u28 28),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u57 Z2946 57),Z6905,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4403,(R (R Z7754 u28 28) u104 104),Z4403,Z4403⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4688,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1074 u117 117),Z5567,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u121 Z2117 121),(R Z6454 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3375,Z7114,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z366 71),Z5042,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1353,Z5768,Z1353,Z1353⟩,⟨(R Z2346 u77 77),(R Z6692 u47 47),(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3725,(R (R Z7378 u77 77) u104 104),Z3725,Z3725⟩⟩,⟨⟨Z615,(R Z5178 u84 84),Z615,Z615⟩,⟨(R Z1656 u128 128),(R Z6024 u116 116),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R Z2660 u116 116),(R Z6844 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨(R Z4184 u84 84),(R Z7590 u28 28),(R Z4184 u84 84),(R Z4184 u84 84)⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5434 u91 91) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1831,(R Z6252 u77 77),Z1831,Z1831⟩,⟨(R u121 Z2962 121),Z6934,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z4452,(R Z7791 u47 47),Z4452,Z4452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4564,(R Z7842 u116 116),(R u1 Z17 1)⟩,⟨Z883,(R Z5471 u91 91),Z883,Z883⟩,⟨(R u38 Z1873 38),Z6318,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),Z6973,(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u38 Z263 38),Z4927,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1118,(R Z5620 u107 107),Z1118,Z1118⟩,⟨Z2191,(R Z6538 u28 28),Z2191,Z2191⟩,⟨Z3441,Z7203,Z3441,Z3441⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z5092 u84 84) u91 91),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u126 Z1530 126),(R (R Z5812 u107 107) u117 117),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R (R (R Z2477 u46 46) u47 47) u64 64) u176 176),Z6758,(R (R (R (R Z2477 u46 46) u47 47) u64 64) u176 176),(R (R (R (R Z2477 u46 46) u47 47) u64 64) u176 176)⟩,⟨Z4068,Z7489,Z4068,Z4068⟩⟩,⟨⟨Z696,Z5245,Z696,Z696⟩,⟨(R u38 Z1724 38),(R Z6090 u47 47),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨Z2735,(R Z6867 u116 116),Z2735,Z2735⟩,⟨(R Z4316 u91 91),(R Z7643 u28 28),(R Z4316 u91 91),(R Z4316 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4602 u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z940,(R (R Z5495 u91 91) u117 117),Z940,Z940⟩,⟨(R (R (R (R u38 Z1945 38) u46 46) u54 54) u166 166),Z6366,(R (R (R (R u38 Z1945 38) u46 46) u54 54) u166 166),(R (R (R (R u38 Z1945 38) u46 46) u54 54) u166 166)⟩,⟨(R u126 Z3207 126),(R (R Z7029 u104 104) u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z315 7),Z4972,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1148 7),(R Z5663 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2254,(R Z6594 u116 116),Z2254,Z2254⟩,⟨Z3505,(R (R Z7290 u47 47) u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u76 Z574 76),(R Z5119 u84 84),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1565,Z5954,Z1565,Z1565⟩,⟨(R u121 Z2535 121),Z6799,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨(R Z4108 u117 117),Z7516,(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩,⟨⟨(R u71 Z740 71),(R Z5278 u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1764 u102 102),Z6148,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u120 Z2857 120),(R Z6891 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z4371,(R (R Z7739 u28 28) u116 116),Z4371,Z4371⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4654,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z989,Z5526,Z989,Z989⟩,⟨(R u71 Z2023 71),Z6404,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3324,Z7070,Z3324,Z3324⟩⟩,⟨⟨(R u7 Z337 7),Z5019,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5693,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2313,(R Z6654 u104 104),Z2313,Z2313⟩,⟨Z3613,(R (R Z7329 u47 47) u77 77),Z3613,Z3613⟩⟩,⟨⟨(R u76 Z590 76),(R Z5155 u84 84),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1633,Z6000,Z1633,Z1633⟩,⟨Z2616,Z6821,Z2616,Z2616⟩,⟨(R (R Z4156 u84 84) u107 107),(R (R Z7559 u104 104) u116 116),(R (R Z4156 u84 84) u107 107),(R (R Z4156 u84 84) u107 107)⟩⟩,⟨⟨(R u76 Z791 76),(R Z5308 u117 117),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1819,(R Z6214 u104 104),Z1819,Z1819⟩,⟨(R u121 Z2950 121),(R Z6920 u77 77),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z4407 u117 117),(R (R (R Z7761 u28 28) u104 104) u116 116),(R Z4407 u117 117),(R Z4407 u117 117)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4704,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1079,(R Z5582 u117 117),Z1079,Z1079⟩,⟨(R Z2131 u107 107),Z6468,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3382,(R (R Z7135 u28 28) u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u1 Z389 1),Z5049,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1364 u28 28) u155 155),Z5774,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R u126 Z2384 126),Z6713,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3795,(R Z7408 u47 47),Z3795,Z3795⟩⟩,⟨⟨Z623,(R (R Z5188 u84 84) u117 117),Z623,Z623⟩,⟨(R u1 Z1666 1),(R Z6038 u77 77),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2664 u116 116),Z6849,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z4200,(R (R Z7594 u28 28) u47 47),Z4200,Z4200⟩⟩,⟨⟨(R u65 Z840 65),(R Z5438 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1835,(R Z6268 u77 77),Z1835,Z1835⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6939,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨Z4464,(R Z7801 u116 116),Z4464,Z4464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4572,(R (R Z7852 u47 47) u116 116),(R u65 Z21 65)⟩,⟨Z909,(R (R (R Z5477 u91 91) u107 107) u117 117),Z909,Z909⟩,⟨(R u38 Z1879 38),(R Z6330 u104 104),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z6982 u28 28),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z268,(R Z4933 u117 117),Z268,Z268⟩,⟨Z1125,Z5626,Z1125,Z1125⟩,⟨Z2209,(R (R Z6550 u28 28) u104 104),Z2209,Z2209⟩,⟨Z3447,Z7232,Z3447,Z3447⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z5096 u84 84) u91 91),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u126 Z1542 126),Z5823,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2487,(R Z6764 u77 77),Z2487,Z2487⟩,⟨Z4076,(R Z7496 u104 104),Z4076,Z4076⟩⟩,⟨⟨(R Z702 u77 77),Z5252,(R Z702 u77 77),(R Z702 u77 77)⟩,⟨Z1740,Z6104,Z1740,Z1740⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R Z6875 u47 47) u104 104),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,⟨(R (R Z4334 u91 91) u107 107),Z7654,(R (R Z4334 u91 91) u107 107),(R (R Z4334 u91 91) u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4614 u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z964 u84 84) u87 87) u91 91),(R (R Z5504 u91 91) u117 117),(R (R (R Z964 u84 84) u87 87) u91 91),(R (R (R Z964 u84 84) u87 87) u91 91)⟩,⟨Z1977,Z6376,Z1977,Z1977⟩,⟨(R u63 Z3229 63),(R Z7055 u77 77),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u71 Z319 71),Z4986,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1193,Z5670,Z1193,Z1193⟩,⟨Z2279,Z6604,Z2279,Z2279⟩,⟨Z3521,(R (R Z7297 u28 28) u77 77),Z3521,Z3521⟩⟩,⟨⟨(R u76 Z578 76),(R Z5128 u84 84),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1574,Z5964,Z1574,Z1574⟩,⟨Z2576,(R Z6804 u116 116),Z2576,Z2576⟩,⟨(R Z4123 u84 84),(R Z7524 u28 28),(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩,⟨⟨(R Z754 u77 77),(R Z5283 u107 107),(R Z754 u77 77),(R Z754 u77 77)⟩,⟨Z1770,(R Z6172 u77 77),Z1770,Z1770⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z6895,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,⟨(R Z4388 u107 107),(R (R Z7743 u28 28) u104 104),(R Z4388 u107 107),(R Z4388 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4667,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1044,Z5549,Z1044,Z1044⟩,⟨(R Z2055 u56 56),Z6416,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3351,Z7075,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z5025 u107 107) u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1250 57),(R Z5755 u107 107),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6672,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3647,(R Z7335 u77 77),Z3647,Z3647⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z5160 u84 84) u107 107),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1638,Z6008,Z1638,Z1638⟩,⟨Z2632,(R Z6829 u28 28),Z2632,Z2632⟩,⟨(R Z4164 u84 84),Z7569,(R Z4164 u84 84),(R Z4164 u84 84)⟩⟩,⟨⟨Z798,(R Z5423 u91 91),Z798,Z798⟩,⟨Z1823,(R Z6228 u116 116),Z1823,Z1823⟩,⟨(R u121 Z2954 121),(R Z6924 u77 77),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z4422,(R (R Z7767 u28 28) u47 47),Z4422,Z4422⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R Z4906 u84 84) u91 91),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5591,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z6484 u47 47),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3388,(R Z7153 u104 104),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z421 65),(R Z5061 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1461,(R Z5784 u117 117),Z1461,Z1461⟩,⟨(R Z2396 u102 102),Z6722,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3854,(R Z7444 u28 28),Z3854,Z3854⟩⟩,⟨⟨Z654,(R Z5214 u91 91),Z654,Z654⟩,⟨(R u65 Z1692 65),Z6046,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2670,(R Z6853 u47 47),Z2670,Z2670⟩,⟨Z4224,Z7612,Z4224,Z4224⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5445 u91 91) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1839 u164 164),(R (R Z6276 u77 77) u104 104),(R Z1839 u164 164),(R Z1839 u164 164)⟩,⟨(R u57 Z3020 57),Z6946,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨Z4484,(R Z7811 u104 104),Z4484,Z4484⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4506,(R (R Z7824 u47 47) u104 104),(R u1 Z6 1)⟩,⟨(R u26 Z869 26),(R Z5452 u91 91),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨Z1859,Z6296,Z1859,Z1859⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6955,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4912 u84 84) u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1105,Z5609,Z1105,Z1105⟩,⟨Z2177,Z6512,Z2177,Z2177⟩,⟨Z3418,(R Z7173 u77 77),Z3418,Z3418⟩⟩,⟨⟨Z440,(R Z5067 u84 84),Z440,Z440⟩,⟨Z1475,(R Z5797 u107 107),Z1475,Z1475⟩,⟨(R (R Z2450 u107 107) u127 127),Z6733,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3918,(R Z7458 u47 47),Z3918,Z3918⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5228,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1701 65),Z6068,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2681,Z6859,Z2681,Z2681⟩,⟨Z4233,Z7622,Z4233,Z4233⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4591 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z915 u90 90),(R (R Z5484 u91 91) u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z1921 u102 102) u117 117),Z6348,(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6995 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4956 u91 91),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u7 Z1135 7),Z5633,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2243,(R (R Z6562 u28 28) u116 116),Z2243,Z2243⟩,⟨Z3475,(R Z7262 u47 47),Z3475,Z3475⟩⟩,⟨⟨Z493,(R Z5103 u84 84),Z493,Z493⟩,⟨Z1555,Z5838,Z1555,Z1555⟩,⟨(R (R Z2505 u104 104) u128 128),(R (R Z6776 u47 47) u77 77),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z4091,Z7503,Z4091,Z4091⟩⟩,⟨⟨(R u7 Z710 7),Z5269,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1754,Z6114,Z1754,Z1754⟩,⟨Z2825,Z6884,Z2825,Z2825⟩,⟨(R Z4352 u91 91),(R (R Z7694 u28 28) u47 47),(R Z4352 u91 91),(R Z4352 u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4628,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z974,Z5515,Z974,Z974⟩,⟨(R u7 Z1993 7),Z6386,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u63 (R (R Z3237 u47 47) u61 61) 63) u191 191),(R Z7061 u77 77),(R (R u63 (R (R Z3237 u47 47) u61 61) 63) u191 191),(R (R u63 (R (R Z3237 u47 47) u61 61) 63) u191 191)⟩⟩,⟨⟨(R u71 Z327 71),Z4997,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1207 u56 56),(R Z5678 u107 107),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u76 Z2284 76),(R Z6622 u116 116),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3546,(R Z7303 u77 77),Z3546,Z3546⟩⟩,⟨⟨(R u76 Z583 76),(R Z5136 u84 84),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R (R Z1604 u87 87) u91 91) u127 127),Z5980,(R (R (R Z1604 u87 87) u91 91) u127 127),(R (R (R Z1604 u87 87) u91 91) u127 127)⟩,⟨Z2596,Z6811,Z2596,Z2596⟩,⟨(R Z4136 u84 84),(R Z7541 u104 104),(R Z4136 u84 84),(R Z4136 u84 84)⟩⟩,⟨⟨(R Z779 u12 12),(R Z5294 u117 117),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1797,Z6188,Z1797,Z1797⟩,⟨(R u57 Z2940 57),Z6900,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z4397,(R (R Z7751 u28 28) u47 47),Z4397,Z4397⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4680 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1070 u87 87),(R Z5562 u117 117),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u57 Z2093 57),(R Z6444 u116 116),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3359,(R Z7097 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z362 71),Z5036,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),Z5762,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2342,(R (R Z6684 u104 104) u116 116),Z2342,Z2342⟩,⟨Z3691,(R (R (R Z7357 u28 28) u77 77) u104 104),Z3691,Z3691⟩⟩,⟨⟨Z603,(R Z5172 u84 84),Z603,Z603⟩,⟨Z1649,(R Z6018 u47 47),Z1649,Z1649⟩,⟨Z2657,(R Z6840 u28 28),Z2657,Z2657⟩,⟨(R Z4172 u84 84),(R Z7586 u116 116),(R Z4172 u84 84),(R Z4172 u84 84)⟩⟩,⟨⟨Z808,(R Z5429 u91 91),Z808,Z808⟩,⟨Z1828,(R Z6240 u77 77),Z1828,Z1828⟩,⟨(R u121 Z2959 121),(R (R Z6929 u47 47) u77 77),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z4436 u107 107),(R Z7787 u104 104),(R Z4436 u107 107),(R Z4436 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4556 u107 107),(R (R Z7830 u47 47) u116 116),(R u1 Z14 1)⟩,⟨Z877,(R Z5467 u91 91),Z877,Z877⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z6310 u28 28),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u121 Z3046 121),Z6965,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4916 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1113,Z5615,Z1113,Z1113⟩,⟨Z2186,Z6532,Z2186,Z2186⟩,⟨Z3427,Z7189,Z3427,Z3427⟩⟩,⟨⟨Z458,(R (R Z5088 u84 84) u91 91),Z458,Z458⟩,⟨(R Z1497 u77 77),(R (R Z5803 u107 107) u117 117),(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨Z2454,(R Z6745 u47 47),Z2454,Z2454⟩,⟨Z4056,(R Z7472 u116 116),Z4056,Z4056⟩⟩,⟨⟨Z692,Z5239,Z692,Z692⟩,⟨(R u38 Z1713 38),Z6080,(R u38 Z1713 38),(R u38 Z1713 38)⟩,⟨(R Z2691 u56 56),(R Z6864 u104 104),(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z4247,(R Z7631 u47 47),Z4247,Z4247⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4596 u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z922,(R (R Z5490 u91 91) u117 117),Z922,Z922⟩,⟨(R u38 Z1928 38),Z6356,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u126 Z3204 126),(R Z7020 u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4961 u91 91),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1143 7),Z5641,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2248,(R Z6584 u104 104),Z2248,Z2248⟩,⟨Z3500,(R (R Z7285 u104 104) u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u76 Z520 76),(R Z5115 u84 84),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u63 Z1562 63),(R Z5848 u117 117),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u57 Z2512 57),Z6795,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z4100,(R Z7510 u116 116),Z4100,Z4100⟩⟩,⟨⟨(R u7 Z722 7),(R Z5273 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1761 u102 102),Z6136,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u63 Z2840 63),Z6888,(R u63 Z2840 63),(R u63 Z2840 63)⟩,⟨(R Z4362 u91 91),(R Z7734 u28 28),(R Z4362 u91 91),(R Z4362 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4636 u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z982,Z5522,Z982,Z982⟩,⟨(R u71 Z2019 71),(R Z6396 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3321,(R Z7067 u77 77),Z3321,Z3321⟩⟩,⟨⟨Z334,Z5015,Z334,Z334⟩,⟨(R (R Z1229 u84 84) u87 87),Z5687,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u76 Z2288 76),(R Z6644 u47 47),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3551,(R Z7320 u77 77),Z3551,Z3551⟩⟩,⟨⟨(R u76 Z587 76),(R Z5151 u84 84),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z5992 u28 28),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2611,(R Z6816 u116 116),Z2611,Z2611⟩,⟨(R Z4151 u84 84),(R Z7552 u104 104),(R Z4151 u84 84),(R Z4151 u84 84)⟩⟩,⟨⟨(R u76 Z785 76),Z5301,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1816 u107 107),Z6200,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u57 Z2947 57),(R Z6907 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4404,(R (R Z7757 u28 28) u116 116),Z4404,Z4404⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4695 u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1075 u87 87) u117 117),Z5570,(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨(R u121 Z2119 121),(R Z6456 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3376,(R Z7128 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z368 71),(R Z5043 u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1358,Z5769,Z1358,Z1358⟩,⟨(R Z2347 u77 77),(R Z6694 u116 116),(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3727,(R (R (R Z7390 u77 77) u104 104) u116 116),Z3727,Z3727⟩⟩,⟨⟨Z618,(R (R Z5179 u84 84) u117 117),Z618,Z618⟩,⟨(R Z1658 u128 128),Z6030,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R Z2661 u116 116),(R (R Z6845 u28 28) u47 47),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨(R Z4195 u91 91),(R Z7591 u28 28),(R Z4195 u91 91),(R Z4195 u91 91)⟩⟩,⟨⟨(R u1 Z823 1),(R Z5435 u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1832,(R (R Z6254 u28 28) u77 77),Z1832,Z1832⟩,⟨(R u121 Z2963 121),(R Z6936 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4455 u117 117),(R (R Z7794 u47 47) u116 116),(R Z4455 u117 117),(R Z4455 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4567,(R (R Z7844 u104 104) u116 116),(R u1 Z18 1)⟩,⟨(R u26 Z884 26),(R (R Z5474 u91 91) u107 107),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R u38 Z1874 38),Z6322,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z6976,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u38 Z265 38),(R Z4928 u107 107),(R u38 Z265 38),(R u38 Z265 38)⟩,⟨Z1121,(R (R Z5621 u107 107) u117 117),Z1121,Z1121⟩,⟨Z2193,(R Z6542 u28 28),Z2193,Z2193⟩,⟨Z3443,(R Z7217 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u76 Z467 76),(R (R (R Z5093 u84 84) u91 91) u107 107),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u126 Z1535 126),Z5817,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R (R (R Z2478 u46 46) u47 47) u64 64) u176 176),(R Z6759 u104 104),(R (R (R (R Z2478 u46 46) u47 47) u64 64) u176 176),(R (R (R (R Z2478 u46 46) u47 47) u64 64) u176 176)⟩,⟨Z4071,Z7490,Z4071,Z4071⟩⟩,⟨⟨(R Z699 u77 77),Z5248,(R Z699 u77 77),(R Z699 u77 77)⟩,⟨Z1726,(R Z6092 u47 47),Z1726,Z1726⟩,⟨Z2738,Z6868,Z2738,Z2738⟩,⟨(R Z4319 u91 91),(R Z7646 u28 28),(R Z4319 u91 91),(R Z4319 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4603 u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z941,(R Z5497 u91 91),Z941,Z941⟩,⟨(R (R (R (R u38 Z1948 38) u46 46) u54 54) u166 166),Z6368,(R (R (R (R u38 Z1948 38) u46 46) u54 54) u166 166),(R (R (R (R u38 Z1948 38) u46 46) u54 54) u166 166)⟩,⟨(R u126 Z3208 126),(R Z7032 u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4975 u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1149 7),Z5665,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2256,(R Z6596 u116 116),Z2256,Z2256⟩,⟨Z3506,(R Z7293 u77 77),Z3506,Z3506⟩⟩,⟨⟨(R u76 Z575 76),(R Z5121 u84 84),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u63 Z1566 63),Z5956,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u121 Z2541 121),Z6800,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z4114,(R Z7517 u104 104),Z4114,Z4114⟩⟩,⟨⟨(R u71 Z748 71),(R Z5279 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1765,(R Z6150 u104 104),Z1765,Z1765⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6892,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,⟨Z4372,(R Z7740 u28 28),Z4372,Z4372⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4655,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1023,Z5527,Z1023,Z1023⟩,⟨(R u38 Z2032 38),Z6408,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z3325,(R Z7072 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z338 7),(R Z5021 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z5696,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R (R (R (R Z2316 u46 46) u47 47) u61 61) u173 173),(R Z6656 u104 104),(R (R (R (R Z2316 u46 46) u47 47) u61 61) u173 173),(R (R (R (R Z2316 u46 46) u47 47) u61 61) u173 173)⟩,⟨Z3642,(R Z7332 u77 77),Z3642,Z3642⟩⟩,⟨⟨(R u76 Z591 76),(R (R Z5157 u84 84) u107 107),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1634,Z6002,Z1634,Z1634⟩,⟨Z2619,Z6822,Z2619,Z2619⟩,⟨(R Z4160 u84 84),(R Z7561 u47 47),(R Z4160 u84 84),(R Z4160 u84 84)⟩⟩,⟨⟨(R u76 Z795 76),(R Z5418 u91 91),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1820,(R Z6216 u104 104),Z1820,Z1820⟩,⟨(R u121 Z2951 121),(R Z6921 u77 77),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4408 u117 117),(R (R Z7763 u28 28) u47 47),(R Z4408 u117 117),(R Z4408 u117 117)⟩⟩⟩,⟨⟨⟨Z164,(R Z4715 u117 117),Z164,Z164⟩,⟨Z1082,Z5588,Z1082,Z1082⟩,⟨Z2136,Z6472,Z2136,Z2136⟩,⟨Z3384,Z7146,Z3384,Z3384⟩⟩,⟨⟨(R u1 Z392 1),(R Z5052 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u76 Z1439 76),(R Z5775 u117 117),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u126 Z2386 126),(R Z6715 u77 77),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3799,(R Z7413 u28 28),Z3799,Z3799⟩⟩,⟨⟨Z625,(R Z5210 u91 91),Z625,Z625⟩,⟨(R u1 Z1668 1),(R Z6040 u77 77),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2665,Z6850,Z2665,Z2665⟩,⟨Z4203,(R (R Z7595 u28 28) u116 116),Z4203,Z4203⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5439 u91 91) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1836,(R Z6270 u77 77),Z1836,Z1836⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6940,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨Z4474,(R Z7808 u104 104),Z4474,Z4474⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4576 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5479 u91 91) u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1885,(R Z6332 u104 104),Z1885,Z1885⟩,⟨(R (R Z3119 u116 116) u128 128),Z6983,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z287,Z4935,Z287,Z287⟩,⟨Z1126,Z5627,Z1126,Z1126⟩,⟨(R (R Z2210 u47 47) u171 171),(R (R Z6552 u28 28) u104 104),(R (R Z2210 u47 47) u171 171),(R (R Z2210 u47 47) u171 171)⟩,⟨Z3469,(R Z7249 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z5097 u84 84) u91 91),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u126 Z1546 126),(R Z5824 u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2493,(R Z6767 u77 77),Z2493,Z2493⟩,⟨Z4083,(R Z7498 u47 47),Z4083,Z4083⟩⟩,⟨⟨(R Z703 u77 77),Z5253,(R Z703 u77 77),(R Z703 u77 77)⟩,⟨Z1741,(R Z6106 u77 77),Z1741,Z1741⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R Z6876 u104 104) u116 116),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨(R (R Z4336 u91 91) u107 107),(R Z7675 u47 47),(R (R Z4336 u91 91) u107 107),(R (R Z4336 u91 91) u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4616 u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z966 u84 84) u87 87),Z5509,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u7 Z1981 7),Z6378,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64) u191 191),(R Z7056 u77 77),(R (R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u71 Z320 71),Z4989,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1196,(R Z5673 u107 107),Z1196,Z1196⟩,⟨Z2280,Z6606,Z2280,Z2280⟩,⟨Z3522,(R Z7298 u77 77),Z3522,Z3522⟩⟩,⟨⟨(R u76 Z579 76),(R (R Z5129 u84 84) u107 107),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1582,(R Z5968 u77 77),Z1582,Z1582⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z6806,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨(R Z4124 u84 84),(R (R Z7526 u28 28) u104 104),(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩,⟨⟨Z758,Z5285,Z758,Z758⟩,⟨Z1773,Z6176,Z1773,Z1773⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),(R Z6896 u104 104),(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩,⟨Z4390,(R (R Z7746 u28 28) u116 116),Z4390,Z4390⟩⟩⟩,⟨⟨⟨Z88,Z4668,Z88,Z88⟩,⟨Z1046,(R Z5552 u107 107),Z1046,Z1046⟩,⟨Z2083,Z6424,Z2083,Z2083⟩,⟨Z3352,Z7076,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z342 7),(R Z5027 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1279 121),(R Z5756 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2321 u47 47) u61 61) u173 173),(R Z6674 u104 104),(R (R (R Z2321 u47 47) u61 61) u173 173),(R (R (R Z2321 u47 47) u61 61) u173 173)⟩,⟨Z3649,(R Z7336 u77 77),Z3649,Z3649⟩⟩,⟨⟨(R u76 Z595 76),(R (R (R Z5161 u84 84) u107 107) u117 117),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1640,(R Z6010 u104 104),Z1640,Z1640⟩,⟨(R Z2637 u179 179),Z6833,(R Z2637 u179 179),(R Z2637 u179 179)⟩,⟨(R Z4165 u84 84),Z7572,(R Z4165 u84 84),(R Z4165 u84 84)⟩⟩,⟨⟨Z799,(R Z5424 u91 91),Z799,Z799⟩,⟨Z1824,Z6232,Z1824,Z1824⟩,⟨(R u121 Z2955 121),(R Z6925 u77 77),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4424,(R Z7777 u104 104),Z4424,Z4424⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4907 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5592,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6488 u116 116),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3390,(R Z7155 u47 47),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z422 65),(R Z5063 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5789 u107 107),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2429,Z6724,Z2429,Z2429⟩,⟨Z3866,(R Z7445 u28 28),Z3866,Z3866⟩⟩,⟨⟨Z657,(R Z5215 u91 91),Z657,Z657⟩,⟨(R u65 Z1694 65),Z6052,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2674,(R Z6854 u116 116),Z2674,Z2674⟩,⟨Z4227,(R Z7613 u104 104),Z4227,Z4227⟩⟩,⟨⟨(R u65 Z851 65),(R Z5447 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1840 u164 164),(R (R Z6284 u47 47) u77 77),(R Z1840 u164 164),(R Z1840 u164 164)⟩,⟨(R u57 Z3021 57),Z6947,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨Z4486,(R Z7813 u116 116),Z4486,Z4486⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30239 ok30239)
