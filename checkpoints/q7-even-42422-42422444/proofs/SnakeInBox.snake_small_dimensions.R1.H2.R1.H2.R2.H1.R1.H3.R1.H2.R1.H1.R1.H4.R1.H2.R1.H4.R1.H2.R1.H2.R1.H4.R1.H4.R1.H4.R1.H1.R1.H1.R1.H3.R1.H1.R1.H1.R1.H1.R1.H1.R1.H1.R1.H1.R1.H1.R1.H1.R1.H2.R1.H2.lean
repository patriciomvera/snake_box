import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s35567 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 12886040640) (lf 855766396733407252) (lf 90117)) (node (lf 11476983971) (lf 9150593952646429409308) (lf 972886383511928902) (lf 11476983971)) (node (lf 8412670172896167502018) (lf 123158724870216) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 132507192058031) (lf 1130500274499485732) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 614411) (lf 16644137080) (lf 14898937876) (lf 614411)) (node (lf 6862972516324592599178) (lf 8855446056262632734764) (lf 1071978764487688286) (lf 6862972516324592599178)) (node (lf 130305886871749) (lf 8855419056655101018196) (lf 130305886871749) (lf 130305886871749)) (node (lf 3162371) (lf 1130522266477199422) (lf 3162371) (lf 3162371))) (node (node (lf 1812127763) (lf 12080021528) (lf 7305658338692754096160) (lf 1812127763)) (node (lf 11879686289) (lf 136351522422836) (lf 11879686289) (lf 11879686289)) (node (lf 136354476007636) (lf 1080989262411546724) (lf 136354476007636) (lf 136354476007636)) (node (lf 3211591) (lf 7231817306008113594376) (lf 3211591) (lf 3211591))) (node (node (lf 17594132414484) (lf 136347495776280) (lf 7969849215037097885734) (lf 17594132414484)) (node (lf 516155) (lf 1116994970223198266) (lf 516155) (lf 516155)) (node (lf 1099008066820260036) (lf 138001997414420) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 85771235967004) (lf 765688905285664780) (lf 85771235967004) (lf 85771235967004)))) (node (node (node (lf 1204359) (lf 981894679258415176) (lf 84669374873620) (lf 1204359)) (node (lf 15369281699) (lf 810742498040643628) (lf 8191237178713918963774) (lf 15369281699)) (node (lf 927851487757353094) (lf 9150611991234194735176) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 132507124990128) (lf 1130512369261789222) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 112710479126669) (lf 123154631311456) (lf 6272631657866327261206) (lf 112710479126669)) (node (lf 130303739125901) (lf 8412553066105004310580) (lf 130303739125901) (lf 130303739125901)) (node (lf 13893198023) (lf 123159932829786) (lf 13893198023) (lf 13893198023)) (node (lf 3195149) (lf 134703462809670) (lf 3195149) (lf 3195149))) (node (node (lf 46732801122309) (lf 1035933474257109016) (lf 855771897110446112) (lf 46732801122309)) (node (lf 12148170899) (lf 8855473082258443518004) (lf 12148170899) (lf 12148170899)) (node (lf 9224371956382669815962) (lf 1130494775062216712) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3252619) (lf 828753600028393480) (lf 3252619) (lf 3252619))) (node (node (lf 4228112411) (lf 98966515908636) (lf 792726999885283370) (lf 4228112411)) (node (lf 106115691389105) (lf 8265096213702441074752) (lf 106115691389105) (lf 106115691389105)) (node (lf 135805189808295) (lf 1130494776001740822) (lf 135805189808295) (lf 135805189808295)) (node (lf 1080958477897957420) (lf 6272586616372495335436) (lf 1080958477897957420) (lf 1080958477897957420)))) (node (node (node (lf 2483134469) (lf 1117004867103031372) (lf 11006148628) (lf 2483134469)) (node (lf 15503515811) (lf 109962706092076) (lf 972881980096708670) (lf 15503515811)) (node (lf 119310502125765) (lf 123158993305676) (lf 119310502125765) (lf 119310502125765)) (node (lf 2056419) (lf 16443064362) (lf 2056419) (lf 2056419))) (node (node (lf 1187975) (lf 1080990363735162982) (lf 107762206408726) (lf 1187975)) (node (lf 7449468971) (lf 7822320306140008218676) (lf 7449468971) (lf 7449468971)) (node (lf 14698569875) (lf 131956831289446) (lf 14698569875) (lf 14698569875)) (node (lf 3162395) (lf 138003608305758) (lf 3162395) (lf 3162395))) (node (node (lf 18143619751945) (lf 112157300195352) (lf 7969759141945038684196) (lf 18143619751945)) (node (lf 4161159206) (lf 109963645616186) (lf 4161159206) (lf 4161159206)) (node (lf 6510329944) (lf 1103472078054785036) (lf 6510329944) (lf 6510329944)) (node (lf 116553869885451) (lf 96766150443016) (lf 116553869885451) (lf 116553869885451))) (node (node (lf 1318945) (lf 8265006121918684200988) (lf 122057199960106) (lf 1318945)) (node (lf 14161584323) (lf 981890278997311552) (lf 14161584323) (lf 14161584323)) (node (lf 66528037642313) (lf 1130496975293464602) (lf 66528037642313) (lf 66528037642313)) (node (lf 1008905281637974068) (lf 7969732107153134878732) (lf 1008905281637974068) (lf 1008905281637974068)))) (node (node (node (lf 1237127) (lf 14630469643) (lf 111063023042580) (lf 1237127)) (node (lf 101166211170440) (lf 8486457131592242069548) (lf 13288407110) (lf 101166211170440)) (node (lf 99740291233317385788735498) (lf 8855464088253328293964) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 991320) (lf 134703463465030) (lf 991320) (lf 991320))) (node (node (lf 2214731789) (lf 1080949679992307736) (lf 6272640667264605274138) (lf 2214731789)) (node (lf 35737416622125) (lf 8855355988668131672116) (lf 35737416622125) (lf 35737416622125)) (node (lf 53332287332425) (lf 1080983764853407834) (lf 53332287332425) (lf 53332287332425)) (node (lf 3260711) (lf 720650709317615624) (lf 3260711) (lf 3260711))) (node (node (lf 120407194837147) (lf 16643981336) (lf 108862657576996) (lf 120407194837147)) (node (lf 105015911276699) (lf 123157785346106) (lf 105015911276699) (lf 105015911276699)) (node (lf 15504023779) (lf 134700240912404) (lf 15504023779) (lf 15504023779)) (node (lf 810733704162213916) (lf 7453376393276635529224) (lf 810733704162213916) (lf 810733704162213916))) (node (node (lf 864779649745649808) (lf 954848890023739420) (lf 11812012080) (lf 864779649745649808)) (node (lf 112713432342723) (lf 9150666030031676768320) (lf 112713432342723) (lf 112713432342723)) (node (lf 15906676909) (lf 134702523744288) (lf 15906676909) (lf 15906676909)) (node (lf 981886982408585274) (lf 101164465848332) (lf 981886982408585274) (lf 981886982408585274))))) (node (node (node (node (lf 286727) (lf 1035933476740448320) (lf 82470351585300) (lf 286727)) (node (lf 15235113123) (lf 9150611967044938924060) (lf 972888582535184458) (lf 15235113123)) (node (lf 8412670172895966150788) (lf 131954818023496) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131957436039342) (lf 1130512369127571492) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1663115) (lf 1035947770391609434) (lf 1071978764487606292) (lf 1663115)) (node (lf 837765199679471754) (lf 8855464070661142249516) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 129756131049668) (lf 8855446078252865290324) (lf 129756131049668) (lf 129756131049668)) (node (lf 3227907) (lf 1130534361105285182) (lf 3227907) (lf 3227907))) (node (node (lf 12013723795) (lf 1035926877187244056) (lf 7010528447911373914144) (lf 12013723795)) (node (lf 12953460881) (lf 981883681927544884) (lf 12953460881) (lf 12953460881)) (node (lf 1794139) (lf 1117019159479009382) (lf 1794139) (lf 1794139)) (node (lf 3342663) (lf 8191047997842755108872) (lf 3342663) (lf 3342663))) (node (node (lf 88521223397517) (lf 7527046286976412385308) (lf 107763280150566) (lf 88521223397517)) (node (lf 864796144299262110) (lf 8043681241621995257920) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1099008066820014244) (lf 134704670638100) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 810742500255236140) (lf 909804095509004300) (lf 810742500255236140) (lf 810742500255236140)))) (node (node (node (lf 1335435) (lf 13690830859) (lf 101165807435796) (lf 1335435)) (node (lf 11611185285) (lf 7822257251347178405932) (lf 108864402407486) (lf 11611185285)) (node (lf 1035941177349128326) (lf 1080973869248757832) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 811059) (lf 1130525563401519142) (lf 811059) (lf 811059))) (node (node (lf 112711552835717) (lf 1117015861950873696) (lf 7010528442413815775254) (lf 112711552835717)) (node (lf 792728653582860428) (lf 9150422829054728552500) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040714439) (lf 131956025983066) (lf 16040714439) (lf 16040714439)) (node (lf 3162383) (lf 16443326538) (lf 3162383) (lf 3162383))) (node (node (lf 2080579607) (lf 918844280247222296) (lf 891800694129475616) (lf 2080579607)) (node (lf 1482805) (lf 7379562422871689527354) (lf 1482805) (lf 1482805)) (node (lf 6510338079) (lf 138001058430984) (lf 6510338079) (lf 6510338079)) (node (lf 85770966892568) (lf 91268592222216) (lf 85770966892568) (lf 85770966892568))) (node (node (lf 6375858207) (lf 8486313007608072929308) (lf 101166479114282) (lf 6375858207)) (node (lf 106115624272048) (lf 8855392024062220468288) (lf 106115624272048) (lf 106115624272048)) (node (lf 1108012517094375590) (lf 1130507970141470742) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 837768496066019380) (lf 7305604284502109274124) (lf 837768496066019380) (lf 837768496066019380)))) (node (node (node (lf 9463472261) (lf 1008922871206674439) (lf 11140382740) (lf 9463472261)) (node (lf 12416508069) (lf 9150485875051465343020) (lf 1071961172301643838) (lf 12416508069)) (node (lf 118760746303684) (lf 136353133035596) (lf 118760746303684) (lf 118760746303684)) (node (lf 1859763) (lf 1130534359763107882) (lf 1859763) (lf 1859763))) (node (node (lf 1302667) (lf 136347495776267) (lf 8781650060673777647638) (lf 1302667)) (node (lf 11879702699) (lf 8412616116499787612212) (lf 11879702699) (lf 11879702699)) (node (lf 46734814781461) (lf 136355548954736) (lf 46734814781461) (lf 46734814781461)) (node (lf 3293467) (lf 5682227753418909384712) (lf 3293467) (lf 3293467))) (node (node (lf 1269787) (lf 1008922871206674456) (lf 7969786163542802956324) (lf 1269787)) (node (lf 12953526453) (lf 9150485882748046737466) (lf 12953526453) (lf 12953526453)) (node (lf 123710025179297) (lf 1130496974353940492) (lf 123710025179297) (lf 123710025179297)) (node (lf 119852807421963) (lf 999900281473581064) (lf 119852807421963) (lf 119852807421963))) (node (node (lf 53330676293661) (lf 8855301932278463594524) (lf 101166881767472) (lf 53330676293661)) (node (lf 15235342531) (lf 8486511185782886891584) (lf 15235342531) (lf 15235342531)) (node (lf 13282196226605860028488) (lf 1130511268944838682) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 1035926879670681652) (lf 7010528436916257636364) (lf 1035926879670681652) (lf 1035926879670681652)))) (node (node (node (lf 9739988966106397196292) (lf 15033524320) (lf 882809985133166612) (lf 9739988966106397196292)) (node (lf 32438747504683) (lf 119858310889516) (lf 122059347443786) (lf 32438747504683)) (node (lf 120410416439491) (lf 9150621000632472748108) (lf 120410416439491) (lf 120410416439491)) (node (lf 1121531563521802424) (lf 2056376) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 3288604689) (lf 954857684640038936) (lf 93468823470106) (lf 3288604689)) (node (lf 62126769446929) (lf 8265096207105371308084) (lf 62126769446929) (lf 62126769446929)) (node (lf 48933972287513) (lf 1026943867457142880) (lf 48933972287513) (lf 48933972287513)) (node (lf 3195179) (lf 999873890375335944) (lf 3195179) (lf 3195179))) (node (node (lf 120409073901723) (lf 1026943867054456856) (lf 999889284209819684) (lf 120409073901723)) (node (lf 1126004372998078618) (lf 136351925076026) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15504007331) (lf 134701180551188) (lf 15504007331) (lf 15504007331)) (node (lf 918820095219302428) (lf 111059801817096) (lf 918820095219302428) (lf 918820095219302428))) (node (node (lf 1008911880453079184) (lf 123155772080156) (lf 891817192172601406) (lf 1008911880453079184)) (node (lf 125907840311491) (lf 918844282260521032) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129856929895) (lf 1130512368859136032) (lf 62129856929895) (lf 62129856929895)) (node (lf 1035930178205564986) (lf 104463000387596) (lf 1035930178205564986) (lf 1035930178205564986))))) (node (node (node (node (lf 548899) (lf 1116998269764829248) (lf 765696601867108372) (lf 548899)) (node (lf 55528894275619) (lf 7084360466799689891884) (lf 15973417070) (lf 55528894275619)) (node (lf 98531217785703672605851654) (lf 9150566955237920948296) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129856913457) (lf 1130525563267301412) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 42333143932933) (lf 1117012562409111559) (lf 7010456384819777716246) (lf 42333143932933)) (node (lf 24741897609229) (lf 9150620983040286703660) (lf 24741897609229) (lf 24741897609229)) (node (lf 129756131000460) (lf 8855464092651374805076) (lf 129756131000460) (lf 129756131000460)) (node (lf 3293443) (lf 1103500669115629636) (lf 3293443) (lf 3293443))) (node (node (lf 945853788618670227) (lf 864793387331960856) (lf 792721502327144480) (lf 945853788618670227)) (node (lf 8855301943827497320592) (lf 8486511179185817124916) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 51683154083866) (lf 134699301371912) (lf 51683154083866) (lf 51683154083866)) (node (lf 3342667) (lf 8191075019440519381000) (lf 3342667) (lf 3342667))) (node (node (lf 10537353356) (lf 8412490002516081475612) (lf 8781559997477323096102) (lf 10537353356)) (node (lf 105565935485086) (lf 112163071557696) (lf 105565935485086) (lf 105565935485086)) (node (lf 57731273252903) (lf 16442523668) (lf 57731273252903) (lf 57731273252903)) (node (lf 954857684640038923) (lf 5682272791614206427148) (lf 954857684640038923) (lf 954857684640038923)))) (node (node (node (lf 1597603) (lf 1026932871938015243) (lf 909815090625380372) (lf 1597603)) (node (lf 15369281669) (lf 7379562415175108132908) (lf 8781541996272953114686) (lf 15369281669)) (node (lf 40136939708425) (lf 8043735291414593568844) (lf 40136939708425) (lf 40136939708425)) (node (lf 2056437) (lf 1130534359494672422) (lf 2056437) (lf 2056437))) (node (node (lf 7527046280383705464964) (lf 125353654567012) (lf 909828289865531414) (lf 7527046280383705464964)) (node (lf 1062946280693858444) (lf 105565196386356) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5704933443) (lf 15033253984) (lf 5704933443) (lf 5704933443)) (node (lf 3293455) (lf 1130534361910591562) (lf 3293455) (lf 3293455))) (node (node (lf 10134634630) (lf 1035937872303685656) (lf 10738270240) (lf 10134634630)) (node (lf 29140413874196) (lf 8043645209526441345082) (lf 29140413874196) (lf 29140413874196)) (node (lf 123160269373646) (lf 1130514566271811592) (lf 123160269373646) (lf 123160269373646)) (node (lf 98965106622488) (lf 7231889363602151653384) (lf 98965106622488) (lf 98965106622488))) (node (node (lf 14966595743) (lf 7084387479601361141788) (lf 104465013653546) (lf 14966595743)) (node (lf 1597507) (lf 125357211287616) (lf 1597507) (lf 1597507)) (node (lf 66527500755045) (lf 16442900502) (lf 66527500755045) (lf 66527500755045)) (node (lf 918833289358835764) (lf 7010483400919983849484) (lf 918833289358835764) (lf 918833289358835764)))) (node (node (node (lf 13221601413) (lf 1026937272333533268) (lf 101166478606356) (lf 13221601413)) (node (lf 12416508041) (lf 8412634126500250615852) (lf 122058944790596) (lf 12416508041)) (node (lf 118760746303624) (lf 8855419052257054507084) (lf 118760746303624) (lf 118760746303624)) (node (lf 2007269) (lf 1130514568956166192) (lf 2007269) (lf 2007269))) (node (node (lf 1433735) (lf 774704900767711256) (lf 7010483408616565243930) (lf 1433735)) (node (lf 11745452199) (lf 9150485879449511854132) (lf 11745452199) (lf 11745452199)) (node (lf 46734747664404) (lf 8855446081551400173658) (lf 46734747664404) (lf 46734747664404)) (node (lf 3277089) (lf 6493884492663606050824) (lf 3277089) (lf 3277089))) (node (node (lf 50031738740763) (lf 1080980466318344216) (lf 101166076461092) (lf 50031738740763)) (node (lf 136352328261812) (lf 9150503897146556252218) (lf 136352328261812) (lf 136352328261812)) (node (lf 123709958062240) (lf 1130507969470382092) (lf 123709958062240) (lf 123709958062240)) (node (lf 125353654517784) (lf 7453340364479616499720) (lf 125353654517784) (lf 125353654517784))) (node (node (lf 87045020344130017658339344) (lf 9150485866255372320796) (lf 855780693203468336) (lf 87045020344130017658339344)) (node (lf 1613893) (lf 1026926275271098432) (lf 1613893) (lf 1613893)) (node (lf 60480320979018) (lf 16845586458) (lf 60480320979018) (lf 60480320979018)) (node (lf 1116991672963498036) (lf 765688909446594572) (lf 1116991672963498036) (lf 1116991672963498036)))) (node (node (node (lf 9740205143287027277830) (lf 15436144742) (lf 104460584468500) (lf 9740205143287027277830)) (node (lf 58827831861283) (lf 136350985551916) (lf 122060286967896) (lf 58827831861283)) (node (lf 981896882577490058) (lf 123159530176596) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2056379) (lf 16443179112) (lf 2056379) (lf 2056379))) (node (node (lf 10805715081) (lf 1035922479140667416) (lf 972878684917268506) (lf 10805715081)) (node (lf 11216124835161333678096) (lf 8855392017465150701620) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 66526963769369) (lf 8855473106447699329120) (lf 66526963769369) (lf 66526963769369)) (node (lf 3211569) (lf 7305586267904576503816) (lf 3211569) (lf 3211569))) (node (node (lf 8043618172539944263818) (lf 1117015860944044056) (lf 855785095410728998) (lf 8043618172539944263818)) (node (lf 1564735) (lf 8486529196882861523002) (lf 1564735) (lf 1564735)) (node (lf 57731139264549) (lf 138000118136852) (lf 57731139264549) (lf 57731139264549)) (node (lf 10470121500) (lf 9127657480) (lf 10470121500) (lf 10470121500))) (node (node (lf 2885984291) (lf 131951865233436) (lf 104465953521726) (lf 2885984291)) (node (lf 112713432342661) (lf 8043735289215570313288) (lf 112713432342661) (lf 112713432342661)) (node (lf 7584211023) (lf 1130525562998865952) (lf 7584211023) (lf 7584211023)) (node (lf 1080966174479351866) (lf 882782499758440460) (lf 1080966174479351866) (lf 1080966174479351866))))) (node (node (node (node (lf 1204357) (lf 954873081225707592) (lf 882790193923571732) (lf 1204357)) (node (lf 10773132750418740527108) (lf 8043591158634331406380) (lf 130854232637544) (lf 10773132750418740527108)) (node (lf 113812943986883) (lf 9150593976835685220424) (lf 113812943986883) (lf 113812943986883)) (node (lf 7584153648) (lf 1130500274633703462) (lf 7584153648) (lf 7584153648))) (node (node (lf 81000834017446539126980612) (lf 1026943869671735392) (lf 7453205264187376533526) (lf 81000834017446539126980612)) (node (lf 26391299260428) (lf 7084387492795500675124) (lf 26391299260428) (lf 26391299260428)) (node (lf 7449731147) (lf 9150621005030519259220) (lf 7449731147) (lf 7449731147)) (node (lf 3227913) (lf 16443293766) (lf 3227913) (lf 3227913))) (node (node (lf 46731190542357) (lf 954868679756480536) (lf 999900283084193824) (lf 46731190542357)) (node (lf 3557187603) (lf 8486529193584326639668) (lf 3557187603) (lf 3557187603)) (node (lf 1126021967331868874) (lf 1103469878763061256) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3309929) (lf 7305649318299359805448) (lf 3309929) (lf 3309929))) (node (node (lf 2214846487) (lf 6862999529118679597084) (lf 828759099868315690) (lf 2214846487)) (node (lf 4362584112) (lf 8486421113790339317824) (lf 4362584112) (lf 4362584112)) (node (lf 131407143526567) (lf 1130488178931875862) (lf 131407143526567) (lf 131407143526567)) (node (lf 1035922479140667399) (lf 82472767504396) (lf 1035922479140667399) (lf 1035922479140667399)))) (node (node (node (lf 1409359877) (lf 112159515033676) (lf 87967909806100) (lf 1409359877)) (node (lf 8412526040113556504708) (lf 8265006130714777223212) (lf 118760007204926) (lf 8412526040113556504708)) (node (lf 57730333745221) (lf 954875278302806092) (lf 57730333745221) (lf 57730333745221)) (node (lf 2056439) (lf 1130507971483648042) (lf 2056439) (lf 2056439))) (node (node (lf 647185) (lf 1117018059967332363) (lf 101165136936982) (lf 647185)) (node (lf 4228259887) (lf 8486367063997741006900) (lf 4228259887) (lf 4228259887)) (node (lf 14698586323) (lf 15301689444) (lf 14698586323) (lf 14698586323)) (node (lf 3162391) (lf 2056296) (lf 3162391) (lf 3162391))) (node (node (lf 48929945346069) (lf 981896874993221656) (lf 7010510435711887654948) (lf 48929945346069)) (node (lf 134152768102578) (lf 864793390150582330) (lf 134152768102578) (lf 134152768102578)) (node (lf 123160269275294) (lf 1130525561388253192) (lf 123160269275294) (lf 123160269275294)) (node (lf 109960223064088) (lf 8191120055436793167880) (lf 109960223064088) (lf 109960223064088))) (node (node (lf 12819095703) (lf 837755299711893532) (lf 107763548586026) (lf 12819095703)) (node (lf 5570650179) (lf 136352327729216) (lf 5570650179) (lf 5570650179)) (node (lf 66527500755017) (lf 1130534358420930582) (lf 66527500755017) (lf 66527500755017)) (node (lf 12080701492) (lf 87970325725196) (lf 12080701492) (lf 12080701492)))) (node (node (node (lf 188423) (lf 1117009264881107028) (lf 101166881308692) (lf 188423)) (node (lf 12416589961) (lf 116559775957036) (lf 909835983359918150) (lf 12416589961)) (node (lf 58829979639883) (lf 8855446073854818779212) (lf 58829979639883) (lf 58829979639883)) (node (lf 16645021926) (lf 138000521297968) (lf 16645021926) (lf 16645021926))) (node (node (lf 1695919) (lf 10469212184) (lf 87971265249306) (lf 1695919)) (node (lf 16040452263) (lf 8265060178308352278580) (lf 16040452263) (lf 16040452263)) (node (lf 134154915848402) (lf 8855464095949909688410) (lf 134154915848402) (lf 134154915848402)) (node (lf 3326245) (lf 76974940848136) (lf 3326245) (lf 3326245))) (node (node (lf 85232590957989897477251082) (lf 15301640216) (lf 104464611000356) (lf 85232590957989897477251082)) (node (lf 34088820293674) (lf 954865382698156090) (lf 34088820293674) (lf 34088820293674)) (node (lf 6778806339) (lf 16845471756) (lf 6778806339) (lf 6778806339)) (node (lf 136347495104523) (lf 8781505937789120135176) (lf 136347495104523) (lf 136347495104523))) (node (node (lf 106113677893777) (lf 116558702215196) (lf 8191246178216592326704) (lf 106113677893777)) (node (lf 55531042054213) (lf 8855473088855513284672) (lf 55531042054213) (lf 55531042054213)) (node (lf 16175177957) (lf 1130493677161185312) (lf 16175177957) (lf 16175177957)) (node (lf 900822189384204346) (lf 792710507210866700) (lf 900822189384204346) (lf 900822189384204346)))) (node (node (node (lf 1138699) (lf 16107233392) (lf 13288128532) (lf 1138699)) (node (lf 90068884532267569981440010) (lf 8855419034664868462636) (lf 15972810856) (lf 90068884532267569981440010)) (node (lf 5167988804) (lf 131955623329876) (lf 5167988804) (lf 5167988804)) (node (lf 7449862207) (lf 1130512370872401982) (lf 7449862207) (lf 7449862207))) (node (node (lf 1204243) (lf 864790088797028376) (lf 10335617050) (lf 1204243)) (node (lf 12953460911) (lf 125356405981236) (lf 12953460911) (lf 12953460911)) (node (lf 136903762026697) (lf 9150666047623862812768) (lf 136903762026697) (lf 136903762026697)) (node (lf 3350935) (lf 8191029983444245594120) (lf 3350935) (lf 3350935))) (node (node (lf 18143888236565) (lf 1117018059967332376) (lf 101166210678822) (lf 18143888236565)) (node (lf 532543) (lf 1035930175990972474) (lf 532543) (lf 532543)) (node (lf 55531914428452) (lf 134702925594644) (lf 55531914428452) (lf 55531914428452)) (node (lf 1026906486007955484) (lf 675616911396077580) (lf 1026906486007955484) (lf 1026906486007955484))) (node (node (lf 11208532131) (lf 8412724189696705167388) (lf 972885284000301124) (lf 11208532131)) (node (lf 125908377247941) (lf 954873079279550536) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449927759) (lf 1130494776941264932) (lf 7449927759) (lf 7449927759)) (node (lf 918839886428602432) (lf 693636807732150292) (lf 918839886428602432) (lf 918839886428602432)))))) (node (node (node (node (node (lf 155653) (lf 981890277923356679) (lf 10066509844) (lf 155653)) (node (lf 12013854883) (lf 8486529180390187106332) (lf 108864000032838) (lf 12013854883)) (node (lf 7822338331541218279556) (lf 125357748158536) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 131957436235982) (lf 138001058660388) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1155211) (lf 1008926172358901850) (lf 851988) (lf 1155211)) (node (lf 783720904639398026) (lf 9150593961442522431532) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 112713566560397) (lf 9150566961834990714964) (lf 112713566560397) (lf 112713566560397)) (node (lf 3187075) (lf 1130525565012131902) (lf 3187075) (lf 3187075))) (node (node (lf 3422773267) (lf 981883680853491736) (lf 7453232291282698944544) (lf 3422773267)) (node (lf 16174686381) (lf 8265123228703135580212) (lf 16174686381) (lf 16174686381)) (node (lf 136354006204616) (lf 1117018059967381604) (lf 136354006204616) (lf 136354006204616)) (node (lf 3227975) (lf 7305604282303086018568) (lf 3227975) (lf 3227975))) (node (node (lf 17594132414476) (lf 1117024657037197336) (lf 8191210143922015158310) (lf 17594132414476)) (node (lf 516143) (lf 9150666026733141884986) (lf 516143) (lf 516143)) (node (lf 1099008066820260004) (lf 138002265882644) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 1080949681804935196) (lf 101164465160204) (lf 1080949681804935196) (lf 1080949681804935196)))) (node (node (node (lf 1335431) (lf 1035937874518523976) (lf 1071941381091704852) (lf 1335431)) (node (lf 125905692565667) (lf 8855247897879028072492) (lf 882809987549134910) (lf 125905692565667)) (node (lf 8486430125394151096454) (lf 1035937872572366920) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175186096) (lf 1130514568285077542) (lf 16175186096) (lf 16175186096))) (node (node (lf 112711552868493) (lf 1080987063388209163) (lf 6493992586751244533782) (lf 112711552868493)) (node (lf 97318390243469) (lf 8486340042399976734772) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972619) (lf 125358956118106) (lf 14966972619) (lf 14966972619)) (node (lf 3244301) (lf 138001997692998) (lf 3244301) (lf 3244301))) (node (node (lf 83418980732527781374738436) (lf 105560230330392) (lf 107762877497376) (lf 83418980732527781374738436)) (node (lf 12550824099) (lf 9150620987438333214772) (lf 12550824099) (lf 12550824099)) (node (lf 1826911) (lf 1130496974085505032) (lf 1826911) (lf 1826911)) (node (lf 3187075) (lf 7010510420318724866056) (lf 3187075) (lf 3187075))) (node (node (lf 6375596059) (lf 8043591149838238384156) (lf 855785095679164458) (lf 6375596059)) (node (lf 106115691389089) (lf 8412670166292385923136) (lf 106115691389089) (lf 106115691389089)) (node (lf 1108016365720846534) (lf 1130496975025029142) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 1116987273641295879) (lf 6493947545257412608012) (lf 1116987273641295879) (lf 1116987273641295879)))) (node (node (node (lf 4630618117) (lf 14228185172) (lf 90166933094420) (lf 4630618117)) (node (lf 15503581351) (lf 8265042159511796252716) (lf 8781623061066245931070) (lf 15503581351)) (node (lf 110514274869385) (lf 125358016593996) (lf 110514274869385) (lf 110514274869385)) (node (lf 2056403) (lf 16845717546) (lf 2056403) (lf 2056403))) (node (node (lf 1302673) (lf 1117019160754192486) (lf 108861718052886) (lf 1302673)) (node (lf 4228243495) (lf 109963242962996) (lf 4228243495) (lf 4228243495)) (node (lf 981901281160872082) (lf 136354877866086) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3195163) (lf 1130534363252768862) (lf 3195163) (lf 3195163))) (node (node (lf 48930482233365) (lf 1117004865827602456) (lf 765702103586127908) (lf 48930482233365)) (node (lf 4161159190) (lf 8265042167208377647162) (lf 4161159190) (lf 4161159190)) (node (lf 53332622901280) (lf 1130493675819008012) (lf 53332622901280) (lf 53332622901280)) (node (lf 116557561364504) (lf 855785093397463048) (lf 116557561364504) (lf 116557561364504))) (node (node (lf 35736342749209) (lf 8412580074508629049372) (lf 855785096081817648) (lf 35736342749209)) (node (lf 15235326147) (lf 8855419045659984740416) (lf 15235326147) (lf 15235326147)) (node (lf 13282160193960349040712) (lf 1130500273828397082) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 1008905281906409524) (lf 738667311682322444) (lf 1008905281906409524) (lf 1008905281906409524)))) (node (node (node (lf 1368199) (lf 14630871130) (lf 1507348) (lf 1368199)) (node (lf 101166882275464) (lf 954857686116761644) (lf 130855172161606) (lf 101166882275464)) (node (lf 113813212455107) (lf 9150611993433217990732) (lf 113813212455107) (lf 113813212455107)) (node (lf 136905775325369) (lf 138001998348358) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3288473613) (lf 1116978477548142616) (lf 7010510430214329516058) (lf 3288473613)) (node (lf 35737416605713) (lf 9150503893848021368884) (lf 35737416605713) (lf 35737416605713)) (node (lf 66526963769429) (lf 1117012562409242714) (lf 66526963769429) (lf 66526963769429)) (node (lf 3309863) (lf 101164196724744) (lf 3309863) (lf 3309863))) (node (node (lf 102814874558611) (lf 1026940568519524376) (lf 8191246171619522560036) (lf 102814874558611)) (node (lf 105015911211163) (lf 125356808634426) (lf 105015911211163) (lf 105015911211163)) (node (lf 15369789635) (lf 137998775795732) (lf 15369789635) (lf 15369789635)) (node (lf 837755301926486044) (lf 108860778528776) (lf 837755301926486044) (lf 837755301926486044))) (node (node (lf 1008894837821505680) (lf 8855392004271011168284) (lf 130853695766576) (lf 1008894837821505680)) (node (lf 117111478853827) (lf 7822338331533634011208) (lf 117111478853827) (lf 117111478853827)) (node (lf 15906480301) (lf 138001058627616) (lf 15906480301) (lf 15906480301)) (node (lf 981886982677020730) (lf 7231979437793722482700) (lf 981886982677020730) (lf 981886982677020730))))) (node (node (node (node (lf 548871) (lf 105560230330375) (lf 720660604922314772) (lf 548871)) (node (lf 8338730055520019054755) (lf 8855473069064303984668) (lf 14497022040) (lf 8338730055520019054755)) (node (lf 8412670172896167501956) (lf 136352864600136) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1080995317645164718) (lf 1130514568150859812) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1155085) (lf 119856096428122) (lf 130849266532372) (lf 1155085)) (node (lf 1417261) (lf 9150611975841031946284) (lf 1417261) (lf 1417261)) (node (lf 112713499443340) (lf 9150593983432754987092) (lf 112713499443340) (lf 112713499443340)) (node (lf 3252619) (lf 1130514570298343492) (lf 3252619) (lf 3252619))) (node (node (lf 14161207443) (lf 98963160465432) (lf 7453250305681208459296) (lf 14161207443)) (node (lf 16174817457) (lf 8855419039062914973748) (lf 16174817457) (lf 16174817457)) (node (lf 52232909840411) (lf 9150666050922397696102) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195211) (lf 828750301493461000) (lf 3195211) (lf 3195211))) (node (node (lf 87971467575436) (lf 7822194192156302082076) (lf 7453376409769309945894) (lf 87971467575436)) (node (lf 105565935583406) (lf 8265042170506912530496) (lf 105565935583406) (lf 105565935583406)) (node (lf 1892455) (lf 138003205521428) (lf 1892455) (lf 1892455)) (node (lf 837764098019508268) (lf 9395404812) (lf 837764098019508268) (lf 837764098019508268)))) (node (node (node (lf 1597579) (lf 981896878281670732) (lf 855771894291628052) (lf 1597579)) (node (lf 15369347237) (lf 102266124582956) (lf 7969885257028256448574) (lf 15369347237)) (node (lf 1646665) (lf 1117002666804592712) (lf 1646665) (lf 1646665)) (node (lf 679987) (lf 134701315325990) (lf 679987) (lf 679987))) (node (node (lf 112711552966797) (lf 1117015860944044043) (lf 7453250300183650320406) (lf 112711552966797)) (node (lf 1062946280693907620) (lf 7379562419573154644020) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16040845519) (lf 136354072559706) (lf 16040845519) (lf 16040845519)) (node (lf 3211535) (lf 16845979722) (lf 3211535) (lf 3211535))) (node (node (lf 10256524826167014998022) (lf 954873077803057176) (lf 111061412429856) (lf 10256524826167014998022)) (node (lf 29140480991253) (lf 7527136375461634375738) (lf 29140480991253) (lf 29140480991253)) (node (lf 6376087631) (lf 1103486371437723656) (lf 6376087631) (lf 6376087631)) (node (lf 85763786211339) (lf 8781397851398063046664) (lf 85763786211339) (lf 85763786211339))) (node (node (lf 10805829787) (lf 810733701947621404) (lf 7231979454286396899370) (lf 10805829787)) (node (lf 106115624272032) (lf 9150539929242110165056) (lf 106115624272032) (lf 106115624272032)) (node (lf 1108016365720617126) (lf 1130511268676403222) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 864790093830291508) (lf 7453178237092054122508) (lf 864790093830291508) (lf 864790093830291508)))) (node (node (node (lf 11074084997) (lf 1008922873824018516) (lf 972868784883023892) (lf 11074084997)) (node (lf 11208532105) (lf 112161729380396) (lf 108864805060676) (lf 11208532105)) (node (lf 972888033719779464) (lf 8265123241897275113548) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1728691) (lf 138001058758704) (lf 1728691) (lf 1728691))) (node (node (lf 1433739) (lf 136348770959466) (lf 1071939182069088278) (lf 1433739)) (node (lf 11879702695) (lf 8486403092794760036404) (lf 11879702695) (lf 11879702695)) (node (lf 48933972254741) (lf 8412724223781565628506) (lf 48933972254741) (lf 48933972254741)) (node (lf 3178785) (lf 5903588682303826657288) (lf 3178785) (lf 3178785))) (node (node (lf 32437539397651) (lf 1026937269984591896) (lf 8191147092427720228900) (lf 32437539397651)) (node (lf 136902151184565) (lf 7822338323837052616762) (lf 136902151184565) (lf 136902151184565)) (node (lf 15101313240) (lf 1103478675124649996) (lf 15101313240) (lf 15101313240)) (node (lf 119856096296984) (lf 101164197412872) (lf 119856096296984) (lf 119856096296984))) (node (node (lf 35736342700049) (lf 9150449837458353291292) (lf 7305766433879904206896) (lf 35736342700049)) (node (lf 14161633475) (lf 1008911876761583680) (lf 14161633475) (lf 14161633475)) (node (lf 61030076801099) (lf 1130512368456482842) (lf 61030076801099) (lf 61030076801099)) (node (lf 98965375500340) (lf 7305676342096147333132) (lf 98965375500340) (lf 98965375500340)))) (node (node (node (lf 79791760533807327459983364) (lf 15301927012) (lf 891817184522125332) (lf 79791760533807327459983364)) (node (lf 58827026571307) (lf 123156845821996) (lf 13556842570) (lf 58827026571307)) (node (lf 8043708269824413548682) (lf 1117004865827848268) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1121531563521802424) (lf 134704671424600) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 9731940489) (lf 11543085080) (lf 792718203792261146) (lf 9731940489)) (node (lf 11215908654132681342992) (lf 8412670159695316156468) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526426865689) (lf 8855464099248444571744) (lf 66526426865689) (lf 66526426865689)) (node (lf 3244331) (lf 5903633718300100444168) (lf 3244331) (lf 3244331))) (node (node (lf 120409073868947) (lf 1035951066443415576) (lf 7305676356389798494246) (lf 120409073868947)) (node (lf 1126004372998013082) (lf 8486484160886587736122) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1035953273856082082) (lf 137999715434516) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 954848891969896476) (lf 8191264170624869285896) (lf 954848891969896476) (lf 954848891969896476))) (node (node (lf 1008911880453062800) (lf 125354795368476) (lf 909831590682116158) (lf 1008911880453062800)) (node (lf 125908377182403) (lf 8855355999663247949896) (lf 125908377182403) (lf 125908377182403)) (node (lf 7584211051) (lf 1130514567882424352) (lf 7584211051) (lf 7584211051)) (node (lf 102261695397895) (lf 7969849200743446724620) (lf 102261695397895) (lf 102261695397895))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116998268757737483) (lf 792718200033984532) (lf 77978150488493595035746308)) (node (lf 29140078338053) (lf 7379508371979579588652) (lf 999917876880851032) (lf 29140078338053)) (node (lf 12027736542807803314182) (lf 8486511190180933402696) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7584202856) (lf 137999715991588) (lf 7584202856) (lf 7584202856))) (node (node (lf 42334217805837) (lf 1117012563415990362) (lf 828750302432985110) (lf 42334217805837)) (node (lf 26941055082509) (lf 1080958476085968940) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695823) (lf 9150611997831264501844) (lf 1695823) (lf 1695823)) (node (lf 3318163) (lf 1130522266879852612) (lf 3318163) (lf 3318163))) (node (node (lf 29139004465171) (lf 12482723864) (lf 855785095008075808) (lf 29139004465171)) (node (lf 1466419) (lf 1008905279691817012) (lf 1466419) (lf 1466419)) (node (lf 51683154018330) (lf 1103464381204840456) (lf 51683154018330) (lf 51683154018330)) (node (lf 3318163) (lf 6272631650169745866760) (lf 3318163) (lf 3318163))) (node (node (lf 10738704524) (lf 774704904928591900) (lf 122056931524646) (lf 10738704524)) (node (lf 105015844126878) (lf 8043699256020504772672) (lf 105015844126878) (lf 105015844126878)) (node (lf 61029808365607) (lf 16845176852) (lf 61029808365607) (lf 61029808365607)) (node (lf 11543085067) (lf 6051207673089068548108) (lf 11543085067) (lf 11543085067)))) (node (node (node (lf 7158066364012550996100) (lf 1026932874555457612) (lf 10737680404) (lf 7158066364012550996100)) (node (lf 125906229502117) (lf 7822284272944942678060) (lf 111063425695806) (lf 125906229502117)) (node (lf 57730333745223) (lf 8265096220299510841420) (lf 57730333745223) (lf 57730333745223)) (node (lf 2007267) (lf 1103478677137915946) (lf 2007267) (lf 2007267))) (node (node (lf 7527046286980976582794) (lf 1080989263955099748) (lf 12349259798) (lf 7527046286980976582794)) (node (lf 1433647) (lf 8043645206227906461748) (lf 1433647) (lf 1433647)) (node (lf 5704933395) (lf 131956428636256) (lf 5704933395) (lf 5704933395)) (node (lf 3326223) (lf 16443441240) (lf 3326223) (lf 3326223))) (node (node (lf 10604437638) (lf 1117002666804314136) (lf 130852622024736) (lf 10604437638)) (node (lf 3557064724) (lf 8265006138411358617658) (lf 3557064724) (lf 3557064724)) (node (lf 1008928926708908190) (lf 16442785800) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 98965375057944) (lf 7305676339897124077576) (lf 98965375057944) (lf 98965375057944))) (node (node (lf 10671579287) (lf 102265050841116) (lf 7969849217236121141290) (lf 10671579287)) (node (lf 4765294659) (lf 126456722931776) (lf 4765294659) (lf 4765294659)) (node (lf 57731273498697) (lf 16845553686) (lf 57731273498697) (lf 57731273498697)) (node (lf 954862086109429812) (lf 7231844329804901122060) (lf 954862086109429812) (lf 954862086109429812)))) (node (node (node (lf 13221798021) (lf 1026937269984591883) (lf 855777391849848852) (lf 13221798021)) (node (lf 12416589989) (lf 8486421102795223040044) (lf 13154189380) (lf 12416589989)) (node (lf 118760746287240) (lf 9150566957436944203852) (lf 118760746287240) (lf 118760746287240)) (node (lf 2007253) (lf 16443113520) (lf 2007253) (lf 2007253))) (node (node (lf 1695879) (lf 810733698323546136) (lf 7231844337501482516506) (lf 1695879)) (node (lf 12819226795) (lf 7822338320538517733428) (lf 12819226795) (lf 12819226795)) (node (lf 48384216432660) (lf 9150593986731289870426) (lf 48384216432660) (lf 48384216432660)) (node (lf 3178789) (lf 7010393326728413020168) (lf 3178789) (lf 3178789))) (node (node (lf 50031738707987) (lf 1117009263874179096) (lf 7231979450987862016036) (lf 50031738707987)) (node (lf 1531963) (lf 116560715481146) (lf 1531963) (lf 1531963)) (node (lf 15101264032) (lf 1130512367516958732) (lf 15101264032) (lf 15101264032)) (node (lf 9329000472) (lf 104462731952136) (lf 9329000472) (lf 9329000472))) (node (node (lf 87046200935750735069642768) (lf 8412634117704157593628) (lf 107763951239216) (lf 87046200935750735069642768)) (node (lf 55530505150531) (lf 8855464081656258527296) (lf 55530505150531) (lf 55530505150531)) (node (lf 60480320978986) (lf 1130525562596212762) (lf 60480320978986) (lf 60480320978986)) (node (lf 864793387331960843) (lf 7010555458514021908492) (lf 864793387331960843) (lf 864793387331960843)))) (node (node (node (lf 13490004101) (lf 15435874315) (lf 1071961172301299732) (lf 13490004101)) (node (lf 90067113590792198824411146) (lf 8265123224305089069100) (lf 14496366680) (lf 90067113590792198824411146)) (node (lf 981897982089117834) (lf 125358553464916) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2056429) (lf 16845832296) (lf 2056429) (lf 2056429))) (node (node (lf 11879456905) (lf 94565113888792) (lf 7305766421785276301338) (lf 11879456905)) (node (lf 11879702701) (lf 9150539922645040398388) (lf 11879702701) (lf 11879702701)) (node (lf 66526426767385) (lf 9150621011627589025888) (lf 66526426767385) (lf 66526426767385)) (node (lf 3244337) (lf 7453160220494521352200) (lf 3244337) (lf 3244337))) (node (node (lf 8043618171440365453450) (lf 1035953265466703896) (lf 909828290939273254) (lf 8043618171440365453450)) (node (lf 4362592315) (lf 1026922976736215098) (lf 4362592315) (lf 4362592315)) (node (lf 57731139018789) (lf 134701985955860) (lf 57731139018789) (lf 57731139018789)) (node (lf 981870490002604060) (lf 999873891047030792) (lf 981870490002604060) (lf 981870490002604060))) (node (node (lf 2886000675) (lf 136349911810076) (lf 1071961177267748926) (lf 2886000675)) (node (lf 125908377215173) (lf 8265096218100487585864) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449960551) (lf 134700912672800) (lf 7449960551) (lf 7449960551)) (node (lf 1116994970222805003) (lf 108861046964236) (lf 1116994970222805003) (lf 1116994970222805003))))) (node (node (node (node (lf 1335429) (lf 954873081494143048) (lf 891797393312530452) (lf 1335429)) (node (lf 10773348923200854310916) (lf 8264952087519248678956) (lf 7305793463174249873470) (lf 10773348923200854310916)) (node (lf 127007083520195) (lf 8486529204579442917448) (lf 127007083520195) (lf 127007083520195)) (node (lf 132507192107185) (lf 138001058676774) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 81000834017453136398098442) (lf 1035951068658057312) (lf 87970996813846) (lf 81000834017453136398098442)) (node (lf 97318390292645) (lf 7379535397975390371892) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989319) (lf 1080980466318524500) (lf 6375989319) (lf 6375989319)) (node (lf 3293449) (lf 16845946950) (lf 3293449) (lf 3293449))) (node (node (lf 46732801155093) (lf 12885426200) (lf 101165808025632) (lf 46732801155093)) (node (lf 483379) (lf 1026919678201331764) (lf 483379) (lf 483379)) (node (lf 1126021967331868826) (lf 1130491476527284232) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3342697) (lf 7453223270889304653832) (lf 3342697) (lf 3342697))) (node (node (lf 4228128799) (lf 7084360458003596869660) (lf 7010555475006696325162) (lf 4228128799)) (node (lf 4362584096) (lf 9150503900445091135552) (lf 4362584096) (lf 4362584096)) (node (lf 127008828350631) (lf 1103469879702585366) (lf 127008828350631) (lf 127008828350631)) (node (lf 1035922481624170540) (lf 5903651734897633214476) (lf 1035922481624170540) (lf 1035922481624170540)))) (node (node (node (lf 2483101701) (lf 1080976068271767563) (lf 1071944679626637332) (lf 2483101701)) (node (lf 1368103) (lf 8412580083304722071596) (lf 122058542137406) (lf 1368103)) (node (lf 48933166948361) (lf 8855392030659290234956) (lf 48933166948361) (lf 48933166948361)) (node (lf 2023651) (lf 1130511270018580522) (lf 2023651) (lf 2023651))) (node (node (lf 647175) (lf 1117018061242564708) (lf 1071957876451164182) (lf 647175)) (node (lf 7449485359) (lf 8855301945472603127860) (lf 7449485359) (lf 7449485359)) (node (lf 14295916739) (lf 131956697071716) (lf 14295916739) (lf 14295916739)) (node (lf 3211543) (lf 16443621486) (lf 3211543) (lf 3211543))) (node (node (lf 18143619768329) (lf 1008918473160097816) (lf 828755800930730020) (lf 18143619768329)) (node (lf 134152566751396) (lf 8855301948771138011194) (lf 134152566751396) (lf 134152566751396)) (node (lf 122610177917086) (lf 1130485979237498892) (lf 122610177917086) (lf 122610177917086)) (node (lf 109960491499544) (lf 7010555456314998652936) (lf 109960491499544) (lf 109960491499544))) (node (node (lf 14966579351) (lf 8855274910680699322396) (lf 108863060230186) (lf 14966579351)) (node (lf 6644392003) (lf 8265123235300205346880) (lf 6644392003) (lf 6644392003)) (node (lf 66528037642341) (lf 1130491477735243802) (lf 66528037642341) (lf 66528037642341)) (node (lf 12080021515) (lf 720652913172807692) (lf 12080021515) (lf 12080021515)))) (node (node (node (lf 319495) (lf 1117009263874179083) (lf 855780690384781332) (lf 319495)) (node (lf 828759099600830600) (lf 8043735273822407524396) (lf 8781560015069509140550) (lf 828759099600830600)) (node (lf 58829979607107) (lf 9150593979034708475980) (lf 58829979607107) (lf 58829979607107)) (node (lf 2039929) (lf 1130534360165761072) (lf 2039929) (lf 2039929))) (node (node (lf 7600842271574581133446) (lf 1026906483658555416) (lf 720660609754202138) (lf 7600842271574581133446)) (node (lf 16040583343) (lf 8412634130898297126964) (lf 16040583343) (lf 16040583343)) (node (lf 134154714497220) (lf 9150612001129799385178) (lf 134154714497220) (lf 134154714497220)) (node (lf 3162407) (lf 8190984947447971807240) (lf 3162407) (lf 3162407))) (node (node (lf 85232590957989897410068490) (lf 15435874328) (lf 855774096133701668) (lf 85232590957989897410068490)) (node (lf 34088820293658) (lf 8855392020763685584954) (lf 34088820293658) (lf 34088820293658)) (node (lf 7181492323) (lf 1130525561656688652) (lf 7181492323) (lf 7181492323)) (node (lf 136348770959384) (lf 7453367386077380771848) (lf 136348770959384) (lf 136348770959384))) (node (node (lf 123705863938193) (lf 8043735265026314502172) (lf 111062486171696) (lf 123705863938193)) (node (lf 55531042086981) (lf 9150620994035402981440) (lf 55531042086981) (lf 55531042086981)) (node (lf 16175177933) (lf 1130494776672829472) (lf 16175177933) (lf 16175177933)) (node (lf 918836587893719098) (lf 855785093665898508) (lf 918836587893719098) (lf 918836587893719098)))) (node (node (node (lf 106507) (lf 16107266160) (lf 108858631045140) (lf 106507)) (node (lf 102816082665643) (lf 9150566939844758159404) (lf 999917871512141912) (lf 102816082665643)) (node (lf 5167988748) (lf 136353669906516) (lf 5167988748) (lf 5167988748)) (node (lf 901214) (lf 1130514569895690302) (lf 901214) (lf 901214))) (node (node (lf 1543675923) (lf 900818886352863256) (lf 999883786651680794) (lf 1543675923)) (node (lf 16174686383) (lf 126455917625396) (lf 16174686383) (lf 16174686383)) (node (lf 136904298930377) (lf 1035953265735155812) (lf 136904298930377) (lf 136904298930377)) (node (lf 3178821) (lf 5903651732698609958920) (lf 3178821) (lf 3178821))) (node (node (lf 18143888236557) (lf 1080990361923141656) (lf 1071957877524906022) (lf 18143888236557)) (node (lf 4362592303) (lf 8855473085556978401338) (lf 4362592303) (lf 4362592303)) (node (lf 57181383196708) (lf 138001460477972) (lf 57181383196708) (lf 57181383196708)) (node (lf 1026906486276390940) (lf 693631310173995020) (lf 1026906486276390940) (lf 1026906486276390940))) (node (node (lf 11476967587) (lf 8486511165991677591580) (lf 999906881764573252) (lf 11476967587)) (node (lf 117111747289221) (lf 8855392028460266979400) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449927727) (lf 1103475378200330276) (lf 7449927727) (lf 7449927727)) (node (lf 954868683179196480) (lf 720658405899026452) (lf 954868683179196480) (lf 954868683179196480)))))) (node (node (node (node (node (lf 286725) (lf 981890281211904064) (lf 972859988789870612) (lf 286725)) (node (lf 15235080355) (lf 1026906484061798428) (lf 1071965575314260038) (lf 15235080355)) (node (lf 8412634141899923931268) (lf 126457259802696) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131957436235950) (lf 1130507971080994852) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1269899) (lf 1008926172627337306) (lf 15972810772) (lf 1269899)) (node (lf 837765199746654346) (lf 8486529189186280128556) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 130305886871693) (lf 8412724220483030745172) (lf 130305886871693) (lf 130305886871693)) (node (lf 3195139) (lf 138001460822078) (lf 3195139) (lf 3195139))) (node (node (lf 5570256915) (lf 1008905279020367896) (lf 91270202834976) (lf 5570256915)) (node (lf 132504104607917) (lf 8412697181293080428596) (lf 132504104607917) (lf 132504104607917)) (node (lf 136354476007624) (lf 9150666049822886068324) (lf 136354476007624) (lf 136354476007624)) (node (lf 3260743) (lf 7453178234893030866952) (lf 3260743) (lf 3260743))) (node (node (lf 15944663597068) (lf 6641602571436743295004) (lf 855775195645329446) (lf 15944663597068)) (node (lf 106115691405487) (lf 7822320312737077985344) (lf 106115691405487) (lf 106115691405487)) (node (lf 1099004218327990436) (lf 2007060) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 1116978477548142603) (lf 855760899175251980) (lf 1116978477548142603) (lf 1116978477548142603)))) (node (node (node (lf 1597575) (lf 1035937874786959432) (lf 747685501624123412) (lf 1597575)) (node (lf 125906229436579) (lf 9150395803058917769260) (lf 8781532989073698357310) (lf 125906229436579)) (node (lf 1035937878814244998) (lf 8855473093253559795784) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16175169712) (lf 16443031590) (lf 16175169712) (lf 16175169712))) (node (node (lf 95118293049477) (lf 1080987065200279648) (lf 828753600967917590) (lf 95118293049477)) (node (lf 130304007577741) (lf 837768493851426868) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040714443) (lf 126458467762266) (lf 16040714443) (lf 16040714443)) (node (lf 3260685) (lf 1103512763877933126) (lf 3260685) (lf 3260685))) (node (node (lf 1237015) (lf 1080969471201902616) (lf 882793494874718240) (lf 1237015)) (node (lf 12550824083) (lf 1116991671688314932) (lf 12550824083) (lf 12550824083)) (node (lf 6510338139) (lf 1130500272620437512) (lf 6510338139) (lf 6510338139)) (node (lf 3219847) (lf 7305658325498614562824) (lf 3219847) (lf 3219847))) (node (node (lf 4228112407) (lf 8264952078723155656732) (lf 12349423658) (lf 4228112407)) (node (lf 106115691323553) (lf 8486457142587358347328) (lf 106115691323553) (lf 106115691323553)) (node (lf 1108016365720846502) (lf 1130500273559961622) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 1116987273641295883) (lf 7010456379322219577356) (lf 1116987273641295883) (lf 1116987273641295883)))) (node (node (node (lf 2483200005) (lf 14228217940) (lf 765703198936973332) (lf 2483200005)) (node (lf 1035923583015338118) (lf 8486403088396713525292) (lf 999903577860980798) (lf 1035923583015338118)) (node (lf 119310502125705) (lf 13691076684) (lf 119310502125705) (lf 119310502125705)) (node (lf 2056371) (lf 1130525563669954602) (lf 2056371) (lf 2056371))) (node (node (lf 1433745) (lf 131950455947370) (lf 111060741341206) (lf 1433745)) (node (lf 7449468967) (lf 8043681235024925491252) (lf 7449468967) (lf 7449468967)) (node (lf 1744981) (lf 16107044970) (lf 1744981) (lf 1744981)) (node (lf 3244315) (lf 134706147213416) (lf 3244315) (lf 3244315))) (node (node (lf 48929945329673) (lf 14227767320) (lf 7010555471708161441828) (lf 48929945329673)) (node (lf 3355754518) (lf 8412616119798322495546) (lf 3355754518) (lf 3355754518)) (node (lf 6510329888) (lf 1130494775330652172) (lf 6510329888) (lf 6510329888)) (node (lf 1105944) (lf 12349145096) (lf 1105944) (lf 1105944))) (node (node (lf 35736342732825) (lf 8486367050803601473564) (lf 12349472816) (lf 35736342732825)) (node (lf 13624729795) (lf 9150566950839874437184) (lf 13624729795) (lf 13624729795)) (node (lf 13282196222757368004680) (lf 138001058578458) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 1026919680147488820) (lf 6494019602851450667020) (lf 1026919680147488820) (lf 1026919680147488820)))) (node (node (node (lf 1630343) (lf 15033491552) (lf 118759604551700) (lf 1630343)) (node (lf 101166882259080) (lf 8855392013067104190508) (lf 999907975907491910) (lf 101166882259080)) (node (lf 120410416455883) (lf 1035940071595622476) (lf 120410416455883) (lf 120410416455883)) (node (lf 136905708437720) (lf 138002266783818) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 2214731785) (lf 810742494416699416) (lf 6494019610548032061466) (lf 2214731785)) (node (lf 62126769446957) (lf 116560312827956) (lf 62126769446957) (lf 62126769446957)) (node (lf 53332287332377) (lf 9150666044325327929434) (lf 53332287332377) (lf 53332287332377)) (node (lf 3326247) (lf 9126969352) (lf 3326247) (lf 3326247))) (node (node (lf 120407060603027) (lf 119853881704472) (lf 8191264186018032074788) (lf 120407060603027)) (node (lf 102816351084699) (lf 12483117114) (lf 102816351084699) (lf 102816351084699)) (node (lf 15369789603) (lf 137999044263956) (lf 15369789603) (lf 15369789603)) (node (lf 864776899690758172) (lf 8191246156226359771144) (lf 864776899690758172) (lf 864776899690758172))) (node (node (lf 1008911880453079196) (lf 9150539909450900865052) (lf 999895881279586352) (lf 1008911880453079196)) (node (lf 125907571876035) (lf 112163608428616) (lf 125907571876035) (lf 125907571876035)) (node (lf 1080994217999302828) (lf 1130507970812559392) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 1008908580441292858) (lf 7305766414088694906892) (lf 1008908580441292858) (lf 1008908580441292858))))) (node (node (node (node (lf 286739) (lf 105562445267008) (lf 738675003700232212) (lf 286739)) (node (lf 1351717) (lf 1116978477548781596) (lf 14899675230) (lf 1351717)) (node (lf 1630279) (lf 8265123239698251857992) (lf 1630279) (lf 1630279)) (node (lf 131407076245678) (lf 16443015204) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 42333143965709) (lf 1080983764853276683) (lf 5903651740395191353366) (lf 42333143965709)) (node (lf 26941055131685) (lf 1035922479409578028) (lf 26941055131685) (lf 26941055131685)) (node (lf 129756131049612) (lf 8486529211176512684116) (lf 129756131049612) (lf 129756131049612)) (node (lf 3260675) (lf 16443277380) (lf 3260675) (lf 3260675))) (node (node (lf 12013756563) (lf 1080962874132037656) (lf 93469226123296) (lf 12013756563)) (node (lf 16174686353) (lf 9150566944242804670516) (lf 16174686353) (lf 16174686353)) (node (lf 50033349713947) (lf 1117024657037197418) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260747) (lf 87970057289736) (lf 3260747) (lf 3260747))) (node (node (lf 10738704538) (lf 94568469331996) (lf 108862791794726) (lf 10738704538)) (node (lf 105565935583390) (lf 9150485886046581620800) (lf 105565935583390) (lf 105565935583390)) (node (lf 61029942616135) (lf 134705073340436) (lf 61029942616135) (lf 61029942616135)) (node (lf 864785695783780396) (lf 76972793430028) (lf 864785695783780396) (lf 864785695783780396)))) (node (node (node (lf 1335443) (lf 1008918475777507404) (lf 882793492458504212) (lf 1335443)) (node (lf 12148056197) (lf 837764095804915756) (lf 8191246185913173721150) (lf 12148056197)) (node (lf 48933166964805) (lf 9150666034429723279432) (lf 48933166964805) (lf 48933166964805)) (node (lf 6577340466) (lf 137999850209318) (lf 6577340466) (lf 6577340466))) (node (node (lf 6346382602072256233604) (lf 1117015862219309152) (lf 828759098526138390) (lf 6346382602072256233604)) (node (lf 1062946280693907596) (lf 7527136372163099492404) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1728595) (lf 125359358771296) (lf 1728595) (lf 1728595)) (node (lf 3244303) (lf 1130525565817438282) (lf 3244303) (lf 3244303))) (node (node (lf 86871553228934) (lf 13422362648) (lf 909815092638990368) (lf 86871553228934)) (node (lf 3557179428) (lf 7822284280641524072506) (lf 3557179428) (lf 3557179428)) (node (lf 123710025195727) (lf 1130507969201946632) (lf 123710025195727) (lf 123710025195727)) (node (lf 85771235328024) (lf 6494019600652427411464) (lf 85771235328024) (lf 85771235328024))) (node (node (lf 10805829783) (lf 8855247889082935050268) (lf 7305766430581369323562) (lf 10805829783)) (node (lf 106115624206496) (lf 119859653066816) (lf 106115624206496) (lf 106115624206496)) (node (lf 9076870067985174806694) (lf 1130512368188047382) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 900818890580885556) (lf 693631315408535564) (lf 900818890580885556) (lf 900818890580885556)))) (node (node (node (lf 13221568645) (lf 1008922871206674443) (lf 91266444738580) (lf 13221568645)) (node (lf 12416589991) (lf 8043699245025388494892) (lf 111063828348996) (lf 12416589991)) (node (lf 110514207752328) (lf 8486484170782192386124) (lf 110514207752328) (lf 110514207752328)) (node (lf 9224480056518695862450) (lf 1130507971886301232) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1695883) (lf 1117024657037197323) (lf 6125039693076896153626) (lf 1695883)) (node (lf 12819243183) (lf 900818888634728500) (lf 12819243183) (lf 12819243183)) (node (lf 48384216547396) (lf 8486511200076538052698) (lf 48384216547396) (lf 48384216547396)) (node (lf 3211553) (lf 6051162634893771505672) (lf 3211553) (lf 3211553))) (node (node (lf 50029725442067) (lf 1035944469373550616) (lf 792723701350400036) (lf 50029725442067)) (node (lf 16711622837) (lf 8412634134196832010298) (lf 16711622837) (lf 16711622837)) (node (lf 123709958062240) (lf 1130500272888872972) (lf 123709958062240) (lf 123709958062240)) (node (lf 123154631229464) (lf 7231979435594699227144) (lf 123154631229464) (lf 123154631229464))) (node (node (lf 53330676293657) (lf 109961632350236) (lf 104465416306736) (lf 53330676293657)) (node (lf 15235375299) (lf 8855446067257749012544) (lf 15235375299) (lf 15235375299)) (node (lf 61030076604459) (lf 1103492969715548186) (lf 61030076604459) (lf 61030076604459)) (node (lf 1080962875944468532) (lf 7453250294686092181516) (lf 1080962875944468532) (lf 1080962875944468532)))) (node (node (node (lf 9740205138888510980100) (lf 15301640203) (lf 12751192084) (lf 9740205138888510980100)) (node (lf 58827831877675) (lf 11543593004) (lf 8781650089261079969866) (lf 58827831877675)) (node (lf 927853687049044106) (lf 9150666036628746534988) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 136905573990584) (lf 138003206307928) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 10805715085) (lf 1008900880973791256) (lf 882806692369694746) (lf 10805715085)) (node (lf 11216124826914795126800) (lf 8486457135990288580660) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 66526963769417) (lf 9150612004428334268512) (lf 66526963769417) (lf 66526963769417)) (node (lf 3309867) (lf 828744803935240200) (lf 3309867) (lf 3309867))) (node (node (lf 6862900449933387776138) (lf 123152416636952) (lf 8781415882289246978086) (lf 6862900449933387776138)) (node (lf 1126002723126591642) (lf 981886980462428218) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1876069) (lf 134701314785300) (lf 1876069) (lf 1876069)) (node (lf 954848888546885643) (lf 118756383326216) (lf 954848888546885643) (lf 954848888546885643))) (node (node (lf 1335331) (lf 126454307012636) (lf 12752191550) (lf 1335331)) (node (lf 117111747322053) (lf 9150503904843137646664) (lf 117111747322053) (lf 117111747322053)) (node (lf 7584211047) (lf 16442982432) (lf 7584211047) (lf 7584211047)) (node (lf 102261695397899) (lf 855760901994168332) (lf 102261695397899) (lf 102261695397899))))) (node (node (node (node (lf 1106053) (lf 1116998270033264704) (lf 101165404733460) (lf 1106053)) (node (lf 55528894341157) (lf 7527082324569524437036) (lf 118759604682840) (lf 55528894341157)) (node (lf 12027736546106405347334) (lf 1008916274808094792) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 62129789796400) (lf 1130534359360454692) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 80999653353768227677749252) (lf 1117012562409111563) (lf 7010483406417541988374) (lf 80999653353768227677749252)) (node (lf 26391299309580) (lf 1116987273641803820) (lf 26391299309580) (lf 26391299309580)) (node (lf 5302214727) (lf 1035944469642133588) (lf 5302214727) (lf 5302214727)) (node (lf 3178761) (lf 1130525565414785092) (lf 3178761) (lf 3178761))) (node (node (lf 46732801122323) (lf 102261695397912) (lf 12349341728) (lf 46732801122323)) (node (lf 434227) (lf 8855446060660679245876) (lf 434227) (lf 434227)) (node (lf 50033282596890) (lf 1130485978969063432) (lf 50033282596890) (lf 50033282596890)) (node (lf 3178857) (lf 6493992579054663139336) (lf 3178857) (lf 3178857))) (node (node (lf 1302559) (lf 8855211860285916020764) (lf 11140923430) (lf 1302559)) (node (lf 1581121) (lf 8265060184905422045248) (lf 1581121) (lf 1581121)) (node (lf 61029808136231) (lf 134706147213332) (lf 61029808136231) (lf 61029808136231)) (node (lf 11543863340) (lf 6272568601973985820684) (lf 11543863340) (lf 11543863340)))) (node (node (node (lf 1089541) (lf 1035940073810214988) (lf 972865486348091412) (lf 1089541)) (node (lf 125905692565637) (lf 105564659515436) (lf 7969903271426765963326) (lf 125905692565637)) (node (lf 48933166964745) (lf 8412670172889455689804) (lf 48933166964745) (lf 48933166964745)) (node (lf 2007251) (lf 1130500274902138922) (lf 2007251) (lf 2007251))) (node (node (lf 7527046286980775231620) (lf 1080989262411497483) (lf 972878684648833046) (lf 7527046286980775231620)) (node (lf 3288719403) (lf 8265006135112823734324) (lf 3288719403) (lf 3288719403)) (node (lf 6107586627) (lf 136354475212896) (lf 6107586627) (lf 6107586627)) (node (lf 3195157) (lf 16846143582) (lf 3195157) (lf 3195157))) (node (node (lf 18143619768341) (lf 954875276826345496) (lf 999887085186564128) (lf 18143619768341)) (node (lf 101716973740197) (lf 8412580091001303466042) (lf 101716973740197) (lf 101716973740197)) (node (lf 123160269373598) (lf 16845438984) (lf 123160269373598) (lf 123160269373598)) (node (lf 102263909990424) (lf 7453250292487068925960) (lf 102263909990424) (lf 102263909990424))) (node (node (lf 12819095707) (lf 8264979100320919928860) (lf 855777394668585002) (lf 12819095707)) (node (lf 5033730115) (lf 12885770304) (lf 5033730115) (lf 5033730115)) (node (lf 66528037642343) (lf 1130525562327777302) (lf 66528037642343) (lf 66528037642343)) (node (lf 954862082686615563) (lf 7305631306099873546252) (lf 954862082686615563) (lf 954862082686615563)))) (node (node (node (lf 882795696314450053) (lf 116557293109332) (lf 909820588183601172) (lf 882795696314450053)) (node (lf 11879620745) (lf 918828889097732140) (lf 111063962566726) (lf 11879620745)) (node (lf 1663051) (lf 8412724216084984234060) (lf 1663051) (lf 1663051)) (node (lf 2007221) (lf 16845766704) (lf 2007221) (lf 2007221))) (node (node (lf 1433759) (lf 864776894657298456) (lf 7305631313796454940698) (lf 1433759)) (node (lf 16040452267) (lf 112162266251316) (lf 16040452267) (lf 16040452267)) (node (lf 119311307530437) (lf 8486529214475047567450) (lf 119311307530437) (lf 119311307530437)) (node (lf 3195173) (lf 7305541231908302716936) (lf 3195173) (lf 3195173))) (node (node (lf 85231410240267290920763402) (lf 14630469656) (lf 7305766427282834440228) (lf 85231410240267290920763402)) (node (lf 34638576050203) (lf 8265096210403906191418) (lf 34638576050203) (lf 34638576050203)) (node (lf 6913040483) (lf 1130514566540247052) (lf 6913040483) (lf 6913040483)) (node (lf 131950724382744) (lf 8191210127429340741640) (lf 131950724382744) (lf 131950724382744))) (node (node (lf 106113677910173) (lf 8486421093999130017820) (lf 882802290967740464) (lf 106113677910173)) (node (lf 46734412161093) (lf 9150611986836148224064) (lf 46734412161093) (lf 46734412161093)) (node (lf 60480320782378) (lf 137999044902938) (lf 60480320782378) (lf 60480320782378)) (node (lf 864793392365174842) (lf 7305703363693911605260) (lf 864793392365174842) (lf 864793392365174842)))) (node (node (node (lf 13490069641) (lf 15436177510) (lf 13153894420) (lf 13490069641)) (node (lf 90068884478223274941366282) (lf 8486484153190006341676) (lf 130856380121176) (lf 90068884478223274941366282)) (node (lf 1679437) (lf 126458065109076) (lf 1679437) (lf 1679437)) (node (lf 2007277) (lf 138004682702958) (lf 2007277) (lf 2007277))) (node (node (lf 11879587985) (lf 1080958476085461016) (lf 107762474844186) (lf 11879587985)) (node (lf 106114751783085) (lf 119858847760436) (lf 106114751783085) (lf 106114751783085)) (node (lf 123709622493385) (lf 1080987063388291168) (lf 123709622493385) (lf 123709622493385)) (node (lf 3260721) (lf 82472499068936) (lf 3260721) (lf 3260721))) (node (node (lf 8043618172539877081226) (lf 125351439925272) (lf 12349390886) (lf 8043618172539877081226)) (node (lf 4362592315) (lf 8855464078357723643962) (lf 4362592315) (lf 4362592315)) (node (lf 57181383442500) (lf 16443179028) (lf 57181383442500) (lf 57181383442500)) (node (lf 1008892087498440732) (lf 8781650052977196253192) (lf 1008892087498440732) (lf 1008892087498440732))) (node (node (lf 3422904355) (lf 981870487788011548) (lf 909834889216999492) (lf 3422904355)) (node (lf 117111478853765) (lf 8412670170690432434248) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449960527) (lf 137999447556128) (lf 7449960527) (lf 7449960527)) (node (lf 1116994971498381370) (lf 8191246158425383026700) (lf 1116994971498381370) (lf 1116994971498381370))))) (node (node (node (node (lf 1597573) (lf 13422878792) (lf 909811792090447892) (lf 1597573)) (node (lf 11611185315) (lf 8412526040109193527340) (lf 107764890763326) (lf 11611185315)) (node (lf 127007486189767) (lf 1026930673317609544) (lf 127007486189767) (lf 127007486189767)) (node (lf 16175186156) (lf 1130507971215212582) (lf 16175186156) (lf 16175186156))) (node (node (lf 86321394720901) (lf 1035951068926492768) (lf 7969714098252183502870) (lf 86321394720901)) (node (lf 97318390292621) (lf 7822257255745224917044) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731143) (lf 1117009263874359380) (lf 7449731143) (lf 7449731143)) (node (lf 3326217) (lf 1103500669249847366) (lf 3326217) (lf 3326217))) (node (node (lf 29139004465157) (lf 1008911876090232856) (lf 104464342564896) (lf 29139004465157)) (node (lf 12550840499) (lf 8855464075059188760628) (lf 12550840499) (lf 12550840499)) (node (lf 1126021967331803290) (lf 1130493675550572552) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3285391) (lf 8191093033839028895752) (lf 3285391) (lf 3285391))) (node (node (lf 6375612447) (lf 7527082315773431414812) (lf 7305703380186586021930) (lf 6375612447)) (node (lf 35738289045536) (lf 116561118134336) (lf 35738289045536) (lf 35738289045536)) (node (lf 135805726941351) (lf 1130491477466808342) (lf 135805726941351) (lf 135805726941351)) (node (lf 94565113888779) (lf 6051225687487578062860) (lf 94565113888779) (lf 94565113888779)))) (node (node (node (lf 4630585349) (lf 1080976070084001868) (lf 765702099425329172) (lf 4630585349)) (node (lf 10847144907794593103878) (lf 864785693569187884) (lf 12751536190) (lf 10847144907794593103878)) (node (lf 57729259970569) (lf 9150539935839179931724) (lf 57729259970569) (lf 57729259970569)) (node (lf 2023635) (lf 1130512369530224682) (lf 2023635) (lf 2023635))) (node (node (lf 81605370723245044590002182) (lf 126452897759334) (lf 104463671476246) (lf 81605370723245044590002182)) (node (lf 3154468903) (lf 9150449850652492824628) (lf 3154468903) (lf 3154468903)) (node (lf 14295916691) (lf 136354743648356) (lf 14295916691) (lf 14295916691)) (node (lf 3227927) (lf 16846274670) (lf 3227927) (lf 3227927))) (node (node (lf 48930482233367) (lf 1026932871938015256) (lf 7010528450110397169700) (lf 48930482233367)) (node (lf 134152768102564) (lf 9150449853951027707962) (lf 134152768102564) (lf 134152768102564)) (node (lf 1843297) (lf 1130488178260787212) (lf 1843297) (lf 1843297)) (node (lf 112159514787864) (lf 7305703361494888349704) (lf 112159514787864) (lf 112159514787864))) (node (node (lf 14966841503) (lf 7822284264148849655836) (lf 8781541985277836836906) (lf 14966841503)) (node (lf 13356277955) (lf 8412697187890150195264) (lf 13356277955) (lf 13356277955)) (node (lf 62129454227529) (lf 1130493676758532122) (lf 62129454227529) (lf 62129454227529)) (node (lf 12080734260) (lf 7010501415318493364236) (lf 12080734260) (lf 12080734260)))) (node (node (node (lf 581639) (lf 1117009265149542484) (lf 11811553300) (lf 581639)) (node (lf 101166882275492) (lf 8265096202707324796972) (lf 118760544075846) (lf 101166882275492)) (node (lf 99739700883462732043010058) (lf 8486529206778466173004) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8121024600) (lf 138001461477438) (lf 8121024600) (lf 8121024600))) (node (node (lf 1187857) (lf 1035913683047514136) (lf 6272631660065350516762) (lf 1187857)) (node (lf 8781505959783715651750) (lf 8486421107193269551156) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 134154915848388) (lf 1035947768177016922) (lf 134154915848388) (lf 134154915848388)) (node (lf 3211559) (lf 675614712372822024) (lf 3211559) (lf 3211559))) (node (node (lf 87421711769747) (lf 868376) (lf 8781505953182282924068) (lf 87421711769747)) (node (lf 32438948806682) (lf 9150539925943575281722) (lf 32438948806682) (lf 32438948806682)) (node (lf 7181459523) (lf 137998105378828) (lf 7181459523) (lf 7181459523)) (node (lf 774704907143184412) (lf 107761266884616) (lf 774704907143184412) (lf 774704907143184412))) (node (node (lf 123708011454621) (lf 8412670146501176623132) (lf 118759067680816) (lf 123708011454621)) (node (lf 97926681079912863791333380) (lf 1080969471202246720) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16175177901) (lf 1130496975696117792) (lf 16175177901) (lf 16175177901)) (node (lf 12483354682) (lf 12349177868) (lf 12483354682) (lf 12483354682)))) (node (node (node (lf 221195) (lf 16644104312) (lf 13556596756) (lf 221195)) (node (lf 102815948431523) (lf 8412724198492798189612) (lf 8781650096957661364312) (lf 102815948431523)) (node (lf 42336164282380) (lf 8265123246295321624660) (lf 42336164282380) (lf 42336164282380)) (node (lf 901182) (lf 16443228222) (lf 901182) (lf 901182))) (node (node (lf 1812111379) (lf 918833285130780696) (lf 90170691190816) (lf 1812111379)) (node (lf 132504104607919) (lf 12080463924) (lf 132504104607919) (lf 132504104607919)) (node (lf 1117015867454554312) (lf 8855473108646722584676) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3195205) (lf 6272586614173472079880) (lf 3195205) (lf 3195205))) (node (node (lf 15944730714125) (lf 1117019159478976536) (lf 7231979452087373643814) (lf 15944730714125)) (node (lf 4362592287) (lf 9150620990736868098106) (lf 4362592287) (lf 4362592287)) (node (lf 125909316706469) (lf 134703328296980) (lf 125909316706469) (lf 125909316706469)) (node (lf 1035913685531148316) (lf 720652908340871180) (lf 1035913685531148316) (lf 1035913685531148316))) (node (node (lf 12013838499) (lf 1008892085552283676) (lf 107764488405060) (lf 12013838499)) (node (lf 125907840311429) (lf 9150539933640156676168) (lf 125907840311429) (lf 125907840311429)) (node (lf 110620845065368920025317422) (lf 1130496975964553252) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 954868683447631936) (lf 765694402843820052) (lf 954868683447631936) (lf 954868683447631936)))))) (node (node (node (node (node (lf 548869) (lf 1026926277485690944) (lf 999881586956746772) (lf 548869)) (node (lf 12013887651) (lf 8855464061865049227292) (lf 13557497930) (lf 12013887651)) (node (lf 8412670170696942895236) (lf 13422641224) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1080995317645164718) (lf 1130511269615927332) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1400971) (lf 1026940571136852058) (lf 122052770775060) (lf 1400971)) (node (lf 837764100167843978) (lf 1026915280154820652) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 130305886822541) (lf 1008922871877861460) (lf 130305886822541) (lf 130305886822541)) (node (lf 3219847) (lf 1103512763341062206) (lf 3219847) (lf 3219847))) (node (node (lf 10403111059) (lf 1026919677798285336) (lf 747685506053357600) (lf 10403111059)) (node (lf 132503030833297) (lf 8486484157588052852788) (lf 132503030833297) (lf 132503030833297)) (node (lf 1117015867454554312) (lf 1080990361923174502) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3293511) (lf 84671522357256) (lf 3293511) (lf 3293511))) (node (node (lf 17594132365324) (lf 7084324429206577840156) (lf 8781505954281794551846) (lf 17594132365324)) (node (lf 106115691405471) (lf 109964048269376) (lf 106115691405471) (lf 106115691405471)) (node (lf 9003074083391570215076) (lf 2056212) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 1116978478823964700) (lf 891789696731086860) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 1204363) (lf 1117002667811340360) (lf 765699900402040852) (lf 1204363)) (node (lf 12148121765) (lf 7084387488397454164012) (lf 7453376422963449479230) (lf 12148121765)) (node (lf 1035941177416278150) (lf 9150620998433449492552) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 811091) (lf 16845684774) (lf 811091) (lf 811091))) (node (node (lf 112710479093893) (lf 1117015860944044039) (lf 6494019608349008805910) (lf 112710479093893)) (node (lf 130303739076749) (lf 8855274923874838855732) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966972615) (lf 14630600794) (lf 14966972615) (lf 14966972615)) (node (lf 3293453) (lf 1130534361642156102) (lf 3293453) (lf 3293453))) (node (node (lf 1677910035) (lf 1116998268757737496) (lf 108862389141536) (lf 1677910035)) (node (lf 837768498751226002) (lf 9150666023434607001652) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 6510338127) (lf 134702523547656) (lf 6510338127) (lf 6510338127)) (node (lf 136348770959367) (lf 7453232278088559411208) (lf 136348770959367) (lf 136348770959367))) (node (node (lf 6375596055) (lf 8412526031313100505116) (lf 972878685991010346) (lf 6375596055)) (node (lf 106115288670369) (lf 954868681233039424) (lf 106115288670369) (lf 106115288670369)) (node (lf 1071983720075411622) (lf 138001058545686) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 1116987274916986924) (lf 7231817308207136849932) (lf 1116987274916986924) (lf 1116987274916986924)))) (node (node (node (lf 4630814725) (lf 981901276059746388) (lf 855775192826560532) (lf 4630814725)) (node (lf 11879637157) (lf 8855337969871575646252) (lf 8781650082664010203198) (lf 11879637157)) (node (lf 119310502109321) (lf 131955086458956) (lf 119310502109321) (lf 119310502109321)) (node (lf 1859795) (lf 138000118644778) (lf 1859795) (lf 1859795))) (node (node (lf 1695889) (lf 131950724382826) (lf 10067181590) (lf 1695889)) (node (lf 7449600047) (lf 8265042163909842763828) (lf 7449600047) (lf 7449600047)) (node (lf 48933972369429) (lf 16643981418) (lf 48933972369429) (lf 48933972369429)) (node (lf 3277083) (lf 630578715964833800) (lf 3277083) (lf 3277083))) (node (node (lf 48930482233353) (lf 981901273039798296) (lf 7305703376888051138596) (lf 48930482233353)) (node (lf 4161060886) (lf 8486403096093294919738) (lf 4161060886) (lf 4161060886)) (node (lf 6510280736) (lf 1103475376589717516) (lf 6510280736) (lf 6510280736)) (node (lf 1138712) (lf 972878683709308936) (lf 1138712) (lf 1138712))) (node (node (lf 53328528777241) (lf 864776897476165660) (lf 972878686393663536) (lf 53328528777241)) (node (lf 14161600707) (lf 8412724209487914467392) (lf 14161600707) (lf 14161600707)) (node (lf 13282196226605860044872) (lf 1130507970409906202) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 1026919680415924276) (lf 828755799320117260) (lf 1026919680415924276) (lf 1026919680415924276)))) (node (node (node (lf 1122313) (lf 15033171979) (lf 12348882964) (lf 1122313)) (node (lf 1400875) (lf 9150539918246993887276) (lf 8781650087062056714310) (lf 1400875)) (node (lf 120410282221763) (lf 8855473095452583051340) (lf 120410282221763) (lf 120410282221763)) (node (lf 136905708437688) (lf 2007224) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 3288473609) (lf 864785690750451736) (lf 7010528444612839030810) (lf 3288473609)) (node (lf 62125695672337) (lf 8043735278220454035508) (lf 62125695672337) (lf 62125695672337)) (node (lf 66526426865737) (lf 8486529217773582450784) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162411) (lf 972852292208459784) (lf 3162411) (lf 3162411))) (node (node (lf 120409073885339) (lf 1117012562409111576) (lf 11006705700) (lf 120409073885339)) (node (lf 1126004372998078634) (lf 131953878499386) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15504007363) (lf 134700912082964) (lf 15504007363) (lf 15504007363)) (node (lf 900805696709787676) (lf 8781541966586139164680) (lf 900805696709787676) (lf 900805696709787676))) (node (node (lf 8265006124671624773776) (lf 119857237147676) (lf 882809992917844030) (lf 8265006124671624773776)) (node (lf 117111747289283) (lf 8265060189303468556360) (lf 117111747289283) (lf 117111747289283)) (node (lf 1957999) (lf 1130511269347491872) (lf 1957999) (lf 1957999)) (node (lf 1026922978950807610) (lf 7453340366678639755276) (lf 1026922978950807610) (lf 1026922978950807610))))) (node (node (node (node (lf 548883) (lf 1080969473014235200) (lf 747682203089190932) (lf 548883)) (node (lf 29140078338083) (lf 9150666010240467468316) (lf 1507432) (lf 29140078338083)) (node (lf 12027628456416746422278) (lf 8486484168583169130568) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1974385) (lf 16845668388) (lf 1974385) (lf 1974385))) (node (node (lf 42334217707533) (lf 1080983766665396314) (lf 6272586621870053474326) (lf 42334217707533)) (node (lf 26941055131661) (lf 8855473077860397006892) (lf 26941055131661) (lf 26941055131661)) (node (lf 1062962225558880396) (lf 1026937270387376212) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3285391) (lf 16845930564) (lf 3285391) (lf 3285391))) (node (node (lf 14161240211) (lf 1116991671687872536) (lf 96767761055776) (lf 14161240211)) (node (lf 132504104607889) (lf 8412724202890844700724) (lf 132504104607889) (lf 132504104607889)) (node (lf 51683154083914) (lf 1130480481410842632) (lf 51683154083914) (lf 51683154083914)) (node (lf 3293515) (lf 7969714090555602108424) (lf 3293515) (lf 3293515))) (node (node (lf 87971467575436) (lf 8264916049926136627228) (lf 909818391173873702) (lf 87971467575436)) (node (lf 864796144299262110) (lf 7822338327135587500096) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 61029942616103) (lf 138003608223764) (lf 61029942616103) (lf 61029942616103)) (node (lf 900814492802809900) (lf 1071933684510261260) (lf 900814492802809900) (lf 900814492802809900)))) (node (node (node (lf 1597587) (lf 1008918476045942860) (lf 891800691847462932) (lf 1597587)) (node (lf 15369412773) (lf 9150422824656682041388) (lf 891817186803892286) (lf 15369412773)) (node (lf 57729259987013) (lf 116561923440716) (lf 57729259987013) (lf 57729259987013)) (node (lf 2023669) (lf 1103512761730449446) (lf 2023669) (lf 2023669))) (node (node (lf 7526974222789667537028) (lf 125351439925259) (lf 855785094336987158) (lf 7526974222789667537028)) (node (lf 1062944631225090188) (lf 7822284277342989189172) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6107603027) (lf 126458870415456) (lf 6107603027) (lf 6107603027)) (node (lf 3260687) (lf 138002266128458) (lf 3260687) (lf 3260687))) (node (node (lf 86871553228934) (lf 1026930672914726936) (lf 122056528871456) (lf 86871553228934)) (node (lf 3557179412) (lf 105565599039546) (lf 3557179412) (lf 3557179412)) (node (lf 123710025195679) (lf 1130512367248523272) (lf 123710025195679) (lf 123710025195679)) (node (lf 94567328481304) (lf 7010528434717234380808) (lf 94567328481304) (lf 94567328481304))) (node (node (lf 12819112095) (lf 9150395794262824747036) (lf 7453340383171314171946) (lf 12819112095)) (node (lf 106115221553312) (lf 123158187999296) (lf 106115221553312) (lf 106115221553312)) (node (lf 62129454243941) (lf 1130514567211335702) (lf 62129454243941) (lf 62129454243941)) (node (lf 900818890849321012) (lf 6272613637970259607564) (lf 900818890849321012) (lf 900818890849321012)))) (node (node (node (lf 11074117765) (lf 1026937269984591879) (lf 792726996127137812) (lf 11074117765)) (node (lf 11879637129) (lf 8265060173910305767468) (lf 118760409858116) (lf 11879637129)) (node (lf 972888033719779464) (lf 981896876067078220) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2040053) (lf 1130512369932877872) (lf 2040053) (lf 2040053))) (node (node (lf 1302663) (lf 1117024658312331376) (lf 6272613645666841002010) (lf 1302663)) (node (lf 16040468655) (lf 8855337974269622157364) (lf 16040468655) (lf 16040468655)) (node (lf 48384216547348) (lf 1008926170412744794) (lf 48384216547348) (lf 48384216547348)) (node (lf 3244321) (lf 6272523563778688778248) (lf 3244321) (lf 3244321))) (node (node (lf 50031738724379) (lf 116555346771992) (lf 12349374500) (lf 50031738724379)) (node (lf 16711688377) (lf 8486421110491804434490) (lf 16711688377) (lf 16711688377)) (node (lf 15101313184) (lf 138001058463756) (lf 15101313184) (lf 15101313184)) (node (lf 125351036649483) (lf 7305766411889671651336) (lf 125351036649483) (lf 125351036649483))) (node (node (lf 53330676293649) (lf 8486403079600620503068) (lf 7969849220534656024624) (lf 53330676293649)) (node (lf 8338874188302428700867) (lf 9150593972437638709312) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 58830516477995) (lf 1130514567479771162) (lf 58830516477995) (lf 58830516477995)) (node (lf 1116991671687872523) (lf 7969759128750899150860) (lf 1116991671687872523) (lf 1116991671687872523)))) (node (node (node (lf 9740205143286557491204) (lf 15301959780) (lf 972881979022753812) (lf 9740205143286557491204)) (node (lf 58827831894059) (lf 131952938975276) (lf 1071967769371410506) (lf 58827831894059)) (node (lf 981897982156300426) (lf 119860995244116) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2056411) (lf 138003608961118) (lf 2056411) (lf 2056411))) (node (node (lf 11879456909) (lf 1026915279751708696) (lf 12349292570) (lf 11879456909)) (node (lf 91882494649641645491191824) (lf 954862084163272756) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 53332287234073) (lf 1035951066711900256) (lf 53332287234073) (lf 53332287234073)) (node (lf 3178801) (lf 7010438362724686807048) (lf 3178801) (lf 3178801))) (node (node (lf 8043492070650799079562) (lf 1080987063388209176) (lf 828759099599880230) (lf 8043492070650799079562)) (node (lf 9224227823600260169882) (lf 1008908578226700346) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 57731139264581) (lf 137999849668628) (lf 57731139264581) (lf 57731139264581)) (node (lf 954848892238331932) (lf 122054918258696) (lf 954848892238331932) (lf 954848892238331932))) (node (node (lf 2617548835) (lf 10469851164) (lf 972881985465417790) (lf 2617548835)) (node (lf 125907840344261) (lf 116561655005256) (lf 125907840344261) (lf 125907840344261)) (node (lf 62129856897103) (lf 16845635616) (lf 62129856897103) (lf 62129856897103)) (node (lf 102263910383674) (lf 107761535320076) (lf 102263910383674) (lf 102263910383674))))) (node (node (node (node (lf 1138821) (lf 918844284475113544) (lf 855768595756695572) (lf 1138821)) (node (lf 55528894275589) (lf 7822230229749414133804) (lf 1071975470918910040) (lf 55528894275589)) (node (lf 12027736546106338197510) (lf 8855446071655795523656) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7584202800) (lf 1130496976098770982) (lf 7584202800) (lf 7584202800))) (node (node (lf 81000833945388945089052676) (lf 1117012563684425818) (lf 7305631311597431685142) (lf 81000833945388945089052676)) (node (lf 24741830492172) (lf 9150666019036560490540) (lf 24741830492172) (lf 24741830492172)) (node (lf 6375989323) (lf 8855473099850629562452) (lf 6375989323) (lf 6375989323)) (node (lf 3211529) (lf 1130514570432561222) (lf 3211529) (lf 3211529))) (node (node (lf 29139004497941) (lf 1116994970222805016) (lf 972878685319921696) (lf 29139004497941)) (node (lf 3959857203) (lf 9150593965840568942644) (lf 3959857203) (lf 3959857203)) (node (lf 122610245001371) (lf 1130488177992351752) (lf 122610245001371) (lf 122610245001371)) (node (lf 3228009) (lf 7010501413119470108680) (lf 3228009) (lf 3228009))) (node (node (lf 2214846491) (lf 9150359765465805717532) (lf 130853024677926) (lf 2214846491)) (node (lf 35738356162593) (lf 8412634137495366893632) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407143526599) (lf 138004682096660) (lf 131407143526599) (lf 131407143526599)) (node (lf 981879286095626284) (lf 6493929530858903093260) (lf 981879286095626284) (lf 981879286095626284)))) (node (node (node (lf 872488965) (lf 112157300195339) (lf 999887084514967572) (lf 872488965)) (node (lf 125906229436549) (lf 8043645201829859950636) (lf 909831585313407038) (lf 125906229436549)) (node (lf 57729259986953) (lf 8486457149184428113996) (lf 57729259986953) (lf 57729259986953)) (node (lf 2007219) (lf 138001058709546) (lf 2007219) (lf 2007219))) (node (node (lf 385041) (lf 1080989264223535204) (lf 999900282413105174) (lf 385041)) (node (lf 3288719399) (lf 8412580087702768582708) (lf 3288719399) (lf 3288719399)) (node (lf 6107586579) (lf 126459138850916) (lf 6107586579) (lf 6107586579)) (node (lf 3227925) (lf 2007144) (lf 3227925) (lf 3227925))) (node (node (lf 13745439023113) (lf 13690830872) (lf 1071944679627227168) (lf 13745439023113)) (node (lf 1098979476296319140) (lf 8486367067296275890234) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1008928926708908190) (lf 1130522262853320712) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 105562444922904) (lf 93467615510536) (lf 105562444922904) (lf 105562444922904))) (node (node (lf 14966579355) (lf 8412553052910864777244) (lf 8781505956480817807402) (lf 14966579355)) (node (lf 5033746499) (lf 131954281152576) (lf 5033746499) (lf 5033746499)) (node (lf 62129454243913) (lf 137998776467478) (lf 62129454243913) (lf 62129454243913)) (node (lf 954862086377865268) (lf 7453205258689818394636) (lf 954862086377865268) (lf 954862086377865268)))) (node (node (node (lf 73735) (lf 116557561544788) (lf 11408850964) (lf 73735)) (node (lf 12416491657) (lf 9150503889449974857772) (lf 8191264204709729747014) (lf 12416491657)) (node (lf 58829979623499) (lf 1008918473831350348) (lf 58829979623499) (lf 58829979623499)) (node (lf 16712130791) (lf 1130525564072607792) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695903) (lf 918820090991050776) (lf 7453205266386399789082) (lf 1695903)) (node (lf 12819226791) (lf 8043699249423435006004) (lf 12819226791) (lf 12819226791)) (node (lf 1098997070630109380) (lf 1026940568922259546) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3227941) (lf 7453115184498247565320) (lf 3227941) (lf 3227941))) (node (node (lf 85232590831888008332066826) (lf 15033171992) (lf 7453340379872779288612) (lf 85232590831888008332066826)) (node (lf 32439015923739) (lf 8412670162993851039802) (lf 32439015923739) (lf 32439015923739)) (node (lf 7181475939) (lf 16442818572) (lf 7181475939) (lf 7181475939)) (node (lf 136348502523928) (lf 855758702970912776) (lf 136348502523928) (lf 136348502523928))) (node (node (lf 123705863954589) (lf 9150503880653881835548) (lf 108863462883376) (lf 123705863954589)) (node (lf 55530505183301) (lf 1035933474525855808) (lf 55530505183301) (lf 55530505183301)) (node (lf 58830449360938) (lf 1130534358689366042) (lf 58830449360938) (lf 58830449360938)) (node (lf 900822189115768890) (lf 7969786150348663422988) (lf 900822189115768890) (lf 900822189115768890)))) (node (node (node (lf 900799099506311300) (lf 1138794) (lf 107759119400980) (lf 900799099506311300)) (node (lf 90068884532267570048622602) (lf 981879283881033772) (lf 14899019870) (lf 90068884532267570048622602)) (node (lf 42336231399437) (lf 14227947604) (lf 42336231399437) (lf 42336231399437)) (node (lf 16779215084) (lf 1130511271360757822) (lf 16779215084) (lf 16779215084))) (node (node (lf 792721505079361672) (lf 1116987273641295896) (lf 108861986488346) (lf 792721505079361672)) (node (lf 132503030849709) (lf 123157382692916) (lf 132503030849709) (lf 132503030849709)) (node (lf 136904298930389) (lf 1117015860944126048) (lf 136904298930389) (lf 136904298930389)) (node (lf 3309873) (lf 7969669054559328321544) (lf 3309873) (lf 3309873))) (node (node (lf 1286173) (lf 1080989262411497496) (lf 972878685722574886) (lf 1286173)) (node (lf 4362592303) (lf 9150611983537613340730) (lf 4362592303) (lf 4362592303)) (node (lf 57181383442468) (lf 16845832212) (lf 57181383442468) (lf 57181383442468)) (node (lf 1008892087766876188) (lf 1071931485487693832) (lf 1008892087766876188) (lf 1008892087766876188))) (node (node (lf 6644129827) (lf 9150566931048665137180) (lf 13154844740) (lf 6644129827)) (node (lf 125907571875973) (lf 8486457146985404858440) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449960495) (lf 1130534359092019232) (lf 7449960495) (lf 7449960495)) (node (lf 900825487650652224) (lf 999876090070286348) (lf 900825487650652224) (lf 900825487650652224))))) (node (node (node (node (lf 1138823) (lf 13422911560) (lf 10334978068) (lf 1138823)) (node (lf 12148056227) (lf 8486313016404165951532) (lf 7969876249829001691198) (lf 12148056227)) (node (lf 127007486173379) (lf 8855464086054305038408) (lf 127007486173379) (lf 127007486173379)) (node (lf 132507124990128) (lf 1103490771497566246) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 95118293082253) (lf 123154362876000) (lf 8191075027137100775446) (lf 95118293082253)) (node (lf 95119232770189) (lf 8264979113515059462196) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449862223) (lf 9150666041026793046100) (lf 7449862223) (lf 7449862223)) (node (lf 3178765) (lf 1130525565549002822) (lf 3178765) (lf 3178765))) (node (node (lf 46732801187861) (lf 1026926274868150296) (lf 7969849211738563002400) (lf 46732801187861)) (node (lf 12148170915) (lf 9150611980239078457396) (lf 12148170915) (lf 12148170915)) (node (lf 1126020317460381850) (lf 1103473177297993736) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3309935) (lf 6272640657369000624136) (lf 3309935) (lf 3309935))) (node (node (lf 2080595991) (lf 7822230220953321111580) (lf 7969786166841337839658) (lf 2080595991)) (node (lf 4362469408) (lf 8043735284817523802176) (lf 4362469408) (lf 4362469408)) (node (lf 131407143297191) (lf 1130493676490096662) (lf 131407143297191) (lf 131407143297191)) (node (lf 94567328989228) (lf 6125012663782550487052) (lf 94567328989228) (lf 94567328989228)))) (node (node (node (lf 1409392645) (lf 1117004865827602443) (lf 792723697592205332) (lf 1409392645)) (node (lf 11745419427) (lf 9150449846254446313516) (lf 130854635290686) (lf 11745419427)) (node (lf 57730333745161) (lf 119860458373196) (lf 57730333745161) (lf 57730333745161)) (node (lf 2023603) (lf 1130514568553513002) (lf 2023603) (lf 2023603))) (node (node (lf 1187979) (lf 126453166194790) (lf 855766399552307222) (lf 1187979)) (node (lf 4228243499) (lf 7527172400960118521908) (lf 4228243499) (lf 4228243499)) (node (lf 14698569923) (lf 15435907174) (lf 14698569923) (lf 14698569923)) (node (lf 3277079) (lf 134704670769240) (lf 3277079) (lf 3277079))) (node (node (lf 48929945346057) (lf 1035940071326973976) (lf 7305676355290286866468) (lf 48929945346057)) (node (lf 4228177943) (lf 7822320309438543102010) (lf 4228177943) (lf 4228177943)) (node (lf 53332690018337) (lf 1130491476795719692) (lf 53332690018337) (lf 53332690018337)) (node (lf 116557292929048) (lf 7453277314084833198088) (lf 116557292929048) (lf 116557292929048))) (node (node (lf 8191210140627843104918) (lf 105563585773596) (lf 111062083518506) (lf 8191210140627843104918)) (node (lf 13624713411) (lf 8486484164185122619456) (lf 13624713411) (lf 13624713411)) (node (lf 66527500738633) (lf 1130494776270176282) (lf 66527500738633) (lf 66527500738633)) (node (lf 981883684142137396) (lf 7305649320498383061004) (lf 981883684142137396) (lf 981883684142137396)))) (node (node (node (lf 1122439) (lf 14630838362) (lf 104465953177620) (lf 1122439)) (node (lf 96768164659336) (lf 8412670155297269645356) (lf 122059079008326) (lf 96768164659336)) (node (lf 99740291179273090748661770) (lf 1026932872340865100) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 991336) (lf 134703329247300) (lf 991336) (lf 991336))) (node (node (lf 1140957193) (lf 85769020735512) (lf 6493992588950267789338) (lf 1140957193)) (node (lf 1450033) (lf 918833287144243252) (lf 1450033) (lf 1450033)) (node (lf 1777753) (lf 8855473103149164445786) (lf 1777753) (lf 1777753)) (node (lf 3227943) (lf 693629111150739464) (lf 3227943) (lf 3227943))) (node (node (lf 102815008792731) (lf 16107044888) (lf 107763145932836) (lf 102815008792731)) (node (lf 105015911276715) (lf 119859250413626) (lf 105015911276715) (lf 105015911276715)) (node (lf 7181459491) (lf 1130534357749841932) (lf 7181459491) (lf 7181459491)) (node (lf 810733703893778460) (lf 882780300735184904) (lf 810733703893778460) (lf 810733703893778460))) (node (node (lf 123708011454609) (lf 8486457122796149047324) (lf 122057602613296) (lf 123708011454609)) (node (lf 97926681115941660810297348) (lf 1116998268758081600) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676941) (lf 1130500274231050272) (lf 15906676941) (lf 15906676941)) (node (lf 12483387450) (lf 972878683977744396) (lf 12483387450) (lf 12483387450)))) (node (node (node (lf 352267) (lf 16643981323) (lf 14496235540) (lf 352267)) (node (lf 102816082649251) (lf 1008900881645305900) (lf 1071975465952804952) (lf 102816082649251)) (node (lf 5167939596) (lf 981901274113589332) (lf 5167939596) (lf 5167939596)) (node (lf 770110) (lf 16845881406) (lf 770110) (lf 770110))) (node (node (lf 5570207763) (lf 954862082686615576) (lf 828753601639006240) (lf 5570207763)) (node (lf 12953460909) (lf 131953475846196) (lf 12953460909) (lf 12953460909)) (node (lf 123159866671304) (lf 9150621013826612281444) (lf 123159866671304) (lf 123159866671304)) (node (lf 3162439) (lf 7010456377123196321800) (lf 3162439) (lf 3162439))) (node (node (lf 18143888187405) (lf 131948912394264) (lf 7305766428382346068006) (lf 18143888187405)) (node (lf 4228341807) (lf 1080966172667363386) (lf 4228341807) (lf 4228341807)) (node (lf 130307497435301) (lf 134703462531092) (lf 130307497435301) (lf 130307497435301)) (node (lf 85770967531548) (lf 747674506507747340) (lf 85770967531548) (lf 85770967531548))) (node (node (lf 15235063971) (lf 8855446047466539712540) (lf 13289062470) (lf 15235063971)) (node (lf 125908377182341) (lf 119860189937736) (lf 125908377182341) (lf 125908377182341)) (node (lf 132507192058063) (lf 1103478676735262756) (lf 132507192058063) (lf 132507192058063)) (node (lf 12886007872) (lf 101165136265236) (lf 12886007872) (lf 12886007872)))))))
set_option maxRecDepth 524288 in
private def p35567 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16c9b55393894e4d020a8c2bb0cde4e1c173826d19ba01fc9b78e271d3637449b5849d02a21b7a9c8c67126ca341a9c7ce231a624dac07392ba951b2a342f580baa71b1aa4391869ea717038c14982eca713020c02480aca70f19c42f58b78a70b19c43378cdf16f6053c5055383809206429c0c499093a3a5a0a8c68b02a24df2349c6db0dc61a0c34986950e0e4d2a9bfc68b26fb1ab405e537b817a1aa435686830d161a54381934ba69601b29bcc0bd08221ab49bbc7210e054dd61698e36a6e706e498953718dc61c4c383536f80b60174710536d83da0a229b5c1f304794da60dc936780c204ca9b2c26d16f54d463389350a6c70edc20b5361805a0a229afd3371bbd4d763378499093a39449608e4ea6b7036c013812ea6b317341db850b08c14c0e0429302a68319bc29d400b8ce20b5c005819507251b1e3088eb881772a3c2f98a9280173af4363800b05ae19c405d8d0f835e0e4a05dc67126a20b0403f932f26120b5c338824904a20e2c1c98395037a06e405d9341001234fc69d8d4325fa343a9a0cddf1c02349497e8da4801301fc14780e3001102ee33780bb0932127c24e934126af4b0474f46c780164cbc98482d71d7a19c4363839285df0bbc05e5355812a0bac9a9c6a10def1c94378400b8016092433886f7035e4d461d7838aa69f1c8435e4bd997ba17cc5ec534d8ce6187a37bc2d726250bbe35882ef0d261bda9a5c0070821002615d866f05d64c04377800900b201743418da31b5a1b9c9608275269317346d7534780fa01fc6e0400b85ae19c40058392a68b37040cf8da2a67f380c1468e369a3b1c8c35c400b85ae020c99f8ebd032a06f40dc81b5035e1b1c03f82c1001638046cf8dbd1bb23844074849f264204ec70182511a394d0e0bc8d6a80173af416b8083267e1b1c160807f035e06e40de81950016377c6d28e57093e4bf49a18d24a6430164990534384a2392a97ec0590076039409d92f580d202f497e869480173af416b8083267e002c36381f1058201fc0d781b9037a065403186710cde190431c828d25ea0e2c122839505d6168c37792c10d061b9c13a85cd1b5e01649a052f581d237ba363c1af036a06e40de81951c6a37046d18e451bba0aec03e8059093e03a405e86a90d061bbc15d867107160e5417886111c8d09a638e86c6801700b498d8031003619cc16b8083267e0aac75e86710cde09041c592f507260e5405880ad01ae06540de81b9035e11d40bb8473075e094430f800b04d236946cf8d991b5e36d414685cd0a1629da134c059268217341348a930bda2a32134c5cd093219bc134828d1b7a3844709850b0c223382134cddf1b86349472b813b01ca09a2005c00b1b45381e7038d1d086238229a0c2c100fe39447058deb1d5a0a34074849f2601002e6ee8e351b82391471f80e9057601f4080849f0a16002a99fc67104020a2299ec58b082d4c9e3389326a6770adc02d867126024ce61ca838aa66f062499553358e461b6a999c7250d854cbe3398671055a0ac404382d3265d4cc6158932f83f60a22996c4a30a751c3639186fe8d1f1b0c343c7250d55002e0ab86c30d8e1a1c34786ab0e1a02f4005845c84d706bc33882cd074a0e3a134c10100b201fc338866f263a02f4134826b02aa2db436085250d061b2c0e9531d8202016498e532b8ce219bc994c08502e14c9e1d0838aa64b1a0c34a8068a64719c40d783a3071d4c86080931f817a4c76356868b0d7a04aa98dc1b525dd4c6635f871d0dc14c5e35c87230d291ad639286b4a61319c40439308a62b036429d53138ce20e4a953c089254d4c4634986e2a61f155c2e8530d8dc602f434986b0a61719c41c553038ce219bc981530985a60a12983c3a307154c1629d8ec2a607041c0ba530185d64bfe05e86ef25fb1c8c35452fb82f2365a97cc66f0936125c97bcea725823ac297ac67125e7030c978c0c507254afe11792bea5df19c433792ed810a05d2975c4a70a750e36253854a87170e3406a838aa5d3194c1f684d6a5cf080c102864c8ccf193c1a78666a5cb193c27c8664a5c7071c2a152e1829e060296fc0d90a714b763278666a5b707341cd52d98742188a96bc64f0cc94b560ee8552a5a719c41b4836b06460a0a17ec30f05fa036a968c0a103b6063a967c20905aa0a0a966c6410c6619da965c2d105054b261bc8340a58f00640178402a58b07f40fd836ca5870da41b6808703f60b4c14152c1811212841e28472a57f19541a4833698c3318495f85af0b7631a295fcc6d0b62319a630cc6318c216d462e52bd9eda3dc42198f62a5770bb495cc6db0e461bba1b6c67106d94ade06380d703c54ad60328420a567017c0788076a5631c14957c71d0d7d4ab618e8336a5570334069803283ff07f40ff864ca55301942508420a54f128c23952a580ca199432b8428a547187431282cf254312ac06d466b8cae19aa0f5c0f100be111c03b41e78182033c0f341e583d6030c0f2466d89f619b294fc64f0cd94a7607a8310a5370b3c30552999a62142c69c45358caa08bc2c445318a6a035c2985297846e0894019529589e21982949c4570a1d0a061008280a523115c2ea528f8bc619da946c4570a294a2e087816ea51332cc2718c78a50f12ec25e8032a50b0c6c1b98358a307491c916859523054a0e10082d10489) (ReplayFast.packedGroup 6 0x1fac72687ed06f22ce23f6c28b278a38d49818da51c9a36f41d681ab27860cfc1248e188fd736f433887ef0cde1fac59c834f075a2e0448a81ab02e2077494a8b6e8fd736f41bc82e305c20a2c9e293030ce21fb43f58da91c724f441468e1d1c0a07cc12b82791a5a35ec37593bb026e1c8434c80689b7b19c41d48b391a7b0de472e4d179b8a370c9d893d51b8e19c43f7828b0cde4ef406280d501b2345c6de828d0526370469e828705aa006c6eb80ad0cf2374c29b934d16fe0b9459c93c983ba0eb268bd3b127aa371c6e193bd0ce21fbc145824904ae345c07393c91b7e03646e38dc3057219c43f687eb1b820b740f982790dd61ba439087250dbe1bc49b583790b160bc43078602a77b0ae433893b10fda1fbc3f5828b050a370414693bd1b7a345c12480e71b7e37540f982790dd61ba439087250dbe1bc49b583790b16163c1788dd70c1e18129eac28b0ce24c249dc93b31b8237149919373277a24546dd8d999b3204ec68b53d39cba4f46124824d1c0a0a3472653cf892e126c9e6d3451cf54f2e73d84991d114f16042867127894f260fd8286a78f06d41c953c5850e0a1401680d525dd384e10a85bb1c254f0e13383a7266e350c6a682911c014f060d59336a77f0c6c1ad53bd84b2095c6e1828d1b794c0e0d99302a77700e46bd53b58936125c9a28dcea7674ee433881b527664ed41c753b985b64ede16680baa76b06d43388e5505f20e4a9d9c1b50ce20b7c05d82db07254ec618d838106b54ebe6e085cd1b9d4eb6257862ca5334a6468b53a98c8218e49d0c5a90c19343e68783aea7370b7c33980bb05b64c4c9c8c0d7271f189430441518936125c0a8538581d64e226b5cd6b026a367a9bfc061037204b29bac2df01753abe1d180f103c11b9e39186e69a873abc6a18d48a6a304ec034533b8cde38fc9608e3ca65f1c8436f4eaf85260a3c6fe4e8b8d9e38b639086989abb016c9d44a8d8b9a388a341c13b03a1054671192c11c4102ee05d800b1c4d02ee734805b02a235749b48ebd1caa0aec00586730c8218e405d82570c3e16943418daf1a623abc308858f12f604ec6f5932305a638fc9c8938e8d07095c10686710cde4b049d08683151a089c3638b7b16421a2e18b832c8d0719bc96093a10d161a0c308938704da391a341c97b2722348c6d181371ae102ee0a88d5d1caa002c75e86730c8218e430f85a50176382c709868b0c22163c1558dfd27222a3205dc6410c6219cc2c1825f1c5a1a0c34582ab017618442f48e47051a2a3205dc08901760a341498e3d1a92391c2ca80eb009233f40588573090638ea345c0890ce219bc99d468383de016c15d8673274a3abc345823d151a184436d82ab0d060b4c37793a705da03a46f54e2d80be19bc9608eaf0d1618442c780bb19fa4cbc2b980eb00923a2c22180768d170a2c14693091c7d0546338838b1aba4da4338866f02a21a2c6d78da301124cea345c1511aba39540058ebd0ce219bc32086390d16022496085ad1c5a385c99dc2d3051200c42398ea381ae0e4a716cea326ea38b2751c66f2582022402c82bb074638b406c82d308e638f46ee802f076212742ca80e903324c6c20b8703268e4dfa716c66f25820224338839301ae11cc01882891c7a165465f468b8ce238fc711808705a60a1414493a7051600b46f5931b01d206646e7839300fa06f499d849f1d5905466ae868b1cca002c3459351274e03640658ebd1caa19bc239802f2636386c31c86410cde4b042d686730c420aec73185951a0e05449cd468b80fe35749b48e5500163af4339866f0c8218e41d1861f0b4a38b49d793ad270a066475780e90d164b0424e8ea2a68b19bc9608e9a9c5b19bc7118e2d25821844710858d1a0d4c1e07480e71a35357672a800b1d7a4c1c73493450b9a3574074930b07464e126aecebd268a17349d88e69260e12640408e550576002c34581950332067c9d9828f270a0e8c33986410c72187c2d28bd905ca341c2c78d5d266e37525eccbd70bda2f629d9c1f30ce209d437386830dde4ce417553858ce6190431c861f0b4a4eb46fa468b80b60aec33880bd0d521ab4341868b0dde1b7c9b5838b072a17b41785345a68a4c247215345a76239a4983805b1d7a126404093691caa0aec339828b265e4e1415582571c8e348c30880e725fe06540cc9345266e37729c2d32f01060a2c9d893071d7a12640408e55001619cc338866f0c8218e41698289274e00b498d93b3267603a46dd861f0b4a37d4308858f19be4e1468384570156319a9d9c199033e36ea9d8d3071d7a126404093691caa002c33893b11b46021c169828505124e9c145802d1b3a4c6c0748d99032e4cea9d8c5cd275d1bde37486f705d94ebe33986410c72187c2d28db7275b18442c78d06a757142c6534d43851a350a983c00b260e386a9d4c03900d14c1e005867127524c1c6ed53a99d7a002c72a93692752385c2e68da100b2126404082bb0ce603a40cc861f1c5a184497f828d1bf2095c690813b12fd4ea66d080590932020415d8671010e0b4c1428289051600b498d8dbf033e4e9c6ed80e925fe184471653a78ce2343a9d2ce230b2a3a5a9d1c7250d414bfe97f82eca74316542c78ea2a73f3a6c9c98eb4a73b013c056539b80fe016c0f9936b04ea1b749ccc7250dd14e5e0ee83aea72b)) (q (ReplayFast.packedGroup 6 0x354064867103da07cc5b7407180ae01c2366c66f0d861c94366940f83a614f4298540d872a19c41c583791c39502e01d8068a813183472d540780fe390a9a5d3e51c854c9602b92f48fa70afc15a8e4c8dff015c992441381ca37ba1bbd34b0fa606ac0db81b5032a035c06a80cf0192015c33783771c523a0c6f893e501ca04ec7228e6f00fe0afc1248e1100764bf403486950e461bfc9f38ead258211cc74f803107620efc1228e950b1610c420953e781ae035424a84991d3e3b0c9a8c59f0c1937d62e68eac86ef4d2c3e981ab036a065406b80d50192015c33786711bea4f9c70e8ddb0276054472393511c2e4f14144828b005a00c40b9847302ee388c04083770e4a1a8404a8d4527da38641cb82b926010dde35586cd017a0ddc0e853518fa6391c0a8934b0356376c09d81b51c3a4f9c0ca805700fe0afc97a4e47807235ba0a8c66f02a137d606b80d51bea127c24d92f91bfb18342cf8e9a9beb4d2c0d581b500ae37d437f87230d2a37f401d8e4726a23792723cdfd007637d437f87230d2a4f949a581ab00ae391c6ee935181ca4d42a02c2c71c91391e6fa87030e421ab40d5819500ae019c03f82bf280e02f40729307049a377a6fecdf50e061c8435681ab036a065402b8e47049237f47028dd900fe0afca024e479bea1c0c39086ad27ca06ac0da81951c6e391c03f94071c09391e9f28e3702921fac06b80d5019e19cc0fc8245048e391c73285cd271e39d2a03c057057e378ca02c0e501794ffe1cb82f09c8f035c06a866f0c8218e49608b730b45382e33986249beb035c06a80cf0192015c33793ff1bea381c0fc8249048a39942c592c108e639cc73183b1086e1042703c0d70192015c033866f1c164b042398e0907620efc703840e9bfb4f9471b82491bf937d602b81b527fe4cf49f280d7019219bc6fa8e3f267611cca028e46a67b035c06a80cf019219bc73d92c108e639e401883b1267a09126fac07f27fe4d2c0d5819501ae032402b866f057e4bf46f592c108e637d46f49405876210dc20753ffa7ca4d2c0a487eb035606d40ca808127fe173471c8ddd058e38dc1249403a5fa37f29ffc05727fe500c2c593631cea167c70482491cc539d670a82491ce9500e06b80d5019e091430681f91c294ffe04093e5269606ac0da819501ae0354a01860d01024f9402b858b26c6167c73c8de927fe38f2a01ce891bee39249ffc2bf25f94d2e3e981490fd606ac0db81b52606065402b8da11b3a36a46da93e501ca4ffc6d1807f057e02f435486ad0e461c8434a8703280636bc2e6934b1b71500e06b80d5019e032402b866f258211cc6d6803107620efc1228dab0b1650062188410a697035c06a80570c1a167c2c58dad1b6e10dc9a5536da6da37729ddc49f25f136f66f592c11bd11f4e9dd81ab036a4c0c02b86711b3a36a407282c328020eb49fd83971b7a0e043e94dbda60606ac6ce81b51b520e5c0db8db527fe065406a80bd0d521c8c37782f10c1e36f2992d3250d51500698181b71b6a4ffc0da8da9058606ac6ce80e5032a015c06a9401017a1aa439186951ac600e40a08068a80301fc03d8da327da34ea9ffc66f092e126c6d792c11b594eee0d581b500ae0cfc9dd8de501ca04ec03486950e461ae40da81ab1bca04ec0ca80571af603ec09553fd892e02f29fdce4d067e36929fcd34f0d891a1e00980bd0d0e1a12376c7130dd94fde1678608a7eb0b3c30653f1a7e2375a14dc1fb05354fce03081bb025d4fc61aa8e48a7df11cc72847098df21c229f6c0830ce20a74142538da71a02f29f5c6ab01791a3e1aa80bd0d1e05529f4c2cf0c394f9e07280df1bb64f046a253e5810e4dca9f1c3e5252d0a6e338808705360a1a9f0ce8b03a14f7e1aa8154a7bb015c06f809500d64f6e71686a2a7b30d5413953d799aa115c62e53d580fe09ca9e8c37507314f0e1648288a6e719c49b946a78dda1c4c35353bd810603bc151939ca6e708041688288a69b3b044858aef023226aa760cec1022e046c4f04ec1929e047c46f4e138dda004c38986909b7b4c0c06b81b70c1236666da86791b7134f625784eb099d345e35880bc9527371c9818da8945b04d41974915862e0cba3f5c7eb122a2a4c5168dd096e719cc9c74a2d945a39fa0b8ce4d0cde19c41ca83ad035605d40b89337005a05dc6a88d7b00f6038c01f80950d421c9437882eb05660ad45b7c2891c7128b668b866f0c8218e4339867106f228b45eb83a9075a0d3c0d5817502e24cdc01681dd055a0ac414482490456036416a85a50a6e0e04337867116da2e045b78b7316f214942d88ec097af19c45eb4a2d8ce20e045164d178ce6021c04182ad0f3d2f5e1c08b38952724549d9939b1b8524563f5891527661fac48a8a3d8ce20e2c1d08dc4922b24541c08d3d05be3a141cc86410c62094c33985831526093431c8a3d17a20c0c1798bdd0b5e345c5eb4a9385fe0d3c1858a93150e16ec54a4d3d922a0e0472e49158ce228b418182ff05e62ce448a8d3d0ce22dfc31886410c7219cc12682530b062dcc1bc8e850b5e2de468bc5a50b5212a430449158ce20e3c0da8dc504d636ec9dc867104b24dcc6cc89148fd71fac9d88e6905be18c432086730ce2094c2c18b730fda2ce41a7834906162e045528e1316fd1fb61bc83988fd74ec433893d51a2e) (q (ReplayFast.packedGroup 6 0x17345eb429b89320a6a5eec1b105de000400593e506fe0eec6a88377268e065402b80bd0d521c8c37786791c8a39bc1248bdd1c2135461bb800127ca4d1c0ca80571bee39240d88ec325f202f435487230dde39d45eec28d05d50eee02b837700020bbc00593e506fe0de41dd4bd78536035c06480570cde19e42f98bd7036237ac96084731bd20ec41df84110862379a5ebc0d70192015c3378ead258211cc74f83b1077e354214dc66f0536127c24e81b11b892cee9608eac87774f949a38195077335946f28dc71d1238e474181ad279e36a405e81010d561c94361870b0be2173428584610772056c1dd83570c5917c60ca93cf017a1ab4390870326790bbe00080d701aa382c304800b05de0e5c73f42ef9c16000406b80d50c12002c0e083ad05de2cec9f2837f1d7a0ddc00093e5268e065402b85f126012cee73f82e517ae035c06a860900024f942f58e49051a39d2177c1c10002035c06a8e0b0c12002c1d693e50ce20bbc6de8b3b17ba09b41c08e389b7b4f941cb93d31c710bbe00093e501ae0354705860900160dfc0e083ad06ee065402b8dbd268e19c41778b3b17ba17d49f88e889b7b0e5c7448dbd093212749e64dbd86ee00049f29347032a015c97f4d45a7023a9c24a8eb0944f3a0c0dd8da88d731aa405e46998702289a1bfc7d3057238e2000ce270d323ad46a280d701aa1ae4306858b06fe06b41bb81950192015c3378671000236ec07293b51b7a0a2401881ed08e61ac40408dce9b7b4d1c6e08b6f83e61ac2000c37f035a37bc03e80011a8a035c06a86b90c1a162c0ca80c900ae19bc32086390ce203942d4840d25822dbc0f6800d03e60a2499d84970a1602f435587250d860e040ad4b6f8d622a4e24b8eaa8003351406b80d50d7218342c5837f035a06e434c8001032a015c5498de516de3a0c03e80e5279e1ac26a2c0d701aa1ae4304837f037203243388dbd05860adc15e8e391a8a39326dec0d701aa1ae4304837f037203243388e1d057e0ae470b8e191a8b0c0c14246b986fe06e435c86e38dc60b141638e1c8dc738c41618e888d733af435c837f03721a641bb866f0dc638a47418dd31a8a39141aa8dbd093212746e2d3571d5936f66a28e4503e60ddc6e9807d032a035c06480570cde02f435586ad0e4a1c84374870304f2173475692c108e63a7c1d883bf0b2a3546a008e949a8b0ddc6e9807d032a035c06a80cf0192015c3378671051200c40f681fb08e63844756803b09321ac405e858b0b2a1aa474f87230d2a3512598c59528011b8e1bf81b90cf239fa370c5cd16d91ae61bf81ad08251ac6986823c8d3306ec1bfc0011b650a6e3378499093a36f2000c29b067e0002004c6791d7900061bb8dc51b8e00046f2829b16de049406a8d650d320dfc02b8e5d00121ac474486b927f6039c74246b981ae0354304860d019219bc32086390ce216a49608e7b0a162cc45e08303050a28dc1368e388d630ddc6e3807d16de04940ca80d500ae19bc162849f1c0a4fec35c823d0dc61c4c3588707017a1b8406f8e7b1aa2142c9f68bc10b9a38e2702c2c500ae039c05e86a90d5a1c8c39086ef0dbe0bc411e860f0bd2162c5ec400986ee371c03e8b6f032a030c06a80c900ae19c40ea83a727f6039c15b8e851d12127c980828b050a38e4004828d1aa24e747024e85856e035c06a860d0c12162c307823d25720bc26e2c0d500020dfc14d80d7274e4c2c6e282b7057a0b146ef8ddd1bee4c2418286089b8b035c06a80c900ae19c46f183a11bbe039c6e28df70c1a18242c5860f05e21bcc39086df047a4dac9b64dc58bce02ea6b2c1b1037a37921bfc37f072a4c2c73f4d45884610ac03646e181ae032433792c108e639e41d8849b082d1ae62c78e848d333a0c9d38df086ff0cfc14dc00101aa376c9d38e1d06f200046ed81b11c52054406a93a71c3a0ddc6df807d032a035c06480570cde19c414d8e310c12183c1bf8e1705120a14018828b08e6388c28585ef060a386407382b905dd17be337867107022cc21bfc0011bb603549d38e1d06ee36fc3388355165e03540008ddb274e387415f80d7053638c4304860f036238a40a881d506fe38641d38e1a86ff0ddc6df807d032a030c064805701ce0bbc145828f051a35149ce8df8853700046ed81b11c5203549d386791c390006a06837f00020a6c9938e1a85370dfc06b80d50ce64e3c05d40018276039402b80010d9e1c8434c86bd00d204ec0ca8057000604aa000c29b027603940ca805703a205dc6b286b90d7e1c8c38e86950dde1abc3708069006a000400280371caa065406b80c301aa032415b82eb05e202f411e828b0c1e17bc05686091abd35960ca813b06ee015c6e2812b01f635926e2c195020204aa14dc1bd027603941bb819500ae4c9c6e28e6f02020a6c70186f50d2a1c8c35c812a85370ddc6e2807d027603940ca8057053638dc98e82bd017a125c24d93451cc91bd602b940a86ff07040928377037e50446df8e1d06fe05e46b7437fa82a35141bb8dbf281a04ec072819501aa032433881d128261b441bf83550e3a385c37a828527da0a2c1758e18a82b0ddc6df807d281a04ec072819501aa0324338817b03a2504c36883550e3a385c3528285051600dc04a5413820201f43668154a81b19c41ca838b281a504619f8e7e96df) (ReplayFast.packedGroup 6 0x37746d18e491b8a4ef4a0146bf82ee04940fb837700024f949a3819501ae03549a88de91b5a38f473c817b057e354c9de92fd1c1106fe092837700024f949a3819500ae19c40a98bd70d7e06fc59c8ebd058202f435487230d962d145ee8db51b5637c25eec00127ca04940a983770d7e2ce475e82c117ae4d1c0ca866f0a16357c9608deb17ba36ba6afc12506ee00049f29347032a37a46d68bdd82764c825a2cb4506ee00049f29347024a2f5c0ca805702a61afc59c8ebd058202f435687210d7a19bc2858bdd258237ac0bc8d8297bb05340ca8de91c0a36b259cc1f700020ddc0df9327024a035c06a93511cc51afe000812517ae4f940a98377268e065402b866f037209cc1aa82bf017a2ce435587250d861ba41778155001a09e435f8e9f1d864b046fa46bf824a1afa5ebc0d701aa19bc6fe93bb1d3e4f9c59d4b39824a06e41778b39168b37c40bc8d8e967309cc35fc50b0cf217c633792f685df049400080d701aa37f2139c66f1cf23a0c960850b1cf5054e99d850b1c8904961bb800127ca4d1c0ca805705de2d140928dd71b82393416080bc8297173473d41258cde054c0a58671024a2db4177840d0c8218e475e85f30b462daa092c1530296049413981950be21afc0de8d65147a36a235fc153024a2d14177837700024f949a3819500ae3af459c80bd05821afc0808da2967317c40a98bdc8be3054c0928b4505de05346af81bd0d7e35ea0a9c27305de00049f2866f038206bc5eb8e391d1217c473d85cd2755052e0a58b4505de0ddc00093e5268e065402b8153167202f43378d991d792ce6092827303ee0ddc00093e5268e065435587250d86055c0808b391b51054e0a5812504e62d14177837700024f949a3819500ae054c6ec80bd0d7e06f4703ce3905823a2235fc00127ca065406b80c900ae19bc75e82c11bba368c722850b1c0a38fc35f84730e3a0ec41df8705081e10c471d4dd984e6065433786a90e461b2c5ee8523037a3594513ca270276503a5eec6a90e461b2c09281f706ee065433881bf264e378c5ee8dab82764ce40e84bdd824a035c064866f1b6a142c6d7847317ba0efc6d5412584e62d14177837700024f949a3819500ae04940dc8a271c723a2416080bd0d561c9438585f126b239ea2f8c37700024f949a38b45032a015c13982ef1d1238e416080bd01ae0324337847317ba0efc73b414b84e60bbc1bb800127ca4d1c02b866f029e052c6ec81c1035e2f5c71c8e890582329c2e685f09bb30bbc75e866f1af636662fb8ca69af7357c0dc81f700024c9c5a2837727ca4d1c0ca8057017a1ab439086bd1bc638146d34d5f84e6356e6f281791af509ce5a282ef06ee00049f29347032a015c6dd80bd0d561c943618e4d1bb206b40d88d5b04e6357c0aa80fd0202358a6afc00127ca0d547214d5ba68e356c0ad81011b31356e9f883551c9d09ce0bb837700024f949a38b45032a015c1778dbb017a39346ec81b1035a1ab439087030d561c9437486c303ee053c72b8e07048e356c6af828b04e5357e06b80c3019219bc33980ad0166007402884730911356e6ad86791abd381e045817d1ab619e46cb427386ee00049f2934704e609dc0f88e150b9a381a72cc0bd0d521c8c34a806c9caf3924727c6791c893936177837701ae03243378de708e62f741df8dc89bb300049f28e43000207dc1aa8dd89c2304dc0954e0f82f2358c702c057027604aa6eccdd9086e09347394dd986ee00049f29347168a065402b82ef1b7602f435587250d861aa4391869503ee091c0368003007605549a18dd89ab736d46c78d5b020205f40aa4de780024f941bb8ddf8fd64ebc6eb4dc78b9a11826dec37700024f946e081951b79371600093e51bba0ddc6e081951a9205ec33c8e451b7b06ec6d1813b28260dcc0e84dbb857e50126a8c0bd17bb1aa4391869500ae00f4218806c968b0bbc24e8ebc947b04eca0942ef881a07dc00093e506ee065406b80c900ce18c433786410ce619c4177849b092a3ad47218dd11d723aac0d881bd037610dc23784731bde39fc6d983bf06aa04ec22685811d1e1244a098b4502ee15cc9de8e0e85df0bbc75c43b983623ad2177c0d7032a00049f28377268e0354306858b05de10dc72182bf07710bbe0fb837705de28f46e342ef9d720bbc73f81f7264e06bc6f14bd79aca3a0c0d78df085df0bbc0de8e7e85df10dc06b80d50c1a162c0ca8e7f03722f5c08082ee97af07040fb8377037e2ce69938da685df015c09d8b3883ef00041bb819501ae035402b82ef1b8607dc72681af037206f40058ddf1b4a395c3069351027604042c58e591c9e10dc24d8b3982564ac420a41f785de035c06a867303ee4d749c78e5a83ef00049f282ef1c6a0afc1bb8dc306aa4d1c0ca80d701aa015c3378671017a1aac39286e91672393c9608e5126a2396c2e68b6d03eb09e428681f703ea18b222dc2bf06aa003c008815b08b609e259cc37700024f949a382ef1c6a0afc0ca8057017a1ab4390870301ae03243378e59086e2ce420883b1076e4fba59cc0d701aa162c2c6940885df035c06a8673271e0bba1ddc4370773015c9bd42ef85de0ddc00093e5268e065402b800b06fe0ee41dd800127ca002c1bf82ef06ee4d1c0ca80570ce2354414d80bd17ba1ab46dd8ddd075a1c841aa8b390e06)))) (q (q (ReplayFast.packedGroup 6 0x124c29d46b385b24d42007c057001d049602b8124858f0b1c15f807d0342015c05e86ab0e4a1ba43598eab03eb0d5415f807d03e9289e9d28b6e8d9b0b649c745f1859e4e821dcc4ab1d790b1e00582c70cde000499642c7801600041dc85f126960b1a35fc00126810b1e359800b000219bc72186bf058e4bac74b42c78016068403e83770a1a0b1a1bbc0010cde4bac71042c7858e015c05e80010cde4c5404380010cde19c41428289051607b40fd92eb0d5a1c8436f86a90e461b4c16380571c1200ec10c823d062a0dda35fc087058e01f40d08057017a1ab439086df000219c420686bf1c464e9411e81ed067e0a246d780d102651afe03e8057017a000433783b70d7e4c5404386ab0e4a1a1403e80570ce20a240f681fb1bf200ec00980fd1add1afe0438057000219bc33885950a76036414481ed0d611ace00583b91d7917c69c98d44825b392404393731c62000433882c90512008c016833f025a36e22c9c2b90586386222dc67308430b549c743b98cde00041dc44138cde0ee6255853a856717cc5bf400b80163ad20dcc5ad0b2a2de20acc2c927d9002e0ac81b900120acc0058e7e856705640048e7f264e39a2139c58d1d7106e60ac83b9001206e40738e7f059a39520dcc15903720ee400480890cde036423983bf07620acc9dd81a300fa015c05e86ad0e421c0c9db81591d7a015c1398e1d166239da1dcc3b9000219c41c98e7e877703bc24843b982b200221bbc5930c590bbe71686ea8537039c24a83ba82b3056475a427980024c4a0fbc0e701be35320dfc0e7093616441dd415982b20b3c15980d90196142c0d1807d00ae19bc75592c108e60efc72a8e9b1d1e039c24d8d5082b30004337867303720224252846f08e6009406d83bf02b212420dcc50b1d5505660778b72829b03bc312414b8ce2021c16a8289006219bc2528472824b1834007c58b0d6100061bb8dd1029a19c43378b5f02b2035406b8001001e37f40a69345024a06bc337835502963a220acc0d501ae00040078dfd024a06c40d793e5037d053606b800f268a04940d881af000203541398dfd04f217c4092850b0771052e0a58ca6801f04940d7800127ca390c007866f0ce239fc1aa8b5e801f00049f28e43024a06bc73f8355024a003c06b81b1081a037c06480670cde19c475a8d591d72142c21b8eab168211bc241844c824b104c007c00106ee035c06a866f024a003c6e592c126a2379a007c12506ee00049f29347032a035c06a8057029a003c0d681af0362289c5eb80bd0d561c9436186e90e1605649a8866f02b24b040df81f700d736e40358e8882b336b471e8e7900d704041aa815a801f0534092837700024f949a3819501ae035402b866f0ce2003c0de81bb144e01ac0dc86cd25820a6c0ac86c30e4a1aac05e8d3f27960d545b68a3d0bea37da0acc15702b204041aa8da88537035406b8001024a06f4513837727ca4d1c0ca805717ba354c05e41b980d6003c0de814d024a19bc338817703720a6c17792c127960d545b685f51d790bbe9a28d44853705dc0dc806b01aa035c0008125001e06f451381bb029a0ddc9f29347032a015c33780bd0d561c9436186e90e160a6c5a292c103ef07dc080815b06aa39fa0fbcda91b5e116c6e341b980d6035406b8001024a003c0de8a2703764f945ee8b3880d7035406b8001001e4d4435f86cc801f00049f2800f05de035406b8125144e3af416081f7264e38da007c2ef000207dc0928bd7029a0ddc9f29347032a015c05e800f264e06e475e8d5b0d66378c33792c106ee00049f29347032a015c05e86ab0e4a1c2c35487230d2a05346d3813b00d6371c732406b81ae033c02b83b1000e1084215806a9ab7049473146b380024f9471b400f8d561c9438586c3268e065433786b302b2055c0078e4306aa39e474492c11b8e39ea359c1bf0536356c337867106aa2d145b692c10cf237d214dd2fb1bed06fe72b8e3882a71acc05e414d824a07dc1bb800127ca4d1c0ca80d701aa015c337814d035e06c41398a2702a62f5c05e86ab0e4a1ba417781bf258209e414d85f18cf23ab214dc35503eb17340fa42799d86142c2f841bf849a398a0a6c1250002065406b80d50cde06fc0de81bb029a289c13c8d5f0d9a4b049a893cb06aa34fc51e829a9a7f36e424c8dae8d9b06ec0de812506ee00049f29347032a37a46d68d3f02761b326afd3e51c7a4d445ee4a27944e0afc1608e7926a23a22513d3e51c7238f49a88dba84f305340df81bb037a04941bb800127ca4d1c0ca80d701aa015c33780bd0d561c9436186e91a7e4b049a88d53144e0554006810104f24d246dc4a27837e05346a986a90e461b2c0de8523032a19bc1aa8a271bc9354e35487230d9606f400093e51c7236f46ee4d3f9b5a38f473c810127bd05360a686bf1a7e0a6e14d8df69a7f04940bc8ebd09324d146c14bdda676126472446bf824a000406b80d526a22d120a6c1bf037606f400093e50d7e053413bcdbb1c0d05360df81bd03761afc0a78177024a0ddc00093e5268e065406180c900ae19bc05e86ab0d5a1c9439086c30dd21c2c35e8b39168a4b040a68df71aca37ac22d85cd08be09dc23a8093051602cc69f414d829a06ec0ca8e0e968b37a40bc8d8096730ddc00093e5268e065402b80bd0d521c8c36581f71c72) (ReplayFast.packedGroup 6 0x1f84000866f0a7602e2549d3030dd12a360048dde947b00246e847e181720ee606c80cd00121fac000866f0ce20ee42518dd11d5605d42e6802d0512390a05cc0b902091c3600487eb0dc21ba42e6870b9c461c0e19f8dae8dd336e419f8e308dc3385c361c33f1b4517be0d28db91b5e173e2e68da285e30b0c70b41598b22375205cce7f04d60b3c00480010cde19c405c8dd1010a4cac0ba802102b2036a135c0090002039406f8def1ab24cdc6e840b9801212ac0058493019a02e415f807f0002015c3378671017a1ab439086bd1ba24c0c0ba8db301f207d67088d86835300e409b806881734d2c05c415981de03d40c941038e1a1a5205cc2cf000202e40fa860900ca2ce472140b982b20b3c00480cd094a12ac25481a90172040c00582c304d5056606f815884d702042498057017a1ab4390870316fe4d8a05cc009000219bc3388dcb017238f20d4c009000219bc3388dbf0172385a081c009000219bc3388dcf1c7e02e69b08174801706940d48db52606374a004c00901ce3954005800901ca09aa005c0010016002407380df017219bc32086390ce2395473f8ebd02b20d5433c8b6d1d6a17342f98eab16d64b0425181030b5904b699987008173002406f80e701ba002c000866f0ce2395473f8d5902b20b3c1aa80830fc2036c05c824d1cd102e6254812d0cde190431c86711c4e2dfc035c5a916d50026004806b017602e4035c06b0926000433782f1279e14ec74142f185e20d54338800b0cde2d7a1bbc3790bdd0bc6178806b0cde3af424e84991d364b0475542f180d6002472182778926116a035c00900d602ec05c806b947a01f402b86e9001201ac9f2837f017a1aac39286c3269639fc005807d06aa056c07e8d8680d728f4374807d00ae1b8437180bd0d521aac35687230e4a1c8437786c30dbe173c13b8e7f00161b8c337867106aa2db49a2806b151a38c2035ca3d00fa002c1aa815b01f219c433787e10002015c9b582f100d509de73f85cf0dc209dc71883770cf238a213bca3d00fa015c37086e30dd20024005827685e319bc33885f30bda0bc45b642778ce6390c3108ebd0e16162c2f682768e17021c05e86a90e461bbc33886b103da0de4143828b05d5173e3708009001618e4320840d0b5a19bc3398e270c423af42ca85cf19bd17c602b80bd0d521c8c37785f08dc328f403e805700121b843e980bd0d521c8c377870b025a1ba47138e7f03e617c600785f10c0528f60d08e7e8e171b8400487d300fa015c7138e7f03e606845bf86b08dc31ba43388e271c8639fc161808705aa0a140d086e08dd3002472a42f186ea0bc2370c28b00fa015c366c379260117c6307837905e1173e2f58cdc877719cc36642778cde33842f98cde8373162c092c6250c09002600081250596002424981b91bfa3af424c81028373124c24a810387763aaa004c1250596000400481a10be228f2004c1250596000433883930206049416593e5001606e46fe8e7f00122cea0dcc1b9025a09dc73f86790dc109de75e812d89523a6a081c125059600043388393020639fc549807d00ae04949f282cb0206173c13b812c8b9f015c3068e430b1639fc5988eb9057e10dc9bc4103824a4f9403e80570206173c13b80bd0d561c943858125001601f49a58eb509460ee43748eaa8b9f12ac75a4103824a4f940058057020609dc2e78e7e820701f43378671094a3aac73f81031c852cee9f2800b000219bc29d86e18cde19c474f8e451d864b041aa86e11d592a4e000866f0a763ad2374c3b71b8d1afe337867116bd173e03e8057025b02f435587250d86002c096835502b619e407e8d96825b19e4096410386aa0afc5b680bd0b9e1aac39286c30206056a135c001059a19c41c783a104d6378a092c12500020b3498941259cfe00043378125092614ec33786bf27763b0c24e849916762d1235fc4930cde07d49608a931d69049609286bf001619bc32086390ce2033406c84a70956128c1dc81b91c4e3aac2d6859519ba2dac2e683750bd6390c5df8cdf060a0a12092c1a100fa1ba4082800103ea0b3c30480651672389c72182c303e60492374c6e9020b002475a4103820a040c31646e9834201f402b84a509523aac7138e9b076e0b0c05e86ad0e421c0c5bf86e908212dfe2c88eb896f31c045b7c7250e152d1e04382c901b511be044846e80d704bc0354b459d3e19e47534b398ce2021c1428279860e036a05cc2db04f1002e005866f000202e429d4b3187620edc2258eaa947b19c40cb83931bc917c61358e7e889719bc163c08908e502e605c800b095639fc05d800101b219c405c8e7f071e0e8473442738ce24e1c5bd40b98016000405c8523273d06e62538e9a8173002c16380e501be356404180e71caa05641aa80dd0002019c33786410c7219c420680b90a6e09cc0fa81b91d7a16b42378def1c4e120c2a48595147a112c5a3427380c60b2c06d40b98016128c05c41b9881a07d47558ebd0b9a06e20accd5902b2390a0fac6410c7217c205cc2c701be039c05c800b00ae0ee47558e551ab20edc0ac8e4303ea1c9438086e904e61042374c4371d7107d637481f48373103432086390ce206e47134a3d886a10c474942c78cde002c000932d058d0eee044866f08e60efc012846f0ce60b2c1dd80da858f002c000866f058e)) (q (ReplayFast.packedGroup 6 0x4c0424984970a6e056211ec0e31ab106e6318863903d20d4427d866481c30bc46d08da51b6e367c69d8d631a8607bc071803f012a1a8c35087210e4a1b5c36f86f1043608f42d782ec817b39fc1d6930305e202e404081490fd6164c1bb845908ae173c35580d501861ab40d2859326060bc407085ef01d20e5c05e93010d520a2c39193c527121b2c0bb85f081c303840dc86af072e350c98046af9a9a380471a829100820ee2355d30305e2164c2e786ab0d5b0cfc6ed46aba65605dc0d2859326060bc42f780e9072e02f498086a905161c8c9e286cb0be3074409a8d6b051a35c22f7d3fb1c31173e9818d9d1b4a367c0cd80e9072e4c04145828d278a368a0dfd3e500ba202c6d68273037d143633893c28827104c6d34473800234a222dc0b904b239a2209c33f1c350bc602c805b1b41041608280b904a239a2159c1ad01b5038607480e11a9909ce25486b2820b37440828e7e83eb0b54306410583ea041433986210c8218e475e8e550b4a1b1c3388381056609ca13bc50d0c5907de02d823c8373021c339867126620a12082c1f50ce619c4178808705aa0a14144802303f60ac40dc80ed020a19cc0fa82f105aa4e42082c0db0952190431c86730c4a04120dcc2f10ce20b540438285051607d42c981a100fa06e47118e511bd6016c1cb80e904ee4c020dcc1f505e20b540dc80d716e506e6339808705aa19c4142828903f60ac40f680230516164c0d0807d000209dc0dc84ab01b603ac2098d248373164c0d0807d1caa104c07580db09524dbc713807d0342164c0fb86ad0e421b7c33981b90479104e0008d211a364c1c02d839726010bc617880d701aa18240fa8e0a85e30bc475543bb8d5e02f2178c4131c860d5475a850b0d7d07de72a8def1d6a03a49fe41f59ba207d475581f71c4e000419f82f11a2907de0fb80b9077606b4285837704b20eaa1ddc1bb1d6907d600081f487734e3404c42f184b2369a0fbc00103ee07d60fa8d2c83ef4d9c0fb429b86f226c20fbce27067e36ca0fac2591cb906a619f8e2282b30cfc714415185f2036a092c2fb01b504162d486048173000469a400f801e0afc15e8e1c801f0bc471c400981b20e4a000c009277219c400083930011002e1668392801339fc05c8009000219bc007810527ca0dfc005866f0112000402b8671024a28f40ba81f7005e03e4239849302a2501c05e415180ae1ab439086bd03ea36ca092d3031479002e996800a820b02e40078593024a19bc04480010ce228f40ba802f08e6128c08241258cde4b04004800100ae12940a5844b005e0efc9778dc91b86372c6df8dc1007a10c4073806d0d2a1c8c36d815926d5003e00487eb001e04949f28a8d260617bc007812527ca2a343378001017207dc9818dbb00ae05446d78d831c7e00e409b807f0dfe02f424993bb0a763ab20a8c00f024a4f94546866f000202e40fb93031b76015c0408151017a124c24b84992609054600487eb27ca06fc02b86a90e461a540a885cd035235c20a8c6a90e461a5402b81a91b2d04960928009000219bc51e930302a2069400592eb1b59054651e93030e16003c37180b9147a054414d84991d790a6e9e281f726060a6c040805705161b3214dcda5067e38620a8d3030dc21ba2092c00f017200243f5812527ca2a3498181f70bde36ec0a8426b872e07420a8ca8d0cde19c4042800102ea03e4981840d1a8a00243f5805702a2020405e86ad0e421af40df826b0b9a38446cb426b80ae38446b841bf8b9e36e20a8c0571c7e36bc6c1807f026e4c7a092c009024a002c1dc86aa824b003c51e866f0ce202140008175005a4c0c092853b001e1b8c05c8a3d010a4c0c0fb866f0ce200040ba80f9081a351402b826b017a1ab439086bd0fc2003c05c86e3147a4c0c13581f7081a35140a893fb278a0a2c0df426b8c72103432085ad01023ac49d28872837f103431c86410b5a015c549930125fe16541b9938682a328f40fb840d1a8a015c14d8e57152601fc51341258ce20364144870c801f02e409283bb024a1aac09280010cde14ec05c812504d64c0c0fb8b7305aa164c02b800f1c2e391c6d08d6f1c5201fc09b815125e9003e05c8125037e09ac0429303000207dc337867102ea00845b982d5005e164c361845b08521c0c0f9807f001e125c19f8db488b70cfc6d6426b8b260024000866f1b9e36fc29d800908b637040f980811b86039c0058dd3276a17c20dfc12501720eec09281bf26061aac05c81f704d60b5414d870a8d570024000866f0a76002a0fbc00101ca039c9af81f685370edc24a80810b2619bc3388085000205d407c930300ae02f435486ab0d5a1c8c39287210d2a1a1435e829b0fa61f866d08e111add1f4e3378671010a00040ba80f92606015c0f9801300720cfc6b1429ba60635c46d187e11c2d06fe09280b90012373c1dd80b90012370c000866f0a7600246df80810572002c6e981bf1ba909ae20693a8824b02e4004800100ae19bc33880cd01b2124c25584a904d6002c51e930302ea00b4144837f024a3a5c6d68d81010200e409b92f4824b02e433880d9019a19bc0008a3d02ea00b4144837f001212ac00581250b160a6a1bfc7d306fe38d214dceb91c863aac72a807f0535049633981248fc304dc6ae40b9817239fa370d30300121fac2e686e08173) (q (ReplayFast.packedGroup 6 0x38c60f993d49c5b014c0194e2983e20a449ea4e27818e03143044e2381460ab213ac2b503e20a3413a42eda6a60bb20d9c1b3020e04ba710c5d31c3b0dc413383669c3703bc0584e1984da17ac8db452b8a5617d433d4e178156064a70ac5550aed384617f83ae9c1f0d3419c4e0b869e4a7a704c227066d381e2f5867c9c0b191c2c04e0389724ba2700c2d3072137f61a783a906e219f2205c5d90c491006200801d081537e632086769bef01442418df5877e100a6f8c315065937be25c84d89bd70c741b64de98972136a6f3c0ab1bcb059c0c84de38616187a6efc3f309b93776117833c9bb703d42a581b12545376618a83790685375611080329ba7137c2a54dd18bd617526e4c1dd0755371e0b3851a9b8b15940194dc38a4a144a6dec07d010236026ddc30b075d36e60e685469b6f15942b180329b6b12e428c42f7810201fc2ea427985ee09e26d9c54f1b5f076c0eb80da9b5b137c3304dab8382153a6d4c11f0309369e0e081829b4b08bc19b4da387e6135a6d0c31706b9367e0fd82829b3b020403f8d829b330d2419e4d9785fe0ea26c7c1c90305360e2ab85d69b0312bc28a4d7b85a60d8c9e34d71810603b406d4d6f877a110495a4d6b80a202ba6b2c46f058e0efc2484411876e10dc081c411020601b26b1d1e3057248fa6afc03d01ce357621e806c9ab7038c23b8043013135660d9810702d9354e2f1848e9aa3043418e816c83ff19340ff80330ac608e237bc28d03e21bda6a7c62f0ced35360d781e89a8b00ec0364d438a1214ca69fd2690936495269dc6530ced34e61e483c70c991a3e03f82bf0d1d041608291ea9a6f1c642014d35a546152a698c63b25b90ace03082b29a5f03540f04d2d81be00dc0344d298bb619da692c35503420552691c1af03c134861c380da9a2b06f468a4d1b80a6100a209c03702f6104a68ac2db25412f76253842683a73a2c0e94bd7877a2dfe25392b496e70c5c1ac4b6b880e177c2464b5f8a3e14ea5a2c3bd25692cee1de8402967300c42024b318c9e19da549c2b70b1e184495d81f6951b0b6c3054a3d877a06e2513c54925ad26c60ff82389017195432783508fc3067c080812a8fa70fb424446f7856a1bdc13a472585b60e42391c02d02121c8619c82388e3f4b342c0471d86e20e6a38dc3bd080d1c661e183c10c991c5e34a8d1d02551c4e15386768daf086436b86ea8e23038c02082930e051c3625783d509991c2e9b884108e0701ec9aa46b180b61ac2349c05d0d251bfe03f93d88dfb0ae49ff46f9892e4d8a374c07b27b91b8e32792a48dc319c4961400180024a62336c64f0cd901b602b806c80d3015c034406f80ae01ba0aac07d02a9026603d809884eb01fc13a415780fa055a0adc07d02b5104602e8410812b01ec04a445f8102117a207c05d081d105e02e8416882b017420a412b80b204aa22ec08108b9025e03d8096813701ec04d446181021182344c7210d111b7e39087168daf1c8436b46b78e421ada35cc7230d711a0639186808db71be438d46d58e261c7a368c7130e311b3638e86d08d0b1c9434246c78e4a1bf2348c7250da9004e34880128d1b1a3400946898d12004a342c68500251a0634080128827039402b84128773065c1dc46c3835e3aba360d3b926251afe32b92e48d7b021c96746b3810e4b2a335c64f0cd511ae044846a816b020c05a40b1810602c22c1c6510b050cee32a833a88db02242364471811211c2122c06304890a2604382888507021c1414285810e0a12140c08705010a1e043828686d319c41b444d98ca6136228dc66f0a351476337851c8a3f19bc28f45198cde1462211c065084501de02f8076815f020c05740ad810602b2059c083016504be030812e8b0319442c045898ca216222c2c6510b09161e328858689bb194c26e44d78ca6135a26dc65309b50ce632a8338867b195419e43378caa0cda334c64f0cd10dbe338836e86d719c41b543678ce20d9a357c085251505be042816e82db02140b64173810a05ca290c66f0a4110960328424884f0194213450d810e1432356c65725ad1aae32a92ac8d530f1495441eb809a07aa350c063250519960008d388c63000469b45f1800234c22f7c0011a5d173e0008d248b270004691445b8002346a22cc0011a5910a62ef867688274f8403443b980fa03f40bc815482630184098439781ce35721bfc6770bbe0d2411c42f18bc60aaa11ec23d02f605e47c4423d9f6e05f4818413380c206b409941bf8bc612220dcc065085106a60d8853a82eb15240b8c1b10a71056695b8538820b45cc19f90b081c31be438840458e461b02007c00f1cca01140078e5c808b056408281ab266e02040a49303001e1fac22d83a901720ddc22c845701c24f941bf8da700b206940b8824b1a86380c6bb8d4f008a038c1dc417188b6003c7254159801e3974082845b001e11cc04081490fd60ea41bb845901c24f94125837f02b20dfc7258de3034a01640748397267e4c020acc081260636746d285cf072e06fa070c1052606104c007c45b020a4c0c000800f1a6239ec6d78251035102f603d80e30526010404a400fa6060214318866f0c8a19cc33880810172017c128825705e202f40d5933701e24cac0ba82b102ee00649e2833b00ee003c07085ef1a8606e41ca81dd02e2020433781a5047a) (ReplayFast.packedGroup 6 0x19402f92bca6b7178c188535983e61ac29abc2bd1c514d5621a9351886e49ca364c58f0d914d2e15e9394a693019499e53478bba19da9a2c3891e9d4d0e01280150ca619442034ed99ed211dc76c5341886e483a99fc025002a101c2ef8402a67b497421f9260a67710bc7ae533980be3dc299bc5610b05073e0e786b0a1ab10c492945ab886e420a2d3c5ab0c76169a7dac0cf1f5303040f44efb9df643540be8fb49df705fc0bc8fa89dbf178c05584908e1f07bc3874ecb804a00542ed85d908093b1e7658ee11d8e05ec76f4ecba66e3b2c0be8efaa66f05fc0bc8ec8a66308542bd532d819e03040f49192820700440028102a65717642c0519380c2017c8c941298382150a093c129024e1a1a993c5e10ced4c8608d84d2a63f019402f8450a63b18242d553158bda19ea989c0d3019e14e2986cf47027a3bb28c9d02923263b8c030805f261704d4776519380c240a402f8f0aa05340a409d81411ffd40a681481372125401e77a81351dc93c4609d91189df31d1406980cf018214e48c98ef91e220d3c0f44ef9819e034c29c806100be401c77c81351dd1401e030930b0282401a788c06100be3c44985909ea327033c06985392062464c438530b819e030409b813b069e07a481b519380ca018c93b925f0b22464a984c3790cfd4c1e0b3818ca60b04ec0a090028e531d7c39453038bc21622980c06500c64bf62b085a88e1f0adc35846938d2607da36ac10d03191b260f782c5858a07da353c04901d601da352c4a9084517f606b80c703d1117e06380c50c19003622f85fd0daa1c3a001c355051e1a940aa8003001a1a9a352c6c904d21bb435286ff000a025297dc50b02b51a9e15a86a6a5f303b40c480aca5ef0f3432652cf83be153a39fc4550a391cc6398873f11b6046c4ee473f822e047c4a54731920e269c08c8aea8e531ca439f811f0e611d7e967875f02361daa967c119022e1eca966c06126b54b2e3388676a58712ec20252bb89f24ba295cc3d92563155c2ba52ad87ae16fc2ba52a9835e38ea952d1eb0c4e1742951c627099215e2950c5610b014a662d9928b8aaa15d26fac5830b02014c6fa5283812611fa934c321067547ae292850ea3c7178c05582aca3870f941fb8032a36f0de41cd517380a202d28b7d14510ed08ce04180870bc208cc15751458106021c17f90e5844e0aa2870c2270679437e1f7848aa15b42b48b7833f238543762768660a19b46a47f0828f239121de3ef88770f292dae04480830056005c5b5848a90ef0dfc1c088770196032404383932345430682d88caa163156c316508f8bb6123282dc31b1f8f0e04732486985263f1a431c8630a4a21a2822c089010a14727cccf9908ee4302209c197082540c632b92dca027176433b4f9d861618927c8c22f0b050dfe1a7888106fe3e447ce8794a01b046c1974fc58bb640027cec2ff1f393a567448e7706aa3a527cece930106021c15682a90bc208347ce83490d161f327d2c4f509ad3e8e2dd865e9f3b197c2dd886e9f230dfc1a788810106021c3c58e930fe2197c2dd82ff0fce3e1611582a89d27020c04383051d253e0618a8ec3822e0cba74dc315065d0dfe1bf87de8edf020c0428ec286ff3ac41a4828b1f3a39ec04180170052021480683a707461dc43b7826d1f023e947d187431d36194c124837f1f22024c41c4f818106053c1aa90311f0a0a3c82d476f87460e9c0418087010a404c0a78fc520623e04149876ea0631d0c757874b022e1efa3b7c76f20a640f419f82492089404e7d0908f21ca439c19f829321c2092486e500d8ee23a2443bc26d10ed3e9604180851ef60a3c148901304a640327cfcfed0522456a7c8cf911f3e0cfc7d24e958106021474a8e769f8b020c0438fc502fa413a7e9c291051a3f4a7d1c083010a0a441468fa2a0233ef41479144a0030224041848c9ff3155c2bb4fb184da3a260438e891f6205ec0be90269f633a2404180871f0205e47d74f9d819603240448393001d3de60418087010a053c0498e9b1f460a347d04ec383ba063a75cc4e30cc13ad62728e789d63020c04281909d5f02240428e968edf3abc75883a320011d0e3b78eb50e66047c3a14eb58232045c3db476f8e5a1d8408d876e9d633fe47bc817b1ff53abe7fe83551ff13ab62ab826d1d57115c2eb4ea78236133a74fc083010a063a74dc083010e02147ce90dd051e437a74bc4b90a3d3a5674a833f1ff242340bf8f909d2b020c04290cd201e05fc7cf4e938bba0ab2747c26d06b93a260418087010a3e84867817f2021104624a84109d0b089c1574e778106021473ace771cea40ac0be8fb09cef39dc8684e838caa19da73fc5250a2139ee01380c9025d39e625784ce9cef405c0bf8fa49ceb05e40bd8f849ce714943f14e6f80a202c2734c5f30cf9399613683589a2f081c104864c96f301fc15a8d1688c312541db841716f21182731c081092e1ae272dc1b506c605b272bc1af01b5395624086769ca303d4727c1b101b5393625484268097012c03b4c258b7e16ec6124c1f8b6a16e42d88c1e9c9712bc2884e498aae15e2723c2e50731391614693d48def173437b46a7851e025435393d49c87067c08081549c7b4f6c04a4e3b810e0b4c06d4e39877a014424380b10bc2102271bc059263d38d60cf815527f204aa177c2ef27a9))))) (q (q (q (ReplayFast.packedGroup 6 0x2b0a6d8c1cd11a5356616a861e85a3080416882889a5703140618289005a05b268fc6510ced26d60e48be0936713842718c0a8dd31384496429d88ca0a742d5866f01121ba433b475f86061892374ce5b1ab21d7c164828904021ba23afce5b1ab20ac40fd828905a21ba67128e7d067e36c22d5c29d08ca119c3378089051605ac1b1827d0cee16ac3ba80330922014c18082b08b57193c248934308561ee46ab8d850ebe1ba408f88590b561982374c06300c2017c3748d2b1a3e0cfc689429d88ca119c04584830152028c14e8089029219bc13384550cee19442108775136626d46d08b54936b05241338d85023e36844da49b3961e360c589477584f605a406d44218f821dd46d4884a853b0a7414f808b08424eac2c4826708aa26cc9d749bb9b4237445ad49b38112396c0a4826708aa26cc9da8625137636846c78b2ca76b27846c78ba69cb70b4c72d81b50042036a4d9c14904ce0eb40e0818313652d666d08b58a75f2bac6c18aeea757099c044845502d609f401988551b0616244284421853e162421053a5a7622a92210c08b274a10829d4c4cf0c560cba4d9cda1136526ee6d08dd1137526e66d089b8a74b05241338455274a36a46d089b91b0626da9d2c14904ce022422a827b02d2036c9d28da91b061de29d2cda90efd4e2616a8608884319bc2105123a712494429f912286bb175c314855706ba2a82210c29d084219dc310864f04ce11549d4866127494ea627193a488430a7421053a789c2138c56853a5964e374459253898996420429f9032a6df138c272890ea67707242a3400d89320032001c2b900051a3e0d0868e8e07038c38150118b62197a7e9cfd320214ca61eb92988133010404c52fb80b64e22952c437267538d62f592a49bbb068c97d4c258b6230926ebc1011c69372e2ed86248dff0afc37f46fd81d21bf237cc05d0df11ba601b86e89b7f16bc70a4725837a1c92439c3491bb9052e03e866f0102373c9608dcb00fe37049f28dbf0296375c320863910e505ce337867102e600bc99480d7058e06d40074665819e017c33780d326de14ec3324853863a0d9a140c2d105011e46429807b00fe0a5c3c848538f22085442953938bba176c9c09393018e02cc058938f003a11c29c9c5dd0bb64e04237846d271e007405a5381a7024e4c05853a185060b541648622a73f11bc23684b9273b0efc26d539584b2188a9c9c01b003a0a0c06c846c8a2b189c28a539182ce14729c7c167271b146c325836ca70f01f403f8da0a70303140638283006211b29bfc4ab05aa036a439c5950b5a21ca45ac4a71add1e763ce87ba915f0f6c23e483b89ea152a41bc1dd0a9d20c60b391608f3b1e74040807b08f51e76040807f0f3a17642ef88371ba220ea3cec79d1062176c45a88af26bf020403f8dd08f3b4dfc3ce85e326bd4dfe03f807b1b3b085414b479d9b3a1e729afcd9d106d4d7632b8666a6ab13e49a8c4d70c7a4b5a9a4c6490b511a4e18e83688207040c349534186e60724815533d8b7616d467d533987b6392295ec5bd0b6e170467f51cb8bda17ac61151bba57a4d5499e4c6999320f6c6344c278b5e16f42dd8c26983f308460f8c1a9c7b00dc71e4a7d94fa0f6c52e51618972146a87bc64d0e323ca62b480329d970db41c946b384021aca71ec0df1c7a01a2718c10726fd18160fc82448c07180c06c86048bdf014405645ab9086138c432445b862a18b2162c5950589048e030805f08b63bd4091845b00c210dc863445b8b5617bc22d8f5e96f312bc266445ba6a24d0409185ab16f21d1409b842b1e5238c499c845b1d964d7222dc42b2686116c33b50c38a360b1a794c45b26864e0222dc05f26be116a718c66308564d0c27b8ef926de38c443593390b7a21e476586769c63018c02f930110e23dc42c88f2896f316ac09a87448e2f1b740fb46f5833203a471b46eda7aa1bb45bc45ef826e1d121cbc19903a703ec095412380ca47fc0919349270d048e2d593870246074c03280630bde04dc07d86f507463ed42a4918d23ae497c1cb81a70e2d1bd62f7806500c6463419f92288bdf019403090c285df0b941cf41d385de074c2f742ef874e10ac03282ef0d6b492c21e926085df03440608025002a3b2c18885e30bc210120e9c0651d31048e0918065224d048e17793870b56018403290c3033203ec0a080e5007210ac9a8806903a61a5c29e86b50246131427f42efa70e16ac0a080e5019e03040328063004200540bb817f02f246347f990f7015a05b414583531c624ef414e916123761bd40f782bd05dd38c601080cf02da0d4c03080652186018c8c691d723960e5c19f869524521b9c72d8e312375472e0328021056e0b0c15e91cb1cb646729c4c07f03e61a129c3c06500be3d8a35bc1230d6e1b129c0d33f0ced4dee96b93798c7a13629b9c64709b54dc670284da9ebf019402f8f6300be4dc499d8f5ea6e310bc99c536f8a46034c067805f004a0084337844b25de000442f41d38276074c0344099852602629b6c5d9254116ae9b685ab00be3b929b6c06520f14dae1369284a6c717b49b0c3790cf94d0602f936126823d129b0c06523fd17be032805f0bde19da9afc0d301a200942259323001d4d7643c85c110f94d46032805f26a24d749a48f62a6bb10cc21a8f70a6a34d749a89348a6bb) (ReplayFast.packedGroup 6 0x363e6c781831b562c3a14acd830baa2b6c50e85e7012650d414a4de5a7023792a21c2df0c4951060b392cb0c6a146aa1fceb913f1295652a9417842a505aa1ec75f1bce11b401889b993720a0aa1dc093052d2c6e28d83cb1c4528865108b1b15be0f6ca1cc09308f950de5108adf0126060aa1ac2df0c3d4ff619793d38c5613429dbc5e70c39448e56d8add207717cc98750238d5a3e3e26f93a88ad70f342b54e2388da379e252861c93ef08341964779a04640ec0bd8f8e8ed713040b5851a88430f14250846c860b129430641fd860a07f43b580d7058e0f34210477581b20e42289c22b055510861df93b6860b00840fe80d301120c142a792cb27fa18dc1b393d328710c1601081fd060a11542108c710a260de47114513973e379c292837106d60524289442180421dac9fe81fd01ae0b1c1df8491011619c4598845508421de489189f7036a0db41898ca1095e1dd4a19c5570c594ff60d581af06d5448e3388b3122464eec9d5c661195527de1b5814913ee36a44f449f7a24636a46c0866113ed1de60fe867116621de42579343a7fa333a210c1fd0ed6035c16383bf0ce22cc40108305268606bc57b912315621984210534381ae0b1c1df830508aa0dac0a4849101162bdc6c089a31b1e2aca3b5c0210ed60db431b92ca8ed707f43b5816e9c474f6c33f4de7973e1fee292867e8ed700bc9d282c6884326bc6f38b0c860b19c418282ab055a2d1c38982c70c6e00bc1b68367036a05ba0fec021271a05a40b5814908ca119c0449431287a10840fe884b286507f60fe87fb0ed650ec9d541fd811209e47119435055607f4a1b8366884302240108465271a05a4a18943d029219c4598943f2756022c9a18420a7570c0c1565343a75614049a1543f81120084232938d02d205ac2339432a87b153c965863706ce50e406081e0a877022c6c7543984f2388ca1bc2db0c4550d613c803301520ab2a19c27905560ab4054821d006550c618286249c4709e471180daa85f01f403d8da8a7a712949e9542d839207144b4542ba50e1362a14c65325951dfe3bf89c2a84f035c1c85425894a188a46fc1c911bd508e28284d8a84316ec2de8c2a87f70fec26d541f83c2153a42acd6f0b4d209e3378d3a8fef048c413435d82461fda010c02106ba02ac42a940b283a4bb40c8541d805a00bc14480d9058d502e06a80d7281536860a48da09c2f077470b541b89c632b2a0cc3710681505e18a8330a82b2594a09c4eb0cc1034e01280d2a8230b7c1cf540f84ce360a69ec11b1a7950365988cbca7ff05246c053af9662331a6acc62b0659336618182b099232c9c9ff8b1696cb139c33040d381a60b1a552c1e9031d2a866c08149032127d61e88ede86bb008442a826708aa2a941ae89f51542360c6e88c91140e50345ba49f584ce11545508d831ba233621aec85506ba27d44f7826716ca053c6d049f5804221541ae8b6d13ea31fc08f8914954b187425282d52815145628a85d686bb008442a835d1543082414480d9058e22ce1e688b293730b246ac4209841226e21aec26708aa4ebc5528d8306ba2a84582814f134d2a965528b09135650360a78d80a8170a2401882c6a7db2b9c9f68aeea813138c2738c1490ab500c42a540587de4a82a01c6711a3d22ce1df858090ab4f9c3af826708aa21544595401894a18229ffce3516194ff675c8cc6a7f705241b453f98ac24f829f8c1c9030d4fbe2aa85af0ae926de17f89b6a7db2bc471a8ae8a7bf4f7c64d53e78c9e4b2a9f2c4ff253d4f8632b85a2a7bf17b464a53dd889a13fa64bc5eb0be6325a9edc52518dd1ba627286e8a7b317ac2f98b20a7a70c0c31053cf89da2fba9ddc4af23d538967128af6a74b1294967c3030c45396e08f811b11a9379e29281c90a852d1e252862080432d1c0104b5985a636ca5a3c0ab0322379c232846702ca05840558b59168e0ac25acc08916b12d1e72d8301168d396e01180d105112d660fd822916b1365606a81e89b1b0dd45b34d798bd619ea695c1fb0b0d008601088c496b30a240688032937713ec2a549b983f6160a462c51b0c6a22f633786769167331c65c8fa3198921566c18dd11975214608f8e9a8eeb32b465e877513d51de663b8cb1198e27bc3bac4e3023e133a14ec3fd046a161a010c02105390c1e1f7844c80434e94183866f08aa099c0a48465004202246958e5b271219dc32887791b0621543ba811f13751de64dc8775023e2d623bacd8d1af219e46ca4307a74a1194233866f04ce022422a8677060e4e243bc827d02d64eea183c77504fa05ac23380890a9e214406080a3060e00ca428c16903c11dd63378677274a1194133808908aa4b3c3ba93cf27121de6328885100c618cc31780650b5a19444598779118a22f408f85ed1b294f3e1828dcaa79b17b433e40219a56153c0d5816d005a00841448b471ab14f2e0d580daa74b1154133866f0cee4f2c328814906ba4e929e5c46508ce02240b5827d0f724eee3ba80330146153c24880f527754f0e1fe8490860f0c1c24893bb80a60ac29dcc11f06654ede1158586a76b048c3d648b39b06374445953ab89c621f24dbc22b056121566d089b68eff071c48f47798ef2360c3bf481982462062428c8551b0621429a1c72920fd39f62de92b88b574e242d3429d8b5634ac14e4e2589c2)) (q (ReplayFast.packedGroup 6 0x30d452f46d783fe17742ed8a050422285c569899f012617645758aef0bb62b4c2108455261e179c2f9847d15da0f441eb899c842307fc2ed85dd08aa281410889ef0bb617642ee88511441084622a82110f3222bc0ff85d90bba176c50286d711af0c54398832e88f7024c22a847a8f33084436b81ff0bba176c50287990bb2176c4e982150666046c46b47998dae08440ff85db0bb2514c08f8455288a31549e9421184221e6422a898987b611e23ccc1ff0bba176c50286d710a22622108c1ff0bba176c50286d7042217644c8811f289e408c54542118f3a177422a89a7142a26341ed85dd06a6115408f847d01220f6c9878d830bee17cc3cc933909a2084471484b10966384a50ac5db0bba40ec52949a78bb21774a228a848daf07fc2ee85db140a10842ec84550dae28544d388af143929861858622943b176c56a49a795b6269c0498a1d14c24d7458f4a6188fa0f441ea8c8d1591287655b93610bce363c0a485a70d664e3250aca1d115e285250ec5db0bb2448a50ac5d9288a2c6236bc1ff0bba176c50281ff0bba11541a985d90bb6261450e86d7142928166f2938e93272b744578b18909f08346f847b39326513450245d5963e16cc59141ff83fe1754a2089d885c7093496e42958bce188a0ffc2e30baa02243af82950ed607fc23388190f2205dc31293bd1baa12423c8c5890b060ff46e242e38baa19c41718b310a96137c22a93f50cc236ac64942e38ce22cc4171437d94be40ec53042e388aa1d7c14a85d505c60df422a879108aa1ecc63b47c586160ea23d9c7b3042a4c3c72485e707a2503c31147b3a8ae2e8a3c8ca5f14c6506c519437d88aa1d7c14a85d505c6119404487b315de2bac3e28aae85c72b9463b933b14b2137c0bb879105c6324c10a8ff91c920f4421c93af17f90b8e32f82e3279e0dee64285bf17e50b8e32f94450c1e10aca2c839b073e0dec1be82df05c6188c2f3930f0cf6213c64285c30a4e1b7e36f937ca8b307140e48948a87f504431153f58cc2327299dc6612676322a9f4d3e90c494aa630e93f50c4902862328167271e146c323864b0dc20da42c382d309060a0c0c780a100464aa20ffc67107de07fc2c0858902ce503632486e08bab500c2ea430789ce30020ffc3ef092216049c28649060e01940ff4dd587fa37529d7c491270a114a0ffc65107de12442c085890c8e18ec02781fe8f8b4b2c31a930f0a36179c3e245d58baa19c4a0693aea81f124416f808b053150362ea94350ce250322eac5d5052a11943af940f14fa50faa2bc30b1b9550fea2b8eb913f9503e2ea82950ebe29f42328455287e5164a07938ea8b3198427189e8a87f50fca2bc167271e146c325836905a60a0c01180a125520632a2ac30d0c4502860508190a8a708549dc45d5852a21442ea545186660cbc31584d10ae6197aa27ca7d276f3ae465645d595fa50d42ea4e1d85aa0d9a3e2c16905fa18822eac455276e119404487c5156e4b2c31a86370a3605a417e861f0bce175470e867ca76f4edc9b04125861a0492a24c4eb120d510e0e481c5120950f6a268c8e9c470f6c10a85550af1275e27d92d6852b50f49c7829513ae267c4f0842108aa51144ef8e2313ba22cc23684a51635388e22a89e1288a277c210930f0bce169c11d8de3288e26f24ebce2313ad505e1e88661191a197c21c8bf893af1d7c14a89d714c630e40498aef191e0854a218298991b198426f844893af388c14a875f13ad02d602780b493af1154210941713ae3234a0dd449261d32363388b311925275e22a94451b5610846498c8d1746379c4eb5417a82e513c61acc35012611f4a0d83d10cc2197c26f843908922fd261ad44d1869513ea228a5f14c24c3c2f385a72896378c519544b8476511e18a92c8a837085498782990bce0b7c3115417942e2b4c57580930aae4c3c2f385f315da11f495683d1133b2b0431185a7049e113214ad43d271e0a544ce89ee93ab137c356499d9c461d7ca1e938f052a267422a9417133a1154a2389d5283622bc504944526ba280aa0dc9d32836155c10a92a308b52756210845513aa22bc4e18a09288a379c50189d788da195c1e685a30bce4d824eac42108aa275c4e98de7261e511423685e713aa0f349f0544788aa511aa0bd38f282e512aa26c2151be1505ea0b88af13d5505e4e98215282e19842658e48a8974e3ca23cdab132126762108455130a26ac4ce88b308da129458d94451351267622a899d1355374e31f8666933b26744d388af87b6360c23e829126710a56711875f052a374c08f845514da511c04988af1971511e52a8c5ea5ef0f2c97b4dd388aa388c51042959c460a5258dd3370b4e091c3114a4f841a4cda14ac2950ebe293c6e9811f2836024c58d8da8a8371154a22941727a7318c8118c5c9ba7047c22a8dab151651148118a84949f293c08f941718aa024c6d481870292070428d854f095a506c2674c5594fa047c75c8333042a3152527ca4f14fb374c3304a4f94fa3ae45274a7d823e3ae41978a7d27a50a5614a8e239166388aa22c55b0be6174236bc6d71b050a56210875f06a6115414a92cb288a18cc31786d7288d51262f38de2a88f448c98785e70b45511656d8a1d012611ea36bc3db261e0b0423e9339012602440f886d71c5150d622a8daba76e4c3a58dc1491635) (q (ReplayFast.packedGroup 6 0xefc26b84f90062129456d8de70bba08e406c83cd25824f841228b0508de036423883cb01ae022422a839125a605246738a75143a370c5624a758aae4e3481d8aa11b86085453a538da07632ba673cce7288a370c66a49ed8a4a328a171c02118aa12e49ce8dd5084211b425289ed0cae169c171862293db008425c8dd5273a11b42528adb1bce177422a89ec98bb024c6d549ed897220c462e89ed20762bea4f6c831271a40ec4f6538d862a155c25c930f065e2a842f98117042a23c262ed44518ba280a9a1c2151c91339ea228ce6a6770fe426d52f98ab633fa956c5251339478e2929308a247149465a502380ee0992760c36d06d20b4c1414ea78c7e0da262acc551baa384e23883bf0796136c0104dd5804237163298d8f8bb64b2a646c4390866492a5f4c0d717d13156010865308aa12e441892cb0bba176c62a8c8d135e2b8c5d18a24991b315401084b90ca64b2c2ec85dd106232344cb8d8f1411323662a8021191a194c96585dd14e132360108c55191a12e428d86532596176c2ec85dd02922a2c631809312f236ae08b81849b1f155c695c21515432a842bc4c5d98ba2e8c5424cf38aca08842c14ced8aca088c2c14c8d842a12e45508e4898ab008461ac4b917ef36b426c4be9818e507a5d1c09308fa2a861e884da94c7511467948af81d21c3a1bec4df09b10dee0e491b683ff014c26d402183fe0df445785db27ce0082108d44d14c50086108837b191e00845778c9d03fe298c10a92c1065a18a4a0b857880430084457c1ff08e222bc459c5d9116522be108837b115e298ca1e8aee931319c4195437b9312176c9f3837a931307fc4c48aa0960b0d3c185825c95b7176430e4aa183fe11bc06c837b01ae11c41c884a525820efc0188211274a0a0c1b3863f1542153c0e0943f17392a8696e92d7272a4f724f0cadb05052776a228aec86f70deca2b837b03fe262623784a514c10dee0ff837d03fe08441bd898917562774960845508de11c425283bf20762e945c785570c46169c956824f089a2e124c4c37b03fe08444c489dd25821154237847101b2035c25283cd1b064c3c13385f3160a32624c9c39106cd26260ff821113120dec4c989dd8bb650d24c9c557258211542378471094a0efca228993186e32349568bf686f70dec1088a7d19250dee10881ff13ba31ec4f78455258227842ab85d7261e099c2f38aa10cc2197c26f837b163f188c2d3824f08a12a862928dc30cfe052450ac37106d527be63e866109e2251a4f0d01118e927761088c729327512c2d3498984222b92010c5dd004124e62ed861c915f07fc0fe437d8bb20df2195c5db166108460ff832b0bba17642ed8471006200741df8239163e24e44dd821115fa32e456e915f042a29b2108c1ff06562c7c49c89890bb611c400e802f08de0f3425292c127c2153c2ee80d900620a0c2ec823901ae4e4c0448455174608440c88149115e3604a228cd49313176c237847125820f3425293e108aa176c2ee85d9132524e619581ff0bb62c7c2ee8471006200742ec82392726115449c89890a96137c4ee89ef1d8227824f7caa113dd27763308d02931329f45924939942a07fc19585dd272617642ed8b1f08de153c06c847100620a0c00e8239005e129406b808908aa2fa45d188af842206440a48989115e277408d8d81127126266c0898897d307fc19585dd272617642ed8b1f08de153c2a584df01b211c40188283005e129406b808908aa2e8c1088191029236043308cda942b11540ff832b0bba176c23784a508e203640188283163e4e4c2ec854f005e035c0448a15174720dc0b792d3074a188a50ac02f04222a8450a4b5987b62de258fc1ff0656176c238846f094a177406c8031050600bc06b80c72726298410881e903252b1656b8b0726522b124c9d4451326287a526c55708b526264c48a4c960b0e441b3863f0b450cae9f3832a95bb0f6c1ec8be893df29f4671432b83fe0cac4f78add095e29f4592854b09be3a9c4c04adda82a338a4f7c32b03fe27ba56dc5651a5527be22a9343277632c2195d3e713de0cac0ff854f1bce034c04482c71aca007407692cb25f202b431b836d16b20da2195c1ff06fa0caa50ed445162126762f9867a8f330f54263c4e116f10cae4f781ff08aa287426384af06561e644ce432b895e4edc2ab945106561982510d2a30c59131e22a84c714f651344ce44c79442155ca288661098e0cae31684cb06563922510ceb91995287650e84af27762c3c3ccc5570bae18b413383130f3128765818eb9161928565828ad7115e2862502c39125a527be0ff802103fb4e94237402183fa008418191e293c329b44eec2152081274e0be847c934f0a0c1b3499d99da4eec66d4991842a3fe246bc62f0c66168a3ccd3ff06d91b5e31f86490b4508460b7821086fb22cc6f382c684230e441b541ff842207fc2ed85d90bba281436b837d187227845318093191e085414b8267271a0524760818486fb1b5c0ff85dd0bb62814108837d0bb227742ee944d13150df63cc86d703fe17742ed8a050422176446b944d0bb610842ec85dd08aa299c6c1930f06fa099c2f393e10b4e192411d8367062a50623ccc6d7042207fc2ed85d90f32108422a8c348f3317742ec85db0f32108422a930f06fa179c2d3944b14c228ca3ccc42108aa) (ReplayFast.packedGroup 6 0x18b494681a30aba03f40aa408f986a023c29593a7022a2b8c5688af30e1a2c3208ac08f0a564e9c330408f986a14ac5f981151d721a346088ce31122225453d8c5309c20f5418a84cd09a611fc2a084790c4e12c42598121011e125c294832d041e0a4434485d30bee4df2346ce7f0b961e649dd8c2a8b9731ac50a8525062a09dc2e5867a89a314942a041158a562fcc0bb8353149e316c60c88ab114e51fc6698cf729360c541ea92930c5a115c23e84d10346157c2ae803f022a05560aa82690d19293e33084e728122f9c606845725220c54a228c17065a304c2ec8a4e97e72fcc63e8bf121ba320a63ed48d193a4f9c61e4bf39866322c5f98c7d190e115c330865f087211e2a4ecec10036525aa4dcc5b28fe334c9468cf6a93351f43708ec1003600c42018584a92f06340c880ed01615256257928c93c327841419493803600c42015491809a097aa47cb8907aa2e4aa46c66109da2f8c5f893e717f14eee22b93baa917148c4ce4e7f895e39faa44c2310b11521e2c094858aca158ca0c48f387d223ca962d47d0bbe16042c183e9258a5062479d30111e6160aa41d48312e10c1e2718306a787177c05393c2a90713942748c189217242c64d5481862a0d02a3ec6490aca3b025d0d47d174151b61b4836b28da0c8ca07547f99a612bc64544d189a2322a9d3d3a715a22c5c2708af2a74f51fc9d384ed158151fe56384e715d151f62768b8492e325c449984e112a551ee0648ce6a8f31194244547782461ce2a36c085003e50fa9e9c02d09864f4aa32d40506cd09fe011820b04fe036a4d9d465136650dc63d546598e20c1c65a42098412503ea329418a7f70e44a1f527184421e427d4c08500523b02479c2212831034e06984888a5723cc1fc83eb07fe51b4295831d06723ac419d834b044a1b84a07941902be3ea2295c8f307e651b49fd83ff07d614ac2988af728ce3be4a35927109aa3ac4a0c93d30cc64832a3ac12310394fee25c883102ce147c25193faa8e73b04104836ca8db51b4a38c31d28df08bc19d546d8a5651b43308b00a8db518c58054698ab617a42e948f3a7fe23caa27c4a30a714d562e085b716453ed62d485a304861822479c8f311464d5418e833909b63ac419d834b097612f411b929701823ed4a27535591e614ac57b946926aa51ae56184ef120151a62958af70a82519e2928af4a8cb03441415463a8be2bdaa30c3ab04a60eb2a2fc4f112013716760818d0322006c0ec80b099232c0c56c928d162523ce26e850509b612f425d86471d6223cc6e2852b0b0a324494b945d80be01942264c919b5a3242a2dd40306d251660d7818ca8a317045654c91964a2c345718457192149b629285f308ae49b2a27c0b1032550fe1b4836b010e5012a1ec085010e0daaa1bc4f109da24b2a0dc0bf019207a474f5419a80a00cca0bc1631d8150564ab84f31801503e7588193031a39bc0b180c10065503691d853f2239501619183250065500e0c6819101da07a235ec3670d7a1932809c651202514ae29593ff89723abc41881670a3e128c6738538a7f70fe49fac3bf08d94f9e22b8a14a7a7194433883230aca19329cec4571c6937f612492dc8a5737f4295939d1bce4f9c9e983f317fe13bc4aa53d3a7ea0f4423f93d30a8d4fd61fc8c3ea7cf149450a84571af20fe462353dd89de36e29cecdfd0a56329c1e88525273a11fc2a293d3811607040c9539d87f231129c6c1cd130138862ad85f31c4219f26fed38d273a379c6548ca70bd632ac534861705be0b946fe8baca71b4e3429553cf89f2382a9c6c525271a14440a493b7935615129d7c67120254e76295939d274b19842788954a73b149433f837109b64e343259393a7f614429c6c4ad09b54e062ec8b308a5714ac6504a438c7a135496b452ba71a0fe46588a431bce4e041fc8c590a5633e422b944526ba33c29c6ccb11bce23cc659938198824a462f584572522381c2e8826706e2189c1b5814925192e569b08b949c271604a0685889487379c70983d107f20fcc9c0938d08ae4cec6e8865f06261704196847d0522290a9c6cbe70b82197a9c0cc5908ae11e299dc4571ba247ae133836720770dc47034e138cc2137c26e4de78bb2500a6f2c5a90b4a375625492b49b8b17649b84ce781aa06f49694cd78bbe501250ac5251b8647ac0a486270bae19fc1338a1491470b8c323933a8a57228c6688bcd062a0de41a193610a560e64197839b01f628b42fb86f498bb177c1fc92a098ab06440c6938108ca35c214bc215052e022c0c84c358ca2177c9654ba38bda2c161728616958b15842c24a55873e26ae0e0818c81434e3c6f285df0141242e63f890b192926263388033064643da4a0c2930665242e292931491e7136c2ef8e048f671ecc2dd85c118391ece68085bf18510f2e53b944d19ad0b8e1fc81818bbe1602010cdd51c2600840c083cb1589060601084b90a36052441882e30ca619c422a8ac5131229d459885d90302242c4d58b13038e50da0c0c7b3186a12e44a08ba3160a23cc0e381809283317c4a0811714a930d662b8a7f18ba25b24c4c98915892c1608b88f2958b00841718dd50972194c96585dd1062115461a8c6b141a2e8c54a4a758bba4b2a238c60d0c450b8e0108c5505c60f2e27b854a85c70b8c0108c551b8a11bc238801d0796)))) (q (q (ReplayFast.packedGroup 6 0x14a62f58b04898f131c09087ad0a522782104c5df04120c74429836d036a058c3cc8791004622523ccc22511290b9e1738c410a560b9c0e788ab18622f8c5c7852512161e6449a48ab85ce30fc17381cf024222ac8f18aac915714ac424c31d0a5252623ccc1cd0a850b9e090852b05ce212463888ab181a333c1ea88a70f3122ae2578c0107aa1334453c4e912ad212629586711092229c455890b27b61502485c4ef128922ae5fc84571c6a4e045fd48a78a5611d409082e7063a52640a48e7f1091225618e8fa90066503c068839110a5212629581cf10920bde17b8b9e909321245ff488d846e0cea424c52b0242073c17383d509c21e644b293dd17811e6618e8fa90ca219c426684ad067608dc0919485111a1932173c2e7158e2c4c5748b0307aa115c5bc89d514390b9e57a847505ce172c57742e78f324f9c56641cf824214ac61a81cf05ce2b1c56c8ae916060f547128b7885cf0b9c56b8adf0a4a21246bc8ae090932b4c4538529829239fa173caf505ce1e64577845727da22ac4ee42e7959a115c71a9445159e22ac56541cf86964f92090c329039e30d40908167014237140b382e6824314ac1948689112a048463b8849194d0486090852b06521a240e788950a52242ca3e8667069e382c31f86e11d820db42c28201088e0982485c149121631bc22b8dc2921705244d545298a5630d429483290d1219c49c0890a93df0d3c6dd490b829214ac1948689039e048444a89ab121622424d5d4950cce18fc446c6571c423292090c52b06521a240e78895186a048461c8c4f1093149433f83711cfe05247538848824330d4090935d1119242e9ed8d78911b22342f58c3f11e7149433d4121986a229c2ec80850292058c09092a1266e22ac32b805307ca4c049e980329157176432b936d0bef4cdc2fb92dc824327bc6e9812091234f9c640488d98a24ab463348039156059c4d5468d82364ea22fac315065e246c08d8b9c8a5351f4a4c8313065a08342c28527a92e0e0e028819085ef2fc49ee8946839f1a240e781670142148ca3d8ef913c22e54173c64b0a3e128c109c46d003a525a0e7c8950d1214ac3468a630bea162c32b88f30cb615b4448890b039e17ac17b888d08564d8451b88031af219f429485270c26185c1c182e7042522362f59361146e2e245c9948f09c211fc26686170c4e0a3c2e941cf94f222345e18315039e37c2485cc8117322e7a448c90b029221222faca630d1a2254448852b142a2e8c2f9855b0cfa174c1b8826706d605242fa4ba399be2efc5ccc5eb26c1285650a852508ae26749848b9893df28542928e7f08ae267461b4891a78627bc04280d307d2058c0af85df1122192442785829123177c9e1820906ce0e44068889081a74f0c2ef80d3290d298e3448671270117de029856108060ef412485a88beb242c5d693610be632920e7d36126124b248db820f0bee17d429481ce93ef18fc96e490b942a39fc292845726122e3a346c8950d1214ac4fb890b0cae2fcc0a4868d1093149496b84df109123ce34486570ac2177c9e18581200223ca485c9f70a56242c5d18a6302921a366708bc10d1a29da531c52514c527be2ef8e1313c20fa44f74ba39cfe338466e8bc1174629da4fbc52b13ee05245f9cbf31cfe329a5f9cc7f23c62e9a5ecc36928b22e561b68e0106d1298e9848bd90cf529561fb85849357192ca2d48ab82ce371ca3d9402912b1a244d58895114e298c52a85eb11564a4465083df014122ae29586891356225461a88a714c629542f58c331af219f4291837101420dac62582671156142c6e84a558d12225461a89ab114e298c9ae8a5494c733d4333863f0cae0da467783712799295652a8cf129160282453c5d91ba651ca44ac895135632c44fb88a70142148c6bc852326122f32453ca630bd62e5494888a694c727dc6594a5599a231646788a4f88ae51124fbd47d0bb251cc2c1831313ed27be06780d1072251b24f0c5df1c260ff480092c49357059c0a4852b112a32c46388ca1115712bc9468c40914f4d845dd489b9c420b94453856111365212453c5df091a160c045820d0531225634486710bbe2cc2448d2712831213606385388d13023c05085230d12059c9db48499356150a344c08f0a5630d43448cb30142148c6bc8cb08d13059c2ec868901421b7c325851f11661bee251846c8dbf0db41b482d313c11a361728a548d1351f42ec932b28e60fdc1f2864b06460c94955846d0a3d02860b380a10a39175e2f583de811f023c580808f15ee14ac75c8ae48b974f9c569455f96261f0456c87c319224a440a48b15022b1764a398e1306460c948e1408f986a023c08a8caa84271b7c2e24115822a084c6638c4908ae11e42658e9a8abb09042d444d1a7763122109c11516f20f4410984d11cfe4eec2e544d198b6115c9488a6326da33e2109c4d119ed04562958c7a811f023c6508eb9022904867108c4c822b14ac4f7408f986a023c0908eb91962310453584af251a01f40bb83531a7a375c18a862d065a0cbc1a2855f0426016c08a44b18bb24cda1efc5230cf5068e2ec85888243068c090852b27ce31da0d1c52b185d05560e6839e824314ac21581770ada0d4c426884914ba321c6198457062a0cbc1968213041e045431384b5096e175c34082910df60f7c23e4115a526) (q (ReplayFast.packedGroup 6 0x1cfa454d28710230f9c26d473f8e3a055458b871d02aa0a5c19d88a913ba3ea4510471d90222a8438e873f0a4a2b64586c4f111d52b6610a867f06e20da419681490c56144238ec81115421c74a2f4aa18cc2204239fc8110e7e4ffc9d2473f90221cfc55086608e7f204438e816706d20db439f8661289a225239fc16704ce1cfa559d36f15c92a862718c6e912b138c52c473f86e219fc2918afd0e7e360a441c215065a18a4550481182aa1c745598b9e8e3b1c7414b8eb911051d5e10f822d11291c7619d871d1f5208b410f866109be13c426c8745250d1c7619c8349067608b410f815513ba3ea45108fa9004a1d5c408940f039a1c741b34a21845a087c4d5928709b613641f185049357087c116803291070a5c53186608d270e44198c2db05ae169a14bcb1502aa0a5c5418693289a2c5a14bc29702aa29c214bcad90d260a5c189864b108e0554592855711064eb4586429795b21a4c0aa82970662338c2928e7f029226ac1b443318aae2e7c10a831514420cc25cfc15516010a5e0b3836d04ce0a5c5804b938c96220a5c2c5db092129ee09a813d099d1a4e53d869316cb0c741a483388d27055456c8693063a2c1437081491cfe32aa582c31d06751a4e18e8fa902ce1a4c1b68b9506e2099c673851d08aa360c5824b15811e2c260aa8cbc93c3278499c4b079ff21854146884a960b2f7c9c6839a95c308b419d46ed856a1bb256fd43509112b660aa8c7a95af39242658332959b05240c64abf96022acea268a70955b2b946f8821514b12a1e275895694f7055465a4a6389e22512518c5e50ced28762de8ff890b30f6c1ec8bea82ab21640aa8a19811e32b250ac89f261d21660aa8a6b02aa2164a268af693bb00b4a0b496589be4b5a401c4850321055604781551972023c0aa880313da328c33893e70cf617ac621832b197505560aa880312ca513453649658ce220b44b293e713ba0caca268a4a93bb5134537482da89a29a2268c2151b7d05560aa867109a2200ca33882d06562bf44ee899d26ba2c1a4eed3e715a920b633d8afd0bd62bfa401c1551106192c0b38ec100460da41c2838706e20db462a93910f83148c33f44d189a20556047880302aa1f0441691e3194520b65e88b9727ce2ef23e0c1550f82478c5c893e717691f0642c8155100627745598b93178228dc10a88910aae267499c8bbf173e20b435f87c093c3083419d49dda612224c4eac1cd236d26ae1b8867e92cb14946bc493b89ca1a32485c11b0665229e1a68668913f11541728299011639241e8848a82ab200c0aa8a35113e4c220aac8030ce20cac4538155261222ae2928ca882ab4c2417281551125229e338832b176e22446bc8bb4913f1494534489b8d4e097a449c52512a922462928bac911b11546c1488382ce371c28f947b289d216618e8e0e9097155c2e9484988ae4c3a423c215065920b61eb84791c92115410a8a33146e059c74b47c197122e145558a31097234aa3d6c3d916f11e6608d8e9a8e1b0f6455f46df950e0b945e846bd842a4ce2344c11b15a9172e3388ec106da00b401884c31a2d157e16a82828a5719c435e420992162fba050c8a71801023e104808f02ce0284a3d852b172a192c2a2d44f0a3d14ae050868902ce51ec29c80cd01b2128c969818d0a3e0e8c294c63d25b908260478167063a082217bc4ef17f90b9e2748ac684131b8419d4121821604c208ac4e51b71034e1b8826710a5023e61a82090242196c047831d01a614ac17b85d9022a51cc425882d11060b9c44f42f78412048432d808f063a0bdc6678cd117324afc5dd42f7841232c410481210cb6023c18e852b05ee30cc99d8c8885ef082429581210cb6023c17b831d0cc213ac99d893a85ef4a243304209986a048432d808f0a56082418e82f718fe138c29492bf178114a66dc896485ef0c742928eb9257e2e9c2a281cd129d082629581210cb6023c18e888d1f52034c104811500460094a07885306e21fec75c8846841314ac090865b011e082417b831d0bd63ae452d8b05257e2e7a17bceb91901082629581211d7214946bc88911875048617b8cc70242082457e42f785ee034c294808f14f6224c2af811519c9157e18e85eb160a4afc5e245298242082457a42f7986a0bdc0698529011e316c4548115063a4cec67c45298a56034c090820915d212bc2af44d1863a0d2c19c42f7986a034c29582f7011e134461e885908ae38d408a8c9e89a3134417bc1210a5608242e584af0a4a4a4c56a4209863a0bda08ac31d1f522234a4285d9022a4cac1048582898f128c23742f7869a3692104c16327c5073e117858481a7034c047831d257e30d4295820918e2082406982f7039e33dc62b8c1528121c3217bcc0d16ca334a0e7c52b01a6023c18e8209039e52640a4949516ca316a0e7cbe7039e176436f82e782925252104c52b01a6082417b852513661502104c0d304120b9c27093aa85cf3ae460842098a56034c424808e839f30545f3933b182d034e090852b0ce2073c17393c30bbe4e0480080d307d208242638b13156a2ba450d87c116062c544f094050292360422a889a898f073c17393c30bbe19c49c0900101a60fa410481210a56131c50b8aef15e214a455744c7839e0b9c9e185df0ce24e0480080d307d208241e88121098e2c2450c8b0b1566) (ReplayFast.packedGroup 6 0x392c6bc8b0a84232c2410885cb17dd2c26108808f13ae29dc4dd863f03ae296c52681890a76128c24583d126862bc45cc8aae95672acc4ae47578426137c3ab4b0782be14ea577c8eb09d22902559c4e9180d172e2e58c788eaf023c2a9831d011e075c5ca833b02ce1d5c06c853b0a951d5e1c88d9f10a5084e3308ab3011e084c3ab8aef03ba154c04784f509ee331c6058a71042a39241eb8c4895df023c58184f7198e13dc53886531b1e13d427b8a1d9816085450e8cc88eaf2acc581808f04261d5c5774b03a5aa023a577c4f716012ace3308ab295c307042a94adf87da1372523c5bf0b76291a55fc1670a3d2ace3ab8ab3157e0d449054ad9826e258255fc21326f62ace109808f09ee1d5c55f4aad818a030c1c8425b85ae096a53fcb27144a172c5684a5d952a51345924a5b811e2e54a3d8a2783ae153a50cc64b09b127be26d89e1877a10924eec263009609723abc31d06720d243ab48478b66342a3abc213108e19c40478653063a0cec370816702be0ce44ee8fa9069a09243ab80250976136c38c83bd0cb2169c2ff86010a7636ca423c847042522a622b8c48912b0c7419d86e102be277456c48478ca619c433b85e5063a0cec370815f13ba3ea45708847004a1d5a423c21f115226aa3d6c1dd0e1b0d246dd42138cc2084a35ec2cd072114564d5833688fb0f6c50c421388fa084c18e8313160231ec196832f042a046c47b42138f5a023c3388b310bca2784386808f0c7e19c459887ad0bca275c10986bd0a2a329c56e8b788a2b1eb404786711662179438686bd042618fc4eb831d108e145235ecc770d7a05240c6808f03ae3ac44f746bd811e18fc4eb8213112a0c7435e4a158c7e4b5a386c31d15fa023c3d6863f13ae084c18e8a150a2a12bc26683db0e1927be50282fb0c460b6c16a836a8427192c04781671b8e147c2968212905b0d840c647ad811e0c7431f8a1513de20b44eb87ad108f211c513482d905a2bd2513cb7907b229023d6c7ad1585285618e8aac93df19c4598863f0c96059c6e3851f090a289c0c745cb8b7a17ac583447d8b9611f452d8a150b9627ba52dc5cb08fa31ea50accab16b231224f7c167293911f604786711662179423e89e183ba27ba23ecbd902ce11f46538c7716b2311223ecbd902ce052423e85150d7a2d64525944d15a91af66178a5915ca08546ac928c8a2b31bc5348c3f0d7a2bd223ecbd902ce052404789e1142a11f45ac87ad17c911f66178b9d14b22fbc22b83d706f214541cc828f08f928561a6866c93c331bc4f08c3e8b97023c2e58a1503ba297452d854f14d614ec25585db1bc529ae0af947a94b7331c50a808f199217ac1ef8836942b331c50a8a3719560df463d85db099a0f4456f4a378bb6023c0b38a3700463b0250acc7b14b632ac1be8cc90bd629c45dc8a15099a15cc5834a5b811e059c1b4836d04ce0b4c52d852f111a4e4251bc16728820da41b692d10a5a14bc71d47758cae275a2e5c08f146e172c0ee8a7714d61dd463b4a6b811e172c0ee8a770ce20cac53586670cae29fc60483d9256216cc6604a7f9cfa29040aa8c0494d731e42f58a5917de16f458345cb946e172c0478c7714fe1dd63d68c068b9719c4047832b146e29ac2e5877514ff12bc4dd8a770a4606c45ca889f829214423bac7ad1811172e5358509011e19c41958e7d0b96195c30185eb113e28d452084fb137629dc1bc81b124861dd429d489f82aa30145d989bb06f21f022e5ca6b1cfa1424327808f0b9605244eb85eb1b022e1c520889f160e15cc5bc4a6b8ce20cac63c8a6b0cae29640aa8c7494d7023c2f58a59160e16f496b84fb17dd28de338808f065628dc52e86670cae329c6548a6b14d129de27d855294d717ac0aa8b070b7a0d3c3368c0e94bb059c1b48385070e296a51bc6710656293452e8657146e29ac670936319b929ae7108ba2946f2f0c5e08a3702aa2efa52ec08f0ce229341958a5d14d629dc6708a7386f2391a535c08f0ce20cac5268a5d14d651349b085eb14f129ae047867106562974338832b1c1e2e645854a5d97862f0451b85eb160e16f496b84fb1711296e7d4808f02ce3b04968802301b611942969390949b023c0b38b9503ae063250cc3d917d9225663f8a5b18622fc410a83d71c91220e1ec85b325611c762578a5886fb12bc63d41558b5e17a4583408f82aa023c50c429789e22562047c297011e055494a8958852f023c584815582aa1c7418e82971626513453f42978e3a192c14b837d0cc229aa14bc29702aa2acca268a5d14e612bc52642978aae055438e831d06262ba455993ad1605055638e864b052e0df43308aef112a055454a82970e3a192c4414aef912a1c7418e81550cc22c9214bc8950e3a0c7414b8b0d09c608461088aee961b198414b4ab397261c72423c313108d2256559889514d6155c38e864b1a562c343304ab394d61c7418e945f0cc122565598a6b0e3a0c4c42388950cc12ace535871d063a0554559866094d705545388a6b052e155c38e864b1a5529ae38e831d173d1cfe32384bb1bc91c7638e8a6b289a1cfa56bc5671e511f4e2ed87d295430dc49c94a21842a2b5a2aec5690ab91cfe550873f28c62882550c33906921cfc550833b0dc2057c4ee866109be2b6626c84bb0ead2a8639f871d14422a1c6384a218cc2))) (q (ReplayFast.packedGroup 6 0xdaa182c2cf1ca10bee2b08f9082bb41947a381372169042e06a80d70c11003632885d9001a08bc621400d8bb211cc00680ab04563362006c4730bb219449658c4d0c3a179c085815d07f200320aec35d02461f5c1ba867c821717649f4861d26da0c14244400d8bb211cc0068fc50c4a0c342818c16801b11cc2ec800d07f24dc207cc0830112123a006cc4d0a0e003402f80610182033c0f488190fee048c1838738801b141c2398c4b189a0ff42ec8cf3001a4db42c086470ac603e44d9810700662644a3c853901aa06ec2764107810a022428f40f98bb211cc0068c4b0a0e313424886a7136614c41a8838b23f248548f78f47242610f4535400d88e631341fe85d919e600342b0857d06a203e406282fb204503e61a88245186e0c3412e400d801a11cc2ec8cf307fa31341f48c531322148c283835124164c24523400d8bb2160c1068c4b02ba312c2ec8cf3050e041c2c1847307fa31341f48c5301f2141c0bb800d0b1614c41a8838b21e2469c90991ef1a4a1b14997934b22ee091c12588b3238e3d1c904805701ce1a3a006c5d919e611cc1fe8c4d07d2314c2838651021611cc1f48c4b0bb2160c626850708ea176467982870c1e0d441c591a7216a47bc15f833f22ee091c12288b30d4a0b64006410b8216042432c44ed86a20e2c12282f7a3de42d419f9176820f17642c1820d1896041c0aed3a705ee1a2c276410798961764679847307fa31341f48c53021e0434083815d004e141c29885d919e60a1c3288c550b160d441c591a723de42d49098e6d161a01fc15f81a50c9a3754300859d0bfe48048bb80db093607cc06e86b098ab194432cc3510cb239b43264c53a83600ca628c2fb189f1804311468f892e1a3a1fec5d907fa5222626c5d91f39312e23986511b1d11ce2ec865108e608ac621cdf90b0503ae07580b0987f07746dd400381c6000a38fc5890b06158c20144738bb218942ec871f266e095412984731a3d207e279881e8e3f1c7c61cc25504a611cc809471f85f60c34185871f0bb216242c183ff0aca091461bc35100ee0982608c4df0aa51c7e2ec8c110e3d30ce281855298634ccc34b4c2f819214e2608c5d91822189260ac59d0c99304e0ee819298230c346098de70bb23044118857d04aa091c12984031bea00ac01283bd182a137c60bc55303ae34d260ace6f1776140c90a9201234e3f7c7a3920922ee125421b859101be0af40814c13881630441068253182613f49054c1186160bec2ec8651266e160c32086490c76159469b8245009a3042609cdf1274d30461a8826094b70ffc52d4c0f818a3652606c1ab25d92fe60198163287d2bbe11b8aee97e706bc5ca4bf1a0523c2c9858ee297db4e6c2e74beb9606003a5f3c28d07312f8e1f584bb09b52f66042808706d92f162ec858290d34664434913a97873f4c8cd8fc9052644f25a1c08916852f060de8368916722cca1282c6977f2efc8cf8fd7052245225dfcbbf051a0a4c7e74bbf9f820a3c8a0499182ca26425ddc2c905092eae29c851c974f014c2c041fb83f60a1a5d1c31d06712d560da92ec915332ac4548cc68e732e8439c4b43877e00ca276c4ed1686139c5aa44ed89c613b25d0cb9f206a3b9c09d9004973f2e4c77b814121392e4e09a81371e1d2e2e24b8d3e97130b4c1444b59806200b433792ed2636035c5a3c44b001d2cfe8918caa964b0b6c3064b1586ea0e6a589c46709111a963528622961b47bc9098679242d2c2e28c851b08da0594955437d86fa32aa584c1610a352c0e5a3846e95df29b419c4a5d86f22972006d217242a469c9009209076e16342e6800c94d729ac559c37516812a66a1b941489db13b459f438f818a030c1c74a7f8b0629e6324833a94db0c7c190803294b70fac52d4a6b91222e2a510ca21280529761c08b3c92e34f6c63842f7a90625c417b8c8a94b749a419d831f006529365c085f316f9225644a8bb8948f291c5c68bab09c22f3a523cba109ce138c5c5489386ea2d4a374c89312ad08263748208946f0e045964a218362063250ec09f031d281604f81929323130428d496587022a624aec1bd0721227e1c28d20912b2e74275891a8423084c26f8b0304211d5e25384508b972acc63b446398f625842748c0a8423084c26f808f0422176c6c785530a9618dc0eb8a37172a06242468d6508c64a9a108c21309be08442e58adf0eae291c32f47578426137c10885cb112a137c56f889e8b97084410985cb0eae13ac7d188f48eaf3e8c53245cb8eae08442e582128797139c1e5489f913e301c279895c913f227c2df84f31322240244fd44d1585200e52c84eb11d5172e2e58fa318f1172e275895d12be24042dd8990879713cc4a2421184261d5c1088a5d079628fc5cc8a968797297426f83cb15be287453f43cb89be023c2a5852314d60f2c29d8cab019a03641be889f14090f2e3388167172a192c31b8abf100619da108c21309be08449bc8964842308441098a6d0b960f2c04789d7137618fc2918a5b029228847258d7914f128866bc8a648b97023c526863f13ae0f2e5778a588423084c26f937b0eae084c10885cb1566023c4eb89bb0c7e148c52d8a4d02922bf472583ca8b9708442e58a21158629de27489008b97023c4eb8a77137618fc0eb852314b629340a481890a76128c24583d12686) (q (ReplayFast.packedGroup 6 0x3d441db8495010e3cbc0418ed30652105c38087070d224c449a58f230492093478b8fd3008207c410c4f479e7a3cb440a4f3d86f23d0a796d43d1b2e21da789c087010a0dac1bf4deb810e02146f5412d810e021477e8f390df204b46ee4ed58f42231c13687f099c33b3c78982931e591bfe7a386ff19c23b540838f25819a032429d4f1986aa3d3a76ac0cb0192021c042864b1d96021478180871e663d3c1b78ed499c30214781808919c13b561aa87f48dff195c96e865726ba0d3479e858b010a3c0c0438f330196032400b80291e4a16a40f9934b0c921b749cc8ed51e3208e4145836d0dfe4d1276ac0871e6607cc0428f0301063b5406580c905224d5c37f835326893cf60438f33010609341248f3d05523c6414687949e8f3d1c43a4f5f8056005c420840908ae3abc44b4ce18a3a338444b4f47819a032c014860d048a3ca67b3858f1e493c4606680cb0d5a1832787c0871e6602247b08f670b9a232c9fc88be8f23177c3c84589892216249de8dca9df300c401783269def17745984ca7805e12fc28f8ca70a313bc61578ee781de02ba75cc22705550c6618c8113065d39b67368af29d4f03c40254e979d2621da4d0c119134139fe33a86249cdb0f6c5714e5981ce394a6f9c6290659298e6f98a631cb2046c32f864f12c139663278655160219546fcc4eb120137ce6f9864f0ca637e42788c7a9bf3194c4a24df38ca631c432989451bf2298c3278655028639c46f981dd06a138960ee854c9bf3194c32a8df91c4a13ac4ec811715c939460f78e4b856e07da71ac4830811389632786551602193c3298c7b023e27ca710c6510ca61c6a709c4e309d625aa707c9e5023626ba6edc6530caa3ac43a14a638c9e194c32a8a631602383c63d4a6394c613ac3288ddb12b216ec4af4ddb94c613ac27184df12ae1d1c3a28dda94c7137c328865318e6211442185bb18f2376c5318c709bb719d46ed4305860a18726edc6251bb6154a707c11b12c1380627589589bf3194c32a8df59202236408f89449bcf45e485c833f23e1378e1a487c49baf0d3c6cb4dd384fa0db259cc01b1671371e1158dc58bc2160a182c4ab06092f060db8bc09b73194433b84870bc239ba6c7c05700b2017477840eb81ca443a011c0310052008c00d9464809301240754d8d968e0efc007455987020c6c1ac448f8bd6174a1e9c5e1091d00462558cf0800f0a4c00880070dba4e8c3488099043615641e985749b07177c2c44d81a3d216448b84b3787022cda6b2c29108ee292a6acc0df00d9354e16a82889a7b13dc96b4d379b1a2eda69acd35231e49642ca926e9a6b34d48c5858d232134d62c8858f24b534ae695817d02f23eca695cfa702fe434a690cd211f0d347e68f8f7e9a4b40640bd902c9a4340bc0bd901a9a3f403c0bd902499eb40e47c6817b204133ce0bf817d21b533c616d860899df4c340a3813b216933b6015840499cf0b5c12f4ce19eca142c7b04cdf827640220b7c50902dd0bae14782b505d533760cd909099b30d2c94f41038b22040a669c2c30d71322e00c8c8a994f06dc0b64ca183764d9a38bc2bd0e2d324653880931891322e0178404991300c401783270e31321e0268077088e154a4fdcc870b2245542b9921a938b27ec46e81cd1389321e89c857322f9282e4e785bd1415320e07881ad03d131f6a06923898ef500c0d6818c98cf03c40f44c59a6ce04c4061801900ed128625083c50371315e62b81cd0392236262bc91b038e26fa62ac5d91bc50d1602c805b06891c5e97d871698a717741554c4ba69e074a61bc2d90c09305e029823897170d341178b5993ee0cda32ec5bb0cb92c364018a70961716d432f4a6b835e217e07881e28fbb099c5b947b9a6ba0d3c350825c82a7014c5a140e18b2a163c901409b876e125402e8081033e054c9f580e127324e8c22e93d5029e026a394c0571cb1199607e819702ad00961f985e1254100560128dad0e8a21f400a92dd10ca21f41a787ff14d64b6a240c1370282427a012c01510ca0094240866910f91206030805f0e8a13c40ae40258902198401284818902219443e8ef910be37bc42184e50e891206030805f0f7221f477c885f1bde210c3a2811b200a2e8406780c100c61d140f4811b074641bc19f904a83cf192c1b4401589023be442f863d2626005428d81491b8e4ec43ee401589020344067801507223be442f866510ca14fc26f81e71bde1ca4535902a8ccb005433287ff01a2033c032806310fa195c1c8887106f22c2c91591810b224902585c015019e030433181e923261d12535c3790ffd22ce85b8f111e91199632d8481802a0d449968744858b12740f782c4804b0094432401590ca0054012866086b70c5c1ad402589e21d1200aca6b10fa18f433280cf0182009400a80231df24c4c705866310be22cc3a2919303c61464598945d09022c2a459c62f00ca017c40e88b3267e3d7c35a92a521a9217e432852510bd29ae091887d279e2072523c06300be0c2c131494187e64caa459c6650ced1f5e18b862c8e730c6c1b983408e1717641f992a0872f04d41cb46c58a462e2a358c0ab1aa50a762f1829c8133038c04c46a58bc233b2347c67116b1049e02c8126858b165438582c48cb325041cf44ed851e3f6a247c22b266d0ff612185a486bb4ccc721430784f6) (ReplayFast.packedGroup 6 0x1c8606580c9010602143968e0b07221cdc1bc8e748e0f022404180850e421a1c11e87470e0e20040658083005207147be80df006e10442c58591048a4092390ce9b0ec11c1e0648027069e04bc8144705886e208237cc0871d12409c7fe813b0e5909de21b868684d303340648eaf09ee14ca0abc5df200104b63f1826d1115049e13687e308ae1f6a048c0910b1e16348b54091a37a16448b6405d80ba03340658091024e04b412a824f096209da096c5611b8e09a437c80cb017e0c4409684b1048e055a37cc561019a032c0648087010a50f4765863f06163ed2134c56104d2371c43b42778c12169a134c561019603241c48dc7025b032c05f83110962094c3828f3d1029049e37c827708ba01740488269019a032c306812d024e3c3a13bc05d0ca202fc06586f9012209dc9d7831084ef017404886f904d2021c042887704ee0db237cc05d0bc2024413480cb0192020c0438085136e371c181864906da0e240968721101109a60418087010a09a42f089b71b8e0964324863b06da1c1a134c25504b2032c05f8269062217642c186490c761be4383d2dd019603241c48029048a20543fa88c306e6360237cc0cb0192021c042839106dd09a604380851e5a0c2c43b837106da27dc46193cd119d024606580c9010e0214048837104d21be4765863f0cce232c73488c28df3032c06483908d0f3bec6904277825a18fc33388c284d3024402e8651019a032c0648087010a1584230845d1d9618fc9d78fb482af032c0648087010a0dfc765409b99c2026c766828d1da1026e14782911e29024602e8089010601e404380850df209dc419872711962054a1e8e7b0fea1c1c1b98eff1e5e3b4c7a88f3b1dde09bc136827101c612541db819f0202026c1dd868708ae09a404881569067017413b86f910661c1409688089067017413b80cd01961c14306812d0e421e562ec861e825b032c066860d005209140968f288e43032c066860d118222fc2f583791eb11c1606680cb27f21c142ec8608824f049c09688be8e0f021c0428f331e323c0a096c59102591c162b086570b5237f499b427791021c143838e7b0112021c04283750e420c6c5c5879504ae092c3d092dd020a1f2c32b812b04da1efc3e490e70ab609da3d0c20d0d151e56041808717851c8623087948e0f50f43ef4705a87a1be43ea86f9101a0c6c2308fc70f191bfe12885a88df3020c043943d1f0a21da230c083010e3e12046cf131e59017602e808d1101117606580c910ee0e221bfc63f269105f6041808503161dec74a87e6811b023406680cb02fa0d3496e863f0cae18343118255066d05f60468017017e01dc215860f019a032c064802906fe4b7494f866d0cae13e4122860d14c2506c633874302f90dfe758834f04a2023400b80bf00ee10ac30780c903c205f43a184f91e224e520bec771010602147448d1f1a4216449a585c70db61b92095c089010a18f428f408d81120214046863d0256147c792412b819202340658085010e18fc765836f017e020c00b817d253e096412b837f069a0aa403b89bb002e02fc03b80890c7a021429080870196032431f8ecb06de195c30180830256319c95d818b0e8611743f4889d10124d043be445d88ba22dc3e6944d0f4111760418085031616bc2f687790ef505f6044863d010a148406580290cae091404380c90c7e3b2c05f80170cc63cb40be866d00ed05f606580bf002e00a409590010bc60c44390825c8257180c095408da5ba4b5c33380cd0196032405f8083002e021c042825904ae0d3412882a900ee023430489d709f2111c633818b0e8605f474d87c882fb0224041848b010e34d482090571f16359483a412b825605f441985af107905f6044817d114a231c936888e82fb16bc44c88b1273a221a095c8c1113a22fc444939d1069017602e86ff025604b606580cd0c1a032c014824501123c9c043812d1e56163445f412b8b2221d2093ce7b019600a412280cd010e1834093812b025a16441c087e8825b3c7c2e68f2a82573cbc2e68f58824f032c014824501123d44779833f1e4d023606680cb2639017602e80c90d264d74440405d8dfe1c1c73d808d00ba3bd2046ce7b08ba03340648f251d5e02340938539010e022479a80831d9e00ac00b8775080e04ac79841279e4a3abc04480830056005c04283551d923c140938775080e3c04095c48b254a04aa046cf25019a032429c8eaf011200ac00b8087010a1dd4203851f0c964a941b787d880bb40c473d845d0b16020c043808500ba3b6c7848f3906aa023438093331c8605f4774408d81123dac1db8495082d01760d286570b1602240158017010e021424d808d1e0a3cd41aa82bf00ba105c20a83b308563d6c2038eaf1a7a218a02ec089010e3cd40418ed70936017403c870126ee4e649be8e2901c63c6c1298f3e811b162c04180850df21c04999812d011a3b241aa81011bb904b604380851dfa04041c0812c811b162c03c8085011a3c1a22ec58b0112020c03c8087010a3b4c7a88eff1e5e1174777808d1ea911760448f5101063b4c32b802b002e049c3ba8d3d080e4a947a6848b025711dc40b4127819a30ba046c19f02020edc24a850b0df21184380870526662dbc9578ddd02ae1174095826f04e2023404881268e0f3d1c2c586ff1e2620541bc83510112)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14cc09385d91f8a023404480871bd608cc37c87270e5a1d8c3b487810eba09b422b910b07461ddc0e682bf0ec90e8e043808904661d743c08deb0ec609b42ec80bf002e0e8c03b87671e6a10f423c47279bd60224042872714961e7c3c58457029e373c74147279bd6022404187270e52024c39d87ef08ae3554741473b829e09b43f58e828e531f6c13688388e4f37ac04380850e4e1f6c0a78dc11d051c9e0448083010e02140498fcd1f42115c0a787ee8df337ac04180870ee620ac3cb8093025a352474141279f8a01e404685331bd608cc09387730f2e04b47444127811a01e47e280270a6637ac0648089010e049c39687630ed21e043ae845704da41548858135025e42aa093cdeb011a020c0428e89047a1c9c093885710721fbc3cf81190126053c7bd41279bd6049c3e845338f7e1d843d887cb08ae08f203cc6f900ba01e4299808d047a1984757808d00ba3f1439384f1182222144508457105d1c9e3a5873d08ae1d4a11ec0890106021411e846121ae05fc7d546f9811a3a7c3b846b589ea154a299c08d0652020c042818b0e863a6a230c0890106021411e901c80f3017403c866087470fcc7028fa480f301741d180790e8d0e8e02e887b0b8216ec43784df1bbe207c39d40f987f203e21aace9f011b0e8c43d8355011a01742dd85c10b6a21bc35a873b104a20842b0818107a20fe43ad881a873f01743e685bb0b8216d43e387af19ae1f221aac3a30e5202340e0805d0112020c37c83550f9a1efc3d885bb0b8216d43e387af0f9215843e58dc708ae1e241cf81dd0ec2118404987431f110e7e3d582e5073d0d5606480bf0e4e1be40ee87bd06aa1ca41d1805d0e86118429985c10e76045c3b345338eaa045c3c1446189ea377a1aac08d0112021c0428533202a41448308461074a0dac82f83550fc61f6c22b87ee88c3020c7c1808920c2021c828905908c20a3c3cf87970fa3115c52547bd8df207741d187bd0eaa1e0c08b853320c51ef637c81dd011a070402e85bb0ea21dec4438117065e4b841898bd90fcd1be60e0805d0f7a1f442dd87510df222623e8c3a300ba1d5494a88a48f7b032405f81e90f7a020c3e1c5e1136d1ef606480bf03c6023c06480bf10ee07a237cc4f10a8d0e8e06480bf074607a40f18e9310ee3a4c047439f873e1eaa239c01700521be21d1c0c9017e1c9c2398729017e005c0148e9303ba08e41858e9717b250f432583a304ca01dc83187430f0f13d426c44738ca217642398e93259621da239c5d9019202fc0f08fc50e5202340e0805d0cb60334239862525520b7c9b683d107e60e7c39bc737100a1ff43adc4eb16f11ca615f80c9017e1c9e75881e08e43017440385bb101d1c1e02e87e70b761fc2046c0c9017e3ac40f080850112147c3258bd9019603241c9808c8a670e8c789407989d6211202ec0c9017e01e402e88ad0a66225c38387211d62078a390c75b1d5e21742728083010a062c39081c70f0d1c860418085031640d408c87868e0f3abc28047059bd621da299c05d0a663ac43c3453380ba232c02e875b00f222b40e380c9017e05dc0f187050106021c0428457108214cc86787071bd61fd413687a70bc63a12383c75b010a1f4408b900a8a671d6c45681c7019202fc0bb81e30e0a1424066850b029e1fd46f587d1022e14cc81b47058112020c042823d21ad1be618182388d6b022404190de86af0c6c316412b819a032404480851755017602e80cd005606e402e80cd005604ac95a4271887a41d2095d35d08ba1afc00f80791002032405f81e9010602140c5874302561f7c18b87c30ec207247448357201504ae3de80c9017e07a4041808503161d0c197409185220a3c81f401f8196032400f802b002e02149fd407980ba03340158881256a1dd40dc405d84e201e46f580cb019200a412282bf071201743fa87d50fd20d34033c3791b01017603c82bf04e20174033812b102a024440442bf9bd645ba095c27100f201740338395057e2204048c0cb019237ac1c48029048a03340448087010a0d341308381044e1ad496e812b0a76183469a80912306142c0968796857f032c06480791bd60e541c482710052091402e806711860d341b98261057e089c3cd826d117d09c603c827108bb0d3481842bf8106021c37c42718b1601e46f5805d0106021c3fa82710b4e1b5c15f88770f4e117440a8373119609b437ccfc9006e037c0448087235e10448d642bf8106021c1138e09049a0aa2138c05d00f237ac3fa858b0652032c06480890106021c2f382bf051645141138233102a0e2415482af11760dcc18185e3119e232c2de87050df209c44254705917602240418fe71f7a3d7c2b98fe28df3037c01b8d590d2e1a4410c91550822455a15fc7f521821e9a13bd113027642ba134c13720bd01e602e888104ee09a43828eb10192032c05f81e10722009c064812f00f20de404290911cee04dc39640798112020c03c80850df23dec80e90172036402c06f8037057e066c21b84950e511c1613b88008d6b43cc2c890e284d33ac41344481886e1ad2134c277019202fc0f0826884ef032c0648087010a199c046863f1d9509a606680cb019202fc3838743259a3abc04180850e4213e413484810e5a09dc39d4481811204dc0a084812132425c28587048e43019c3908145173d) (ReplayFast.packedGroup 6 0x68400147798bc61de2443c4a702e922162ed848881d7039c0754881894a4e22332c1790cc921ee31c86410c0616a4254866f258233c4007427f864609fa43ac0e708211c8e00c872290df04e45c94463860a118a3aec3bd0eb9218e354848c8e431c84131485d81da35aa42cc2b70e6d120e02883bf0906101216ac2d51b3d0bb607182ed0129215e2ec85ff083a2c6a423c847038e07344e3484791be248a422c5b1184521062ee8d3a907b207c0474839a57618f497248358bda184a419c30903b20eba417c30f081520ae32b933704924bf2413c453147a11420acc1b102b1209625586089043195c2b093371bfa379240fc5e32595206e32893268f7b13dc705473384421ef2289c5e105fe144a342c7170d420d9a287c401080e014424643198632342c2f98d0c863317ac2f68d0884ef09dc7a1400783de016c149804100f61b7400393a30d221a1405e831904310a660498298879717b43994305879624b42758bee84130c1431240a184120284638408b8116143c7ca481581ea07a2407cef91a71203687f90a502763c8238bc2d7048907ce0f9871690130d2c19b863f0cd1201e6f98576900b0bf41d6459d8b3a16649738326900321645fd83d718751ff618483ae8ff314ec0b383928fe3059c29d47ef8c3619da3f5c117023626f23f4c3ef1b05022e045850f21420a4c85347e79a724ad23f1c0c51a5d1e46016803129261e4420347df88ee48ca096c12d0fbe046408f89088fbf253408b8aec8fb703b405947d984da51a20fac1f5164a0d9a3eac5dd104d1f467dd847722491f364fb83388f970c8409847c99a7210923e3c65525ba0cd432647658eca4af43e385bf0b7233f23e3d2bd1a0a15b495e88468f7f00c414347bd9b6e16123dbc5dd28611ec653c85848f5f158452a47ab838a0e6a3d4c5e305611e7e3cf8119023626b23cfc9e3022e2bc23cdc79b13b6045c573479b8232046c4d1478d8f1a13ac2788c708f2f384c63a478f8112128c72747678ece3f647e1828d1fa11e3665a84e518f51e2e83181371e891e2693b861123bd1e0e2928cb28f031e044b0415d82ba1e0c7ff81451dd91e0e09f81391dc51e063c08a8712911e0627189448efb43247ba813721111dee0088ebc8e6716bc30942bd857a1cca383ccef0e0d1de63378e828eef17842c34773837a14e23b8c2db1cad1d8607487608ed30de41c089108ecf1d9c8d0829122991d9e149828f22851d9660f8c25184e30b23b1c4e317391d8615d937c8ebb0f1c26d475b859609123aac36905111d4e2cd85a10c9916662cc8c148ea3007403b4747805e04c23a1cd17051106e625481b88e7b12a4303473b83360ae435c47198e3238b239bc59103ed1cce03f93588e5f13ac2788c848e5b17741818eb88e530de41c08b348e4f0de459b469986f21a62390c60504c91c1e88b8f0b027e424a37cc38116651a0e09f8145028e3fea299c0e50d05143e2878291051a3e5a287cf93051e428a239c4730a1e262c08d89848a1f045c08c8a1688e723a4468811f11c9118683e84771f1508160188205178a10221d1cc6919fd0e7e7628ea10b2a38aa1aac05308110bee02886510ca60efc71a423d88e60aba119c2330b1e164475242339c5e163470f418b80a238820b6c36d036a0d9a096c8dd13be046c4d4412b895e143a093c5370256036a083c10d02d903e631280f3011b013403b4079803600c4203405d80ba020c042808d00f2049c1aa823d01f21f343e585b503161f243b085611d12371c136878881f30d54119823d06a603e4093808d00ba020c042818b057e0e8c2da8707045e0bec2ef833b0c96041c3b98797100a20ac049812c847b023411e8deb1d3e0afc3b186f90fa908f607c812700f2023406680cb010602143df87a90f963abc98387430ec2118474485cd0c121de207cc509073e03e41aa8127011a017404180851bd61fc43f785c10b6a1f643f48cd70fb6063c22b823d0ec503e62848355024e023402e80cb017e020c042835303160e7c11982bf0e420e8c18880f90b8216d4383822f158a0fcc40b878f1ef21d9a1cfc08d010602140c5812700f20e7c2994721811a020c042818b06aa08cc15f87210f021d749b587648e43032c15f80c906a60d54046823300ba049c1d185b50e0e0e242b081cf07a2142473b83730e6d1c1e041808503161df445f8fb10f3511e61f98ac481f3177c07c4355824e11e46f5870700ba21bc2dd83550f061d5415f8721038a2c5223cc12700f201743e685bb0f8d0e8e041808503161e0c76a8e88824f023474f8127074601e4399805d1d5e504c3db43a3811a37ac15f83a308f21dc237cc08d1bd60afc23cc0cb01920e241bc8e7687470afc3b28e891bd61f5439386f904da2032093c08d1f8a049c1d184790e4e37ac37c870d101a20143fc88071d5a1f5237cc70d0f1911e60468fc5024e0e8c6f58089010a1c9c39686f914961e7c3cb872f08f21e2a37cc7290e761be2394c087010a20ac3ed873d0e52053c0e290ce8e77020c0428093025a1cec3a987ef038a053c7cd412d8106021c3a5812d038a3eba39dc0930112020c75684570e6a07147db472d8ee61d8c3bd87690f023ab43ae47278106021c2ee8e848df3022404288870fce1d444588479829e071422b90d687473f1403c808d0a65049e7e28079011a)) (q (ReplayFast.packedGroup 6 0x9f415548f3978e23cc5de48858bb6143c4424e1f80ba176c104c54b0412154a709c0532921383e49685bf12b1381661d85529bfb11546da4de7996613c44af4ddf87c63e92594cb290731377694a89068ffb077c3fe4dcf913e33ba6dbc31d06923822600c1c5236d2fbe1c087fa90830d0c60548099bc61c341acc1af25e2078a1a1c35906862d046d9814f17fd0d6642089cc868719845a0880917de13ac18d838106860d04808835897eb0e6c0e08dbe901320245fa484190821984a1b8c0090832104608c1dd182219825acceb1128d21065ac8ab31b6e0e2c601866109be37041a88e5d108236026e0ceb11b5d36fe3e0854c9b6f118c3304db3870219fc29193bf0292458267ec65f19fa300a6d7c94709b12ca6308867c95672acc1c08b289b47322c00a475f8bba1d7a522cacb289a29126c1c841011d061e32c81869b032b0c4f1d44d1481044608883fb00650b9617289e286030bcc18080da9ae337bc26c84bd00bd359676c8f5c88ef3f74903847723ed017e02f81909ab3219426e84d900a64b0a69ccc89080934d661382411bc934be079807698ef06cc63b4d219df21f9a68fc1eb1a2f1a9c0c94d158d4e0a9412f4cff836a5162611cc2313990546184815099fb16ec6044c3383ba30ca3c6c0ef0165005600a878c936f00544db4b35802a2cd2260c0150981251e00a8946917f005445f4389802a0e22104c0150411049600a81248f1f00543c74791802a1e42679c0151b652b5e00a8ad6900b00544024719802a1c620a9c01502a51dc600a8770824f00540934151802a0542677c01528c92fe600a8bf8968700545a14aef802a2bba44fc015113d33b600a942a94db00545364a5b802a296a4d5c0151355338600a9404931300544c44cdd802a43da653c0152385321600a8e3a84f3005413c4c69802a35c261dc0151b5d30c600a8d1485fb005417e4c2f802a4a5a06dc01501b500ce00a8032984f00549434c258cc2302a611c11f023223ea494c3db125111f623e924e983f207c1084c0d8aae2ff613685d296b330246018fa31815291e32a8d2890f3085440348718c9e4a3a435c34921c1210e32a928e903b178c05582ae901313ac497473387b64a2a28ad17309b511f65fe847d1841048e00a851481a332840d99160819f0054399405f981a064a00ac12300be210c06880cf002a202427d881c81a3210c02f8e0b10860344a3a40159086017c00a834b16b2033e02f8843069e51d4421820d019e034402f8843206221c45238b8b10f236fc4354c198a02114260ac3b305892f9e50c833890fb176c69d486594320cea411c13b026a344240ccd3d09ee4de2235c50908d51fde1138b048f530cec032c64b09b5017e067805f0f52208c3fb834d276a019440c879928ed208e02f8823002a0d34421c7a910f9208e3d480cf09f621f23d4cdad019d1d1692491870b2248c2067d31f28e903061b98be72509018e05587a880c31784598405f8e8a018c43e805f0cc213ac421405fa8ea033c060806100be208c0f484f502b9208e031887d00c2017c6d68706901b136c3ffc64b0671034627d801480cb13dc00a40638ffe034406780c100c6018402f839100ca19b4432874503d207344068277067e424a032c0d1019e0e443ff806500c6048c1bc8c1525ba195c6c08822982b018c0308de697f717a43094a1d83b22872357c4b90d5d2f4e60c85bd19f12f2e7b890d524c1226618c924885a70b4c44c43ef87de06025d5c10f292d2e7e96b863b0b092e4e31e84f91b452dbe92492370b9a46d20dfc1bf27092cde5c185bd16911ece3d98d032842343259ac08527952c96a338af696373f7407191c4950f024c7c54a798886278252ac5df266d28f6217925c93fb3fcc92a84772495278e8888fd902f643aa3e8c7d122591e3694384da8f031e343c049df88361b5a260c66f0c9a130425f803293b73e6486249c7a26e44a42ca9106929b154c0d8854a8ef71dec007466589e6257a0d0c665186225320cfcf710c223d020cbc197033e06640d290d0832f271c0cb81a12129271e66e908c84d309a47a149bd894a11b24ddc16b098204424dbc08726fd26d60f78736820f06d41b08106935b039c02b82bb093a4bd24d4c0211b69268e10a868a91c31e7c470811f121902460488f8a931749d430891dc92db2a4454b85af1515253601c80e5028201a24a4c5010891251e32584bb097a26ac19d49239532258460584ef1969112e0db84a325de00bc22549118c7e19242d2490f891a17bc2444903818e035c0f044e189ea1372173c4e112060b9c57444e191f6241427088fe920713bc2728ac091d3046c73c48df81324d4c9c548c799e63eec0bc8fac9187005c676414f829e4ec2460c303081504f609e8edc85370e0414d48bf843a08a401948bba5ce0c9c3a9479b8f36251c08f890280db10ac03648b7941216f450748b19162383c08c811715e522c64a988e3023e243a456c3172019229688786112265223e5e9888f16e9211e4238bcb13fa07144b648a192de24940e488e0913b33e44da8a0e913318fc31b86450c961d0a1acd3bf06b21f8498c934a912f192431f86450c96345c1688d530b490e2606b80d9019a50141c4488f839a2c52445c467194d0bae07182ea8a67066429942118ada0842109c56d0425222627a8ade8007) (q (ReplayFast.packedGroup 6 0x137ca31879b0d1637bc26c84ad0fae15c43948e2e8f372d8ca268a2a8ec7034c276866109be0c14009808f00ba07643a7c4dd1cde35c22e1c80d067216e61fa83e314d9115e19e822d08ad13b600984b101a6017433084df083b314470285ff083a2c7a258c6610cb61e0222bca6d06710e4e18587c5075e06bc628839283b3031406180c703b20e4c402429987c2077e20d844c81672b5c2d440138026077c33084df1daa034c32d80b31129004e14c81df0026270494a88d48027004c22b866109be3b5222bc01303be034c32d80b3112a1982059c4f50e9d004e14c81df0166198426f8763002601741a1cb05061b087c1168cec816702cc14cc7ed05be0a549b0417b89da468a059c1df01a602cc1a1879a81670a64186866109be0c14059817b049a0d0c33f867d0a46179c2d384211b6a22445d7417b871607941a1867f1fb6444c29f817b27622cca1a1c769252a1be214cc7630cc1077e0ef8012841f0c7c19d41df8e1a378c0d78c5102272d941c9401381a6004c0ef8113041e266c33091b71db60de426f81c11b7e2692107c05d130a2bf49b683e507ee12c442b882f18aa18046cf8dcf20b62662089c0d30026335c258820d03be1764089862505be0a643f68a1083bf004c42784b082273134009c0d308ae004c089866109be1d3c33081df14223b6c50d41df95fa077c55a905b26122a7c29180211b6a2c920efc6611db62ac2089c01301a6044c22b411da8c61982089c66103be518a009c01313d6004ca26898c8027115c1a185b9062a162c30780d3085616242e186d10cc20cbc26f8117022604741968def0e9e004c0f7820f29020de451d474f9bde1ad441d894d0f0e06a4975863d0c8e38a2009c315068a004a2dcc0d308ae077c18a83430b16183c21585890b861984368832f09be045c089811d068a0cb46f78013041e23ba009c93d12ea25a43a789630a4a004c25a92928b130c54196857109e7237431641df8616017427a86b5129a314431181df1a69115e1a185b909e62bac4cf8a1715fa2b4c82d8a9d08ae2abc330837909be2fd42c444578126155c18584570ae650ec13387d306d60eb40a48da68fa70dc43cdc2950cf9115ea1c845508ae2b9c31185e70ba619f433d826706e2148c1b3864b0a3116e627985b90cc213ac469466589c62bda2dcc4f30b72512433045b98b720d0c279866109d62bf499c88fc8b7313cc33084e309d62be426f8afd0686034c2b985b915ee137c76a88f88b7339dc47e88e5120a50e40498c4f08ae1e6c7c5434381a60d0c2ed83ed0fa612449c2844d1bd24b021a1d4570686198426f8e1f09e616265578edb15d113ce6f8831509e50d0e1a1866109be138c70f89e889e738b4197434390a2504c33084df09c6387c482429995aa189416f8298860b0fb43e98e031d49034e18285b50b12034c60443058cca162460240d38b72034c1178bc50c8e2fdc18240d389e619942dc865b06862114602855b0be639a406985d2927f17641178a7e91371774396822706061a8444d82b08b730c142c485b90cca2b3c60285b5126230a22dcc5b90b122b0a2dcc5890b722a64182893f060a1624332884512622912422c665108a30722dcc5b9060a24fe5fb86471be208345e245b98b7216c42c48305183a24c618a90b111bb12b45fb45b98b1219944e78315065e045c49845898b7217043328cc109e713cc32d800d1c1d13ce27988c11c1d13ce18286651c1e162433085b9087213cc46e893f250623c22c4c5d907f2162238fc5e10e3d2a662ee865b001a0d0c96583031cfd1c7e03182b1014a1c7a522ca451835199654c83d30cc934d62ff80da8ccb0c143328a990cb633f42ee942906852a663328305153233f469a822f1b0108961128c269b03017452d8ac4985f2f8c43284d9097a30ba69acd350cca08346c04d358cca0c1454c8cfd0ac22b141ff83eb1a6a2fda54cca99096208bc54c8665060a12c410685d90ca64b2c6f88afd1426416c54d4d819be22b0a54cca990cc2137c6c086651daa2e1a6c0cd810cca196c5b283429b03199460186651b013b6e98483790a7e0e6a54cca990cc134ee2f18d3a8ccb3b6c2e086650cc134d602e863d1a693b6e76d83d31c1d120624092a51ec53b767a2843723fd3b6e1828e0f26da0f442b082e30cb6003433084f311d63b6649b928311b13b5e0db85389dab0de45fa4e0f8cc213cc7074ed382160e4a52ac22f14a93b4642986e1036a1a4a182c3050cc12dd682d8b749d272b5c2d2457d8ca215f47494ecf8092064a766c0c7062106061f48180809f013c0c94ec98ac24bf41de8de49d5b0fcc27a8e9e959f2b3c2da9450959f2b3c2dc8b208f6308bc3d84e9f80ba3a7c26b84bb097a3ab2762cca70b093ae617f93969d5b08c411080329d4b4b042244e9f8b0a191c26b4a7da55212ac53e4e9581ae12aca0f49c58dd2484a3b1c763175d25ae4e281c5039225aa749c4d50c993a2637d80209d0b16c45d94e7980ba1ad427a894d1206049435a86230fc61832700ce0118e539de8b9804908a5395e63a84eb12b5393e9eb8cfa9c87049412f4e3b92d2138c4a54e3583c60eb2717ccad13da19fa0eac1d502c20632716c731042a11ca627c05d0a9625342a9852d03be036c17e8c4e909b030c4264e2b80a2064a714c5ff0b4538861fa84dc977b) (ReplayFast.packedGroup 6 0xf3a4bfd365151d220e44184df19b2118a441c883181625fc4418873132626662de8cbc932731ec95c8cbc92ff220c2818349193e260c507811920c9220e1a5888312fe40c430191cb24320d2c8188b8b180616bc602497f91060d2c9ae8b8b0c0625fc4c985bd0b6e32da4c9d2191cfa26162f48cb692e716dc4b9497f8c0631cc2de85eb243125d65ab826d14bd220e6048c7926ba2e2c6608883197525ae4b08cb5038e27ca4b4c26d14cd258e06c8ea2801306f40048772928f48148bd8591243125069e68cbe926b4f3464a493190e61eca490cedd241d247e9078f45087a47da48cc3d90aea189c2664417838e151a1dbd10122060edc20b490587024f3211ec5dd010e020c11e82ac91e7031c41348ef80620c0c45f85dd177916262c4833891cb071c51c48e1838a201246ed2a700411fae72d87eb1231236e13685f310952356680936319f51e7e470879f12a11f665198ba9174a1f6459648d3929a078244bc7e318d114d62ec8534835b4d9c65081ad0a9d22465ac84da9007510c4014225845e0892402c9c9039a27fa3bfc805285a1dfc5e345898c96162242bc6711b051ec631b88968f2300a43c8420583f20812112c7b11d6208922e1ceb10b8520467588c2e8303158c0c042d386be0b4a286c4bb10210abe33982b10a1a0aba0bece7b02f909fe014827e820710dc081479180361e4239dc0e90e75081600d820490a3395c661484f81da36e2422d43d19dd20be577833c900b270c46d81cd13f1200e6d889a48ccb21cc75883490e161eb433247d382620c8419c47b19d62296a3d4c16d13251d8e40e806305e60a223a7cd530b4d1c361ec83d7126908262ed8fc504111c2e4a3881108ad0c7e18f8fa48dff0f641eb8b4a814f029c02a465f97760972302c22d0679175e32588110b130fec53644f389be154c3c044eb8dfe1132091c3490c9612f425d81228963004c32f431f87ea08de6138786823b19cc5d5864c81a7090440240138cc208dc18f860501a612c418f84f5046e16ec009811d197235e4703852306f238945d84013846e034c258831f0b761c2c00984eb13d630045d84013846e16ec18f80d30962004c385805d09e6175c5b189eb029e328a275c9751732247a258c31f0cc213ac11b431f863e1d8c069431f8962034c18f811d0b1208dc756866109be0f4c32d880325aa225457082ee8b13034c75682370b6a395c330431f81a6017418f946e89c3326c532905b16b508de009858909c108963d484db046e08922c4c7d301a6004c38685890e16331465d8aff0aae1d3a3d7c16717291d3e46e845a8e1b034c75687d28e1713d46e04665869207749cb8dc908ae0bfc184802f003a17940588e832636063a18fc649063e0c8465381ce85470a8c70d458980261624069811d0f5e0fcc3d84589802627c400985890cca30045db46658026257a2c4c01313e2004c02e80d3023a1f4c38584f30b11175e27a8dee8b132d9c0a78db3195113ce27a83490caa4b2c6db86ab0bca087c1168c2725d113866f38660823b034c08e84f309c23ab43868ae489e71384332874f09c3162427985bb0b6a175c08e80d30026196c75684e1267a280c1e883ed1d362fdc63084ad0972335472789d3251916262eb811d01a613d4710865b00ba13845fb8df10b12309c10684430482098412f8351074e154a279c013023a034c2eb8ead09e5201613e820a8baf3a6c3e9866109be04749a685d70a951f4e00987af852e19823cbc2310f5d13ae2dd8e00852f31e4275895e823b047414b80d309621d8e1f98dad1d3d0a5e38585bb13d6198438585bb052e1f4a385c70b0cc11d3e0098afe8ccb16ec57c44e389c6199457444e389c62b92386cdf90cc113ce2798f8113e113ce18a897f12ee155c27946058b761812385c0131bcd16c666085b11975181614b8cac8b13017431e855d184d131e1bc891e827f42bc09f8f4280271d7c00943df8d420aaa0d0c50b03410c160b483050a3a192c5e0430582d2147a033c0210a39004e00980670bb218140698067096225041f99372820b32942928cae80cf0f7c2c4801301a6196c02e8305111220ec27a86b51c42253496a85231b820d44386876302ce06cc26381a925d6036425584510722188c12781050e162ec40338e4e8e174c24742430587be162400980d3011e198426f83050f2e1d3a2c4c3df00261c2c608866109be1622386c70d0cfd1c2e009870b0cc11e6e2ed83e109122c4c960844c8e1b1ca4278c5b10e4d0f7e00984f107be1764302ca7d0c390f7e27880d300260f7c73c866109be004c27883df0b1316242d88ed51761162626f8ed5174a13ac49043df89e2198426f830b0c46179c1ef854a89e3034c258866109be13c41f98e9e89e3198400984b10b1213c42d8870d288a26742f984550a464d846da88f289e3181449084f1179118161bc896b07351626009866101a6181425885890b621e6c4fc8b0f0fa73e044b4479b89e2377449889748b1332dc302879b09e21624588479b8b1224223cbc45f28a91c2e3cb85b10e151cbe19289ba8e1b33a476d8bd08e171cbc71d46058e1a0d246f181af09da01d40f144ed8616107613282630c0a0b5c1d4401381a6004c276805d0e1613d420e4763972a192c6ef8ce08e1713b402e866109be36bc06984ed0cc2004c3858763011e)))) (q (q (ReplayFast.packedGroup 6 0x5f217bc33d044e00241c5822f03ca01941a582bf0e0e1e0417b44f1838e07145e7434b80ca14020bec78123dd01960ae806509ea2f9a064c72909e22972032c00903ca0cf4117815d00ca03241258339041a0c741c587ff07a216e402e857b02f90326032815d00120ce418e80c90b721ffa032c33902ba002418e80650b72111c064c38b1d5e032217cc3030e5a0b4412e415d85f205741a585530dfe05742c48009155a0314334831d0d560d9c704821f050519863308a1a8e6b0de45c8466982ba162417c84f700122ab42588a5d23d905765d1815c889f274422787ab1719076606a81d90e41113e67e83791719057639a83390c7e19a419c8735089e00241c587cb02ba1d2a3a6d23523661734921474b8ed2118c8f74743993a39945ae4735889e1bfe19e83390c96191431f86490f8e140a1b9c893146d0c263948727061215542ba932907b21bfc1b98b8e8e472974382c31923e519862e085bf12ed113e2278be68a6f12c44b0444f85f200241c584f706720c8409884b114ba09a44b040c99cf6033406481e50a6e113c13b88b3070239cc3f2444f8e9a1cd45f7874a85f3438417c43a592323fe44a742f9974600240f2838b074a4a7c19e833906260c84227813112460be2290c9170636113a1d2c3a50671113e25883cf8ed223dc48b8e6513010e9631f92dd0a090e4e32b850486b3036476640f38caa162435380f3018a1d0a1a4cab323dd0c2639385b30e510be65f882f784960bda15fc7230261076606a80c3062107567038cc6822717ac681400b93da22aa004c34900121f146dd81af0616188c16d811280130d2400487fd0246195443990e1067a0ce45d182bf045a191431f8a6d00164b7405681d914620f84445848b08aa0f1422484df0cc20c640ea839283b3192431f841b0b460dfc4e782470751075698792f90ba1002e6e4939703ba002c0de854e80130d246cc822717461c14004830b1b761f140ec88088013048c1a483390c7e4b741908d99044e1c141168a6d0c9219143258ba30caa1f4c17c896300120c2454683590b8614043c081d5074a0f144c58519102e22ac009927a874b0e945138518874b2d54a4b805f0cee0f841e7435985f20d245d181231b32089c19c8705045a29b418480090fa618fc96e864b06b2041c22783c50a42270c12a93bd074a2fc400986e919924c544be444f86922e8c4e183490246366419c82270e0a18fc96e8255183216e4226430992c6192431f841b1f690be61a487d302460ce431f92dd1b32089c382822d14da27fc2e185011456113c20c8a3883ab0be4184825501b605740ea89c494730ea412a8826889f14041d48247089d28ae20d837f049611424ffc34902460ce46cc82270e0a08b45368a2b13fe28e2227c255089e0f8c3c082f694730ea4a308255256e209a4ffc6490c7e106c1bf8fb5048e27fa515c3491b32089c09183390c7e4b74382864b0a0216e426d441395163a3c5bb43a5872a09541d2853114561ba47fb8f73226a104c87d41d983b2258c3b886228a8b151428d4a3384c6168422743cf890a0f3a515cf4b223604ec85c49ed945604142d789ec945704142d78cac944f0efc22449c58a62271240bca971a1a416c5c147438e860aa223bc089010611dc40b48119022172a506cb4d18be416c528426984d242ba4f5c9eb1511282664783d518bd27ae5ba8d00933b2a2c2de8a9690d72cdc5bb44918cde19cc0078d8d092120be5048cdb029e2dda2e7c6712792173c4e79374902327ac20347ad8282337a2e5c5cb0f5a10fc21c8f5c8ccb19bc5f544319ea610c491441d3a62e074a23ec40108f9181623090748b971eb4929843b1ee1100e017840686973a9c19e41238692172c0914157837a289a091c99d0cca336443584030692048c1f48157105d048e1a487d302ba21ac6cc80530246100c1a483e7080e0ef41a591bb12610f9e75883e6880721ac091887d1022118c1a486050806309243ecdc1080121ae26e84630f5a309223ec7ad19fa11f23d6d24f1eda10f4939434b86962674332434b99b20d2c091800d0f5a219443584d88f5b048c006834b08c610043188a46869721f40918665069620343d684fe8ccb048c28186650a0921f60918cd906921edc96a808f001a247c42041238692048a435c6430976014c43e84048247048c2e5c589061203c41d745999a1e0ea2091c12306790e4e5068b81029e338a091c5cb10d628ac3828de30616048c5f682630616378c10f86550e2e0e4c18e87170b32188a515c86b0b9628ac02983390e0a191453683e71d060fac2f24a2b901a172a50dc9830b7a25e24ffd2b7075d1ffe3ff84d6926718f41e7493199fa24ca2e5cd990b9624c412b89f99d4e36ea498c349126233642e5830b045e2d94131862313f246ec42049f98b3e3932498c5cb0a060d2c81884ec910732741ea8c6a8b97220c1a485cb133a140c49892148923124423748839106196c231850300260d2490a4403880627ae1de91ba93a70c64301927e939f0b6c7694037807200dc7c549c984c61c5c1d4448189022f2a4e1c3af06b20ea24e0c5b70b7a2a1482d8b70937709246f2419f833e3dda4ccc99919911626025833c87cf0f9c2c449a5996a13bc4b0400783de001c725498b931649ca4cfd1cb181126761a587cc915722ac65949938c92) (ReplayFast.packedGroup 6 0x4dac635413f8962170c017841b13be1f4c2d3833704961e040988501027d028600580a11c121cb43d8889a81430024032800b0f9a003442080c909622974018838b050e02841e883bf077a0f0c0be82f703aa293494c816083ab49242d9816116f9073e9249231086e3d620bec02f0b4e1b5c2d183370726092c4d28131027f04fc3a68980814300c4143800909620e2c406853527ca210452e82f7136613f490f80a123650586548905b1a1103ce64e85f3193102861ec83c8801700c4064800900ca03cc0e782250302002c1e883e707c20584229817d133e02842de85b31a0e2a3c82d8b7a82c31c9c39481d50b662aca005c0c901e6019401882250302073c0048589048e002c0b0817d865627aa0b0c009019203cc0328031044a06041c587bf0b12073c123800b09620c640b0817d078e1064184820d0696076494f434b96de385465f4161830213842988161248a48842b9856f0695058645593cd0209002e0c0838b2492002c23384bf0a3e138428c8161083214e2005c00b0a62491a270c46710e5091e004838b030200c4112824713d60cac8f94247901a00c411287bf00120e2c270899f048e0f6491191ab0b6616f44bf8d0689c30024229c38b23e505d62fe81748143267c12380a112310f2664e896916b90cae4c288d517a1091e64b93de844b089c3b141d58e524a2c39341cf81e603242b381cf07c2106c3d193e10fa5073e06480f314aa019400484b1071611744208a5d039e05f41de86b1101a26cc27e881705ee16f492041cf8b4e1b5c19b8247134a14148e792432482184466440f3806200241c581d5065603cc2c481cf044e0c242dc41cf806207541de83c9039e0cac0798009019205f420c8589078e0e2c143822513d6283427081d908a6012490e86df8fbe3fa2270cb6f0dbe1862112c00903aa0ef4018832b01e6162440687070e960c24106822509c20f6c62385af1c0e3192270c75b0fb22e6427041d9888a076429c85190f550c2618483368e0f00241c5923c8b13002434043098c7e1c1c22288a681e70cac0ea83c9077a073c4068009071605f400783c70062032418485891c12089c079458987160a1c3e58589100227ac2db89c119f520062de880124391626911924916de282456e93de86130024184432b83aa0ef440680090716106c258832b136613f42c4432b88360caa2c4ca5d247108967248941198907560ea87cd00121d2a0eac2250b120f0c00484b101924f844ef8a5d1c12075440b45898b1221ce3ff83389013163c2c6917e8f47159c49985a2844b00241c58589001e019425880c9101221cc1128b8b14ba0c643d1487380120e2c2c4800f0caa43845184721818a1c82404c6550dae36947048a308fff192c4c947cb8716267c91f47a38a0e26cc92145898b121e8c3e547e5a44a15cc8ae42c5a49248bc8ad82c523091f2e06483cd0b124f845c585e50caa22f43e540f38c7e03cc383458980ca0efc1e68009019216243a587d3877e20341e685a713be168c19b85010496091c51947cb8a6200241c58681247a1eae005923a8b1320340e784fd0b110326032800901921c16a0d8456819303240be87cd001212c41e38a5d0f561c12195c3bd101a13fc335417d81120f1422b40c980120e2c064832b001e291c0be42f796ee0bdc54547c7993a2d746068a66890b134c95184cc82fb05f422e860282fb00241c5832b001e032474184b11c4e042c52e817d090e01941958009283607a422b818f005e0f043d592ec82fb2034280817c8657032424287c7065618e496e47c780120324044845709620efc4068a5d090a25242ed838b0a0e26cc7408e82890b0194004808908ae119c01784a50c12389c08582d9090a21ec7414485a5da121455240c98f9a03223d5c5190a3e12ac76b46d3818a031c305458990fa1b4a064d0e1019110b62588bb88193002403287ab1b820324024833d043e0954258828714ba1e041a4c38b0f96473c7f5828f23650c462c883a28193002403287ab019211446e089b3001a0d24200842c8193002403287ab1b821624228804900ea11241e883110fa60834117824b0f0200241c587e5247203243e347e586fe0ce23e9c00900ca37043c087cb04ba0a045df4311859e0c423e5c38b0d3248e22c4c00900ca1eac6e089b3069246ec71385888f8f15ec39447ab80ca14142e185008f4727dc70446d3889210b442044c1803a00c404484c108dd0d261c583488d030e041bc8b2e8c5b2f0429c442d8c5a323421692528c5b49cc51e924e885b10b493045718bd6327a273cef1055512ce3b2889884331ca41b984e707b2134a0aec4b100f629741c58329066e454c189857100820a440f8815d0f460864369862d09661a023adc93519351d2e25883190e87297433e44e794ba139c1b9470784ca1d6c130430986122aca382cb3f0cfd0e7690f91b311060e744ba83d507b2318a1cec3d707b230f217bd05b1a0505763a18a6680cb2e8c0ae82f70cda0bdc032800907391bfe4698552873b12c452e867f0cfa148c2f386230a9e0b7c0e0839d17711aae4c193cd12f919a6258865d83aa3322032c009067a08bc032865d071647b232ec72914ba19741bc88948cbb197469b45b98962180c382413f827e47ba17bc7cd05ed0d2e2bb800b0cfd0bde5d1834b0012019417b87690716)) (q (ReplayFast.packedGroup 6 0x586258855102c1084e6cf87a882c307943c08b3f1742057493e413f913a0e6a089cb050012002c1a684b10217297433440d18962044c9b08bd4814318146b2813713b5019614b8cc88057002c1a6800900561d94258860300ca0c6418e8b052116095c11386e102c23ddc0d98137219500ae050800b00561a9c12b825101a2064c19d81db0c7e192403b801d1bc90346005802b04ae09643538b0501a208bc87240d18012002c1a6802b04b2095c12884b1160a29741c582f70d4e0cec19089110216389c6a881e1025e39d409f88b720e242fc09a91208057002c1a680090056089c582838b108212c4068402b80160d3400484b100560e2c42080d194ba0a8a015c02b0962002c1a680d11b82137c12380a104260b9461040d180560024005834d01a212c452e838b04d1091e015800b096222441a682551815034600484b100160d34231821315160344162422f8f620cea068c37917a900ae00480a100560344113822f10ca0cec31f864906121b5c7da8e271d29053e1bc8bde81a3028401584b100160d3400482f7045e0b941c58a5d08b209dc186824903f60c2491e85a70cc2053c0858e2701a20784123430d805608bc00580a100120d3425882f705ca0e2c52e845904ee0c2491e87b310d62674136830d05a246c2186c25f0b4e389c74a93f6861322d45f48d6e85cb002c0048671063a2c1413b821f04920be46b782e485f3036407989a6845f0024005834d09620bdc050802b09021d7411792b485ef30b45c68b9918550afe120825e8117022c09b809a829f22dc0a7882e8547266491e413f8cc20a8a015c009057e0e2c005834d096200ac09f42e58b563b42162cd051c8e2f5215fc00b069a12c4582822d001204fc28188108547238c4c1892705ca23da13bc65509b246ec31e864b071a1f9a015c02b04d3140c231923884ab140c2e5422f894e2fa2089c1131a0905764c085eb130504fe22789308143002c1a680a10a0a1d9449184b113a5028600580090142095c128813f0d4e0cec48881930216319a09fc00900160d340508257160a04fc19d8505143104fe0f28841071626cc283802b223e49043bf8255027d0286005834d02ba08bc05042558cc217042df888f19d5091e12387b310d626741369053221204d485442479eae1eb489040a180160d3428280a0827f16f444e40a18012002c0f2834d04d204fc00482690716002c1a6815d0962297422c8843048e0284186413f84aa322c4208923027e04c45d0426980160d34282826902b909562e5825484d337ac1a1415d80160d3400486551366141c23e863104d20e2c420928f09620bdc52e88170b7a0572134c00b069a26cc283847d0012195418e883d160a089c10681e50a0e26cc25886e1036609545d08661074a25e212ac93119fa27445c684f1236d091e05085d7067508be2828dc0844b36d43744219925624a449741d99f3e46d2032c60309620e2c03240a18962032c06680a080570a6c1b9802b0431053e2df8b370b7a053c672417d87020de4595417b96ee09b4545415d8a0e26cc920406594ba12ca015c1190ed1002e5d180090caa00ac258838b067a002c694863925ba297422c82551b95002e19e822f044e002c032802b057e07ec116820d00120e2c258817d0cda170c52e81d902ba0ce4a4b8149044a09a412582550c46179c1238349161a05ec8564247871629741348313088e111412391e7074609dc2098d0284ef1f1c26483db0aaa0d5c5a84247a0d2411c835831120e108964c0894312f24ce44a941d98012019400584b102fa19b452e833d045e089c15f838b06723ac4189845708360dfc1258269079d05f6032833d045e089c15f81fb045a00243e6817c83ab10f490e417d871612c452e817d101a356419c94971a3e0c4c0a48269122e260474788f682fb1004420850308c60e720b0c6ab06f2249a015cba30f9a00ac301800909620e2c391415d854602c4024872080572e8c01540c981b233c470e402b86721174004802b08ae033406584b10c120322015c45d001200ac20d875d02b900ae19e822f21c20074190864b08ba019436b837f05b2092c0858825280214643ff92ed00560f84a4b415d88c6140c1c5868123dd04fe1c587690cc24902050c609014100ae004806509622974870832102620074015884107164bb4a4b870b086209a4231895316f2259a005c06500160c74704808e81e70364a13400b80ca002400587048193017404480870716232c52e8b6e8143021c1c588cb0f4e1fd44678a5d1c31002e00580a1044e0be2050c00b014204fc03280c90b865154004838b0b1203cc49c929f25ba137c31e863f0cae0cdc8f9820d02ba05840be83db090905f665b8e69197105860b085f3188905866328a5320b62d3a0aec02f026200c4143802b071619fc29189710a322c2423481e901b6049416e824b04ee251209fc3e50a6903ce032800907160324050800b00620a1c2c4813f0962515417b80f307a20efc1de83e11cde19f452681610aaa15d42bc858d244e46b47f285cd05222a52079c0650012032400580a10962170c17b838b0b1200c4143813f28aa10ac1d8801d01e6176c3cd86230912095412783c5058a1f944fd8161149903ce1c582f7016219f452680f302c215540be83db0aea46ac2bc8fe3041a05720becb9b14ae) (q (ReplayFast.packedGroup 6 0x1a9421287a9071613840e741e98c062bf41228717018a035406c81e9084e073c1c084ab0b6e2aac47d81cd158d1326004840b00c22bec2d98af885cf0c8400482e715f6002427885b3156e0de426444f180122aac5658379001213267348afc896712cc56585af159112ce2de85b71631108e58e84b300c10b9e35083210492002457e82e7260616140d186490aca180c342871709c22a9c55d936b14450b9e1248791048a0b64126879504920c843c8824505b2036406a80c50e2e002457e86a1049a094411d84c905ce19242b18423039e13c438f836709fa16dc57d44fd933e2acc611907289e319243c88717048a0b6457e86a106ce138627085b714262a6c5598e1889c3287c3938e191545073e55d8b2100c217cc1bc81ce85cf002426483d10b06371c2ef8e6f258e04bc27084df05ce152c2918a77133e19ea264c4c915d91386266862b09c2022c96488f889c34b2450844c995e216dc56044b38b7a16cc59044ab957224240e68b10880f13542034205840a1132242c321089d11f6004865b06420d42233cab726c62c72190c4b108f9034619084668117022c048c09101a111f6004834f1601119e0048af888bb14242984317837a321211ac5610cae26ea030c45d08fa2e1c2338c03189a08d46028c090bda12140308a41062e301c047855b17fa2d0218bc47d170e07745208235180a119c6018c07062e2d0461a8be5149e4c1c5ff4317862e2b347474061895608d46028c090bda119c60180610c063af2255cc09181608d45858c04890b27347c0892c88fb119c6018235180a4d842f385ed15b63022233c46713c511de959801b0d0a2772233c467170e301c2588c0b1bae0dc411a8e691809119e6038235180a17cc9b0445d80122b0a11ac45d046a179c9ae9361170d08d611a845d8962302a11acc0726ba2e1c11a8b99181108d611a8c0300122b0c96789e2846b4d745c3865700122b0c2b0944b0b49017e31e805f25ad02fe8b491631e3a459443a914a80bf18f469e85fd0976192c32386430ca613e46f287e70b460b6431e8d3d0bfa079425e84b90322017c59a88571c4d005e00b80be844708d4111803288af126c08141c7900a071c4708bcc88a7023c142444f80120d42218c81b0c82371a214c38b001d106669092b488271944214410381ce0adc0814403886e17121fac361064d0f9e01c841087cb0de45cb43e18bfa1b4c6ca860a827b2e84341813d10de050c775413d8d0604f477043cf86f224721e4c7af0a750f0e62b895683ab48f40ea8f52871b0e343f3435783260d5c0c843b197e60da21d2c01908050e8e8198f0d026e426a1cec427084a031c3a841fb83f6197a1c9c79f0bda04b21c6c4a70a9d0e06452913086af06ac40a434d917e0aa205ad3850f1a02d4132434b8ab6174a1a4d2e3141d0d16148919c868725cc497433d838a27a219dcb4309190ce610a890a866f315c2a340919f160244149904e866b265c08b88f686570e0c26d431187ea136a10fc1b3043e0c42190cb270b5e2c8a18ecdcb0802120218dcb1726de2bca014c02900650c4625c8544861b4f6457e402384fa008a184c4f525a90bf631c8d4e85f32b341ad42f79c620632172d22f0b2a4612165cb39182d0b1625687d6857b24f44a583d5125d08663868218805300a447740d38ad2034a067c01b019d0a9e5c992e48547002445d41118a1a044214bc0090b3909de1538d1484d300244d840d38646034a067c029019d09866bd818e84ab3be497b424785fa227c1d44237924211da117d3730b0908b613082cb2539089e3288c42843f06ec8b040bb85fe02ea109c6711a7503e607c825e841f1d5c41340bf817e01da0bdc17b1a05024e5338c3d012627920e5cd2b1a4a3e2a0e1d305200d05b62b98cbc82ab0c7c6d14125999232f42d78cc281a3024481e40c1824a372a005c1cd001500ae2dd85b0801707144c74009805624fc004800b02aa03041a684b114b90306015875f0056002c1a684b102da0344307820f197a0e6c0e181cb06360e6433e867f0576127c39c83450ab201fc15e80c125fd083e0058155069a07d62588b6882db002c1a684b102aa0024290416186f21be2060c5550cfa1ce4060858f0aed05563fb815482bb12ac2a5415582aa00240ae831d03ea036417c8213041d0576005802b027e002c004802b272a055418e8deb041e1a1417c80ad1c850556015875f00560c7400481550c021ea46cf8b0482ab00ac0058b05027f094c31140ad81aa0a0c0b6402b80160d342588cc9001204fc005834d0e9600ac004800b069a12c409f8a5d07a602b433e85eb1c8e2a520a7c26728d104fea38802a81a30024005834d085900ae004800b069a00ac25883190e860024005834d00561fdc258831901a24d845f040d181a212c409f936317be055451f413f97b6342c5398a90822716d42d8410b896232f2015c00900160d34258802b02150326168874e80571fdc01540ad89622f7c51f905b167900ae004800b069a12c4085800b02260cd4124825304ae08b410f820d00560d340048deb0dc20be40d9821301aa03242d3841b13561cbc087853b02c6169c96080c509621f8c056813f0882122c6248d650c0a2b644ed413f81a212c40b084d7046e0f4409f8e49029d04fe2588b3f177205743be8789027d0576258815d0cf9) (ReplayFast.packedGroup 6 0x7ec3a041859c1613ec09184f700fa01ec0c287b50e82078c0fdcdab0ed9078e70584fb02460a2c0fd41859c1613ec09187bb1c1613ec09181850516078c0fd872a83c701ec03f8d9d03c507ee0ee8d1703f608de3ce8b3083c7382c26f8dbd09f6193c14f81e283f701fc0a593c50b25078e430886d1052177c45e418580fa01ec6d4818502f70464480406780ce219c093c861010201f46e1406780ce0496004864f0f3a22f2033c0090f9e019c9c387f280cf232400481250f0a01f4040808f02ce138c50e935f119a29d403386371b9a2f042518126824b049400487ce824b01f403d817b0f4a36a442d81251bd105eea17885b010201fc3ea88cd1ba22322092c3d1010201ec03f8d9d117250e41fc883e8227002455840a9861602a46dd87c5070e044c62687b70c46023c0f1885f08be098c13282410b3e305c490844d00c1044e05481130ffa36ec185903125ba19b4276863f08ed044e0548c3f0226073c83141138616188c092830b0c461ff43e28387070a27741398113002e01dc123801b0bfe0912089c30b0c46372c3db87fd01821f141c384ed04ca17fc1658237048d02a6185862301520c2c3008598815313b4089830b1b76188c1d480a900ea10a2089c30f0b3a27e435387b703f60c3c185839508160bac009811310d205ec2d98b4904da30aa175d1c91fc246a486682eb0de24e8c8a884b1017a289408b90668b3b12c4661430fa0623a5c185830f14c20ebc1d4842992c61dc20fdc6b303f50e8e33884288387070c1d14087810e47820d0d1c1221a415c8748f37034246fa2cac03319c2374a011c023011d16266ba8d770ced0cd619a8a248b0f227c1b4454d826632842a641218242151432645838d52122a277c4ef082d15e602d8cd28aeb46ec4f085ca84c30984154430f818a031c187847085a31d7495a41a980ee013426d415d85520b4412f41258d6a20ec3c384f502ba12e40d44113949216cc545402b824a00ac0898cb68adf16ec661400b8016234447381c911d9002e00588e5130d15a689384952255159602982688ac737cc2bc455982364ff215ac2b503e23912203c4070312240a28bc3990d160b7c10687dd055512362b0851685d30de43f6839b05d214c2203c1ab091900860108e8884d7066c135402997b200a2117c66f045d0f061e0840687eb04341fa4545821204c210ec5611b89034e10e80d2819f00b406742a38b420a8a29ac07511e514c618a9361261237c4964849f033a1c3a115c2ff0a2608ac3dc4521826e431a28bc6571d921612283c67b0a4637f42e845058a0a282c50145058b6616dc50344e59242018224cc8f7144a046c533448d8312225a232c7eb13350f9e32c93f08043008446e43d58cae34f21d3c4fb1c150c961928497093e496a192d2570932499a182cdf111fd0ab66f888fc853f4c8413ec3d500c109e621b8060847b2e9c2c14227992227ca060c5d90c4a30e406042078716018434084e482a7158c2c340cb874e113a060c5d9044d02a606580cd0c19028e06b80c301aa06c459a90c2810f475c8ed905d07ce3d02014c89f06cd008605180290cde176c74180210a2e19dc31b836c8053176c05180290cde145c33b8655004100a62ed80a308ca021c46280290a5e0302014c0290146176c46289b908ca081c31640a38bb622f42ed848d0c6a2afc01485db029a243a014c5db005202a4182830302a60ac415580a3136e18820a9c0a90bb619bc33b90130ef200a40a9829f0919054e1818637047a176c1568367014630c430f40a98052176c337851708ca02a433b863706062f041b4836d190a028c0a940a9805211940448325178209e46e540298a0a1dac8228519097e423c054802882a7176c15682b1170a09f40a945058012008227ec8b11f150b3e16787ef0c1113c60de87f889cb48f491484371ea5138e13d838506d513862b085811ade20aa186c0ab061a207211cc031003a08e2264c6570bee4a82259cc7312b2139465640e181c245d2255d19524f216549304485a32e164493140e181c2251a1b1c36317110ee637e873b0ddd0b1e28482c681fb03f40bc86b7077111f614982bb0c220bb2135c0e904d5119e24384008637138c18d41bf837e122a211c0130b8d0d1e6c98d910ced0c86301921881774d743db8dd70c0602ea186c19104ce368217cc07300a90b9e2d285a909524e2216cc1b1102908fe32b8502838f071c450422f8ce2502c97742058d1608341cc8b7305be099c629420383820be20f4d3d105be1e8403141cf896222c2068c20f0a95003619081cf01a2003400481e904062ae459083791651080e004823b08ce16bc55d8af125920de41cd862b14f60d1a006c0090642073c186800d26c22ae2006c009039e0c34190800d26c22aea006c2490642017400681cf04060024186867d26c62592101c6a104061a1432483251d89080e11f82030f5103460e7800d08fa0924004820501a20fcc1174205801a13e49bd41e9920e24242d7890c839f00341268dcb04a2073c31182d904e6081412241cf890a0034126825109f2188c1398450801b11f412682490012073c56893550baa2c9c0068dcb03460f4400489af15c623049418a24839f093400484c9039e12cc21141cf849a0c8417384c904a2002457e8603039e20640f441cf8d420024018823f0406))))) (q (q (q (ReplayFast.packedGroup 6 0x98c6c28ddb09be1e042a5894d00ea01943288449094e036c158816c80cb004c09380f90886235c06586750c3e098c327865300ca2144119825102e639c2093c18b01f2004c319862f024e09442d2418b80c2098c0c58e61086639c20c5c06104c6062c72f84391ce1098e07c80cb0cea187c07c80130ca218cc317864f0576098c75f8e6b04a21694015426384c6004a15dc64f0ca6140c07c80130ca218cc317864f1d7e1d942d282511cd50ac607c86330c5e0ff2093c0f9019619d431086510c9e1d9475b40f98026399c12b80f90026049c06586750c4a098e328864f1cce18cc223862f088a13ac0b6c02b1d6d049e0938a631d7e05b473380cb0ca218cc317864f0cea189413185a90055098e128801282db049c07c84b10026110c7598e8d1c1a19443278653099615cc64941278c9e12c432881271afa098c0b68d6884c719d41a341278cea0d1c0098e6704a203e425886330c5e193c22185a90816330a07cc12700c212c473380130196194432786530cea195412b86a71a2e0ac445884fd1ad235cc149825104c60d1c07c899c824f12c473380130196193c32986750caa03c412b80770d4e006c02682b104c612642af812684c719d406582b10ca2193c1a38d691ae635f47c5857305262a2a009c013019639fa009cd33002636143278ded028214da009c0130c9e194c6c282630a021e0475942638c9e194c32a844f03ba073a009c0cb0026098a0fcc4b11cd9062e3298651080219d40c5886280270aec0658e530852004c14686a11c81004e06582bb1d6e07e4124867507be1944327801312d907e60fc80cb04c907e612481f90576032c31b864f186e1c5c34289c909620eea15dceb70196394c2c58d330576184475d859f1d3210dc030844d01963964214803b1a8a104434b8ea92746129417d8d57013211d49fa42bb9a66162c15d842b0846032c72c86db0d3a3514214ce0d0492399a15dc6510ca6018421484371d323a3438d859f0802062c0298ebb08ea355c70682bb11bd10d62d7856e824f032c0938d4b1a820a346a3439f8ae23272119c233073d102e6bf85911ad9032e06584771a65032e20580cb0cea1aa421a845b10c510d632886530196100421e440b81960184327865308c63a8421a840a88c7194c06580610c9e10fc21b85031d3910f606580610c9e194c23185031d2210f475f447784b2399a22dc18b091110a621e8d328817140c75f40cb8c9e194c32a80cb0852096422d8477039e359c688813b028e102c6c485011942153a23bc0cb0852096422d84771a32127c0d988231a25127e065818c890b164408244778196116c23b8d67031a04dc0d98d9a88ef032c22d813b028206340d98d6088b7193c29b44298196193c2148e710c6618bc127917508b639842c885a90209116e3278653088a13cc73544298a6e378433a8d2702821622065ce670c9e032a20ec4b1167d102e32786530caa073c6b043bb94ba0c6474343b986ea145a123c6710cae0fac67082350afa19aa07fc55508b64d8474d83791bb20e6c3f680ff0bf617e409a824687534d8c174439787a6144c0a78cc2871f128c0b842278962089a187d0830a423dc210fc21f09550b961d683ab1e260542170c10505ca1d12159c5fd0565087e242858f0b1a46320ced3612612127c1bc831507320e6c6f892c901d2067412e4105820a2ecc1bc800915f60e641cd80e905c10416004895b0b3a0c3c57d8e0b09be0d3c17c8cc1071e32bc2a385410f3232fc3018a2d020a31d42f5821f21750e3e2ce80091c16256c27b8c7515f6046c197830f80120c5457d42f9869e02a2172c80905c90916128848c8337066c15c826b0d9a0912175c38f0921003e007857885d3003c17442e1801e14c2165c00f07710a7e00789ac8523003c4574289801e1d82136c00f26490976007870e848f003c37a4245801e0eea11bc00f0d7108be5f88960840303cc3b941fb89d24c820f1c0a505f1074608b8960830b12c4655418380462fe20a5c28f052644fa093c12705220a4c71941279bf60a3c6ff403d807a3572092c43d00c103ee4058120812b003c0cc80fb072e38dc35d934f27461b3c04a82e103a10386708812502960bfc07087b90551038617f8e0b01e2049c81887b70096092c222860301c233040b9d2110c2247120a5d2dd0c7e18e40928d9705fe052a093c1251c224b7431f86391c1640c41ca81eb23fa365c17f814b1fc2010c093414b835e193c353866d14d619dc38981890542097416b8eca824f47241458fe1024e1c5c100824b0551049e078917513ba0adc336870302ee29aa092d03105fe1072040c5b300c101f6345891280f715d40304067890e064a007c4b100ce003c0b9818480cf019c409800f0f0a01f403d8183038a1d62007c87f001e219c092812680ff046c638400f83f60614040807b00fe19c4337814b001e35240f18d54801f052c347866f0ce202aca0383630512003c06c846e83f7020403d807f030a052c9e28d491c7e4f04225854e830b002411b406780ce21fc70584fb024606140ee8d17010201fc11b86710cde052c2c985f103c75074117418580ce21fc70584fb0246078c3dd8173030a382c27d812309be1e4c43881fb105105ce0b9814a83f7193c3ce88bd053e36f43a441e380ce21fc70584f709f6048c03e807b0f6a) (ReplayFast.packedGroup 6 0x8a6115839683c708a40f1440b808211f217cc00905f102a600480a8863b0c74030411d8032047210cc56d0431100e2c88402879b0f3420542e383d201842de82e30215123e0fe905b08b50d168f5848e830f061c29b428f98ba042a0a5c28f02963f2c1468fd48297052c1a243d787ae0182010c021211d0dde64583768ab7136c27f44cb90ee506a147d13f1f7e0a3c8a344b18982085426544ab873612aa20ec523135210720b2c16500c90f9e4188064839307241f3439f89620e7a0ffc4b103fd06162588184872f12c41cb40938962024a117c4b1045d1266258849889fb12c427e44038962100a2aac4b112d514c62588bd2863312c418c452b8962448a290c4b10b89146625885c88a2f12c44674507896231ea282c4b1199113ce2588cb489df12c458044d1896230f2265c4b114ad13062588ae2897312c462444ab89622e6a24fc4b118d912262588c5a890312c450044778962283a231c4b11579116e2588aa888b312c457944498962299a21ec4b1150510c62588b50885b12c451743e989622d721e0c4b113950e362588a7086fb12c45124325896226ba186c4b113e50c2625889e4860f2a8433f42118962084461a8cbc82db12c40b642f7860e036a0a9c5df07d2054a175c99100c909de25c80648337179415d40e981d2066a130c0c70ce20baa0abcde900c904ae28c8064824f458403241139c16018433981dd00ce345c08940119a7e1254192400188620044184800105fe4f244b183291d720d3c25883710cb900060ee8a0500220bfc9e481dd1c2e345c09383ed0faa177458193b30d8201940de8000824f077417f93c90ede345c2e780e102ae036c16b82771825004675c834f186612c40ee875f05fe00442e7830d2792098404f8837037a1dbc093852d19ce036a093ceb9069e20dc2918e1700ca0df40938c9d252630f2093c065115204aa008c8371d72094412b875f03ba0bfc9e482f7069e00440ee8075190e4b5421581dd088a169c2588961197a330c18c8127086a3322093c127138e04d48654187838a045c0c34247805a368a0ead1fb23ea142c87641138a9e13dc2158113123e120400486630d522dfc25383c7048e070c48080b9071a10641e0842d03aa0de41a787ea885b06f40838b5e822710ac9f9802f02250f0655f8b07031909a6709825f078209a219dc4a908310c36153819280a7100402983a50bc60cea162c50500c109c62408060848f420c1388ee4847b13ec030801d02272dfc24040f98bc2158410e92a1047a091c59d882a80c7018c5db80f9058a2ec4004944d156103e63af8a3480c7002455882c517620c3403085bd00c621e451a4063861a018407c8baf058a2ec42de80091562044c5c88619100e0b7c1068063137e13bc48d40f9923610b4186806100122ac41628bb1087a04141ea80f9173910f60048ab102262e441628bb109a228d40b9868127990c360048ab102262e441628bb1085a0c343ba89d7020a18e4268834714690c365d78113172207a45ce8009156224ec48d4113885a044c5d782c517620c343ba84fb020a16bc96b863d27de1ccc1e88fa517390c3603082c5176216f41eb92b11769044e08982c517622ed42ab85eb273a019448d879908910b16216830d172200245588bb5087a26fc16283d30cae28d418a8fc7165e023c69e85f4858b03045db8bb50bd60b1408244498a0e2e72162ca4f00ca156c1a5867b04ce148ca22938f08aa2cbc1628518887b00245588f8112350c360048ab11236228c3cc8b9c84ab1a2c106830c8027004c12a44398026159221bc0131a71048600981208853004c40742cf80260b3a1c6c0130719106600984188817004c26043fd80261f2208ec013023909a6009826887db004c9a342a380260a8a1efc0130fcd0f660098d28852f004c14b43bb80261d4a1bbc0130e310d260098c88868f004c9474335802614aa194c01314e90bf6009898885f7004c66e42bb80264b2a158c0131ca90a9e009871284c7004c32641e9907207a20ffce9b289a0cd20f4c88903d207fc03284b1196a2fbc5b44233802620f20f4c01303d2222441e41e9911212c4a1485db03fe2cfc4b081e909be2b7a0f4c1e904664b8c4f942339af233da0ffc3ed1bd107f62588cc683d30d2467c41859602045c4f94127a0ee413483d9043182a422a070c0130ced01ae00981ff04d1019e009867703ba019a032c06b024e03840c2806100ca4d741a781050b6e483a093c0e112aa0614091935d05f204141e58ca881c3002457a818501c20a9c09340e180122bd40c2806b1c1613e4651895518de0ce4534834f01c101ae5d6800915ea25544ea806a819716dc030406b819601ac0c281e91032332c66680c126c633420f4c0cb00d607a466580c119a22e6466741e987aa0612065c06b0196030465140cb92aa1e646408b9918fd01aea268a6904c6004c0658329072a328c0fe85e3251e307c0f482fd0c820ddc1d1838b0466115496084591cba5114128806a83fb06141ca82b11dee07f41d142b1875232a2131c43114d108161ba82048467032c5b681e915f907ee0098c1e83a308542b1418b87b2018207fc0ff033905ce009881e82db074474d412798de1e644aa40f987b207ea065c00915ea279c7c0895480cb328c0608ca88027004c09380f90196193c32986750c42)) (q (ReplayFast.packedGroup 6 0xbfc076c16d02e60c8c325800101da053c1fa8e3482a3192431f85a509520dfa0a7c51f0df60192083c21d003a04f4325800102e603b406d80af08d2054c15440ed82da1edc71381fd0c9218fc3258001029e042c0a882a901da0eb4083851f08aa1084a22818482a3192c133836502a1087617f816c82a70d9428f414f8c92053c0a9829d19c1053e324877700020bfc28987c305a621741d6413d827a05b43db8504827b07f409e821d0216155c1a2413d83fa05b43db80010b3a08f4085813d0bc2032c3f4930307ee053c273413d8bc207f42f5861505be04f4155423d8b3a10d45fd416d86520024277800104b607f40b6823d1d8614da12dc25b08ed09b60b3806484b70ea41e0423d8c520c4c1a240ad815a05ba117c1ab02dd086687c92770a1649aa10bcee520fe10fc84142139dca420c13c9078827b099c09e42119ed2142c7b741f3a25e44ac28590d883cf268c085413d827a16720b6c16d08ed07562ac853683430174309851682ab09f45bc413d83fa0c641a540a58216027ca26812c813f00041c6403181b61e3c0d781e700c900ae150818e800307f400083710ce20fb4703850480030844000867107da00ac0b380310a0a07f42f5813d0216018c25a84b70c56113c1bc8ba3279a212c1a084ef03e6085c6f84031827a042c0188367062650cc0fe40318056059c33883ed027a042c13381fd0aae05cc0d0402b8ce20fb409e810b013e00ac1b5826703fa155c1a381a080570844000802b037a027c0798508805719c410880a50056000400f832b027a084c0aa859500620c7c0048cff03221a9c15d82a7054a0e441a8825a82ab00b40aa402b8ce20d1c1b88211000206340e0802b03aa0e6c5ce41d5842204f4000810b07b612aa015c211000206340ed8cff013e007c33883ed027a042c5ca80f30722113c31f86490ee20b5c0fe846f03aa0e0c20483bd0b5a00ac95841a18ba63aac0d040a599fe192c10880011729027e0c882110002007c052809f045e14b410c84bf05ed08661088001003e0294117809f043108be175806508fa165210cc211000205cc2968317045d08461198329043209b41b882110f82019a108c21902ce08f427181fd08aa1084a0094450b3a084431e86470b4509b611e81fd0432059c1b4864b0a3e084422a94450b3908f610c8167057608f41b583690542192c0c7851f071e019211ec21902ce08bc150835f0762063a117c1fd02ce0db4325863f0c92147c03284550842052c392944505ae16b42ce421986521414119813d021607f42f582191092122210cc1fd273a12e2108c4e30a3e0194210940109461b5c3164151911a147a0a5c95d06d5026e04d9206827b19c440d406782ce1472027c0670012013c74d84ee826b123c1be412d801213ba089c0e320b902a610c82bc80cf0d3c831804f826a013c00481cf069e019c06080a90f6e1cc4480944d08e5019e0278009026a073c9ae812d069e019c1c9879f01960c82077c0091be9027600481ce80cf00240278135074e073a027c1dd0a9e02740ee818d0002304c09a81b7009e37241d682e5069e096407792d5094e140c0a5844d00ce39ba027c1dd031a4ecc07081130a6e06cc0008c130422012409e8151026a140c024818d009e0e1427880c7094e39bc226404f80924bcc9e380b105ae013c12f421181c2044c29b8009000204d424c84130422042c247821502361a2c1f4415183ba06349d980e1022606cc0db80010ede304c0a883a112c608bc108804882270004609834f1c160e9c41981130d4e02c4737823c82974f14225877b0b2617c42e681fc813b304c0ee883706160ebc9e4876f0296027461892d88297304c00081dd031a20dc18593c902960f6405880c725e606dc3f8414b836e1b0209ac1350f7a00240a54135826a153a0d0c5eb093d04d66508134832f449c89882791e1904d60cb81a10d4e304c09a41a18f7a070c29b419789ea4b5409a41858b4616720a5c53703ba061209ac7bd0012061429b411d9fba4714149914e8213418c075d0b3026a445204dd20d0a1643ba01bc11d1486158432b83f907d60ffc1f983d322e60a8c13183d30cae3b2402e8ce1050209040198109021a4d740f29031046a0944126814b256a1aa46ea8bd709260e240cb83810136022c075803704da06841608d62870307940058699070239d44ca414b83ca15940a5898c854719cc410411d87a6290c1fc811d26ba149c2b086570546098a293c42107450a8e08e83eb07fe0174670864526ba195c1f583f3256a3b242fe86d50545047632b83f907d60ffc1f9805d0aba00cc08e810d0a4d04762b08657023a20820a5c09b04f2052a2b8cf5504f248b22b7c16b05f9071e3bf852f038d159676382790d0d158e11082be89db0d3c276455f8196041229dc27709b108fe281823f25b914860d88d42885709dc09543dd88560f72037c42b00dd01c621580708a3310ac290443b88561462207c42b081d10562158414884710ac211406188760182219c43300c110be217806089d313a4030443f887e0182297c5bd00c11426284853a89871424261446f8a1211ba28dc50925d9019628d80648a3b1474032451f8a3e01920b4c16900c911a623480648a5b14b403244bf8a5e01920b5c16b00c9059e0b3806488fb12fc03243978cde0192159cc0f0565) (q (ReplayFast.packedGroup 6 0x41a780010216382c26f804f0d1a02b405d810500e20f2c4ac40718002042c02780b700e2236408f86670c7608ac1f788eb016a2a1c49b404f81022514040807113b20004040804f18e2382c26f84168253084c8418ee513c2049483a412383961a1c21788c719e901c6040807103ba042c0918c710f32255a091c001029e01c470584df0252148c2928167023714a4032409f813e11740b383690c96147a056c081024631e4091895f0002042c08d80ac829f00048188123021604140a78799122624144af414f810231e44828b52819f1e440674071816e06341d782ff0002054c0b381b3074e053c0bb83951d9e2fc422e80291e92446485b80e500e23a2c299415387560ebc16693c6829f00041d583af059a02dc1d38233278e0632091c00120620304a2b87b7029e048c040810b11d625140828e2312b1053e49b812385f20002085c0010012240417c800100122bfc57e80bb020a17a41a78603242102ee9ae8000816f00040408e0b009e13fa03fc07f15ed02be38a86db266a1a740fb80b700d90206000834f010100de00080c1006d02060008e0b09f2042c05787bd010202ec69d881b191638446cb92b702b206bc9cf842b02de026a05dc0bb000103ae818800081030204075800126ba042c70584f9024623d4185862302a6117c046412380020be453740eb8002020470584f902164d744f0812323fe418c01881eb18b203aa091c16d11e10206000935d1c1602bc27c812301020be4831814f0abe483a0a7caff022e27c2040c14f28ae0004085814f07f2382c27c812312024d741e8808126622562040c16512ee02044bd41658a5e0d0a0a9c00126ba13b20a7c0af02160f4476c410b8002042c333413d8d524ad408c802f045d041e0e18029020d04d63238334815f00041a780ae8233086408c812d024a0844783412da49a142c87a41199ede049492840af800202bc96e810b8c7a136a083d25124ee04947b740af80020d3c0008e0b09f240c4419808d13c21392056cf8f1c1502463b4837305361a6408c8090813b02b476040298a4a255a00ad29f000300240008063002a13bc1d48504802b030400a40258d5210aa00ac12d021603fc0318001809e000400a8bef09e5005600a81f480030054004800104ee00a401281fd026a136c1e883f3021605a47244025800200a413b84db07c60f44057853b088e3ac40f4809d004a042c18881fd029e05940198e49041a0bfc15f40af801213bc29b8f810619027e049878e8053000413b9422802b07f400a809f0a0a00042f581a10cf6148c295842b024e05ac0148455261e042c5f18222802b02bc04f801503fa000425c85050bd60c3433d85230a560e3423d842a802b027c04e800900020054083828e802b027c00481530216005431d800109de14141c6821505c615ec1e8813c82a7000462e809c827b000426e815709be14ac2a04107800207a457b843d0a620854998857707a2189c26d81570c9614ac18340158012005405784ef03fe042a00ac09d0002158462e80150b020f4425c80af044e11fa00ac001027a08841188107013e15fc0fe85eb0342005209ec107013a000423c8ac507fe0fac76481fd0d6640ec4224107813e1412076c45d2419027e00080090616027c20e82950cf5027e0fe809f20b607d204fc7b70719027604e87b7071a027c626809c813f0024027809d0b3a07f408580010be619ec46d841d03e9027602781fd0b3a0274000852b0a4610ac22a9444813b0c6433d409381aa4b7a000c12d0002141c0a9830d023e04f2000c09d000207d404e8255013a03b40bb81fd0216024c307809f072a14dc456868b073e041c26840ed813e024c11481fc813b027c027809d03fa03b482d844881db03b404e416d819620d204ec0af03e9024e04f85050f6e054c04980af02da027422483e90d160854626810a813b05b40c2809c82db054c04980af0012116c04f85050f6e0df482d81fc813b002428281531d362bdc22c853706363ad4269839720260f640fc810a812700240e780930a0a054c28087811b160f62049c1530126027428087810aaa40d2049c09f0a0a1edc3ed800909de002404f85050f6e054c0e784fd0f024ea40494153809e027a052c37504062c5204fc09f0a0a07f45cc8062813f054c00480a508b2027c224816d040a0fa204fc0a500121164060810b013e0742052c009014a13ba0c2c11b0a6d054e0048463173a02960ea809f80c600240a980a5013e0fa422c820508920fa406081e6813f04b40a980a5013e17744fa818507b623040854185877210c204fc153030a027c060810b067214da04fc09f0d1610b20c2c3d1041a068c0858169842a0e320a9c169030a07141e8838d0012061c2778153061907160c280c102160f6c0b480090a6e073c0e280c102164ea419984df041212c20e2c4c1064a372c0e29410830f002457b8481087a514c9dc810b041a068a0c2c16900121124184818708b105a60b681f50012081427740a58ce2404c0524153823e072209ec7812751041e42586130c2e09bc2b9871108fd03b64568536815f00040474031a41e09e47a2402982da00a40b480c301ae161c32582ff070e035428f8031075900a608380c502da0bd413d82f100020aa4057801d070a214c06c8029009e03b2083c16d009e00240b6813d020e) (ReplayFast.packedGroup 6 0xcfc836803d038603d4021403d800600ec34a8d1d20060934824833f20da013c35e81b50fc2407a01dc04f008a000c12c8ee504a6410401d908300da00f4034821320ea2d1406b85fd00bb4d9c0e140458006420c02e824d2092096477280dd01ca40cc02280430136400a002c04f2106113483c8ee5000a412422b810321021274650908520061c9404dc33f20d900168419079000a039c0018249208200ec03686950dce01fc006858b0482108c208861120fa42141df809b20ae354c35981731379026e9878274801b000c124800d208101fe00182492082420c28c858b001b00343508915056a415a032c0c100ca41742b690831dca026c83c8213000a14642c5858d00fd001607380030e2a1b6c99a869d00da001401d885920820924824409b80023b94060800300ca417407390830cc6026c09286a920ea41f44f08ec907a6167c12486b3210a410482b86110ded026e060806520ba15b48418ee5088241d46af869b0da2146421d858b0c2201fe30190848073013c83f813319424da4819803921021544836853f079d019600090830006019432b807f0102096477281251d9241d2040c24d000501fe032800300eb000432b824d04a60f4c97e8ac500ee110420d86e280cb15b4841800300ca01bc772824d04a64124820803b03de01d403b929b210a163c057851880ef013c1ac4075800609348248253208207bc01d828b05e6086c36c86db0a32100c2c790790e7a4212037c2590005019600182590251018e000825704890186000824d04a6123202cc04f02e900560048015009e2404031811515c9012e0b3836a808b013c07a82b28087013c6a64039828e051481940158012005457b4031809e0de44b24015809e00541bc8062802b0054018401f8a9e04ac00f86a9245100c6027803115ca240401c9369155a03cc69181c300ee023400e92b50086420c83a842f20f1010e4d089008073240457289a120d900564808ae5006213a401c8015008632842a490bd223a04ec68b8f528087013c2a781c10736018a01fc003247a0964353804b239a3fa42059158803f48f42178279243a07ac7a940158002013c001890115ca00c427480390cc60e2c55680f30ce2007c00a854f19e61dc416b804307be0cc401f4043809e03cc4888427007f087c0824015809e0e2c0de8549105a005201cc0012472152c4a68a15002900c6000890109f64b5c31f80810a9625342a68015247242f409c906c802b013c1c580f30791000e000804f006219b405a801500ea000c2fe8c0f03ca2cd40b880650c96516c01c40038072000400180310cda02d40b3803e8073013c03f40038002000c018866d016a046a001c001009e445401c8015006219b405a8009000624043b9853923da06540db81bb21de42cc080876906a6056c022833f0d9645d418a824f238a09ac0bc832e8073013c00080310cda02d400180f323da0f3c3b4803921de059c62b4039809e000c07991ed20c6035c9b390b300b2124c00a817901d20cfc8e2824f22e90056000804f006219b405a801509f200240018901007208048f687690086418c1bc87ea808721340b3809f031900e600080310cda02d47a28003241a00fc175813120c642cc01c81a703a601ba01fc001009e000c018866d03ca0f0c88a40318062482c01f91ff0866483a01fc03f00860e747a24043807e00c4905806113c247da01fc0010cd600c6001800920c600fc6fa804323ee00c401f8003241e10bc09291ff1e8a1a9c753809b0b0602a204dc0011a621612021c031007e418c0f58f450072010a04bc48701c1010e0f58f4502ee000c2728887077a025c7ee8df70312010a04bc04f01be34b471e869705164e8c04b84750802346c060822d04c900c601f809b047e02ec2a78bdd23fe345c01840bb807e418c00180ee813713fc01fc00109ee00fc05a8156812b013c1e1403f800203ac04d91ff09ee418c0018031016a1a9c026808d03d634bc7ee80dd109a44548e2803f02fe4834093849b0366025485940b5800600a4076409b80021aa427b800317ba0894906404381361472001c0031e8a010c8599063028204cc88a40438f16000e0018043021101fe1c5868123d9010e000804f0012418c001911500863164336807f039a018a021c001008613e462c404380064454905814320c5000e00080f1000619b40998077011a42cc831801d23ee04e490584f7008647fc11f8424808710bc9074003809e03c40f285fd181e319c6418177166a06c40d790b321de48348f680030d4e418c09c920b03d611148fb91ff0766126c20786810e020d4c1ae4003800203c47ee8003006a010c020807723ee453c22384430496483c33591ff090a45d2001c04f1fba320c859805918ce06bc8f681b1241a17f40788c0f166a43bc0ca81e502ee02d48ba824b049e483c8a791c51636047405e840b0572000c176869f24224694307823707c2167c44086c4816b013c64190b318ce06bc19f91ec804b2f5c012402b809e09dc0b383e70a3e024c0a584a302e200aa03dc10b016a02ec027800109ee154c37f80f100f502ee05a80ba8217000405a83d50177013c57b946b066d02de0278062816b013c031837b00122bdc9848523107502b640c80008103000402784fb0eea14d437f4071968a1aa495a801d078e4acc09e812a809f)))) (q (q (ReplayFast.packedGroup 6 0x4ac03ac5250a85018600480bb15ee2d840a388ad036900f602081330096026c26f809f03820384030801b003a01cc03a83d108820d5402883830b4616a40bf81490bca4e840478297095a002401e84cd01160404514835b142d01d603080730082026c04f807480fb00240cf80ba80eb007400d81330012040c047846d064e098c0b884c30a3a062403e805480c3010407080090266012c04d809f292e06ac0c4814f02260184311808f00ea1134139842104be01f6106807d001202846f88ad480eb00241a4840880c31794025c0030082027c2b083d3009603b41f7879700ba040c0b5867301ce0184a4b80750356044a03ac0030f2e030403a8563194e077c0194061821a525a025c0c10082158404f81b70a92012c09c80711f69012e0018041013e06dc08a81650ce6018c03080c1035a0f4c004856109be162c0eb81db019e02c46f2816104861acc562806900960f4442781808163000c2ef806300c20f4c00480c10b160074058949702ce0554562817507a21acc0c0c18101161c742668a5883032de40d341558006177c03180090ac2027c10682490afe068c2d286a90bce05e41568155060905e6050817926c2024a0bcc009095e1a24267416582ca06040bc40cf800606dc04f8115019e0f4c143800903b6018c03081ad038219cc0dc81a304e208ec124884f008906e60018673019e0f4c143800900c601842b0809f067610a42d2816104762b1471c8045807a022c08d839b2902011201ec06d023a2f0c1cd803c836f000c1e980090ac20304020809f00ba040c0b58673011e10647da407d80fa24020dac39b0091069e049890105d225420cfcaf7033e1e64024419f95ee067c1d48a80833f0bbc3cc896e8217420c8638137033d02ee05d809b18e1025605b809502160cf20d0c6a91ade05ee08c851c82830de40a081a102f6024a021c1090085043e06b816e821b043c08682628347027c97e418f828a0b8203fc07b00fd033e11080ce8317027c2ae411f8202062c08f412d831e35ec154808e812304b4928404f809e02420d0c04f08c9061e02781c681f3013c130400181f200020c2c04f181d05fe027835682fb013c1d14179904200020bac48d000105b602784068017013c005416b89c200020b4c04f040d0596264800080bf0004027805e82c308d4000415b809e0f920acc04f0e69054e02784c6829f013c40a414b809e31da079c04f01e5051e0278160828b013c3404143809e05f20a0c04f0fd504f602788468277013c3bf4139809e240a098c04f253904a641580008243013c3f1411f809e1ca208ec04f0ed1046e0278698822b34f40004113809e319a085c04f18ad04260278aac8207013c2fe4101809e0dca07dc04f144103be4eb800081db1dd400040eb809e1a4a074c04f28b5039e027941a81cb290c00040df809e2e52068d3e1000102f635f8000817713ec00040b5a5ae0002057c6630001027e32b8000813713e40004093809e2e7203fc04f133501b6027838a80d3013c1c84065809e078202ec04f03c9015e02789248093013c48e4047809e2aea022c04f142100f602788e6807313dc000400f809e0b62006c5251959001684180010072000c0029079001a095c01e8443208211149a89075173e15cc259907e801b013c002907900723b940068217024a13fc83a8025116a2d1484080d70bfa0174014400d809e3b9402b800520f200e4007905d008a00344138493095217f40799085206641b430882ca801b0004022800f20ba3b9400290790006198c032844120ea357c34a869b0dce4cd4368800d008e4124124807f0ae64102023c00f20ba3b946af86972746001483c84a120fa00246c3823b0b1e097c84281b904720a2c6ad82a71f1500360029079001e41740048d870a32108c2b9860f0c2241040069085209212a40dc934b085208e482b827b0c0d0116000804f001e417477280e700ae001483c80031b0e162c32b841b0082110483a8d5f0d2a1a6c99a86d10a32108c2b986112082421412485972092048415b8e4b2696400c0f69057067e41b43929081034e398c83e89bd05aa05cc6a940418d5a0002002c00f20ba103402080050425010601c800f20ba000c1288257007a412482082b70b2226d437287090db6108c3078611210a1054249849b0c12024c84040398002000c01c82512106412401e87750082121483c4041800200e401e8775000609448248257208207bc84184a114f241f483a8573076a011c02086dd0d8e1a441ee821b08ea118414580488083000401c803d0eea000c128904904ae4104841800f0d9242140dc84a90e8e400c19f906d05b611c4546403d800609448248257208207bc007905d056e420c3538f8b02260a4c54990850076394442c858b1c9a41e201dc04105261b7499786910de6086c297938a807300040278ee5007213ec8418213024a41d41de88b5168a375484080f3210a19e4836403980760002007c0010006096400780390077085c35680d0807300040278003001e206412c8ee52106019427d8213024a1aa483a83bd168a100428780d9018e176c9ad400f8002013c001824d2092094c820803b0d2a4cd402281ef04b23b946c3803d26ce04c46509369032a00b4840906d001e0b0c01c849703ee198c03280fb20fa162c2b5403d8006093482482592006) (q (ReplayFast.packedGroup 6 0x10c353804d011a031406380f9086e372c3044053803e004c00480450a7a01b4354817d0856106406380d726ce05142ad808d038600a491d4049803e004c0048049094210940be8428809301b426d8049028a012a027c5712489012e914923d04f23d4a024c06d00de023400c80c5018e11c4304818e808b01140568146808b02b402280c1001202dc57b80ff195901166598e071961010604d801e807f00e42a9403d88ba44d43e8801c80631d9c005402f805e17cc0048afc805f02dc1bc83990bf2511c02d8dd9062a3a6c1bc839b033228b46258288803f136431e80b4803b1494620400380c6000a000c0010005006e0948002803309440014013815e000a007c257000500362268270800f0104003812100ba004c04f811501de012c006840116d60e940f581390a9201c40c58019063a3ed4007805115ad003e2008009001e014c60b40198006027c020800700ba045402580ef001a100409c854900e2048412680f50b4e16a403286090c8e159c0518884801f0024007817302b9003e141800f02820012009c1af00d1003e5e1847300090036001809f0082001c02e80ef02721524038818b022a04842c5803d04e2094412c82570d8603c42d3837f166a18243aa836f0ebe013c02440078006012c020809f0b16003408a80ef001e007c76f875f005e1a9c128825904ae4acc154801d05ce191c00386a9137a169a003c0030d4e0644959801b04b2095c1548363003209443af8edf0a92004c0ed81d7035a05dc26f812b0a3609ec61d8493007e12a4024803122ce01148c48ff1000e4752018c03102b210bc4fe4049808e010e90e842f245100fe001825704b2094435384df008600fc91f4047a30a3fb48ad800723a1010e021804582b209f41eb8c728087494c018c043008a056c4ed81a523a63fbc8c4803122bd0116004852f06f2024c47480468087054c297837900ad00be00f8041013e00340778549001e004c0eb81ad0096137c05c82710d5205ec0c4802f01a6058c0218045083e4aac45f8054808b027c07782710d5200bc0338edf022a00246798301048609ec16e825f0bce08340bc830501522de2021c0f306c20f7a017c06d0086009e90e8f53024a48f200fc0030082027c00680ef0a92003c0d680090096009c036801f02fa00bc138841909520364142817b01c20624021848b243a179436f813f149607640928f528087122c08e80a1028500be001801f001a009c00781d70082152404f80ef022a012c353825104b2095c959848b0036006400e82871bca191c095851b005e0242018c0e304b900be036811f0dbe2f0c525401f80060034013806d001e01042a4809f01de045402586a9031609c4064825104b2095c95985a70b5200742528647058e00bc08f801e805f01b400f91b922be474c146811a804f000c007800d03ae027c07780270d5209c407582510b4e16a41bf8134804f003c020800d0a92027c0778067004e00bc9598118804f000c00682bb0082027c0778549001e004c025818902c6122c2f28c51187617fc9ca8623027e093402a8e9280270214044801702f5003e006809f01de0454025800f00f210041a380ab00a60aba007c09f001a045402580ef0802004c00780968027004c04f800d022a03bc02583a500f201040f581d725de009c3598283059209a2013c003013e003408a804b01de10041d281d725de0f6402082b103d606b42a481c1004e093403b82cf10a9009e1d292ef0012100403c8c1707a2137c134823b0012009c0338044804f146c5bc81fb18e5004e04f800d022a012c077801308ce0642009c0e10322003e241817c801b009c020810309fe003402c803d00be136a006c0310082009c00984ff02060614004804b013e07ac59c88c327ea322c6b784d5017200340d8800f18d2350c28f816701c20d24064834d0bc900360208103004e004c27f84d527ea00c40bb812b00060104081818503d602e46b7804b19164fd44618b390266027c2c580430c123ed436b85a715ae0ddc126803500a20124014800d0f0614bc0854049817e01248639281248a3dcc84391e524ca069409b829e809300cc7fa91d90816499a019c2791edd00c6020802709fe040c42b81710062010427f8103007a017c2ad4013804e010411984ff0206027c0218171006600f40098156807b05b435381a104e1004e00484910916004c16340338082040c0138233006307ac6b78168805f4e0c08c4027804e00bc02180310bba0fb418186648063010408181710086009c017818509be070430480310882106c2a3800901ce02ec57b803316c2078c0c14033915a029402440318006137c04f85a30b4e191c2b3825108da113409583d10a8e2de405d402f805e0d1a013c027006200bc1ec403180060104119810302e200f40c284df013e0704098860900fa150c03084cb00623ed42d28441088a092412080a7006500c656b83f100e611342cd825f041a01d418a8009006101d6004832d00632bf40188e0715fd018629282ea807b000c0178009013e159c1a4841b09d500be0018103030a027c320817d26462d1c1e285a904a20a62013c0030206061404f80270c8a05f499183cd168d009e01e802f0032009c01680410206137c0e0804302e22fe4175807500c100f6020810309be070401e86470ace023c236817100c2) (ReplayFast.packedGroup 5 0x92009c00f013e008c00480bd0182003426d8c8b025e045400386250c3a01bc2ff82d10a724fd40e182250025002600480030a1a0082011c01f001a000c011817309b6176c0a685ee8047007c0018039065245ca00ec01f001e027c00481150039007e003818d001e027c08a80030076052c05e80e7003e001c00681630046054400c845d09b6064c02882fd083e00ca01dc007031a003426d800f013e02d405e800302c6008c32481b3022a007c22e80071ade16a400c8033838600a40094023801e027c001811501ce001c006867109b638ac17d400f800e00fc019806f004602540198041001e1a9c01e8427000e010c87e910f224e3ee400c803a8087001c898403ba20a0adc0f7803b0e6d00f60208033001a031c0d440238066001c001942901ce00f40268043013633b405a8323004618ec037810901e6003c00c827f041604b406a82a108a5010e01980071a2d00f600684d70136156a01cc00d09b500ce006804113de0104019800700061174009802903864da42a281b306d100ce01c842b094200cc04d8450806700e421584a1006500e600f80390136083a01ccbdd005500ce00f802b800e009a00fc003285200ac0474007801a000c01e801f0072001c136816701f5001e01e8003003e026c01c8033000e040c21385210026052c42b8029020a1e0c065830e807b003426c803900b900ce02080f1002306a4006c0030ce218f432580e5022a02d404d8011000e01741fe80e902be044c006401d900601fa008c01d002209dc31e811508ba02d404d84bd01ca192c0018671001a1aa41ef810f02f5007600882770c7a045422e80b5013603940a58106802318f405a809b0d4e064c00e863d016a026c01980190e7e035406b806f08e2182c13b811508ba000c338864b07be12ec021846b0022065432380e5001e161435382c522ce00f48ca91e1043e0a4200ec03301ae18f405a809b01ca09dc25d804308d6045400186710c960f7c3538009095a01ec09181490a22007401481170c09010e25d827701ca0b1c0df40338c7a02d404d86a703261abc32580df0005009e04a8196802749dc019925e800701b4022853d0006001c0a2810302e2010421380270026149409381ab022605a2013c7fb0a75004e027922d248a07ac21792208007000c29181450cfd000e001809b008a01b40a28c7c8007007c022853d000611744268277002602342ad4013803e004c00180450a7a11741cb8169001210a45bf4003803e004c03680030c86191c32584d50976051401380191bca0ff4021923c8007012402981450b16002400f801300da012c03786a7001e006400180470b4e))) (q (ReplayFast.packedGroup 4 0x136c007809f18ba000c338817308720fec05e801f0a1a002400380cd01b2031c03b82fd011a17bc01681970506004a002c00d0002136c007809f18ba000c338817307f602d405e850d00122d1406680c700ee338404683bb04d1000600780bd013e0034001867109b600045a283bd019a001476483ff19c20eea002c00f013e02d405e800d09b600045a280c7011a007c1de8025116a1aa40048115000e000c1a984c519161014097816f006a07cc00281c3030e03f401490fa8003003426d8009003e003c04f80bd022a162c00380030ce20d4c00d80830d4e14540288d6b0002065c14582a7048e3b9c56b80dd090604ec0c3813d025e03448638d8f0bce0664425930f24c2459c04381f1092a1bb200dc00d09b6007c007809f017a045400380030ce2006c40d8c8b11860084013401b803600c4011800f017a1acc0ba401b801a136c007809f000619c4035857f003500c600684db0046007c007809f017a04540038175006e02043b380190016065a011c0090336000a010c00f013e00340018671009a0bec007801906fd004e00f800f013e045405e81870061002601180090182003c04f80bd000e003400184db0652322c59c88c30026008431185ff0c020b4406d80f7009a00640594021801e02f400f80030c3602042d38911013a) (q (ReplayFast.packedGroup 3 0x1487e40198012003c0008c5d001a136c04f80030ce205cc21c80bd00161a9c037850d07f60bf4016808d018a0a0c0098007221d0016004800f0002317400684db013e000c3388173087202f400586a700de14341fd82fd005a02340628283002611d40038353000a1a8c3758099056a3eba002c0050012003c0008c5d001a136c04f80030ce205cc21c80bd00161a9c037850d07f60bf40168ce1011a03141418013000e006c9b381110ade0b1c2b480190b164ddc9978e51076d002e002800d0002136c007809f18ba000c33881730872002400f8115017a001c0cb813b003a061c005821522cd006e002800d0002) (ReplayFast.packedGroup 2 0x2dc000819d016e00bc9b04001802a003c05e800101ae0b44001801f001e027c08a80bd0055000e00080c3001e02f40084001801e02f40058017001e027c05e800d0002136c005808d018a1a9c0378c5d000619c40b9843907f61434004800705fa00b414180130032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35567 : (runProg 6 (evenMask 217) (s35567,get4 s35567 0) p35567).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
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
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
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
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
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
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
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
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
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
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h30 h40 h43 h46 h54 h58 h61 h63 h64 h74 h76 h84 h91 h94 h104 h107 h110 h116 h117 h127 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u27 Z3031 27) 57) 63)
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
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s35567 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4436 u43 43) u107 107),(R Z7044 u74 74),(R u1 Z4 1)⟩,⟨(R u65 Z849 65),Z5040,(R Z7750 u28 28),(R u65 Z849 65)⟩,⟨Z1759,(R (R Z5673 u43 43) u107 107),Z1759,Z1759⟩,⟨Z2858,Z6360,Z2858,Z2858⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4616 u43 43) u107 107),(R (R (R Z7164 u40 40) u74 74) u104 104),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1070,Z5295,(R Z7852 u116 116),Z1070⟩,⟨Z1956,Z5765,Z1956,Z1956⟩,⟨Z3317,Z6588,Z3317,Z3317⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4790 u43 43) u76 76) u107 107),Z7416,(R u1 Z398 1)⟩,⟨(R u84 Z1220 84),(R (R Z5388 u43 43) u107 107),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z5857 u117 117),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3644,Z6771,Z3644,Z3644⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R (R Z4899 u76 76) u117 117),Z7601,(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u63 (R u27 Z1566 27) 63),(R Z5582 u117 117),(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩,⟨(R Z2607 u116 116),(R Z6144 u74 74),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨(R Z4108 u117 117),(R Z6889 u74 74),(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4484,(R (R Z7066 u74 74) u116 116),(R u65 Z25 65)⟩,⟨(R u84 Z894 84),(R Z5204 u117 117),Z7773,(R u84 Z894 84)⟩,⟨(R Z1813 u107 107),Z5696,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R Z2928 u104 104) u128 128),Z6424,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨Z288,(R Z4660 u117 117),Z7203,Z288⟩,⟨Z1112,Z5334,Z1112,Z1112⟩,⟨(R u71 Z2016 71),(R (R Z5789 u43 43) u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3373,(R Z6646 u116 116),Z3373,Z3373⟩⟩,⟨⟨Z460,(R Z4833 u76 76),(R Z7459 u116 116),Z460⟩,⟨(R u121 Z1271 121),Z5409,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2347,Z5980,Z2347,Z2347⟩,⟨Z3854,(R Z6808 u28 28),Z3854,Z3854⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4943 u43 43) u107 107),(R Z7641 u116 116),(R u7 Z719 7)⟩,⟨Z1637,Z5610,Z1637,Z1637⟩,⟨Z2659,Z6184,Z2659,Z2659⟩,⟨Z4244,Z6920,Z4244,Z4244⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4548,(R (R (R Z7090 u40 40) u74 74) u104 104),(R u1 Z41 1)⟩,⟨(R u84 Z947 84),(R (R Z5249 u43 43) u107 107),(R Z7792 u116 116),(R u84 Z947 84)⟩,⟨Z1846,(R (R Z5718 u43 43) u107 107),Z1846,Z1846⟩,⟨(R u121 Z2958 121),(R (R Z6474 u40 40) u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4700,(R (R Z7267 u40 40) u104 104),(R u71 Z319 71)⟩,⟨(R u7 Z1145 7),Z5353,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2128 121),(R (R Z5808 u43 43) u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3441,(R Z6704 u116 116),Z3441,Z3441⟩⟩,⟨⟨Z557,(R (R Z4855 u76 76) u117 117),Z7508,Z557⟩,⟨(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R (R Z5523 u43 43) u107 107),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155)⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),Z6046,(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,⟨(R Z4011 u76 76),(R (R Z6834 u40 40) u104 104),(R Z4011 u76 76),(R Z4011 u76 76)⟩⟩,⟨⟨Z758,Z4984,(R (R Z7679 u40 40) u104 104),Z758⟩,⟨(R u65 Z1694 65),(R Z5628 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2683,Z6248,Z2683,Z2683⟩,⟨Z4286,Z6955,Z4286,Z4286⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4591 u43 43) u107 107),(R (R Z7131 u28 28) u74 74),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5272,(R (R (R Z7825 u40 40) u104 104) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1897,Z5740,Z1897,Z1897⟩,⟨(R (R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64) u188 188),(R Z6542 u28 28),(R (R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64) u188 188),(R (R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4748 u76 76),Z7320,(R u7 Z336 7)⟩,⟨Z1184,Z5370,Z1184,Z1184⟩,⟨Z2253,(R Z5832 u117 117),Z2253,Z2253⟩,⟨Z3503,(R Z6733 u74 74),Z3503,Z3503⟩⟩,⟨⟨Z629,(R (R (R Z4874 u43 43) u76 76) u107 107),(R (R Z7547 u40 40) u104 104),Z629⟩,⟨Z1485,(R (R Z5552 u43 43) u107 107),Z1485,Z1485⟩,⟨(R u121 Z2535 121),(R Z6102 u74 74),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z4060,Z6863,Z4060,Z4060⟩⟩,⟨⟨(R Z805 u76 76),(R Z5017 u117 117),(R (R (R Z7725 u40 40) u104 104) u116 116),(R Z805 u76 76)⟩,⟨Z1739,Z5650,Z1739,Z1739⟩,⟨(R u126 Z2816 126),(R Z6310 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z4390,(R (R Z6999 u28 28) u116 116),Z4390,Z4390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4452,(R (R Z7051 u74 74) u116 116),(R u1 Z10 1)⟩,⟨(R u65 Z856 65),Z5045,(R Z7755 u28 28),(R u65 Z856 65)⟩,⟨Z1763,(R (R Z5677 u43 43) u107 107),Z1763,Z1763⟩,⟨(R (R Z2875 u117 117) u127 127),Z6376,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4632,(R Z7171 u74 74),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1075 u117 117),Z5300,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R (R Z1971 u104 104) u110 110),Z5771,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨Z3321,Z6600,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z427 65),(R Z4794 u76 76),Z7425,(R u65 Z427 65)⟩,⟨(R u84 Z1225 84),(R Z5393 u117 117),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2295,(R Z5864 u117 117),Z2295,Z2295⟩,⟨Z3651,Z6776,Z3651,Z3651⟩⟩,⟨⟨Z680,Z4926,(R (R Z7607 u40 40) u104 104),Z680⟩,⟨(R Z1600 u91 91),Z5590,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R Z2612 u116 116),(R Z6154 u74 74),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z4192,(R Z6895 u74 74),Z4192,Z4192⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4519 u43 43) u107 107),(R (R Z7072 u28 28) u74 74),(R u65 Z29 65)⟩,⟨(R u84 Z902 84),Z5225,(R (R Z7777 u40 40) u104 104),(R u84 Z902 84)⟩,⟨(R Z1817 u107 107),(R Z5702 u117 117),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u57 Z2946 57),Z6440,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z292,Z4666,Z7229,Z292⟩,⟨(R Z1123 u94 94),Z5338,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2022 71),(R (R Z5793 u43 43) u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3382,(R (R Z6654 u40 40) u104 104),Z3382,Z3382⟩⟩,⟨⟨(R u27 Z499 27),(R Z4838 u76 76),(R Z7472 u116 116),(R u27 Z499 27)⟩,⟨Z1288,Z5509,Z1288,Z1288⟩,⟨(R u63 Z2411 63),(R Z5992 u28 28),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨(R Z3974 u76 76),(R (R Z6813 u40 40) u104 104),(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩,⟨⟨(R u7 Z725 7),Z4947,(R (R Z7650 u28 28) u116 116),(R u7 Z725 7)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5614,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R Z2663 u116 116),Z6200,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z4260,Z6925,Z4260,Z4260⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4561,(R (R (R Z7102 u40 40) u74 74) u104 104),(R u65 Z62 65)⟩,⟨(R u84 Z998 84),Z5256,(R Z7796 u116 116),(R u84 Z998 84)⟩,⟨(R (R Z1865 u104 104) u116 116),(R (R Z5723 u43 43) u107 107),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u121 Z2962 121),Z6492,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4715 u117 117),Z7291,(R u71 Z324 71)⟩,⟨(R u71 Z1158 71),Z5357,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2145,(R (R Z5814 u43 43) u107 107),Z2145,Z2145⟩,⟨Z3447,Z6715,Z3447,Z3447⟩⟩,⟨⟨Z599,(R Z4861 u76 76),Z7518,Z599⟩,⟨(R u84 Z1431 84),Z5530,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2487,Z6056,Z2487,Z2487⟩,⟨(R Z4019 u76 76),(R Z6845 u28 28),(R Z4019 u76 76),(R Z4019 u76 76)⟩⟩,⟨⟨Z774,Z4988,(R (R Z7695 u28 28) u116 116),Z774⟩,⟨(R u65 Z1701 65),Z5633,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2692 u20 20),Z6264,(R Z2692 u20 20),(R Z2692 u20 20)⟩,⟨Z4296,Z6973,Z4296,Z4296⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4596 u43 43) u107 107),(R Z7137 u74 74),(R Z162 u20 20)⟩,⟨Z1025,(R (R Z5277 u43 43) u107 107),(R (R Z7834 u40 40) u104 104),Z1025⟩,⟨Z1908,Z5745,Z1908,Z1908⟩,⟨(R Z3120 u128 128),(R (R (R Z6552 u28 28) u40 40) u104 104),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4774 u76 76),(R (R Z7338 u40 40) u104 104),(R u7 Z342 7)⟩,⟨Z1202,Z5375,Z1202,Z1202⟩,⟨Z2257,(R Z5839 u117 117),Z2257,Z2257⟩,⟨Z3519,(R Z6745 u74 74),Z3519,Z3519⟩⟩,⟨⟨Z641,(R Z4883 u76 76),(R Z7564 u116 116),Z641⟩,⟨(R Z1496 u94 94),(R (R Z5557 u43 43) u107 107),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u121 Z2548 121),(R Z6114 u74 74),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z4080,(R (R Z6869 u40 40) u104 104),Z4080,Z4080⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z5022 u43 43) u107 107),(R Z7734 u28 28),(R Z809 u76 76)⟩,⟨Z1744,(R Z5659 u117 117),Z1744,Z1744⟩,⟨Z2826,Z6324,Z2826,Z2826⟩,⟨Z4404,(R (R Z7004 u40 40) u104 104),Z4404,Z4404⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4462,(R Z7056 u74 74),(R u1 Z17 1)⟩,⟨Z873,Z5195,(R (R (R Z7762 u28 28) u40 40) u104 104),Z873⟩,⟨Z1788,Z5685,Z1788,Z1788⟩,⟨Z2885,Z6392,Z2885,Z2885⟩⟩,⟨⟨Z265,Z4641,Z7179,Z265⟩,⟨Z1082,Z5305,Z1082,Z1082⟩,⟨(R (R Z1976 u104 104) u110 110),Z5776,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨Z3325,Z6614,Z3325,Z3325⟩⟩,⟨⟨(R Z436 u74 74),(R Z4813 u76 76),(R Z7442 u116 116),(R Z436 u74 74)⟩,⟨Z1232,Z5398,Z1232,Z1232⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z5958 u74 74),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3670,Z6790,Z3670,Z3670⟩⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),Z4931,Z7622,(R (R (R Z703 u74 74) u94 94) u110 110)⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R Z5599 u43 43) u107 107),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2623,(R (R Z6162 u74 74) u116 116),Z2623,Z2623⟩,⟨Z4215,Z6901,Z4215,Z4215⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4531,(R Z7076 u74 74),(R u65 Z33 65)⟩,⟨(R u84 Z906 84),Z5235,Z7781,(R u84 Z906 84)⟩,⟨Z1822,Z5709,Z1822,Z1822⟩,⟨(R u121 Z2950 121),Z6448,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z296,(R Z4680 u117 117),(R Z7251 u28 28),Z296⟩,⟨(R Z1128 u94 94),(R (R Z5343 u43 43) u107 107),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 Z2091 57),(R (R (R Z5798 u43 43) u107 107) u117 117),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3388,Z6672,Z3388,Z3388⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R Z4844 u76 76),(R (R (R Z7481 u40 40) u104 104) u116 116),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5513,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R (R Z2448 u107 107) u127 127),Z6008,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨(R Z3986 u76 76),Z6821,(R Z3986 u76 76),(R Z3986 u76 76)⟩⟩,⟨⟨(R u71 Z740 71),Z4966,(R (R Z7655 u40 40) u104 104),(R u71 Z740 71)⟩,⟨Z1659,(R (R Z5619 u43 43) u107 107),Z1659,Z1659⟩,⟨Z2668,(R (R Z6214 u40 40) u104 104),Z2668,Z2668⟩,⟨Z4272,Z6937,Z4272,Z4272⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4566,(R (R Z7108 u28 28) u74 74),(R u65 Z68 65)⟩,⟨(R u84 Z1004 84),Z5262,(R (R Z7809 u40 40) u104 104),(R u84 Z1004 84)⟩,⟨(R (R Z1869 u104 104) u116 116),Z5729,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6512,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4734 u76 76),Z7298,(R u71 Z328 71)⟩,⟨(R u71 Z1167 71),Z5361,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z5820,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3472,Z6720,Z3472,Z3472⟩⟩,⟨⟨Z615,(R Z4865 u76 76),(R (R Z7529 u28 28) u116 116),Z615⟩,⟨(R (R Z1443 u76 76) u91 91),Z5540,(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨(R (R Z2505 u104 104) u128 128),Z6068,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨(R Z4028 u76 76),Z6850,(R Z4028 u76 76),(R Z4028 u76 76)⟩⟩,⟨⟨Z779,Z5000,(R Z7703 u116 116),Z779⟩,⟨Z1712,(R Z5639 u117 117),Z1712,Z1712⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R Z6276 u40 40) u104 104),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨Z4308,(R Z6980 u116 116),Z4308,Z4308⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4602 u43 43) u107 107),(R (R Z7143 u74 74) u116 116),(R Z166 u20 20)⟩,⟨Z1041,(R (R Z5283 u43 43) u107 107),(R (R Z7843 u40 40) u104 104),Z1041⟩,⟨(R Z1922 u117 117),(R (R Z5754 u43 43) u107 107),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z6562 u28 28) u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4779 u76 76),(R Z7358 u28 28),(R u71 Z365 71)⟩,⟨(R Z1207 u20 20),Z5379,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2261,Z5844,Z2261,Z2261⟩,⟨Z3546,Z6757,Z3546,Z3546⟩⟩,⟨⟨Z649,(R Z4887 u76 76),(R Z7588 u28 28),Z649⟩,⟨Z1553,Z5572,Z1553,Z1553⟩,⟨Z2564,(R Z6124 u74 74),Z2564,Z2564⟩,⟨(R (R Z4088 u43 43) u107 107),(R (R (R Z6876 u40 40) u104 104) u116 116),(R (R Z4088 u43 43) u107 107),(R (R Z4088 u43 43) u107 107)⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5026 u43 43) u107 107),(R (R Z7739 u28 28) u116 116),(R u1 Z817 1)⟩,⟨Z1751,Z5664,Z1751,Z1751⟩,⟨(R u63 Z2833 63),Z6340,(R u63 Z2833 63),(R u63 Z2833 63)⟩,⟨Z4412,(R Z7014 u116 116),Z4412,Z4412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4474,(R Z7060 u74 74),(R u65 Z21 65)⟩,⟨(R Z885 u20 20),Z5200,(R (R Z7768 u28 28) u116 116),(R Z885 u20 20)⟩,⟨Z1792,Z5691,Z1792,Z1792⟩,⟨(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),Z6408,(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z270,Z4652,Z7196,Z270⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5327,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1993 7),Z5781,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3353,(R (R Z6634 u40 40) u104 104),Z3353,Z3353⟩⟩,⟨⟨Z453,(R Z4828 u76 76),(R Z7450 u28 28),Z453⟩,⟨(R u57 Z1245 57),Z5403,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2342 u110 110),Z5970,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3799,Z6799,Z3799,Z3799⟩⟩,⟨⟨(R u7 Z710 7),Z4938,(R Z7633 u28 28),(R u7 Z710 7)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5603,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2652,Z6172,Z2652,Z2652⟩,⟨Z4233,(R (R Z6912 u40 40) u104 104),Z4233,Z4233⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4540 u117 117),(R (R Z7080 u74 74) u116 116),(R u1 Z37 1)⟩,⟨Z915,Z5240,(R (R Z7787 u40 40) u104 104),Z915⟩,⟨Z1832,(R Z5713 u117 117),Z1832,Z1832⟩,⟨(R u121 Z2954 121),Z6460,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4687,(R (R Z7255 u28 28) u116 116),(R u7 Z306 7)⟩,⟨(R u7 Z1137 7),Z5347,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2115 121),(R (R (R Z5803 u43 43) u107 107) u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3422,(R (R (R Z6684 u40 40) u104 104) u116 116),Z3422,Z3422⟩⟩,⟨⟨Z550,(R Z4851 u76 76),Z7492,Z550⟩,⟨(R (R Z1337 u74 74) u94 94),(R Z5517 u117 117),(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6020,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨(R Z4002 u76 76),Z6826,(R Z4002 u76 76),(R Z4002 u76 76)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4975 u117 117),(R (R Z7662 u40 40) u104 104),(R u71 Z748 71)⟩,⟨(R u1 Z1677 1),(R (R Z5623 u43 43) u107 107),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2674,Z6232,Z2674,Z2674⟩,⟨(R (R Z4278 u43 43) u107 107),(R (R Z6941 u40 40) u104 104),(R (R Z4278 u43 43) u107 107),(R (R Z4278 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4582,(R (R Z7118 u28 28) u74 74),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1013 84),(R (R Z5268 u43 43) u107 107),(R Z7821 u116 116),(R u84 Z1013 84)⟩,⟨Z1885,Z5735,Z1885,Z1885⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),(R Z6528 u116 116),(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4742 u43 43) u76 76) u107 107),(R (R Z7302 u40 40) u104 104),(R u71 Z332 71)⟩,⟨(R u71 Z1174 71),Z5366,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2185 u74 74) u110 110),Z5825,(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨Z3496,(R (R Z6726 u40 40) u104 104),Z3496,Z3496⟩⟩,⟨⟨Z623,(R (R (R Z4870 u43 43) u76 76) u107 107),(R (R Z7534 u40 40) u104 104),Z623⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5547 u117 117),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u57 Z2515 57),(R (R Z6084 u40 40) u104 104),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨(R Z4043 u76 76),Z6855,(R Z4043 u76 76),(R Z4043 u76 76)⟩⟩,⟨⟨Z798,(R (R Z5012 u43 43) u107 107),Z7715,Z798⟩,⟨Z1726,Z5644,Z1726,Z1726⟩,⟨(R u126 Z2809 126),Z6296,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z4376,(R Z6990 u116 116),Z4376,Z4376⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4610 u43 43) u107 107),(R (R (R Z7153 u40 40) u74 74) u104 104),Z194⟩,⟨Z1049,Z5289,(R (R (R Z7848 u40 40) u104 104) u116 116),Z1049⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R Z5758 u43 43) u107 107),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u63 Z3231 63),Z6576,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z387,(R Z4786 u76 76),(R (R (R Z7390 u40 40) u104 104) u116 116),Z387⟩,⟨(R u84 Z1213 84),(R (R Z5384 u43 43) u107 107),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2282,Z5850,Z2282,Z2282⟩,⟨Z3613,Z6761,Z3613,Z3613⟩⟩,⟨⟨Z653,(R Z4892 u76 76),(R (R Z7595 u28 28) u116 116),Z653⟩,⟨(R u63 (R u27 Z1560 27) 63),(R Z5577 u117 117),(R u63 (R u27 Z1560 27) 63),(R u63 (R u27 Z1560 27) 63)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z6134 u74 74),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨Z4098,(R Z6884 u74 74),Z4098,Z4098⟩⟩,⟨⟨(R u65 Z840 65),Z5036,(R Z7744 u28 28),(R u65 Z840 65)⟩,⟨Z1755,(R Z5668 u117 117),Z1755,Z1755⟩,⟨(R u63 Z2842 63),Z6352,(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨Z4428,(R Z7037 u74 74),Z4428,Z4428⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4437,(R (R (R Z7048 u40 40) u74 74) u104 104),(R u1 Z5 1)⟩,⟨(R u65 Z851 65),Z5042,(R (R Z7752 u28 28) u116 116),(R u65 Z851 65)⟩,⟨Z1760,(R (R Z5674 u43 43) u107 107),Z1760,Z1760⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z6364 u28 28),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4622,(R (R (R (R Z7165 u40 40) u74 74) u104 104) u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1072 u117 117),Z5296,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1957,Z5766,Z1957,Z1957⟩,⟨Z3318,Z6592,Z3318,Z3318⟩⟩,⟨⟨(R u1 Z404 1),(R Z4791 u76 76),Z7417,(R u1 Z404 1)⟩,⟨(R u84 Z1221 84),Z5390,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z5858 u117 117),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3645,Z6772,Z3645,Z3645⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z4901 u76 76),Z7602,(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u63 (R u27 Z1571 27) 63),Z5584,(R u63 (R u27 Z1571 27) 63),(R u63 (R u27 Z1571 27) 63)⟩,⟨(R Z2608 u116 116),(R Z6148 u74 74),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z4112,(R (R Z6891 u28 28) u74 74),Z4112,Z4112⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4494,(R Z7067 u74 74),(R u65 Z26 65)⟩,⟨Z897,Z5205,(R Z7774 u116 116),Z897⟩,⟨Z1814,(R Z5698 u117 117),Z1814,Z1814⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z6428,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z289,Z4663,Z7204,Z289⟩,⟨Z1114,Z5335,Z1114,Z1114⟩,⟨(R u71 Z2018 71),(R (R Z5790 u43 43) u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3375,(R Z6648 u116 116),Z3375,Z3375⟩⟩,⟨⟨Z462,(R (R Z4834 u76 76) u117 117),(R (R Z7463 u40 40) u104 104),Z462⟩,⟨(R u121 Z1279 121),Z5410,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2401,Z5984,Z2401,Z2401⟩,⟨Z3866,Z6809,Z3866,Z3866⟩⟩,⟨⟨(R u7 Z720 7),Z4944,(R Z7643 u28 28),(R u7 Z720 7)⟩,⟨Z1638,Z5611,Z1638,Z1638⟩,⟨(R Z2660 u116 116),Z6188,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z4245,Z6921,Z4245,Z4245⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4554 u43 43) u107 107),(R (R Z7093 u74 74) u116 116),(R u1 Z42 1)⟩,⟨(R u84 Z950 84),Z5251,Z7793,(R u84 Z950 84)⟩,⟨Z1848,(R (R Z5719 u43 43) u107 107),Z1848,Z1848⟩,⟨(R u121 Z2959 121),(R (R Z6476 u40 40) u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4704,(R (R Z7273 u40 40) u104 104),(R u71 Z320 71)⟩,⟨(R u7 Z1146 7),(R (R Z5354 u43 43) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2131 u107 107),(R (R Z5809 u43 43) u107 107),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3443,Z6708,Z3443,Z3443⟩⟩,⟨⟨Z559,(R Z4857 u76 76),(R Z7510 u116 116),Z559⟩,⟨(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z5525,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z6048,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨(R Z4012 u76 76),(R Z6839 u28 28),(R Z4012 u76 76),(R Z4012 u76 76)⟩⟩,⟨⟨Z764,Z4985,(R Z7688 u28 28),Z764⟩,⟨(R u65 Z1695 65),Z5629,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2689 u20 20),Z6252,(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z4288,(R Z6957 u116 116),Z4288,Z4288⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4592 u43 43) u107 107),(R (R (R (R Z7132 u28 28) u40 40) u74 74) u104 104),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5273 u117 117),(R (R Z7826 u40 40) u104 104),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1898,Z5741,Z1898,Z1898⟩,⟨Z3107,(R Z6544 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R u7 Z337 7),(R Z4749 u76 76),Z7323,(R u7 Z337 7)⟩,⟨Z1196,Z5371,Z1196,Z1196⟩,⟨Z2254,(R Z5833 u117 117),Z2254,Z2254⟩,⟨Z3505,(R (R Z6738 u28 28) u74 74),Z3505,Z3505⟩⟩,⟨⟨Z631,(R Z4877 u76 76),Z7549,Z631⟩,⟨Z1487,(R (R Z5553 u43 43) u107 107),Z1487,Z1487⟩,⟨(R u121 Z2541 121),(R Z6104 u74 74),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z4068,(R (R Z6864 u40 40) u104 104),Z4068,Z4068⟩⟩,⟨⟨(R Z806 u76 76),Z5018,(R (R Z7726 u40 40) u104 104),(R Z806 u76 76)⟩,⟨Z1740,Z5653,Z1740,Z1740⟩,⟨(R u126 Z2818 126),(R Z6312 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z4392,Z7001,Z4392,Z4392⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4453 u117 117),(R Z7053 u74 74),(R u1 Z11 1)⟩,⟨Z859,Z5048,(R (R (R Z7759 u28 28) u40 40) u104 104),Z859⟩,⟨Z1764,(R (R Z5678 u43 43) u107 107),Z1764,Z1764⟩,⟨(R Z2876 u127 127),Z6380,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z247,(R Z4636 u117 117),(R (R Z7172 u74 74) u116 116),Z247⟩,⟨Z1076,Z5301,Z1076,Z1076⟩,⟨(R (R Z1972 u104 104) u110 110),Z5772,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨Z3322,Z6608,Z3322,Z3322⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4795 u76 76) u117 117),Z7428,(R u65 Z428 65)⟩,⟨(R u84 Z1226 84),Z5394,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2310,Z5866,Z2310,Z2310⟩,⟨Z3663,(R Z6783 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R (R Z700 u74 74) u110 110),Z4927,Z7612,(R (R Z700 u74 74) u110 110)⟩,⟨(R (R Z1601 u91 91) u127 127),Z5591,(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2613,(R Z6156 u74 74),Z2613,Z2613⟩,⟨Z4200,(R (R (R Z6896 u40 40) u74 74) u104 104),Z4200,Z4200⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4524,(R Z7073 u74 74),(R u65 Z30 65)⟩,⟨(R u84 Z903 84),(R (R Z5226 u43 43) u107 107),Z7778,(R u84 Z903 84)⟩,⟨Z1818,(R Z5703 u117 117),Z1818,Z1818⟩,⟨(R u57 Z2947 57),(R Z6442 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z293,Z4667,Z7232,Z293⟩,⟨(R Z1124 u94 94),Z5340,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2023 71),(R (R Z5794 u43 43) u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3384,(R (R Z6656 u40 40) u104 104),Z3384,Z3384⟩⟩,⟨⟨(R Z515 u43 43),(R Z4839 u76 76),(R (R Z7474 u40 40) u104 104),(R Z515 u43 43)⟩,⟨Z1296,Z5510,Z1296,Z1296⟩,⟨(R u63 Z2415 63),Z5994,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨(R Z3975 u76 76),Z6817,(R Z3975 u76 76),(R Z3975 u76 76)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4948 u117 117),Z7652,(R u71 Z733 71)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5615,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R Z2664 u116 116),Z6204,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z4264,Z6926,Z4264,Z4264⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4562,(R Z7103 u74 74),(R u65 Z64 65)⟩,⟨(R u84 Z999 84),(R (R Z5259 u43 43) u107 107),(R (R Z7798 u40 40) u104 104),(R u84 Z999 84)⟩,⟨(R Z1866 u104 104),Z5725,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u121 Z2963 121),(R Z6496 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4716 u117 117),(R Z7292 u116 116),(R u71 Z325 71)⟩,⟨(R u71 Z1161 71),Z5358,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2151,Z5817,Z2151,Z2151⟩,⟨Z3469,Z6716,Z3469,Z3469⟩⟩,⟨⟨Z605,(R Z4862 u76 76),Z7519,Z605⟩,⟨Z1433,Z5532,Z1433,Z1433⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),Z6058,(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨(R Z4020 u76 76),(R (R Z6846 u28 28) u116 116),(R Z4020 u76 76),(R Z4020 u76 76)⟩⟩,⟨⟨Z775,Z4989,Z7698,Z775⟩,⟨(R u65 Z1703 65),(R Z5634 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2731,Z6268,Z2731,Z2731⟩,⟨(R Z4300 u117 117),Z6975,(R Z4300 u117 117),(R Z4300 u117 117)⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4598 u43 43) u107 107),(R Z7138 u74 74),Z163⟩,⟨Z1027,(R (R Z5278 u43 43) u107 107),(R (R (R Z7835 u40 40) u104 104) u116 116),Z1027⟩,⟨Z1919,(R Z5748 u117 117),Z1919,Z1919⟩,⟨(R Z3121 u116 116),(R Z6554 u28 28),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4775 u43 43) u76 76) u107 107),(R Z7351 u116 116),(R u71 Z361 71)⟩,⟨(R Z1203 u20 20),Z5376,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2258,Z5840,Z2258,Z2258⟩,⟨Z3521,Z6749,Z3521,Z3521⟩⟩,⟨⟨Z644,(R Z4884 u76 76),Z7571,Z644⟩,⟨(R Z1497 u94 94),Z5561,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2556 u117 117),(R Z6116 u74 74),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z4082,Z6871,Z4082,Z4082⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z5023 u43 43) u107 107),(R Z7735 u28 28),(R Z810 u76 76)⟩,⟨Z1746,Z5660,Z1746,Z1746⟩,⟨(R u63 Z2827 63),Z6328,(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨(R Z4405 u117 117),Z7005,(R Z4405 u117 117),(R Z4405 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4463,(R Z7057 u74 74),(R u1 Z18 1)⟩,⟨Z881,Z5196,(R Z7763 u28 28),Z881⟩,⟨(R Z1789 u43 43),Z5688,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R Z6396 u116 116),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z267,Z4642,(R Z7192 u28 28),Z267⟩,⟨Z1088,(R Z5307 u117 117),Z1088,Z1088⟩,⟨Z1977,Z5777,Z1977,Z1977⟩,⟨Z3326,Z6616,Z3326,Z3326⟩⟩,⟨⟨Z446,(R (R (R Z4817 u43 43) u76 76) u107 107),(R Z7444 u28 28),Z446⟩,⟨Z1235,(R Z5399 u117 117),Z1235,Z1235⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z5962,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3756,Z6794,Z3756,Z3756⟩⟩,⟨⟨(R (R (R Z704 u74 74) u94 94) u110 110),(R Z4933 u117 117),(R (R Z7624 u40 40) u104 104),(R (R (R Z704 u74 74) u94 94) u110 110)⟩,⟨(R (R Z1605 u91 91) u127 127),Z5600,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2626,(R (R Z6164 u74 74) u116 116),Z2626,Z2626⟩,⟨(R (R Z4219 u43 43) u107 107),Z6903,(R (R Z4219 u43 43) u107 107),(R (R Z4219 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4532,(R (R (R Z7077 u40 40) u74 74) u104 104),(R u65 Z34 65)⟩,⟨Z908,Z5237,(R (R Z7782 u40 40) u104 104),Z908⟩,⟨Z1826,Z5710,Z1826,Z1826⟩,⟨(R u121 Z2951 121),Z6450,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z297,Z4682,(R (R (R Z7252 u28 28) u40 40) u104 104),Z297⟩,⟨Z1129,Z5344,Z1129,Z1129⟩,⟨(R u57 Z2093 57),(R (R Z5799 u43 43) u107 107),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3390,(R (R Z6674 u40 40) u104 104),Z3390,Z3390⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R Z4847 u76 76),(R (R Z7482 u40 40) u104 104),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5514,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2449 u107 107),(R (R Z6010 u40 40) u104 104),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨(R Z3988 u76 76),Z6822,(R Z3988 u76 76),(R Z3988 u76 76)⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4970 u43 43) u107 107),Z7656,(R u71 Z742 71)⟩,⟨(R u1 Z1663 1),(R (R Z5620 u43 43) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2669,(R (R Z6216 u40 40) u104 104),Z2669,Z2669⟩,⟨Z4274,Z6938,Z4274,Z4274⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4567,(R Z7109 u74 74),(R u65 Z71 65)⟩,⟨(R u84 Z1007 84),Z5263,(R (R (R Z7810 u40 40) u104 104) u116 116),(R u84 Z1007 84)⟩,⟨(R (R Z1870 u104 104) u116 116),Z5730,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z6514 u40 40) u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4735 u76 76),Z7299,(R u71 Z329 71)⟩,⟨(R u71 Z1169 71),Z5363,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z5821,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3488,Z6722,Z3488,Z3488⟩⟩,⟨⟨Z618,(R Z4866 u76 76),Z7531,Z618⟩,⟨Z1447,(R (R Z5542 u43 43) u107 107),Z1447,Z1447⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),Z6076,(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,⟨(R (R Z4036 u76 76) u117 117),(R (R Z6851 u40 40) u104 104),(R (R Z4036 u76 76) u117 117),(R (R Z4036 u76 76) u117 117)⟩⟩,⟨⟨Z780,Z5006,(R (R Z7707 u40 40) u104 104),Z780⟩,⟨Z1718,Z5640,Z1718,Z1718⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z6284,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨Z4371,Z6983,Z4371,Z4371⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4603 u43 43) u107 107),(R Z7144 u74 74),(R u84 Z183 84)⟩,⟨Z1044,Z5285,(R (R (R Z7844 u40 40) u104 104) u116 116),Z1044⟩,⟨(R Z1923 u117 117),(R (R Z5755 u43 43) u107 107),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 Z3197 126),(R (R Z6564 u28 28) u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4780 u76 76) u117 117),Z7363,(R u71 Z366 71)⟩,⟨(R u84 Z1209 84),Z5380,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2262,Z5845,Z2262,Z2262⟩,⟨Z3547,Z6758,Z3547,Z3547⟩⟩,⟨⟨Z650,(R Z4889 u76 76),(R Z7591 u28 28),Z650⟩,⟨(R u27 Z1554 27),(R Z5573 u117 117),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2576,(R Z6126 u74 74),Z2576,Z2576⟩,⟨Z4092,(R Z6881 u116 116),Z4092,Z4092⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5027 u43 43) u107 107),(R Z7740 u28 28),(R u1 Z823 1)⟩,⟨Z1752,Z5665,Z1752,Z1752⟩,⟨(R u63 Z2836 63),(R Z6342 u116 116),(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z4415,(R (R Z7017 u40 40) u104 104),Z4415,Z4415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4476,(R Z7061 u74 74),(R u65 Z22 65)⟩,⟨(R Z887 u20 20),Z5201,Z7769,(R Z887 u20 20)⟩,⟨Z1794,Z5693,Z1794,Z1794⟩,⟨Z2908,(R Z6412 u28 28),Z2908,Z2908⟩⟩,⟨⟨Z271,Z4654,(R (R Z7197 u40 40) u104 104),Z271⟩,⟨Z1103,Z5328,Z1103,Z1103⟩,⟨(R u7 Z1995 7),(R Z5783 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3357,(R (R Z6636 u40 40) u104 104),Z3357,Z3357⟩⟩,⟨⟨Z456,(R (R (R Z4829 u43 43) u76 76) u107 107),(R (R Z7451 u28 28) u116 116),Z456⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z5404 u117 117),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R Z2344 u110 110),Z5972,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3800,Z6800,Z3800,Z3800⟩⟩,⟨⟨(R u7 Z713 7),Z4939,Z7634,(R u7 Z713 7)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5606,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2655,Z6174,Z2655,Z2655⟩,⟨Z4236,Z6917,Z4236,Z4236⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4543,(R Z7081 u74 74),(R u1 Z38 1)⟩,⟨Z917,Z5241,(R (R Z7788 u40 40) u104 104),Z917⟩,⟨Z1833,Z5714,Z1833,Z1833⟩,⟨(R u121 Z2955 121),Z6464,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z313 7),Z4688,(R Z7256 u28 28),(R u7 Z313 7)⟩,⟨(R u7 Z1139 7),Z5349,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2117 121),(R (R Z5804 u43 43) u107 107),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3424,(R (R Z6686 u40 40) u104 104),Z3424,Z3424⟩⟩,⟨⟨Z551,(R Z4852 u76 76),(R Z7502 u28 28),Z551⟩,⟨(R (R Z1339 u74 74) u94 94),Z5518,(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6036,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨(R Z4004 u76 76),Z6830,(R Z4004 u76 76),(R Z4004 u76 76)⟩⟩,⟨⟨(R u71 Z749 71),Z4976,(R (R Z7668 u40 40) u104 104),(R u71 Z749 71)⟩,⟨(R u1 Z1678 1),Z5625,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2677,Z6236,Z2677,Z2677⟩,⟨(R (R Z4279 u43 43) u107 107),(R Z6944 u116 116),(R (R Z4279 u43 43) u107 107),(R (R Z4279 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4583,(R Z7119 u74 74),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1017 84),Z5269,Z7822,(R u84 Z1017 84)⟩,⟨Z1888,Z5736,Z1888,Z1888⟩,⟨Z3071,Z6532,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z333 71),(R Z4745 u76 76),(R Z7305 u116 116),(R u71 Z333 71)⟩,⟨(R u71 Z1175 71),Z5367,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2187 u74 74) u110 110),Z5826,(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨Z3498,Z6728,Z3498,Z3498⟩⟩,⟨⟨Z625,(R (R (R Z4871 u43 43) u76 76) u107 107),(R Z7537 u116 116),Z625⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5548,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u57 Z2518 57),Z6092,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨(R Z4044 u76 76),Z6857,(R Z4044 u76 76),(R Z4044 u76 76)⟩⟩,⟨⟨Z799,Z5013,(R (R Z7718 u40 40) u104 104),Z799⟩,⟨Z1729,Z5645,Z1729,Z1729⟩,⟨(R u126 Z2812 126),Z6300,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z4380,(R Z6992 u28 28),Z4380,Z4380⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4612 u43 43) u107 107),(R (R Z7156 u74 74) u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1051,Z5290,(R Z7849 u116 116),Z1051⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R Z5759 u43 43) u107 107),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),Z6580,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4787 u76 76),(R Z7395 u116 116),(R u1 Z389 1)⟩,⟨(R u84 Z1215 84),(R (R Z5385 u43 43) u107 107),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2285,(R Z5853 u117 117),Z2285,Z2285⟩,⟨Z3632,Z6764,Z3632,Z3632⟩⟩,⟨⟨Z654,(R Z4895 u76 76),(R Z7596 u28 28),Z654⟩,⟨(R u63 Z1562 63),Z5578,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z6136 u74 74),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨Z4100,(R Z6885 u74 74),Z4100,Z4100⟩⟩,⟨⟨(R u65 Z843 65),Z5037,(R Z7745 u28 28),(R u65 Z843 65)⟩,⟨Z1756,Z5669,Z1756,Z1756⟩,⟨(R u63 Z2843 63),Z6354,(R u63 Z2843 63),(R u63 Z2843 63)⟩,⟨Z4430,(R Z7038 u74 74),Z4430,Z4430⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4440,(R Z7049 u74 74),(R u1 Z6 1)⟩,⟨(R u65 Z853 65),(R Z5043 u117 117),(R Z7753 u28 28),(R u65 Z853 65)⟩,⟨Z1761,(R (R Z5675 u43 43) u107 107),Z1761,Z1761⟩,⟨(R (R Z2873 u117 117) u127 127),Z6368,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4624,(R (R (R Z7166 u40 40) u74 74) u104 104),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1073 u117 117),Z5298,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1960,Z5768,Z1960,Z1960⟩,⟨Z3319,(R Z6596 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u1 Z405 1),(R Z4792 u76 76),(R (R Z7418 u40 40) u104 104),(R u1 Z405 1)⟩,⟨Z1223,Z5391,Z1223,Z1223⟩,⟨(R (R Z2293 u76 76) u107 107),Z5860,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3647,Z6773,Z3647,Z3647⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z4921,(R Z7603 u116 116),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1581,Z5588,Z1581,Z1581⟩,⟨(R Z2610 u116 116),(R (R (R Z6150 u40 40) u74 74) u104 104),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z4115,(R Z6892 u74 74),Z4115,Z4115⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4496,(R Z7069 u74 74),(R u65 Z27 65)⟩,⟨Z899,Z5206,Z7775,Z899⟩,⟨(R Z1815 u107 107),Z5699,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R Z6430 u40 40) u104 104),(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z290,Z4664,(R Z7217 u28 28),Z290⟩,⟨Z1118,(R Z5336 u117 117),Z1118,Z1118⟩,⟨(R u71 Z2019 71),(R (R Z5791 u43 43) u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3376,Z6650,Z3376,Z3376⟩⟩,⟨⟨Z493,(R Z4835 u76 76),(R Z7466 u116 116),Z493⟩,⟨(R u121 Z1280 121),(R Z5413 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u63 Z2404 63),Z5988,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3868,Z6811,Z3868,Z3868⟩⟩,⟨⟨(R u7 Z722 7),Z4945,(R (R (R Z7647 u28 28) u40 40) u104 104),(R u7 Z722 7)⟩,⟨Z1640,Z5612,Z1640,Z1640⟩,⟨(R Z2661 u116 116),Z6192,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z4247,Z6923,Z4247,Z4247⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4556 u43 43) u107 107),(R Z7095 u74 74),(R u1 Z43 1)⟩,⟨(R Z969 u91 91),Z5253,(R Z7794 u116 116),(R Z969 u91 91)⟩,⟨Z1853,(R (R (R Z5721 u43 43) u107 107) u117 117),Z1853,Z1853⟩,⟨(R u121 Z2960 121),Z6484,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4710 u117 117),(R (R Z7278 u40 40) u104 104),(R u71 Z321 71)⟩,⟨(R u7 Z1148 7),Z5355,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2136,(R (R (R Z5811 u43 43) u107 107) u117 117),Z2136,Z2136⟩,⟨Z3445,(R Z6710 u116 116),Z3445,Z3445⟩⟩,⟨⟨Z561,(R (R (R Z4859 u43 43) u76 76) u107 107),Z7513,Z561⟩,⟨(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z5526,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155)⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),Z6052,(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩,⟨(R (R (R Z4014 u43 43) u76 76) u107 107),(R (R (R Z6843 u28 28) u40 40) u104 104),(R (R (R Z4014 u43 43) u76 76) u107 107),(R (R (R Z4014 u43 43) u76 76) u107 107)⟩⟩,⟨⟨Z770,Z4986,(R (R (R Z7692 u28 28) u40 40) u104 104),Z770⟩,⟨(R u65 Z1698 65),Z5630,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2690 u20 20),(R Z6256 u28 28),(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨Z4290,Z6971,Z4290,Z4290⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4594 u43 43) u107 107),(R (R Z7133 u28 28) u74 74),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5274,(R Z7830 u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1899,(R Z5743 u117 117),Z1899,Z1899⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z6548 u28 28),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4768 u76 76),Z7332,(R u7 Z339 7)⟩,⟨Z1197,(R (R Z5373 u43 43) u107 107),Z1197,Z1197⟩,⟨Z2255,Z5835,Z2255,Z2255⟩,⟨Z3506,(R (R (R Z6743 u40 40) u74 74) u104 104),Z3506,Z3506⟩⟩,⟨⟨Z632,(R (R Z4879 u76 76) u117 117),Z7554,Z632⟩,⟨Z1490,(R (R (R Z5555 u43 43) u107 107) u117 117),Z1490,Z1490⟩,⟨(R u121 Z2542 121),(R Z6108 u74 74),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z4072,Z6866,Z4072,Z4072⟩⟩,⟨⟨(R Z807 u76 76),Z5019,(R Z7730 u116 116),(R Z807 u76 76)⟩,⟨Z1741,(R (R Z5654 u43 43) u107 107),Z1741,Z1741⟩,⟨(R Z2821 u117 117),Z6316,(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨Z4396,Z7002,Z4396,Z4396⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4456 u117 117),(R Z7054 u74 74),(R u1 Z15 1)⟩,⟨Z864,(R Z5052 u117 117),(R (R (R Z7760 u28 28) u40 40) u104 104),Z864⟩,⟨Z1765,Z5680,Z1765,Z1765⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R Z6382 u40 40) u104 104),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z262,Z4639,Z7173,Z262⟩,⟨Z1077,(R Z5303 u117 117),Z1077,Z1077⟩,⟨(R (R Z1974 u104 104) u110 110),Z5774,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨Z3323,(R (R Z6610 u40 40) u104 104),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z430 65),(R Z4796 u76 76),(R (R Z7429 u40 40) u104 104),(R u65 Z430 65)⟩,⟨(R u84 Z1227 84),Z5395,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2313,(R Z5869 u117 117),Z2313,Z2313⟩,⟨Z3666,(R (R Z6788 u40 40) u104 104),Z3666,Z3666⟩⟩,⟨⟨(R (R (R Z701 u74 74) u94 94) u110 110),(R (R Z4928 u43 43) u107 107),(R (R Z7613 u40 40) u104 104),(R (R (R Z701 u74 74) u94 94) u110 110)⟩,⟨(R (R Z1602 u91 91) u127 127),Z5596,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2619,(R Z6158 u74 74),Z2619,Z2619⟩,⟨Z4204,(R (R Z6899 u74 74) u116 116),Z4204,Z4204⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4526,(R Z7074 u74 74),(R u65 Z31 65)⟩,⟨(R u84 Z904 84),(R Z5231 u117 117),Z7779,(R u84 Z904 84)⟩,⟨Z1820,Z5705,Z1820,Z1820⟩,⟨(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),(R Z6444 u116 116),(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨Z294,Z4668,(R Z7238 u28 28),Z294⟩,⟨(R Z1126 u94 94),Z5341,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2083,(R (R Z5796 u43 43) u107 107),Z2083,Z2083⟩,⟨Z3385,Z6664,Z3385,Z3385⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R (R Z4840 u43 43) u76 76) u107 107),(R Z7477 u116 116),(R (R Z540 u76 76) u91 91)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5511,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2429,Z5996,Z2429,Z2429⟩,⟨(R Z3976 u76 76),Z6818,(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩,⟨⟨(R u71 Z736 71),Z4949,Z7653,(R u71 Z736 71)⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z5617 u43 43) u107 107),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2665,Z6208,Z2665,Z2665⟩,⟨Z4266,(R Z6930 u116 116),Z4266,Z4266⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4563,(R (R Z7105 u74 74) u116 116),(R u65 Z65 65)⟩,⟨(R u84 Z1001 84),Z5260,(R (R Z7803 u40 40) u104 104),(R u84 Z1001 84)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5727,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u121 Z2964 121),Z6500,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4723,Z7294,(R u71 Z326 71)⟩,⟨(R u71 Z1163 71),(R Z5359 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z5818,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3470,Z6717,Z3470,Z3470⟩⟩,⟨⟨Z606,(R Z4863 u76 76),(R Z7520 u116 116),Z606⟩,⟨(R u84 Z1435 84),Z5536,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6060,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨(R Z4024 u76 76),Z6848,(R Z4024 u76 76),(R Z4024 u76 76)⟩⟩,⟨⟨Z777,(R (R Z4993 u43 43) u107 107),(R (R Z7700 u40 40) u104 104),Z777⟩,⟨(R u65 Z1704 65),Z5635,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2735,Z6270,Z2735,Z2735⟩,⟨Z4304,Z6976,Z4304,Z4304⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4599 u43 43) u107 107),(R (R (R Z7140 u40 40) u74 74) u104 104),(R Z164 u20 20)⟩,⟨Z1032,(R (R (R Z5281 u43 43) u107 107) u117 117),Z7841,Z1032⟩,⟨(R Z1920 u117 117),Z5750,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z6556 u28 28),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4777 u76 76),(R Z7354 u28 28),(R u71 Z362 71)⟩,⟨(R Z1205 u20 20),Z5377,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2259,Z5841,Z2259,Z2259⟩,⟨Z3524,(R Z6754 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z646,(R (R Z4885 u76 76) u117 117),Z7577,Z646⟩,⟨(R Z1498 u94 94),(R Z5562 u117 117),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2560,(R Z6118 u74 74),Z2560,Z2560⟩,⟨Z4083,(R (R Z6874 u40 40) u104 104),Z4083,Z4083⟩⟩,⟨⟨Z811,(R (R Z5024 u43 43) u107 107),(R (R (R Z7736 u28 28) u40 40) u104 104),Z811⟩,⟨Z1749,Z5661,Z1749,Z1749⟩,⟨(R u63 Z2830 63),(R (R Z6330 u40 40) u104 104),(R u63 Z2830 63),(R u63 Z2830 63)⟩,⟨(R Z4407 u117 117),(R Z7007 u116 116),(R Z4407 u117 117),(R Z4407 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4464,(R (R Z7058 u28 28) u74 74),(R u65 Z19 65)⟩,⟨Z882,Z5197,(R (R Z7764 u28 28) u116 116),Z882⟩,⟨(R Z1790 u43 43),(R Z5689 u117 117),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z6400,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z268,Z4643,Z7193,Z268⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5308 u117 117),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1990 7),(R Z5779 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3351,Z6620,Z3351,Z3351⟩⟩,⟨⟨Z450,(R (R Z4822 u76 76) u117 117),(R (R (R Z7448 u28 28) u40 40) u104 104),Z450⟩,⟨(R u57 (R u27 Z1239 27) 57),Z5400,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z5964,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3793,Z6795,Z3793,Z3793⟩⟩,⟨⟨Z705,Z4934,(R (R (R Z7625 u40 40) u104 104) u116 116),Z705⟩,⟨Z1606,Z5601,Z1606,Z1606⟩,⟨Z2632,(R Z6166 u74 74),Z2632,Z2632⟩,⟨(R (R Z4220 u43 43) u107 107),Z6905,(R (R Z4220 u43 43) u107 107),(R (R Z4220 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨Z35,Z4536,(R Z7078 u74 74),Z35⟩,⟨Z909,(R (R Z5238 u43 43) u107 107),Z7783,Z909⟩,⟨Z1827,Z5711,Z1827,Z1827⟩,⟨(R u121 Z2952 121),Z6452,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z298,Z4683,(R Z7253 u28 28),Z298⟩,⟨(R u7 Z1132 7),Z5345,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2100 57),(R (R Z5800 u43 43) u107 107),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3413,(R (R Z6680 u40 40) u104 104),Z3413,Z3413⟩⟩,⟨⟨Z547,(R Z4849 u76 76),(R Z7486 u116 116),Z547⟩,⟨Z1316,Z5515,Z1316,Z1316⟩,⟨(R (R Z2450 u107 107) u127 127),(R (R Z6012 u40 40) u104 104),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨(R Z3996 u76 76),Z6823,(R Z3996 u76 76),(R Z3996 u76 76)⟩⟩,⟨⟨(R u71 Z745 71),Z4972,(R Z7658 u116 116),(R u71 Z745 71)⟩,⟨(R u1 Z1666 1),(R (R (R Z5621 u43 43) u107 107) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2671,Z6224,Z2671,Z2671⟩,⟨Z4275,Z6939,Z4275,Z4275⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),(R Z4574 u117 117),(R Z7112 u74 74),(R Z87 u74 74)⟩,⟨(R u84 Z1008 84),(R Z5264 u117 117),(R (R Z7818 u40 40) u104 104),(R u84 Z1008 84)⟩,⟨Z1871,Z5732,Z1871,Z1871⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z6516 u40 40) u104 104),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4738 u76 76),Z7300,(R u71 Z330 71)⟩,⟨(R u71 Z1171 71),(R (R Z5364 u43 43) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2164,Z5823,Z2164,Z2164⟩,⟨Z3489,Z6724,Z3489,Z3489⟩⟩,⟨⟨Z620,(R (R (R Z4868 u43 43) u76 76) u107 107),Z7532,Z620⟩,⟨Z1461,Z5544,Z1461,Z1461⟩,⟨(R u57 Z2509 57),Z6080,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨(R Z4040 u76 76),Z6853,(R Z4040 u76 76),(R Z4040 u76 76)⟩⟩,⟨⟨Z787,Z5007,(R Z7710 u116 116),Z787⟩,⟨Z1723,Z5641,Z1723,Z1723⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z6288 u116 116),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,⟨Z4372,Z6985,Z4372,Z4372⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z4604 u43 43) u107 107),(R (R (R Z7147 u40 40) u74 74) u104 104),(R u84 Z186 84)⟩,⟨Z1046,Z5287,(R (R Z7845 u40 40) u104 104),Z1046⟩,⟨Z1924,(R (R Z5756 u43 43) u107 107),Z1924,Z1924⟩,⟨(R u126 Z3204 126),(R Z6568 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4781 u76 76),(R (R Z7372 u40 40) u104 104),(R u71 Z368 71)⟩,⟨Z1210,(R (R Z5382 u43 43) u107 107),Z1210,Z1210⟩,⟨Z2279,(R Z5847 u117 117),Z2279,Z2279⟩,⟨Z3548,(R (R Z6759 u40 40) u104 104),Z3548,Z3548⟩⟩,⟨⟨Z651,(R (R Z4890 u76 76) u117 117),(R (R (R Z7592 u28 28) u40 40) u104 104),Z651⟩,⟨(R u63 Z1557 63),Z5574,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R Z6130 u28 28) u74 74),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨Z4094,Z6882,Z4094,Z4094⟩⟩,⟨⟨(R u1 Z828 1),(R Z5032 u117 117),(R Z7742 u28 28),(R u1 Z828 1)⟩,⟨Z1753,Z5666,Z1753,Z1753⟩,⟨(R u63 Z2839 63),(R Z6344 u116 116),(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z4416,Z7019,Z4416,Z4416⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4478 u43 43) u107 107),(R Z7062 u74 74),(R u65 Z23 65)⟩,⟨(R u84 Z891 84),Z5202,(R (R Z7771 u40 40) u104 104),(R u84 Z891 84)⟩,⟨Z1797,(R Z5694 u117 117),Z1797,Z1797⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),Z6416,(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z284,Z4656,Z7198,Z284⟩,⟨Z1105,Z5330,Z1105,Z1105⟩,⟨(R u7 Z1996 7),(R Z5784 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3359,Z6638,Z3359,Z3359⟩⟩,⟨⟨Z457,(R Z4831 u76 76),(R (R Z7456 u40 40) u104 104),Z457⟩,⟨(R u121 Z1268 121),Z5405,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2345 u110 110),Z5976,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3823,Z6803,Z3823,Z3823⟩⟩,⟨⟨(R u7 Z714 7),Z4941,Z7636,(R u7 Z714 7)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R Z5608 u43 43) u107 107),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2657,Z6176,Z2657,Z2657⟩,⟨(R Z4239 u117 117),Z6918,(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4544,(R Z7083 u74 74),(R u1 Z39 1)⟩,⟨(R Z940 u20 20),(R Z5243 u117 117),(R (R (R Z7789 u40 40) u104 104) u116 116),(R Z940 u20 20)⟩,⟨Z1834,Z5715,Z1834,Z1834⟩,⟨(R u121 Z2956 121),Z6468,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4694 u117 117),(R (R Z7260 u40 40) u104 104),(R u7 Z317 7)⟩,⟨(R u7 Z1141 7),Z5350,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2119 121),(R (R Z5805 u43 43) u107 107),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3425,(R (R Z6688 u40 40) u104 104),Z3425,Z3425⟩⟩,⟨⟨Z553,(R Z4853 u76 76),Z7503,Z553⟩,⟨(R (R Z1340 u74 74) u94 94),Z5519,(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨Z2454,Z6040,Z2454,Z2454⟩,⟨(R Z4008 u76 76),Z6832,(R Z4008 u76 76),(R Z4008 u76 76)⟩⟩,⟨⟨(R u71 Z751 71),Z4981,Z7672,(R u71 Z751 71)⟩,⟨(R u65 Z1689 65),Z5626,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2678,Z6240,Z2678,Z2678⟩,⟨(R (R Z4280 u43 43) u107 107),Z6950,(R (R Z4280 u43 43) u107 107),(R (R Z4280 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4584,(R (R (R Z7123 u40 40) u74 74) u104 104),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5270,(R (R Z7823 u40 40) u104 104),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1893,Z5738,Z1893,Z1893⟩,⟨(R (R (R (R Z3092 u58 58) u59 59) u64 64) u188 188),(R Z6536 u28 28),(R (R (R (R Z3092 u58 58) u59 59) u64 64) u188 188),(R (R (R (R Z3092 u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨Z334,(R Z4746 u76 76),Z7308,Z334⟩,⟨Z1177,Z5368,Z1177,Z1177⟩,⟨(R (R Z2188 u74 74) u110 110),(R Z5828 u117 117),(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨Z3500,(R Z6731 u74 74),Z3500,Z3500⟩⟩,⟨⟨Z626,(R (R (R (R Z4872 u43 43) u76 76) u107 107) u117 117),Z7538,Z626⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5549,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u57 Z2524 57),(R Z6096 u116 116),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z4056,(R (R Z6858 u40 40) u104 104),Z4056,Z4056⟩⟩,⟨⟨Z800,Z5015,(R (R Z7723 u40 40) u104 104),Z800⟩,⟨Z1735,(R Z5647 u117 117),Z1735,Z1735⟩,⟨(R u126 Z2813 126),Z6304,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R (R Z4386 u43 43) u107 107),(R (R (R Z6996 u28 28) u40 40) u104 104),(R (R Z4386 u43 43) u107 107),(R (R Z4386 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4614 u43 43) u107 107),(R (R (R Z7158 u40 40) u74 74) u104 104),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1054,Z5292,Z7850,Z1054⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z5761,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R (R Z6582 u40 40) u104 104),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4788 u76 76),(R (R Z7406 u40 40) u104 104),(R u1 Z392 1)⟩,⟨Z1217,(R (R (R Z5386 u43 43) u107 107) u117 117),Z1217,Z1217⟩,⟨(R Z2289 u107 107),Z5854,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3633,Z6767,Z3633,Z3633⟩⟩,⟨⟨Z657,(R Z4896 u76 76),Z7597,Z657⟩,⟨(R u63 Z1563 63),Z5579,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2596,(R Z6138 u74 74),Z2596,Z2596⟩,⟨Z4104,(R Z6886 u74 74),Z4104,Z4104⟩⟩,⟨⟨(R u65 Z845 65),(R Z5038 u117 117),(R (R Z7746 u28 28) u116 116),(R u65 Z845 65)⟩,⟨Z1757,Z5670,Z1757,Z1757⟩,⟨Z2848,Z6356,Z2848,Z2848⟩,⟨Z4432,(R Z7041 u74 74),Z4432,Z4432⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4448,(R Z7050 u74 74),(R u1 Z7 1)⟩,⟨(R u65 Z854 65),Z5044,(R (R (R Z7754 u28 28) u40 40) u104 104),(R u65 Z854 65)⟩,⟨Z1762,(R (R (R Z5676 u43 43) u107 107) u117 117),Z1762,Z1762⟩,⟨(R Z2874 u117 117),Z6372,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4628,(R (R Z7170 u74 74) u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1074 u117 117),(R Z5299 u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1969,(R Z5770 u117 117),Z1969,Z1969⟩,⟨Z3320,Z6598,Z3320,Z3320⟩⟩,⟨⟨(R u65 Z424 65),(R Z4793 u76 76),(R Z7421 u116 116),(R u65 Z424 65)⟩,⟨Z1224,Z5392,Z1224,Z1224⟩,⟨(R Z2294 u76 76),(R Z5863 u117 117),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3649,(R (R Z6774 u40 40) u104 104),Z3649,Z3649⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z4924,Z7604,(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1582,(R (R Z5589 u43 43) u107 107),Z1582,Z1582⟩,⟨Z2611,(R (R (R Z6152 u40 40) u74 74) u104 104),Z2611,Z2611⟩,⟨Z4116,(R Z6894 u74 74),Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4506,(R Z7070 u74 74),(R u65 Z28 65)⟩,⟨(R u84 Z901 84),Z5222,Z7776,(R u84 Z901 84)⟩,⟨(R Z1816 u107 107),Z5700,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u57 Z2945 57),(R (R Z6432 u40 40) u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z291,Z4665,Z7227,Z291⟩,⟨Z1121,Z5337,Z1121,Z1121⟩,⟨(R u71 Z2021 71),(R (R (R Z5792 u43 43) u107 107) u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3378,Z6652,Z3378,Z3378⟩⟩,⟨⟨(R u27 Z496 27),(R Z4836 u76 76),(R (R Z7469 u40 40) u104 104),(R u27 Z496 27)⟩,⟨(R Z1282 u91 91),Z5415,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u63 Z2409 63),(R Z5990 u28 28),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3966,Z6812,Z3966,Z3966⟩⟩,⟨⟨(R u7 Z723 7),Z4946,(R Z7648 u28 28),(R u7 Z723 7)⟩,⟨Z1649,(R Z5613 u117 117),Z1649,Z1649⟩,⟨(R Z2662 u116 116),(R Z6196 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z4248,Z6924,Z4248,Z4248⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4558,(R Z7098 u74 74),(R u1 Z45 1)⟩,⟨(R u84 Z997 84),Z5255,Z7795,(R u84 Z997 84)⟩,⟨Z1859,(R (R Z5722 u43 43) u107 107),Z1859,Z1859⟩,⟨(R u121 Z2961 121),(R Z6488 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4712 u117 117),(R (R (R Z7285 u40 40) u104 104) u116 116),(R u71 Z322 71)⟩,⟨(R u7 Z1149 7),Z5356,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2140,(R (R (R Z5812 u43 43) u107 107) u117 117),Z2140,Z2140⟩,⟨Z3446,(R Z6713 u74 74),Z3446,Z3446⟩⟩,⟨⟨Z564,(R Z4860 u76 76),Z7515,Z564⟩,⟨(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z5527,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155)⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),Z6054,(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩,⟨(R (R (R Z4016 u43 43) u76 76) u107 107),(R Z6844 u28 28),(R (R (R Z4016 u43 43) u76 76) u107 107),(R (R (R Z4016 u43 43) u76 76) u107 107)⟩⟩,⟨⟨Z771,(R Z4987 u117 117),(R Z7693 u28 28),Z771⟩,⟨(R u65 Z1700 65),Z5632,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2691 u20 20),Z6260,(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨Z4292,(R Z6972 u28 28),Z4292,Z4292⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4595 u43 43) u107 107),(R (R (R Z7135 u28 28) u74 74) u116 116),Z141⟩,⟨Z1023,Z5275,Z7831,Z1023⟩,⟨Z1902,Z5744,Z1902,Z1902⟩,⟨(R (R Z3119 u116 116) u128 128),(R (R (R Z6550 u28 28) u40 40) u104 104),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4771 u76 76),Z7334,(R u7 Z340 7)⟩,⟨Z1198,Z5374,Z1198,Z1198⟩,⟨Z2256,Z5838,Z2256,Z2256⟩,⟨Z3517,(R Z6744 u74 74),Z3517,Z3517⟩⟩,⟨⟨Z635,(R Z4881 u76 76),(R (R (R Z7559 u40 40) u104 104) u116 116),Z635⟩,⟨(R Z1495 u94 94),(R (R Z5556 u43 43) u107 107),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u121 Z2547 121),(R Z6110 u74 74),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z4076,Z6868,Z4076,Z4076⟩⟩,⟨⟨Z808,(R (R Z5021 u43 43) u107 107),(R Z7733 u28 28),Z808⟩,⟨Z1743,Z5656,Z1743,Z1743⟩,⟨Z2825,Z6320,Z2825,Z2825⟩,⟨Z4400,Z7003,Z4400,Z4400⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4460,(R Z7055 u74 74),(R u1 Z16 1)⟩,⟨Z869,Z5054,(R (R (R (R Z7761 u28 28) u40 40) u104 104) u116 116),Z869⟩,⟨(R Z1787 u43 43),Z5682,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2878,(R (R Z6384 u40 40) u104 104),Z2878,Z2878⟩⟩,⟨⟨Z263,Z4640,Z7176,Z263⟩,⟨Z1079,Z5304,Z1079,Z1079⟩,⟨(R Z1975 u110 110),(R Z5775 u117 117),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3324,(R (R Z6612 u40 40) u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u65 Z431 65),(R Z4797 u76 76),(R (R Z7439 u40 40) u104 104),(R u65 Z431 65)⟩,⟨Z1228,Z5397,Z1228,Z1228⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z5956,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3668,Z6789,Z3668,Z3668⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4930,(R Z7621 u116 116),(R (R Z702 u94 94) u110 110)⟩,⟨(R Z1603 u127 127),Z5598,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2620,(R Z6160 u74 74),Z2620,Z2620⟩,⟨Z4208,(R Z6900 u74 74),Z4208,Z4208⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4528,(R Z7075 u74 74),(R u65 Z32 65)⟩,⟨(R u84 Z905 84),Z5233,(R Z7780 u116 116),(R u84 Z905 84)⟩,⟨Z1821,(R (R Z5708 u43 43) u107 107),Z1821,Z1821⟩,⟨(R u121 Z2949 121),Z6446,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z295,(R Z4679 u117 117),(R Z7248 u28 28),Z295⟩,⟨(R Z1127 u94 94),Z5342,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2089 57),(R (R Z5797 u43 43) u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3386,(R Z6668 u116 116),Z3386,Z3386⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4843 u76 76),(R (R Z7480 u40 40) u104 104),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R Z5512 u43 43) u107 107),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2431,Z6004,Z2431,Z2431⟩,⟨(R Z3984 u76 76),Z6820,(R Z3984 u76 76),(R Z3984 u76 76)⟩⟩,⟨⟨(R u71 Z739 71),Z4950,Z7654,(R u71 Z739 71)⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5618 u43 43) u107 107),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2667,Z6212,Z2667,Z2667⟩,⟨Z4268,Z6934,Z4268,Z4268⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4565,(R Z7107 u74 74),(R u65 Z67 65)⟩,⟨(R u84 Z1002 84),Z5261,(R (R Z7808 u40 40) u104 104),(R u84 Z1002 84)⟩,⟨(R Z1868 u116 116),(R Z5728 u117 117),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6508,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4724,Z7295,(R u71 Z327 71)⟩,⟨(R u71 Z1165 71),Z5360,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z5819 u117 117),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3471,Z6719,Z3471,Z3471⟩⟩,⟨⟨Z609,(R (R Z4864 u76 76) u117 117),(R (R (R Z7526 u28 28) u40 40) u104 104),Z609⟩,⟨(R u84 Z1438 84),Z5537,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),(R Z6064 u28 28),(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,⟨(R Z4027 u76 76),Z6849,(R Z4027 u76 76),(R Z4027 u76 76)⟩⟩,⟨⟨Z778,Z4997,Z7701,Z778⟩,⟨Z1706,Z5636,Z1706,Z1706⟩,⟨Z2738,Z6272,Z2738,Z2738⟩,⟨Z4307,Z6978,Z4307,Z4307⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4600 u43 43) u107 107),(R Z7141 u74 74),(R Z165 u20 20)⟩,⟨Z1038,(R (R Z5282 u43 43) u107 107),(R Z7842 u116 116),Z1038⟩,⟨(R Z1921 u117 117),(R (R Z5753 u43 43) u107 107),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6560 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4778 u76 76),(R (R (R Z7357 u28 28) u40 40) u104 104),(R u71 Z363 71)⟩,⟨Z1206,(R Z5378 u117 117),Z1206,Z1206⟩,⟨Z2260,(R Z5843 u117 117),Z2260,Z2260⟩,⟨Z3545,Z6755,Z3545,Z3545⟩⟩,⟨⟨Z647,(R Z4886 u76 76),(R Z7578 u28 28),Z647⟩,⟨Z1499,(R Z5568 u117 117),Z1499,Z1499⟩,⟨Z2563,(R Z6120 u74 74),Z2563,Z2563⟩,⟨Z4084,(R (R Z6875 u40 40) u104 104),Z4084,Z4084⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5025 u43 43) u107 107) u117 117),(R Z7737 u28 28),(R u1 Z814 1)⟩,⟨Z1750,(R (R Z5663 u43 43) u107 107),Z1750,Z1750⟩,⟨Z2831,(R (R Z6332 u40 40) u104 104),Z2831,Z2831⟩,⟨(R Z4408 u117 117),(R (R Z7011 u40 40) u104 104),(R Z4408 u117 117),(R Z4408 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4472,(R Z7059 u74 74),(R u65 Z20 65)⟩,⟨Z884,Z5198,(R Z7765 u28 28),Z884⟩,⟨(R Z1791 u43 43),Z5690,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),Z6404,(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z269,Z4644,Z7195,Z269⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5310,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1992 7),Z5780,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3352,Z6632,Z3352,Z3352⟩⟩,⟨⟨Z452,(R Z4824 u76 76),(R Z7449 u28 28),Z452⟩,⟨(R u57 Z1242 57),Z5401,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2336,Z5968,Z2336,Z2336⟩,⟨Z3795,Z6797,Z3795,Z3795⟩⟩,⟨⟨(R u7 Z707 7),Z4935,(R (R Z7626 u40 40) u104 104),(R u7 Z707 7)⟩,⟨Z1614,Z5602,Z1614,Z1614⟩,⟨Z2651,(R Z6168 u74 74),Z2651,Z2651⟩,⟨Z4224,Z6906,Z4224,Z4224⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4539 u117 117),(R Z7079 u74 74),(R u1 Z36 1)⟩,⟨Z910,Z5239,(R Z7785 u116 116),Z910⟩,⟨Z1828,Z5712,Z1828,Z1828⟩,⟨(R u121 Z2953 121),(R Z6456 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4684,(R Z7254 u28 28),(R u7 Z305 7)⟩,⟨(R u7 Z1135 7),Z5346,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2102 57),(R (R Z5802 u43 43) u107 107),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3415,(R (R (R Z6682 u40 40) u104 104) u116 116),Z3415,Z3415⟩⟩,⟨⟨Z548,(R (R (R Z4850 u43 43) u76 76) u107 107),(R Z7488 u116 116),Z548⟩,⟨(R Z1336 u94 94),Z5516,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2451 u127 127),Z6016,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨(R Z4000 u76 76),(R (R Z6824 u40 40) u104 104),(R Z4000 u76 76),(R Z4000 u76 76)⟩⟩,⟨⟨(R u71 Z746 71),Z4973,Z7659,(R u71 Z746 71)⟩,⟨(R u1 Z1672 1),(R (R Z5622 u43 43) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2672,(R Z6228 u116 116),Z2672,Z2672⟩,⟨Z4276,Z6940,Z4276,Z4276⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4576 u117 117),(R (R (R Z7113 u40 40) u74 74) u104 104),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1010 84),Z5266,Z7820,(R u84 Z1010 84)⟩,⟨Z1879,(R Z5734 u117 117),Z1879,Z1879⟩,⟨(R u121 Z3046 121),Z6524,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4740 u76 76),Z7301,(R u71 Z331 71)⟩,⟨(R u71 Z1172 71),Z5365,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2183 u110 110),(R Z5824 u117 117),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3491,Z6725,Z3491,Z3491⟩⟩,⟨⟨Z621,(R (R (R Z4869 u43 43) u76 76) u107 107),Z7533,Z621⟩,⟨Z1464,Z5545,Z1464,Z1464⟩,⟨(R u57 Z2512 57),(R (R Z6082 u40 40) u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨(R Z4042 u76 76),(R Z6854 u116 116),(R Z4042 u76 76),(R Z4042 u76 76)⟩⟩,⟨⟨Z788,Z5010,(R (R Z7713 u40 40) u104 104),Z788⟩,⟨Z1724,(R Z5643 u117 117),Z1724,Z1724⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z6292,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨Z4374,Z6988,Z4374,Z4374⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R (R Z4608 u43 43) u107 107) u117 117),(R (R Z7150 u74 74) u116 116),(R Z189 u76 76)⟩,⟨Z1047,(R Z5288 u117 117),(R (R (R Z7846 u40 40) u104 104) u116 116),Z1047⟩,⟨Z1931,(R (R (R Z5757 u43 43) u107 107) u117 117),Z1931,Z1931⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z6572,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4782 u76 76),(R (R Z7378 u40 40) u104 104),(R Z386 u104 104)⟩,⟨Z1212,(R (R Z5383 u43 43) u107 107),Z1212,Z1212⟩,⟨Z2280,(R Z5848 u117 117),Z2280,Z2280⟩,⟨Z3550,Z6760,Z3550,Z3550⟩⟩,⟨⟨Z652,(R Z4891 u76 76),(R Z7593 u28 28),Z652⟩,⟨(R u27 Z1558 27),Z5575,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R Z6132 u28 28) u74 74),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨Z4096,(R Z6883 u116 116),Z4096,Z4096⟩⟩,⟨⟨(R u1 Z830 1),Z5034,(R (R (R Z7743 u28 28) u40 40) u104 104),(R u1 Z830 1)⟩,⟨Z1754,Z5667,Z1754,Z1754⟩,⟨(R u63 Z2840 63),Z6348,(R u63 Z2840 63),(R u63 Z2840 63)⟩,⟨Z4422,(R Z7034 u116 116),Z4422,Z4422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4480 u43 43) u107 107),(R (R (R Z7063 u40 40) u74 74) u104 104),(R u65 Z24 65)⟩,⟨(R u84 Z892 84),Z5203,Z7772,(R u84 Z892 84)⟩,⟨Z1803,Z5695,Z1803,Z1803⟩,⟨(R (R Z2926 u116 116) u128 128),Z6422,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z287,(R Z4658 u117 117),Z7199,Z287⟩,⟨Z1108,Z5333,Z1108,Z1108⟩,⟨(R u7 Z1997 7),Z5786,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3372,Z6644,Z3372,Z3372⟩⟩,⟨⟨Z459,(R Z4832 u76 76),Z7457,Z459⟩,⟨(R u121 Z1270 121),Z5406,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2346 u110 110),Z5978,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3824,Z6806,Z3824,Z3824⟩⟩,⟨⟨(R u7 Z716 7),Z4942,Z7639,(R u7 Z716 7)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5609,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2658,Z6180,Z2658,Z2658⟩,⟨(R Z4240 u117 117),Z6919,(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4547,(R Z7084 u74 74),(R u1 Z40 1)⟩,⟨(R u84 Z944 84),Z5245,(R (R Z7790 u40 40) u104 104),(R u84 Z944 84)⟩,⟨Z1838,(R (R Z5717 u43 43) u107 107),Z1838,Z1838⟩,⟨(R u121 Z2957 121),Z6472,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4696 u117 117),(R Z7263 u116 116),(R u71 Z318 71)⟩,⟨(R u7 Z1143 7),Z5352,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2126 121),(R (R (R Z5807 u43 43) u107 107) u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3427,(R Z6694 u116 116),Z3427,Z3427⟩⟩,⟨⟨Z555,(R Z4854 u76 76),Z7505,Z555⟩,⟨(R u27 Z1358 27),Z5522,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2461,Z6044,Z2461,Z2461⟩,⟨(R Z4010 u76 76),Z6833,(R Z4010 u76 76),(R Z4010 u76 76)⟩⟩,⟨⟨Z754,(R (R Z4982 u43 43) u107 107),(R (R Z7673 u40 40) u104 104),Z754⟩,⟨(R u65 Z1692 65),Z5627,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2680,Z6244,Z2680,Z2680⟩,⟨Z4284,Z6952,Z4284,Z4284⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4590 u43 43) u107 107),(R (R Z7128 u28 28) u74 74),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5271,(R (R Z7824 u40 40) u104 104),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1894,(R Z5739 u117 117),Z1894,Z1894⟩,⟨(R (R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64) u188 188),(R Z6538 u28 28),(R (R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64) u188 188),(R (R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4747 u76 76) u117 117),Z7309,(R u7 Z335 7)⟩,⟨Z1182,(R Z5369 u117 117),Z1182,Z1182⟩,⟨Z2242,Z5829,Z2242,Z2242⟩,⟨Z3501,(R Z6732 u74 74),Z3501,Z3501⟩⟩,⟨⟨Z628,(R (R (R Z4873 u43 43) u76 76) u107 107),(R (R Z7541 u40 40) u104 104),Z628⟩,⟨Z1484,(R (R Z5551 u43 43) u107 107),Z1484,Z1484⟩,⟨(R u57 Z2525 57),Z6100,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z4058,(R Z6861 u116 116),Z4058,Z4058⟩⟩,⟨⟨Z804,Z5016,(R (R Z7724 u40 40) u104 104),Z804⟩,⟨Z1736,(R Z5648 u117 117),Z1736,Z1736⟩,⟨(R u126 Z2815 126),Z6308,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R (R Z4388 u43 43) u107 107),(R Z6997 u28 28),(R (R Z4388 u43 43) u107 107),(R (R Z4388 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4615 u43 43) u107 107),(R (R (R Z7163 u40 40) u74 74) u104 104),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1060,(R Z5294 u117 117),(R Z7851 u116 116),Z1060⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R Z5764 u117 117),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R (R Z6584 u40 40) u104 104),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4789 u76 76),(R Z7413 u28 28),(R u1 Z396 1)⟩,⟨(R u84 Z1219 84),(R (R Z5387 u43 43) u107 107),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z2290 u76 76) u107 107),Z5855,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3642,Z6770,Z3642,Z3642⟩⟩,⟨⟨Z663,(R (R Z4898 u76 76) u117 117),Z7598,Z663⟩,⟨(R u27 Z1564 27),(R Z5581 u117 117),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2605,(R Z6142 u74 74),Z2605,Z2605⟩,⟨(R Z4106 u117 117),(R Z6888 u74 74),(R Z4106 u117 117),(R Z4106 u117 117)⟩⟩,⟨⟨(R u65 Z847 65),Z5039,(R (R (R Z7749 u28 28) u40 40) u104 104),(R u65 Z847 65)⟩,⟨Z1758,(R (R Z5672 u43 43) u107 107),Z1758,Z1758⟩,⟨Z2857,Z6358,Z2857,Z2857⟩,⟨(R (R Z4434 u43 43) u107 107),(R (R Z7043 u28 28) u74 74),(R (R Z4434 u43 43) u107 107),(R (R Z4434 u43 43) u107 107)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35567 ok35567)
