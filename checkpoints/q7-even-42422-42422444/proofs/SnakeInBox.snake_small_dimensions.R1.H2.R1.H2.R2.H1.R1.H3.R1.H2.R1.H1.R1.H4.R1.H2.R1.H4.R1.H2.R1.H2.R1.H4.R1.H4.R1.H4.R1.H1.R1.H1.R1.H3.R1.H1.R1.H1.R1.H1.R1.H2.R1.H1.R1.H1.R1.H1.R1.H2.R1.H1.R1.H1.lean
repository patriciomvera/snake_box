import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s41481 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 918836587893719098) (lf 999900283755282474) (lf 57349)) (node (lf 12148056197) (lf 9150611975841031946284) (lf 12148056197) (lf 12148056197)) (node (lf 1035941177349128326) (lf 131956831289446) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906676909) (lf 134706147213416) (lf 15906676909) (lf 15906676909))) (node (node (lf 221195) (lf 1026943867054456843) (lf 999907975907491910) (lf 221195)) (node (lf 103915728511117) (lf 8855301948771138011194) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449731143) (lf 1130534357749841932) (lf 7449731143) (lf 7449731143)) (node (lf 66528373178456) (lf 666609717644263436) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 46732801122323) (lf 1008916274136809496) (lf 46732801122323) (lf 46732801122323)) (node (lf 9002857885867424759972) (lf 13422477384) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66526426882121) (lf 16442523674) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326241) (lf 855785094202769428) (lf 3326241) (lf 3326241))) (node (node (lf 103364831715468) (lf 9150449837458353291292) (lf 103364831715468) (lf 103364831715468)) (node (lf 106115691405471) (lf 125358553464916) (lf 106115691405471) (lf 106115691405471)) (node (lf 6778806307) (lf 1130512369530224682) (lf 6778806307) (lf 6778806307)) (node (lf 109960491499544) (lf 8781388857392947822624) (lf 109960491499544) (lf 109960491499544)))) (node (node (node (lf 1597573) (lf 981890281211904064) (lf 101166881767472) (lf 1597573)) (node (lf 1892519) (lf 7527172400960118521908) (lf 1892519) (lf 1892519)) (node (lf 7047159881) (lf 1130493675550572552) (lf 7047159881) (lf 7047159881)) (node (lf 131407076245678) (lf 7453223270889304653832) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 95118293049477) (lf 126453166194790) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040452267) (lf 981886980462428218) (lf 16040452267) (lf 16040452267)) (node (lf 7583932489) (lf 1103492969312894996) (lf 7583932489) (lf 7583932489)) (node (lf 3162371) (lf 7453223273088327909388) (lf 3162371) (lf 3162371))) (node (node (lf 810733704834072708) (lf 1117009263874179096) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 16577257623) (lf 9150666034429723279432) (lf 16577257623) (lf 16577257623)) (node (lf 136903762026697) (lf 1130512368859136032) (lf 136903762026697) (lf 136903762026697)) (node (lf 3211569) (lf 7453205264187376533526) (lf 3211569) (lf 3211569))) (node (node (lf 1297089471455658008) (lf 981870487788011548) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 106115691323553) (lf 1117015860944044118) (lf 106115691323553) (lf 106115691323553)) (node (lf 134155788370084) (lf 1103503966308384816) (lf 134155788370084) (lf 134155788370084)) (node (lf 864776899690758172) (lf 8781559994178788212768) (lf 864776899690758172) (lf 864776899690758172)))) (node (node (node (lf 4630585349) (lf 112157300195339) (lf 118759604551748) (lf 4630585349)) (node (lf 101166882275464) (lf 8855392017465150701620) (lf 101166882275464) (lf 101166882275464)) (node (lf 99740291179273090748661770) (lf 1103500665089097736) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 811091) (lf 1071957875511640072) (lf 811091) (lf 811091))) (node (node (lf 1302667) (lf 1026906483658555416) (lf 1302667) (lf 1302667)) (node (lf 12953460909) (lf 8265060184905422045248) (lf 12953460909) (lf 12953460909)) (node (lf 14698569923) (lf 1103475377260806166) (lf 14698569923) (lf 14698569923)) (node (lf 3326217) (lf 7453340366678639755276) (lf 3326217) (lf 3326217))) (node (node (lf 18143619768329) (lf 1035953265466703896) (lf 18143619768329) (lf 18143619768329)) (node (lf 16711688377) (lf 1026932872340865100) (lf 16711688377) (lf 16711688377)) (node (lf 137453853434058) (lf 137999715696676) (lf 137453853434058) (lf 137453853434058)) (node (lf 3162439) (lf 8191246163922941165590) (lf 3162439) (lf 3162439))) (node (node (lf 1335331) (lf 136349911810076) (lf 1335331) (lf 1335331)) (node (lf 14161633475) (lf 9150612001129799385178) (lf 14161633475) (lf 14161633475)) (node (lf 135805726941351) (lf 138004682702958) (lf 135805726941351) (lf 135805726941351)) (node (lf 864785695783780396) (lf 7453376408669798318116) (lf 864785695783780396) (lf 864785695783780396)))) (node (node (node (lf 319495) (lf 123154631229526) (lf 122058139566174) (lf 319495)) (node (lf 1417261) (lf 123157382692916) (lf 1417261) (lf 1417261)) (node (lf 42336164282380) (lf 1130494775330652172) (lf 42336164282380) (lf 42336164282380)) (node (lf 1859795) (lf 999873891047030792) (lf 1859795) (lf 1859795))) (node (node (lf 1204243) (lf 1026919677798285336) (lf 1204243) (lf 1204243)) (node (lf 12148170915) (lf 136352327729216) (lf 12148170915) (lf 12148170915)) (node (lf 48934106488855) (lf 137998776467478) (lf 48934106488855) (lf 48934106488855)) (node (lf 3277077) (lf 1071938082556821524) (lf 3277077) (lf 3277077))) (node (node (lf 10404369013426299748362) (lf 7527046286976412385308) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 12685107373) (lf 1080980466318360660) (lf 12685107373) (lf 12685107373)) (node (lf 122610177917086) (lf 134701315031078) (lf 122610177917086) (lf 122610177917086)) (node (lf 3228009) (lf 891806189405683738) (lf 3228009) (lf 3228009))) (node (node (lf 1351717) (lf 112161729380396) (lf 1351717) (lf 1351717)) (node (lf 56630151028807) (lf 15033253984) (lf 56630151028807) (lf 56630151028807)) (node (lf 66527500738633) (lf 1103500669249847366) (lf 66527500738633) (lf 66527500738633)) (node (lf 864790093830291508) (lf 1071957877524906022) (lf 864790093830291508) (lf 864790093830291508))))) (node (node (node (node (lf 548869) (lf 1008908580441292858) (lf 909820588183814186) (lf 548869)) (node (lf 125906229502117) (lf 126455380754476) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259987013) (lf 16643981418) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129856929895) (lf 7453115184498247565320) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1400971) (lf 123154631311456) (lf 8781623067663315697738) (lf 1400971)) (node (lf 6936768500368374268044) (lf 8043681238323460374586) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040714443) (lf 1130493676355878932) (lf 16040714443) (lf 16040714443)) (node (lf 136905708437720) (lf 720652908340920332) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 46732801155093) (lf 13422362648) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857885867424645268) (lf 9150593976835685220424) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 66526963769429) (lf 1130493677161185312) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162407) (lf 972878684514615316) (lf 3162407) (lf 3162407))) (node (node (lf 12819112095) (lf 8412634117704157593628) (lf 12819112095) (lf 12819112095)) (node (lf 12819325087) (lf 1117009263874359380) (lf 12819325087) (lf 12819325087)) (node (lf 15369789603) (lf 134701583761450) (lf 15369789603) (lf 15369789603)) (node (lf 119856096296984) (lf 8781415878990712094752) (lf 119856096296984) (lf 119856096296984)))) (node (node (node (lf 1597575) (lf 105562445267008) (lf 909823886718697520) (lf 1597575)) (node (lf 11208532105) (lf 109963242962996) (lf 11208532105) (lf 11208532105)) (node (lf 14497161414) (lf 1103478674856214536) (lf 14497161414) (lf 14497161414)) (node (lf 7584210993) (lf 7969759126551875895304) (lf 7584210993) (lf 7584210993))) (node (node (lf 6346382602072256233604) (lf 131950724382826) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8781505959783715651750) (lf 123157785346106) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1513262256589733960) (lf 134700107366420) (lf 1513262256589733960) (lf 1513262256589733960)) (node (lf 3227907) (lf 828755799320117260) (lf 3227907) (lf 3227907))) (node (node (lf 7822230220957683957892) (lf 126450683002904) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1107986675349635222) (lf 954875278302806092) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 136354006204616) (lf 137999447556128) (lf 136354006204616) (lf 136354006204616)) (node (lf 3326257) (lf 8191102048734865047574) (lf 3326257) (lf 3326257))) (node (node (lf 123705863954589) (lf 9150593952646429409308) (lf 123705863954589) (lf 123705863954589)) (node (lf 869299194305118368) (lf 15301640278) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 61029942616135) (lf 1130534360165761072) (lf 61029942616135) (lf 61029942616135)) (node (lf 85771235803164) (lf 7453232293481722200100) (lf 85771235803164) (lf 85771235803164)))) (node (node (node (lf 2483200005) (lf 13690830859) (lf 909835988728627270) (lf 2483200005)) (node (lf 10994520700901422022666) (lf 1008905279020646452) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 120410282221763) (lf 134699302060040) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023669) (lf 972852292208853000) (lf 2023669) (lf 2023669))) (node (node (lf 1695879) (lf 1116978477548142616) (lf 1695879) (lf 1695879)) (node (lf 132504104607917) (lf 1116998268757917760) (lf 132504104607917) (lf 132504104607917)) (node (lf 48933972254741) (lf 134702523662358) (lf 48933972254741) (lf 48933972254741)) (node (lf 3260685) (lf 8191264172823892541452) (lf 3260685) (lf 3260685))) (node (node (lf 48930482233365) (lf 15301640216) (lf 48930482233365) (lf 48930482233365)) (node (lf 34638576050203) (lf 8855473095452583051340) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690034775) (lf 1103500666968145956) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293511) (lf 8781559988681230073878) (lf 3293511) (lf 3293511))) (node (node (lf 6644080675) (lf 9150395803058917769260) (lf 6644080675) (lf 6644080675)) (node (lf 46734412161093) (lf 1080983764853407834) (lf 46734412161093) (lf 46734412161093)) (node (lf 1071983720075411622) (lf 1130514569895690302) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 94567328825388) (lf 1071946878650482724) (lf 94567328825388) (lf 94567328825388)))) (node (node (node (lf 1368199) (lf 1106006) (lf 7453376422963449479230) (lf 1368199)) (node (lf 26941055082509) (lf 9150611980239078457396) (lf 26941055082509) (lf 26941055082509)) (node (lf 129756131049612) (lf 1130500272888872972) (lf 129756131049612) (lf 129756131049612)) (node (lf 2040053) (lf 5903624713299868942348) (lf 2040053) (lf 2040053))) (node (node (lf 3422740499) (lf 1116991671687872536) (lf 3422740499) (lf 3422740499)) (node (lf 1466515) (lf 9150503904843137646664) (lf 1466515) (lf 1466515)) (node (lf 65427317907527) (lf 137999715434522) (lf 65427317907527) (lf 65427317907527)) (node (lf 3277079) (lf 7969714097152671875092) (lf 3277079) (lf 3277079))) (node (node (lf 15944730714125) (lf 9150359765465805717532) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953559197) (lf 8486484175180238897236) (lf 12953559197) (lf 12953559197)) (node (lf 6510338081) (lf 1103492970520854566) (lf 6510338081) (lf 6510338081)) (node (lf 3244399) (lf 111063023042586) (lf 3244399) (lf 3244399))) (node (node (lf 55528894275589) (lf 9150539918246993887276) (lf 55528894275589) (lf 55528894275589)) (node (lf 56630687948871) (lf 8855473108646722584676) (lf 56630687948871) (lf 56630687948871)) (node (lf 13282196226605860028488) (lf 1103512763877933126) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 981883684142137396) (lf 8191246172719034187814) (lf 981883684142137396) (lf 981883684142137396))))) (node (node (node (node (lf 548875) (lf 102263910383674) (lf 7969903260431649685546) (lf 548875)) (node (lf 1368103) (lf 131952938975276) (lf 1368103) (lf 1368103)) (node (lf 4899528713) (lf 1103463281693196296) (lf 4899528713) (lf 4899528713)) (node (lf 1648379043718676558) (lf 828744803935240200) (lf 1648379043718676558) (lf 1648379043718676558))) (node (node (lf 42334217805837) (lf 125351439925259) (lf 1071978764487688286) (lf 42334217805837)) (node (lf 8707709974640019669132) (lf 9150539925943575281722) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1071978770998051014) (lf 1130500273425743892) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2056411) (lf 891789696731136012) (lf 2056411) (lf 2056411))) (node (node (lf 83418980840616371454885892) (lf 1117004865827602456) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12819308695) (lf 8855464086054305038408) (lf 12819308695) (lf 12819308695)) (node (lf 66526426865689) (lf 1130496975696117792) (lf 66526426865689) (lf 66526426865689)) (node (lf 3309863) (lf 7453340371076686266388) (lf 3309863) (lf 3309863))) (node (node (lf 14966841503) (lf 954848890023739420) (lf 14966841503) (lf 14966841503)) (node (lf 4362584112) (lf 136353669906516) (lf 4362584112) (lf 4362584112)) (node (lf 1876069) (lf 138001058758704) (lf 1876069) (lf 1876069)) (node (lf 7113736203) (lf 999900283084193824) (lf 7113736203) (lf 7113736203)))) (node (node (node (lf 1335443) (lf 1026930672914726923) (lf 8781560002974881234992) (lf 1335443)) (node (lf 12416589989) (lf 9150503893848021368884) (lf 12416589989) (lf 12416589989)) (node (lf 118760746303624) (lf 1103486371437723656) (lf 118760746303624) (lf 118760746303624)) (node (lf 16175186156) (lf 7453277314084833198088) (lf 16175186156) (lf 16175186156))) (node (node (lf 7527046286980775231620) (lf 16107044871) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 167133284016172) (lf 8855473085556978401338) (lf 167133284016172) (lf 167133284016172)) (node (lf 1513271053890715720) (lf 134700240945174) (lf 1513271053890715720) (lf 1513271053890715720)) (node (lf 3318163) (lf 7453277316283856453644) (lf 3318163) (lf 3318163))) (node (node (lf 10256777027746147745798) (lf 1035947767908483096) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1515701) (lf 1035940071327055948) (lf 1515701) (lf 1515701)) (node (lf 52232909840411) (lf 1103475378200330276) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277119) (lf 909828289865531414) (lf 3277119) (lf 3277119))) (node (node (lf 123708011454621) (lf 125354795368476) (lf 123708011454621) (lf 123708011454621)) (node (lf 1597507) (lf 136347495776342) (lf 1597507) (lf 1597507)) (node (lf 61029808365639) (lf 138001998348358) (lf 61029808365639) (lf 61029808365639)) (node (lf 1035913685531148316) (lf 7453277329477995986980) (lf 1035913685531148316) (lf 1035913685531148316)))) (node (node (node (lf 10000343173) (lf 1026937269984591883) (lf 1071965575314260038) (lf 10000343173)) (node (lf 102816082665643) (lf 1080962874132316212) (lf 102816082665643) (lf 102816082665643)) (node (lf 981897982156300426) (lf 1103463281961631756) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2007219) (lf 7969885227341442498568) (lf 2007219) (lf 2007219))) (node (node (lf 7600842271574581133446) (lf 1035922479140667416) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16174686353) (lf 9150593972437638709312) (lf 16174686353) (lf 16174686353)) (node (lf 48384216432660) (lf 137998776172566) (lf 48384216432660) (lf 48384216432660)) (node (lf 3211535) (lf 999876090070286348) (lf 3211535) (lf 3211535))) (node (node (lf 396334361072533512) (lf 15435874328) (lf 396334361072533512) (lf 396334361072533512)) (node (lf 105015911276715) (lf 13691076684) (lf 105015911276715) (lf 105015911276715)) (node (lf 1576312102422495310) (lf 1103512761596231716) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 3178833) (lf 909815090625380378) (lf 3178833) (lf 3178833))) (node (node (lf 11208532131) (lf 8043618180232095678508) (lf 11208532131) (lf 11208532131)) (node (lf 46734412128261) (lf 131956025983066) (lf 46734412128261) (lf 46734412128261)) (node (lf 62129454243941) (lf 134703462531140) (lf 62129454243941) (lf 62129454243941)) (node (lf 94565113888779) (lf 7453277330577507614758) (lf 94565113888779) (lf 94565113888779)))) (node (node (node (lf 9740205143286557491204) (lf 1026940571136852058) (lf 8781560010671462629438) (lf 9740205143286557491204)) (node (lf 26391299260428) (lf 126455917625396) (lf 26391299260428) (lf 26391299260428)) (node (lf 647243) (lf 137998105083916) (lf 647243) (lf 647243)) (node (lf 2023543) (lf 6493920523659648335884) (lf 2023543) (lf 2023543))) (node (node (lf 14161191059) (lf 1116994970222805016) (lf 14161191059) (lf 14161191059)) (node (lf 3557179428) (lf 8855392028460266979400) (lf 3557179428) (lf 3557179428)) (node (lf 1777753) (lf 16443179034) (lf 1777753) (lf 1777753)) (node (lf 3195163) (lf 828752501322055700) (lf 3195163) (lf 3195163))) (node (node (lf 15944663597068) (lf 8412526031313100505116) (lf 15944663597068) (lf 15944663597068)) (node (lf 7084401006900703232156) (lf 119860995244116) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15101313240) (lf 137999850209318) (lf 15101313240) (lf 15101313240)) (node (lf 3187075) (lf 909831583300042778) (lf 3187075) (lf 3187075))) (node (node (lf 11611185315) (lf 1116987273641639980) (lf 11611185315) (lf 11611185315)) (node (lf 98531217821735768159698950) (lf 1117018059967381604) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 60480320979018) (lf 138002266128458) (lf 60480320979018) (lf 60480320979018)) (node (lf 1035926879670681652) (lf 8781559997477323096102) (lf 1035926879670681652) (lf 1035926879670681652))))) (node (node (node (node (lf 77978150488493595035746308) (lf 900825487919087680) (lf 8191327239711350259754) (lf 77978150488493595035746308)) (node (lf 1324114368157466630) (lf 837768493851426868) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 4899512329) (lf 137997836304392) (lf 4899512329) (lf 4899512329)) (node (lf 131957436235950) (lf 765686706262458376) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 9887797121271134789642) (lf 1117018061242564708) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 12819243183) (lf 102261695627322) (lf 12819243183) (lf 12819243183)) (node (lf 6510207049) (lf 134700107071508) (lf 6510207049) (lf 6510207049)) (node (lf 2007277) (lf 6272613637970259607564) (lf 2007277) (lf 2007277))) (node (node (lf 99516339626117) (lf 1026937269984591896) (lf 99516339626117) (lf 99516339626117)) (node (lf 12819259543) (lf 126457259802696) (lf 12819259543) (lf 12819259543)) (node (lf 66526426767385) (lf 138001058627616) (lf 66526426767385) (lf 66526426767385)) (node (lf 3244331) (lf 909808495569223700) (lf 3244331) (lf 3244331))) (node (node (lf 53328528777241) (lf 1026906483659030556) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115691421873) (lf 14630469718) (lf 106115691421873) (lf 106115691421873)) (node (lf 57181383442468) (lf 1130512369932877872) (lf 57181383442468) (lf 57181383442468)) (node (lf 1138712) (lf 909815090625675296) (lf 1138712) (lf 1138712)))) (node (node (node (lf 1089541) (lf 954875280517398604) (lf 909831590682116158) (lf 1089541)) (node (lf 828759099600830600) (lf 8265096207105371308084) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 50032947060803) (lf 1103490769484300296) (lf 50032947060803) (lf 50032947060803)) (node (lf 16175169712) (lf 909828288926007304) (lf 16175169712) (lf 16175169712))) (node (node (lf 1187975) (lf 16643981323) (lf 1187975) (lf 1187975)) (node (lf 11879702701) (lf 9150666026733141884986) (lf 11879702701) (lf 11879702701)) (node (lf 6107619411) (lf 1103472078725873686) (lf 6107619411) (lf 6107619411)) (node (lf 3211529) (lf 972878683977744396) (lf 3211529) (lf 3211529))) (node (node (lf 86871553228934) (lf 1035951066443415576) (lf 86871553228934) (lf 86871553228934)) (node (lf 2039993) (lf 1008918473831350348) (lf 2039993) (lf 2039993)) (node (lf 51683154018330) (lf 134702523777060) (lf 51683154018330) (lf 51683154018330)) (node (lf 3195205) (lf 7453340372176197894166) (lf 3195205) (lf 3195205))) (node (node (lf 1008911880453079196) (lf 1116978477548781596) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 6644359235) (lf 16643981398) (lf 6644359235) (lf 6644359235)) (node (lf 61029808136231) (lf 138003608961118) (lf 61029808136231) (lf 61029808136231)) (node (lf 1116978478823964700) (lf 999900283352629284) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 11074183301) (lf 1080980468130512980) (lf 1071967774337515594) (lf 11074183301)) (node (lf 783720904639398026) (lf 981883681927544884) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5167996997) (lf 1130491476795719692) (lf 5167996997) (lf 5167996997)) (node (lf 2023603) (lf 909801898499457032) (lf 2023603) (lf 2023603))) (node (node (lf 10805715081) (lf 900818886352863256) (lf 10805715081) (lf 10805715081)) (node (lf 3959857203) (lf 1116998268758081600) (lf 3959857203) (lf 3959857203)) (node (lf 134154714497172) (lf 1130514567211335702) (lf 134154714497172) (lf 134154714497172)) (node (lf 3326223) (lf 765693303332225044) (lf 3326223) (lf 3326223))) (node (node (lf 50031738707987) (lf 1117024657037197336) (lf 50031738707987) (lf 50031738707987)) (node (lf 1126003273486450858) (lf 1008922871206690900) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1008928926708908190) (lf 134702523793446) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3342673) (lf 909817289648668698) (lf 3342673) (lf 3342673))) (node (node (lf 11476983971) (lf 9150485875051465343020) (lf 11476983971) (lf 11476983971)) (node (lf 97926681115943860034904068) (lf 125359358771296) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 62129454243913) (lf 138003608223812) (lf 62129454243913) (lf 62129454243913)) (node (lf 1116987274916986924) (lf 909828290939273254) (lf 1116987274916986924) (lf 1116987274916986924)))) (node (node (node (lf 13490004101) (lf 1080983766665396314) (lf 999917870841004100) (lf 13490004101)) (node (lf 95119232770189) (lf 131953475846196) (lf 95119232770189) (lf 95119232770189)) (node (lf 5302214727) (lf 1103500665357533196) (lf 5302214727) (lf 5302214727)) (node (lf 16712130791) (lf 7305577262904345001996) (lf 16712130791) (lf 16712130791))) (node (node (lf 1220629) (lf 12885426200) (lf 1220629) (lf 1220629)) (node (lf 99517816152213) (lf 1026930672914841672) (lf 99517816152213) (lf 99517816152213)) (node (lf 48934106603545) (lf 138001997414426) (lf 48934106603545) (lf 48934106603545)) (node (lf 3178785) (lf 828755799856988180) (lf 3178785) (lf 3178785))) (node (node (lf 103914654638221) (lf 98966515908636) (lf 103914654638221) (lf 103914654638221)) (node (lf 21341143103) (lf 8486529211176512684116) (lf 21341143103) (lf 21341143103)) (node (lf 15101264032) (lf 1130500274902138922) (lf 15101264032) (lf 15101264032)) (node (lf 94567328481304) (lf 111057654333466) (lf 94567328481304) (lf 94567328481304))) (node (node (lf 125906229436579) (lf 1008900881645305900) (lf 125906229436579) (lf 125906229436579)) (node (lf 927851487757353094) (lf 1080990361923174502) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 16175177957) (lf 1103512765085892696) (lf 16175177957) (lf 16175177957)) (node (lf 1116991672963498036) (lf 7453277332776530870314) (lf 1116991672963498036) (lf 1116991672963498036)))))) (node (node (node (node (node (lf 90117) (lf 954865384912748602) (lf 101166479114282) (lf 90117)) (node (lf 15369412773) (lf 125355869110316) (lf 15369412773) (lf 15369412773)) (node (lf 1646665) (lf 136354877866086) (lf 1646665) (lf 1646665)) (node (lf 15906480301) (lf 138004682096744) (lf 15906480301) (lf 15906480301))) (node (node (lf 352267) (lf 1026943869671735392) (lf 8781650087062056714310) (lf 352267)) (node (lf 130304007577741) (lf 9150449853951027707962) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449862223) (lf 1130485979774369812) (lf 7449862223) (lf 7449862223)) (node (lf 8121139304) (lf 8781316788803793485836) (lf 8121139304) (lf 8121139304))) (node (node (lf 29139004497941) (lf 1035937872303685656) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002857885867424759956) (lf 8855419050058031251528) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106505241) (lf 16845176858) (lf 48934106505241) (lf 48934106505241)) (node (lf 3178789) (lf 101165002424340) (lf 3178789) (lf 3178789))) (node (node (lf 103364630315148) (lf 105563585773596) (lf 103364630315148) (lf 103364630315148)) (node (lf 12953575599) (lf 8855473099850629562452) (lf 12953575599) (lf 12953575599)) (node (lf 7181492323) (lf 1103492970789290026) (lf 7181492323) (lf 7181492323)) (node (lf 112159514787864) (lf 828753601639006240) (lf 112159514787864) (lf 112159514787864)))) (node (node (node (lf 1138823) (lf 1026926277485690944) (lf 1071957878195994672) (lf 1138823)) (node (lf 15503581351) (lf 7822320306140008218676) (lf 15503581351) (lf 15503581351)) (node (lf 5973286921) (lf 1103473177297993736) (lf 5973286921) (lf 5973286921)) (node (lf 1974385) (lf 828753600028393480) (lf 1974385) (lf 1974385))) (node (node (lf 112710479093893) (lf 15435874315) (lf 112710479093893) (lf 112710479093893)) (node (lf 12819226791) (lf 8855419042361449857082) (lf 12819226791) (lf 12819226791)) (node (lf 7584096333) (lf 1130514567077117972) (lf 7584096333) (lf 7584096333)) (node (lf 3187075) (lf 738667311682322444) (lf 3187075) (lf 3187075))) (node (node (lf 954848892909928580) (lf 14227767320) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 855785096216887446) (lf 131954818023496) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 136904298930377) (lf 1130514567882424352) (lf 136904298930377) (lf 136904298930377)) (node (lf 3244337) (lf 7453223278585886048278) (lf 3244337) (lf 3244337))) (node (node (lf 1297089473536073756) (lf 9150566931048665137180) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 106115557105825) (lf 15033172054) (lf 106115557105825) (lf 106115557105825)) (node (lf 1099008066820260004) (lf 1130525564072607792) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 900805696709787676) (lf 999887085186564128) (lf 900805696709787676) (lf 900805696709787676)))) (node (node (node (lf 1409392645) (lf 112159515033676) (lf 122058139484228) (lf 1409392645)) (node (lf 101166882259080) (lf 9150539922645040398388) (lf 101166882259080) (lf 101166882259080)) (node (lf 99740291233317385855918090) (lf 1130522262853320712) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 811059) (lf 7453340364479616499720) (lf 811059) (lf 811059))) (node (node (lf 1433739) (lf 1035913683047514136) (lf 1433739) (lf 1433739)) (node (lf 11879686289) (lf 112163071557696) (lf 11879686289) (lf 11879686289)) (node (lf 14698569875) (lf 1130496975025029142) (lf 14698569875) (lf 14698569875)) (node (lf 3178765) (lf 909804095509397516) (lf 3178765) (lf 3178765))) (node (node (lf 48930482233367) (lf 125351439925272) (lf 48930482233367) (lf 48930482233367)) (node (lf 1531963) (lf 8855464088253328293964) (lf 1531963) (lf 1531963)) (node (lf 137453652033738) (lf 1103490771363348516) (lf 137453652033738) (lf 137453652033738)) (node (lf 3211591) (lf 7969903249436533407766) (lf 3211591) (lf 3211591))) (node (node (lf 2617548835) (lf 7527082324569524437036) (lf 2617548835) (lf 2617548835)) (node (lf 15235375299) (lf 125358956118106) (lf 15235375299) (lf 15235375299)) (node (lf 131407143297191) (lf 138001460527166) (lf 131407143297191) (lf 131407143297191)) (node (lf 900814492802809900) (lf 8191264186018032074788) (lf 900814492802809900) (lf 900814492802809900)))) (node (node (node (lf 581639) (lf 7114244107) (lf 1071978769453793374) (lf 581639)) (node (lf 26941055131685) (lf 8486529193584326639668) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886871693) (lf 1103475376589717516) (lf 130305886871693) (lf 130305886871693)) (node (lf 1859763) (lf 1071931485487693832) (lf 1859763) (lf 1859763))) (node (node (lf 1543675923) (lf 1035926877187244056) (lf 1543675923) (lf 1543675923)) (node (lf 12148170899) (lf 918844280918343752) (lf 12148170899) (lf 12148170899)) (node (lf 52232641470535) (lf 1130534358420930582) (lf 52232641470535) (lf 52232641470535)) (node (lf 3162391) (lf 6272613642368306118676) (lf 3162391) (lf 3162391))) (node (node (lf 1286173) (lf 7822194192156302082076) (lf 1286173) (lf 1286173)) (node (lf 12685107357) (lf 1117009263874195540) (lf 12685107357) (lf 12685107357)) (node (lf 1843297) (lf 137999849914406) (lf 1843297) (lf 1843297)) (node (lf 3309929) (lf 909820588183601178) (lf 3309929) (lf 3309929))) (node (node (lf 29140078338083) (lf 954857684774584364) (lf 29140078338083) (lf 29140078338083)) (node (lf 56630687899719) (lf 9150666047623862812768) (lf 56630687899719) (lf 56630687899719)) (node (lf 66528037642313) (lf 1130525565549002822) (lf 66528037642313) (lf 66528037642313)) (node (lf 900818890849321012) (lf 7453340380972290916390) (lf 900818890849321012) (lf 900818890849321012))))) (node (node (node (node (lf 155655) (lf 1026922978950807610) (lf 972870983906525226) (lf 155655)) (node (lf 125905692565637) (lf 1116987273641803820) (lf 125905692565637) (lf 125905692565637)) (node (lf 40136939708425) (lf 136355548954736) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856929871) (lf 7969624018563054534664) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1663115) (lf 1080987065200279648) (lf 999917871512141912) (lf 1663115)) (node (lf 8707709976289488486564) (lf 8043699252721969889338) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14966972615) (lf 1103473178103300116) (lf 14966972615) (lf 14966972615)) (node (lf 136905708437688) (lf 747674506507796492) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 46732801187861) (lf 1008918473160097816) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819308723) (lf 123158724870216) (lf 12819308723) (lf 12819308723)) (node (lf 53332287332377) (lf 1103473178908606496) (lf 53332287332377) (lf 53332287332377)) (node (lf 3211559) (lf 999900282278887444) (lf 3211559) (lf 3211559))) (node (node (lf 14966595743) (lf 918820093004709916) (lf 14966595743) (lf 14966595743)) (node (lf 864796144299262110) (lf 14227947604) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15504007363) (lf 138000118644778) (lf 15504007363) (lf 15504007363)) (node (lf 123154631229464) (lf 7453277327278972731424) (lf 123154631229464) (lf 123154631229464)))) (node (node (node (lf 1204363) (lf 1080969473014235200) (lf 7453376415266868084784) (lf 1204363)) (node (lf 12416589991) (lf 7822338320538517733428) (lf 12416589991) (lf 12416589991)) (node (lf 118760746303624) (lf 1130500272620437512) (lf 118760746303624) (lf 118760746303624)) (node (lf 7584161841) (lf 8781415865796572561416) (lf 7584161841) (lf 7584161841))) (node (node (lf 7526974222789667537028) (lf 136348770959466) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1450033) (lf 9150611983537613340730) (lf 1450033) (lf 1450033)) (node (lf 1513271052682756168) (lf 137998642249748) (lf 1513271052682756168) (lf 1513271052682756168)) (node (lf 3252619) (lf 7305676342096147333132) (lf 3252619) (lf 3252619))) (node (node (lf 954862087519248516) (lf 131948912230424) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1107989974287171734) (lf 8855392030659290234956) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 136354476007624) (lf 1130534359092019232) (lf 136354476007624) (lf 136354476007624)) (node (lf 3162431) (lf 7453250300183650320406) (lf 3162431) (lf 3162431))) (node (node (lf 123708011454623) (lf 123155772080156) (lf 123708011454623) (lf 123708011454623)) (node (lf 869299194305052832) (lf 126450951569494) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 61029942616103) (lf 138001461477438) (lf 61029942616103) (lf 61029942616103)) (node (lf 981870490002604060) (lf 828755800930730020) (lf 981870490002604060) (lf 981870490002604060)))) (node (node (node (lf 4630683653) (lf 13691347020) (lf 972886383511928902) (lf 4630683653)) (node (lf 10994736873683535806474) (lf 1026919677798563892) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 120410416439491) (lf 137997836943368) (lf 120410416439491) (lf 120410416439491)) (node (lf 2056437) (lf 74773770567688) (lf 2056437) (lf 2056437))) (node (node (lf 1433759) (lf 10469212184) (lf 1433759) (lf 1433759)) (node (lf 132503030833297) (lf 12885606464) (lf 132503030833297) (lf 132503030833297)) (node (lf 48384216547396) (lf 138001058545686) (lf 48384216547396) (lf 48384216547396)) (node (lf 3293453) (lf 909804097522712588) (lf 3293453) (lf 3293453))) (node (node (lf 48929945329673) (lf 126450951569432) (lf 48929945329673) (lf 48929945329673)) (node (lf 32439015923739) (lf 9150621000632472748108) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332690034767) (lf 1130525563267301412) (lf 53332690034767) (lf 53332690034767)) (node (lf 3342663) (lf 8191327228716233981974) (lf 3342663) (lf 3342663))) (node (node (lf 2886000675) (lf 98967589650476) (lf 2886000675) (lf 2886000675)) (node (lf 55530505183301) (lf 1117012562409242714) (lf 55530505183301) (lf 55530505183301)) (node (lf 1108012517094375590) (lf 1130525565012131902) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 981879282806915083) (lf 828755801064947750) (lf 981879282806915083) (lf 981879282806915083)))) (node (node (node (lf 1630343) (lf 704523) (lf 7969903271426765963326) (lf 1630343)) (node (lf 26391299309604) (lf 125356405981236) (lf 26391299309604) (lf 26391299309604)) (node (lf 129756131049612) (lf 134702523580428) (lf 129756131049612) (lf 129756131049612)) (node (lf 2007269) (lf 6051198665889813790732) (lf 2007269) (lf 2007269))) (node (node (lf 5570256915) (lf 12080021528) (lf 5570256915) (lf 5570256915)) (node (lf 12550824099) (lf 112163608428616) (lf 12550824099) (lf 12550824099)) (node (lf 52232641372183) (lf 137999849668634) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293463) (lf 8191075026037589147668) (lf 3293463) (lf 3293463))) (node (node (lf 18143888187405) (lf 94568469331996) (lf 18143888187405) (lf 18143888187405)) (node (lf 12685058221) (lf 981901274113589332) (lf 12685058221) (lf 12685058221)) (node (lf 6510288929) (lf 1130514568285077542) (lf 6510288929) (lf 6510288929)) (node (lf 3285391) (lf 118759604551706) (lf 3285391) (lf 3285391))) (node (node (lf 10773132750418740527108) (lf 116559775957036) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 98530627489893313900199942) (lf 9150621013826612281444) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61030076801099) (lf 1130534361642156102) (lf 61030076801099) (lf 61030076801099)) (node (lf 1008905281906409524) (lf 7969903258232626429990) (lf 1008905281906409524) (lf 1008905281906409524))))) (node (node (node (node (lf 286739) (lf 1080966174479351866) (lf 8191264189316566958122) (lf 286739)) (node (lf 161630826807302) (lf 136350985551916) (lf 161630826807302) (lf 161630826807302)) (node (lf 57729259986953) (lf 1130484879457419272) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507192058063) (lf 7305586267904576503816) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 9887652997285959254020) (lf 125353654567012) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 8707709976289488437388) (lf 981886979388653626) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5302231113) (lf 134702523645972) (lf 5302231113) (lf 5302231113)) (node (lf 2056379) (lf 909804095509053452) (lf 2056379) (lf 2056379))) (node (node (lf 99516339626131) (lf 13690830872) (lf 99516339626131) (lf 99516339626131)) (node (lf 12416508055) (lf 9150611991234194735176) (lf 12416508055) (lf 12416508055)) (node (lf 66526963769417) (lf 1103478676466827296) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326247) (lf 909808493555908628) (lf 3326247) (lf 3326247))) (node (node (lf 999903581619609750) (lf 8855392004271011168284) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 4362584096) (lf 1008926169741606998) (lf 4362584096) (lf 4362584096)) (node (lf 55531981545509) (lf 1130507971886301232) (lf 55531981545509) (lf 55531981545509)) (node (lf 9329000472) (lf 101165808025632) (lf 9329000472) (lf 9329000472)))) (node (node (node (lf 1597587) (lf 1035937874786959432) (lf 8191327243009885143088) (lf 1597587)) (node (lf 11879620745) (lf 112162266251316) (lf 11879620745) (lf 11879620745)) (node (lf 14497161352) (lf 1130507969201946632) (lf 14497161352) (lf 14497161352)) (node (lf 132507124990128) (lf 7969786148149640167432) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 647179) (lf 16107266160) (lf 647179) (lf 647179)) (node (lf 1369155863667154988) (lf 126456320278586) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 1728595) (lf 137998775828502) (lf 1728595) (lf 1728595)) (node (lf 3326211) (lf 792710507210866700) (lf 3326211) (lf 3326211))) (node (node (lf 10256777027746147745798) (lf 1117012562409111576) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 16711622837) (lf 13690912844) (lf 16711622837) (lf 16711622837)) (node (lf 50033349713947) (lf 1130496975964553252) (lf 50033349713947) (lf 50033349713947)) (node (lf 3309887) (lf 972878684648833046) (lf 3309887) (lf 3309887))) (node (node (lf 123708011454609) (lf 1035913683316555804) (lf 123708011454609) (lf 123708011454609)) (node (lf 4765294659) (lf 868438) (lf 4765294659) (lf 4765294659)) (node (lf 61029808365607) (lf 134703731900490) (lf 61029808365607) (lf 61029808365607)) (node (lf 85769020735499) (lf 792723701350400036) (lf 85769020735499) (lf 85769020735499)))) (node (node (node (lf 11074084997) (lf 1026937272601968724) (lf 972888582535184458) (lf 11074084997)) (node (lf 102815948431523) (lf 1116991671688151092) (lf 102815948431523) (lf 102815948431523)) (node (lf 981896882577490058) (lf 1130484879725854732) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2056439) (lf 891787499989942280) (lf 2056439) (lf 2056439))) (node (node (lf 9731940489) (lf 94565113888792) (lf 9731940489) (lf 9731940489)) (node (lf 132504104607889) (lf 123158187999296) (lf 132504104607889) (lf 132504104607889)) (node (lf 119311307530389) (lf 1103490770423824406) (lf 119311307530389) (lf 119311307530389)) (node (lf 3244303) (lf 1071933684510949388) (lf 3244303) (lf 3244303))) (node (node (lf 32437539397651) (lf 131948912394264) (lf 32437539397651) (lf 32437539397651)) (node (lf 9224227824150620029098) (lf 9150666036628746534988) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123710025195727) (lf 1130534359360454692) (lf 123710025195727) (lf 123710025195727)) (node (lf 3211601) (lf 972865486348091418) (lf 3211601) (lf 3211601))) (node (node (lf 11476967587) (lf 9150422824656682041388) (lf 11476967587) (lf 11476967587)) (node (lf 97926090784102505085681668) (lf 136354072559706) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 66527500755045) (lf 138001997414468) (lf 66527500755045) (lf 66527500755045)) (node (lf 94567328989228) (lf 855785095410728998) (lf 94567328989228) (lf 94567328989228)))) (node (node (node (lf 1188989884648439812) (lf 1035947770391609434) (lf 972886377069330500) (lf 1188989884648439812)) (node (lf 97318390292645) (lf 1116991671688314932) (lf 97318390292645) (lf 97318390292645)) (node (lf 647239) (lf 1103490769752735756) (lf 647239) (lf 647239)) (node (lf 8121147495) (lf 828743704692031500) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013723795) (lf 12482723864) (lf 12013723795) (lf 12013723795)) (node (lf 3557179412) (lf 9150539933640156676168) (lf 3557179412) (lf 3557179412)) (node (lf 53332287348821) (lf 16845832218) (lf 53332287348821) (lf 53332287348821)) (node (lf 3244315) (lf 7453223277486374420500) (lf 3244315) (lf 3244315))) (node (node (lf 17594132365324) (lf 810733701947621404) (lf 17594132365324) (lf 17594132365324)) (node (lf 1564735) (lf 1008922871877861460) (lf 1564735) (lf 1564735)) (node (lf 123709958062240) (lf 1103512761730449446) (lf 123709958062240) (lf 123709958062240)) (node (lf 3219847) (lf 111055641018394) (lf 3219847) (lf 3219847))) (node (node (lf 12148056227) (lf 11543429164) (lf 12148056227) (lf 12148056227)) (node (lf 113812943986883) (lf 15301689444) (lf 113812943986883) (lf 113812943986883)) (node (lf 60480320978986) (lf 1130534361910591562) (lf 60480320978986) (lf 60480320978986)) (node (lf 98965375500340) (lf 999890383721447462) (lf 98965375500340) (lf 98965375500340))))) (node (node (node (node (lf 1138821) (lf 918839886428602432) (lf 1071950177185366058) (lf 1138821)) (node (lf 1368227) (lf 9150422829054728552500) (lf 1368227) (lf 1368227)) (node (lf 57730333745221) (lf 1103469878763061256) (lf 57730333745221) (lf 57730333745221)) (node (lf 1080995317645164718) (lf 909801896485797896) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 95118293082253) (lf 15301640203) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040468655) (lf 12482953274) (lf 16040468655) (lf 16040468655)) (node (lf 7583948873) (lf 137998641954836) (lf 7583948873) (lf 7583948873)) (node (lf 2007229) (lf 828750301761896460) (lf 2007229) (lf 2007229))) (node (node (lf 117108525670533) (lf 1035944469373550616) (lf 117108525670533) (lf 117108525670533)) (node (lf 12819161239) (lf 1080973869248757832) (lf 12819161239) (lf 12819161239)) (node (lf 103971162662587912732344344) (lf 1130507970812559392) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3260715) (lf 8781559987581718446100) (lf 3260715) (lf 3260715))) (node (node (lf 53330676293661) (lf 85769021210652) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691421857) (lf 1026943867054456918) (lf 106115691421857) (lf 106115691421857)) (node (lf 55531914428452) (lf 1103492971191943216) (lf 55531914428452) (lf 55531914428452)) (node (lf 774704907143184412) (lf 1071944679626932256) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 872488965) (lf 981896878281670732) (lf 972881985465417790) (lf 872488965)) (node (lf 101166882275492) (lf 8412670159695316156468) (lf 101166882275492) (lf 101166882275492)) (node (lf 58829979623499) (lf 1130512367248523272) (lf 58829979623499) (lf 58829979623499)) (node (lf 974947) (lf 972878683709308936) (lf 974947) (lf 974947))) (node (node (lf 1302673) (lf 16644137080) (lf 1302673) (lf 1302673)) (node (lf 106114751783085) (lf 131953878499386) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698586323) (lf 1130493676490096662) (lf 14698586323) (lf 14698586323)) (node (lf 3227913) (lf 999900281742016524) (lf 3227913) (lf 3227913))) (node (node (lf 18143619768341) (lf 1080987063388209176) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953526453) (lf 9150593979034708475980) (lf 12953526453) (lf 12953526453)) (node (lf 50033282596890) (lf 138001058660388) (lf 50033282596890) (lf 50033282596890)) (node (lf 3227973) (lf 909809593067536406) (lf 3227973) (lf 3227973))) (node (node (lf 8265006124671624773776) (lf 10469851164) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 13624729795) (lf 8486511200076538052698) (lf 13624729795) (lf 13624729795)) (node (lf 131407143526599) (lf 16443179112) (lf 131407143526599) (lf 131407143526599)) (node (lf 10470121500) (lf 101166076461092) (lf 10470121500) (lf 10470121500)))) (node (node (node (lf 738671712145571973) (lf 14227767303) (lf 999917876880851032) (lf 738671712145571973)) (node (lf 837765199746654346) (lf 9150566944242804670516) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 5167996941) (lf 1103472078054785036) (lf 5167996941) (lf 5167996941)) (node (lf 2056419) (lf 8781559980984648679432) (lf 2056419) (lf 2056419))) (node (node (lf 11879456905) (lf 954862082686615576) (lf 11879456905) (lf 11879456905)) (node (lf 3557187619) (lf 12885770304) (lf 3557187619) (lf 3557187619)) (node (lf 134154915848340) (lf 1103500666028621846) (lf 134154915848340) (lf 134154915848340)) (node (lf 3178773) (lf 101165002080276) (lf 3178773) (lf 3178773))) (node (node (lf 10404224881745549475850) (lf 16107044888) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 1126004372998078634) (lf 1026937269984608340) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 123160269373598) (lf 138001058676774) (lf 123160269373598) (lf 123160269373598)) (node (lf 3342681) (lf 101166210138138) (lf 3342681) (lf 3342681))) (node (node (lf 12013887651) (lf 8043699245025388494892) (lf 12013887651) (lf 12013887651)) (node (lf 1630279) (lf 126458870415456) (lf 1630279) (lf 1630279)) (node (lf 66527500755017) (lf 16442523716) (lf 66527500755017) (lf 66527500755017)) (node (lf 11543085063) (lf 972878685722574886) (lf 11543085063) (lf 11543085063)))) (node (node (node (lf 13490069641) (lf 1117012563684425818) (lf 118754235842628) (lf 13490069641)) (node (lf 103915460059277) (lf 136351522422836) (lf 103915460059277) (lf 103915460059277)) (node (lf 6375989323) (lf 1130525561656688652) (lf 6375989323) (lf 6375989323)) (node (lf 2040055) (lf 7453151215494289850380) (lf 2040055) (lf 2040055))) (node (node (lf 29138736029715) (lf 918844280247222296) (lf 29138736029715) (lf 29138736029715)) (node (lf 103916265447573) (lf 1035937872303800392) (lf 103916265447573) (lf 103916265447573)) (node (lf 53332287348809) (lf 134703730999322) (lf 53332287348809) (lf 53332287348809)) (node (lf 3211553) (lf 7453250299084138692628) (lf 3211553) (lf 3211553))) (node (node (lf 103914386137229) (lf 7527109337371195686940) (lf 103914386137229) (lf 103914386137229)) (node (lf 21341134906) (lf 1026937270387376212) (lf 21341134906) (lf 21341134906)) (node (lf 1859683) (lf 138001058709546) (lf 1859683) (lf 1859683)) (node (lf 98965375057944) (lf 999917870841004058) (lf 98965375057944) (lf 98965375057944))) (node (node (lf 12148121765) (lf 9150593961442522431532) (lf 12148121765) (lf 12148121765)) (node (lf 8486430125394151096454) (lf 1117019159479009382) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175177933) (lf 134705073422430) (lf 16175177933) (lf 16175177933)) (node (lf 12080021515) (lf 792726999885283370) (lf 12080021515) (lf 12080021515)))))) (node (node (node (node (node (lf 155653) (lf 102263910219834) (lf 1071957877793341482) (lf 155653)) (node (lf 15369281669) (lf 8855473077860397006892) (lf 15369281669) (lf 15369281669)) (node (lf 4899528773) (lf 1117024657037197418) (lf 4899528773) (lf 4899528773)) (node (lf 1080994217999302828) (lf 5460866824533992112136) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 614411) (lf 123154362876000) (lf 1071965570348154950) (lf 614411)) (node (lf 103915460010125) (lf 105565599039546) (lf 103915460010125) (lf 103915460010125)) (node (lf 13893198023) (lf 1130491477332590612) (lf 13893198023) (lf 13893198023)) (node (lf 8121139288) (lf 675616914483101708) (lf 8121139288) (lf 8121139288))) (node (node (lf 46731190542357) (lf 1080973869248479256) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002839869819446395028) (lf 119860189937736) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526426882073) (lf 138004682096666) (lf 66526426882073) (lf 66526426882073)) (node (lf 3195173) (lf 891813891221798932) (lf 3195173) (lf 3195173))) (node (node (lf 846764701413179532) (lf 109961632350236) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12953575583) (lf 9150621005030519259220) (lf 12953575583) (lf 12953575583)) (node (lf 15504023779) (lf 1130514568553513002) (lf 15504023779) (lf 15504023779)) (node (lf 116557561364504) (lf 7453232291282698944544) (lf 116557561364504) (lf 116557561364504)))) (node (node (node (lf 1204359) (lf 1035933476740448320) (lf 7453340386469849055280) (lf 1204359)) (node (lf 11879637157) (lf 900818887292551220) (lf 11879637157) (lf 11879637157)) (node (lf 7047028745) (lf 1130494775062216712) (lf 7047028745) (lf 7047028745)) (node (lf 7584211049) (lf 7453232278088559411208) (lf 7584211049) (lf 7584211049))) (node (node (lf 112711552835717) (lf 131948912394247) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040452263) (lf 119859250413626) (lf 16040452263) (lf 16040452263)) (node (lf 7584096329) (lf 1103500665894404116) (lf 7584096329) (lf 7584096329)) (node (lf 3195139) (lf 828753600296828940) (lf 3195139) (lf 3195139))) (node (node (lf 954862087519248530) (lf 123151745466392) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1107989974287270054) (lf 136352864600136) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 123159866671304) (lf 1130525562998865952) (lf 123159866671304) (lf 123159866671304)) (node (lf 3260721) (lf 828753600967917590) (lf 3260721) (lf 3260721))) (node (node (lf 1297089473536073752) (lf 119857237147676) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 106115288670369) (lf 125351439925334) (lf 106115288670369) (lf 106115288670369)) (node (lf 134156258156708) (lf 134701986414640) (lf 134156258156708) (lf 134156258156708)) (node (lf 918820095219302428) (lf 1071944679627227168) (lf 918820095219302428) (lf 918820095219302428)))) (node (node (node (lf 2483134469) (lf 1080976070084001868) (lf 12348883012) (lf 2483134469)) (node (lf 1400875) (lf 116560312827956) (lf 1400875) (lf 1400875)) (node (lf 99740291233317385788735498) (lf 1103503963624030216) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 679987) (lf 891787497708224520) (lf 679987) (lf 679987))) (node (node (lf 1695883) (lf 85769020735512) (lf 1695883) (lf 1695883)) (node (lf 16174686381) (lf 9150539929242110165056) (lf 16174686381) (lf 16174686381)) (node (lf 981901281160872082) (lf 1103478675795738646) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3195149) (lf 7453376395475658784780) (lf 3195149) (lf 3195149))) (node (node (lf 48929945346057) (lf 1080989262411497496) (lf 48929945346057) (lf 48929945346057)) (node (lf 34638576115755) (lf 9150611993433217990732) (lf 34638576115755) (lf 34638576115755)) (node (lf 1126021967331868874) (lf 1130512369127571492) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3227975) (lf 8191264178321450680342) (lf 3227975) (lf 3227975))) (node (node (lf 2885984291) (lf 8412526040109193527340) (lf 2885984291) (lf 2885984291)) (node (lf 1017928978064261315) (lf 8855473103149164445786) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 1108016365720846534) (lf 1130512370872401982) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 954857684640038923) (lf 909817291662245924) (lf 954857684640038923) (lf 954857684640038923)))) (node (node (node (lf 1122439) (lf 131950724382806) (lf 130854232637544) (lf 1122439)) (node (lf 26941055131661) (lf 1026919678201331764) (lf 26941055131661) (lf 26941055131661)) (node (lf 15839371466) (lf 1130496974353940492) (lf 15839371466) (lf 15839371466)) (node (lf 1728691) (lf 5534689831825006821388) (lf 1728691) (lf 1728691))) (node (node (lf 1812111379) (lf 98963160465432) (lf 1812111379) (lf 1812111379)) (node (lf 1532083) (lf 8412634141893413404744) (lf 1532083) (lf 1532083)) (node (lf 52232641470487) (lf 134700912082970) (lf 52232641470487) (lf 52232641470487)) (node (lf 3211543) (lf 828750302298767380) (lf 3211543) (lf 3211543))) (node (node (lf 18143888236565) (lf 8412490002516081475612) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953559221) (lf 14227783764) (lf 12953559221) (lf 12953559221)) (node (lf 6510338137) (lf 1103490771497566246) (lf 6510338137) (lf 6510338137)) (node (lf 3342697) (lf 93465468026906) (lf 3342697) (lf 3342697))) (node (node (lf 55528894275619) (lf 8043735273822407524396) (lf 55528894275619) (lf 55528894275619)) (node (lf 56630151012419) (lf 131956428636256) (lf 56630151012419) (lf 56630151012419)) (node (lf 13282160193960349040712) (lf 134703462809670) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 918833289358835764) (lf 909818389160558630) (lf 918833289358835764) (lf 918833289358835764))))) (node (node (node (node (lf 286727) (lf 1035930178205564986) (lf 7453376411968333201450) (lf 286727)) (node (lf 125906229436549) (lf 11543593004) (lf 125906229436549) (lf 125906229436549)) (node (lf 5973286983) (lf 1103458883646619656) (lf 5973286983) (lf 5973286983)) (node (lf 13503521126143666995278) (lf 828743704423596040) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 1155085) (lf 1117015861950873696) (lf 8781650096957661364312) (lf 1155085)) (node (lf 8707655931444491223180) (lf 9150503897146556252218) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040714439) (lf 1130496974890811412) (lf 16040714439) (lf 16040714439)) (node (lf 1121531563521802424) (lf 765688905285713932) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 83417800140907063963435012) (lf 1035940071326973976) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12416606359) (lf 8486529204579442917448) (lf 12416606359) (lf 12416606359)) (node (lf 66526426865737) (lf 1130494776672829472) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227943) (lf 101165002719252) (lf 3227943) (lf 3227943))) (node (node (lf 12819095703) (lf 9150503880653881835548) (lf 12819095703) (lf 12819095703)) (node (lf 1581121) (lf 9150666041026793046100) (lf 1581121) (lf 1581121)) (node (lf 15504007331) (lf 1130534359763107882) (lf 15504007331) (lf 15504007331)) (node (lf 125353654517784) (lf 909828290536620064) (lf 125353654517784) (lf 125353654517784)))) (node (node (node (lf 1335435) (lf 12885426187) (lf 8191264192615101841456) (lf 1335435)) (node (lf 11879637129) (lf 918833285802065972) (lf 11879637129) (lf 11879637129)) (node (lf 13490503816) (lf 134702523547656) (lf 13490503816) (lf 13490503816)) (node (lf 62129789796400) (lf 792708305771692040) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 7527046280383705464964) (lf 868363) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 62126769446957) (lf 125356808634426) (lf 62126769446957) (lf 62126769446957)) (node (lf 1513271053890732108) (lf 1103512760522489876) (lf 1513271053890732108) (lf 1513271053890732108)) (node (lf 3260675) (lf 7453250294686092181516) (lf 3260675) (lf 3260675))) (node (node (lf 1237015) (lf 136347495612440) (lf 1237015) (lf 1237015)) (node (lf 1107989973884518550) (lf 9150539935839179931724) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1794139) (lf 1103473179177041956) (lf 1794139) (lf 1794139)) (node (lf 3211583) (lf 8781415873493153955862) (lf 3211583) (lf 3211583))) (node (node (lf 106113677893777) (lf 1026906484061798428) (lf 106113677893777) (lf 106113677893777)) (node (lf 869299194036617376) (lf 1117019159478976598) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 65427989127207) (lf 16443179076) (lf 65427989127207) (lf 65427989127207)) (node (lf 1008892087766876188) (lf 7453250307880231714852) (lf 1008892087766876188) (lf 1008892087766876188)))) (node (node (node (lf 4630814725) (lf 116557561380948) (lf 999907981276201030) (lf 4630814725)) (node (lf 10994736881380184383498) (lf 1035926877187522612) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 8043708269824413548682) (lf 1103512759717183496) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2007267) (lf 1071931485487398920) (lf 2007267) (lf 2007267))) (node (node (lf 1695903) (lf 954857684640038936) (lf 1695903) (lf 1695903)) (node (lf 12953460881) (lf 8265123235300205346880) (lf 12953460881) (lf 12953460881)) (node (lf 48384216547348) (lf 1130507970141470742) (lf 48384216547348) (lf 48384216547348)) (node (lf 3326221) (lf 8781559983183671934988) (lf 3326221) (lf 3326221))) (node (node (lf 48930482233353) (lf 1080990361923141656) (lf 48930482233353) (lf 48930482233353)) (node (lf 32438948806682) (lf 126457528238156) (lf 32438948806682) (lf 32438948806682)) (node (lf 52232909938767) (lf 134701181108260) (lf 52232909938767) (lf 52232909938767)) (node (lf 3162443) (lf 765699900402040858) (lf 3162443) (lf 3162443))) (node (node (lf 3422871587) (lf 7084387488397454164012) (lf 3422871587) (lf 3422871587)) (node (lf 55531042054213) (lf 14630600794) (lf 55531042054213) (lf 55531042054213)) (node (lf 1108016365720617126) (lf 138001460822078) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 981879286095626284) (lf 7453250308979743342630) (lf 981879286095626284) (lf 981879286095626284)))) (node (node (node (lf 1122313) (lf 1138774) (lf 8191264200311683235902) (lf 1122313)) (node (lf 26391299309580) (lf 8855473082258443518004) (lf 26391299309580) (lf 26391299309580)) (node (lf 15839371404) (lf 138001058463756) (lf 15839371404) (lf 15839371404)) (node (lf 2007253) (lf 6124985642184786214924) (lf 2007253) (lf 2007253))) (node (node (lf 10134659219) (lf 1035930175722176536) (lf 10134659219) (lf 10134659219)) (node (lf 12550824083) (lf 954873077937373256) (lf 12550824083) (lf 12550824083)) (node (lf 65427317907479) (lf 138000118136858) (lf 65427317907479) (lf 65427317907479)) (node (lf 3326231) (lf 8781370836397368541204) (lf 3326231) (lf 3326231))) (node (node (lf 17594132414484) (lf 7527082315773431414812) (lf 17594132414484) (lf 17594132414484)) (node (lf 12685058205) (lf 8855419056655101018196) (lf 12685058205) (lf 12685058205)) (node (lf 53332622901280) (lf 1130525563401519142) (lf 53332622901280) (lf 53332622901280)) (node (lf 3309935) (lf 122058139484186) (lf 3309935) (lf 3309935))) (node (node (lf 10773348923200854310916) (lf 1035922479141011500) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 98531217785703672605851654) (lf 126459138850916) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61030076801067) (lf 1130525565817438282) (lf 61030076801067) (lf 61030076801067)) (node (lf 1026919680147488820) (lf 8191264187117543702566) (lf 1026919680147488820) (lf 1026919680147488820))))) (node (node (node (node (lf 548883) (lf 1116994971498381370) (lf 909820590197129258) (lf 548883)) (node (lf 1324114368157466630) (lf 837768492509249588) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 5973286981) (lf 1103464381204840456) (lf 5973286981) (lf 5973286981)) (node (lf 132507192058031) (lf 7453160220494521352200) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 9887797112474035109892) (lf 1080989262411497483) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 11879702699) (lf 1008908577555529786) (lf 11879702699) (lf 11879702699)) (node (lf 6510207053) (lf 138001058529300) (lf 6510207053) (lf 6510207053)) (node (lf 2056429) (lf 972854491231764492) (lf 2056429) (lf 2056429))) (node (node (lf 117108525670547) (lf 116554004594712) (lf 117108525670547) (lf 117108525670547)) (node (lf 16577405079) (lf 8855473093253559795784) (lf 16577405079) (lf 16577405079)) (node (lf 53332287234073) (lf 1130500274231050272) (lf 53332287234073) (lf 53332287234073)) (node (lf 3162411) (lf 7969903248337021779988) (lf 3162411) (lf 3162411))) (node (node (lf 1318945) (lf 9150539909450900865052) (lf 1318945) (lf 1318945)) (node (lf 35738289045536) (lf 1035947767908483158) (lf 35738289045536) (lf 35738289045536)) (node (lf 57731139018789) (lf 134701986119728) (lf 57731139018789) (lf 57731139018789)) (node (lf 131950724382744) (lf 7453340377673756033056) (lf 131950724382744) (lf 131950724382744)))) (node (node (node (lf 1597603) (lf 109958276907019) (lf 999895881279586352) (lf 1597603)) (node (lf 12416491657) (lf 954862082821095476) (lf 12416491657) (lf 12416491657)) (node (lf 1663051) (lf 134699301765128) (lf 1663051) (lf 1663051)) (node (lf 132507124990128) (lf 101164197117960) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 148439304323078) (lf 16643981319) (lf 148439304323078) (lf 148439304323078)) (node (lf 167133284139057) (lf 1080966172667363386) (lf 167133284139057) (lf 167133284139057)) (node (lf 5839167571) (lf 1103469879702585366) (lf 5839167571) (lf 5839167571)) (node (lf 3350935) (lf 101164465553420) (lf 3350935) (lf 3350935))) (node (node (lf 1252047976952643590) (lf 14630469656) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 1581241) (lf 9150566957436944203852) (lf 1581241) (lf 1581241)) (node (lf 51683154083914) (lf 1103478676735262756) (lf 51683154083914) (lf 51683154083914)) (node (lf 3350935) (lf 999900282413105174) (lf 3350935) (lf 3350935))) (node (node (lf 864779649745649808) (lf 9150620974244193681436) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 5033730115) (lf 1117024657037197398) (lf 5033730115) (lf 5033730115)) (node (lf 65428391780423) (lf 138002266783818) (lf 65428391780423) (lf 65428391780423)) (node (lf 85771235967004) (lf 909828290805055524) (lf 85771235967004) (lf 85771235967004)))) (node (node (node (lf 10000375941) (lf 116555346771979) (lf 999910180299456586) (lf 10000375941)) (node (lf 102816082649251) (lf 12080300084) (lf 102816082649251) (lf 102816082649251)) (node (lf 981897982089117834) (lf 1130485979237498892) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2023651) (lf 7969903241739952013320) (lf 2023651) (lf 2023651))) (node (node (lf 10805715085) (lf 1116987273641295896) (lf 10805715085) (lf 10805715085)) (node (lf 8855301943827497320592) (lf 9150611986836148224064) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 134154915848402) (lf 1130512368188047382) (lf 134154915848402) (lf 134154915848402)) (node (lf 3260687) (lf 828744804740546580) (lf 3260687) (lf 3260687))) (node (node (lf 50029725442067) (lf 136347495776280) (lf 50029725442067) (lf 50029725442067)) (node (lf 1126004373065261234) (lf 131955086458956) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 123710025195679) (lf 1130496976098770982) (lf 123710025195679) (lf 123710025195679)) (node (lf 3244369) (lf 1071944679626637338) (lf 3244369) (lf 3244369))) (node (node (lf 12013838499) (lf 9150449846254446313516) (lf 12013838499) (lf 12013838499)) (node (lf 97926681079912863791333380) (lf 1026943867457142880) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731273498697) (lf 138002265882692) (lf 57731273498697) (lf 57731273498697)) (node (lf 1080958476085461003) (lf 101166210383910) (lf 1080958476085461003) (lf 1080958476085461003)))) (node (node (node (lf 1188989885655097350) (lf 119853881704459) (lf 108858631045188) (lf 1188989885655097350)) (node (lf 97318390292621) (lf 12080463924) (lf 97318390292621) (lf 97318390292621)) (node (lf 778319) (lf 1130512367516958732) (lf 778319) (lf 778319)) (node (lf 8121147479) (lf 7010429357724455305228) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161207443) (lf 105560230330392) (lf 14161207443) (lf 14161207443)) (node (lf 29140413874196) (lf 116561655005256) (lf 29140413874196) (lf 29140413874196)) (node (lf 48934106603593) (lf 138001460477978) (lf 48934106603593) (lf 48934106603593)) (node (lf 3277083) (lf 828753600833699860) (lf 3277083) (lf 3277083))) (node (node (lf 88521223348365) (lf 8855247889082935050268) (lf 88521223348365) (lf 88521223348365)) (node (lf 174826644299834) (lf 9150593983432754987092) (lf 174826644299834) (lf 174826644299834)) (node (lf 15101313184) (lf 1130534359494672422) (lf 15101313184) (lf 15101313184)) (node (lf 131950724382727) (lf 972888576092618778) (lf 131950724382727) (lf 131950724382727))) (node (node (lf 15369281699) (lf 9150566939844758159404) (lf 15369281699) (lf 15369281699)) (node (lf 127007083520195) (lf 9150666049822886068324) (lf 127007083520195) (lf 127007083520195)) (node (lf 60480320782378) (lf 1103503968992739416) (lf 60480320782378) (lf 60480320782378)) (node (lf 1080962875676033076) (lf 8781650069469870669862) (lf 1080962875676033076) (lf 1080962875676033076))))) (node (node (node (node (lf 1204357) (lf 954868683447631936) (lf 909828291610361904) (lf 1204357)) (node (lf 1433767) (lf 9150449850652492824628) (lf 1433767) (lf 1433767)) (node (lf 48933166948361) (lf 1130491476527284232) (lf 48933166948361) (lf 48933166948361)) (node (lf 131957436039342) (lf 828750301493461000) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 112710479126669) (lf 15301959780) (lf 112710479126669) (lf 112710479126669)) (node (lf 11745452199) (lf 8265123232001670463546) (lf 11745452199) (lf 11745452199)) (node (lf 7584096335) (lf 1103490770289606676) (lf 7584096335) (lf 7584096335)) (node (lf 1941693) (lf 7453205258689818394636) (lf 1941693) (lf 1941693))) (node (node (lf 117110136348821) (lf 116555346771992) (lf 117110136348821) (lf 117110136348821)) (node (lf 16577454247) (lf 1117002666804592712) (lf 16577454247) (lf 16577454247)) (node (lf 123709622493385) (lf 134700912377888) (lf 123709622493385) (lf 123709622493385)) (node (lf 3309867) (lf 909809593067192342) (lf 3309867) (lf 3309867))) (node (node (lf 53330676293657) (lf 1116978477548617756) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115691389105) (lf 1035951066443415638) (lf 106115691389105) (lf 106115691389105)) (node (lf 134156258156770) (lf 1130514568956166192) (lf 134156258156770) (lf 134156258156770)) (node (lf 810733704162213916) (lf 8191264183819008819232) (lf 810733704162213916) (lf 810733704162213916)))) (node (node (node (lf 1409359877) (lf 1008918476045942860) (lf 104465953521726) (lf 1409359877)) (node (lf 96768164659336) (lf 8486457135990288580660) (lf 96768164659336) (lf 96768164659336)) (node (lf 58829979607107) (lf 1103492968507588616) (lf 58829979607107) (lf 58829979607107)) (node (lf 974931) (lf 999900281473581064) (lf 974931) (lf 974931))) (node (node (lf 1433745) (lf 900805692213133336) (lf 1433745) (lf 1433745)) (node (lf 12953460911) (lf 136351925076026) (lf 12953460911) (lf 12953460911)) (node (lf 14295916739) (lf 1103473178237517846) (lf 14295916739) (lf 14295916739)) (node (lf 3260681) (lf 101164465848332) (lf 3260681) (lf 3260681))) (node (node (lf 13745439023113) (lf 1117015860944044056) (lf 13745439023113) (lf 13745439023113)) (node (lf 136902151184565) (lf 123158993305676) (lf 136902151184565) (lf 136902151184565)) (node (lf 122610245066955) (lf 1103486373316771876) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260741) (lf 1071939182068793366) (lf 3260741) (lf 3260741))) (node (node (lf 1008911880453079184) (lf 9150666010240467468316) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 14161600707) (lf 9150593986731289870426) (lf 14161600707) (lf 14161600707)) (node (lf 131407143526567) (lf 16845832296) (lf 131407143526567) (lf 131407143526567)) (node (lf 810742500255236140) (lf 1071957877390688292) (lf 810742500255236140) (lf 810742500255236140)))) (node (node (node (lf 73735) (lf 14227767307) (lf 118759604682840) (lf 73735)) (node (lf 837764100167843978) (lf 119858847760436) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 42336231399437) (lf 1130493675819008012) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056403) (lf 8191327221019652587528) (lf 2056403) (lf 2056403))) (node (node (lf 11879587985) (lf 98961818288152) (lf 11879587985) (lf 11879587985)) (node (lf 1482931) (lf 9150666030031676768320) (lf 1482931) (lf 1482931)) (node (lf 52232775721031) (lf 1130525562327777302) (lf 52232775721031) (lf 52232775721031)) (node (lf 3195157) (lf 909808493555564564) (lf 3195157) (lf 3195157))) (node (node (lf 10404368996933625331722) (lf 16643981336) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 12953559227) (lf 1035944469373567060) (lf 12953559227) (lf 12953559227)) (node (lf 1008928926708908190) (lf 1103486373450989606) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3277151) (lf 909818389160312858) (lf 3277151) (lf 3277151))) (node (node (lf 15235113123) (lf 918828889097732140) (lf 15235113123) (lf 15235113123)) (node (lf 43435608825923) (lf 1080987063388291168) (lf 43435608825923) (lf 43435608825923)) (node (lf 66528037642341) (lf 138004682096708) (lf 66528037642341) (lf 66528037642341)) (node (lf 11543085067) (lf 999900283486847014) (lf 11543085067) (lf 11543085067)))) (node (node (node (lf 900799099506311300) (lf 14630838362) (lf 130849266532420) (lf 900799099506311300)) (node (lf 130303739125901) (lf 8043645209526441345082) (lf 130303739125901) (lf 130303739125901)) (node (lf 7449731147) (lf 134699570495500) (lf 7449731147) (lf 7449731147)) (node (lf 2023655) (lf 7969660049559096819724) (lf 2023655) (lf 2023655))) (node (node (lf 46730922074131) (lf 954873077803057176) (lf 46730922074131) (lf 46730922074131)) (node (lf 101716973625493) (lf 1080973869248593992) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526963769431) (lf 138002265882650) (lf 66526963769431) (lf 66526963769431)) (node (lf 3244321) (lf 828759098391920660) (lf 3244321) (lf 3244321))) (node (node (lf 87971467526284) (lf 8043618171436002656284) (lf 87971467526284) (lf 87971467526284)) (node (lf 12953575611) (lf 8855464092651374805076) (lf 12953575611) (lf 12953575611)) (node (lf 6913040483) (lf 1130507971483648042) (lf 6913040483) (lf 6913040483)) (node (lf 102263909990424) (lf 122052770775066) (lf 102263909990424) (lf 102263909990424))) (node (node (lf 11611185285) (lf 123156845821996) (lf 11611185285) (lf 11611185285)) (node (lf 1035937878814244998) (lf 15435907174) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16175177901) (lf 138003608305758) (lf 16175177901) (lf 16175177901)) (node (lf 12080734260) (lf 909828291207708714) (lf 12080734260) (lf 12080734260)))))) (node (node (node (node (node (lf 286725) (lf 981886982677020730) (lf 7453340383171314171946) (lf 286725)) (node (lf 99517413499013) (lf 9150620983040286703660) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933166964805) (lf 16107044970) (lf 48933166964805) (lf 48933166964805)) (node (lf 1957999) (lf 630578719186059272) (lf 1957999) (lf 1957999))) (node (node (lf 1155211) (lf 123152416636939) (lf 8191327257303536304202) (lf 1155211)) (node (lf 130303739076749) (lf 7527172404258653405242) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966972619) (lf 1103472078591655956) (lf 14966972619) (lf 14966972619)) (node (lf 8121024600) (lf 7453160222693544607756) (lf 8121024600) (lf 8121024600))) (node (node (lf 29138736029701) (lf 1117002666804314136) (lf 29138736029701) (lf 29138736029701)) (node (lf 9002857884217955877012) (lf 1008916274808094792) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287332425) (lf 1103472079396962336) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227941) (lf 909828289731313684) (lf 3227941) (lf 3227941))) (node (node (lf 10805829783) (lf 7822338307344378200092) (lf 10805829783) (lf 10805829783)) (node (lf 12819325103) (lf 126458065109076) (lf 12819325103) (lf 12819325103)) (node (lf 15369789635) (lf 1130525563669954602) (lf 15369789635) (lf 15369789635)) (node (lf 9328836632) (lf 7453250305681208459296) (lf 9328836632) (lf 9328836632)))) (node (node (node (lf 1335431) (lf 105560230330379) (lf 891809487940780080) (lf 1335431)) (node (lf 12416508069) (lf 8043681235024925491252) (lf 12416508069) (lf 12416508069)) (node (lf 119310502125705) (lf 1130496974085505032) (lf 119310502125705) (lf 119310502125705)) (node (lf 62129856913457) (lf 7453250292487068925960) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 112711552966797) (lf 131948912394251) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040583343) (lf 9150593969139103825978) (lf 16040583343) (lf 16040583343)) (node (lf 12396716473472877428808) (lf 1130525562193559572) (lf 12396716473472877428808) (lf 12396716473472877428808)) (node (lf 3219847) (lf 7453232280287582666764) (lf 3219847) (lf 3219847))) (node (node (lf 954862087049461892) (lf 125351037157400) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1107989974287270038) (lf 954875276960628812) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 136354476007636) (lf 134700912672800) (lf 136354476007636) (lf 136354476007636)) (node (lf 3309873) (lf 7453232285785140805654) (lf 3309873) (lf 3309873))) (node (node (lf 106113677910173) (lf 1008892085552283676) (lf 106113677910173) (lf 106113677910173)) (node (lf 869299194305118384) (lf 1117018059967332438) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892455) (lf 138000521297968) (lf 1892455) (lf 1892455)) (node (lf 954848892238331932) (lf 828753601907441700) (lf 954848892238331932) (lf 954848892238331932)))) (node (node (node (lf 4630618117) (lf 1117004867103031372) (lf 130854232637508) (lf 4630618117)) (node (lf 58827831877675) (lf 981883680853770292) (lf 58827831877675) (lf 58827831877675)) (node (lf 120410416455883) (lf 1130525561388253192) (lf 120410416455883) (lf 120410416455883)) (node (lf 64877763379250) (lf 909801896486141960) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 1302663) (lf 1080949679992307736) (lf 1302663) (lf 1302663)) (node (lf 106114751766673) (lf 116561118134336) (lf 106114751766673) (lf 106114751766673)) (node (lf 1744981) (lf 1130500273559961622) (lf 1744981) (lf 1744981)) (node (lf 3244301) (lf 7969903243938975268876) (lf 3244301) (lf 3244301))) (node (node (lf 18143619751945) (lf 1117018059967332376) (lf 18143619751945) (lf 18143619751945)) (node (lf 34638576115739) (lf 125358016593996) (lf 34638576115739) (lf 34638576115739)) (node (lf 1826911) (lf 1130514568150859812) (lf 1826911) (lf 1826911)) (node (lf 3260743) (lf 909809595080851478) (lf 3260743) (lf 3260743))) (node (node (lf 3422855203) (lf 810742498040643628) (lf 3422855203) (lf 3422855203)) (node (lf 55530505150531) (lf 126458467762266) (lf 55530505150531) (lf 55530505150531)) (node (lf 1108016365720846502) (lf 1103492972131467326) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 954857688331354156) (lf 8781559996377811468324) (lf 954857688331354156) (lf 954857688331354156)))) (node (node (node (lf 1237127) (lf 704519) (lf 909831583300091966) (lf 1237127)) (node (lf 24741897609229) (lf 8855464075059188760628) (lf 24741897609229) (lf 24741897609229)) (node (lf 13758972044) (lf 1103478675124649996) (lf 13758972044) (lf 13758972044)) (node (lf 9224480056518695862450) (lf 666609712409772044) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1812127763) (lf 1080962874132037656) (lf 1812127763) (lf 1812127763)) (node (lf 1466531) (lf 8855355999663247949896) (lf 1466531) (lf 1466531)) (node (lf 47834326425623) (lf 137999446966298) (lf 47834326425623) (lf 47834326425623)) (node (lf 3227927) (lf 7453205263087864905748) (lf 3227927) (lf 3227927))) (node (node (lf 18143888236557) (lf 774704904928591900) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953559213) (lf 8265123246295321624660) (lf 12953559213) (lf 12953559213)) (node (lf 53332690018337) (lf 1130512369261789222) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162479) (lf 909823886718533658) (lf 3162479) (lf 3162479))) (node (node (lf 55528894341157) (lf 954857686116761644) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630687883331) (lf 136354475212896) (lf 56630687883331) (lf 56630687883331)) (node (lf 13282196226605860044872) (lf 138001997692998) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 954862086377865268) (lf 7453376409769309945894) (lf 954862086377865268) (lf 954862086377865268))))) (node (node (node (node (lf 286731) (lf 102261695397895) (lf 8781541985277836836906) (lf 286731)) (node (lf 8412526040113556504708) (lf 9150666019036560490540) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7047028807) (lf 1130480481410842632) (lf 7047028807) (lf 7047028807)) (node (lf 1648379043718709326) (lf 7453151213295266594824) (lf 1648379043718709326) (lf 1648379043718709326))) (node (node (lf 42333143932933) (lf 15033524320) (lf 1071975465952804952) (lf 42333143932933)) (node (lf 8707709976289488486540) (lf 112162668904506) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040845519) (lf 1103478675661520916) (lf 16040845519) (lf 16040845519)) (node (lf 136905573990584) (lf 101164465209356) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 83418980732527781374738436) (lf 1080976068271767576) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819308711) (lf 1026930673317609544) (lf 12819308711) (lf 12819308711)) (node (lf 48933972287513) (lf 1103475377931894816) (lf 48933972287513) (lf 48933972287513)) (node (lf 3260711) (lf 1071957876316946452) (lf 3260711) (lf 3260711))) (node (node (lf 14966579351) (lf 8412670146501176623132) (lf 14966579351) (lf 14966579351)) (node (lf 35738356162593) (lf 131955623329876) (lf 35738356162593) (lf 35738356162593)) (node (lf 1035953273856082082) (lf 134702523875376) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 126453166161944) (lf 972878685319921696) (lf 126453166161944) (lf 126453166161944)))) (node (node (node (lf 1597579) (lf 109960491614280) (lf 909823888732012592) (lf 1597579)) (node (lf 12416508041) (lf 918833287144243252) (lf 12416508041) (lf 12416508041)) (node (lf 118760746303624) (lf 138001058430984) (lf 118760746303624) (lf 118760746303624)) (node (lf 132507192107185) (lf 7305703361494888349704) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7527046286980976582794) (lf 1138794) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 167130062790700) (lf 1035930175990972474) (lf 167130062790700) (lf 167130062790700)) (node (lf 1513271053890732104) (lf 1130534358286712852) (lf 1513271053890732104) (lf 1513271053890732104)) (node (lf 3293443) (lf 765688909446594572) (lf 3293443) (lf 3293443))) (node (node (lf 1252013892092182534) (lf 704536) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 12953526453) (lf 116561923440716) (lf 12953526453) (lf 12953526453)) (node (lf 52232909905947) (lf 1130494776941264932) (lf 52232909905947) (lf 52232909905947)) (node (lf 3244351) (lf 7453277321781414592534) (lf 3244351) (lf 3244351))) (node (node (lf 123705863938193) (lf 9150611967044938924060) (lf 123705863938193) (lf 123705863938193)) (node (lf 869298094524989600) (lf 15435874390) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 57731273252903) (lf 134703463465030) (lf 57731273252903) (lf 57731273252903)) (node (lf 1026906486276390940) (lf 765702103586127908) (lf 1026906486276390940) (lf 1026906486276390940)))) (node (node (node (lf 9463472261) (lf 981901276328181844) (lf 108864000032838) (lf 9463472261)) (node (lf 10994736881380117200906) (lf 98963160743988) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 927853687049044106) (lf 1130534357481406472) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007251) (lf 7453376393276635529224) (lf 2007251) (lf 2007251))) (node (node (lf 1695919) (lf 94563771711512) (lf 1695919) (lf 1695919)) (node (lf 16174817457) (lf 119859653066816) (lf 16174817457) (lf 16174817457)) (node (lf 46734747664404) (lf 134700241289238) (lf 46734747664404) (lf 46734747664404)) (node (lf 3162383) (lf 8191327223218675843084) (lf 3162383) (lf 3162383))) (node (node (lf 396330512580509704) (lf 1117019159478976536) (lf 396330512580509704) (lf 396330512580509704)) (node (lf 105016045559979) (lf 1117004865827848268) (lf 105016045559979) (lf 105016045559979)) (node (lf 1576312652513886286) (lf 137999715991588) (lf 1576312652513886286) (lf 1576312652513886286)) (node (lf 3195211) (lf 101165807435802) (lf 3195211) (lf 3195211))) (node (node (lf 6644097059) (lf 7527109346167288709164) (lf 6644097059) (lf 6644097059)) (node (lf 55531042086981) (lf 9150666044325327929434) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076870067985174806694) (lf 1130534361105285182) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 1035922481624170540) (lf 828759099599880230) (lf 1035922481624170540) (lf 1035922481624170540)))) (node (node (node (lf 1188963496369373188) (lf 1008926172627337306) (lf 909831585313407038) (lf 1188963496369373188)) (node (lf 24741830492172) (lf 9150620987438333214772) (lf 24741830492172) (lf 24741830492172)) (node (lf 1695823) (lf 1130507969470382092) (lf 1695823) (lf 1695823)) (node (lf 2007221) (lf 6272559594774731063308) (lf 2007221) (lf 2007221))) (node (node (lf 12013707411) (lf 102261695397912) (lf 12013707411) (lf 12013707411)) (node (lf 1482805) (lf 8265096218100487585864) (lf 1482805) (lf 1482805)) (node (lf 4353854988144777773078) (lf 138000520839194) (lf 4353854988144777773078) (lf 4353854988144777773078)) (node (lf 3162395) (lf 6493992585651732906004) (lf 3162395) (lf 3162395))) (node (node (lf 17594132414476) (lf 810733700605444124) (lf 17594132414476) (lf 17594132414476)) (node (lf 12684992669) (lf 9150566961834990714964) (lf 12684992669) (lf 12684992669)) (node (lf 123710025179297) (lf 134701315325990) (lf 123710025179297) (lf 123710025179297)) (node (lf 3252619) (lf 12348882970) (lf 3252619) (lf 3252619))) (node (node (lf 10773348927598900822020) (lf 94565114232876) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 98531217821735768226848774) (lf 1080989262411546724) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61030076604459) (lf 134703731245130) (lf 61030076604459) (lf 61030076604459)) (node (lf 1026919680415924276) (lf 909818391173873702) (lf 1026919680415924276) (lf 1026919680415924276))))) (node (node (node (node (lf 548899) (lf 12483387450) (lf 8781559999676346351658) (lf 548899)) (node (lf 161635054706694) (lf 8412553066105004310580) (lf 161635054706694) (lf 161635054706694)) (node (lf 7047028805) (lf 134699301421064) (lf 7047028805) (lf 7047028805)) (node (lf 131957436235982) (lf 8191029983444245594120) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 9887797121270128132100) (lf 1080989264223535204) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11879702695) (lf 1035930175722405946) (lf 11879702695) (lf 11879702695)) (node (lf 7583948877) (lf 1130507970007253012) (lf 7583948877) (lf 7583948877)) (node (lf 2056381) (lf 1071933684510310412) (lf 2056381) (lf 2056381))) (node (node (lf 117110136283283) (lf 1008922871206674456) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819259559) (lf 9150620998433449492552) (lf 12819259559) (lf 12819259559)) (node (lf 66526963769369) (lf 134702523744288) (lf 66526963769369) (lf 66526963769369)) (node (lf 3195179) (lf 8191264177221939052564) (lf 3195179) (lf 3195179))) (node (node (lf 35736342732825) (lf 116558702215196) (lf 35736342732825) (lf 35736342732825)) (node (lf 4362469408) (lf 119853881704534) (lf 4362469408) (lf 4362469408)) (node (lf 57181383442500) (lf 1103490772168654896) (lf 57181383442500) (lf 57181383442500)) (node (lf 136348770959384) (lf 8781505950983259668512) (lf 136348770959384) (lf 136348770959384)))) (node (node (node (lf 7158066364012550996100) (lf 13422878792) (lf 1071953475720249392) (lf 7158066364012550996100)) (node (lf 12416589961) (lf 8043735278220454035508) (lf 12416589961) (lf 12416589961)) (node (lf 50033081294923) (lf 137997836648456) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175186096) (lf 891813890416492552) (lf 16175186096) (lf 16175186096))) (node (node (lf 1187979) (lf 16644104312) (lf 1187979) (lf 1187979)) (node (lf 1369155863667154988) (lf 12483117114) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 6107603027) (lf 1130491477466808342) (lf 6107603027) (lf 6107603027)) (node (lf 3178761) (lf 909828289194442764) (lf 3178761) (lf 3178761))) (node (node (lf 10671546515) (lf 1026943867054456856) (lf 10671546515) (lf 10671546515)) (node (lf 16711688377) (lf 119860458373196) (lf 16711688377) (lf 16711688377)) (node (lf 51683154083866) (lf 1130500274499485732) (lf 51683154083866) (lf 51683154083866)) (node (lf 3178821) (lf 101165136936982) (lf 3178821) (lf 3178821))) (node (node (lf 1008894837821505680) (lf 126454307012636) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 5033746499) (lf 16107044950) (lf 5033746499) (lf 5033746499)) (node (lf 65428391780391) (lf 134704671424600) (lf 65428391780391) (lf 65428391780391)) (node (lf 1080949681804935196) (lf 972878685588357156) (lf 1080949681804935196) (lf 1080949681804935196)))) (node (node (node (lf 11074117765) (lf 116557561544788) (lf 111063023288394) (lf 11074117765)) (node (lf 6862972516324592599178) (lf 8412697181293080428596) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1679437) (lf 137998104739852) (lf 1679437) (lf 1679437)) (node (lf 2023635) (lf 8191264170624869285896) (lf 2023635) (lf 2023635))) (node (node (lf 11879456909) (lf 11543085080) (lf 11879456909) (lf 11879456909)) (node (lf 1466419) (lf 9150620994035402981440) (lf 1466419) (lf 1466419)) (node (lf 1098997070630109332) (lf 1103492969447112726) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3293455) (lf 7453160227091591118868) (lf 3293455) (lf 3293455))) (node (node (lf 50031738724379) (lf 868376) (lf 50031738724379) (lf 50031738724379)) (node (lf 1126004373065261226) (lf 136353133035596) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 123160269373646) (lf 1130500274633703462) (lf 123160269373646) (lf 123160269373646)) (node (lf 3293521) (lf 765702099425329178) (lf 3293521) (lf 3293521))) (node (node (lf 15235063971) (lf 105564659515436) (lf 15235063971) (lf 15235063971)) (node (lf 97926681115941660810297348) (lf 9150612004428334268512) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66528037642343) (lf 134704670638148) (lf 66528037642343) (lf 66528037642343)) (node (lf 1080958477897957420) (lf 891813892429758502) (lf 1080958477897957420) (lf 1080958477897957420)))) (node (node (node (lf 9731907717) (lf 119856096428122) (lf 111057654333508) (lf 9731907717)) (node (lf 103915460059301) (lf 9150666023434607001652) (lf 103915460059301) (lf 103915460059301)) (node (lf 909391) (lf 1130514566540247052) (lf 909391) (lf 909391)) (node (lf 7986798679) (lf 666609715228344332) (lf 7986798679) (lf 7986798679))) (node (node (lf 945853788350218387) (lf 1116998268757737496) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 3557064724) (lf 1008916274136924232) (lf 3557064724) (lf 3557064724)) (node (lf 66526426882133) (lf 16844881946) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293467) (lf 7453232284685629177876) (lf 3293467) (lf 3293467))) (node (node (lf 103914654638229) (lf 9150395794262824747036) (lf 103914654638229) (lf 103914654638229)) (node (lf 174826644299834) (lf 123159530176596) (lf 174826644299834) (lf 174826644299834)) (node (lf 123709958062240) (lf 1103478677137915946) (lf 123709958062240) (lf 123709958062240)) (node (lf 85771235328024) (lf 999910174259494938) (lf 85771235328024) (lf 85771235328024))) (node (node (lf 99517413499043) (lf 119858310889516) (lf 99517413499043) (lf 99517413499043)) (node (lf 127007486189767) (lf 136354743648356) (lf 127007486189767) (lf 127007486189767)) (node (lf 58830449360938) (lf 134704670769240) (lf 58830449360938) (lf 58830449360938)) (node (lf 1080962875944468532) (lf 828759099868315690) (lf 1080962875944468532) (lf 1080962875944468532))))) (node (node (node (node (lf 1335429) (lf 981890277923356679) (lf 972878686393663536) (lf 1335429)) (node (lf 15503581351) (lf 105565196386356) (lf 15503581351) (lf 15503581351)) (node (lf 57729259970569) (lf 1103472077786349576) (lf 57729259970569) (lf 57729259970569)) (node (lf 1080995317645164718) (lf 7453205256490795139080) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 112711552868493) (lf 126450951569419) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819226795) (lf 8486484160886587736122) (lf 12819226795) (lf 12819226795)) (node (lf 6510190665) (lf 1130512368053829652) (lf 6510190665) (lf 6510190665)) (node (lf 137455329968316) (lf 7969714092754625363980) (lf 137455329968316) (lf 137455329968316))) (node (node (lf 117110136283269) (lf 1080980466318344216) (lf 117110136283269) (lf 117110136283269)) (node (lf 16577454231) (lf 13422641224) (lf 16577454231) (lf 16577454231)) (node (lf 136904298930389) (lf 137999447261216) (lf 136904298930389) (lf 136904298930389)) (node (lf 3178801) (lf 828750302432985110) (lf 3178801) (lf 3178801))) (node (node (lf 1297071879269613592) (lf 10469687324) (lf 1297071879269613592) (lf 1297071879269613592)) (node (lf 106115691389089) (lf 123152416637014) (lf 106115691389089) (lf 106115691389089)) (node (lf 1099008066820260004) (lf 1103500667773452336) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 837755301926486044) (lf 909815092638990368) (lf 837755301926486044) (lf 837755301926486044)))) (node (node (node (lf 2483101701) (lf 1035940073810214988) (lf 111063023042628) (lf 2483101701)) (node (lf 101166211170440) (lf 954862084163272756) (lf 101166211170440) (lf 101166211170440)) (node (lf 99739700883462732043010058) (lf 1130514566271811592) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974899) (lf 101164197412872) (lf 974899) (lf 974899))) (node (node (lf 1695889) (lf 918820090991050776) (lf 1695889) (lf 1695889)) (node (lf 16174686383) (lf 109964048269376) (lf 16174686383) (lf 16174686383)) (node (lf 14295916691) (lf 1130494776001740822) (lf 14295916691) (lf 14295916691)) (node (lf 3293449) (lf 1071957875780075532) (lf 3293449) (lf 3293449))) (node (node (lf 48929945346069) (lf 15033171992) (lf 48929945346069) (lf 48929945346069)) (node (lf 16711622837) (lf 8486529206778466173004) (lf 16711622837) (lf 16711622837)) (node (lf 137453853434066) (lf 1130507971080994852) (lf 137453853434066) (lf 137453853434066)) (node (lf 3342661) (lf 7453376400973216923670) (lf 3342661) (lf 3342661))) (node (node (lf 1008911880453062800) (lf 131951865233436) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 15235342531) (lf 123159932829786) (lf 15235342531) (lf 15235342531)) (node (lf 135805726941383) (lf 134706147819630) (lf 135805726941383) (lf 135805726941383)) (node (lf 837764098019508268) (lf 7453340379872779288612) (lf 837764098019508268) (lf 837764098019508268)))) (node (node (node (lf 188423) (lf 14228217940) (lf 1071975470918910040) (lf 188423)) (node (lf 837765199679471754) (lf 9150593965840568942644) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5167947789) (lf 1103473177566429196) (lf 5167947789) (lf 5167947789)) (node (lf 2056371) (lf 972852293282758664) (lf 2056371) (lf 2056371))) (node (node (lf 792721505079361672) (lf 1008905279020367896) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12550840499) (lf 131954281152576) (lf 12550840499) (lf 12550840499)) (node (lf 52232775720983) (lf 134700241584150) (lf 52232775720983) (lf 52232775720983)) (node (lf 3227925) (lf 972858889278275604) (lf 3227925) (lf 3227925))) (node (node (lf 10404369013426366930954) (lf 6641602571436743295004) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 12685107381) (lf 116555346788436) (lf 12685107381) (lf 12685107381)) (node (lf 123160269275294) (lf 1130507971215212582) (lf 123160269275294) (lf 123160269275294)) (node (lf 3318163) (lf 93463052107802) (lf 3318163) (lf 3318163))) (node (node (lf 8338730055520019054755) (lf 9150503889449974857772) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 47834058006599) (lf 1117015860944126048) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129454227529) (lf 1130514570432561222) (lf 62129454227529) (lf 62129454227529)) (node (lf 837768496066019380) (lf 101166210678822) (lf 837768496066019380) (lf 837768496066019380)))) (node (node (node (lf 106507) (lf 14630871130) (lf 972886378143219782) (lf 106507)) (node (lf 97318390243469) (lf 864793390150582330) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989319) (lf 137998105378828) (lf 6375989319) (lf 6375989319)) (node (lf 2039929) (lf 8191020978444014092300) (lf 2039929) (lf 2039929))) (node (node (lf 29139004465171) (lf 109956934729752) (lf 29139004465171) (lf 29139004465171)) (node (lf 103915996881045) (lf 1117002666804428872) (lf 103915996881045) (lf 103915996881045)) (node (lf 53332287348761) (lf 138003608223770) (lf 53332287348761) (lf 53332287348761)) (node (lf 3277089) (lf 7453277320681902964756) (lf 3277089) (lf 3277089))) (node (node (lf 103364831715476) (lf 8043645193033766928412) (lf 103364831715476) (lf 103364831715476)) (node (lf 106115691405487) (lf 9150611997831264501844) (lf 106115691405487) (lf 106115691405487)) (node (lf 7181475939) (lf 138000118349866) (lf 7181475939) (lf 7181475939)) (node (lf 105562444922904) (lf 7453223284083444187168) (lf 105562444922904) (lf 105562444922904))) (node (node (lf 15369347237) (lf 1026915280154820652) (lf 15369347237) (lf 15369347237)) (node (lf 1035941177416278150) (lf 9150666050922397696102) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 15906676941) (lf 1130534363252768862) (lf 15906676941) (lf 15906676941)) (node (lf 864793392365174842) (lf 972878685991010346) (lf 864793392365174842) (lf 864793392365174842)))))))
set_option maxRecDepth 524288 in
private def p41481 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x36e402f84830169464e31482b0a2df0c3c6bd51658c4e362a89bc76b0de944c634b86930176035489b4d419a8230842058d44995f1a4c0ec825e8fb744c4163ccaf1aa635d40e1806122ca021c16387db0d2645bc6d4829904ea3634041919307160e74109870d0ede45a48cac6d301a211bc05a51938fb6459413a8d8d010601840c88dff227a464605a918f8da64626355870d229d45be6578d531aea070c3ed86970d2a0aac1458d0501024574349829f22ca021c12f8027058e11bc89e80d1032237fa8aec06122b3456405a514d8e1a084a657d1650fb609e46c68083195e06440c68dff19c644f402f80b50da61aac3869131229e35d2897d12f0e1132be8b287db231e313c02e914d1a5609e46c682c70d2645741c581b5054605d46ba8caf229e00f438486a30d6e01bc6e0813d0622338a8aed15d229b45348c78c4ea29b46241518d7522ca1f6c13c8d8d039645bc8a6518f846a37028c6c7710e1146260ca91650fb609fc34b869307160cd41d75165a31203048b2518999021f6c8c291751a5601fc34b869523120a448b28191031a37fc6718d0502ce463c0a0918ca31f017c89e9170a2cb1f6c8c282990d2645928c6c233189d45968b2838aa3171dcc378518999021f6c8c291751a560a6403f82610d261a44139825f1aa600d40228d0502ce024c36186a30dde46241c580cd0322063422a8dff19c637cc073853102b946263ed9165230b1a5c34a8693051e0a4c044829f230d0b1e3ed86970d2a1a4c05b80bb017a0e2c1639185051e0a4c8c3c1d304bd46163ed8693017602f41c582c71b520e3405f80b704c21a4404f80d308a2313c6f9805d010a450a8c1c4570d2243cc6f58ddd076610148be8dff2303121c2b0517f8ee21d028bec47300c602d436786d30d461aac3a88745095215241f5517b82ba02d48bcc6f122ef1dcc368517583121a4c14c83a107151f6e3ed8dc0a2e71be40d05159a2b21b5a89cc6970d2644e28a0d14102ce021c64051698cbe194c033806906511f6e8b08d8d22d245b469587db1b520c441878ce31aea017c0e58231046e084c6a98c4f0e1200fc0a086a30d6e01ba8b6c69303120e7c1c547dba2c236343ed82631aa634ac11a8c4f06220c3c6828ce31aea039c0e5916ca2e3039c05a86cf0da21b4c35186a70d561be437886e7034205742a48130a2d302f406191611b1a1f6c14c8da904c6354c1328c8100ae02a41518d7503960c446718235189e45bc695817522d145be03082130e121a8c35b916d02820014037516d80c20504097821322d71ba43b5870ea2d334140738061195e08d4627813d007a459e097806f22c71b8c897c7710d6d1b763b986dc8fb71a444fb87db225d4576695839f1b8144be897869322c236348b1838b0546197c3298ce30652457419c8a13213e235a8b1c691032206346ff8ce31a0a14c46f990f322c637aa3edc7db22cb0e746e047db871a45846c687db0106450c6d4516389d627ca8b0c69322a302248a8515f819e15828aed15d01ce3412866c08b2199457602f869307160a8c09a8d7522b71bac0e591598426455e3588710a2ab15fc2f851538e2202d435886d6a2a30a7c12d514f8396084a8a6d12f19c5452e1579149816a451e38f91458ee21b3a8a1c691055e1c7c35186cf016a11c4239913aa283058c0b28167195e320489fc055015144f6348847f08f644ee6f590f31be544e605e80db226f0ebc1c551358442171a878c20321e144ce2458560a2630c3c6e0512f86223702896c693054e1884066838aa2571a54894c2cf0c71135633684d4a24f06642b651258ce6176c340512382ae05b288dc66f223544861558390a23f12d4266511d8cf61a2e33483370d15446e16e8302a23306441c59117819e157a346c67b0d194456334868aa22706742b6511183ae00da887c19d0725443625c85368d1b19a41a0868c8d1319a4344510b836215e2884c69306aa0d5c1758258a20f00c4019858ea20b02740d78180a207196c32690aaa2030a7c12b50ff853a096287ec5ff08c943ee1e980190e6e1dc435041d583aa074c87350f986aa439c04481d3053e096213bc1d304ee095a87bc48b217d43d617c80ef024142c61dd90b0a1e7022c24283bb08a943c6337833b06ca0c025a4d0f1169217442ee8b4a96932d4c2e98b48a1e32d145a185d7167d43be86e840f1ca143b615890eb8e1243a63b8871e86b31a4c1b08358a1cf1a4c1ac50e5817602fc2ac50e38916063c2ac472b8ee21caa870c3670d3d437e05f80cd036d4376210840d1ca5436e03583f8a1b3019406c807ca1af1d1c86ac76b0dd1434e1af82df0601434606280c9006d075e0ea81d70ccd433e035848507f143362438454a1970bf409050c981b2431e0c381b4a18b18c431c829b2187123c06850c181e2131285fc18b0ab142f623884aca1770bf409541bf81da048a0dcc1bf017606e2347c5230d1d42e6334868ea16f1a4c55b50b58ee21d42859c29b0c3d42c60458485089942be61f8531188d156e33782030b49155e2ad80cd0aad07e610681f9006d42b61b7869ea1570da434f50a9887614d2853c1d904ad429621d85f4a147197432786030d3d428621d853aa13f19d484ec5050d09426e25e84bf006d4266342863f05e1425e2a49095897214d2849c2ad04d52cee25084a51675) (ReplayFast.packedGroup 6 0x227c8f6522b8d2243cc0458693071603340c88455006a097c9158d54a45b1a4c3488cd91986022c14f825f071600d40668454a42b18340069214a45736046c385b909d62eaa90ac33523891aae3488d6b1ae243cc3138d670b522fe2351c7db0d46485423e80850d55489e0e58061243f092c38b86a70e16453a355c1cb22b91a8e913921f242a01843ed847d010a48ac8b0922d1a2202d436986ab0e1a1a8c61382351b1634cc2d581c304291a8e03080b50da61aac38686cf0d461adc0a0806f000e362c2d58214a45b1f6c23e9215243e489c9159161237201840c4916d073e02f406781b502c602143488ced016a1b4435386f102ba14c42b08d86a457485403087db08fa02148cb82612456362c31391daa457461404392150fb611f404292298d2648a2913d2150fb611f4042860d232e0034349922719860224914c29f04be07048ae52278bde488a912c71723360ac2911c6950cb6194c31985c719c2488631385ab17f1487e006860d238948761318c5ca437014486c5215801a48546ad5217807a01ba90ac7db001a465c1b992151a1a0e7c34a86331ae2189c1c98adea42b1f6c00691970c1a48546aa85ef197e017c23e80850d2a18cc6b8862723b6098c6978235184a05044a95215997e017c23e80850d26022414f825b04c2476c3138d70a3c7197c329916d0651183600691e30c19482e6b585b91bbd1836306800d2416485490b8d6aa4331dcc3625217801a1f6c34890f31ace16a46b852158fb6183490586910b5648548798df0a42b1f6c909c5b90b56379a908c69119d633f42dc920fa1e633e2905c60d001a1f6c9058ceb0b56340a905c7db24160634306800d242617bc9078d6d2402359c2da85b10bde4842909c7db241617bc30685b70b66484690885330c8e0d2c85b52118d222f32907c6910a622f32905c18d235218343ed800d0d22355467680610b72360487992011b0a361c23e8531016a1b4436986a70d561d3c386920b042548363048bcca4171a442dc8d8121e6361423e8695002e1114304863517a147f602b80a88c1b06343ed800d0d2247f487992010c1a478c6aa8d871b0a120c042920980c247b28f1c69301120a7c12d825f03e2478a306c18d23fa1f6c8cb800d0c19481e041806103964744125870b24071dcc38b460d8c521832452c1b1075d1836900920308fa17bc30687690d561c344528d6d240b01848e848a58d2a18cc34888a5179247442988ceaa407020c900869121e635ac6f6806123a2120c8a95201891631b28ffc69323922fe28fec695001a194c32d85cf0fb6465c31a8629180147ee6b591f9a1da47428fbc6cf0ee21b0a8fac087009e02a28f9c693156547c634b804f00a2060a3a0c03b0d6201cc10a86b7002e1a8c3a083eca3df11f42408ddea35f1d2c35ac0b50d6a1b62358c7090e221a8c35886b70e9246ba8f6d153042d47ae8d48d81184e12048f4c0b50d9e1b4c35186ab0d6e1d148d7d1af00e5479e3b78744a3cb09e412d51e3862208ea8f0c7110ebe1d228efc06100c6359a8eec0830d2611dc3148bf91562091c8edd1490561476635186cf0169475e10a91d58382097a8e9c3111b7147460e58214a39f05d40da51c9848e2ac28e2c65f0ca60ca28cbd197010e1f6c8df800d1aae018434991c5019633bc04080b50da61aac3868da70b5608540e081cb04be35e28e2c00d1aae1f6c8cb91c91af2072c8e291bf22b9473635591cb8da602d28e4c0870d260a7c12d827907160cd411d51c78b720fb28e2c08119dd470e03086930426453c0e08d79053e097a8e0c5ab1b4d465e00691970fb546fe348847d090236748798d98a37703440158138a33303b409c51979aae46148b08d7903960184109870d0d561b4c634807f08ee02d2636c6910ac100363ed91bb232e46148b082a30d2646640c4916d07160c6c6c88c6d071a11dc006519985461a5c349830f075e0e2c18d81911b22020c63682652331464e05a86cf0d461c7c8c9400d8106099400651bda1e6378a8ddd197230a45848b751b981ce33b28dbc06f000a04ba159c2b30169469604982af0d8a466e3b98720a32f466c113919b0546021c65787db234a06440c681890452332c8d49196a35b46b405a51b58ede1b9a8d9c6e70ede1b4a8cbcc2f00be346467991972363050407391ad8daa435409751a5854644c48cd8087195e01a43ed86970d260e2c068838d075e0c6c8d2826123590ace36b82b30e4f1ac439351ada35a36428d7c00907d946b68d4846f001b1a44157914b0e3e003402f80630d46330c66a871521e6092c8d5c5ef19b146a6040808319d946960e880570d2e1a5432f865b0c96469c181859d041d466e1518087195e01a4349919b07160e34187831b226203448d28ccb1b2233cc040846f00be452a8d2cd91234a34ea8d3c08702ea44fa8d2c2631af5468e3b886e2a3371a5c34a82a3010e32bc14587db017606440c6818922de020c8cd8cbb19d234246a58483234245c40a08d3b045e30828d0c08702c6059405480551911466e3ed82a3010e32bc8b78083031206340c8919b1a2a331c6d18483233e4684615517180be45c28d0c22f1b21467e02f803f0282451603780b5228a1ada8cdc7db0546021c657916f031a0644131830f233546762758134a337020c8ccd1930e3e1a8c36791979996)) (q (ReplayFast.packedGroup 6 0x13ac6a083eaa543467c699529f88160fb294ec569095d475606580c10d26453c10991d51a21459e02e91b70ebe1c441098013000e459a94dd1d51b0d46de02e86bf0dd646da94cc48322794a5e69190f31a414a563b58730a5271a4423d847f19b243cc66a529181ce020c1a4815b24d64a3e8da86f2a2ef006405a91770d49461e3af871c9a6f1a4c69b8d790112461a946c0ed25114a2e14d8620a50f4a1c682527183a649c2944c067031e04e2943c3491b194a1622a8d9ca4ff020493f52838ede1cea3a5c7350e954a06043869304ea096a93fc37502b61ccc93ec75f0ded49ee8fb80b4a4f31b4405a5179869202d48bc815aa16b02d425790b50d9d49de14d8630a4eb35e41a48d92a4e7022492a52718d260224139825ca4df353c0cf524d8cb6194c9264c918692056a644c03b007a32246299257192149b655886c6a4d7039c097526986920922933c54917b1499614c838aa4c7020c12452558d264952930c05d033e04bc92fd1b50df949763b5871aa4b71d6439a86cca4b31c743af86caa4af021c06b827f23f91ad635a8758a4ab076414e825e918b231408181091321231648e810b1189494e2058cf6a4a31dac36a5243896e48de28884cca44f1b5c05a516985b20bca874c4551b9132be34a923897fb18a46e74bf984be35f238ac71521d20aba456c8ad17fa2fe4921865f0ca608746758325066232bc12282a122d2341467786950d2618d490fc629156945a653a912d85b20d32657c06119da46a40e5921e915b2ff492188ad225a32bc50686970d2a0a2c1138cf2a29b0cd41d3512d8d2e1a540448087051e1f4a456cceb17fa33bc9218061115e44ac38887090ebe1dc436b871f0562188c89688ad016944b6237861d08ee3412895c0610d26453c10991d519d943b632f865306592fe65fe92430d2648f43068cef225633ac0308bf9071644b406685a70c3a085c31190ec97f32ff49218cef225633ac0308211230a021c306923d0d2e1a4c1c68bf922d244c41d7818901a2122467e8085244e0abc676872304be1dbc0e0914c97f333ac030923d0d222fe40668191246e33fc8798cfd010a11ec8a54bfda4862ff2927c39d19e52ff6928923d0c96197c32d86530d2a1a4c50682c50582301c1c5818d249e2ff419452518c96197c32d86530d2a28341628c07249e0c945fec2250442340c2cf8bfd0ba22fca927c64b0cb61a5411883391a06167c60485dd17e549362e385cb091a1872925c225064949266d58227045634fc1318d92a48f372423e8dcea48b18a460352438c96196c34a924519d2491c1989242a48f1a5c325865f0cb61a541809242a48b33cc34a8231066a33bc56d82ad0c72301a921ca7503ce167c5f95241844e0cb291fd1a7075d48f6153923b853218328d3c0d5234d48c667685ef19f944e605d80d9227142be8578c1884234584108912b05561834153865f0ca61a543498329031a0e2c1c69231091a48e631c861ca46f196c32992358b961882918d1df055e1c8c3b7870d2462453c6ad5231a3be35546c082170b5e362a895c2ab0c1a0a9c9188221225618628dcc05f1b0e36048dc919ca4670edc00c5231844244b2108d1610556084430682a706222fe406681910c4218748d4862304421a4432d8653197e35b42e5805f21e6476c23d8d6aa45f11fc23d86a6a3f3034c8fa513f8176030489f4211a4524584153821100c2196c3298bf9019a0644310861d0c46172c8d483db23f2476c90a847b1b0d2fe63498bf8a45b1864310862308de0aca8fcc2a700c2072c8ae846f0c4218742d3862323f148a6155860ca4470e7c06c81b4a443092c90ec0b522ee1c5a90bc7710e29465e8cb921d18c948563488d8521e636028ffc089245147ee1c682b4a38b072c2dc8218a3671dbc386519784d209946994d4f8dfa2ac63b786ba94131a4461f90f31875227e03092168d571a4423e84810d4f35ac8798d668d47017c05a91b30269183600687db0d22196c32991970c1a1a8c3538d6b197e43cc2e78d67238a48546aa80830902017c34a86331ae2189c2d491ff23b51a9e306800d0cbe194c19480610d4e1a8c30687db232e003434a865b0ca61aac11a86330b8e227c66c8c3f1be2189c2d5894d0282348c8b6829f1b0a47fc8fd489f83c21a4c34890f32426227c50481fb0c522ac45368a1185b20bc244fc69121e6484c90a8c010c4e47cc1238d8a8d571a9c3519197001a1f6c34b86950cb6194c31985c70d56351c6a792150c4e16ac1458d3323fe2822355c65b0c961a542cf8697113e1aac90a828b1422189c3048d8b04c62822508ca1104c636046c585b917d216546bf521581161a4c348829f04be00d422a80cd17f30cd41c546ab838601849058df10d56085431390ec913f1a448798df10c4e16ac5f485951ba91aae130826322c23612353c60d0fb6465c00686a7244632fa353c00d232e1a8c32987db0d22196c91690f30b9e1a9c34a86330d551a9e00686530cb61a443ed91970d464854306889f00be48b487985cf0106072c8a7870b0d4e1c5c12586950c662b6c91082ad1bce16e45fc522d8d2a196c3298d6b0c66171c9108df0913f1f6c349922d113e36146b58089053e097c1c581c1032237b467e8483245702048ae489f80be1f6c348865b0ca643cc2e7922b053e35546c084810b72) (q (ReplayFast.packedGroup 6 0xfc0e2801904960ec42f790e88c1720b406680cb21da187400692490c160e3c5fe460ba1da20b406680cb0c3a003434b8195075649248b29273235201748a1882d24e646a402e914b0c162b6a8b2c0cd019618745fe82ad15b60ab43498a85019a032c30e882d24e64a1c1239164a4931a5c0ca882d019a032c876861d001a0eac978924915bd49860a09260a49349cc1c792491af94bc641680cd019643b430e800d0d2e06541d58adf071e373c23b882d24e646a402e91daa1db1a548768632a537050493551efa3de37ac23c8df2a45f372c0c78ccca2b7001c03950ed905a033406582210c4127361c78349139920b68ad818725363434675808100ba43b46b6922f016a1b3c3b88751019a032c416861d0c4635c4973c569084a12ba94dc0cd019620b431085a721da01749738cff01024a6c06680cb0c421a4432d86530b9643cc2388deca53702d4369876f0e1a032c060869322a6474494d52e7819a032c41686210b4e030402e86910d264b9c23a92ef04be00d40e0845522a6021467e52efa35233b4976c1cb22a54b9e04080cd019620b431085a70182017432d86530d26172c1ed92e70382072c12f921508f647b2973c47522a5451e05a838f228e0ad296bc411095d4a7e1a48a9ca3ab1a4423d847f1b9243cc6e24bf9858a096a416d15b030e063487680cb01820174349882d1aea34146958dcf1bfe44f404080b50d9e1dc435b870317f2363412f825b0382074c1308d53007e454c03981ed0baa380a5fccd050102017489e80b50da21dcc38b86f1019a02ec06086910692072c12482612282056c0af80150a6237cc87984511bd6115c6ee840b22f920b68ad818d21da1a444168d6d1b9633fc5fc8d870692475423e8481237b46f46f651d597f2361c0e58cff01020334060805d0d2202d436886d30ee61dbc38b8745049e17bc6f690f308aa378c1d885b9238f4a7c6ec4bf999fe020406680cb018e030402e86910d26097c01a81c103a611546a58ded007e11f48a980b50b4e16e43678de30ee24ad2416d15b030e063402e86970d22120c8ea83ab238e20b404080b50da61dbc3a292e717f234346af8d6b25d6355a5fcd2d70d2e06340c383ab0196030434886930382070c5fc825f1a6e34446c292eb871e14c456752d789064ab602e808122b120b634b915b031a061c1d58483019603043498ceb19ea339c6778ced071e097c41681c12559471e34b915b031a061c8ea83ab0906020c8e38ceb19ea339c67781cb071e4ab28eac483019a030402e869123aa22b467592d7235233b491880b50bde43cc22a86d3242233e41d8876f19ee1d1494f52d7819a032c06380c100ba1a4c12f9281006a070462b807f007602d48a986cf0b4e16e43b88cf9256b1adc96b51d58906456c0c3805d010202d4369876f0e1a4ad48ea8d0ca56b120c02e8081016a1b4c3b78745238e4b9c36a876b0eba1b3c3b886c30196030434992e90a62361412d928104c24ad463b52e98ad2153a271c4e909c6191a973c0cd0196030402e86910d2610d422a80350762097c6bf8d5525b24852971c05d23894b662dc929ea38f0304066869122b606340c3848300ba020405a86d50ed61cc496c8455076243cc369876f0e8a4b8c6868d210822471a971d0ed22b6061c2ba80c10d2203340c6848300ba020405a86d50ed61cc496c845108ae43cc36787710ea21a4c971834925cb15a455452e39b8a15a420884a8a5b31a4496992dd1b914b4e1a4837aa5271a443498d1b1a460d242f785311541456e876915b0196030402e8693196632fc66e808125a64a4c96c8cc304be00d49718ce322a6033406385a70b72100466a52e3a2b632cc8768cdd019a032c65f929325a6020402e92e0a5b3456c8768cdd252632fc9698cb301020334065805d25b2338c970c62125bf169c8a9d15304294b668ad8cbf21da33749498cb30d224b6466c92dd8a624b6e2f78bcca5b332cc04080cd0182017434890f308aa33541d885b919a2102c8d783eca1db063c0c890eca5a7032c06086930382072c12f8cc2a52f1a4423e8481252d478e06680cb0c4218742d3862323c6085a956c05d016a1b3c36987710ede1c7c38682b5042a182456d51e3a1d60ad28add2ad025a032c96992d522b633d48f18ce6a5ab062c0c88d1aa2b7032c09692ad25a64b5432f865322b60cb296bc3fb080601ca966c5ab1b99456e96692ad025a032c8f1805d01ce456c691847b0102454c8ea515b819a032c06086910d2643cc22a8d21006a13ac12f813522b6344296acdcb23c63492969c12d0cbe194c1b9832ca5a3098412452cf99fe062c67352cda55a04b4065865f0ca634348f1832ca197016486552cb84c244fa95cc05d25714b261a48374a58f2ac439152c581ce020495f815a97f3032c06086930382072c5fc52c38832370a960c05d00e94afe34886f10ee61bec95ec1a12577158c2ab52ad828204b402e92af19d6020493586e90ed61b5495680b4a57300fc03752b580764ad2956c65f0ca648bc95652b78b4e188295ac16701254ace6c692711aa54ac63108da8a55f05048b352ad9ada0644196514580ba4512955c0cd019611e423e8de31bfe4aa62e18620a54f17bc6f652a580ba010420f8070a45f1a4491752a3871e0ad26a0c0cd0182017403686911a8e43cc22a8d450762) (ReplayFast.packedGroup 6 0x20b493991a900ba373c68d816502ce02d464b8c6f0da2495c89f87731a7e0984352871715b531c623984ed105a49cc8d4805d016a1b4436986d50ee61dbc3b586f10e2e1d143ae8c89190a061c0c5913d18e246840ad8cb70026039407382491906098411291a71976099c62a51a18316061c4169273019a030402e869106924bd46618d871b0a1044275845507620faa89ec6910d262a941a48cc31b0e13ac2a84c7182c620b493991a908e601748e380b5191232140c581870da61dbc3a286d10ee61c5c37884ed02ae32dc63891a1044a44f48d88261049235040e28cbaa363033405d80c10d221a5405480af00421154232513d8d264c0489e8c54a3431a4c0468169260244f46414c71905a49cc8d484ed08e6471c02e80b5191232140c3818b196e4c14369876f0e8a1b443b98717044a46849868d4104c244fc6384d41905a49cc8d48249049a07146a98d4b0bde35028d0c03b082220b493991a91a6711cc68fc05d016a342636787710d6e01ca65bc693198644f46c34c89a5e233da642c82d24e646a4239805d016a1b543b5875d0da61dbc3738c851a22322497b8c9ba5d2361a642cc85105a49cc8d4847300ba02d436887730e2e1bc4276834902b6004c1248261260d32264169273235211cc02e80b50da61dbc37386cf0ee21d4406680c10d22344420892f71b0e14c42b48d850952115c2284c85905a49cc8d4847300ba02d436887730de232146448c8d06924c140b080e519353236688816519193226642882d24e646a4239805d016a1b443b987170de232241a48161002609241308411234132260b1882d24e646a4239805d016a1b3c3b887510d6e13b405d80c11a2210440b38c6524ae01540558d3308ae00fc254819900e132160b1882d24e646a4239805d016a1b443b9871709da0aac0ab93091a123214003803f191234cc62e92cb049132164169273235211cc02e80b50d9e1dc435b8d1f0aea063c98591b1196e3214208813d00e146c60b291b119054c2e68f8575031e158c4169273235211cc02e80b50da21dcc38b815709da4c2468481630d9e1dc43a880bb01824c2c98691b118b21044055930f88ae12a28d8c82d24e646a4239805d236202d268fc6910aae347a986ccc318aa32ec89f92d1838a4b42098c05d028204c2684c1671a2234240e282670491347e27681572612058c1b981931a3e05940b3930d0d264b94653530d89da20b434b864b0cbe03b4985812104560c02985c82d24e611cc8d48055260a31c268fc82d24e611cc8d493051a3d4c26112882c89d313a43235307a342104c6dec22b1b7946864169273235211cc02e80b50da21dcc37886cf0ee21adc27680bb044a01cc002803b007e056c68491a118b94c1602e92f2a607017401c8072a60333746538c7b01ce05a40ad52ff89d6336297ec82d24e64bee45692311a094be62f78444a5ef20b49398ced00ba4bda4d2c82d24e63444676805d0d2e31940c08167134a361c97bc18f2536330a4d2c6910a62269297ac1870316330c6c384eb0a621542979c0b525e31b3c3b886b700ba4b76020840b00e54b160a092c4a38f11cc06680cb0c3a188c31085a7105a49cc8d480c100ba1a448e38411016a1ad436984ab0ede115c3a2845107da0edc6f851c7819a032c31085a7105a49cc060805d0d22104c96e91c725e20fbc1f684eb07620edc22a8cd9030e348a978d1a9235d471e02e80cd105a49cc8d480cb0c42169c20986b50c3a188c8e352dd80ba033441692732352032c31085a708261ad430e862325ba471e2578563235e017434883ed076e155c8e352dd80ba033441692732352032c20986b50c3a4b3e311929ca5631b6405a52858ad242d2929d2d51b9606246925249861e36e28eacab10ea913b641680cd019601742768cef23aa364c0c4818d0322003468a8cc71b461884954814101ce169c6d38d99082611fc275813121ae0fba8eac4ed019a032c34a91d5237e48e46d451d5905a49cc2768d7919de0d2406680cb0d221a4c8ea8d9921e636749548da923d317bc55b443d8692005400b8161087a093a8eac82d24e646a4276805d016a1b4c3b78745019a03043488da7082647541f683b1076e4a128eac0cd0196169c2d492b0a27b13ac54d44ed819a032c34a923909d943b620990b780ba47a2305c47d23a913b64169273001a182c8d480cd0182017434890ed09da34146959287030e062c6718dff01ce44f405a86d10da61dcc3b786f10e8a05842988df321e611546f583b109d60fac2058ddc89db0174416860b001a49cc87691a9019a030434890b709da17bc8ea80b50da61dbc3a2924919ce4b3c67e818721e611546598cf9076213ac92983eaa38f0334060805d0d2237b487984551bc60ec48e351d58d224a5c24191d4a4930d2441692732352467602e85eb816a1b543b5873106f513b68d48d1119da11dc0c3818b016a330c6c386d10da61b5407387730ede1dac37886e70eba13948ce921489cb039c29885eb02c215441a384ed09ca191a85bd1a90d2222b485b8d1108ee061c0c58cc31b0e039c35184eb179a14c490a50b7869242da8eac481031646f28b2d0f31bd943b693991a90d224b5468d8cf51b9e35f46e58187199a039c96e90e9a3aa1a446e490f31b8a2ff627586a295b720b49398d7d23520334060805d0d22)))) (q (q (ReplayFast.packedGroup 6 0x204220c41122f90fe612f841103a6351c0c9c0b5007e34220a9cdff09d6338a03ac82d019a032c348815300ea33e487992a925f901d60a9882d24e646a406680cb00ba064c03a81870312062c65b80b50da21b543b9876b0de21c5c3a7875d08824aa4348844121e613941fc8c7101ce05841a492db1b910fe667183f91b9d13963488d7d242a330c6c38d8d09ca2f32220ccd51b0237141fcc0e70692058203ac193105a49cc8d4805d0d221a4c1fc8191031e01d427689a521e611042cf86f10ee61b4464180b48b3f05740af80e706923332220c82d02a649cc8d4805d08822aa405a44ed80ea0fe40c8819302a61a4434981630b3e13b447990f31907324492348f388ee37aa276c1630b3e01d4416815307f206440c7819309da49cc8d480bb00ba1a4405a86cf0da21dc43b986b70de21c5c3a78c8911e643cc63880e702c20d2468d8dc92586050497c800900e131c66668cd9087a4be2479cdc5069223ca2cfc075105a054c1fc818f24e611042cf407581960334416815307f206440c79273255236044d28dc5069201d21fccc71105a054c65b819324e646a402e80b519060c3c0c687db1936325c68c869121e620b493991a900ba02d436887730e9e1b3c3b886b70326332c0a083f925f236d21fcc0cd018e01741d8800907f2100c0384c9b82a636c264bc82d24e635ea641c6d50ed61d7436887730e9e1c5c37891a90d22320c0af815d002a325c1a48dc51b9e43cc97c8dc8992f1b543b5875d19363442641c0bb01821a440b18c831912327c6e28d1b21e605940b38dc9192e31bc2f780550886115c0554c9f8d221a4c648c349154932266958dcf22820d24130816100260922641c6911a22361c2a78199126931c64168153196e49cc8d4805d0d6a31c20c9c153105a49cc8d4805d032606240c58b9715b632dc05a86d50ed61cc49694c558692182e34991e886ef33742988cd88327054c41680cd01961a440c98191031e0ddc62a8c83134a43cc954924706923224962860a9913338c23e8cd8934b063c0c88153105a49cc8d48d2119aa26940a092be990749cc6c092a9088131561bb8193031e06440a9882d24e646a406680cb00ba1a4405a86d10ee61bc438b89a521e64aa45548c5502b6004c073824f2356338a62ac19306ee2aa436787710df206442a38691069232ec68d4aa98da61dbc373882d24e64bdc68849a599aa36046e280e719210dde0c9818f02ae0ddc03a89a48c17182c69549a582a611dc2388c848883485423e8d8c80eb054c276882d24e646a406680cb00ba4aa46f38d2119aa3604212814111e61c643b7807486ef064c0c7837702ae058c0a984ed105a49cc8d480bb0182017434880b50da21b4c3b9876f0de21c5c3a786e70b3e23cc87989a51a564b54691843d0bde11041268457012209840578c58934b055c0b1818f09da20b493991a900ba05940b3929b1906315492b930c91e7058c690816502ce327c63a9257227e4b446a2459f905a49cc8d4805d016a1b4c3b786e702a613b490a8d111986269492b92a086ef058c0a984ed105a49cc8d480cd01964aa46908cd502ce31d492b919f1a89064e0a9882d24e646a402e8cb706ee02d4369876f0dce064c66e929b1a49064e0c9882d24e6054c1bb8cb723521a4429888f321e6348c2cf8cd891e7054c41692732352348466a859f828245c20c9c82d24e646a40a98cb700ba2b6c1bb81930b3e1f6c05a86d10ee61c5c348816302ae23cc6448de291e7055c0b1882d24e646a42768153196e017456d83770b3e02d4369876f0dce1d1436887730e2e1a4429888f321e6348c66c816502ce328c63b9257227e09846a048f382aa055c3498d2119aa04c42a485751551167e4168193061e054c06680cb255236c203ac6bb00e90dde4168153196e49cc56d91a900ba1a440c68b97069202d447986cf0da21dc43b987510de21c5c638815b000a004c124824f04c20ddc6f18dff21e64a9a1bbc82d24e646a402e80b50dae1d7c3b686d50ed61cc436787710d6e054c27680bb0196192c32d86950d2614c46428377071a0b541128dbd0c4601cc2cf86110baa2ab265bc0cd01961a4465b92991bc64aac8b24cb7a55211d46f148f382c620b4939815315b606345cb83492352017434880b50d9e1b4436a87710ee61dac3a887170e6231c44798de31bfe322669290f302ca059c6f68ca718f617bc89f8261049923ce5cb83490d2214c4642837711e63484879929291e71a4c0cb88f2990b1a4489d4c7182a620b406680cb0c3a4aa43118de31a424b9c6f34b978d2237146e590f30a62372256dd2150a62361a0a9c82d24e646a402e847302a6322405a41538d222e5c0a98693154a2e5c0a98c8518e22b6c65b819125aa4b146664cb788e620b493991a900ba02d45cb8cb695b72e5c0aa8ada972f06245cb415382a611cc41692732352017405a8c710d221b3c3b886f9196e151c0c892d5197748bc0a092bc996f1b4c3b786e7190a20b402e8193061e346494d8c8525e23342642c18d172f20b493991a908e6017463880b525e2370a0a9cc71238e20b493991a90d22055c0a98adb032a061c0c49253199a35f46e784eb172e17bc8744adb95b6064456d818d105a0c3c23992732352017405a86d30ede1b9c68c8ccb026213ac6dc4adb82c631c423991c709da) (q (ReplayFast.packedGroup 6 0x194c34890f30cb6173c559860915761a543184a9b9aea194c34890f30cb6173c34890f30b6f16dc6f5482d905a11522dbc693156613962d78e02868f0b4c03a8693068e13949398adb1afa0a8c1c5800d06360e348ba8cc31a22039c275926102ae2a6a272c2d3068e26fc94c808109ca16dc14f8b971abe16e46518dc28b6f13941698347137e16dc2d94d41873a356a2dbc69101161a4c12f803508a6115c12d82610ca643cc32d85cf2532020402e80b50d9e1dc43618dbd1a824a042db49bf8fb6373a272c3470d2216cc87982d32532020402e8d7d239a1b9c8dc8cc3062235ea1a3c2d32532020402e834724e62b6c9798d7e868f16cc0458691068e033c22a80350d26139414a825d05a6194c34885b321e6196c2e7808b08a24a64040805d016a1b3c3b886b709d216de34a869308da18d405389bf02ae2adc5598609157513a602e8deb25ba3772272c5b301161a441a380cf08aa0ec4228845709ca2b6a1a3c5b305a613a49398adb0a5e49cc6c6834707731a4487986950c6216da1a3d2732532020402e80b50da61dbc3a28d8d068e0ee440bc5a91b1513a616986530d2216cc879865b0b9e022c94c808100ba1a5434980b50d9e1dc4361881709d2096c12f8261006a114c22b8d4b02ae2adc5598609157618d49408d411b7b00ec04b4d4b88ae098402e80b50d9e1dc436186530cb6173c34a80991a824a040538635137f26fc4dd8609136d35066308c751a131044554c5b9216d13a616992990102017405a86d30ede1d1432986910b6643cc32d85cf0a5e1a4c56d8d550b722acc1a383b980ba104466a83ef077213a240bc08b010201d434886931b1a097c01a918308a51cc62d48df08b6f1a4c55b865b0ca62aec30485c5156516ce16985310a5e4a64040805d102e02d436a876b0e6216cc6c292d3247a37222d9d2990102017405a86d70ebe1db40618df30d2a1a4c14f9255052a37246b586351b3a18a455d8611068e16dc2d98646902f14c41698df32532020403a805d1552320c6c280b50da61dbc373870d199a01a440b8dc9001a0c6c8ba83772536348a40bcdf30d2a1a4c1a4881701a2342406e86351b3a18a455d4d098d2615d49728d22999b33346b54c8380ba1a4c044925504be35ac01380350382074c6a380b5007e1b3c8a987710b4e4ad49054aa98a620b4c94c808100ba12441ed8aa91b0a02d4369876f0e1a320c5cb8ccd1ad633761878db4999b01748a74c838a6237cc34a83490c621a4c55d86251be12aa606282d30a624a64040805d0d26495412f8d6b03824562169c69105a62aa48798de31bb201042058c82992f2ac438c4c83810234ca554c2d31bda020402e847119060a941508aa91ad9320e1698c83199a361c31085a705a637b4238808100ba325c6688de325524bb46b64cd188e201741db8cd099ab0174668c41107d9333630e80750d2a1a4c044825b04be009c06882cb0c71320e1698c831bd931c63b885a70e3e31c430c4cbb873a36e264bcded08e2020402e91ae99070b4c2468de308220edc238808100ba02d436786d30ee21dbc3a8874507da169c30c8623095611646ec419380ba1a4c12f81d30326352a276c47f0b5e43b2169c2d3054a033c061853101021a442768c8321e6114422a84570762325c2d386170c46020402e847509ca02d46e986cf08321dc465bc7510955328e20590b6992f020402e847509ca4bb46b34c8380ba35ac479c475232113b616982a10a6213b22cfc5691011110634a863885a701d4348869505a6022c244845108aa00a464142d38882325c29882d3010201741bb80e708ea02d436786d10da61dc43b9876f0d6e1d4437887170e8a1c340ad8ca3018a02fc2468ddf082223cc2cf8248939b09944e64c9780ce0b4c03a86910d2a110464b808b09121144641c0d1190611b264bc5310102017423a80b50d9e1b4c3b8876f0ea21d143868c971947187431086230b4e326c6ef92a923a235aa64dc47500ba1044257854907dd325e040853100ba11d405a86d10ee61c5c37886cf0ee21adc0338075018a02fc2468ddf082223cc124859f02b63226070813891e701748ad459f82c61a54130859f08ca02ba2cfc6950d2611a463b8091151d1106298808108822694276c59f242911063498d8508ea022492a825f07f2070447942d382ae0564169844119120a9c2768dca9913337403a869309da372c1c5838d24c234948b68db898e3188c15a482d80520342220c82d01021a44638808b0912114422a8457076232241538441172d322634a8c7101161a44244845108aa11b4014807501a2320e06b8cae98e320b429882d302b2055c03a869306ee3724153838b071a4984691916d1b690b4e0ac82d309da474c6e54aa9a322361a276c0810d260d246c3808924aa0a844d2825f1ada37b40e081d31a9600fc02e847122a602d42d386d10c421dcc24686a52466378a169c69300ce20b42768b97054e01d41c583110a621a4434a8aa90116122422880d10c3a0b4c898846c89db14c4416869109da2aa66e483111b6920b629880810d260d244168adb01124954150825f038223cc4d2c69301120a8412f80350d22122422a48f380ba377c6b5848d08ea4b82416c3490b3f11fc29880810d2213b41fcc05d0d26361404482a107f113b6045848908a2115422b83b109cb) (ReplayFast.packedGroup 6 0xb4c247873102aa2a3c939800d1af92a3e169848f08221cc44df848b08de3174362c05d00da35542dc91ea82ab1cc40aa927322de35f20aac73105a6123c4df8487091611bc040805d0cb6194c2e786c5239a2a3c0aa8d211aaa46bc8be4a8f8d2a023422d8469151d473690591f2951f1a4c54746c58e620b4c23780cf010201d43498157239a1b140aa8d211afa0e2c1ce8d7a82ab1cc4169848f137e121c237815518c9473639882d3091e26fc243846f02aa3612362c03b08b6025436287730ea634ba8e3c069052e03428b6c65b0ca645b28c0c6b70ee21c248a747318d220b4c03a91810e6146c620c84a8a357022c34884550052114434a829719460342398c2d300ea1a44398846f0ac1468615292a89a8b0e3c53f48178cb6194c14d86212402172a398c81705a601d43488731234231546a251a18e620b4c03a869122be15828cfc05d25bd0d1e0408346a2bf122c2478dea8e63205c8af8c550822020402e80b50da61dbc3a286cf0ee21adc8c1873119a9460e02e800900e545c62b184aea2bf0b4c34a917122be460c6f9848f233b0a9491c515f902e020402e80b50da61dbc386915f1ad647442d78df0a2e3020402e80b50d9e1dc43a882d300ea1a448b88297230637cc247861d0aba188c2b192d6a307205c040805d016a1b443b987170d9e1dc43a886b706920b4c03a86910d26104469784570876116c9818811049a158413080bf091e02b4640517187b60b4c32d865322be37cc247916d853648d28afc8170102017405a86d10ee61c5c36787710ea20d2416980750d2234bc21d824f0ac2072c2478d749a5f1a4420892bb0951205e16988170d2201d48c0481785a601d46f3917122da0b4c040807500ba1a4405a86d30ede1d1469792731b0a205c8c14d6380ea31b240bd273102e3342697d16d05a6467462e8d2e9a8b44cc6ef4d2f85a6020469780750d2244cc6b34d2f80ba02d403a869122be0224349825f03821b4c3b7870d00ba084a62ec08100ba02d403a869118ba457c04486cf0ee21adc02e869304be074c697803f00e6102c6b14c5d8112017403a86910d2616e42b080cf04be16ce0e0915282ab0224040805d016a0b4c03a8693052a49c4690825b04be09840e081552402377c36887730d4a1b3c3b886c3010201746a28c75007e16ca0aac08100ba02d436887730d4a1b3c3b886c318ba00fc6a38d6b18c20edc0aa4d4780ba44c262ec6d10ee61a9436787710d86020402e8d4718ba0edc01d815582aa024a8cec08100ba02d4369876f0e8a01d43488d851aaa45f48c1d1331b0145f62dc8cd0a2db0b4c6f3807522da45c690091eea2db3634040807500ba1a4405a86cf0ee21adc8b291331bd54596208808900ea0174348869300e600ec01f85611902354c06791e4a2b71b4c3b7870d1b1a022492a8d7500ba4acc8a0c1c3042544ee23984711bbd43b634a82a1247143a602e86931ace360404482a123ad379e34880750b69378e34885b5891e15821a3c0e70d450b4e34882d3068e16d48798de321d243b46e58dff1bce1204040805d039644c62dc9152a1db0d248764abb8d2a1a4c3148635157543b61dc8dfea1d30b4c1a38dff0d2216d48798de30902022c0408d8724aa35b42dc90e90d2243cc85b8de2a1d31a4487984111bc52abe2dc8aae9a430a5494045b5868e37b42da8d211b95379e9248d6c9a430b4c1a3860d197701d4349829919760e2a2dac2d3068e37fc2da927318aa361a559c24f0026056a2dac2d3068e37fc23e808100ba02d436887730e2e35b42da8d870bde0d240e5824e8b6b0d1c6b682d31bfe11f4040805d016a16d46d185b78b6e189c6fe45b7811202d4369876f0e1a1a4c8ed826104ba070410945b581121b443b986a50d9e1dc436183470102017434982952502096c12f8c7b04c2070401d85b39b7a024c21c815582aa00621a3c34705a616cc2db8ab3137e4a64040805d016a1b3c36986d70ee21dbc3af87510e8a1db42da800d1b262e5c307c62915b6183a2dac2d3253202041a385b30b6e2acc4df805d016a1b4c3b787450d9e1dc43a885b50d2243cc3498ab71a422b6e045805d0d22104454d860921d12a6e208808b00ba1a446f345b5810214bc0ab834b052e017405a86cf0ee21be434890f300ea2b6c54d85b18b6a16c432350e9895e12ac2a4845707d60ec42294ab381020d245594de799aa0fbc1d885491bb34c3c2294d4b8c56380a559d29923392a6e20890b68b6f0b4c2d98347153616dc0458691019e11541d892990102017405a86d30ede1d1491d82d3137e01745cb8d5f25b2370a2dbc69121e609141b983490552194c32d85cf0d2616dc5598ab70c120afc55d45b78ca6196c2e785b71ae92a6e1a382d315361a442d990f31a96376494c8081137e017405a86d30ede1c348e2860d1abd37663068dc49a970b4c94c8081068e2a6c4df805d016a1b3c3b887510ca61a442d990f30cb6173c3498d4b15662adc3048dd91a4337148ba8d210aea4b926ecc4110b724a746af91751a19352e040805d016a055c6a58d409b9f37141c5839d1b61352e36787710df201d46a58adb9b8a2b6c8ba85691a41350603a86931abe35041c54d4b8da61dbc38692e295b71a4c6e2838b22ea0e340d18d2095370b4c2d9834706922b6c54d4ca381ae11b256dc693156e))) (q (ReplayFast.packedGroup 6 0x10448af8ddf0326110c21f85ef00120f9a272c08100ba02d436887730e9e1b3c3b886b70ca6123c32d848b0b9e121c064815509ca377c0c9887da30610fa272c08100ba02d436887730de2055403a86910d2613941a48161153e038407385b90272338a272c08100ba02d4554915a82a70554040805d0d22054c272887f10fa357c6e2806b21e6372463f89bf016a1b3c36887710ee61adc3a78a8f0762005c8c18403190531fe14d86210b4e373463ac4251ae121fe348847508e246f243ec4e502a60554040807500ba1a443498c7f016a1b543b5875d10fa01ac63a8d6d154a21fc2a783490ad23554686829501ba034263ac69121e6020402e80b502aa1a4c63a8c8d19221b543b5875d0da21dcc3a7815501023502646c40300d6020402e83b1002e320e96f83fa98eb1a440aa869318ea324434890f300d61b543b5875d0da21dcc3a78155010201d48ad8ce10a9e323414a8c83059610fc6bfc4a317a1323690a843f08b235fa43ec6910cb6194c3498deb0b9e2f1c5528bcd10fa18241a48bd11b020a541654c7f82aa01d4348869322da0a6c30e862100d643cc31185a70596323463f8c911aa931fe0aa808100ea01743488693016a1b443b9874f1ae210946f88d8b087e116c1a48c7f100e373e06b80d09ae3017405a86cf0ee21adc039800722a53236040805d002a32346b68d71084a373c05a42cb8d26022412d82cb01a1373e0aa808100ea1b3c36887710ee61d4437884af253a05742b18d0d02c6337606e81b6991b005c040805d22a513960a981550102017434880c5019e11bc2728dc521e612346e489bf016a1b3c36887710ee61b0c3a78a8f0012323496d8d7c991b1a4c690825b18de098422d8096951f4be421f8d7d08b6348463744e588de054c0aa808100ba1a4434984e5016a1b4436a87730ed61d3c3ae8a8f21e633746468c911a831a4434a8ce10a9e127c21f8b37242a34842344ce19bda361c21f8d2108b631ea646c15300ba0554272846f010202d454780750daa1dac3ae8c8d19ba100c369876f0e1a03241d8801707fa169c10a4c8d88de35b42a785630ad232346864cdd8d22055434a8c7519ba2f3458283f7178e18243188bd099bb1b443b9874f08de05540408c85087e11646ee4c758d9e1dc435b918297f30e940da4a8f819e03140aa86910cb6194c3498deb0b9e2a945e68bc7069218246c08bf917a1139623780cf018a02043498489091a377c05a86cf0da21dc43b986c30de21c5c3a78193087e002421e83e79b02348412d8c7504c2025a0c9c4591ba5054e0aa86910cb6194c1ed815322da173c0c98d5f0c1626fa0c9c3db02a645b4208847302aa020403a805d0d2202d436986d50ede1dac3a2875d03262a3c06e83e701161154014803301a20a5409c913c87cf1b4c3b787450da21dcc3a7865307b6196c2e7847302aa02041f38cd509ca482c2dc843f17774be422d8d551a423182272c6d30ede1d1423981550ca60f6c32d85cf07ce33542728d7487cf1a441f38bc6951f0174239841107b645b4369876f0e8a064c36887730e9e1bc436787710ea21adc329865b0b9e05543488bbb151e022c228845508ae0ec4255920d19a92a3e2ba841108e60f6c0aa8081151e335490585b9088a35b4686860925392eee2ba81550d221a4c6ff8d2b22b615a494f4a8f82aa020402e8691001200541db83e700e2057469181991775064e1ed83eb07de0ec41db834b241637ca0a9c3db02aa1a4432d865302a6357c0c989bf0b9e182e2dc8bc6832711cc040805d091237248d78cd10b5e37320a9c41108e60f6c040807500ba2a3c24880b50d9e1b443b887730ea21bc466e81530326032406286910272323401985631bb1064e064815500ea182a0a9c08100ba02d436a876b0eba033c06281550d2644f40a9819304be13ac0e08d47197d3376369876f0e8a1b443b986f10d9e1dc43a886b7017e0314208847302aa020403a805d0d220fac1f783b100120054229807102c2057422b834902c612a48ad8563033216e40db8d0c951f11cc040805d016a2a3c24480cf082211cc03a86cf0da21b4c3b887730ede1d44378874507f233542d386190c4612bc2b18c8d817e197c32981bd074a0c92547c4730102017405a848901921044239815500ea017436886d30ee61dbc378874507f20fac66a860b151e16bc6b684eb197d2a3e6fe84eb19c11cc6064860b8272033c06280810d2600c407080ed04be05840ae834919190fe60aa8081002a0edc0b0834907f116c634a82d3854e48e20aac2d30d2201d40aa856086971a440acc08b08a9055639882d30916123c0aa8dc50c1a01d406786930e620b4c2458dcf02ab1cc4169848f137e121c34a815502b218d41a5800d1b92364c2f7924486970b4c247869502b218d439889bf02aa121c245846f0102017432d86530b9e16c41a580b48b6301746ce920b23b90d2e369876f0e8a1b3c3b8875108221a4466885b91aae155c314917082b31cc41698487151e056466e8dc882b3056439882d3091e26fc305815482b32a3c1698487019e1cc403a869302ae05641a58dc9071645d418d838d1a46498466c434b88de020439882d3091e26fc0aa805d016a1b4c3b78745069614cc2d88cd0951f1cc4169848f137e055423780cf0102017405a86d30ede1c348e28d4082ab) (q (ReplayFast.packedGroup 6 0x1224246887d0d4e11bc14d860a90fb003467c46a7801a33f2305c00d115a10ec2d8c0850822017427480b50b4e1b3c30c87710c4632da274c05d010a46bc6684445871e29f2221c16303690b4e8df8da8858f11bc87641938c4e2f420aac25d04c2476a0a9c5c7178d0036006847308ee11c443f8de7190900360a981930c1a054c34a81930c6a05541638bc903261114939808100ba055400681530d2a18d41638443016a1b443b9874f0e2e1bc436787710d6e1a4434982d2888b064c16381530d2a18d40aa869118ba064c040805d016a1b3c3b886b71aea111403984191bb9111600392ac88871a444df8dc51afa18a487984e8887b096c6be42d3990a3634943843d19062a8c250843e858f054c34a81930c6a00340aa86911b3236a455290f31b3a0b4c6b18da3058e020402e80b50dae1d7c3b686d50ed61d7436887730e9e1b3c3b886b702aa153c30884a5094621f2169c153011249546ab8155010201743488693019e097c0e09153058f2f343048bd0832700340a98193058e327c1878cd4858f054c2d8808100ba12346b391ff016a463c6c04193801a054c0aa86910d26064c9398c9f091a31fa0c9c00d03260b1c0a981550102017434882d31b8a357c87990ed1b9235f405a81cb0da2467c3b986210c2e1bc43a780c3017a188c8ed826104ca098c6378d3f00ae02b4054845702c6110c123815e85a7054c34a8639010201740068193016a1b443b9874f0de21b3c3b886b7058e055434886930c2e0b4c1a48c8302c22a8c00a80130942467c21f86a685a700340c982c70c3a0a8464884251b150b1e040805d0d260314067848d1ace02d4369876f0e1a0b1c2d386190c46476c130825b229e3602163cd6700ba4744874419382a6020434a8d99091a43b48d08d791aae072c8cf86390c2d00360a981550d22196c329869507b6064c31a82d3001a0b1c2e78bc90c16355a169c19305a649cc0aa815318e10b4e0a9819302aa020402e80b50d2a18d420886cf0da61dc43b786b70e1a0b4c2228bc98c521b12222c05d179235d2169c3db0ca6196c2e786911aae182c6d44193888a054c34a82d302a611140c98c9f8d2a46720c9c411010201740c980b50d9e1b4436987710ee61dbc35b86f10e1a320c1a4914f1abd064e22284110102017405a8c91134a0a8495b81929923020402e80b50da61dbc38686cf0ee21adc6aa8bc980e6001c10944e99b9217bc5e4444582aa054c2749273088a0034638c6950c6a2a94208808100ba1a4405a86cf0da21dc43b986b70de231c4641834918ba26fa641c155010201746414aa58d221a4c93a8aa498e31a5431a86911af2363462ec62917a11116244848f09d249cc067841100ea01743498ce107160e34187831b18ba10440a9808100ba02d4369876f0e8a1b9c6488c711b72111497f4c719b4613ac6634c5d87b6361c6c28cc3076e46e427586ed0e960faa362c69117a113a60a98c710c1a31c42748411048a05543628c9f1abd1b16040805d016a1b443b986f10d9e1dc435b81551ae201cc2dc8005137e4a1c0b044e982a6033c0628693082231c4362825f006a0f6c040805d016a1b3c3b886b70ea23334274849118ba4592274c41107b61a442298457095618a427446c587b61b146c64ccd9aae34dc6d481c31a8d31c62478153010201746708ccd1ada02d48c78c70999b338c03a80cf0d2633841c5838d091210440a9808100ba02d4369876f0e8a1c346848ccd088b020402e80b50da61dbc3a286d10ee61d3c0aa83b719a211142d3922d048e3232684c05d1b3a0edc1f58d9109d60c446634ce399c2054c0408c71819e0314349841100ea0e2c1c68c7104b6098402e80b50da61dbc386914b018a470c6ab4c7180ba35e46aa80b51ae231c43674ce18912033c0a9808100ba1a5405a819319b3169c547c6390c31054e03a8153151e11bc239847708e232148d091ab1bbd332e22d883a951f054c5479175061e0c6c040805d016a1b4c3b786e7199649ac0a08d1899ab12346d84cbba4be0692648c3eb002a0edc09a8cd8991b1a443498aa499070584002807298ff37146488d8087f315a42ba83f8951f2a3c0a992731af636ac0aa8c9e951f08ac0a943f98d222efa0c9c6d30ede1d1436887730de2334466a83f91b91054e03a815308de11cc636887e82a7064c0a9807518da2a3a5ddc00700dd064e0c981530d260a6403a838b073a2a3c9008db0951f2eec8ba8575151e32ea5ddc07505321a4c1c5839d22ea3462547c1550d2208662b48bbe8327064c0a987db0d260a6403a838b073a356c0408d088327054c2468693053201d41c5839d1b62054c349829900ea0e2c1ce8d5b091e054c349829900ea0e2c1ce8db902a60204208805d016a1b3c36987710ede1d443a2870d0326335400b8218832745d414c85a70b5e18649678d2882a7054c0c9846f1ac5064e0c98d5f02a601d4348856102aa0204245848f090e37144df8dc90b720edc6688a8f0e862aa63b9874e8327054c03a819308de11cc23b8471102e32120c9c15300ea1a440c98560953f022414a80d089cb022c22843e78692201a0c9c15302aa020402e848b091e121c05a86cf0da21dc43b987510e9e064c6b38d6b1aea0edc5dd8d2e8327020402e80b50da21dcc3a786cf0ee21b0c243848b019e03140aa869309ca) (ReplayFast.packedGroup 6 0x1a5c8fa919902fd1a9e2ba86911af234446c3860f871e14c42b48acc868b1a5c0aa83ab0d221a5423481810b6a1a5c34a828f0d221a4c2ba860f06920d14298897d15162a7453e89d10122066c62c460f8aea35e46328d111b0e116c1c7856915810b2e040800d184a309c615806108e20d240e580b50da21dcc3788717049209841328263181e308404380570596469c06a8c13015203940b1815a85970d2434885b50595182e0c3832c82ab197c3298155065916c6030929082ab05540c781870b6215d40068691215e311c10c8c1c88ab08dc1d443458d2631ec692816708b625ea165c575001a1a4434990af188e30742b48a9c82ab0554006845482ab0204165869302aa022414a825b04c2348493885b1001a30fc0068c4f08fa309403083448b3f12e485442cb801a167c0aa82cb091a182a165c69301120a5412f802705961872305c08102aa022414a869304b60984690927123be44ec2d8800d187e0d160068c21181e011422d927b012d055632f8653065a05541a292fa89d30af406843e7857e03421a2c155068a16c400686910cb6194c3498c25186630fc62783490bde2a8485792010b9e2abc61d4155868a019c006829b02aa0374274916d01a248042d88c19001a1a4434990af07ce30ca274c00d09d2167e2d88c1889d3123c006859f09d216c4623459f801a16c461f44e9868a46a427487730e1616c42cf45ed8b9618622d8c65f0ca608dc192459f891a477c006914f184913a6298848d08de1d3c2748dc5076e10fc22c8dc282ab0a6c033800d0d2a167c4568cfd1832339c06d815522da03449008087154a15d467f8469087615a441e459f85360d148d4815522da188490085a70b3e35b46f68061039611c48a9459fa40215d41ed829b00ce003434985b1215e2e5c29880db0692348c2cf80d08b6348042ba829b00ce00343488c8d069230cc68d80db0ad221bc06844e98692138e2988c8c868b003461382371af5055624691df091e11bc8d480b5068a055222acc19046e33ca1a2c46f091a477c05a86d30ede1c34062829b068a44ac67543458cbe194c192846f091a477c05a86d30ede1c3436887730de2123c00683450692115411b82131849115600981cb02c235ac2988d6c8773493430c4345801a08dc61941558da21dcc3788d7d1b0a33b46c385310e6101d63b586e0801b055400683b900ea05541a2860c877305541dc800d861e003467943b9801a33f46758471001a33f4042815500ba02d48ff86d3231233b203ac155001a01d43498299249e0e2a161c48f193d05561618155077201a493984550d2243cc0068cf909d2138a2a8c6290955138e006807500ba1a4465991a91a0a120405a86cf0da61b5c3b8876f0ebe1d443a2876d09c60d2c1d88cf708160fac275856119fd13a6006807500ba46a46828481016a1b3c36986d70ee21dbc3af87510e8a1db4271834b006604e2271c00d1a0a12046778695090e18d467f860f179111562448c9e87731a440aa90f3001a33e40aa8345086a003402e8d0519d648442408cf7081635c4358800f04290d1634890f3001a01744d28cf719f233ac6768041081601cc35b87710e12205c8e84155868a11541a282c3001a34141dc8cef19fa33ac042847d01120034456805d0d2602d4369876f0e1a47b410986090382055222ad273077111466ce8d790bde36a21a2c2c3068a327c1618345001a01d43488cfd19d6158400690ed19da021402e88f319fd0d16006848d08de033c67e85b119f10b0e0068cf50c1601d43488695068a0b0c93983b90116114465191c6858700343488455241e11543058345001a01d43498cf9077201ac044829504b60b0c06844558ca6182c32d83db0b9e0d14006805d0d22138c21a808b08aa0ec467b8d052422102c24083ed114646ba271c60b07b647bc0068d0519d633f42dc84e88773003497d4345868a182c23780cf018a0034456805d0d221a4c67c8d0521e648c467e92711a42096c0428ce918ae098405a803f08b647dc04b43458c1611bc00688ad00ba34143539273235233b491885ed090e33fc05a86cf0da61b543b8876f0ed61d443a2875d15b60ee42a8834509c51a9e0068d0508220f6c23788ad0d22196c32985cf19d616e43a09231090e1a9c5e34741801a0174690874118ad1a9e0068d0519d616e41ed86530cb6173c237805d092233fc45180b50d9e1b4c3b8876f0ea21d1454d460b8d4e182c0068075154a31bc43e916d18e2480443f487d853621f430e4c7185361a9c30e86210b4e003403a805d22da01ac16592ef19d531be14d861d07b621f48b64aa58d221a54043808b18ae11a46658cfc90fb01d416891c68d4f1a9c246887c8d4f1224353800d08de0a6c2d8c5b108b233da40bc5af1a05182e305800d18de205c8d08cf8902f182c00688ad0d221a548b690f3102e021c67e84690876212a40bc6910c1645b4879806b18de0a6c30e86210b4e2a94041807500ba205c068887f01ba02d436787710ea231c46b58c751be131c6311800d115a10ec85e84ab084a37f42b48d2898df0a6c305861d0c4618842d38aa50106003402e84731ac602d436786d30ee21dbc3a88745193633fa552c00d154a49cc6764c5da2fe1ada552c29b00ea182c8b686210c3a01ac1ed85a7059648546aa8d8b154702142388c748c17))))) (q (q (q (ReplayFast.packedGroup 6 0x8621bbc48f0d22188c10cc61d019615820c9cd1b1b9614c41fc41538102055400682190326054c0c58377187e35ac6ce8df300c211dc31480b50d9e1dc438f87510b6e17b606c8065036a06f48f885630bd916de8fd8d9c86ef055410c819302a6062c1bb860b0b6e11f434a8635010200343078c2500ca036431481b5037a47c42b1807d080612bc3ac87350db222c4398460f82aa08640c981530d2a18d41bb818b0c1616dc32d86530b8e18a490092131801182e0408da91aea018423880b50d9e1dc43a8800d189e036403281b5037a380c8f885630c5617b603e8403095d16de34a86350cb6194c6ab85c71b4e16ac3128c00888b00343498c27069217bc90f42a98916173a0a9c21902aa054c6f98d9d1ad6196c32986950bd9054e2228193043205543058153055235b432d86530d2a18cc2e385b71bf90aa632d86530d2a0aa2305c081001a197c3298c4f1aea37fc03280610a621d1411a832d1aa6061c86481c302c6084c388875f0dee32240ae45ed8c66171c6f885b78c4e138e2d58c00888b05541bbc69722990aa631985c705510b4e134914a85531a4429886c5179a18245e341539b4614c46d48d570d22196c32991c102a5092613189d0832708640aa86970cbe194c1d58249032635ac6ce8d2300c20e3c1bb874f1bd9064e124865f0ca61d3c34b81550756086422281931aae34541698da300c20aa2222c69702aa0eac10c86a70692138c2228d2b25263492222c38f0889138e348869314fa29fc29885ef1bfd1116349845105a6368c40782a884931a5c0aa83ab0432020434882491ad636746918061071e1b841bb8ded0ac211bc27143779a4602043488693253202d45678a850d9e055c3b886f9059715a40d142498d2e05541d5821901021a4412482cb03260ddc6868d2b088a15822a7c59517d11116030929701121a4c067825b04c2464a1bbc38f06ee35d434a863508890dde1c780810d220ddc23e856109c701840448693019e096c130914a86ef0e3c04086910ac201840448693019e096c130914283271a5c0aa83ab04321a441bb8193071e138c6ba86ab1ada14c440f82a883271a4434a8d2b1a4a14c431981931a51138e271806108fa1a5c1d582a908fa018404085b689c701840408dff253202d43a286d30ede1c3411a82130386354a1bbc00d0d223074857838f159d0b2e34b83ab01021a446ab8d1505a636a403082a91b460b2c2b0434580c20852165c06101121a4c067848b04be36640e09130855302043488531159e24d40ce854f016a49443ae42498d2e05541d5821901021a5415482cb068a0ddc0328249010e034c068848b0c6a477c27183490e621b443b987170bda072c62a8d748bdb1a4c12785ef1a560e3c6a58a8089c73634688838f088b18a456f424982aa086434b83ab05961a54349828f030211143a0815504321a5c1d582cb030211140e58061010209243b986d10e6109261a480810e2e31541248265190111166888c65071e059c4c14377801a1a4c6278c27183a17bc1a48d44868b055434b83ab0d4e11141a2837709c50b2e349845124ea2ada10cc1550d2e1a5434982cb01120a8412d825f004e074c149821901aa17b410c865f0ca6182a2f6c0d10883123432d86530d2a18e42f6421985961a4c150808904b609840aa8081043235ac6ce8d2300c20e3c163914a8433055416582a10432033465742198d2a1a5c04482a10d26096c12f81d3052607040138261010200341638219091e034406984411855086634b83ab01021a4410c844101a60344246857523be21f4686860f1ad921f604087310da61dbc386869519b20852220c00d184a3074030838f229508663488d151b4614c42ba821885970b2c06680cb088218723a7c18f06591d0668689cd18c111060aa84408d4f1a5c0aa83ab0d4d0b2e0aa800d0d2e1a541658c3f1b0a0d24370874f0e820a2c11a8db4902f11d405a474f9b0a367434b86950d260a3c63b826508d2273c22f8dd48dc336141a48d9d0d2e0eac691838f0d262a1236ac235051516d636a80b4888b1a5c34a8693051e060422283490b6a1b842988d25139a31ea370c6910d2629f44e8838f04ca31622dac6910d2634546348da302ce14c44be44458d2235e46328d111b0e059c1c7853112fd0d1600686910d26309c6158c1d215e0d2422242cb82aa1a5c34a82cb068a35541a485b50dc21d0414582351ab51b866ab8d550d2e1a54349828f08d2318422d8265139d138e1a484e31ad916d61a28d55069205546ab86970d221a4c1d58d0d071e29f429885b51ad90d160aa82cb068a378c3704741809e021c06c869508ca02b2370c0610dc21d041a481cb09c611c406c8081016a1b443b986f10e2e092413091f5234e058c65380e502b51d06027808701b2019404086970d2a35e46c3847b016a1d1436782350ee201f41458751080602b46c584570c5612aa370c6970d2a0a3c23486e106921d0434b8695051e1a443498c6918f614c44e89197046a1d1632f865306491d06348869308b6273c54582650a62368a370c6970d2a0a3c348865f0ca635e46328d870a62116c4ed9197046a0c921a2c15505961a5c34883ab068a16d41bbc0d300c20204353834903961cc436887730de21c5c124826123ea1b840b1815f02b6039c1bb473188e202d2370c0d300ca) (q (ReplayFast.packedGroup 6 0xc021adc69306b50d5e349835686a71a4c1a945458d2215121fec06b07f90ffe03583fe941300345044c198cf21a22609c66f21a5303e1dd90ce980300346274bc9801a311a5ddc00d18852e5e0068c3e96ab003461d4adf801a30da56dc00d18552b360068c26958300346124abb801a303a55ac00d18952ace0278aaf82ea2a02552c4771fe11c5638a824a953b01840a39181113d1c363869038953717fc34f46e98dd240e2547c14d03412a2e937806e8e2f02ec02a8087024244fc05582fd05f61c5a542c14702ca1bc40cf4a8181aa021c05580a9036a29fc30183670515231606a808706921b140b180ab015206d430183670d3e19bc3368ca1118a286253fc0d5010e02ac054860314fb0a1434f49db846a3eb238bc603051508560308719042a1c5a4e8c2651d6d273e07080ed0d8a27364e6816702ca39ea4e6ce9d02d23b9a4dfc2351d411c760418349049e1c743af86cb0d8a0014049497b9ed2072c04182351eb2098c4bd824a934b3e340b28f0692ff0e3c157497b8e2e1dcc39082af05620e3c3158f9e9163092c38b871d0ee61d7c39086cb055e024c1c68442902f09941318ea08d8b020c1a486c502b51b5606c90c923ea02ac1b386030daa0e9a39dc38f06921cec7ec46f181061bfc37d876b0ee61c6c3788ab28e77020c11a8fa9038a098c38a824e8e23466c38b46f5880603640418d6902c605e40ad86f30dea1dbc3b5873b0e36093c1268017000e07141308fa9015a08d422b8303041e16441ea8fe48e1b098c11a8fbe8e133efc11a90388dd3072c11a8fbf20de098c12587170ee61c8445846d79f5a08d47fe40b580c2070c134804504261c44384875f0ee21b5c365871f016a025c24b82b08da33f347ae8f271d4e020c1a4805f01ce099412687170e3a1dcc3af86d10e421bdc0ad816302ce3e1406c82af071a06d40c588171fd9092603280d3009e1b8c030870d1ec63cac04086e900fa25ec7c381431ffa404411a8427202a3eb480681c308e609224bdc97b1ff925f6301846492f7039c040806110fe405438887090ebe1dc436b86eb0dee1c7c05a813508de25ec0b1817502ba3bec296854d027e404c808856f217d25ee06991f504c222c631582b08dd31d04374876b0e1e3ff443fc061046a45047d6470d903e072c0418061229e1c343b787190496098c43ecf59046a3da240fc1cb101f020c1a4824f0ebb1c643a7c76f0e1a1d16030914e8e83018493546e39eba3c9c0738fcd0692020c371816302b61bd43b5871b049e07147d48733846a3f62371c0d323ea1bbc13087170ee61c84158862b1fdd1aee07386b70d761dc43b786e30dfa04c484b81a08e6300d4397d0fd041d1b3e04086ce8ddf020c043824f049a071413091fd1f511b9e073805d0692020c373816102b6058c1bd8fed0e5e05047c280d50ddd1cbe02e834924d61b8c3b886b700ba020c8db875f0e3a2eec12746ef828a1b847f5437b8bd604d437585ed06f517ae2a685ea8dcf017404186f30dea1dbc3b586e70e3649ac1268141027a09847c291a71ded1b860c5856f036d1b662b781b887cb0ec41f285a708de40ac200c06b08011b4e0c585608d9f0584362c60b049d1aae2ec90148d4f15bc0c5855e8c1f437c2af460ba4ba1bd22f6c75f0e6516ce03092c90b66453a2dbd27d0e2116ce386876f0e5d138e3b886ee88a308bc19642158ede1dcc383870d0e4207b410a84458ba20ac21fcc0e3027604ba161c00d185d09262d791528433017c0308cbe82a700340a98219183208bc679421982a6003410c815324e61a5c34a83f909c60d24124822f04520a2c6da84450c720b0c2288abb1b8111463498da708a236a43128ab4888b0d2434886931b2236e429889d104c634ea124c4e306920fe40a99273001a11142d98249044e30ba124c00d18561a5c34886950d26308414582488b67003416190ae888b00346158c3f0d2a313c31a844489c7054c939800d184e08bc6bd43f982a608b41fc443d830e03421fcc00d045630ba10ccc33045e36aa0c9d21d049d054e34a815502a633bc10c819307f2341431a86291a0a33ac32d86530b8e138c68141938432054c67e808502aa064c6828cfd19de22b434a8635179218a421d846516a9064e67f847519d60184677800d18321a5440b86cf0ee21d440c98cf3046a33a431c8d03038618ac8a985ed06ef169c0658618832733bc0308cff102e1b3c3b8871f071a064c15a421982a633ac0308cfd010a055467a8cef115a1a4c673838f04320ddc97d8d05011211f405a86cf0ee21c7c8a592a304c218242d9825c86ef33d41c78ceb00c20ddc23c8cf923c648021bbc08506ee01848a3421982aa054c67a8697075633ac6778ce719fa02140308cff08ea02d436787710ea20e3c67f8ce719fa22b434885750ad22b3421d90bd032718ac681415382aa02040a98dc91abe064c10c89bf248e36ac0068c33046a34fc0e18061259a454a10cc21907f3062c6f142199abe02046e5847b1b56003461982351a7e070c030869522a6169c10c82a1151d08666c98d3f1afa098c8ed862b1b99064e0a981551b92064c92389bf1abe01840408dcd0b5647b20c9cdab1b26357c030800d18661a4c0c9848f046a34fc0e182190c4631b406080cb0c42169c10a87090ee21c7c158826104c610f210cc48f0d22) (ReplayFast.packedGroup 6 0x70c7d68145202207340e785a7066a1abc80a81630b5616bc2d69017201a123437486f302ba14b461290130a5e191a374cab100e6100c1ff46afa19606e43b2803312f614742b783fd0d46404c275900c87bf0184109870f22ae435435f9227026a11bc03986af08060f7c1d8871c816b08d405a8fac8dab03b486544998da2072c12484991d261aae13284ed8eba092a24cc1cb0daa093c125834904ca3b02124c6d104921b8a1eec1411865092612486d109323d8c8038e2701020f747c3838f186e3bec9578f2b01da01546c1808700c2054c355814d20223ff494490130dd2084c0e18fad0e76403427690148dd3455c23a92268d574abc7959007071e1aac1098007151601bc0b186bf0e1a1c9c130897e8d574abc7959007071e1c3c8c686ff0e3e067c4bf816304c21c321eec6e9030e03540408d8300c2054c38b8efb01ca00f41ee81cf039a070c7d6805714fe058c43f814b1ffa404435582172412455c4bd86bf037a01cc19b84030a551aae02b818701aa2a048e5922725622ac4393875900e61aac8ed82b504c20e3405681bd08ae158c2564a81830e25ec19a81bc92f715bc23a901287c311bc2d3840307c20ffc806487f807a039444f86b70d72138c8c686dd02ba085c087887d896e191c2d6901487bb360c0c387171df600f403082130e16455c35f922708de01cc352840307620f7438ed0db20191c5e02a8aae8dd303540408d8302a60c8c79580e722ce04f40a28efb202201540ba86e11502404c066871700660ba4196867d0802403423f8bfc89331b4412480610106072c374871d1c863e549578a9d0e8a3ce4788870b0e1e455c90186ff0d7e489c12582631f7e098407680551b8e021c0a9870d02c612640a6906b251241b423f906920721cee0768067062a0c3417e812709a6199c0eb83bf006d1266960849903411cc612792030e591c760e587450e161c3c9019295049e0d247a8838f06f11c36076913f02711ba60e5808300c21ba47218f710e8a1c2c8ab91b324061afc1258261234e3c44072803d0d4a01cc8e58403076211bc1ee90db20d11ba637481870396020c03087450e16455c8c691b324061afc38f824f04960d241308e1b234e3b7401e889f00e6052c7ba91cb01aa126c15a838d037a15bc23a8f768dd3072c3a2870b22ae480c127824b0692098470d8f1d234e46dc09e8edc84931b4437182490da21ba47c390071ffa08d47d690150386084c8c6871f0c564a8a374c6e912f63dc237ac0e50d891ba60e587450e16480c127824b06921c32124c6d104921b8e8128f67103e3fe236ac719065746cc1094323864619641954249809e034c36886d5200e09240c3807d08061b8c1c68ffd037a21fc2b18713231a40543ac871f0c560ac4258826108ae02b2373d1e107d91b8e7fe887f231a405438f862b05691b5636881cb0e8a1c2c901824f0496098c36a834910f91b5604186e88da33d747f18fcd1fa20d2436a8ea704ca093438c871b2406461c55892950e421b2c964838d071e3e147ec86d11c4a00ec3b582b1094201ca368cea71f9a09947ae86d1046a43247d48163038a1c7236acf5d1fc63f341a48fd1010e1b5471286e71e4e019c3718f85071e0dd4542872d1dee480c02a80ed049e09340e08013038a098401b927f1f52058c058873105fa3f62371cf5d0dce3c9c0c383490dea1b8c0ba8ef68dc73d741a486e71e4e061c37186f581aa06d4377838d0e364a541ba46e3807a3d7407286e71e4e061c02e83490102058c0ad86f323162ac493c813900e611bc019840321b610447f346d5810e3d747f18fcd06923f446b4815301a61b8c39d804f1f0a061c36a8ab300fa05e477b835701ca23140e086f5061a3f62398c0210e6130ee03f91a485a701fc169477380c2454a358c0630d611dc604192688edf11d494e476d8d2643e2220c0cf08811dae03f8dbc8ecf108c86e476580b242ea347c6690d1d01ce02e807280df0174037407180ba01c20adc08102b5084e0308212812f01fc04b424b8106092a0aec08102b90586040816087db018c1f6409380fe024a1f5c06307d50fc603183f087df018c1f7415f8102057a10bc061042d04d602f81348267017c099443f810a10fa04ac07f0129026603f8098849f020c127424d81060932354c76f0d511d863b787608e0f1dbc38346df8ede1b7a350c7710d411d8e3b887668e9b1dc43a647358e6a1d923adc7350eb51d6639a87588e7f1cd439f475f8ebe1db239cc75f0ec51bfe3b586fe8d4b1dcc35247058ee61ce2359c7730e09006635980188d5f1abc00c46ad8d5a0062354c6a900311a9635280188d431a8400c4a8b80ba2a2a61bc05d028e00f40b28a8a9867039c097c05f025d30be0c492229857022487f4c2781124402612c56f21ed308602c90f484ef022413b444d81161132058c087016102b604380ac860b19bc18243078cde0c1a227c08b089d114e045845284bf022412f42578112095a12cc08904b1096e044825a983b0224853425d811209721aac69306a914fe348853e8a831a442a045438d22150a1fdc06b07f501f6032807c8157021c05540a9810e02a2057c087015d04e603381388b3b19ac2ce45a58cd616922d0c66b0b41168e33585a289b719b426d44d78cda135a26cc66d09b10c0e3378302861319bc18443018cde))) (q (ReplayFast.packedGroup 6 0xc4479080e700aa072c03080830e8a1c2c38791572316480c86a9227049604d423782610152058c0ae852d0a9a15847ce4a7d827a3c841888f8c8e2b0a1412480b51f1a0c445598f208c17169c200452f82b6182c1274287850e29f2142c28d0492072c04180b50312035463a852f18ae03540c4800d039601840418f07027a052c7988db320a6313c7da8057050a1c540de85630ade415434f8475050e47640568c97207d1c560c48057050a0354041838d0e2a1a7c13080ad0bfe2ff409c4c9b83ae083a64bc75108ae46c2648c07310fb44bc3a2452f81aa06240308083073e06f40da817502f221f41888c9100ae14ba648c03d027a052c7a1856f1e8a11d479d91cb0832323655880728a5f03540068ca11dae1a7c29784570ac6051478a856f1e2e11d48ec8f130ea246c2642c14524f23c5423a856f1e2d21f60e58c6f031203541cf81b502ea321409e887d04c632261888f22990b3bcc01f807308323c4a63ac189190a00340e58db30e2e31d47834a7f84c629fa642c0d50312072c1cf81b502ea274463780d50e1a06d40bc8175001a227c650869e93a3072c4e882631de631d644f8c6f8d6e31568c6821293a3072c53f824b1de61c64558889e851b09240e58083016a0dcc146871d0396020c1b989d10d5638224e8cc5513a231d262ac235185e058c637428d84920a3462a44ad8b5e1b9c902432ba0ae16bc824428d81aa02d40c4828d04920cac5cb8c3d0e2e383c6278e2100ae321413080ad1c72115c06a8189073e06f42568c4386223852256c56300c2020c09f8e550ade395c23a91d90ea2310c2564c858396310c0e7452f850e02b2195c0b504920cac11a8c7504c2013c06a91a7046a01f4641804f234e0a1411a81891b6a36cc2974c838396020c640cf0720ae3cc409f9053084e412463fc5af18f711cc3b94c7583961b8e37181ce865708ec0e5832b09d931c62d786e987660fb2146c249016a1ba4146471d9d3a1aae132871c851b072c14686ab1c1131be0e58817039e1b5c3b28c6d8c563b2a146c373051a08d475b82650396020c38e4c69854e318624680d0851b072c40b84ec85130a3434e828898b3034c02a80ab0c06034c02a84650155315e8d3817504c21c541c681b48dd309243748c559c3e31546278f7e98ab08d47c64c4f8396098c2764c4b81060e3438a826123f22a161b4817e8dd3092405a86e9150a38e2142c05701aa0a14623c17901512a1606a839f10fa09841318e2100ae02a40bc8a84988718ac72c4a85987a2e5c06a870d0d3d1ba654280b50492098c13091f902f20cac3744c3f8c72254a297c319060614bc61dc03102712ff601880f30606083a571c5ff22061672374c0d51b6a3ed46d990570c561ba434f4ab38e8a45ac6194aaf854e0342195c04f01aa0984056845704c606240e5839f046a3f140de807d0ac6100c31584b106561d52542c24910fb072c27646e38c56415a36bc62b1f89092636b8f85016a092471286e31d4e09940b3803b01261b1c7ec8ab100de050443e46e38dc63f62469cab100dd1b8e4698ef706223c9c0a086e304c2098c7d482fd0e5e058c35d92c1150310947f746bb81ce050435b84e30d760572397c055024202c4018872e8dc705043714a7f838a00fc12589db992e01ba469c05d010605940a380e5007a01bc35b86b90d7a138c8ec86dd0dfe057408781a1096e21fe2a585348ecb01140e2873381264964125424984923f6236bc0b50dae1cca39dc3111e4e04f461947339d4e09941b9873b1f521d9477b81690086024c3638ab10e663894037813d1fb221f61888f268ecb3f641b98ea70e763ea4132818901060e7c18882351e4e389402f803b10fe02fc36881451fd621f411a8e251d4e432c3b281b9006614742b78fe508ce436c7f6841908be3f9c2758ae290ff00ec02f8265010606d443ec16301261b1c36186cb15624764393807309360ac239dc265032a020c0e2871d87261c5236bc0b50dae3f62386c2870dd2234c15688f48dd3015c14380ad0bf6254a371d1b71866461c86a824b0d7a001c03746d7831235ac6b483110e2e3c9c77b82491c4a04f401e86d180de458c619452f81aa02b454d820e893307ac186c7070e31092611a8fa91fde098c0e2862b039f489412540b58da202d437141cd82d21bd205ac2490da2054c05a8499200e3ff47568f87071e3d8c0b381111f5a360c0e68e2700764abc61b8a8b18763cac77d814d04c2019c18a830d01da016417e90110242049c269818103ae199c1b486e9041d07367568f87071e3d8c0b389db022301141348c3a816b1b4424c8f6304923ab405a852f1c4e3ff401d808100c20444385915724321afc9138073039a3eb436b84930129073601d91570d7e01cc8c6871f0e164864134876b09420ac2088c1870426085c00981cf039a070c7d686d702223bec1f0c0ed0271044601d808100c20f8493c91cb24321b748c58ab1012a056c0ae807300de052c5088111096e0f2426543e180760f8435b86b909c61b740ad815d142221f408846e98b0e20a401b43e187c201ca36bc16302d21b5477d452f8dae01140e1826904261c2c8c692190e3e024c1578163071a432205ac3231e56020405a8e27007614bc10b91570d7e1abe03985ada012107c80a452f8102039c05a8e2722ce04f477d803b07be) (q (ReplayFast.packedGroup 6 0x3a841318c6d039d1cce0e5870d1c1226fc0e5826304960854765470d82ce099439944a78492126c05a84a71ec63a4c7a881cb04ca092c38c918715621b2c3868e1b007601cc3b584a1039d1c3611a8c2f1eb2058c3b244a78492018424d80b5050a3ab47c384a71c4e27443868081028a4044756803b14fa1abe8ec86b70d5d29f60c4846f12f611d42af901293a3129c71386ab0e1b0c4479546ab80761b42253c235185e3eb40b181c304d2011404986c70d961c1c8d9872703da0d1415885d1202909267ae82491f99126e05a84a7172e126c7e88f671ff238c43558f8b113e1c321f2c0e707c9227e0a0889e8e1b1c3444fc3111e5d1cbe2b581a08e1b039c04083e5008240a21f2c1cb00c201bc35b918d23b21a841f292048d573fe46cd83110e1a3cbc77f813d007a21f4037449b894e2e5c05a849b1f9a360c71386ab1df60c44795870d255e3e1a386c1890e2d1aae01e8f6306223cac09e86d08937227c06a870d094e02d44e88a7d113e03544e8870d016a1aac188849b02823cec02086bb9e8e1094648449b953a0c4453f849b18b21cbc0b18f470d7631a2397c26106221cbc9578f228e5f0bf43974a9d9896316454e49d1850a3d4224dc1cb00c2126a44fc70d094e02d444f89d114fb386c1888f1d028231647bc49d1913e1c3405a86ab14fa015402b831113a2051c0a08ed68937020c12581cf0e32480c558927909364b0253ec31114fa3d1c0a0887d18d301bc020907694fb0c440e580610106021c62c8141084a18ac0e78261015a115c621846f08e611dc23a8f3f1e9229f47a24c5990fa10949604c578cd21a7a54eca9d1e31312e0a3814106223b5a44fc70d0396129c5cb80b5050a33ec70d8f5103120e7c0da871702c63b74188803d1e3a04f40718a7f113e1adc35c92170dba093c508810c91eb159c26f81a124be04ca386c2491eb9129e05a870d1fa2021c03280d318963d9c0408ff903960184027807d080640bc2538f8b18ae098405684570ee6476447a8751032212a42b4902c989711d462581912059315e0e580610496481c90188f524f2064423a902c894f034c027902f00fa100c7fc8f6700ca021c0c4839f185e06f40ba856306223bfc79780e511ea481c90282610e1e1c4c05690d50eb2115c62584a70c4a40c415380d1091e1234816902b18ab13ac09a4c4b88de11dc06882a7206123d62d585af206231a4815470d816a1c3447a8fcc987f47648b948f59ec60204030804f01a60194043807d046a100c80a8fad0c5623d413080ad08ae310c23a8c3f0322404a621d1d9196d30fe237847701a20a9c80b48f583860ac43918707201201342ca81ec8e1b1c347ae81cb046a3de47ac862b18851c3603686aa8dc7072c02781950dc6098411d80a902f602b423283af0e1922c6018820e8ebb044c0f980368e3b1324087454d809e0a140ca824903960184041871d244e461c12582610a9a02a238ec04f00fa01940438285016a23d438e814920a611cc21390488e3b0a1405a808700ca23d40b2804f0492072c0ca8c4b0eba0984054817f0d3a1c723aec24b039e1c6c37f849d03411aae1428249016a1aac45880bb017e034c02a81cb00c2020c8ac83111c2a039c0e584751cae1d743a281430e1639548c5920304961584131852d0a8638840ae80f109a60bf40b18128916302d412482850d5622c402a8087039601840418aaf244e47648c387510496098405684571c8e3964315841709552abe237847508e611dc72b8e4f1cb629f60c8806b155d22c6188805500fa08d461f88b10806072c3a2870b0e26463490187590e3e092c1308263015a3f1422b862b0962067415a48b182c608d403e8c550806021c0e58061116229f262ac1cb000a039c7918f4704c608541254a7d8106489c8ec91870df21d44125819f04c20ab40568457095522c603281cb08de29f4125826308ea11dc7e188b11f8d29f603281cb0e3644dc37f815d0342152c53e842708e612747e08c4384c6073a61fcc5923f115660c8855894fb29f40c8856b210d29f623780d1054e11dc2b5908891eb11bc23a84771e2e3c6c458c191155d1aae35580d31c1e23d43aec31115663852355c1cb0d561d7412582631162383c47ac13b188522c611a8ef302763222355c1cb0eba092c1318261032a1aac7108057015205fc34e83690e3b23d41568c3e8d57065402791f90a9b02b40bf869d08c90a3672d85ab1cb10a1612481cb010602d41b982850e3a0a141468249016a153405e81cb11621aac75b82650076092c0e78719230e2ac4365807309421daa355c1cb01060dcc1cf83110d5606240e580611d0e039c0a28ec714fa0d0c1c54a7d8106093c38d9203226e49e40ad847502c61b6476448b191621adc03792c10076109476548b1839631522a6c285051a092405a8189039615344588eb70312072c0308083073e0c440de8e87028a3b1c2b78ec908ea4562458c1cb0312153475b831115663a1a38ac5a708023b122a6c08304ca00ec4584285851a09240e58061010602d4142871514fa3b9c7c683110a9a3c8405d80bf01ce1d1438591572316480c913824b08ea09841318f9d1efe158417e872f0a5a31d22a6c285016a0924146871514fa3b9c2a6819118ae3e7263ac16302b9315e030808308ea472c5588f99189f010420c80728a9b) (ReplayFast.packedGroup 6 0x34262cc06f25820104212907697f300ec20c845f00e249b404a46d5939a1b5474381671e412a963608759095d1b560b18bf90daa2a9475b4bf99d42059c7bf43dd87ba3ada559c18717f1274675081cd1de5152e74381cd1dad14be14d89d087bb073478341eb849a02640f5854b07ba02ec06d80d701ba382470f816718960a640e580e70a5e0d0c1c5839d1c710f761ee8ab3189738541888e38901f059c0e782311c41110e8da8c3287bb203c1ee823708862a960b38f8c87bb0e8411b83dd2192058c221c1cf04663ed21eec1890742110c0e78ab307b9203e5528c5900ca063414c8087101d2a9662c808700ca0a6404180611566203c8c88a9d832221fe23a8f44901f03443a0c46f0de11c261c58363102d1bc60e5808322b916c60328083010e47e4068826108de48820f5c24d0396020c030809903d6036c06b80dd1c36390c70f8e090692059c378852f049e2a740d0800524061b0c93c8495012907ae04c81eb0a970ae470d42bb874a3da215cc2371ed107ae12681cb0106018404c82b9057607ac2a58e431c3e0d2436286f1049e03ac0d0871b240644dc93c887f02bd152e0e78233046e3ed21eec2331e4507ae04681cb02c6059c4e68e1f1f2a01441a4824f0e3246d438387411e42273c11981211efe0bbc022826703d50aee0e582bb07ba203c72143dd839e207c38442bb8396058c1ee8e430692093c38c871b236a4a543a08a7f218e385215cc24d0396020c030809905720aec5528e431c12387c1a485b1010e1bc41278e1503421c6c90180670ac644dc93c815f08de14b42a58e57031e438c0688e4f0536120472d4aa5849a02641eec81f18950aee15c824d03960aec7218e0906921b142d8824f01ca385438d8e0f030e4a540ba8a7f03690aee12681cb0576203c76042bb8572093404c823705762a941ee42bb813208dc15c824d05762a960ba84eda072072c36280e51e0d0ae604c8155049a0ae42768c3d1c122a94636c28118d30a0c34f44ed89da316611b8eb6989708dc81c44ed8396058c8fc826109d930be11b8fb520ae40fc2ca804d061923be16091f885730ae40b1824d0396020c03083dd1c8638241a48087049e1c6490191b524f21d042378e15087b019c21e43dd849a072c0418061013201941ee8ec10692093c38c9203236a49e43a0846f1d0e061c86480d10efa0e8c1ab43dd839647e4130824b0e3246d416090c9046e1d0479842b982c6093404c82bb0572390c7048349154a0a041ab88ee85730a6c0e5806107ba058c15c4aa582c647e40548e1f00aa059470742bb81320aec377c0cb03690ae615c91f885770aec1d28eb723f238e21eec0831d823b341a484770325093604c8fcd07ba3a9c1268f5d0dde073c7d482311fb11bbe0b181671f0a03744df424d826238947e68f5d1fc630bc7ae8fcd026238941ee8ea70076026403781671f0a03740b18fe30692017404086b70d82485c39591d90eb2093413080910dde29fc16a86231fde109423a84b11fda158c0c581ba94ff0e3496446ef85362a921eec09901ae021c0988e251eba3f343778f8514fe30bc7f1829907ba01047f243dd80ba020403786b71562468c1ee8067031a4652617ca9d0d6e01bc00280070d892a761a484e3242e276c009824e94ff035c0b181651dee01540548281050629fa1eec3dd1e4d29fe6b58d690d3d1bbe3778fd893a30b5439dc5fb0d3d1bbe4e881311c4a1bbc0ba8ef7007a1cec35b806e94fb08c47d4473b9eba03947e691a309c6276c39d8fe293b70d240ad49d182c61bbe04c80d71eba3f3409886ef1fc626fe1d0889f831206d2377ce2524ae3ea401f80d70692276c377481785ca439a3b2c36f0bfa0a42098c1311fb11cce1c080d08e2b064410a430d838a092c18681ec8e1b048c09580ef06011b8e2b584a88daf0ecc1f54131846e0266098809920391b2e09c803321b515360d0809524321bea04cc13101323ff2222c03b02ce2a2a142c345002e0fb2124c48b0801085615390c2816b122c1ff409982623da412481cb016a099412591870d96020c030828502ce026491340b582623da40988eb7050a092409880b5042a38e4222814702823c1c79884a7831a0f8224dcd4f0341111662c905687d3122c86d4215810e0a141248131016a034c027821500fa0f96195806501060184798818d0e8a455c913846f01a20a9c23b90588657072c041814320a6109c1958c7b209108561f281310492085414243e581a604c42a6421581a61b8a098c0b5093604c47e88f671ff23ac404082151f160fa4718889f00760c441f28f2e87d33ac47b38f8b02ce073c11a8fb0842b3fe475882151c6200ec814902f083e324210acff91d6208d46178fb102c6073e13387648263126c05a8249094e04c47b18e9303960994125871915620c4478e81cf1c3600ec0a0806e839f3d8c0e58e9304ca092c11a8f59008a08547bc4131839e04c418892af1e5504c60e5813100761c32098c31101023a1c073813100823b0a098c1410396018403786b7234646348ec86a10262481423783b107d21c520e7c1cf1d5a389c0b38235088a01147d6449788be0252222c235202a3eb40e1826901261b1c365870723661c9c0f684450689073e39986d71c12011c72340998132125c0e746d7839608d440b81cf137e059c3b286d6937f)))) (q (q (ReplayFast.packedGroup 6 0x137c09a400d826207ac0aa81cf001a3d440a38edd02823c74076928907b900360e78155026207ac00680988497063409c40eb807e01ca006c1cb00c2020c0758299001a02ec0c68191049a0504798887f1e8a0e7491391d9230e1d44125826105aa188c7a384250edd093604184551f1a472c55882311efe3e7c0e6c03f084a01ca006c1cd001a0f84126814110fe1bc2126c4550de100360e6928d01d607340e586f105320034237824d02823cc466b83e5073a11cc384838b1e7e0c2c8738561051a0bec2a184bb0249093623782991e42039c7c6839d071615841a1824c81d70734030808301d60ae40c7881f11e641b215cc81f05710a3601980ef01e210040c9c5bb0b7e199a075c3e10396018404182b90692064c075887f01ce0504367837b1f3903ae0e582b90692093c38d913700c2064c2a3828d0576065c362815f01d614d215dc1cb069211bc79080e70d9e14b42b042b99f2a050479c428d83960d241278c6f0e35093629686ce839b01840e582bb049a0c4412682b9032607340c7828d028e115623a8f9c839b11bc126806708aa051c0e68e9d08ee021c06b8fa10536034222ac46f049a019c14684771e364a2414d802b1b9e273a15dcf07028e3e3215ccf11028e3e52126c24d1e42051c76b424d827a050477341cf82aa04c40f58099049a0ae476e82bb08aa073c7b4445583160f766368f76861b020c8c841cf81ba06d40b1817504623a4c0e78f588573037409e803d02963da478e8f75074a061c0de856f1eee11d4030808323962ac403984251ef1093604c81eb0262055412680dd061a0f7464481cb00c2020c15c818b103e41b423a9227230e092c13091a71d8208c41338fbe857303740da816302ea207c15c43e588ee3d221eec1cb074a1cc481c432b87460e948d3817500aa0a0c13f870d0cda32fa126c0dd049a0c3614c83a103121c240da424d991203741d2824d031206f4188830d1dae00f435d430d827a051478a856f0de20a3623a8f16849b072c030828d049a3c447608169057308c453e424d874a03741a4824f240609342a58ab302c608c44e8424d810604f41268163190a06e2146c28d0072207c833841919210a361d280dd001a072c030828d103e3c446e3813d1e722acc0bc869f05061b54056428d81ba003404180cb053606d40de81790ac60d5c1468dc720e211dc34f8283015a476422b87512362419a146c193118a039423b8f1a849b039c09e86c51e21055609881cb03d6026418681551c36387c1268e1b1c720ae4721828d01ae0f72146c32b051a0f764078e08851b0e7461e8b97039601840418087155e49e4913920322ae092c13080a9015a05ec297828d06890cae02a80591c120cac71042b9839601840c984751cae0ae49468e148573072c1a4824f0e364a5407386c5032e4b22126ce1f1c1e093409d8c4b0de9055604c82371ed2026411b823307ba02640f5813101b60ae411b808702aa014403e83e51f19055615c828100a208dc119815508aa036c0e58061207236cc0c98477185e4164130852f01591156140845487bb3adc7c68fb50657059c0e742b981b60ae411b832b07ba05f414c8087009e01f40e5808319021d0463a432b8466036c11b83dd05320cac4e68c8286570f740e580610106013c8fc807d04c2092c9018f8d065616c493c818d15390f764d284ec861b026406e8131039601841ee830d1c362a044df81b502c605d470481cf1c4208c471c49bf8742390c398c3490e6229fa186c099046626fc67e8cfb1eb23de46348e93008a099c18685951ee526fe04c8237046604c44df816302ea320e75b81cf1f6926fe11980dd1906207c4df8ec11f7e41bc0228267061a16548334c83846e014411980dd19660a040aa870d0cda31a21eec099026207ac6668e39013207ac0988ccd1ed202640f58131199a33446418caf07b9320e04c81eb02623334668816301ba013c03e8c83030e335414c83a10e113356276813099a3037466889bf07b9334606e804f11de01f48648c82999b333411b8e1a999b0e9406e81cb00c208dc7078a81036a06f40b186f50622385409f8e550ade395c636c4750de12a060c4818b1c86334472b4a7d9d82073c7df49d18d8a274407281cf1cf51b562fd82d4826307ac04c8f5d0262389402e8a7d1f0a051c0a08fd91dee3c9c076831125123f8c7f684750da90efe1df83bd0ccd1b560c98013038a332c7d4816324ae1b5253ecfd90262389404c81eb1eba01746668ef718da3a9c1d280dd19aa06240da816314fa00ec13380930d8e2ac4540807299ab31b475383a501ba3f8c53e81c5039e064c0b18475036a062c7f64c6d9ad635a463691a699a311d40c94ccd81ba01747ae80e5027a052c7ec8f271fd60e940c38ab3037a058c2b78fed08ea332c1888fe29997020c8bc4cc786da0c020c9c0830692064a634c28118d2469a661d12f068932fe1d1869e996f05e434f4cb3874206248e74281850205ec8fc4caf8742062414c87089913207c81c4c6fa52a4b221eed03903960f7237ace430dea383a126ce0f02ca387a0f5c1eb1ffa07ac1268c8918de0262653c16302ce3e1c651c0dd156531be1188fad038631bc95c4ca185ba0c0264bc42700f932260f580991c4e316611b8ffc83d7093462c81ea98f711d48ec4c5990fa316263ac067031a) (q (ReplayFast.packedGroup 6 0x234e46986fc9e7f05ac04a4f398106072c352454d82d61532798c66109b13cbe55784d89e4f3c9c03580651e5e391420b8e529e5f0194202840f1c951c5e15c91a704fa1c5a24dc141093601ba793c4191e4d3cae13480969e4f10440358f169e4717e46ee4f218386084a78ec1cb0ee53c6e0f382f69e331acc3904e519ca239242048e5e9e2f109483a4f1589364ae2788c63f05e53bee211842520fd3a162c285a28b9b19bc74245c98b9a19542e440c7818e02e40de4ef78c063bce053846c9dcf070c3b94ee386c60e2a76cc3b7087d0f7600b800707b93b5e1b1817e9d9b17e42ce4ecb808201c41ea8ec98e0a1ae2763c6010d3d3b1696382b09d871c141e94ec19c76050c7084eb182763842754cea90282051c76a4ea99dca04f478f4ea782823e42750c61f06730ce47f98fe90b523fd219cc339210216ac84143398b5e16e4848412b867204aa74fc35f0d3d3a161b6869e9cb701ac0348e598b0a172a358c6b10689395e330866503bd39561b08354880f0ecc20383ea9c9f070c1a24e438952323664687549c73013c069807c9c6312341fd4e27819a02fc0de4cf9817e02f431046c986920994364815b000a004c67c46c98dee44dc8c386c90ee2001c0494e25815238861b1869e9c3f14c40b04e1b81ce04d270ac3c30ccd383e24483c3089d32ce19a83a8931f0d7465948c19c1e38544608109131d3856081810b1231383e4708971020a28ea033c0672375380e04881729bfb1a4c1ae869e9be719cc3404df18afe165a6f6c5991bd718ec3414de7831233ba3edc7db054e18626f1c69d1bbf06040bf8055015937762c2859c9bb318242c185f09bab0dbc30180a7051d102e7118fd508163f5a104c0870112180410482909ba7021c04482c11b9f07ec1444cc3998601ca6e6d0031d7a09948104dcb820a35ea6e4c2691d51371e04585409b8b116c22c8e849b8719e488a4dbd8f1215243c54db58a221e4a6d8c3cf0b2d36ae2fc869e9b53080c2d14da78a121a126d1c08b096612dc2a187cc9b3b17ec6c84d9b81f236126ccc51d09a9364e0ff82889b0f0d9c04380890592358a23ec369010e361a21cc47d0c221d7c9134437886e10e48bb4d918116021c2344d8d8afe16626c5c2471abf02246af8d8b02ce05a47714d8b9abe021c0448e6f02ca3a626c3c1b103013616284880e9b0710ec2f84d818a16354a6bec08b1acd1dee6be8d810ef6042c3c24d81820a040c3f34d7d8eee1e7408487a69af712d427c84cc9af3091c21d8fac9aeb15fc1238d6d887617da6b5c4b70a1604242664d69810e06026b3c4bb0a85355e1b58d569ac717f41474d5f810e02247468f4d02d63b621efc47907bd355e0fd8290953b19bc54e4d55807601c4936876a99130d9c6444d53896e13326a5c1691d3d351e8d783ea9a8b3c247b581691d7135069528d3fa2c604ba69dc1db03ba199a69bc08508f64762697c0551a57035c13a80ac9a530374692c18901a1348e06e8d218316034268dc48d07fd346614a82731a2b074c12b4d1180a601f258ac5e10bba2c52588c5d70bb6174c5884d0d8afe166a684ccef21cd341622d84591ced340e156839099ff14c421f4cf984ca33e267dc059024d33e6049925924c533de89b86c9012933d68ea84aa99e749b4049471d80961c72677c089053e0342675c0e301ce399a674c15b251e04ca673c1c504ce498a671c58b19c319f43334cd9817e02f430e4711855e1c449314cd7890216a41f64c6d890a31b266ac2dd06da0c0a668c283199b035c0564cb386fa0d5a657c4b509e61332653c57d0b31322616083ae990b07ec180412b8cf64452092c12b003a0492641c67b0d1132062a9844e98eb12ec26a4c6d87760fea634c5f90c71317625d84d698b30b7c8734c4b8976136236ac07f01061b52617c0a703052ace1678632955f19842ce4a9d86ca1a7a540c2dd060929f62a3853e93a313c42b849cf8bba1a0a4dfc4f7099926960d883a892f7145c34248f385ae0bca462c69d0c6121fe16783ae903f0a7c1c5480f899a18f4342476f823613623a0c5890b0e00da398c4bb0a891c6e33a86848e1b15d437ac1af03520342378c4f10d091b56156826c8d9f13dc34246c584060c0235dc1d304b11abe04280830a9516c633886848b5b0b041d3454b8afe17da297c4b70a7513b6030874923ce455c8e5800f0689124e04380d501a1115623684e487cb48643a143df876e104c1eec3ed06f73174039430b8086017c18583f923461b0a185c16b01250bee020841f00e50aee1c792270bda0dd2126c45d008e025a0f5c04f0155075e33381d7006e161c1074099808e117c04b400d813207ac0068fcd18b2389c1268f87028e050477d8f2b1ec6020403082bb1d5a00ec0769289202611d435742bb9ec60204030805501ae03b4944901308ea15a495891d90eb21adc2d68073095200fc22b8fad04fe02b2126c24d1ff90ae606e832b239d09361268c591c4e3d8c15c8ead00760aec7958ca704623eb40e1821324561c2c8ab92190d7e02542498072857731647138f63049a0ae4756803b0102039c1ef81c304623eb215cc0dd0102469c0ba827f15663eb479581c3007e039c1ef424d98b2389c77d813d02963cac8088f6301ba0e940c381bd12f63bec01e808100c21aba0e7c66d0d3d0556324869e8263) (ReplayFast.packedGroup 6 0x10d451d854b17850d3674b834d134226ec1228ab702ae44b24d0c27b1d2e0d3455089a116d6295e08591688a7714ec2fb434d84f63a5c1a68a3b83ba097c067815914330f0c2ce4a17852a3a2a0eec1dd1f7d0d361228435147628642a5834d142e295c0ab89709433286452c897302ae14ba7f9c5091ee313dc5cf4df38bae37ca74bce970d260d84335869e9ec715242b64e979fe609ec12284351ee23d8c74b4f7194ea3dc45c55013891218724cdc4f7133540462a589b0a01b177434350099e221a0a803d097176d3fb62c28fec9ffb066c0b94ff5a12e2eca748c2c11d213fce3348ff186c21a4c34f4fc393762e2c7e18bb29fdf0904139823e9fdb19e42e24feb821604244654e258a16389277dc2c50c6d1d9e77d87669ee32f3425b8f709fd3066c2b64fc1896a3f027f3c4890c691c3614f870c937f12d44df4fe5819606f27f1c4fd0e353f4633b86469f9b1a047e3c67514a909ee13d853e9f8b0b041494f719376042c7b84fc3821632ba7e0c10b137d36160858d8484f7193c13d4fbf83a6168a13dc6910d3e09ec2364f639ec63e1c7d0c4f70e353e1e2a58bf69ee32ecc4df8c089ec7152c5d44f618c860bca7afc9bd02162e327abc1e105ed3cfe08582f69e7319cc3424f2b83fe169274bc54b17013a460ff82929d170a8431941d983b20a7412f4e258a0e13cc47f46898a4a1a2270cc4fd122928fe1628638947728ec2a58a3e9a531334674c64505e50d362fb86430afe0d3450b4c1d8d2638923aec2010eb92ff60768bfc962b174c7b847178d2a1c5a146c48d051908560438214914f011479548a380c23ce244ac5d31629224614c8d28910f039c67448818bf618e221fc471087d21d60218f3e90c7061c09c48558ba2329a1fcc05f07f1210616f8fa0869f0a7c1a7420986d6082241ac29d1839209e2fe85fb0ff6209c05f80ad10a2008422948278bfa17ec3fd885109c91fee3e5879101591b5602b820e82df01fc36a8085104e05bc36a87b28f8b08dc31b47b380fe020c0408e8c8f23007c010853984b2033c227416f8ff605bc42a8c2b0a72210422b87b3019e0a8422783bb0f211ece615884108ae096401a844f091212143c8c085010617243e888a28dab1fec0b787c50a72210422b86d50f221ecc43180d50aea035c29c8791010a020c2fc883520263e1c2b486af110120d605e8c2b04b2074c41a453b8c8214ea431c5390f222104040808501063d8c22b80ad003e30ac12c829508ae02b4027805704791b563fd816f0f8a210422b86d5017e1f56272844f078214fa36ac5391082115c42a80ad003e008402780570faa113c067848504b21b543d948518d3a20c629f866521cd1b564208081010617e44318f57085a1b5441883c910a11b560f386d490c7021403f846090ab1e4429cc07f010614e23eac02100aa312c22947cb817a02fc12c8035089d1f160b787fb00fe020c3e28539914e14e42fc8fbf11211f163e587c5010202140418f628f8b1f2c3fd816f0f8a1e4461587d5017a09640e982d1106b0204042807f1d26034c11e47d58ff605bc3c887cb0faa01fc042882781023a4a3eec48f054203423eacc2b1082115c056801f009e015c12c829504791f2e3fd816f10821e4422b869d0022000c0598081010a01fc0418487089e00d401083c307761f2c7468f5f1ec202b40698e19080a01cc35b917f07da1f462c185f68f97020403f8c2b04ba096405e829f054202b41aa8e971d223a2c32c85b90b9e228a3e2c8410f22115c3d9c7d50c0a021403f808304de17dc0f0857b0b411e4630085fd0d5e225229cc8a70bfa1f420b7c7fb10c61f740408539108201fc25188870f2215e40ca81b102de1eca36ac3cf0f8914e63ee854710820204042807f0daa3f0425184610a72221c1e788750f2231d442a46d5904e1f742a388410102021403f86d51f86128c2308539110e0f3c3e587c5106a31d2413c7dd104d218e3fd87dd1082218c251888690c71fec2b887918fba20d442a87911af6218a7e1cfc10fa120d63ee88410a3a128441a4fc18c0222427d8c0f905ed226e28e8570909306c42ba47dd90921abc3ee86011135212604280830bea01fc041862904d9210642085ff1091210644d8fc11f62180c4204fc1810601fc7dfc1e704dd3ed617283249af704246bd4fb18d5e1f42420c6af10813eb633c868a9f53148426a86570d113e861af8352988f03546234f9f8cca0ca27cec2df06be0d52358c4890c370a8430d43dd87ba1ac22acc48f0ab13d4e82b90650bde400a74ac3cf1a19352e84c89788f2f3a546a58f528f0b1e5c3c284f70f0d3e662ef85d90bc62faa58fc4111e2d2c6658c8609163d3bee58b90ee8ecf2c5c3b38e5e962f104477d4b0d970a0f3c5a549658ba2177c2ee8b1692c72c4c5888b0c842b0194069821483d7034c0f5496192c225941e789629f2b12ec29f4f8d8b1a00da21fc3b508b210fa615c1d918553e2e0c380d5239d3e1602684170b2a0f5230cc03d00dd185e30b80cf0c313dfe77e8e0d04663bc27bcc62b21693dde04080e722ed3dd627c84ff0a0a2dd27b9d0e103693dc633986829ed316e41a24f67896e132a7aec53f02b11536021854c9eb31c2c1094f498e160d121a7c34f04ed3a560b581651d293d1e27581329e8b0ab41cb4f1788323c5a7a1c2310b45))) (q (ReplayFast.packedGroup 6 0xf3c267426f84de042c21a86310c0e22fe7b085f090a3079c6c6483181aa02a2413c10511d51e46324864d0b89141e344906c89974204272426f886a42d41374461918a205a137c08f14d605be50c908102b1023e04785070bf617e42fe869d10a205bc2308b291322279c0488b7b03ce271413744618a0e17f42fd8851011e265c0b7808f0a0e17ec2fc8435170211840f38b2f0122266a230c5fd13d505be522808f8a0e17ec2fc85fd086a2144047816f135a25cc4b384cb131505be2fd85f90bfa05bc4e3810b1e36042c4ee416f968229944ff8091021605cc5d28195195e4222047c435131e22fc23085070bf217f42fd885102de023c4c78de7086a26620b7c8bf011e263c28385fd0bf62144413816f0d3a1e4239cc7390e911e46048810b20fe10d429f8831078209146158791089e1f44137812908de3b9c73648bf931e023c28385fd0bf621444e185f90bf626240f382f7021222fa4e1c08f131e141c2fd85f90216339a4c7c98f0a0e1a7421a89c50a95263e4e18506866f0b944c7837d0cf60cdc6158324938b091441849c38bf217f4501495f859e18da047d0bb0a0e17f42fd88510a0e17f421a83430bf217ec4af89c5011e270a428c53910a142ee21a85070bf617e4519846114d542262ba8bd48fdb0b4431c4507947e141c84487ed21f2265a844c7ed211216940b190bb0c712dae1cb8b6b04e14406178864305ae17dc2f882450c0e43a61a9863706e644826a5cab70c692dae0b582f68fdb10d428387ec93a30b3c1d347ed971642d45c04507947e42243f6808b20fe274487485068d1349dc31c4507947e42243f6808b20fe27443448506936f18c494586388a0f28fc84487ed21f2022c83f89d116d626ac4c289c10a0e26dc74281e11a9543a68748570a1f30d8c29f86610cca1db42d149d18d2627442ce85a506c6198c3b64b6ba1122dac2b887ed02c6022c3498a3f20fe2744874c5290c7214fc32b86611e86445286ec67d06512dae3f6866b1bfa2dac08590dd15a632bc56550dd96d61a4c51f9089011641fc3f6816313a210d486e46898cf61a2286ed0dd17c227f41729100a1bb389408590e909992dae349908916d61fb4223816314f6315c46286390536188474290bba4ae11b2857c4cd0c8a42ec17a4b6b96d6042c0458693147e422483f87ed02c627446c2880f09ee143457b4b6b81161a4c51f908920fe1fb40b189d114c228a428491251bba29c24e8c46d0b3a47e4331842d00d619ac236859d0b4a198432a805703ad1fb63f689d1211228fc34990dd215e43e41b18b6aa1f325cc4b381e7110211b4155808d04e142be3498bf1135a0d8c62b4de7825626ba3f6c9d12112111c51f87ed21ba379c2b88a3b09e242ba7f9c2cf1101379e83f90f906c6385429f866506aa0a7c12c801f004e02746f3817f01f23fca87cc9a70a1242ba86ec9d1086a28ec6d3d0b5136128ee3498a3a8fdb274434987ed147625ca3f6c9d12112111c51f84350fd928ee1b190dc8fdb42d43f6497185a218da3f6c2e520fe25c43f683631c2a0d5414f838904b2342400f809d813a28ea4e8ca3f1b4e274487c9103225a44c60f38f3ea25b04ac505512b97be32bc5d8510382562fc287cc10b1b0a203c27884f70ae22e7a4e8ca3f1b4e274421a90b521f2432c0958ad4a1f30b9421a90f92203042c17b82f30c8617dc1228263072243fe1b9835aa1f304ac50049d19b4e042c4e890e385ee0bcc322863f099e165434149d19b4e042c87189d1101d369e6d38a74a1ef04ac53943e785a20f9a6d3c435216a29aa4d9c0570161266e8aa82710c0e190615586368997079c1e7899b1372166c320857d099626cc2788c189337166c320899b099526de4db89ab0ce6369a4ccd0f708c2266485750f79312079c78d90af21eb13246864461879e152c23082671d2938561b1883093df0f0470a49dd93ba27fc1e784cf096a27ba877ce850b92089431b50ed83c23a12874c4b30a7d438e6c28bd899cf3c6c5a3449993a21a12047c54b079e118474a8091011e071424c8ce6a1a710d485ad0b522a914e629c87910ff6434a86ec53f0c9e1a7a869c3631475433e24480d0a1970d74172837d06a9431e33e8fb4942f285c12c50c3812209ba844c53f0782422229cc031006614e24e3c9c714ca28bc1e7809108c142f602b80aa9fe73fcc40750bb83c2169285ac6070c6142be342863d0d0e426426585951361429e33a8acaa113113c840c4890c613bb60f082f09dc33b8477681671d0541fe261853e933313dc4cc4ce999d2133a83bc4f1190541d625a83cf099541c634982e519c541be1dd8485089d41b62448620a0d707fc1455069959e425c565427b86c209ec87386511fe1419e1648638a09301f411e4fc586ce3f1281cc08b2063426c26a502f822a00da816c66d1fe140ae2448636a0532ea484b8bc28bbf17742ef8b1ca04b0cd4191501d836a15d280bc2a10c6d405613c82750471404609084d89f7f00c4019825f019e056274bcbcd086a3fd45f04e8b81f21332550caa112ad03262888956805300a40644b6b98ae302255bc2ab072d2a86084924294b319d45d4427b9dee09ea51dc1270305268611085c88a7700cc0108126819303240ac434d837a060213dc27b1d2e091421a834d134228ec2a590110a76055c55649a1848a) (q (ReplayFast.packedGroup 6 0x2b0c0ce89128abb0d8c3498c4716ae302421d90971771027604e90fc8a2713f42898b0088d715742358f110e361bc659984a3176d11ae2ff809d08d62f7c33a86f097bf21a405180870bfe2f7a788c4fd1ddb145c4974b1b89462c6a74bc3630cd61a4c6d54e15a0aa410c22e8eba9bb319f411085850b8d369e27884da980f2f845df83630d26301c5f38c4717ca2dec59e843b1bb22f6c2c285a103c21db416b82f0988f17e462b4c0797c22efc1b18c0717ca2ce459e843b1bb22f6c2c28c470cca36163b685a0980f17e47918da717b52f7e2ce8bdd8cc216242c3902f09b12f5677685a0974b172c2e38b9f891a436a2aec5f9155e311a04ec36301160274243855d16e7032c0c89108813b0bbc5b9809d08aa2e7a5bdc36316f52e7e7ca90f3086a2e7c4fc838720263fb45d28dd9178e425c5d74ba5a00e2f425cfc3630cd61a4c21a869f0bfe114c1e09071188e302c6ec8c0296e711545b9809c96f72afc2974b739f2a2f94879836316e610d46ec89f9070e404c7f68bda96e719ac349869f0bfe114c1e08c4717cd27e617289a786c60d52442c5ff1bb9075e1b981950729027660381d7013a2e2c4d38b73025622124d3c9f9134e44c45ea4b6b855a2daa29cc0f9032a05fa04ecc0717c2027429c83c10a7e2e9204ecc0706c63a5c83f84470a7e19941aa8641003e009c04e83891a112dce6c289ba967319ac2ff827a8a73114c29c8e14960f0ab45bd41d783ae3c446038fc2910b26e4085912a83af3a5c22a8f11180e022c5b98bdd134e042c0eb906f16721284583842909e2133425a8b9e83af17fc83f8f7117be17fc442866b0d260b9433d846d0b3a169402b866103ad3dc60858f71215d3d862c285a09e23301c74b8c1d9c2a14e42ff90f8980f3e5474b4b5196a2128c6034bef84d20bda58dc49f16352e965e684351fe92c3e5d285dd0bc62c3a5d2cbef0bc22c6a58ac59d157f198c2c4864094cb07d484d49d789b613c434349998cea1a0a4c4c055015114be2ff859c88ab022c047866d14ca14bc22a89c709ca114c06780cd006a00cc01083c12022096460e8363131114be2978a6513ae00a455f845307820f0c4cc8c08957f275c5328ba493af023c53289d6938f17f47f8402994ca023c01489c713af19b42fd827b21022c540ac4029811e19b4349808b14ca00a422a84e508a6033c0668035006600841e08c1d13ae404222acabf08a9262e4c5854a88c319f42c68666805300a421a91550a96181c12284609c43079c5094aa180aa05be06b80a8805300a4532843502de2f045eb9097174d00a65328e2109ca12244af8a651c42114c01a84e5019a033c047866d0d26022c55080290a5f29942974e2194ca023c55f802908aa14be21a852e9a9730ac1a9452f94ba14bc5304641a1ce0d5414f82588053299404780290c813076424901080532afc2298035078200840148c1d20712c561e080210066404255fc66d0bf637f2550c9ff13af0d8c34f85fd04b22622320ca65174a2a840478a650bf62c54320902d1a96429c879857f13ae079c3428e2109e210a455f4d4b886a45542a58607048a311c1b18d4a9c4317842cc4de78cea2e62320c983086a152c12291550c0e19041b988c506ad2a860478a65154211562fd866d04f611526d3c6730de12a865328aa1011d352e33290e8954310d455085fb1e461bc4673c6730cea2eba378caaf0de2135258aca65162a2e9622983c1188e023a58ac16314ca023c33685fb162a11567f88454962b2c54532843522aa181c77d8435174a41a421a91550c0e17ec0cd8d4a988f135460ec4d909e203e450c4ba5886a45543038ad313fa079c4629100968347e42364b1594ca2c5427284891df62d025bdc19b072d2d0658a8453006a139406782590912118258ac08f0cda17ec7f88b14965311b48fc842c962b058c22a843502de2a868148bd888ab17ec2ba845513ff03344ff4a659f2a023a17ac9dd05e9292e2c481f50b4528667888684940719f4110832c91c3238484f8a4a93ff02fc80e49dd81f213624e2c4f109a923ce07c88f2931f016426c41018bf22862047c08f02022e2a047c9dd131e023c2fd9081138a05624f3c5f90c612776047898f138f114c4e2c3c107862666334869305ca19ec33346418c820e424c7c08f02de04045c8808f0202263c4cc85fb21a5266687984e5091226844cc49c3a12e2d8a4d6c2e506b5266e84b8b6493332c545c3498f82022e0240bc5fb0c6105be2fc816e84df0f3c7b34101811e04042fd845309ca17f4067803504b21a7440b41018202263c137866904f626ea4c7c08f02022f3453a8aa118111c3653a8a0d181226645f04101820209bc047816f0cd210d46d3827b8d263882080c27b0202023c2ba908108ab00a4045815908aa008406a8c47183a02a432890e70e1a0d52080c08f02de04024c5c24521cd1bde11090c68a5f425c52a410184f609bc0478435131e266c08089c11f0e0d8c4c54101896e188c1a189ad22aa438c08085350a5e120c0ad86f70ebe2c5430849ad93622f641b185090d0a18ec4c585f693372efc5e98bc313ee2666284899183ce42624c7c97914d60d8c2a5898b848a205a4c4c709221125ce27b8ba292cf042440744cb8a922ea2137c08f02de09bc13d8a7502162fcc78d8a0c84f7023c13d84ca899f) (ReplayFast.packedGroup 6 0x1fd484c44b387260dcc59e4439878a0d8c3b684390a1212cc506899b132229d2259c3c5087214241b190e7048a152c21a85430a8212cc2a3853888730d8c87382450eda2b1c42e89eb10b62e2c4cd8a4503ce424c428854b0ba610e458a4d6b825602745fb43c582562f9c865812b1f0e3fb41e28a7b17a635ac4ae43c5878a199406343c59fda0f127fac5fb08d93fb616f8fc386c61db44cd4fb586e625748878ae09f0f04ac5c84f7183ce3c6c87a90989ecf496c2544f118a1242647b385950d0d352e3a686c2983b0f3c74a8c1d09a118b66c6862d04c62c5259ec33116792efe2fd827a95cf0f3c1e68ae6967b0b946a58fb493172efc59e843b1315366e1b180310c8120b6045882c85eb12cc17a4d859f5a2f1a630c0591161311e2799074971f15245c74c1d81f2078418343338cf60ccc88a4bdd8a1604246944bd582120bda5c9c2ad17b92e3e27f856c943f171450f911311d50bae2fd8c56818f0d8c29f854305d6031a58ac57f0be50f161b183c50c812bde24489ef02b12afe0358c6094b7079c17844c58d2619048738031098928e631c8233085928de1df8400898b00d42628d3a8fab007c0188a38869b05fc0c081dd80aa049a080ca5b15da13fc47e409d820207741a6809c8f972afc57b84f912010d361b182df0eda304c8738f9d0cd61a4c58a869f069a0bac51b89c303790d362a087d50ff61f2c066834c96eb031c2a14b1587020e7c6fe8de3017e1f2c532c55f0a81266e1988c12813b0d8c04e867f14c91b16266833781f206161988302813b02740958c08813b02745e9899b16ea297204ec09d17ce266c5ba8a60813b027419b818505be43c219bc337013b2ce41b1809d030a2b845098f9d162a0dcc6818c0a813b266c04e8363171e1b145224b8f933612dc5ba8a330b8a42a25bac3630d8b0b7c19f86c496e7080c2d041dd86c60b7c2ff81dc94cb29940c24abf89ea143c4924a6585be299252dc4fb0a2a245251cc12714a5266e17781018256040229cc4cd0a7215b231fc3bf0b9517de30482ad0c590f1600f80310789157608482f28203027459c8185020215742fb8a3114be128c53b45f78c7e02741b181850aba17dc2a38a4513362914284856c946f0d8c1758de3138702fc2af463f813a18fc2aed0cb0ab9266e0ca8d9b02fd15762ae899b167202740c281011816128c5ab499b8aba2f9a080c3630bf217dc0ee86650a860404447c487089d15761b18185157e2ce404e866b0d2617dc58a869f111e266c1b9855d13d62b1c6818b8e93370d8c17583570112445c884488f86c62c544478ad313fa2f94156839106e60e5c8848195017a378a2aec5090aba2f522fbcc1d0a8106162fb818514b6027451b8fa1148d061604e85f71336290c59c8a3114be12dc53981852151266e2fb809d1336291428482e5013a2ce42fb8b731489266e04e863f94723e8452445f7967217dc5e9863f13362f9c2798bb89337361431fc09d16ea2e24596843b138517de2fb863e8e330714354871924c518fe4cd8b930a121a1431f8673178e16145ea491383a6244a5c9c09d16e12d9e2888966933702745b38fa1172517de59c899b188e17da6c2c2e516e5311e172850916e52c6e1b18b1a8bef0b945f08363167a10ec87382450bee190c6234ce18bf23a12623c3630c82007c1798b7b81f2294a597c5f90b49266e5978b7b013a2e2c21d899a965f02745974bdd833a0e5a5bdc09d16ed1ab689b86ac96e70d8c25b84cd01f22c6e320801f14a5299655f8d8494a705fc0c180d5015928be335858519c1289e10285a49443028c23647f58a2e248a1e2c1271ee10bae0608b728047008c6d5420d805a1902047c08f08c907e609c832283bb19040ee90e683ab160c30485f2830b1524529409d86c6075404e40c7890e157a04ec36305d62dec04e82df023a0c0c26c8b51060e0cf425e84bf041a07e405c80c7030902761758fa905d602743498363188e2dec5308a790fea12941e247f5963628ba2e2ca5d0a9229521e2ca21144a2b0c51342eb85ca0bac1be89a685d702743fa811d1e2229ec08d811506c6301c5ee86650cb2198c17584d50a56299401b85c514f2175c1e28a708b8b29ec46f8fcc878b0fd42e585c5078a087c8094bdd813a1fd408e8a7b11be0d8c603811b022a3e1c26a852b1f8616242c3858517ba4344200806508593f0e33586930b62199a46fcdf311be14145244f878cca19841b18d849be7145c27e88dc8feb136c29584d9097e12f4330836316a23c4404e85a10fea07e4532c06500d610b23faca7b0cae13c43fa8e5b03ea2992528ca51213e239a3fac7f51be629c27b8c363166e0d540c4817e94cb081484d47f5840a1fd45324f1186c62c562fc8b14830b02b40c24dab86aa0d5c04482ec9aff235427f89f0980f02dc06081bd1ad12f7e5ef85050a322bda5efc9010a022492176c2eb05da00da5a8c08703052cde0bf818301aa06f2561c43b212d244e14a825890db08142d046f1878a00da2aec63f0d0911ae3358daa813b0d8c04e81d5897635f47ca8543090e2dcc2af409d980e11ac1b18693013a075459b8bd3188e35fa0eac3630aba13c426d811b0de213c426a86610966244c434886d213607542d049138a9213fc85489128de32ecc27f89568abb15745a890cb0de2152484b856d0876)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30c3848022a00f16145d2c67d04422e927fbc0d301593fb62c3859c9d2f0da40d8887e923b17e431c85f91d2e0b3c15f891c905f20bc3cc4fe583c2284248ec5a50b3a0894118891c905f141428c882e9f9b462c35c45c18b82199a7e1c5290af13ed60c8838a9f6311e420985af07b93eae33e85ca9f1b197c192491d8cc6195448e4f87817a3f927b8cd19202e097a788c36d03010c5618a86669d63091c1354ea99f763af413390029c6f3aa470e8eb11c19084656d82111575389625e84d89be702248734dc99fee37247d54d9b9ffe407c1328eb89b0b33e431b4d6b83220d52659c36d0226060a641d02b02b1320614a825a983b0a5412b4bff99f218ca5f0cfb71d7209a480f4211a2c208441328acc892f011c24b4bdf83a609725e2c0e302652efe1648292853f0a7c12f4a7394e627221a5c34b02a5092e194824b06492cf605d8b3c818f0d240634b6d854e1882536ca6d14252da6224846496bf14fc447854296673f9c2724b1b8cfa278c33345138a262f7a581c329159f03d43334a75817a02ec1c54a739436091c5394a6d9812091c55e4a0d881e109471b49fd822600da171c2e105c600da4f1c2e713c527de4fe89f70a9227ca4f1c2e9006d266e2a48b64923b0c94194818d071524563328324820338940804733926a1524497467b831e0c8a1c8c67b04dd0dfe07780f10ccd09be1748324841b026c0c0408f86fe1cca013c08f09e2009c8858028804f023c278802906c60b94106826f0bf615e42b881af0352190401390c484df00a404784f109ea023c287808f04de41dc509426f811e09bc1c840c981922452287c50f09ee1444497485b8a0a247a287c9230a0a2d921c8cb9105ca0d8c47b885b055a0e441b9835484df41dc047425584de095428784f915fd23de5c6895909f22ed242dcac909f223da286c50d10b5233e015868a919b233427b8511119d23364f18505119924565af85051239216e28c891489eb31d4506426f96c624842818af284ab241c27a892c830b27a44f884f911a9023e13782e5011e266c12a408f811e29b412a818514ea3f342e985e10cda00a45df89e510b628a40d4889b0ac2123c2458637086208b42e48a7094eb00a428e8a290bc23f32536c2550d0e09542ee898a9477174c2ee8a6c941b135426d84bd0af215c40ba90cd08cd216e2bc802884ab023c12a84db030a216c53d8e211f61279601483630976190401a89e490b7320c12ac08f0cda09545df82e510b62c6a4f2cf951902150a42dc08f09a600a428f818510b50956172825490b729ec710885a84ab1a4c014808f0cda0d8c34f86050a3a00a41b1876d0c82439c882801f04aa30ac16a9048905b122441646798482344411d44c58baa2ffa0c2c08f05be0612137c02903620d8c1be8cb283af0cec43f408f85ca075c0478fc31419023e4f281d70cf228ec2628a7513ee09bc4f08a3b098a27dc25b808e94eb075c4f28679147629d425b826f1ee2023c5194a7583ae279433c8a3b098a28ec4c88a5c94770d8c3378bbf183a1a1433a8b328cf33f0c4f581d713222912262c4c50cf1283653a8991141927964f281d6943f12cc18049e5a01a262e34287d58cea2eda386c3cf1315075e17281d68d17006c0938b5085d7283c0f38a7683af075c175467986c61f5432042eb86c619047e187d483af0bac86581d6898b17ec0148363098a009c32041d78d26284c5dc8b91096a075c2fd85cd14f6079c2fd86930b9a2efc53d8b911b360d8c3b68641003e25740938109190d13161b18a3b06aa439c88285530aaa33ba0ebca1315c2302c15684cd01f2075a1c0caa90ea50bae175867b0a5a19a41b184c485d71a4c1b1802905d62b3c0d883810d1619e45b48bcd13ca287c5e2870d16052da62918578943f27dc3168d8493cb287c4f24b3d817e158250fcb6d0c5a3eb45b4438186c60d541bf8381143d2b3e349836305d627e41b983870712287c56789f71a062f4250fc363041a00a43209105004e034422385530a81262e1e68ae88e1b0f342ea8df083af0d8c1aa81d702fd18b62e886090c591b162828b9a866f160c2f9409d9fc62ea2014c337005202741e2cba9213e252219bc0291ad5031e072927e80530b9419b8be10e1a0f1406386c505de0cdc1b1855713162e8c33a89cf00522f9246fc58b1f1922362fd84648e1b04ac19b8be6878b1c3444683c48e1b1c341e247f58a0a24fa362c7f50d8a287c46f84f1158f047426d4a1f8fea1b14446c33712e62dda3fac6c50e1b0cdc38d8ba28d8b0cdc0958a5f066e04ac1b183c5023a0c1c446820d0d890cde3fa8a1f0a2e13f43868337119e13c40f382f701f2136a50fc70d0fea266e4c8871b13e51c3686587f513361c346f9499b93361c342968a1e93bb0cd44e8499b866e031c3fa8fe3173100a62fd802908c921760f3885b93ba0bda3fad0cb0fe90bd60f382f50c8d1fd609583631f6a0d52063c4bb018d1c3619b818586c604740c246c5840207cc29cd09b09b112ce0f98201006d10e633e82210b160fd42e54337a1960f1409584390a72142419b870d096612dc788826f1466023c8068a78811f17ec04784650a8e10d429a44b393ee3dc452e43378a7214241b186870ba60cdc25984b70d8912ce49a8bc7033a19f42594337959e23e419b8d808a7327ac7e18a4503ce) (q (ReplayFast.packedGroup 6 0x36748e9880f0f121e0c25b84ce901f14444074859885e0ee406080b7036a0db45a880f9023a474c42f88830bba1e5443c924310b1220e3c688712486214a42fc42f018202dc1dc81b506da2d4408e80f923a6217c3bf88212486207242fc3b9018202dc0da836d16a203e408e8209032a474c42f88591e8a1f1a42fc85f1e8a22ca42fc7791b4648da425cc5923a6200c3be9243100d20ce8e9880b0bba204a1dcd115224207841b29117018202dc41981b7023a0ee444185fb113a217c4578e951095220e1b29117018202dc41981b7023a448407c842f23a6220c2ee879510f2222c6c08858877344546e983b891071e3443888831b02214a419c365222e4454197802b003606c40919159224220ca8acc0c100560e8411281f8906702dc8ac8679044222748e985e10ba620ca8acc0c122b2226a426d1d31166177444e43b98186022c0438a9d02a60e8410882290c1a18e41dc442f818202dc015801b1afa10bc0da8123109a47f61b2911696230314061863722e21882426c0c1016e10bc0da8335016e10bc0458541005635f43bd86e10036048c8e987991e121a2e2828511109910be6be91d3018a030c060808b005e00ac00d8dc70a8604e432b86610cca29940d8856f00460e2c8fe868b0d3a0cb4193902d044208bc2d18401136e1d9c2178b11106547f606180c114ca06c4017801b00460e2c04585430cca195c015813906620c9a8fdcd7d010e00ac00d91f782463c4409351f5810e3c428f9c36323d147c6162820ea3df022c043846694cb0314060808b14c93bbe13382651ddd37ce1ae8df2a15b180c8564a3f858a28fc6b151ed80760dea19fc33f1b8517ce2c18609048e17ca6b1c0870112358a8f5c3631ad13c5e2098f1690ef201c1238876a3d30b946f951e586de35a28f1c08905ca0d628f0c22f0b95364e04380891b251cd639a8712a3bf098c73851dd9cd6165473b51d7858a0a228e9c12b117547460b381a0a39f02248e745ad86ce16b28e7c35d06ad3166044835f18b147363eb88a9048e204a60cc5fb08d1226660c8898947f1a7451f51c5858a470e2fe863898af17f462b4f319e6242d28e0c4c10a8524fe334866d0cde29dc49f8b8ca37f036468851bd8832376a533c6690cda14a2531c6990c7128ee51d8a630bae299a8ddd1c70b8d37ae32182f08b2f37ac2cb51b98a2223728dbc66b0cd219b45c151b58bae25128d6c8e903ce251a8d5c995021225da8d4c0f90d3619b43378b510ef52e0e5bf8b8d0ba22e125bcc66b0cda2e0c2eb85dd16f12e0e335866d16fa174c5c149b5936a17444de42bf857e087412051a59cb618c28d0c511124d24fe08489588e671ccc49f519f8cfa0cb28cec33b13a1466e1a085aca33319b485643c1878214f40ac51978cda2c0e1928329031a2c0c09c519583ce37b28c8c25306b1463e02a80b0a31307fc30085a29cb7123c72d51878076347a709c05d00be018c70951838d3a06027fbc66d1ecb1a4434f4f4f809e3fda742c6011d093a3e7b28f4f1d1d46062ff85a4a2fb03c429f4ca1866232828bcc69b02fd3d960b58e8e975b2eb44a784f91709245632b891489db16bc2764a89810602047b24a87848e2a1c21d8a88a2eb0a8412f5171866a3ba6110823a9dbf0f2c2cb4e9b9cfa3b7c0b38ee89d1f3a6c0b28e8e9e9f05a47a747e78fce1f1c0f388528e4b0a9c30e41a383461bfc3924ec19d8205340a08f32a2df00c4090413381ce04ca8b6c37f0241459e073815ca2cb0da40c051639a76095a469c265055d069646981a4a2c30cf485c515f807601c28aec51f0d19456e39392a2a2b303146be85608e2307141318710997732ec09751538106098c8a5514f8e7e1b328a6c0d9030e06f259bcb37030e05fa8a3c051024d260e06c81bc91f312141dd84008bcb16ac72787130e6a1792276c4ed07da004400b87729197232c56988f90332260a465c8cb1356065c49f48cb833a066c46546e3881a1b8a7a4c3c30b41228e4518f48a28738e411c48418d3a18e2047c35d011e210454f83a69d8b3b14039514188e212aa89fc35f060d44f6101858506021a742d1513b823a33521e1c6610a7e150c1e1888ea25b121c2264185919a0612895c0d9036d44961c283aca22b0d9488a512186ca080c88a5117865e446a88ac32f1941444e23a914aa21f16e42d5904ea2130d8c1aa865106ae022413d860322111ca615884ab0eb21ca2881c03d01ca05947e6c15d1f9a01c2880c4591f09101e23984e1080d2a3e23c83b707d5159e2b38a8ea1f30e6c34f50f589920f4a79ac1e1047d3a9e79a8ea71c791b9e24081c30dcd43c60f38854833f067c6a78070a1d3198c32a8328a1a713c438d50c781560a4a748c3671d211c5e34c871683af0d940eb50bb8c023caa85ac5ff0b4508560c88214a15f03b44314437810a10da853c05f23591b9e2dc86e71ed1424e20c804100e12fbe5f783969d0b07fc742508980a201f2642c36b1909420610f85c6a0ef0dac34f507184a20d5a836c2d902060bca834c4b7099b04142664e5b8536348a6d4c5851b5121b633e8e5b0b0a10e443689e2a0ab3c2471d813d1e65412606580cd0c3940e680f902f9f6e044475c4e518116150a58bcb171ca140b69208326a05308a41944615857e185431b50178bf2289a809c5f92251008e1b180890182) (ReplayFast.packedGroup 6 0x2243c48877032e3a623c5c0910116021c6ba843b0efa065c74e47878f561e7c3d787a50f6a35d43cd4785810e02242fe8d568f03022c438880b0f1a224c3bfc157032e10ec7a84777848e133a345cd9d02ee0034015801b0d150e566ce8177001a00ac00d83950d17048416b43958bf236740068209072a1eec62c800d01161a2c4f087d30ef21efc21d815719fa3d440cb8a9d0f811a2e62c800d0116021c345877501221ddc3be881108763a7463b8197153a1ffa3bbc00d010e055c12388ad1d121e4c0cb8a9d10511dd6400824710851a2e62c8089099e20043c1815719da3d340cb8a9d1035133e0458087011202447568e8d0876055c408439598b2021c04487890f5620ec3e6809110ee3a646328197153a208216bc7e90f3a1f943f9843b0729078e3cb8e9a82ef078c177800d011600ac00d82d71afa05dc0b18121072a1a2c44684ce8d1705dc08191d303c60b5c00d802b05de058c090800d072a28646be800d23a6367426785170c8621bc444843b1079190e2788578899f1e243c1843b0f250e560458087139a0d2c7a8816b1d2505de00691d3010e05dc1ca817d1ad203e41b184cf22d21df2267d1d3001a05dc1ca8d6906c6021c0be80f909e2145c2bc916910110e563bb85050f5105de0f1800d23a6021c1ca817702fa426479c81e119c21ec21cac1e3001a021c1ca817702f910be28e857882ef03e40bb4395a3a6021c04487af132242643cd81e123ad0b5e177801b0056049c217800d010e05f43bd91d305ae0e5417982d921c6200c17b91e30fcd10be16b91d3001a078c177801b0056049c043817d0ef6133c21787770a221e9a267cdb510ad10be1a58d5f018a030c04385ef1dc20bdc0f08ce10c410b5e8e9800d05ad0d2e0458087139a3b720f1c00d23a60d2c0f182d785de006c0158127010e05f43bd8a1883c7474c0f185e30bae0d2c21782d71afa0bbc015801b0242133c50c864302061e4c3c0878f110a1e643c387831b7a167a321c7a30f6a1ec444287990f4a1eb421d90970f51133e3d58789086f040c50c442f8696474c0f185dd001a1e3450c808701f2040c0be87ae8697474c33f834b0d161e121cac78d0a22214a1a5c2ef0056006c16b81211b4d0b5e8e981e30bae0034043918302fa35a407c836305e60b6417b880d21da20ca0f1d1d30f2a1e2c0068177010e03e40be87ea82ef28648e9400da3de0032083d1d30fee17742eb87ef110a1fc2006c395069610bc0ca91d30116021c015801b099e00343fb87e90fca17742f185d70fde1f8c3f885850fe6462421d87bd020e06c4090879d0f3202443bd8e7a820f1f84156884e801b133c1ca842f032a474c06080b705ae06d400680f916a20d8c1b781070bc605dc7a2877f103204243cc881c82ef03e43bc87c302121e643e341078116021c044877510561e5443c884510261f5c1cb810701f62844131826903c610dc756400d872a0b5c06080b7036a003417982d923e620ca006d1d3072a0b5c2178195001a05dc321881b108a175c41f858523123d144f04643a3a610ec41488a90bae22841cb8585055a46243e94177a3a6208443c85d710e616148c48f450f99003632182d723a60e54045808902ee22a400685d7044222820bbd1d3072a05dc50c878b8a0a21920bbd1d3072a030405b81b5032a030c04580890bae1e2c1cb88250b0a462416a87c11dfe3fe40bb824723d21ffa3c5c627117d190e1ca82d7085e06543bf87950f121e0c3c9843b05e60e5c32186270be10b5e26781b105ae1e2c00d802b069604841ca91d30ef61e643f585e30f02040c3d147eb8f2a040c3db47998a3a136a3c5c01b00560d2c26781b1024210bc0458089066a3b6c77c8f070f160e841d183571e020d244038801087620423c5c0871ce6022c78380891df23bf46c982650fa61f3421d89e085af006c015834b099e06c409083950116021c16b8795108a1edc08183351e0e116c73942d7899e06c4217819523a617743c687af10e2040c179912305ae37cc40544cf872a213406080b7037a133c04387658c023a42267c39523a6030405b81b7037a0d2c26787650f16427c43047658f320da400d851716f62862267c7eb0fee128c3f24395869610bc0ca80c1016e3674267880f036a212c15588830eca0e541b1884f072e216440d484f872e1f821cac34b101e212c6ce80c1016e06d426788830eca0aac21781950036022452980f9072a0d5c427885910be1ef242cc08b01120e5c41088230f821ffc41481e71af10e5606080b7101e06d41a5884b0036133c44187651b3a294c07c82ab23d20dcc0ca839507261f821cac859072a1f023b2c08701121d92441c01b005a47c2425c0c1016e203c0da84cf0696006c016884b041e0dbc6b1484b818202dc40781b5099e0d2c04380890512212c07c817723d2217c3de91690f7d217e3fe885985e60b6417b81e71015213e3f291691001212e6ce8089010e0a2406080b7101e06d400d884114a520e628e84d6901f0b3c267801b005a0d2c6c3820f1621133e80980c1016e0ee648e81b48697031406180c1016e00bc3378c59077206d41b68859099e17e41c5834b0d3d133e21780c1016e0ee40da836d16a2047442c8d9d01f2212c8e98883099e213c41c8857147e35d43e344cf885e0ee406080b7036a0db45a880f910b2))) (q (ReplayFast.packedGroup 6 0x4e7368e810b5e004473e8e7708120ecc2568e7f08fe0fb43a491570e8e43541a2801318a900462f28e6d1d02003406c8065002239e424681311cde072c3d380d1087a062c7328e7f1cce137c95b87d68f4f17947368e81053639c4315879d039639dc73591dd009a098c3d38f1903d91ace71885a7240a1c2c3598e7303da08dc8ef45e59d0239b47418e770fc21eec73e841b0f3a17923ddce830fc239dc7408e6d0f76105c2f247e38cfe14aa3ddce8101b2344421387bb1cf11f8674086270f69179673591dd0bc91ce639c85e68fbf107c73b47c3876a4402098c48d01b2019404482a101a210f40c58e651cfe33ac09886eb22ae3c843e14131826239f421390d900422e7a3ebc34522d6386a3e9c62918851f3e0798ace8f9b44bc03947c788ea4a123e1c79d1cd51f0603280db01a11efe04191ca8b7711cc238847508ee39e473d8e7f1d06022c47c8e5b0b7639c23ded12f042d1ede73983131cc912b603280d9031615bc73b89830f6e39e41d98473080a3a0400687bb091e034415082a51cde12b473647b7884e02d47d6852a8f5b16bc740477388ee3a0a008c00d01b21ea4032847300c61edc0088017076e39ec3dd87ad09121dcc2d78e6d054a03440c58e7f0aca3de43da477381b21ea423983ef09c239940c38067054a1dcc73647b78f6e1eee74180090f691ede06c87a908e61eb41f683eb0b5e138426e8e6d1cca39fc1528187091e019a3d6c00d01b21ea403284730e92479c8ab87550f6e1ec473887ad0f5d1ede8f387550f5211cc2478e7f0aca1ebc3dace710f6308dc73947af8c5612ba3d6c5651cfe062c06882a1054a39bc73681cb0b5e0d123d5c0091d011ea62028e768f4f098c15847a5862639ca1e0c48707811e8e0418f1c8f4343ac10b479f801a3a021a8c6270b560d44320c0811ccd0d4603087731dce476c0e081cb1cd60984737834f184e0d44320479d846a39ca3cdc3111ce50fd62d3871318a631446b8847308ee11d473c8e831cfe16ec73492af1cca063c1fa8c0e8e27000c0078cc28b77062c245806b1d02003438985bb01a11da604284711ae116ee74080d91c0a170c73685a71cee085c89782fa87eb0fd400685bb0b4e01ac10b918d0d6e01cc01c813901ea2c6a389ce810b8639b42d382a11cde020c0e592050ee61c4c3ac87690f2f11c46078e7a8ed3062c24584030abe158c3158471096239ec3b1c45720dd00262d4840f0c5211cc00483ed0e921d7c30840098c5216a423980090ed21842004c017001218a43b182b104c216a42078ab1236601cc1a28e051cda08a47358263185639ba3b1c5a90c5211cc38f87630c211e561138e728f273da473c41a392fe0e3c0d1478f8602446c02c81228f1b25244d88b8120d22f0a3c5cf8f1c3a051478f47898412248a3c3c45f08b239ea3c2cc8d096d1e0e1d98cd68eff2c345f5477b88e615ac20684ae8eeb05d409444cf9c0237942dc8d6e8253015409444b788b24502148c88305210e561ca85ab0b5e37a21cacd730b5235921a5d25b09550b5e00a83ea84133fac413897882fb12dc29a4177953a0da4092417188221014725416d859e090a083c221048100368e98087001a05dc1ca877f020e05b40b887e90fee1fcc8fd85d702fa1fc43ce85851abe462412387bc82e3041c3bf8395001a474c0b891fb099e21e42eb8f6110e505c63bf820902da0d0c0838395001a474c043817d23fa1dd42eb8171040636a434e85ff060e199472887ab0f9a208441d80910f1105b6083800d02da316440391fb23ea47f43cf87870ffd05b6083839502ee003406280c3010e1fa43ef87f31afa47ec76b877b0f3a0d2c6af85ef0c3a3b82083c177001a00ac00d852d02da0b5c3ef810723d6048216bc16d0efe0e548e98c591026175c3c2880c82db14b40b68783020f0034043817d072a05dc08382d68f0700340b683430efe0e548e982090eea175c3c281708d17080c6504171810e05f43d888a11b161f3a0b6c39502ee0034043816d02e21fdc78887b682e305b43bf8177001a474c043802b0036175c0b891f6899f080c3bf4171810e05c43ce87f1230637720b8c11d0f0a1ec20b6c0f906861dfc1ca91d30056006c0b18157024208243c084cf0bae05c40b6878301221de20b6c7810a5a05b43c591210d151e2e10487cf0f0b16145b944cf8fae473426788448f0317fc6c8477f872a21320b6c19702d91dd6043817d0f6e47346af4395872a00340438f11001a021c1ca817d23f6460c0bb87e923ca35a43de83630fbe1fcc12387750fde36443f2843b214a1f443038dd90fe11dd63f9808b1aea22343f24395872a05dc3fe4395801a0e548fd87750f021dfc3c387850f160cc488d478b86d61de412387928f0b003404381970f0a0cc47474785801a47ec3c24787801a31648fd8d7d10061df408281970f0b0cc4772477f8efe0e523c0c00d072a47ec6af877f9afa1e9c8e98fa10f511dd68fe87a11abe31643ff87850efe091c414468b9052208440d87770ffd0e560068d9d072a1a2c3ba878518b21dfc0eb88291042206c4118d750ffd1dfe0eb87c08eeb00346ce83950d16316404587850f0e1dd44f087d30f9a1de43bf87be8eeb1dd43c587808eeb022441d88010f061dd40ab81971e991e2e04380910f121e2c3c98811032e055c7444789810e) (q (ReplayFast.packedGroup 6 0xc415d8295053a1dec737421f826a3a0c01c8e6d000639e40708033019e0a9c1508e751cde0d2410f880d052904d60018e79090200e473685b90102482201cc2bb0102000c73c813500723a0a09ac08102c2399402f82bb0b6a43540018e7901c2315473f848f02690aee0018800853b000c73c81611cca020407086a309c239f42758e7f00be489c2f6927923160aec1ba815b1cd20e340b186d8852b000c73c81611cca020407086a309c239f42758e7f00be489c2f692792316276c1a492c902c60aec1c686d91cd1004e0098e6c80070584732805f0066000c2378485091a39ec741808525621d6414a83fd080639dc7408625096d0a5600181611cca11bc2428e7b010a017c913875f091a3a0c2d38e810c4a1842001c0330006436a127c01106ee050c7344003852a435435e80031c0a084e1278e7680070a543768759080600442138e691cee39f42b5879f062a39c400186d10ee5001e039800704250a5620181611cca03840198025025e10042d382951c0a050473485bb053a0884736429d8e26482214ac011084e1ad4734400382c2399402f803300060a5c14a8e6d1cde020c14e91ca8007058473280e1004a00ac1a380d10f8203747028e69028204bc85390d500061af43ca807085f71d2473642a381ba1f8214ed1b30c164812127c2fb1d01087e3a786f282c300cc0b08e83043e200c3cd81611d060a9473682a11cde072c12787ad0689093e3cd81611d060a9473680611cce0a9c73a82a11cde0d24067808101c200cc38591b3231620348e5421f8f36058474182a51cda0a8473781cb054e39d40678e6701ea03cc6298c510b4e064c73c880f0b6e0d120b0c79b043e39c414a82971cde39b40b0870b049e169c902424f82c21c2c3cd821f1ce20a5c73682951cde072c3c9879b019e00cc20041619cce1e6c10f8e71053239d414a8e6f06920a5c73681cb019e038401992032316093c0b085ef1015087e14e8e790fee39b43cd80cf0066087c200429d8fee39b43888e0500ba399c3cd82a31cea0a7473780bd010203841a38481244e332c39381630d660e341c781b51cd11ace3598e808e23399c3cd87f71cda0a8c73a829d1cde0d2473a80111cd20e3c38882291cd51fde23b80611cce020491387270fee39d43fe8e05002239a495186271d011ff673380810f36033c01987fd1cf216e490447fd8802436c2d384031ae11fde1a88e808f4b39ec2d388f88f371e943cd8e748f4b399c07980e100620dcc3fb87ff226e1e942478489100e39fa3d2c7ff226e1fdc73383730f4a39b407a80f30062314c62888090b4e064c73c87fd101f038401983490f4620360b08479101714b40ac8e7a901318843fb48079cf6387c1a487fc9007179473c480188e639e23ffc7f71cce1e947368061010203d40798c5318a216d423984711cf239ec0c988f88ffb1eec73747f79d061e9473687f70b563a023fbc3730f4a39b407980310f7639bc23b87a28f77097c72a8258807300e47028411216e16a4740477b8686097a09ac34718aa04bc09a8e7f09c2157c73e856f0f7639a22e0c13521ae2a3a2dec5bd0b811b8e72a8c2b06b5101e1a38138862b1d2c73b834718a631443f38e7908e61dec20386e30c52399422b8e831c1e04e473982e901ea0c523f3c4030ad63a04315876309611e7e73d878708e212a2368c48d068e0a6c3cf87c087f7123403084270da2169c1fd8c6d016a0ec473d8e7f1cee34dc68287371f0a3a02368c1c3068a1c2c382848d181e436c73d8e770762440474043e9829a01c21bbce8107d20eec73b84670f0e105c47d43478fce38141bb8403068e1b4473c47e786ee1e5620c8e7686ef0ddc23a8e7f0f2a1f9c702479586ee11c473d83471cf21e5473e87ef884e303a3cac37708ea39fc0c88e75031e39940c58e6919d615ac0a1879519751b4606680bb0fdd0dde1bb86d08fe7109c3f7d0db0fd7008403e4795871e1ed2368c6d11cda190490446b5828639f21bbc5a7068e39e43ca8e05002239a43f584271cee39f42b58377068e39e447c86d11cda01843c386b509511fae1a38e79019a0ffa3cac5a7068e39e473b80411a3e0dde0428794868f1b4473687eb1c0a104423983dd0b723a0c1a38e65030e39a473380810da239b4030818f1cfe1fac70284110f8e188c1bb47eb8da239b403084731cce02048e591b30fde1faa3f8c4050dad1fbe2398e6701021b4473680612396479c3f7434788e61b447368061068e39a47338ceb0102472c85391e72366050470287eb0fdf100c7408c711ced1fae3688e6d017634443f5434788e6062c7338e7f09d60d1a3f5cf211cd51fa669d825e8fcf1b44736818f031639943f0d2af1cd11e5647c8e7a8da31b447348011031638147338e7f010239cc1138e811cd600fc3eb46d18f621b440a087b68da31e5473580131c0a00fc73983131cca1b4473347d7884a11d468f47bb82821ec60098e048e9308ac73946b38c4e0ad22f2c48d080112b61b5911a8263037421e4039845a1eac73840118022004e1178e7280233a0406c8e6d0bca004473e80131cf2109c09890d91a2239bc01080391cd647740e586b28027004473e84ad1cfe39dc2f28e6d1d02003406c85af08120ecc23f83ed0e92479c8ab8755240a39bc15080131cca10f42448e7b0f6239c43d3c62b096d) (ReplayFast.packedGroup 6 0x1ab2082c857235604140818a4290af2484464810b11d1157616c855c90a71a741e185a2909f0294090484d83fe2cba32fc6590ca2197c33287e88acf01042b34171881e05c2425c449238121161b3919a8aa311dc2a840278b22009a27ac51d09e9210e23c8ed8907f180c79547f188e61fc217dc60305f50a161b5828484234614108483d96f246da017c03b00e5008e01780228a1b17f428646e982ea1ba2419c6530cb6185c2e5848d0d2243cc39281529057074c7b8482988ee464a413c05f1eed209600e8bfc8047006c011450d86ce2efa12ac50d04a91186173846090470164888482198ea049240ec47b08b215a421f83812361206e1cc869e90330a8435d4813828623d23c1c4090f05204632b8f9e901f17e430983f721dd20362fe9198901700a4404c60304f5201e1b482cd035a0eba307c18b0c1d200e1b78c568f6f1edc87b480188c6223a29bc1570a6d1ede3db8a4e8fff123c30e47fd8b0a42d23fbc22120491f9e3358ec6899b12d426647e18bfa43823efc5d50afa3b7a3e5c105137d1f060828e028f6f427c47247b58c020d9c160906a85930d9c16447b1a00a3afc13290228c13300c6058609181114363d885010a191ec63d885050a222bb23d8c8fd09ee23fa3d6d1a50c71040608087cb15de245c2818b588f570cc409247a981ba06f23d2cf831e4a050471141cb8396228a3cfc47309551e7602383d3229e025235ac0630d691e6e12785c68f2f2b9c57883cb16551e5616683ae8f27016411f46f182361bc23c2c2a703221e123c5c48f16d91e160c091651dc51dee0a08a8a8c5f18bc34f4773828e440a3b4c6631d99163e2da858f220e007c090475f88b6391a3a7cdc51e751d2e1df90da8ddf02f4377474985fa33ea389c0d5015d1ab604081c50d5a276a388c59500e23b241eb4567883a159c6a783e88e1711ec67f46f3830201540bf46e981aa1b6602a80aa8da30efc1fe44c5919606e47c7400980123e6426285e10bb62fa2262cf9917ea16447cc84c48d6b1e0c24091ae8d67011c0b38cf702b91a8e3a085a082c304640b04641897a2e92308c59d144e1d02305c5fd20cd0c1e1b582e3060d170e2d085a50cc61a7418345c1832e0e4a2ddc36f02fd16e681e900306923dba197c36b03f63282103c36505ba4454197924b074d058610381608b6f199c8cf80f5027116d601980210241142e2858105021225d2285c99302062902203cf75080e144428b8b5880d3022c03482a5219d142604584871a4102ce0598eb31d46098c75744f3937a040c53b44218d3a0e9a203cf7517423dd42858b6287f71894314903487eb15245db43ef86ba0ea21eec4d90a4d0dd61ba893d124213cc4964377a0aa0ddc76a814b1c210dde0a2813f1c190dd61ba8973122d0dd62848e1886a3195c3328326868f0da44d242c985920e9a1a2c07f04ca476a18acec10f150bee34882bb8cde41da151c693247a0e2a14ac1910abd0a16103811f060d093e33186550649087e1538d248427049471b40b980a2325a059c0b31ff6099c7d940b384d209947d740398c0611b2004c963112a25945904003816600e47328009000638141098e6d054602cc00480b9000616ec06f421388e639e40018e0508ee3a0c2e1821e82c30b7c89f40b38c82000c702805d23b21adc109400f8b4e0fba004c00f016639e40048e6d0006381473b80410832347c38980850f49003e73b80031c0a02cc73c800f001239b423884191cf6058447c40b3801239b40018e05082211cc3d683dc801300241528e83001e000c70287ab1cf2088c10f400980d2003c15580031c0a0d1c740800d084a034414a8e7900123a0c24784891cfe39ec3db84eb0b822a3c002874b0d8202ca09ac04108321e12007c00f1ce102ce2088072801f003c7404013954a01ca007c2fb001e00341a385ab0b5e3a0c73c829b157d003e00780031c0a01ac73c841300d239b40098e6b046239ca009ce4f007e1f32007c2fb068e003c54f8e6f240a463435b80031c0a1f7c0018e0500e6010473b400f80063814237800f1cf212145518e7a801f104c1ee40038f6a004c0018347001e04d2008c473081e16bc3d7875523ce46cc142400f9d02003c73c8473081e13b2007c2bb002239a40308e810c56003c0598e7d084e1e5c9138727254639d47398351046a3a0c1fd8e6a8167003c0088e6900c23a04315800d00ca10843e38e7f049e01ec059847708e23a0c73d87150fce39d48ad8756816701847bc400f9d020214059800f1cf60eec24283151cfa10843d787552366182c1a24315810a1fbc73d42bb8c821e740088e690ad639f42b48e7f0ac63a0473581c318fe39e4245842721b614941de84d8853b11cc20286e8852b39c42428e7b091a3a0c3d8842500ba02142378d050fa5087e3ca8e7711f2010473d8e810e9239c43158784800f2ac48d9800682c3169c3b48e7b07ea3a0209ac1391cc900e620380039cce000c73c8473010200e47368135043e169c9044135826a3a0c0b08e650102000c73c80e1004a00ac1a3829b052a03443e080dd1c0a39a40a08473214d0a5609a8e8302c2399404080031cf2017c2378489091e4ac473d8e7f0e960edc27587a907d5087e0018e7908e639c410f8e75026a3a0c0b08e650102000c73c80e1004a00ac35184eb1cfe33e438a421f843e)))) (q (q (ReplayFast.packedGroup 6 0x174c5c08ba38e36141428b8b9c8e371c6c5d74b8191da2344498890d1aea252a556c67f013a257c53583830a4e1884246842916e62ab2535c3c5066a0b3c535495f92be0f125b9c5d30bc2240c5a8d09f15f52c767ca84871acd2c6e857832295cf163c8b646f38de602b48b24ad3889a00d412b4acb834e0ea2535c841074d088e006842f0446226a530c7cb0651270e8a38432935702ec4e1422383660e8438a863680cf19f41928327044604dc03348db8cda1a4425d86668b7b16f431b425384a60a2a435c69d0c650e1e1c3838901a116f664f8a630b791f2e16e8311027203b4181458b8cc2162c26b863f823e2e0230ac00d0bf6184e2b887ad0af1172641184d8813b027433f85c909e2095432084d48a33146458045c9813a1c6c43544c5898a236c2828a34898b13dc8dc409d8c260f14262809d0c7e08842e48615135623ac52a8a450f9625e230ac3c50442131404e863f0c26003430a85c90dea10bc52a8fa114892646081819715cd184e1e282210b92131404e86150c7e003430984f1132226ac28749918dea15e2309c3c504421724262809d0c7e264430989ab913610bc5b986d293230f1411085c9098a027430a800d0dea10bc309c71b125e2d9c5b245c98c260fdc2e444c5844219f40068335059e182c8b8810700a613145fe91bf03ae083a262c053066a088433e843916362ff4107409d8cfe02744c8852b0a2626ac5a884c4935728a42f08a6a8c7f088433e82dd066218fc1948be90649264604e87f513223f8c52a8b51066218fc58e899e932329845a883310c7e2c744d544c58662131204ec09d15963f8c569486b97521784580409d813a1fd63fa8eed17451fd627e87f4813b0f1404e871b125e2e8c43588670c4626425fec03105ce0c94595832897d3063430a838a932306744c84a3f947e03421e2c3c517d217745db4be9878a177438d850512b52efe47c842c973f19943b789e2932326442b6839708ea476a5cdd09f16c12e0608b803696f706cc19a82cd07590fbe1be83ee9233141427b8918955b29ac5c089490aba2ab25bcc50512911e6e33e879a96e714745b6c82118b91e6e14c829b0f352d662a98848813b02745864b518cfa0db416e800d004a0cc4110824a96570e1409c4b1f822a019237bc37d066a1bda3c9c793024118fe6098201065e0d7c33782e50d26003433e82210652209444188df0c7d2c7621c82210cfa003416e832f064a0ca453a818d03760e2c93282a7020e08ec4d091f9084e12cc07681e296370b748fe8b0f162303b41944b0f89664452586cb9b213e24da57ec1b30f292bde16f833b19092bc61b2919c95df0b048a18fc4893700fc24d46e385ca063c371832c95db19b48554ae797de05ca567c0f91b4d2afe5908905213e2bf2552c66d15ee119204cd04f1d7a418479b809920892a8e551845b08b23ad2551d03f08be3ada3afc75f08b2117c7044a9f847e08ec06d807c8c83198432045cf8cc219942e74a539b1a2c72527c11d10f113a616684e8947f06cc2bc453981ae02ba032c0650a711f7603287dc9193019446448c780ca231a411c0651045215e03288568417019410547ad80ca1eb21f3c06507cd1bc603286f08d470194351430780ca0c1a284c0650a11237e03288de843f019410f4a2780ca2c6a3a0c0650e8113a603284e8944b0194818408f80ca023a50fc0651cb51846032861085c7019417149e380ca278a259c06509650bb603282ec943301946d549fd80ca348a4e6c06519dd26fe0328d0891230194448449380ca124a37ac0650de91c560328714934b019486240d180ca034201bc065006d265e032909a93273e8451249839f4223fa15dc603057525fe085911e92eb19bc16e874a92e710ec8aa496589723f42386caf30e1a2c4a441c065143d21ce441887282ef1a740bb412980ca021c81881288ee305d4090812501e21352022c04504ce071404992590ee10266275809892c7019408c89fc8f9f1f3c09c475f8ebe381a032c12b00c9248e1d983d28dcf0ecc37348b7866a0902452c369114920de073883690d311cc1f548378a5a0572035c6012331019645b886921a63c9c0358065086220da48bc36f014e180c14948f589b219941814171963e05c4729475d8bfe3cba012c033004a21e43ae8ca091cb07ac465c97d23f1177e5878bf10bbe30122e2c5c514c11cb60608c5907150d4e1b08352880f11c422d84a924b6025a1bac40706e9057e96983490e5a462c0af48c98d22199c463c4c3098200da3a7cdc50e9e117c74348bf88ee18a425748b38af2062c2b848af8a5631d2456c83522a20c9242dc4f710b51e9e26180f687cb105c3d340998fe20f9404c47c9810e0a243e447dd81121f72454c08123b1228e040917a9143137c099489d8a922c022f8c4590be1225628588c70216239a3e9c4770fa5224e77780029117300c60585d117ed22265038a0f0ba22802037c03d028e01ba441c513161213fc483420b8c02082a43cc33119a921de19d8e9690e7144c4968aff0a2a2e82438c0bf019a06d2437c36f1381173e3a585ce90cb12fc090484f897e213a381c4d50cc242d20f6c6a10e0607b2430c08705111e26153838a8417082c2ce420984121e244cb81031489217e015812084171d0410585a490b3002482e485783e207f401b46ad8766) (q (ReplayFast.packedGroup 6 0x6342e742ff85ba19f41988221064a0ca40c6809d05fe173e1b287ca85ff0b7433e833104420c94194818d05fe0d7c3e542ff85ba19f41988221064a0ca40c682a30cde499453a838b019e0a9c47f87cb0b9e0bfc343867f09e2240e26b825491ff0cc4540908904710b86170863f09b1162e04e867f0b160b7433e833104420c94194818d0f960d941af836d14ea0e2c93281b5054e041c4d0842720ba23f6278857906e923ce1ba852720b923b68f0842c8b17162c19d867d05ba08848fe83250652045c595488386760d9433284bf097a220a2c5c09d0b161a1a2c6c09d0d0d162e278867d05ba088419883250652063415191970b1a04e4015858a91cf027434148e383fe0b04121485b8362459213fc27f19991b1628e8c748b3f08147b0451790b62d84288892a87af17fc2cf401980321cfc1eb44fd89fa145c36244fd924e13f449b48d980b2136a468c5430a8219946b548c3803e07c486348bd99f225c2408c5fb13ba2232407c67f06e91f8e30181ce8fab2cf42ba47699e2e103c20b8e448d0b38e412144cb89962f0a322c1250005178e1e48b428baf093c3e745c986fe048a2dbc2490ae112d606587ce861f090c187823c81530b44634409d813a02a425a85c90bc616dc1e28ce70d0a175c526909d11c5168628e85a08bc7172425a80a9013a16dc53c85e3145116de10185b68b9312d4054809d0ed20f1432285a1801a16842e484d48ed31da434285e30bae2d4404e84b5015208846ec8641106628bc47984d88ed31a142eb80a9013a1da41e289508ed31a142f189088d0b02a43b487d50d0a14145db42f58bfe1d748c0811505e91da6054895a8d9f14746cc85a10b9312f427bc4bf0b8512d625a85c90152027427b85d70bc61b3c3b4833105ba44f484f8b5c8ed328f41e28a228d9f027435584f70bae172453884f70b92178c04e80a9078a264a27bc09d0d5602a42e48a78896b02a436784b5123e175c48d44b58d9e02742e484f70bae238c40b89290662080c54084b51d151b3e2e480a9013a19f41108dd9078a3964419848d12ea1b3c52085e314451b3e04e80a9078a1f8c054809d1bb219f41108e59091a20cc4ba88e70b931b3c3b485d7101e205c2e4480f8d9e1da42f180a9013a0f145b38af48d9f1b3c3b485d71236178c054809d078a23f2367c7690fc6339c36785d712511f8e054809d0fc60f166ec82211066003443683c48fc7178c4c147698ed202a45cd84f68ed32d9c27bc0a9123e02a43b484f712551da6054898a8d57080c345869d0b491a2619a85db858222922e4c967170d170e10281f5006d0f162c2867d0cd639642e383f7078916862d0866109a916de00685a10b8616262c385890c7d12662ed842c878b19f482487250b6d04de4db848f13fd02a604e85f901520f1431c8631001a1da4344813719ce26dc2478498826f0b442fc86110cfa33844078221046204dc06843c5813a247405485f90c7218c480982d1078a156e066848f20390f162fc89b70bf23fb480342f59fda19ac006859d0cc2196c32a85c8826f04dc19440a9813a17e40068a4b0c22007417a89970152045426c40a985ea02742fc800d0c22007452589970152156c1e284d709e23c8c4af40a9815202743b48f230c8a1f8a17ac2f50cfe0dd44af4315862a1ccc35547e3965e10cc11a85f90b3a2cbc219865520511aae7678e5d1e961aac7bd464589e2257a30ac67516c9176e47c8466878b03b409080590b49078e447845481530bd404e891d0bf21f8c289859f202e404c0dc83c500660ff42ed87ab0c2a18e416882c50152078c3b389848c2b01f411b8d848bb70bd404e85f9202e0f1448e87e30b3e404c0dc85130c8a03b430a82030bb6178468882331b09191604e85f9202e0f14174891d05ea1f8c2cf90130372185410181250bb638dc114881101ed176e32285db1186246c4718fc11251191645e88d911fe3f0447e43c5801a0f1230acb2f0139178671d8f09028e3e3a2cfcaaf09a90f163a08ecc85eb3c8c04e4223a20e0dfa04ec09d04462fb45d489490a0a3ce2111c97b14d60f1404e85d30446293c6738b73238a226c28e85470c2a167c3428505149a27b45988bab03ce284454b82e513ca2e54854864505e9167e48688e311a224a44a581e7142223b417289e50b3e24c2111c5e10ba629ac4bd8223013a0f146738aad15f642744814aad801a10bc28e88b310e20f9c21786370dde1882535c09d14d6339c3428919923246845ad4817902e2d74282891a94d7174c04e8ce714d62d7484e891a94d7339c2e98685102f144427b89288a0f205c2fd850708c90bd62bf82f493bb23e459449399272427c5ce497b93ba2c34535867313ba25ec4a44a6b93ba02745f649dd813a174c5d1895092bf339c342471b8a2e13f44944223878a088c1ae837d13b9088e1e2809d001a257c5358383070a0cd4167860b1d2e2204556887f03661c4c06886370f1612242b8854109e21c6c1118b731586176c5518ae495872a8c59f471b813a1e342e9871a955b0b3c420495f878a027433f895f14d60e0c1678aad23fa075c31c85fb0c42123c24490df0a8204741ba8b4d17522fcc5e18bd915862d1a5a6c5d3175e2e1c83a8b4c955b0f1430582cf14d60e0c4af809d19ce2ab431c85fb0c42123c2448731170225244bd8bd89703) (ReplayFast.packedGroup 6 0x2d5c5c88e9517ed111603d8107117902c6058811d223a149c1ba8445013a1da22f7c5570bdd1da619d89370a3f44743cd444581620cec88e811d11e50ca658d83ac857f185c3068233156902c688a80b1067644741ba8527126e080c3ca8982816302c408b82bf063f195c26a42bf8676445417c8069057e0e1409c8329045210ca058c117067624dc88a820300d213c429084d301620c7c338851f0f2a111228fcd7d10962c3a222c5570d02145430b87e8863f0cec49b911505f207ec1b28069057e0e1409c8787065208a418f800d161e1da41dd842c863f155c19d82110a2a4182108cce70d0102c6034852109a613c408b833b126e4454100820303f60d9433780b10422194c28f8385063e1e1c3ca8445075e181487c4445871a08cc1d084448a3f19c44158323044a0eb430b85e30c1e1e5428f482ba15e0ea228fc6810a3d1fa63049090842344540fd820101620cec49b82f9040601a41c6866f057e0e1409c87870652089411482110f661e5422247b3a1be28dc21644458aae16f43998ed11cc23e8c2228f7c857f0afc85783268f2b0274445478796ea14fa3b4c51308cd17be28a905a8bbf177c50945e38c1e3e522efc9c11256380c5ab45c98c121ec22dece3f1f26050479b44cb8b7a17242e884ca8b932f1c2a48bae8b7b2f6c2e88bd88a3f1824848851597ce2f4c2a48bb8894b3d3c19ec4490a850a263f482888613178c5be416f88ca119c301816f247d0afe1928225075907664d78bc120d22dfa0e8c7150c6905b620c8411204d04663c38d051e2501a608c833b00d20d944c9830882330cec03481d106ca046490d879500f901a688e816d22c20d9434581d122160744563825500d207642e78009094907664a9841712e9075e5908ae909462c22034c06903a205b419e913b10ee14920b6c1d1149e14a2034c33b00d20b3c49b8d1b0c6d01a60e8833b2216458489d825517762a74305802902da20ac3118b1723fa075c1678937057e09040d381ad0e2e42bc31b80691c261884237848f03b215044ad9079026a421a24fd087211a17bc80c41d186760742181c90511f6128c48041d18b920d940e88515059a03641d74207893e24ec250890a83a3074488a41d99c52382c1a28e3283a30744181836503b247f42898ff503ae0b3c57e89370356090431b8d1b00d205c45518aea83a31724181851f09aa195c25e86610cba31d41b288f505f2045c08f866f1606081c0e8838521a223fa047c25904ba02f406580cf011d147e2e48365060623d40ec85130406147c1b288f5022e158c33785bd181e119c3028dfd153a3fdc5ef8ab515be2aec5668b970bbe011c20b8a87080d16f62b1836502e216f44b380090c2e1da4842907d1da6398c22f8473008e390a2dec38d044a30ac11083af0012185c3b4856f10c63b4c80d90372122384c3d982652225144e92b923e860744542e48303223a14ac0eb8af1059e244c86f8189036e02dc441863709ae188417c85bc860717244398513223a080c004830290e7041c112896689f713ec43941d983b21722289d11d0a55129643986170ed2423a181cc75060613ec4bd430390e6256c2ab908a85c70b8c181449f893e129448744fb8a2613ea4c9c233237e0eba4c5cfdb028a3c924c2c9850b5616bc82849859fae16a47f049439d763ee413390008b930d944a185c9130a075c19d921b061126162e4894302db0cec0b64953a0f6109472445c992860d942e48235237e21fa2e4c33b12a6458412a8bbb12860d943378af1059e080c100824123fa1e3c083831d220e17224a9d11d0a51252e13c90e6900b20145c5491f92a6247c4a54943928619fc12a8529013a260e19d905c92f741ec4bac4191cbd25c601980210245244e05e80cb036d09ce139891292cf0d9416e867d064a0e1416e867d14c1256e582889d1615255e71684051c5d1da658c8b2282e31da40b8416f8c0a05bc233493d95be10145aa492d925a109420b8e34925b38fc20c90448a2b344403e811f061113ee49e851509f624b249ec93d0a062e8231fc5ff039d0fd61fa8be4860718fc1814951a39228124a1c94309e2458412a494386764474294879b126f0d9416e867d040e0e141108a609263180c7b9492b92ba2f9c0cc89c09253127c5a943f587ea2f42493c301060601640df491f90aa250a3cdc6090f3512b650684ac900b255c4dd906917991df640285050ef9246e44d8429116644ca46fc8d70a0a27ca38ccb7917511abe42589e28a97338c46f8a26852317f4044808705220a3a21dc43b0d5e1c642a5490d94fa3fa2129c035058a215c2fe836104a5225633a88e6902f433422a47bb823604543a0450b912a142c48f479b8c2e417a371c7bb06b5162685a87810b123cc2170c66505c10a5e14b879a87130e2437147c981121f22012c36d004905de34b81768de3134c3784711807e1c423c7c2dd0f1d023e62c808e8cbf10948de4613902e2eb2256d045080a413a0ecc33b095a047c57b82c10cbe076430948ff8ac215c23e5cc0f08c9197e64281fb047238e403e8dcf017a197a342cd67163a113a309c1fb0d0a373a259c5fb1b3a184a182c665097e12f425983048b7b437c0db80d90b7a0902217c51d085e1b142b888710da51cb6640823a8b17030c39642ff8b160bfa2e7c2dd0cfa0cc411083250652))) (q (ReplayFast.packedGroup 6 0x38dc4ae40c9825602cc06482550a521aac1e4811701f225c41fe907309a22d8c5c283e315e5045e0648331065e02cc35583c90a52095454081e117be1724123900a819305cc0348331065e02cc398833b231e045c08f8d67068a22bc34280350896097406481e103be07e410e8229044a188431b81710012294a0fcc4bb03f202f403e84ad1649077e5a289af14022e9c5f58247162602441f18eaa81930cc408f80b300d2328454f821d0192077a1b2cbf117d6091c3e8434582e6080c429868a8677312c0b941df96ae2c942508c0a82e704ac03480b3065e2014059832f0c5a0cec07c811f02e607cc0ef83650bbd077e05981730406077a0b9c33b01660cbc07c8069194205cc09b85de83bf077c5fb40c98d3a03242ad88c483bf2d5c59287df180505ce198833b023e02cc197862d01f20b74034834502e60f340ef8364879b2fdc8c786090c2e002454f8fc91da630ac80d907d04ce164c50589df1b0627d21a2cca10d3a047c08b80b3065e18b43a085a2867704ac198832f1502080c0f0911b00d202cc28b833b026e0f341a243c987921c322adc55b0c41145e1988a8104060784059833b05ff0bfc5fb433b81660cc41978a810c5a08040f9806483f70cec0fd442f974e2dfc6578bd6868b2d144d78a01048e430a17fc5170efe21546028b531d2a2e32123c24717e10be634289ef1acd05ce17c82ff10e610bc1a2817301222d4c5a58a8d0be62d3a316c8ab0f7220543ec88470eee21ea27cc4f916fd15f64f48b2d0122265228bc59b1a1a15f45fd442f90e626744d48b8f13450d164f889f513f60c0e6bf8f6285ff2b7456a862d15ad02ce19780b2840f081c18140b38d560bfc19880b305ba0d7c3b68c12863f29d4192430587ce2202168c30509ad02ce1a28507016503261688bfe8167257c19880c909e201a489d831f085e20bc05981f30402289218fc95f013a13f428b857d0f1a02ce064895f09e20c7c06483311502045c4af82dd115a092c278821b066244ec04e8a81231e1fa44178433045a02cc3bc85050f91032604e880f03c2339c34080c91b1a246209bc69d026d22661128840901f328434e82dd0662331c04e834500d204dc673880f0d0104de09b86308e37162c463871a9117027447948838b7a1cca18ac557062907e638d81f906461df60c78f948e373ed429f43458b1a02741988069068a022462c877d0b1616e21a2c71b040207cc2c68345132e271238dc58d00d20cc41a284f105ba2a04609811703be1c6c060858b02720d4426a471b8662163427883450fd22a0228bc71b12710d1617f851683bf086c11d83451902499412781de90ef0274339cce70d05145e2c6867f1232145c3098673139d1f065a087c090e706740cb89a88ebf123c2b8473198da02d4398462d95b218b44ea44cd977225745c884f9099a25723a7c09104d9046608c875f027a1d3a425c51711ed20164ae89c114262b840cb884a8fd3047c51247c18f82090a123caab048e28023e0caa108d90efe1df90d1146d1ec66e388c70a7d1e5e8aa8c088f1f42e41ba43098f2e0c223c6c1e10b310f7e01f83de8b9f02f405f861e85ab0a6c16a451396ee2d9484b8b708793144c1e48b7e8b9334345c48b4f20ea2ec21e6cbe717722d5c6238b9087930f241e68b448a270f2c1e68b2c83af2cec0eb44cd97722e4426689c0899717444ac4365932e36621a2c0cb01760b5219dcd8d10aa2fea17cc955126623c44a389111aea235215fc5d1140d07ee6028d8d17e9076630490628163499c5e1408f89960fd2034c36500d20cec0588afd011e3a5c7f982cf10fe27448e18c690d1e065431b8607222a07840fd878f00561c542b884f1223603c429f82bf03b2255448889211d2a251a0ecc2f903b215fc1a28e9510ee26321a2cb6f1b062cb217cca0b13722e243e08b4e857f02744028d8d0f1907ee058833b06ca023c4e88069059e18dc303868f18d23fcc28e889b068a1b143c582ff113222ac43d8973108d023e8fe8365067602c457e8069222a07cc0478347114a11f44b18385070608cc068816f87e610b2047d11d222a0be410181fb03e607841b2833b01622bf4289808f02de1e3c493802b10e60e141c180d1057e15e42b883a10ffe122c4d085c908890afe1b2833b02de1e3c01580b115fa445417c892710e60e0c1c280d1057e44740f981fb011e144c278893712be284c23386090c2e121c2ba83a10f610afe1b2833b02de1e3c01580690162445417c892710e60e0c1c28afd01a20afc44145c98b92257a15fd115040607ec302833b06ca0be40b7892710e624dc30b82bf0c1a2a7215fd11503c2080c0b7833b06ca02c417c892710e601a449b90cb09e21e3c0158383070a2bf406881fb0a2644741558233074210b424287e9123e257c5098eb111e105be05891150402080c0fd836506760d142e7808b001a0afc54e816f0c090afe15f8152910710a4245857090ef41a459a4873874e0894191484b96ae2e443e089c08fd316f45518b488b93184c28b8855123111162e48a12868b01a44418d98816302c48fe411d80ca149a058d11503f607cc1b28069067644740588623059e21fc4e891a706fa0e141c18c27088a06dc089811d0a4e0dd409c905d001a0274068863708de122424785410a2a40647a58ecf2066017c1a247699812) (q (ReplayFast.packedGroup 6 0x90a2e4cd7b1719167e87e85ff13b9164e2c986090fb618fa1f1c12b0c3a17fc865868714960ff4304861704ba2c945dc8c0314da0f8c80744ef8a9213ba2c2c67d10da08842c28dd910662c0a1e2c70306ea149c386866b0cfa167c43683c50b0a107c46485c88e1b432c3784703a1961bc4379c67d10da377411085850d2a465a378c609066f302453683371805015e02b88308c3b16146ec82211f56123437882bd0c391bc611085851bb23eac246859d0e4a1082362c041151513de1b2870309ee135235ac98f041d0a7e10786d5053d1aae1f0817e80d319f4034464190560c8a2eac12b004a04142c886410baa040c4e045d5929e241c2ea885112a91a2e012812b14f50afe15f8a0e8d0f16d47124641859e08840838641227219e2320c2cf0cda19f430583cd020e1904029833c8d0b0b3c25e89d1075a244c86f862110d5141e167860b0c6e181c53685068ce715b45f3419993f623540cc89688c7b145431e46538d3a0eba31ecbe7138225745dc84ff224d18ee3b7866d067a08ea316c66d05820b341d08de310351856107823a8c1b19843c3455b8976156c10d8323070a1e1a2efc8a50b9a2d6427445cd86d20e1456545c98aae145484545978236312a2c9c8070509162e3308665160516263be82e28ab7312c25d876f022a07e401b424b844219f400e8079049608fc332898e8a0b0ba407685048a3327642ea8a068a2f29dc2e88a6e8a17395c26a41d783ae2f8c4948b2084a7094c01b4507962a3022282c22121b9140602c820e80d301a486e44d1886e0d9c14582930142265c26c817504020eb2266c089010e0a3a0f8c21b03e208ea262c23f153e014426c44c38356449225ec2210cfa0eb43fb826f10c5127e3d082ae8877032c0668620886f0224430405b814207f403c811b00b5107e01882e70436092a208c4d510ca136a01cc4d509b6213c01c4409977e11921e3cd19047d0f0e936802e86d70dac82e41558ca60552198c0ed06990cbe44d851d1b321e642bc83c1234e119a18fc367214636620f4c51d065d055e02c88b1024103fe01280fe80e31ae403840ff863e0cc401280ff02ae02740f48687159e40220f4c09d133228b20abc02501fe02742cb815703d2402408586830cea2c9a0f4ca2b1f4228b20abc96d130e4024264868681ff00940ab809d08220f0c04e8343232a37b4804859703d203e41e38c4b0d0619d44cf886717662e6407f843a82af107c04e87b70812027434186870c7a19d42788c75142a291c0ab90a0881310246f8441f813a402407c89d7082302742cb83cf0c2a1a0a204c683079e19d451a43c39f8e1a0a08fc58d0fea047c88a831f066323844d889490e3210da151c33504421fdc1379288823f027408f82c10545047e08f809d222a0f0c198919512d6235c46f843686630cd428e80af139623ac52a83310a0a3ae21e1c09d05f21a1a08fc09d222a047c160917119ce143c340411f8786047a1e6c2cf22e10f262d68afd1186080208fca451466047c47543c3a32a40244f5810b12d50db6460900d0a150dae4668919232a1312129c02d04a50d9625e84d486bf236c552406785d2019a1a2c05f22250cfe08a86f0867b009464d412980aa04a219dc4090d690cce02a8770860f107c38841138066044c18340af8e26463c0578c4b0fa90cc64bc809114650cbe63a891a863f3d8443b430185ca0d5217fc84d06e10be617c85050a02242217cc519125d0b8e25d878685a319843dd84d885470cd47748672853f046c0c1428583620da4379427f830e0c8a101c137189508061be829e83f709bc944832283ef155c82d904b1c7610444ad41df834e44920b9c2c10c1905c606d829282af291c0ab896e826f16d4342411f9b62144431d8680823b373404c40c980ae09fa059c28506d60c040fb82e2804b0324012835f05be0cc433e80b2804b032419f80248167088486e911b00d303b4125402581920cc408f802504420b7486e867d064a063409c84c30f0d009608f8331019202cc03485570a2a0b7433e822121ba0c94125818d0b1600c400e8033004a03b407a838b103e033c1538f5d023a0b441ba849f026d047e08f80c90cfa0b7419882210166092c01580250999047e03480c90cfa0b741988221064a43740c682a30cde2c0c12583e10cc20074540883924ca047c08340c9866603220b6c16d12ad0326064817306da02cc3458ca103c2077c0b841f9918e0cf20efc5fb10f2044c1b68ca105ba0cc42e681df0ca6092a0b9c1730a0e03220efc225110105ce0b980b3099905ce0b981e10192077c059817083e737fc0e7417382e6328434e80c906620cbc3e041df840616220b9c33101662a040f0820302e32fdc3ca81fa826f26e45e58b8920d22552064c12b0191047e114831f00f9032606480b306da1a2c5278ca103c21da2064c0c906be0cc460982df190a1db2064c12b016619bc0b9869105ba032417c832f00d22012064c173023e195c5af8971023e05cc059832f01f2032436285de823f05cc034833105ba02cc337911b150207840f982030402312c17f8137023e29941e188c8823f0cc488d8a8100d202cc0f0820302e6312c17f8899026e195c08f83230a7e063c3c3411f86622a04101817301660cbc10081f3223601a438d80cb0cae150c21a8787026e18243cb8364822f) (ReplayFast.packedGroup 6 0xe3438c88db0af6090c0f0895d013a166427e405b80de086c1c2911d066a016c17180770486182c02c8a2509e2257c0d9c6170aae14540ec40778a02090a02dc06f07360c7418b821b00ae01dc0d9805b00c906ce10d8335053e090a03bc66d0f6501be19a8241066a0eb402b911d08060874037807706ea149c71d81a5024a06b47b581df01a20ccc040846f230e3ae20d2cf331c760ddc784861901c634fa08cd04f20c23cdc2dc8f5309d62a6203bc05700ee0d9c19a8421039d01de19a806f06a2086c35a824280df0cd41d6911d080642bc0c3813901ea1e1c2ab806f06ea149c82d8e3b1ed63c2439985c5010200f40848d1f08f6144a037c335075a061c09c80f5215e136202bc33500ae0e1408c8221036601bc166807d003a008409c90e9174901be0d98057066a046403781a504420e1488e81f721ba3f0c19a88a50cf20ba403b89e3024238920fbc335191219f420f8139003a083c8b841b380ae0cd408c867d00de06941108385036613a40fb90e90aea123c15441f7866a04640d28c890442015c1c281b3073204e400e8825153d06ce19a8106834b0464110805700de0cd40d983a10cf1046602b837d070a01bc88e8335023232240fb8e39034a0b3c1668233001201f47c98ebd003e00740288c2702723c34754830b1e6d06960fb81a5066a32241be83af108238e400486791fbe08ec81080bf0b9e0d3c1ff906520063734887862912a2481a0fbc1a506fa0e1419a8241059e13a4004846f1fbe08fc0308d19061a400a0d2c33507060e3418d81a51c7208b4114865303ee1fb438841f780123af415b90211e6e3eec02f82d2834b0cd418d856303ee0e34167822500123e4c71f85bd1f7600fc0d241f786fa0cd464488350636086c32981f717fe1c420fbc009048616f436a8dcd11ad046602b806f066a06cc1d0867900ae0e8403781b30362447419a81191c7246fc90d807d00420ff40fb84db04aa21645f090411a8a3fd4286896083ef0df418d83a103620cd42b78099013a0024286883503ee091c28c868b0baa224a04cd0211f763af41348098823301bc02b8385070606cc0688335223a0e8410d811903fa1d7c31b41fd90b20954121824d03fa289208cc05706fa0c6c18e831704360e6c1d0806f036606c41c28383223a0cd4294856f14ce1b44137873b0fc21c4c1019151048612b431b820f105a047402c809d15d20464483426f8012090c83084ad1e6e413c0f084eb15f237b457f405780de015c2bc806f066a06ac151867d04421fdc1378138854701bc0d5805716f6447419a82a3243601f400e813906460d4410e822d09ae034421082550ebe2acc42c42a380de06ac02b83350b5a447415783350b5a2dec21082a3064608e611c8139062b00c400e820e85470cd410d821d01a21d7c318824d90b2095412188d9041d015e037911d00ae093433e82a30ae909de7eb847f1fb9093619a83ad057a0b3c1d483ef0a5216b45bd8009056e0934688822d122a1312126c335207a0af41c6824d047e3f7c13b8f6f0b66400a15bc46f07fe187c827848120c9015e88e85290cda01bc5bd8335035615bc15b80570cfa08842eb87f6856f486c03e801d0e19015e03781ab066a16b488e8057055f0b3c27483a3001211bc15790cb04990abe191823f104a04e2126ce3f106a08948018fbb010600fc4968d1e80af01bc19a85ad068e2dec88e838d074e0d74420805683ef372450940578012408433c824320c238fc41a805708ea01748018dcd0106452a037d11d066a14ac27d806f02c60da40fb838506fa093442c85a70cfa088420f82af066a3f6c15b82c1183a13a47ff846f0f450ade1b483ae855f0cd47ed837d07060e341d0821723661c8c1578e39237e40e2157d01f04720abc1308d150daa366a126c38507060da40b18335071a0b3c43f8807203e03441268e3b1c7246fc817424d88de407c3118db7071a0c547ff837904c217f415b8cb71fce1c848208eb920a64864126437986fa454218ac05d0106452415a41f7866a12f44e8885880df447427d852b066a0e340378e391d7207dc1c1838506fa44ac7c783150b4e19f4110841f1fb60de413082c1093e407a1bcc335071a095c7ff920523661c8c469901f04663edc82e8267013a066218ac52b09f644ac42c82cf06f107de19a84fb0a5612f442c8623059e0c52037d11d09f614ac19a806f10b20b3c0fb83798ca644a20fbc52b09f6437c1ff81f716da04941048f08862b407c1c6903b056a1c7c395837880df0cd433e82210dee107c25e806f1ffe3fbc613406f897a0e1419a82211fb638ec1c687452366463439186b70e1e3e3c0378f090a0a0f84090882100aa0c52387ccdd036e035480f88d31d7112f619a82211fb619f420f86f70b4e0e3481d84bd042e0b0460e870f1ed631bc7ff46c59c7a410c7c88ea70d891c662ab8e370e6638f47c88f6d186e3c2a340c4f122160dd227ec4fd0d0118061b781808b3b0b442ce4005a4c200143bd41d5848a07521e4c60106ce0b041e487b483ff18040ff866b0f6a2bbc93990e08d032964340416d8f9605b233dc7150cf62692388c1d10ae91c36431870386a213622cfc8850b3d164e1b483470256164a2c2c6cf0a7202444038ae3050914e633585848123447408281250b3e284c4e08b570122000c8fc85391366))))) (q (q (q (ReplayFast.packedGroup 6 0x177c45281b1068e173428090c1045a1aac18b831d10b6077488386671a7230b468b849b1991020e10e83350ac6100c1c6808300f608b426188a501a211bc10481579dfa3c3431587af0eae1c9c15a4111820a23c48b488e8810708740418335063608842b1911d071a044404e815707423c3479b8e371f26038c65d4157914a045e1048f0c82230c6c08883a1022d044645281110c6e1884246842c8223041477e8f0d0c56257453b85c91769020e19a85ad0106044404e836a82230cd42d683470442087488e81051e12184c08882cf044a23dc7868ef10ba206b408fc4f9174d044619a8f09223a130c2108efd147e18e43af88f70c523c3a041c4f10b1a0cd41a38221223a04147068083059e1e54786408380ba0cd464985ad16f608742b184030986108477e80d11bfa11bc41a8ef901063de478640c780de135204cd0231fc24194008905080ef015c002851d221601dc03c841080ef001402b851d0865001688e8335000a01dc1ba85270132451c09280f101da04441918385018d046e08e85ee82230cd411681df018f417404e87870bdd026619a8057223a01dc29383751e12001403c80c701320b0416782331f6e417404e811f17ed031e19a911d06ea149c0888db70cfa10e425e841f13c60e1430688c881330cd402b911d00ee149c1ba800500f602640638383070a034408d8637091a10a208dd11d06ea0cd4293811b023b027482e411b866a0dd4293879a8223155c82d87330b8a04245b8899b16ed031e6db806f075a0c8c12781870f0e1f3c2d885ee81330cd402b911d00ee149c1ba8db7000a01e410d905d013a026418b831d063617bc3d383bf085102661ba8335075a065433985470f62145203bc057000a01e419a8099087208844f1806900ed02663368057000a01e488e833500ee026416082cf045a432c03780c706460e1440d811102ae13a4336881b07420e6416785570c5a13540c084270c2e118c248411187420e14119812111de00c41718c270c7a02747b78ebd1f263aa40b3896a818f08cc20183e10b1203b494480cd216613542788427018e14540478210818f3f747dc9063209a1b9c8214099866a015c002911d00f601dc04c90cb06520e0c1c280d10476031c0888ff3101a18dc7a78d15091e0b8c08d809d20c237344fb411b8a0e2fda088c33500ae001488e807b00ee031c08a809904760ca41c283e121d20e0c0688079071a044413081f110ae28941f98201067e121c22581b3013a41848108f3715120d12088c0c701320cd402b8005223a19b4037807706520e1431d867105c6239c0d240c781320cd402b8005223a19b403b8329070a0f84874807902420dfc171867111ce18f204cc33500ae001403d80770cda01e410d821d0452265c063838506fa0c5c18e831b01a2199c2c78369022a00dc1df89ef0132044426882890e2e194a04cd11d066a3fcc43f86370dd20b8c2478099013a145470a8b568223058c88e8335071a185c2488557094a044408cc8770c1104468118ebf02223ef2063c229043601e488e833508420eb485780c706d2077c51284d102ea274421390cb05c620d42ab81b3013a0472063c335075a42bc03c821b132e087488e85b50c1e437c29f80c70592187c0d2809d20c24194810862907e9031e8658335043a447441a86852196100419a861f023101de336807900ca086c02dc06f09b1001602b911d08060cd4002867d0442041c20f82c1059e08fc280820f0496046a002c057223a100c19a838d00b60b0416780c700ee0dd42938e3b023604940b18131070a0e841f08f8f000a3cca098c1770c81046e1ba85271c76432c1c68f09007a046c1d08f8f0bc2067c0b1836d0209046e7ed832320763dac2d98c371ffe3e3c60e8187187501de19a80c700b60b3c160866d00de136408d838507c204c4576807702af156c302407782c60e8488e8335071a155c0fb80768263055c11f411b866a0c8c1f080ed0b9a0cd43c940c780b60b3c160911d066a089406380f902360dd4293905d1f6e0274217811f857e079c28b411ba196031c02d822504360b0402b8835023e0cd42e6811b022a00dc0b784e8823f0b34160911d066a26240988385023d04c616682c113124474167813110ee0cd43ca8f931d52066208fc4e9163a069c24c811e834f155c28a8943142504c62da82cf066a437c30790af0bc642cc2008119834a02740ac8118818f016c11282bd0582447419a838d02620dd42938db720ba3edc784809d020a058c0d685e106ee0e840d38321027240ec7b580f5018e432c8b18ffe835b46b446a4131a196016c19a838d02620e8418d8c4b0e3104c602d82c1106a08941678057223a100c19a813106d205fc0d384e905c611bc0d9809d1c7e400c7dd8f0d0106012468f413180b60b3c88e813118960cd42ab81a5013a3e4c71f90611e1a051c39941a5866a06ca098c2bd066a437c098870280b70cd402d824080df195c2c5405b80de0e141c18057223a0cd41c6831b00b60dd42938e3b1e6606940928163035a00147c741ad88060ccc0d68f6b1d720344040803b08de347a02dc06f063a0c5c10d80570cda016c0ec811b022a0efc21641f7813a220c36241d9866a016c037866d063a086c2da82430a02088c42b40778aae1454753895c80b701bc02d831b063a0c5c88e83351c6e) (q (ReplayFast.packedGroup 6 0x3e0c06b8fcf08e6093405f86bf0d821c9c3ac81b3095e158c95182951fa506ce06b82b682df3e0c10a8e2281bf037c09ac2af1d49037e05f8fdf1faa093422f80df1f9e037406d8e23026a064c7f0816f11f23f6425b86232165064e23b81b282df3f5422f8213049a35646ad819307823f6423884a90ac626aa09acf830eaa1d4c55892190546080a06fc2131faa117c0468d5b1ab202fc7ef824d055618ac0b784271c46037c15f856f217e04d423b8fd91fc223e429e819282df02d43a5816f0b7e18da15fc24d1fbe00bc3158cf48427084c7ee85691f06036406e824084df09341e1876a84273f741378fd7055e3a941098f8301b2388c01d8475049a093c721421380fe018c23a824d0f8e472c1098e2301b60ade15a8fce842701b40ca824d01762ac410942b58c563f7a157c0d701a60902154cab1005d0a8e036824d0176457c1f087a4850b14c47ad426f9fba11d4126826f1d4a034c06b8fcf050a388c02e84750ea20a7e4548f5a850b1ebc7ef426f80fe3f7423a824d017a09bc63d805d0002388c06d8fcf050a3f64203828984c209a41328fa70d763f2a142c05d1c4601ec607426f849a1d44254824f88be3f52126cfdf082e3f52125cfd7081e3f7a11cc1671eb5088e6aa88a704c209947d3821d90323f2a10ac7a5028e4a3477a4213a2be08463d2814707c23bd2101c8751de908066558ca90d3d07fe19a861c83fb3eb430588450c2e05ca0fbc3e7108103de43886ef087a03da089c16105be0d8c659894b022507c619a8c8883bf0ed422e870b1a9602520ecc51714d1075e00f916e83a708543c241cb8e2a021c3c241b38c4a12aa0d6c6fb2316039c0ae81a78a5a155a0d2d05708b63af20ccc02500ad05de3418675160105be0958abe82af17441ea41378052096a058c0b1175104c60148bde823b074c012820e8237196c8c4411783ce3432088c47108b246c2057c4050f3d02668ed8c4304c2115c7a74091a34645fc275847f05ae3d1a041c3ff07fa02fc3f5405b8b6a04844f18b1080af0cd402b805b0106404c29c809910ee024204cc3350bb620fc1e44091866a046a041c08320260cd488e88f3013a149c1ba85390f35020e19a86f32176047203bcbdf0e59016e02b9013066a016c02b861d10ed016e02b9013066a015c335807700de020c88e809100b6158c30e84c51a2208cc05f85cf07fe182404c40918a5209548858125020a3c22041d11d0a5613ec809911d066a18743cd405b866a015c03b911d010607fc12082cf0c3a164c1f1805b0b6a0ff409b86170c12114c7208fe120ca41447d8905880b719ac02d407780ae0cd41108077045a08a4057918110ee044408b88a50792024208bc221223a0cd41ba8527022e182c3cd4117a026045a088d18110ee447419a86cf165e3d240d940af844238e43b28c2b066a1d94865911d10ee404c30b860914da401203bc057223a19ac19a8077015e238c098812502ee044404e88f315fa2a6c1424111866a046c88e86810a4e404c0884131866a238c11086cf023b404c43b8117a23a0cd41e240af80ee015c88e8335015e14a412a8125221624744458111866a088428f40af844221dc1108057066a020c0ff8117066a015c0ff90cb106a447403b8221015e0b3c1128aa10c2e18248028fbd1d7e099c50940af80ae02bc2fc8841039d02be19a808303fe432c41a911d04420f8c05786170889020e88e852b09ee404c0eb40778442015c19a807711c6020c088822110ed044619a81110237404c2c24111a23a0cd41ba852720261e6a041c05700ee088443b8c4b0d9e088488e833501060b3c0d9408384360cd4088407780ae447419a80770a5209547848083066a0472041d11d04aa14a41108335020a24743cd4077844221dc19a805700ee07fc1108083022f3a5c2c94083866a015c03b81ff219620d41108e2507fa086c88e80830223090c102806481070b3c112875d015e185c3048e4120ca3ef48288ebf200a104c13389d880ef447419a852b09f6317408d4057866a015c201911d000a01dc04190cb022204940988e970bb622942e6880710b613a40ee80551092454401880e10a0a1c542458487041e045c304809d1f763f7c82286e7209d045e7f090651f7a41648239005130a0ed402681ca822301dc0028057022201ec0b78383070a03440ab83a1073205fc0b78057000a0cd403b808302220e0c1c2807b01a2055c1d082c12196447408b82ab00f60344036810519263dfc786806f033219f48b18a6d1df1066677a81991e1215dc3098715091626120ccc4271e063c142ca85af17d5055e23783350ac6447420188a5022e041419a838d02ad05be08883350106432c03b800500ae44741c683470b5a05bc1678209122a324c78681a5183a11843ca416f80f20cd42d68323098604e4018861482230cd40418077000a44740b7838503320e841cc84e902221a0442486ab091e122c71b89a112be2572088c057000a01dc041816f070a0664274839907420b0419a90cb223a044408bc09d022d04462378403020a38340d382130221069e09c88251db63bc4040803f1a3d066604188b682df0cd41c6834702de066410481a59dea3c0476d85b31df1066619a90cb078d05be19a85ad0646130c11c408380ee00142b18057066a086c1108083024a14ec0bb81630bb6) (ReplayFast.packedGroup 6 0x3a941198fa71eb61654012806d08be011c6ac8d5b143e3f74077870725063e141ec80170766131c0f78fd70212109c77a828d138503be22f86c70eaa125c25481690aca054206dc47708ea3f8450f8fdc812f005c08481ee80b33f7c0128ea51f9e08ec7ad862b001a117c0228f83000201641f28551096212ac7ec8fe10ac611bc23a821f1fba3f4c28489130542058c3648fca80b3117c02387550ea64a0c90c8497012e058c0b4826104ca3bd47e58125023a131c2c883d8808b00040228e2300b23c940a1813b1fb63bd405c8fd71faa0ecc20284731fbe3d6c07380ef1d4a059c22f8131092e024c35980db0ad21b340be8fcf0eb20f92077c0591e4a04ec77a80451c46014400081431fb63f5405c8fd7076610147ad80e7010211cc02f8019016e036e02c8f2502763bd40228e230002050c7ed8fd501723f5c1d98f5b01ce02047ef805f04663e9c0268f850e6e45fc35087f1053a071c0e4867709ce191a00ccfdf0002115c056826100d208cc69580191f4e3f2c1e783d1038a07b200cc2331a563e9c7e5804d0b2a071400c40b7810201a605b8fde80b3011471180011eb6016477a816501ca05247ed8fd500d200ac00e807d0806109c7ef8fd7076602c47eb806308e600040c7809d01a61c543ee8fd319963f2a069cfd71fc2261466b86250e7102c60008069003a01f42138fd700c611cc7ef840301ea3f547ad8ef502ca02040ca8fdd0ad204c475280b1016f3f3c315809881633f7c0128fd51dea08cc7d38595016207ac26c9181118102c62dd82331e9e46042ba8bd880d33f547ad8ef502ca02040ca8d591ab64a247ee80690806109c7ef8fd704ee15a4006806302623a94027806f1ef23f3c1198fa70d4614fc2ca8575016101a69448fdd1dea00047ea804b1eb6059471c807d1d4a00840ef8fd9251235646ad8139019a01bc7ae405981da01147118025228e03e409684a7122a1354278814e808b065403681471dea05bc7ee804500b201a47ad88f91faa3f64298881c80b30114036819502de051c77a87a501da3f5c7ad80b700b2016c2638fd508160ecc012812100aa3a940b3809388be1e7202dc02502490166012818d134e058c0668f5b1fba03b403681951faa102c02089150a7e016429d81dd1d4a460c23681df089a3f6202ccfd7076601040b1818d1fa603340658f5b04ee3f7402e8195098e0164752818101a6077c3ce836f00b63f6422b8ad280b3131c0b1818d1fa6032c7eb805d00da024c02d80590082063406680db0d7201ca06dc0351fa60654382892308ae11346978fd91f9e0eb497540939fae010404940b780da0654108409386f61b5a022c06d032a05bc7ee81471dea1e946ac8d5b0cca196433180b71d4a00ec18c82e505ce3f4c7ea80ef008a3f5c13b84b51eb6059c7e9803b1fba017406d809300b7016c7e5409380fe095c130927b012501160768d591ab604e40608f5b02ce077c7ec83bb11f2208c2e38fa722ea01147e540ef88323f5206fc025024d036e7ea80d3876647b41f540bf8d8200ba05bc06d032a05bc0a38ef50f4a01740778f5b010206347e980cb00aa021c7ee80ed05ca0b9c16e89e302420ec40b187b100b23f2c1a4805b152614c47ec83bb1fae09dc2058d4680b70d2404085eb02bd016680a8256800302dc06d8659017e3e0c0008ea501a6388c06f816300b2051c77a82dd00aa016a02cc0011d4a034c711805d00b23f7423a824d25820a7c35b40df8002037c752400180b23f7405f8f830ad211d4126807f049e12a43a98751243204d404a800118f504d60d980bf817602f405f84931d4a01fc06c8e23007601647ee8475049a347a098c45f1ece125a077c7a501e604e206fc0591fba11d406d80d301ae03547118fcf1f06017406f83191fa60e3c165829f0df1037e02c8fdd01aa3e0c2b480d30f4a068437e8ab101bd016606d824d00b23e0c7ea814d1c4603bc84980410d6e1ae435e84e324321bfc7ad8135092e067c0d08ea50ac6035c8728fcf0a5a0e3c0ae8fd301ce04c209ac13500b206ce11c8f82829b01647c180d31d4a08e47ea80d31d4a036c24b86c309c6053418c8b3d1e4a20dc7ad414d81b619640fd413186323c92077c05901b6198c32c80bb1ab2356c3e787a480b33f5405b80bf017a27f47e780bb09263a9406c8e2301b61964332824d1ab2356c22f8f5b02622fe46aa816904c209a477a8fa701de0164411833d076216447654131817602f405f84931d4a036471180b713fa3f3c06d86630cb235646ad87cf1e4a262c09e856f1dea0534130826904ca3e9c7e581311841053622f826e81bf388c12692c081b704d412780b7017e084c05e814d1f0627f47e780db1c46093406f82891aa9037e06d8e2301be3f6c4c5814b1dea02ec1f0414d81b6388c01d80df1fb609342b583e9029a1af437f829481b7034c06c8ea51f0608e40698ea51faa117c06f8fdb01b23e0c2b580db1f9e093424b86cd0eb20ad425840df81be3f5c0d98ea5042a036c06c8fcf1f063f5422f80471fbe18ac05787532432080a10ac1b31d4a037c7eb8473042602fc05e80b71c4608547c189fd1f9e0afc0d9824f1d4908567528e23049a06540b7915f042a1ada14ad1d11eb5085603f847300c64762101c239012906ce109824d01a60354711816f2582084c06f8fd701aa))) (q (ReplayFast.packedGroup 6 0x37a099cf5b0092158c007841d22be1af437f91d1215e3e0a04acf5b008e058c007845f012a110c363410182663d6a069c48f01a101267ea80d31fb604042018049001e04d47ee856508ea05347c181571e4a037c71190930ace1b040b1875902ce46c20abc4750aca003c7ad80e71142204c37681630eb2059c254414d826a3f740698fdb029a3c9426f8565001e24920a6c0490002061c06f814c826b034c7ed8049000204d47c1818b02ae44ac0de868d0d01055e00081351f06062c0a6ce23029a06da09ac0d30202012409a8f250866037e076805101bd04d60698fdb0092003c012812502c61cbc0d68f5a81a704042018049001e00040ab8f831faa04d471180b91fae3f7c01283b3001a04948a3816301da3c940af8fdd0a4e19fc0698715072105be00781a102621c047528759003212a20afc569012245ca09ac13502bd059e000845708be1b647524135801e3f5484986c10eb21af437f86b709c6468c0368f830202100c0b18f5b010206842b48fdd251a3c940999167026a12dc84b415f8092016a0abcfd50202100c024800102be388c05c8fd71fbe00941d98473024a058c0ba8ea5008e117c24b80ef029e1b1c14e928302ad057e007800121261adc8d1814d036e061c7928c331eb50536007816302ea2fe47524135801e388c02e90930d6e1af437f81a1093a4762080c135009204047ed413580921492033c8cb08cd01260248c7500890126263800f000235646ad84d31faa0124290806708ae04d471180b91fae3f7c0a6814f053a26140a48ff502be08ec140862e82bf000426384d31faa01240338457026a388c05c8fdf1fae053c14e800f0a4205340a485fb1471053e1d9874323ce1c143aa8f851f4e08cc7e7862b015d05260a491b5128d05362ff82f521762d020a4c5d3099504d6056800f1ab2356c02090930d721b04382875912460f4c1ec8fd707620ed47ec8fdf011623e40c985951fc23e9c14685bf1045012609a8457009104d67ea80ad098e003c00090891c46010484986b90e0a248c1e98fd7076a04b66078fd8815b000420284191fae02e4711406780ce003c49740678092019c0078521122201a604e8fde80cf3f540338fd708e6018c2908403001e000422f84591d4a021c37480550db202b47c18163022a3d6c040812d1c4601a47ef820b04663e9c2ca809d128d04b600790930d6e1af427186ff034215a47ee928d1e4a139c29a916680cf14847ea8fdf00ce11648378fd880cf003c04e891080933f54263800f000201247eb80b9181e388c7ec84190082424c22c83b500cd01267ea84050091019e76186b88093003c0008d5b11f614ac103845f1d4a015436c88030159011600785570e663f7200bc0c9047d003e0008049008a3e0c00b800f0369005e0228f83031209fa007c00f0092005c0228f83000235646ad81ab026a388c03391a710623bd400e813d02723c92033cd5b1ab200040228f83002e012400781ab071a019c7eb847300c60a1c7b98fa704fa0a0c096413583d624c48fc400f8092019c7eb8063002e01147c18001036e06e40c5838d1eb63f74040800f23f223bc13091131f9d003e0338fd7008a3e0c0008049036e061c792818b1fba13ac7ad80810312437c0dc891308e6018c00b8d5b1c46102c09e8ef50dd2469c195845705923f3c3e98fe12396187c8f3800e825b3f3c8a98fca8093005c0228f831eb605d477a80491c4600f4033840b010234cc7eb4049825a005c71c8403009e01147c181751dea3d6c072816300ce3f5c0318d591ab604d465f83a104660b0415e8cd11fa63e9c884804904b63f543568fca826b3f5c2398063016f02dc7ad412d808a3e0c00b8e3908063d6c0bc80671fae11cc03180011ab2356c7ea8fdf0d3e0ecc04e80d3016e0a0c31782d480cf005c0228f831ab2356c0338e39084e00947ed83331dea04fc7928187025a05e409a914d027201bc019857109161a7c36988010a8504d600b80451f06356c0338e39084e00941998ef51fb604fc792812d09b606c43c7412d804a021c02b90c880cf005c0228f8300ce3bd409a8c0f025904d600b80451f06019c77a91a700aa05d43748001026a061c7c581bf063e06da09ac017008a3e0c0338ef502ea388c7ea80410002262c3708fdd1fbe3d6c04087d6825b469c4be86e880cf388c7ea8419008a3e0c09e8f2510c600cc7ad8fdf00ce092447c85e51fba3f647f0853108b210fc1c0819280cf01147c18e23027a3c940c38fd510c604b400b808700020fdc0338891048104b67ad8d591ab601bc20c8c0f0d963f642458fdd0a8a14c45824017802e3f5208ec29b091210f2077c34b0129005e00b80bf882e3f7a00bcea508be011c00b80ef017e04740458fd908ce0ed41e98025098e00ac00d87e5024e042477a411d8556388c02e845f008a3e0c06d8c4f0d722ac490c876b0f7e3cd413540bf802e388c752873f017d03be00b8e231f9e3a94154845f0d8e1d543b588a70aa209841328fa7043a3f8204bc2a104b1005e752801700a601447d38ef51fbe165422f804701de1c1c9418f85012e0f62077c6c7092e05a47ad405990c63c9200bc00100fa3a9422f80471fbe01641198fa70b2a005c7f0862503261d548f392830ec21e0c1ec85e91fae14442138fda802f01147c18fdf001a000403e805901b6) (q (ReplayFast.packedGroup 6 0x6c42ac408180163e0c0c580010fba3f2c0248ef501c6003c44389db06861e247e940179fae00647ec83b708f23c94034801707e101fe0058f83031600040dd856f081a3f6a03acf25001e0402034c0491dea003c3a390d51789010e00c8fd908b23f52005c0691d4a010c005805d00e9002e005856900323f6423d808500923bd40078091187d010e005856900323f6423d80491dea003c20180431fae3f5402583b508b202b42548e230eaa109c94190f51fb5010e2018fd500323f641db800b0ad211ec0078459015a12a471187550086479c43440759c72388a021c00b0a8e012426e84eb00fe3f6a00bc9851fbd002e00c8fd908e23f5400b8fdb012a01d400b8fdb00323f640248ef500163f54264804280eb005c7ed80491dea024400c8fd9010a476437c800f0e5d010e22c80191fb20ed40248ef50096003c1e9873d00ea0244087401780863f7400b824a80873f7400c8fd9002e3f5c23c8fd500860204031808524f1010e7ea804300323f6400b8fd708f2012477a800f0ac6116405684a91c461d4c90c88750171020600c8fd900b32aa40d3843e8087005c7ea84031fae3f7c2168f5b001a00647ec845900923bd402583b708f2018c042800f000203940b280151d4a01641f2819300863f3c7f08fa705361c543e18fd30e6e332c3508fcb038209d412c405982ca039422c804b076e018c04287550ea6479c36f92830d52462c547829d021a0f5416d858112ca0572021c0191fb20f941198fce802f00647ec808500923bd40078fd5009611c400b8427228a388a00bc0490916436c1de804309b2005a021c0b51b8614aa00cc0491dea00647c1805900863a9202cc0591fae00647c1805b00923bd46078403084e3d6c71187730a5a43ca02cc0191f06016422b80491dea3f540078f5b010203940b2840508e60ecc031804b23b2472c62191770db61cdc8f3810d07aa03c414e405980323e0c0248ef5001e01642438fdd010615a406d409182ca3d6a02cc0191f06016c0248ef500b202447eb90b1181e14b42138f5b0ee6388a048c0190092024471181eb0b763d3a048cfd50122151c00c8f8300923bd421a800f21261adc8bf84e30fe23d6c0728165212a0572048c0191f06003c0008fdd0ad2020c0d081630156008422740839faa016c00786fd1562424c71180830fde3f5a041c6f900b2003c7ea86fd1562424c7118fdd00323e0c02d8049012201fe0588f2480b33f542018405181e3f5a00ccfd50116003c00080191c46013c02c8fd7090a23e47ef807f1a823c9203fc0c7087901660078fd50032388c8498ab100ba3d6c04084732395013e0248ef501c2038c02c401980fe3a947ea805b0002013c03e8403084e3f5c7ef8063076611cc00c814f01660fb44c28083234602dc045800f0002047450f8f251e8e3f72041c3b300923bd402587370ea20f542e880ae8033016c000807f1d4a013c03e84271fae11cc7ea83b300c6100c0248ef51eb60204072801880b73f5402484db00b501fe0248ef51eb605a400a406980923bd4021c16b002b3f5405f8fd5092e1b1c36f800f17f2388c0248ef50086020c7ed8015098e02cc08680691fae109c00b852480d3125c363928323ce1b0c22f807f00c601a41d9829d07aa1a84078c1e510a902ce0248ef5012703947ad4015892e1b1c36f8043012600540874083892e1b1c36f84c90e3a0054049406988e6117c20280ee802f158c0248ef5001e3f5403480830166388c84986bd0dfe005c23a8fdd0ade3e0c06dcf5b02ca068200bcfdf001e388c84986c10eb2158c20c91b10f5e115c22f8fcf002e3a92059c0cd00021fca041c0691faa158c059856f1fba11d406d8e23084e14a46e1808281b7003c84980ad0d823f643ac8763236102ce0348fd50ac6003c0008f830166388c0568fd90116121447c80d1018f0a5c12040b38092109c60780c71e4a02cc24580b0818f3f547ec845908e202142b180491dea003c02f854d1d4a23940b18c3e817338e475240b3884e1b2a056d09323aa0442034cfd500b73f6c0248ef50992003c85c80691241012602480ad00b63c94857857880b7016c05680f109aa031a02dcfd5015a3f6c02d809588363f7a02dc0951eb6016c05981311c4502ce7c18fd5015a3f6c04a80490ac6003c000812d0d7a1bfc8e88ea5010e01544c4812302420d9417080b280b73f540568095000235646ad805b1fba062c0b381311c46036c05c8ea508ee262436c8fe105760a1c3ee87750a1604a2098c051004a048202dcf5b015a3f6c04a80490ac6003c26f88a10dda1d6c28d84c700b504b602083e881b7003c0568fdb0846457c36087590d7a1bfc35c92190092158c254847708e23f847ec808b04463d6c7e791d101b63e0a056cfd5026204cc0008049012a02b471180b908e204b2099c001009202540568e231fae11cc05c8fd48263012428e80c7812a016a05cc0950092158c0078167212647548d840ada112147402d40958092158c007800102c60254752805502ea3e0c7ad80811faa068437e8ab12126388c0988fdb017202b40638fd71e4a018c1d9847301ce05ba098c049012a3a940ba8642812b3f540b180490ac6000404a8fdb026602e48448fd7080611cc098413382c6003c5fc8e22818f422428e80de812b35646ad84f1012a3c940998e23018e) (ReplayFast.packedGroup 6 0x41bc214414f9c4e10f20a6c12b02930314601413f818a04ac56240c981921692090c5ff08d9030e0908f588133030c04c413b818643ea09cc0c3067504d60618c7a8267030c3e3413181861f4a096c0c31a3d04a606188288247030c621412181861a9208ec0c32561044e06191da8223030c159410f8186452a024c3d7110a01644268049102214aa086c11117a6043c582810d1f522dc2088c09d1bce1a0a087c12b17a6163449a850317310436086802514b9043649a8d7b1731041e23a847721050406080826704d235da080cd3104ca34d207fc7490cda208a07bc34d024903d63a482fd18c103ce04e8104803b03e400e40e384da116c2fa40c3818a04ac45c4077866a2292034cc8f0c5232b200dc0570036217a029c06900ee404c30583cd00a619f4061407780d20b3c0834069859e18e431b869500d2015a016cc2b00ed00ae016802b01c503c601b82ed2321039671c817100f9038e01b8c070241036e56e8be31ffa26f2069cc93192a1a7a066c18b01a503162c680c50fe9031e01280b2818b143c0f482f88187083c19a841e81833cf472681411f35024677d8810811f002407c80bf004a005c0848091013a023c061813f01821e6460185d1174e312c0628bd6818302fc07c8025002e0424047809d018604fc0488bb501822f8c6258f63179d030e00480910186031c3cc8bd6818f2e9c05f84ff189603167b18bc08187024460185d1001202fc6018bb50cee1e645da8be30186312c5e740c389fe152484b910d0a6613ba047c0bf004a005c0848091107a040c07c813b028e027406180090f32031426d8009180600340638079084e0194625821b0aae023c7a085af1e51031e6258557011e385a062c0091806065426d817f0d2e031426c8c4b0cae198433284bf0f9e4a2404780cb019a38f430f8a3706260ce2062c00d00f2109c0328c4b0062086c9448139011e032c0668ea0818726d44d740c180121e6404840bf829225344a085dd180502e66f5859a816f0424674407580ea078a05ac02b022502ce5288a76816300d40fc40ad825602b2057c03f0f9a3c82056cb25013a05da055c3350b5902a652488950256297a052c1e716d5027e04f809d13322a5204fc12b154d024e04e80170122024c601409591aa272408489e8812704240a44091813a2e0a045c09d180502165f78ffc8107040c4d4408188ae03fa03fc5f90b3901d6027881680df148c3464021804202744cc88dc80b3404c03785f9155e24743358f650d2201d41728a2f00de01642fc85750aa626da037c06f00b215d203ac02505fd01be2fc863118d202a4247829b0c423384112823100de030433d406f80de03142b0406f967a269202cc5f90c7201bc1188233058611ac139884d059e009403a80dd123a0dc402c85f90c720b3c43840758bf201d431c856f00de36746e38231001a022c043906120ae3dbc0d28531107501d603785f90ae21eb431c8089010e00341188225046638fc82e8ebd20060004211800e80e3161c2d1406f93ce31a480980dd19c210ec1dc4069818603143104059870e26b2027c88d009e1a442fd8059088e01a434f806f08aa022c32c835b032207da037c5fb009e1a4402c845500d21a7c223808b071207da034c69b0ca2439a02cc66f1d3d013e2fd888d088e022402c804f0aaa0c12027c04f111a17ec02c8a17088e26dc0ed804f1856157c0c8818f233d0166348853f08aa193c74f404f8bf60d84027805911a20b1403482930516027c3ee863480d301642fd83610d221a7c23582fb009e01a413c846880d30b143288361052217ec1478353013e074202dcae117ce066c4e04059809e0d842fd8691088e1a7c1b086511ad6395487389cd013e3fd2027c04f20fe371c2a284c118320294129404f804a1152024c52f0f020b42022c1050c89010e71c8180804304ac474401d86de30ba00cc0350042083a00bca3b03b1005629383751bed003e43e802e801702f414d91ba80033f5400e840300923bd400b8e23007a003c03880491dea002c7ed84c9001e005c71180191fb20ed400e803d08063f7c1838fa700021c1436e83d308ae117475290bd02c6024c38e400b80923bd400b8e23007a00540058f8300323f64042800f1fbe3f5484986b70e9a10fc2968c250fae3f7200ec0191fb23f5400b8e23001e106484980ad0d6e1ae42b1874d00b210fc44e8fdc802f016c00a8019001e109c71c8fd51546119c05f88fa802b005c0058f83002a01240008d5b10c600ac07a80f3033203da00bc00b1f0600540c380191fb2012477a800f02c6005c711803d003a218c02780f51eb6010c2b78fdd081614c47e6401d9fb601246ac8d5b003a01bc85c890280871e1c022401d8862005e0058f83002a061c00c8049000235646ad813900de33547ad802b003a01f402b914d0d1e150c214800b1f0600647ec800f0ade3f747ef8531013a24ca00acfd700163e0c0008d5b1e4a005c27584e11fba3f6c0c5856f0dc206f40b18015010e066200ac0151d49005e02180191fb23f5c03a86e51552210c00b82851fb9005e7eb80191fb20edc23c8f25008601a41f880750dca2aa4421852d0dd617b48c585a7151e002c7c180010316005c3ee8fcb010201fc3c58fd314fe3d6a040c00b1f06062c00087dd1f96012477a80e302c63d6c4ed80811fa6)))) (q (q (ReplayFast.packedGroup 6 0x2cc02380eb0cd61924325866d0c9e098400c831501c2003404e8b8d01fe257449f8bdd0022327407785e70e6a085a077c5a70b56179465640e18cd619bc1308315003219a405981e10c921a6c325866d0d32193c070919516fa225c07f894502120802070c6690cde02cc3358bf501c2003c01e8f1a81c319ac3348ca717e9030e00580170481011e07b8c11018630d400b8c2300c203ac336866f0a7604940b18047188a03ec626847701de115c22c845f187a303489681dd0a5a305c07088a281f7030c336866901f6212c62040fb81d6005c6118061007e30d406180f7182219b43378125008e31140b18c2d001619ac334823d0a4e03d42b1856f04c2180404d8c1b0346072c61840ef985a03dc60880c3007e005c61180eb0cd619b439484ab04c21d5407a91b31e42307a023c16308ea04cc60d8175181a117c02380ee81ef030c062893e818703dc01f402183860184336866f01f628ac01080fd018503ee3348093021203ec09d40f78c563122079c7dd051503ae32f8c350cbe105c62440dd82ea0492045c01701150356336866f024900fe0058c29007e19a4049c0c512b900fe01f86b924321adc02e800b0d36363c0498c8f0296051c09e8d9f1a26331406e80d5026a3684370856f066a2cda06ec00b191e1a6c334866d0cde060c0798da48127002c336866f024a058c0498c67092e3652049c66d0cde049400581dd02ea03b46898141198900fe0058c4f1b29005e00580dd0442194434d80eb01ee00fc1308017106a0c3c1aa401784c2035c08080170cd619a4336866f017e023c64391a700aa049c68380ed028232e200bc09d0cde19ac33480170cda079c5fa862b0626024c09680be8203002c6d28d4d04c6362201fc0f7066a03dc075800b01ba0884335869b0cd219b434c866f028a0c3c1898129013a040404980bf052604b4315803f15ba321c69e838f0f5605d4683412d801619b46478cc50f5605d40a08d12807f00fc212862b1d8904a6005805d1b4a353401f81291c021ac40b58def080611c4096414581d6002c110869b0d320a2c0808145080605aa0a2c00b04421a6c34c80eb051604046d280dd1a9a00fc76286290c2e3802080c66b0cd2027444440f781d6002c12140eb8442089c6dd8669013a063206ec0dd044e30b206ecc49013a19a4335800b185218ac06e8bf481cf02745fa40dd983e165461a40d7801604046338c5b04c6318a067c6690cda149a045c00b047902261ca84ce810f32742d78c8a81030314693814712b9003e3de80728017002c056800f0102105c2128c348103002c00780ad046e00c620b8dac801f002c05686690cda376c20a85291bed002e007800b001a36ea007c00b011200340438403045608dc6b78c491b12003c63e40139422027a005c4030cd219b4337800b002608ac11882370102033c018812501e6321c64580af182100c60098237045600c4611800b18360204067864d0c92194434d86690cda19bc8bc81810a76037406b8c150286310429385750116171c38a832c811719a4124808b187100c60b1800b002608c411584030d3619b433780f71a0e342c8bc80dd196a33941a681810062039a045c5af0115039e073803f01d61adc271815b068632446878275183903de005869b02fe002c0098081028208c4115840301ba32e401f80eb0d6e138c65e81630c92194434d866d0cde0d340c08cb1006203840ad8343065a324414c8cc104ea095a06ec69b0cda19bc19840cf8d3619b434c866f1a4e3124067814719be03dc1004081846e08c4334866f080619ac34d866d0d32257406e816f1a4e312400a92c10ac61b043ac814502c6049404082010af22304278900d0961051600a85631e29004e00586691b7605140098c2d1a2e1a6c33686990cde05e40a380d301ef03b407b41458cd236ec3268649045a00040a28daf0b5e172c04541458cd219b421388fd1b6d03763348013813a2572005c64d0c9203740058dbb0026053c0a285a707ee36bc2e58791044a08b42448d39185a0f7c6d9414581ba002c33480131b7602740a7846f12ba100c6018171000208941168d39185a051416781bd0ac607348ea817c828b19ac34d864b0cd219b434c866f011e20f406982b9215e04946358cf11992058c01781450d6e138c6a9916682e316bc2d58daf091a36fa0a7c0d1238e062a009c6490ca206240c38326801708ac1d2800b01ba192432887a91f0e053c0c4832c801708ac0c7864d0c9206a4009800b0b960fdc37a40138cd20314601822b031e06a42b1895d046e08c42018013033e064c61185af0b5605c462683e72165067e69685af0b56350c0cf8d508327073435b86c1231a1d640c9419f85361234310419382fa11bc23b83e721663c846b9417d8cd2300c335866f095e188c2e88017107a35ec5d34013880605bc624817d007e188c1f3846f0025063e1d280dd0c921944651889f06590056334866d002905e60bc8cc8819f050411b8c488017193432480cf0015063630b86091b7d062e324865105320c920bec6690c2e18247004179985a050468b417785d60bda0b8cc39091a31320b7cd4d046236ea0b5cc49237a02b20b4d0b5040a07d458f85c282cf28440f085f31ec2300a0b2ce850f6a0754601415f813e26a404191231779020e04180a882bb2aac0f38a1a82af) (q (ReplayFast.packedGroup 6 0x17ec34e84d90cae19843328bf7001e181c89a8608801f302458a824521ce29b2006d0490c2e01441f08025045e10e4015883313c61f8c8cf8725054e0e2c244802900cd002e2ec80ac80130f2c0f480ac800f12840564003865e147401c40018012000c278869b0cd219b43378001024a233c214800707ee005447e86f506e9001e00184f1001219b400084290cde14ec33485b706e9000600380090002002c334866d0d3218d4001884b00d246a427883750ae222cc03d866b0852122c0688015011e38043148da48013003400080070c9a192400b801f045e171a001c00100161a6431980030002001c335864d0c9219a43368009001e37dc06f8db7194a08bc2e3808e801f001c0088235001d00460008007084e1e44335869b0cd219b434c8dbb011e037c069400f800e109c20180010022003c70040118002001c2138791001619ac334866d011e08bc06f808900d2321c2a78c98801f001c6f28ddb1a9a08bc3738d6e801319a433685290002001c335864d0c9219a400440038002001c335864d0c9219a40018011001e00266fb80090b8e08bc6db4015800219343249080802300040018df90016367c6fb86270806336c02f80071bae11dc098845f013231e2001c0030002002c34c80150c661e4400b8403019e158c2b78031005e004400586691b2e02742d48c02802300bc00380211992334c117801119790086334866b011e02740108c030b523742018c0010016380466f8da51bca017c45f84730eb20472017c001000e36fc6f48473045e13b46b9402180be189c003869b0cda19bc09c8c9d08ee02640c08124802f00043c8800b0d3218cc3358669015a00246f284051bb5005600386690cda109c29440038006005400b8a66803f02b4000800b0d3218d433586690cda00246368e011b4a376c23286290611005e000800b000e100c2138dd11bca365c6f48cd3020e189c02f812308be026463940158006000400586990c6a193c6fc8d9f19b615c46fa8de10906017c31483f50a8a303c201812308ae055a001c00307b600043c88007045e02240a64003800236fc6dd81391b5900060038001046a007c003801500161a6431c84270002000c062866b0c9a1924334866d0cde23b40478da51a9a005c04a81010d6209a42328f4f18f9005e00f8007002a002c34c8639000619ac33480010c9a192421388ed011e08bc6b78de51bb60ecc02580c51a9a19b4337810508061a6c1458ef70d62008422c8dee802b000c00f80c5000e002c335869b0cd219b434c866f002a005c6a68ddb0992290c5bf81e706ea27a403d8571116603ca00bcdf7002b000c0628015005e002c34c86390cd219b42648017171a18ac69a402f80161a6431c80c51b2a18ac49f40178cd619a433684c90b2a2dfa00ac00b0d3218e433586691b3e005c6a44003818a002c33586690d32000c00a8d9f1a9237dc31c80179bae18ac2ca8bf4802b000c000802f000e19b400f80df045e109c00a8ddb1a9a35bc66f8d011bca01340e183b308e6209a00ac66d0cd2149c0008003000e007c017866f0cda037c0928017002a15d2017c007000208bc00f80c50c9a192434d86690d320804652842711da021c601400389e2007c003800b0d3619a433686990cde00bc1498003024a060403d8375030a06a406b87dd0ae1000e34c800b0d3600bc14986690cda000c0c2402f8cd203144ae866b0cda00bc018803b190e165408f403b800e13c4334866d0cde049419980df002a15cc1ba4031800e13c434d866d0d3219bc100833301be349c0a18cde805f001c278866d0cde326419980df1a3a050c66740038016321c64782690005007e00f80c50002001c34d86690cda19bc11a8e390086041406a802e803f0314000800700161a6c334866d0d3219bc06c8235243601f471c801f052600bc04a809701ad00be34c800b0d360a4c33586690402321c6478c99000616541348a00802f001c0ca806d001619ac32686490cd21a64213863911da023c0a880be802b000400386490ca2074c22840018cd219b400085271b6e19a4336837480030004006c0ad006236ea000cdbb0016363c0078563000e19ac334862b001a109c6d78dad002200041148d390b2a039a006c00d000e192432885790ae2036438a80cd054a0c92003c007001f002c5314007800e011c01f800f002a19a43158080802b003c0038047007e005c045869b0cda1a64337862b1a4e08046b78cfb01da4abc66f400f800e011c07580ad007e005c005864d0c921a6c33686990cde18ac01785a70b8e172c1fb8015047a35bc0078201024a233c0d7821f0075003e01e800e805f00fc00386290c56011c07580170d3619b434c866f1ade380402086b7005e01cc63e803d01ba0802020c05d008204d46fd4041a31a123c3a2861b1b1100ee32486510cda19bc67d80ed2059001e0058017048200fc00b80eb008e001c020803a815f031456e4041815e0314334866f016624fc17b403b9a1600ec03986b70d7e468c39392a31aba19a433780b3062232f40a083f9025e03a4179403b80823582003c00b002e08f406180170cd619b40038d6f0076098407a809d127e322a01dc017000e35bc02380eb0cda19bc04e893f191604940b1817518be00ec679802e800f011c075803f01c20ac4003872281c300fc06186690cde) (ReplayFast.packedGroup 6 0x3ea022c0f50132473c8b4805e80030b040128043012601bc07e80ad01fe011403380012196015a033c04301a501168c0846d15c6495a000c0ff0086024c03780fd015a0114000855d2196019a022c2c10192010c012885b014e0112000c0fd01fe01bc0648043059e009405682ab01ea012c30b811901ee000407182f704ce011207fc043004a024c03780fd015a052416780f50bfe012c08c8583219600fc8b4806100ce17c405b40578106015c2ae8064815b0524167802501ea168400580b322d202b207ec043059e185c08c833520c903de32d8f431b8102b6865806280df010c16082cf004a052401f80c3008243c403d404380de0d0405681b106d211f402182c3033102b6037915d0682009407a81251e1a02b478140f581ee03d4012820881eb03e407a40fb80960104758807481ef03e48ae809301ea009407940f583622a12079c03f0206016a062c0c500e903be036854900e502b620b80ac81db14fc08640eb8a820432074c5430219039e225810c81cb112408640e18aa6043206fc55502190376260810c81b71a4408640b1a23a02c2024c12b0091014e012805281b305b405640d7910a052206ac9910125034e012803e81a30f2c05640cf8122079c4f040cd833a024a065c4b9215201e2062d06d012502160cd8084818703145fb4015818a0052008c0c500210306062815c817f03140b340b1818a0592053c0c50af9011606280448147031419b409f818a3d7a04ec0c514d9026606287f8812f031445d4095818a22d2048c0c51461023e06289a8811703144de4089818a2872043c0c51485020e06289e881030314507407f818a27ea03ec0c515c101ee0628c0a80f303145ab4075818a2af2039c0c5177101b60628be680d303145c84067818a2a32032c0c513a5018e0628ab880c30314548405f818a205202ec0c51301016e06289c080af03144e44051818a25da027c0c5133901360628994809703146044027818a009c59c8bf6808f41c40684041818a284a01fc0c514f500f683f810c807712ec0864037806e0e4a01ccf95021900de1b98300806300dc34a836905820a2c93982930142245c344803101ca07f40f8823b0dd219741cf815307ba055a018c0370d2a0da4160828b24e6245c130838d15b60b0c560806100620eac91482c7021d00c6348838d073e054c01884e4806f1a541b48037046608a42668235075e0e9c40381730882087a01bc2c30d220da41c6803702a643cc1608039127a02b201cc4351412018c348826115b600e4272846f091204443148c0080731a443498003014e37547df8749030500de348869504c20e341cf9165073a089c188809b014e2b6c10c922903962f2401b86231666044423d8b96806f08641c68725006311bc087402f8d261f9a016c767085602b2015c12b018a2b2200ec01d22d1000600090aa80430004404401f8002271a00cc00104f5005e000869e802b29ec16c8abc801f0004405400d9c563e240a08f2c800703140078d911f5200940068003002a155c28a8017066a36e402b4017804a00340018fa9002a14542ab895d00b606e400b84db1dd613c42b68082802f009400680031f52005402d800f08da00ac4ae8055082213c428a80250ada057a00ac025001a000c3438fa912ba00ac0078d910d22312c2c4805703ae016c0dc80150caa19f42978a7b002e204400f4017989612ec00b8c7509e200648be82e30a8e032c21d825f012218247fb8f551f2e3e244378349224e027a00ccd91004a404442b807900aa3fd430b86091f023e94060859517ed005e88c8f94802b00940068003001e3644625802b002a42ec2368001004a1a4402b858900aa3e543578ae72232280a00ac025001a000c0078d910d22015c7d4805b189600547fa898913563e5200acfa9004a0082006c001001e3ea46c884f500220034510802b002a1a4462584bb0b122da408a8b9f006e3e54171854b0436446421d84090f8a0c8a00acfa9001e364427a8011001a3bdc03f8025111a00ac2ab851521e610b400a802d2002418482182470b2a3ee411980191905005611b87c52056181c0ac8439066d0046012833500ae1a442ab85151b7100360008fa909ea2574015800f1b2200940068691189612ec2cb90ad01f204540588611006e0b8c00a84610196412400b8609026e29cc28b901a801b13d47d4802b001e36442ab85151de600bc0518031173e003426c80650cae1974330821b06be171c378400d89ea3ea42ab8515004a003c779802f0062028c6c880f9022a05ec3088037039e05545fb841f1792004411b800d07f637fa018c00f1f5210e471286170c1205ec0f9402f801e11b2015c001001e3fc41978fa9005604340128693001e364402b80290d0e11b4046802f00ea2232017c05b12ba00bc0188f4509e6036a018c9fb060627c2017cac9171e2b42015cfa9004a1a4c0078d9100ae31d4027851d0052016c010c01f139202a40598a1d160e25da00fcfa918ea147462580f909e212ec010801f15ba2fbc06d402193f627544868968803f3ea442e8f4515aa3d5c8c0401781f245a455c809f15062e4c4e94015800229a45008bf517ae2b5458389af22d2202c555400f9f5203142ff8bf7018a3ea400780f90c060054710802514f5005601282f714f500460bb80b2801f180c7d480c50bfe))) (q (ReplayFast.packedGroup 5 0x2f5450880608047008c19a80128053000400940238026014c03d40138026008c063802b0052004c011809f22d200dc031402b802600a4011808b018e020406a80ae804701a4011802900d200ac069805b14ae01d2015c02900b600ac03c8025006e0114061803f014a0102022c025005201a401b859f00e600fc12a897e805701a40148044804700a402e80230055011602d804500ea295c069404580fa00dc02082ad0e9e091417290ff1a0500a6014807d00d201140208d0306e6011c4fc8074808f01f4022804100960ab41a18025007e015c05f80c2808b00dc03a8025008e00fa014c07b002701a40128013007d008e6e58092802700a40128013011204fc022802a802701a4012803f009a004c77b8079079e21340614013804a0134028806500ee004c011406586c601ba009c06500b2004a032c0c30126042478d402380462844032407783c22cbc033c0c303ce0102028c0410ac6006c02881e103ce2cbc0614051802a0bc2026d1c5009a0144020802500ee00fc033805a80a3013402c80c3079e471401280930412014402c80c31a520bdc27884b3019d014604880511102065c55b4077804a02a4047807f22623cfc06181e1165d01368e280250106013406a808680df1a4c235800880cf042c042405f86ea34a2023c55d012501166bd8092807b03a444780ec806f003c03e805b06c2024c0cb8036805f022c2e080ae805b0ab40204029816e024a004c00f001200a2013c0bb0352378a004c025007e030c01181e7003e01e40258e9500d2002405c4023801e0102010c03b09a9007e00780268037003c014401786c61fec88280e5139a2862007c69306c6003c3018016801f006c00780c305ca0d6402582450afe35b403c400f801e1a2401183630042007c0228183005e03ac01e8039228e41bc016842d0a5100be007868900460d8c0228181008e06bc017404786c60d5c1aa82510cca1bd407080ec808b003c344802306c6028404d804501c2017c06f804680bf003c344802301420114070809b070d011601e80ed01ba03c2017c0e1070d007e1b182df1f3a058405a835901e2094406e80e901da039c0c886f5041a26fa007c01f001e00bc03c404386c60d5c0c88708805f01ec251806c80370d8c01740018086009401f80430002009402280f5066a014c02f81190c2e3c3c6e0801a80bf432c01280f505ee45a403281ff018100060008076808b010c055837d004a00fc07a916900e900060128043007e010c02282c1059e000415e80f522d2017c3ff8dd880bf030c78d86f700c901162ba802500860cd41d08001008a088433e8f8d0331015e01f804103ce) (q (ReplayFast.packedGroup 4 0x2e004812100120014003803b09b2075c0498687001600442ff87810006000471c89891542015405e82ed0dc603641b9802d005d002e06d8009000a00041b8863e800f002c0398009000a00542a380ef00f2016403d889b000d0056065804a80170044005804080230024024800480170054005801f0022022a005c009001600740f087fd029217dc025400b800a000c004800b01ad0076156800904e202340904015801201d400a805900e603bc48e84b90a6e016a00ac075001200fc50881e11ec20112004c015001201b200ac01503d20012004c01d000a030c004807900e602540118397012613fc2518f63092a00ec069885d0225008e066801c802b00548e280410096034c00480c300f2034408b4015801200a403c4009802a009401f8001001200dc011401d800201f200ac02501260024061803f008203cc78d400981a6002417780c300ea005400e8a5b008100a6003807a8047031402d401380b6004604981971e8a264405940018002025c008400f807600f2002c025007e001402d800f00d200a40858caf00d9003e00280690052013c085805e800b00ac00780751fca00ac00982c1086e1a24011803105de0012011c013004602c4025402b8026000401580230c46004c00d81ff0046188c022c119014500ae00480670126) (ReplayFast.packedGroup 3 0x25600940498003007e000401b8075000a03cc8b44005800a0024001811b00d5000e012800100fa002400180590016004c0204003800e000c006800500123b342c3800e801b002c020806d00b62c1c03d400b800e000c008800b000a002401d891d007203a401e80e7006a00cc03884d504ba4a2434e86a7012606046ef8f4f19b23d8408c809d00190046002803b0002006400d8039004e1dbc01080e10ade03a46f19183002e02f4021400b800a002c71280f903c20bdc01f400b800a001c01d803d0007001400380090f02002c1688169001200143c082d10076136426a85ff000600d407287cb067d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41481 : (runProg 6 (evenMask 217) (s41481,get4 s41481 0) p41481).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3962 := (m.poolC true [55] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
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
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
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
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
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
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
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
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h8 h15 h23 h28 h30 h40 h46 h54 h58 h61 h63 h64 h76 h77 h84 h91 h98 h104 h107 h110 h116 h117 h127 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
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
  have u27 := (R u91 Z1341 91)
  have u57 := Z2931
  have u121 := Z2932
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
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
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
  have good : Claims4 f s41481 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4380,(R Z7649 u28 28),(R u1 Z3 1)⟩,⟨(R u84 Z904 84),Z5301,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1817 u107 107),(R (R Z5867 u63 63) u127 127),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u126 Z2816 126),(R Z6710 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4651,(R Z7830 u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1116,Z5518,Z1116,Z1116⟩,⟨(R u7 Z1996 7),Z6100,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z6899 u116 116),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z450,(R Z4842 u76 76),Z450,Z450⟩,⟨Z1336,(R (R (R Z5679 u63 63) u107 107) u127 127),Z1336,Z1336⟩,⟨Z2250,(R (R Z6286 u77 77) u116 116),Z2250,Z2250⟩,⟨Z3475,(R Z7128 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R (R Z702 u77 77) u110 110),Z4989,(R (R Z702 u77 77) u110 110),(R (R Z702 u77 77) u110 110)⟩,⟨Z1582,(R (R Z5778 u63 63) u127 127),Z1582,Z1582⟩,⟨(R u57 Z2516 57),Z6468,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨(R Z4004 u76 76),Z7410,(R Z4004 u76 76),(R Z4004 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4440,(R (R Z7695 u28 28) u116 116),(R u65 Z23 65)⟩,⟨(R u91 (R u84 Z952 84) 91),Z5352,(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨(R u40 Z1835 40),Z5976,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6800,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z290,(R Z4696 u117 117),Z290,Z290⟩,⟨(R u71 Z1171 71),(R Z5562 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u40 Z2042 40),Z6146,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨Z3317,Z6953,Z3317,Z3317⟩⟩,⟨⟨(R Z487 u76 76),(R Z4866 u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u91 Z1387 91),Z5705,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2282,Z6324,Z2282,Z2282⟩,⟨Z3546,Z7196,Z3546,Z3546⟩⟩,⟨⟨(R (R Z780 u8 8) u15 15),(R Z5032 u117 117),(R (R Z780 u8 8) u15 15),(R (R Z780 u8 8) u15 15)⟩,⟨Z1640,(R Z5800 u107 107),Z1640,Z1640⟩,⟨(R (R Z2610 u98 98) u116 116),Z6522,(R (R Z2610 u98 98) u116 116),(R (R Z2610 u98 98) u116 116)⟩,⟨Z4072,Z7478,Z4072,Z4072⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4539 u117 117),(R (R Z7744 u28 28) u98 98),(R u1 Z39 1)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5379,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1894,Z6014,Z1894,Z1894⟩,⟨(R u57 Z2945 57),(R Z6847 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4745 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1219 84),Z5601,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 Z2126 121),Z6186,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3359,Z7003,Z3359,Z3359⟩⟩,⟨⟨Z551,(R Z4889 u76 76),Z551,Z551⟩,⟨(R u84 Z1438 84),(R Z5739 u117 117),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2345 u77 77) u110 110),(R Z6372 u98 98),(R (R Z2345 u77 77) u110 110),(R (R Z2345 u77 77) u110 110)⟩,⟨Z3642,Z7275,Z3642,Z3642⟩⟩,⟨⟨Z811,(R (R Z5056 u63 63) u127 127),Z811,Z811⟩,⟨(R u65 Z1703 65),Z5826,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2657,(R Z6568 u28 28),Z2657,Z2657⟩,⟨Z4204,Z7546,Z4204,Z4204⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4596 u107 107),(R (R Z7766 u28 28) u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1076,(R (R Z5402 u63 63) u127 127),Z1076,Z1076⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6052,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2961 121),(R Z6881 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z387,(R Z4793 u76 76),Z387,Z387⟩,⟨(R u121 Z1270 121),(R (R Z5652 u63 63) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2198,(R Z6228 u116 116),Z2198,Z2198⟩,⟨Z3417,(R Z7067 u77 77),Z3417,Z3417⟩⟩,⟨⟨(R Z625 u15 15),Z4926,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u126 Z1535 126),(R Z5758 u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6418 u98 98),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3795,(R Z7336 u77 77),Z3795,Z3795⟩⟩,⟨⟨Z864,(R (R Z5267 u63 63) u127 127),Z864,Z864⟩,⟨Z1771,(R (R (R Z5849 u63 63) u117 117) u127 127),Z1771,Z1771⟩,⟨Z2680,Z6638,Z2680,Z2680⟩,⟨Z4264,(R Z7596 u28 28),Z4264,Z4264⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4396,(R Z7661 u98 98),(R u1 Z7 1)⟩,⟨Z908,(R (R Z5306 u63 63) u127 127),Z908,Z908⟩,⟨Z1821,(R (R (R Z5871 u63 63) u117 117) u127 127),Z1821,Z1821⟩,⟨Z2826,Z6725,Z2826,Z2826⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4660 u117 117),Z7839,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1123,Z5524,Z1123,Z1123⟩,⟨(R u71 Z2019 71),Z6116,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z6917 u77 77),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z456,(R (R (R Z4848 u63 63) u76 76) u127 127),Z456,Z456⟩,⟨Z1340,Z5691,Z1340,Z1340⟩,⟨Z2254,Z6296,Z2254,Z2254⟩,⟨Z3498,(R Z7133 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z739 71),Z5006,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u91 Z1591 91),(R Z5784 u117 117),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 Z2542 121),(R Z6486 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨(R Z4020 u76 76),Z7433,(R Z4020 u76 76),(R Z4020 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4456 u117 117),(R Z7706 u98 98),(R u65 Z27 65)⟩,⟨(R u84 Z999 84),(R (R Z5362 u63 63) u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u116 116),Z5986,(R (R (R Z1865 u98 98) u104 104) u116 116),(R (R (R Z1865 u98 98) u104 104) u116 116)⟩,⟨(R u40 Z2888 40),Z6825,(R u40 Z2888 40),(R u40 Z2888 40)⟩⟩,⟨⟨Z294,(R Z4712 u117 117),Z294,Z294⟩,⟨Z1177,(R (R Z5571 u63 63) u127 127),Z1177,Z1177⟩,⟨(R u40 (R Z2052 u8 8) 40),(R Z6162 u116 116),(R u40 (R Z2052 u8 8) 40),(R u40 (R Z2052 u8 8) 40)⟩,⟨Z3321,(R Z6972 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z491,(R (R Z4871 u76 76) u107 107),Z491,Z491⟩,⟨(R u91 Z1391 91),(R Z5713 u117 117),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z6344 u116 116),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3551,Z7224,Z3551,Z3551⟩⟩,⟨⟨Z788,Z5040,Z788,Z788⟩,⟨(R Z1655 u128 128),(R (R (R Z5806 u63 63) u107 107) u127 127),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2619,Z6532,Z2619,Z2619⟩,⟨(R Z4088 u107 107),Z7495,(R Z4088 u107 107),(R Z4088 u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4551 u63 63) u127 127),(R Z7748 u28 28),(R u1 Z43 1)⟩,⟨(R Z1044 u23 23),(R Z5383 u107 107),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z1902,(R Z6022 u116 116),Z1902,Z1902⟩,⟨(R u121 Z2949 121),(R Z6859 u98 98),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4749 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1223,(R Z5623 u107 107),Z1223,Z1223⟩,⟨Z2151,(R Z6194 u28 28),Z2151,Z2151⟩,⟨Z3376,Z7024,Z3376,Z3376⟩⟩,⟨⟨Z559,(R (R (R Z4893 u63 63) u76 76) u127 127),Z559,Z559⟩,⟨Z1461,Z5744,Z1461,Z1461⟩,⟨Z2402,Z6386,Z2402,Z2402⟩,⟨Z3649,Z7282,Z3649,Z3649⟩⟩,⟨⟨(R u1 Z821 1),Z5206,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1723,(R Z5832 u117 117),Z1723,Z1723⟩,⟨(R Z2662 u116 116),Z6580,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨(R Z4220 u107 107),(R Z7566 u116 116),(R Z4220 u107 107),(R Z4220 u107 107)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4618 u63 63) u107 107) u127 127),Z7776,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1088,Z5406,Z1088,Z1088⟩,⟨(R (R Z1974 u104 104) u110 110),Z6060,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6886,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4797 u76 76),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5661,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2206,(R Z6240 u77 77),Z2206,Z2206⟩,⟨Z3427,Z7078,Z3427,Z3427⟩⟩,⟨⟨Z657,Z4935,Z657,Z657⟩,⟨(R u126 Z1542 126),Z5763,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u40 Z2463 40),Z6426,(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3821,(R (R Z7356 u28 28) u77 77),Z3821,Z3821⟩⟩,⟨⟨Z884,Z5275,Z884,Z884⟩,⟨Z1782,Z5854,Z1782,Z1782⟩,⟨(R Z2692 u20 20),Z6650,(R Z2692 u20 20),(R Z2692 u20 20)⟩,⟨Z4284,Z7615,Z4284,Z4284⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4408 u117 117),Z7674,(R u1 Z14 1)⟩,⟨Z917,(R (R Z5311 u63 63) u127 127),Z917,Z917⟩,⟨(R u40 Z1825 40),Z5958,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R (R Z2850 u23 23) u63 63),(R Z6754 u28 28),(R (R Z2850 u23 23) u63 63),(R (R Z2850 u23 23) u63 63)⟩⟩,⟨⟨Z267,(R Z4679 u117 117),(R Z7852 u116 116),Z267⟩,⟨Z1127,Z5549,Z1127,Z1127⟩,⟨(R Z2024 u104 104),Z6128,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6925 u77 77),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z465,(R Z4857 u76 76),Z465,Z465⟩,⟨(R u91 Z1373 91),Z5695,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2258,Z6304,Z2258,Z2258⟩,⟨Z3505,Z7139,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z751 71),(R Z5017 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z5788 u63 63) u127 127),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2560,(R Z6496 u28 28),Z2560,Z2560⟩,⟨(R (R Z4035 u76 76) u117 117),(R Z7450 u28 28),(R (R Z4035 u76 76) u117 117),(R (R Z4035 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4491,Z7722,(R u65 Z31 65)⟩,⟨(R u84 Z1007 84),Z5371,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1869 u104 104) u116 116),Z5994,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),Z6833,(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z298,(R (R Z4725 u63 63) u127 127),Z298,Z298⟩,⟨(R (R (R Z1205 u8 8) u20 20) u23 23),Z5578,(R (R (R Z1205 u8 8) u20 20) u23 23),(R (R (R Z1205 u8 8) u20 20) u23 23)⟩,⟨(R u40 (R Z2056 u8 8) 40),(R Z6170 u77 77),(R u40 (R Z2056 u8 8) 40),(R u40 (R Z2056 u8 8) 40)⟩,⟨Z3326,Z6986,Z3326,Z3326⟩⟩,⟨⟨(R Z515 u15 15),(R Z4878 u76 76),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u91 (R u84 Z1422 84) 91),(R Z5720 u107 107),(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,⟨Z2310,Z6354,Z2310,Z2310⟩,⟨Z3610,(R Z7251 u28 28),Z3610,Z3610⟩⟩,⟨⟨Z800,(R (R Z5046 u63 63) u127 127),Z800,Z800⟩,⟨Z1659,(R (R Z5812 u107 107) u117 117),Z1659,Z1659⟩,⟨Z2625,(R Z6544 u28 28),Z2625,Z2625⟩,⟨Z4104,Z7516,Z4104,Z4104⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4567,(R Z7753 u28 28),(R u65 Z63 65)⟩,⟨Z1051,(R Z5387 u107 107),Z1051,Z1051⟩,⟨(R Z1921 u117 117),Z6030,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2953 121),Z6865,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4779 u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u84 Z1227 84),Z5636,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z6204 u98 98),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3384,(R Z7034 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R (R Z572 u28 28) u140 140),(R (R (R Z4897 u63 63) u76 76) u127 127),(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,⟨Z1484,(R (R (R Z5749 u63 63) u117 117) u127 127),Z1484,Z1484⟩,⟨(R (R Z2427 u15 15) u63 63),Z6398,(R (R Z2427 u15 15) u63 63),(R (R Z2427 u15 15) u63 63)⟩,⟨Z3689,(R Z7301 u77 77),Z3689,Z3689⟩⟩,⟨⟨(R u65 Z840 65),Z5227,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1730,(R (R Z5836 u63 63) u127 127),Z1730,Z1730⟩,⟨Z2667,(R Z6602 u98 98),Z2667,Z2667⟩,⟨(R Z4239 u117 117),Z7582,(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4628,Z7786,(R Z163 u8 8)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R Z5411 u63 63) u127 127),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z6072 u98 98),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨Z3018,Z6890,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z422 65),(R Z4824 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5669,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2242,(R (R Z6254 u28 28) u77 77),Z2242,Z2242⟩,⟨Z3443,(R Z7085 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z4946,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1547,(R (R Z5767 u63 63) u127 127),Z1547,Z1547⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),(R Z6444 u116 116),(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨Z3866,(R Z7364 u77 77),Z3866,Z3866⟩⟩,⟨⟨(R u84 Z891 84),(R Z5283 u107 107),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1791,(R Z5858 u117 117),Z1791,Z1791⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z6668 u116 116),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨Z4296,Z7622,Z4296,Z4296⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4424,Z7682,(R u1 Z18 1)⟩,⟨(R (R Z943 u23 23) u27 27),(R Z5336 u117 117),(R (R Z943 u23 23) u27 27),(R (R Z943 u23 23) u27 27)⟩,⟨(R u40 Z1831 40),(R Z5968 u77 77),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z6767 u77 77),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R Z271 u8 8),Z4688,(R Z271 u8 8),(R Z271 u8 8)⟩,⟨(R u71 Z1163 71),(R (R Z5555 u107 107) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u40 Z2035 40),(R Z6138 u98 98),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u126 Z3204 126),Z6934,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z483,(R Z4862 u76 76),Z483,Z483⟩,⟨(R u91 Z1379 91),(R (R Z5701 u63 63) u127 127),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2262,(R Z6312 u28 28),Z2262,Z2262⟩,⟨Z3521,(R Z7161 u116 116),Z3521,Z3521⟩⟩,⟨⟨Z771,(R Z5023 u107 107),Z771,Z771⟩,⟨Z1634,(R (R (R Z5795 u63 63) u107 107) u127 127),Z1634,Z1634⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z6508,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨(R (R (R Z4048 u63 63) u76 76) u127 127),(R Z7462 u98 98),(R (R (R Z4048 u63 63) u76 76) u127 127),(R (R (R Z4048 u63 63) u76 76) u127 127)⟩⟩⟩,⟨⟨⟨Z35,Z4516,(R Z7735 u28 28),Z35⟩,⟨(R u84 Z1017 84),Z5375,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1876,Z6002,Z1876,Z1876⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),(R Z6842 u28 28),(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4731 u63 63) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1209 84),Z5584,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u57 Z2095 57),Z6178,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3352,(R Z6997 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4884 u76 76),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u91 (R u84 Z1429 84) 91),(R Z5734 u117 117),(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z6362 u28 28),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3633,Z7259,Z3633,Z3633⟩⟩,⟨⟨(R Z807 u76 76),(R Z5052 u117 117),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u1 Z1675 1),(R (R (R Z5816 u63 63) u107 107) u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2632,(R Z6560 u28 28),Z2632,Z2632⟩,⟨Z4116,(R Z7528 u28 28),Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4580,(R Z7758 u28 28),(R u65 Z69 65)⟩,⟨(R Z1072 u117 117),(R Z5393 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u40 Z1925 40),Z6044,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u121 Z2957 121),(R Z6872 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4787 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1242 57),(R Z5648 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2187 u98 98) u110 110),Z6212,(R (R Z2187 u98 98) u110 110),(R (R Z2187 u98 98) u110 110)⟩,⟨Z3390,(R Z7056 u77 77),Z3390,Z3390⟩⟩,⟨⟨Z618,(R Z4901 u76 76),Z618,Z618⟩,⟨(R Z1498 u77 77),(R Z5754 u107 107),(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨(R Z2449 u107 107),(R Z6410 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3696,(R Z7314 u77 77),Z3696,Z3696⟩⟩,⟨⟨(R u65 Z849 65),Z5256,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1738,(R (R Z5842 u63 63) u127 127),Z1738,Z1738⟩,⟨Z2672,(R Z6620 u98 98),Z2672,Z2672⟩,⟨Z4248,(R Z7591 u28 28),Z4248,Z4248⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4640,(R Z7812 u98 98),(R u84 Z183 84)⟩,⟨Z1108,(R (R Z5416 u63 63) u127 127),Z1108,Z1108⟩,⟨(R u7 Z1990 7),Z6086,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3046 121),Z6894,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z440,(R (R (R Z4837 u63 63) u76 76) u127 127),Z440,Z440⟩,⟨Z1322,(R Z5674 u107 107),Z1322,Z1322⟩,⟨Z2246,(R Z6268 u77 77),Z2246,Z2246⟩,⟨Z3469,(R Z7108 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z692,(R (R Z4951 u63 63) u127 127),Z692,Z692⟩,⟨(R (R (R (R Z1578 u15 15) u23 23) u27 27) u63 63),Z5774,(R (R (R (R Z1578 u15 15) u23 23) u27 27) u63 63),(R (R (R (R Z1578 u15 15) u23 23) u27 27) u63 63)⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),Z6452,(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,⟨(R Z3984 u76 76),(R (R Z7386 u77 77) u116 116),(R Z3984 u76 76),(R Z3984 u76 76)⟩⟩,⟨⟨Z899,(R Z5294 u117 117),Z899,Z899⟩,⟨(R Z1813 u107 107),(R Z5863 u117 117),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u126 Z2809 126),Z6698,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z4308,Z7637,Z4308,Z4308⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4384,(R (R Z7650 u28 28) u116 116),(R u1 Z4 1)⟩,⟨(R u84 Z905 84),(R (R Z5302 u63 63) u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1818,(R (R Z5868 u63 63) u127 127),Z1818,Z1818⟩,⟨(R u126 Z2818 126),(R Z6712 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4652,Z7831,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1118,Z5519,Z1118,Z1118⟩,⟨(R u7 Z1997 7),Z6104,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z6900,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z452,(R Z4844 u76 76),Z452,Z452⟩,⟨Z1337,Z5684,Z1337,Z1337⟩,⟨Z2251,(R (R Z6288 u77 77) u116 116),Z2251,Z2251⟩,⟨Z3488,(R (R Z7129 u28 28) u98 98),Z3488,Z3488⟩⟩,⟨⟨(R (R Z703 u77 77) u110 110),(R (R Z4990 u63 63) u127 127),(R (R Z703 u77 77) u110 110),(R (R Z703 u77 77) u110 110)⟩,⟨(R u91 Z1584 91),Z5780,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u57 Z2518 57),Z6470,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨(R Z4008 u76 76),(R Z7413 u28 28),(R Z4008 u76 76),(R Z4008 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4448,(R Z7696 u28 28),(R u65 Z24 65)⟩,⟨(R u91 Z961 91),Z5353,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u40 Z1836 40),Z5978,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2878,(R Z6808 u28 28),Z2878,Z2878⟩⟩,⟨⟨Z291,(R (R Z4707 u63 63) u127 127),Z291,Z291⟩,⟨(R u71 Z1172 71),Z5563,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u40 Z2044 40),Z6148,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨Z3318,(R Z6957 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4867 u63 63) u76 76) u127 127),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u91 Z1388 91),(R (R Z5706 u63 63) u127 127),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2285,Z6328,Z2285,Z2285⟩,⟨Z3547,Z7209,Z3547,Z3547⟩⟩,⟨⟨(R (R Z782 u8 8) u15 15),Z5034,(R (R Z782 u8 8) u15 15),(R (R Z782 u8 8) u15 15)⟩,⟨Z1646,(R (R (R Z5801 u63 63) u107 107) u127 127),Z1646,Z1646⟩,⟨(R Z2611 u98 98),Z6524,(R Z2611 u98 98),(R Z2611 u98 98)⟩,⟨Z4076,(R Z7486 u116 116),Z4076,Z4076⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4540 u117 117),(R (R Z7745 u28 28) u98 98),(R u1 Z40 1)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5380,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1895,Z6016,Z1895,Z1895⟩,⟨(R u57 Z2946 57),Z6850,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4746 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1220 84),(R (R Z5607 u63 63) u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 Z2128 121),Z6188,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3372,(R Z7010 u98 98),Z3372,Z3372⟩⟩,⟨⟨Z553,(R (R Z4890 u76 76) u117 117),Z553,Z553⟩,⟨Z1447,Z5740,Z1447,Z1447⟩,⟨(R (R Z2346 u77 77) u110 110),Z6374,(R (R Z2346 u77 77) u110 110),(R (R Z2346 u77 77) u110 110)⟩,⟨Z3644,Z7279,Z3644,Z3644⟩⟩,⟨⟨(R u1 Z814 1),Z5197,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1704 65),(R (R Z5827 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2658,(R Z6572 u98 98),Z2658,Z2658⟩,⟨Z4208,Z7554,Z4208,Z4208⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4607 u107 107) u117 117),(R Z7767 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1077,Z5403,Z1077,Z1077⟩,⟨Z1960,Z6054,Z1960,Z1960⟩,⟨(R u121 Z2962 121),(R Z6883 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4794 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1271 121),(R Z5654 u107 107),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2200,Z6232,Z2200,Z2200⟩,⟨Z3422,Z7070,Z3422,Z3422⟩⟩,⟨⟨Z652,Z4927,Z652,Z652⟩,⟨(R u126 Z1536 126),(R Z5759 u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2454,(R Z6420 u98 98),Z2454,Z2454⟩,⟨Z3799,(R Z7337 u77 77),Z3799,Z3799⟩⟩,⟨⟨Z869,(R Z5268 u107 107),Z869,Z869⟩,⟨Z1773,Z5850,Z1773,Z1773⟩,⟨Z2683,Z6644,Z2683,Z2683⟩,⟨Z4268,Z7599,Z4268,Z4268⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4400,(R Z7663 u98 98),(R u1 Z9 1)⟩,⟨Z909,(R Z5308 u117 117),Z909,Z909⟩,⟨Z1822,(R (R Z5872 u63 63) u127 127),Z1822,Z1822⟩,⟨Z2828,Z6727,Z2828,Z2828⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4664,(R Z7849 u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1124,Z5534,Z1124,Z1124⟩,⟨(R u71 Z2021 71),Z6118,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z6919 u77 77),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z459,(R Z4852 u76 76),Z459,Z459⟩,⟨(R u91 Z1368 91),(R (R Z5692 u63 63) u127 127),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2255,Z6298,Z2255,Z2255⟩,⟨Z3500,(R Z7134 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z740 71),(R Z5008 u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1603 u127 127),(R (R (R Z5785 u63 63) u117 117) u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u121 Z2547 121),(R Z6488 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨(R Z4024 u76 76),Z7438,(R Z4024 u76 76),(R Z4024 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4460,Z7712,(R u65 Z28 65)⟩,⟨(R u84 Z1001 84),Z5363,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z1866 u98 98) u104 104),Z5988,(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨(R u40 Z2897 40),Z6828,(R u40 Z2897 40),(R u40 Z2897 40)⟩⟩,⟨⟨Z295,(R Z4716 u117 117),Z295,Z295⟩,⟨Z1182,Z5575,Z1182,Z1182⟩,⟨(R u40 (R Z2053 u8 8) 40),(R Z6164 u116 116),(R u40 (R Z2053 u8 8) 40),(R u40 (R Z2053 u8 8) 40)⟩,⟨Z3322,Z6975,Z3322,Z3322⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4873 u76 76) u107 107),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u91 Z1392 91),Z5714,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R Z2293 u76 76) u107 107),Z6348,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3606,Z7232,Z3606,Z3606⟩⟩,⟨⟨Z794,(R (R Z5041 u63 63) u127 127),Z794,Z794⟩,⟨(R Z1656 u128 128),(R (R Z5807 u107 107) u117 117),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2620,(R Z6536 u28 28),Z2620,Z2620⟩,⟨Z4092,(R Z7502 u28 28),Z4092,Z4092⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4552 u63 63) u127 127),(R Z7750 u28 28),(R u1 Z44 1)⟩,⟨(R Z1046 u23 23),(R Z5384 u107 107),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z1908,(R Z6024 u116 116),Z1908,Z1908⟩,⟨(R u121 Z2950 121),(R (R Z6861 u98 98) u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4750 u63 63) u76 76) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1224,(R (R (R Z5624 u63 63) u107 107) u127 127),Z1224,Z1224⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6196 u28 28),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3378,(R Z7025 u116 116),Z3378,Z3378⟩⟩,⟨⟨Z561,(R (R Z4894 u76 76) u117 117),Z561,Z561⟩,⟨Z1464,Z5745,Z1464,Z1464⟩,⟨Z2403,Z6392,Z2403,Z2403⟩,⟨Z3651,Z7287,Z3651,Z3651⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5207 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1724,(R Z5833 u117 117),Z1724,Z1724⟩,⟨(R Z2663 u116 116),Z6592,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z4223,(R Z7568 u28 28),Z4223,Z4223⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4619 u63 63) u107 107) u127 127),Z7783,(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R Z5407 u63 63) u127 127),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R (R Z1975 u98 98) u110 110),(R Z6062 u28 28),(R (R Z1975 u98 98) u110 110),(R (R Z1975 u98 98) u110 110)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6887,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R Z4798 u63 63) u76 76) u127 127),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u121 Z1279 121),(R (R Z5662 u63 63) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2207,(R Z6244 u77 77),Z2207,Z2207⟩,⟨Z3428,Z7079,Z3428,Z3428⟩⟩,⟨⟨Z663,(R (R Z4936 u63 63) u127 127),Z663,Z663⟩,⟨(R u126 Z1544 126),(R Z5764 u117 117),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u40 Z2472 40),Z6428,(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3823,(R (R Z7358 u28 28) u77 77),Z3823,Z3823⟩⟩,⟨⟨(R Z885 u20 20),(R (R Z5276 u63 63) u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1787,Z5855,Z1787,Z1787⟩,⟨Z2731,Z6652,Z2731,Z2731⟩,⟨Z4288,Z7619,Z4288,Z4288⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4412,Z7675,(R u1 Z15 1)⟩,⟨(R (R (R Z938 u20 20) u23 23) u27 27),(R (R Z5312 u63 63) u127 127),(R (R (R Z938 u20 20) u23 23) u27 27),(R (R (R Z938 u20 20) u23 23) u27 27)⟩,⟨Z1828,Z5960,Z1828,Z1828⟩,⟨Z2857,Z6757,Z2857,Z2857⟩⟩,⟨⟨(R Z268 u8 8),(R Z4680 u117 117),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1128,(R Z5551 u107 107),Z1128,Z1128⟩,⟨(R u40 Z2031 40),(R Z6130 u28 28),(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6926 u77 77),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z472,(R (R (R Z4858 u63 63) u76 76) u127 127),Z472,Z472⟩,⟨(R u91 Z1375 91),Z5696,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2259,Z6306,Z2259,Z2259⟩,⟨Z3506,(R Z7146 u98 98),Z3506,Z3506⟩⟩,⟨⟨(R Z754 u77 77),Z5018,(R Z754 u77 77),(R Z754 u77 77)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z5789 u107 107),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2570,Z6500,Z2570,Z2570⟩,⟨(R (R Z4036 u76 76) u117 117),(R (R Z7451 u28 28) u116 116),(R (R Z4036 u76 76) u117 117),(R (R Z4036 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4496,Z7727,(R u65 Z32 65)⟩,⟨(R u84 Z1008 84),(R (R Z5372 u63 63) u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u116 116),Z5996,(R (R (R Z1870 u98 98) u104 104) u116 116),(R (R (R Z1870 u98 98) u104 104) u116 116)⟩,⟨(R (R Z2926 u116 116) u128 128),Z6835,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4728 u63 63) u127 127),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R Z1206 u8 8) u23 23),(R (R Z5580 u63 63) u127 127),(R (R Z1206 u8 8) u23 23),(R (R Z1206 u8 8) u23 23)⟩,⟨Z2083,(R Z6172 u77 77),Z2083,Z2083⟩,⟨Z3327,(R Z6990 u116 116),Z3327,Z3327⟩⟩,⟨⟨(R Z517 u27 27),(R Z4881 u76 76),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 Z1424 91),(R (R (R Z5724 u63 63) u107 107) u127 127),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2313,Z6356,Z2313,Z2313⟩,⟨Z3611,(R Z7253 u28 28),Z3611,Z3611⟩⟩,⟨⟨Z804,(R Z5047 u117 117),Z804,Z804⟩,⟨(R u1 Z1663 1),(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2626,(R Z6546 u28 28),Z2626,Z2626⟩,⟨(R Z4107 u117 117),(R Z7520 u116 116),(R Z4107 u117 117),(R Z4107 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4568,(R Z7755 u28 28),(R u65 Z64 65)⟩,⟨Z1054,(R Z5388 u107 107),Z1054,Z1054⟩,⟨(R Z1922 u117 117),Z6032,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2954 121),(R Z6867 u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4780 u76 76) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1228,(R (R Z5637 u63 63) u127 127),Z1228,Z1228⟩,⟨Z2166,Z6206,Z2166,Z2166⟩,⟨Z3385,(R Z7036 u116 116),Z3385,Z3385⟩⟩,⟨⟨Z605,(R (R Z4898 u76 76) u117 117),Z605,Z605⟩,⟨Z1495,Z5750,Z1495,Z1495⟩,⟨Z2429,Z6400,Z2429,Z2429⟩,⟨Z3690,(R Z7303 u77 77),Z3690,Z3690⟩⟩,⟨⟨(R u65 Z843 65),Z5233,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1734,(R (R Z5837 u63 63) u127 127),Z1734,Z1734⟩,⟨Z2668,(R Z6604 u98 98),Z2668,Z2668⟩,⟨(R Z4240 u117 117),(R Z7588 u28 28),(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z4632,(R Z7799 u98 98),(R (R Z164 u8 8) u20 20)⟩,⟨Z1103,(R Z5413 u117 117),Z1103,Z1103⟩,⟨(R u40 (R u7 Z1984 7) 40),Z6074,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R u57 Z3020 57),(R Z6891 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4825 u63 63) u76 76) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5670,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2243,(R (R Z6256 u28 28) u77 77),Z2243,Z2243⟩,⟨Z3445,Z7089,Z3445,Z3445⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z4948 u117 117),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1553,(R Z5770 u117 117),Z1553,Z1553⟩,⟨(R (R Z2503 u110 110) u128 128),Z6446,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3868,(R (R Z7371 u77 77) u98 98),Z3868,Z3868⟩⟩,⟨⟨(R u84 Z892 84),(R (R (R Z5284 u63 63) u107 107) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1792,(R (R (R Z5859 u63 63) u117 117) u127 127),Z1792,Z1792⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z6672,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨(R Z4300 u117 117),(R Z7630 u116 116),(R Z4300 u117 117),(R Z4300 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4428,(R Z7687 u116 116),(R u65 Z20 65)⟩,⟨(R u91 (R u84 Z945 84) 91),Z5338,(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨Z1832,Z5970,Z1832,Z1832⟩,⟨(R Z2874 u117 117),(R Z6773 u77 77),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z287,(R (R Z4691 u63 63) u127 127),Z287,Z287⟩,⟨(R u71 Z1165 71),(R (R (R Z5558 u63 63) u107 107) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u40 Z2036 40),(R Z6140 u98 98),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u126 Z3206 126),(R Z6936 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z484,(R Z4863 u76 76),Z484,Z484⟩,⟨(R u91 Z1384 91),(R Z5702 u117 117),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2264,Z6316,Z2264,Z2264⟩,⟨Z3522,Z7162,Z3522,Z3522⟩⟩,⟨⟨Z774,(R (R Z5025 u107 107) u117 117),Z774,Z774⟩,⟨Z1635,(R Z5796 u107 107),Z1635,Z1635⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6510,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨Z4056,(R Z7467 u98 98),Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4524,(R Z7737 u28 28),(R u1 Z36 1)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5376,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1879,Z6004,Z1879,Z1879⟩,⟨(R u57 Z2939 57),(R Z6844 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4732 u63 63) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1210,(R (R Z5585 u63 63) u127 127),Z1210,Z1210⟩,⟨(R u121 Z2115 121),Z6180,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3353,(R Z6998 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z547,(R Z4886 u76 76),Z547,Z547⟩,⟨(R u84 Z1431 84),Z5736,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z6364 u28 28),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3635,(R Z7266 u98 98),Z3635,Z3635⟩⟩,⟨⟨Z808,(R (R (R Z5053 u63 63) u117 117) u127 127),Z808,Z808⟩,⟨(R u65 Z1698 65),Z5818,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2651,(R (R Z6562 u28 28) u116 116),Z2651,Z2651⟩,⟨(R (R Z4120 u63 63) u127 127),(R (R Z7529 u28 28) u116 116),(R (R Z4120 u63 63) u127 127),(R (R Z4120 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),(R (R Z4585 u63 63) u127 127),(R Z7763 u28 28),(R Z87 u98 98)⟩,⟨(R Z1073 u117 117),Z5395,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u40 Z1928 40),Z6046,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u121 Z2958 121),Z6873,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4789 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1244 57),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2188 u98 98) u110 110),Z6218,(R (R Z2188 u98 98) u110 110),(R (R Z2188 u98 98) u110 110)⟩,⟨Z3412,(R (R Z7058 u28 28) u77 77),Z3412,Z3412⟩⟩,⟨⟨(R Z620 u15 15),(R (R (R Z4902 u63 63) u76 76) u127 127),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R Z1499 u77 77),(R Z5755 u107 107),(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z6412 u28 28),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3732,(R (R Z7322 u28 28) u77 77),Z3732,Z3732⟩⟩,⟨⟨(R u65 Z854 65),Z5260,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1765,(R (R Z5846 u63 63) u127 127),Z1765,Z1765⟩,⟨Z2674,(R (R Z6622 u98 98) u116 116),Z2674,Z2674⟩,⟨(R (R Z4249 u63 63) u127 127),(R Z7593 u28 28),(R (R Z4249 u63 63) u127 127),(R (R Z4249 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4644,(R (R Z7813 u98 98) u116 116),(R u84 Z186 84)⟩,⟨Z1110,(R (R Z5417 u63 63) u127 127),Z1110,Z1110⟩,⟨(R u7 Z1992 7),Z6092,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 (R u91 Z3048 91) 121),Z6895,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨Z443,(R Z4838 u76 76),Z443,Z443⟩,⟨Z1326,(R Z5675 u107 107),Z1326,Z1326⟩,⟨Z2247,(R Z6270 u77 77),Z2247,Z2247⟩,⟨Z3470,Z7112,Z3470,Z3470⟩⟩,⟨⟨Z695,Z4968,Z695,Z695⟩,⟨(R (R (R (R Z1579 u15 15) u23 23) u27 27) u63 63),(R Z5775 u117 117),(R (R (R (R Z1579 u15 15) u23 23) u27 27) u63 63),(R (R (R (R Z1579 u15 15) u23 23) u27 27) u63 63)⟩,⟨Z2507,(R Z6456 u28 28),Z2507,Z2507⟩,⟨(R Z3988 u76 76),(R Z7392 u77 77),(R Z3988 u76 76),(R Z3988 u76 76)⟩⟩,⟨⟨(R u84 Z901 84),Z5296,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1814,(R Z5864 u117 117),Z1814,Z1814⟩,⟨(R u126 Z2812 126),(R Z6702 u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨(R (R Z4311 u63 63) u127 127),(R Z7641 u116 116),(R (R Z4311 u63 63) u127 127),(R (R Z4311 u63 63) u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4388 u107 107),(R Z7651 u28 28),(R u1 Z5 1)⟩,⟨(R u84 Z906 84),Z5304,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u40 Z1819 40),(R Z5869 u117 117),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R Z2821 u117 117),Z6713,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4658 u117 117),(R Z7832 u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1119,(R (R Z5520 u63 63) u127 127),Z1119,Z1119⟩,⟨(R u71 Z2016 71),Z6112,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z6909 u98 98),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z453,(R Z4846 u76 76),Z453,Z453⟩,⟨Z1338,(R (R Z5686 u63 63) u127 127),Z1338,Z1338⟩,⟨Z2252,(R Z6292 u77 77),Z2252,Z2252⟩,⟨Z3489,(R Z7130 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R Z704 u110 110),(R (R Z5001 u63 63) u127 127),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u91 Z1585 91),Z5781,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u121 Z2535 121),Z6472,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨(R Z4012 u76 76),Z7417,(R Z4012 u76 76),(R Z4012 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4452,Z7699,(R u65 Z25 65)⟩,⟨(R u84 Z997 84),(R Z5354 u107 107),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u40 Z1837 40),Z5980,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u40 Z2884 40),Z6812,(R u40 Z2884 40),(R u40 Z2884 40)⟩⟩,⟨⟨Z292,(R Z4709 u117 117),Z292,Z292⟩,⟨(R u71 Z1174 71),(R (R Z5565 u63 63) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u40 Z2047 40),Z6154,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨Z3319,(R Z6961 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4869 u76 76) u107 107),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u91 Z1389 91),(R (R Z5707 u63 63) u127 127),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R Z2290 u76 76) u107 107),Z6340,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3548,(R Z7217 u28 28),Z3548,Z3548⟩⟩,⟨⟨(R (R Z783 u8 8) u15 15),(R (R Z5035 u63 63) u127 127),(R (R Z783 u8 8) u15 15),(R (R Z783 u8 8) u15 15)⟩,⟨Z1649,(R (R Z5803 u107 107) u117 117),Z1649,Z1649⟩,⟨(R (R Z2612 u98 98) u116 116),(R Z6526 u116 116),(R (R Z2612 u98 98) u116 116),(R (R Z2612 u98 98) u116 116)⟩,⟨Z4080,(R Z7488 u116 116),Z4080,Z4080⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4544,(R (R (R Z7746 u28 28) u98 98) u116 116),(R u1 Z41 1)⟩,⟨Z1023,(R (R Z5381 u63 63) u127 127),Z1023,Z1023⟩,⟨Z1897,Z6018,Z1897,Z1897⟩,⟨(R u57 Z2947 57),(R Z6856 u98 98),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4747 u76 76) u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1221 84),Z5615,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2131 u107 107),Z6190,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3373,Z7016,Z3373,Z3373⟩⟩,⟨⟨Z555,(R Z4891 u76 76),Z555,Z555⟩,⟨Z1458,Z5741,Z1458,Z1458⟩,⟨(R Z2347 u77 77),Z6376,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3645,Z7280,Z3645,Z3645⟩⟩,⟨⟨(R u1 Z817 1),Z5202,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1706 u98 98),Z5829,(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨(R Z2660 u116 116),Z6576,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z4215,(R Z7555 u116 116),Z4215,Z4215⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4612 u107 107),(R (R Z7768 u28 28) u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1079,(R Z5404 u117 117),Z1079,Z1079⟩,⟨(R (R (R Z1971 u98 98) u104 104) u110 110),Z6056,(R (R (R Z1971 u98 98) u104 104) u110 110),(R (R (R Z1971 u98 98) u104 104) u110 110)⟩,⟨(R u121 Z2963 121),Z6884,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4795 u76 76) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5657,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2202,(R Z6234 u77 77),Z2202,Z2202⟩,⟨Z3424,(R Z7072 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z653,Z4931,Z653,Z653⟩,⟨(R u126 Z1539 126),(R (R (R Z5760 u63 63) u107 107) u127 127),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u40 Z2459 40),Z6422,(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3800,(R (R Z7341 u77 77) u116 116),Z3800,Z3800⟩⟩,⟨⟨Z873,Z5269,Z873,Z873⟩,⟨Z1777,(R (R Z5851 u63 63) u127 127),Z1777,Z1777⟩,⟨(R Z2689 u20 20),(R Z6646 u116 116),(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z4272,(R Z7606 u98 98),Z4272,Z4272⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4404,Z7667,(R u1 Z10 1)⟩,⟨Z910,(R (R (R Z5309 u63 63) u117 117) u127 127),Z910,Z910⟩,⟨(R u40 Z1823 40),Z5954,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R Z2848 u23 23),(R Z6738 u28 28),(R Z2848 u23 23),(R Z2848 u23 23)⟩⟩,⟨⟨Z247,Z4666,Z7850,Z247⟩,⟨Z1125,Z5540,Z1125,Z1125⟩,⟨(R u71 Z2022 71),Z6124,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z3120 u128 128),(R Z6920 u77 77),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z461,(R Z4854 u76 76),Z461,Z461⟩,⟨(R u91 Z1370 91),Z5693,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2256,Z6300,Z2256,Z2256⟩,⟨Z3501,(R (R Z7135 u28 28) u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z748 71),Z5010,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1606,Z5786,Z1606,Z1606⟩,⟨(R u121 Z2548 121),Z6492,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨(R Z4028 u76 76),(R Z7447 u28 28),(R Z4028 u76 76),(R Z4028 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4467 u63 63) u127 127),Z7720,(R u65 Z29 65)⟩,⟨(R u84 Z1002 84),(R Z5364 u107 107),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R (R Z1867 u98 98) u104 104) u116 116),(R Z5990 u28 28),(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R (R Z1867 u98 98) u104 104) u116 116)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z6831 u98 98),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z296,(R (R (R Z4719 u63 63) u117 117) u127 127),Z296,Z296⟩,⟨Z1197,(R (R Z5576 u63 63) u127 127),Z1197,Z1197⟩,⟨(R u40 (R Z2054 u8 8) 40),Z6166,(R u40 (R Z2054 u8 8) 40),(R u40 (R Z2054 u8 8) 40)⟩,⟨Z3323,Z6976,Z3323,Z3323⟩⟩,⟨⟨Z493,(R (R Z4874 u76 76) u107 107),Z493,Z493⟩,⟨(R u91 Z1393 91),Z5715,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2295,Z6350,Z2295,Z2295⟩,⟨Z3608,Z7237,Z3608,Z3608⟩⟩,⟨⟨Z798,(R Z5043 u117 117),Z798,Z798⟩,⟨(R Z1657 u128 128),(R Z5809 u107 107),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2622,(R (R Z6538 u28 28) u98 98),Z2622,Z2622⟩,⟨Z4096,Z7506,Z4096,Z4096⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4556 u107 107),(R Z7751 u28 28),(R u1 Z45 1)⟩,⟨(R Z1047 u23 23),(R Z5385 u107 107),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨Z1919,Z6026,Z1919,Z1919⟩,⟨(R u121 Z2951 121),(R Z6862 u98 98),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4774 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1225 84),Z5625,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6200,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3380,Z7026,Z3380,Z3380⟩⟩,⟨⟨Z564,(R Z4895 u76 76),Z564,Z564⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R Z5746 u63 63) u127 127),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2412,(R Z6394 u116 116),Z2412,Z2412⟩,⟨Z3661,(R Z7295 u77 77),Z3661,Z3661⟩⟩,⟨⟨(R u1 Z825 1),Z5222,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1726,(R (R (R Z5834 u63 63) u117 117) u127 127),Z1726,Z1726⟩,⟨(R Z2664 u116 116),(R Z6596 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z4224,Z7572,Z4224,Z4224⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z4620 u63 63) u107 107) u127 127),Z7784,Z141⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5409,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z1976 u98 98) u104 104) u110 110),(R Z6064 u28 28),(R (R (R Z1976 u98 98) u104 104) u110 110),(R (R (R Z1976 u98 98) u104 104) u110 110)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6888,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4821 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1280 121),(R Z5663 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2208,(R Z6248 u77 77),Z2208,Z2208⟩,⟨Z3430,Z7081,Z3430,Z3430⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z4941,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u126 Z1545 126),Z5765,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z6440,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨Z3824,(R (R Z7359 u28 28) u77 77),Z3824,Z3824⟩⟩,⟨⟨(R Z887 u20 20),(R Z5280 u107 107),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1788,(R (R Z5856 u63 63) u127 127),Z1788,Z1788⟩,⟨Z2732,Z6664,Z2732,Z2732⟩,⟨Z4290,Z7620,Z4290,Z4290⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4416,(R Z7676 u116 116),(R u1 Z16 1)⟩,⟨(R (R Z940 u20 20) u23 23),(R Z5331 u107 107),(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨(R u40 Z1829 40),Z5962,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2858,Z6758,Z2858,Z2858⟩⟩,⟨⟨(R Z269 u8 8),Z4683,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u71 Z1158 71),(R Z5552 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u40 Z2032 40),(R Z6132 u28 28),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R u126 Z3197 126),(R Z6928 u77 77),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z473,(R (R Z4859 u76 76) u107 107),Z473,Z473⟩,⟨(R u91 Z1377 91),Z5699,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2260,Z6308,Z2260,Z2260⟩,⟨Z3517,Z7159,Z3517,Z3517⟩⟩,⟨⟨Z758,Z5019,Z758,Z758⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z5791 u107 107),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2576,(R Z6502 u98 98),Z2576,Z2576⟩,⟨(R Z4040 u76 76),Z7455,(R Z4040 u76 76),(R Z4040 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4499 u117 117),(R Z7730 u116 116),(R u65 Z33 65)⟩,⟨(R u84 Z1010 84),(R Z5373 u107 107),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1871,(R Z5998 u98 98),Z1871,Z1871⟩,⟨(R (R Z2928 u104 104) u128 128),(R (R Z6840 u28 28) u98 98),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R (R (R (R u7 Z317 7) u8 8) u15 15) u23 23),(R (R Z4729 u63 63) u127 127),(R (R (R (R u7 Z317 7) u8 8) u15 15) u23 23),(R (R (R (R u7 Z317 7) u8 8) u15 15) u23 23)⟩,⟨(R (R (R Z1207 u8 8) u20 20) u23 23),(R Z5581 u117 117),(R (R (R Z1207 u8 8) u20 20) u23 23),(R (R (R Z1207 u8 8) u20 20) u23 23)⟩,⟨(R u57 Z2086 57),Z6174,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3328,(R (R Z6993 u28 28) u98 98),Z3328,Z3328⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),(R (R (R Z4882 u63 63) u76 76) u127 127),(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨(R u91 (R u84 Z1425 84) 91),Z5730,(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6358,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3613,(R Z7254 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R Z805 u76 76),Z5049,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u1 Z1666 1),(R Z5814 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2630,(R Z6548 u28 28),Z2630,Z2630⟩,⟨(R Z4108 u117 117),(R Z7525 u28 28),(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4575 u117 117),(R Z7756 u28 28),(R u65 Z66 65)⟩,⟨Z1060,(R (R (R Z5389 u63 63) u107 107) u127 127),Z1060,Z1060⟩,⟨(R Z1923 u117 117),Z6036,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2955 121),Z6870,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4782 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1232,Z5641,Z1232,Z1232⟩,⟨(R (R Z2183 u98 98) u110 110),Z6208,(R (R Z2183 u98 98) u110 110),(R (R Z2183 u98 98) u110 110)⟩,⟨Z3386,(R Z7043 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z606,(R (R Z4899 u76 76) u117 117),Z606,Z606⟩,⟨(R Z1496 u77 77),(R (R Z5751 u63 63) u127 127),(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨Z2431,Z6404,Z2431,Z2431⟩,⟨Z3691,(R Z7306 u77 77),Z3691,Z3691⟩⟩,⟨⟨(R u65 Z845 65),Z5245,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1735,(R Z5839 u117 117),Z1735,Z1735⟩,⟨Z2669,(R Z6608 u98 98),Z2669,Z2669⟩,⟨Z4243,(R (R Z7589 u28 28) u98 98),Z4243,Z4243⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),(R Z4635 u117 117),(R (R Z7801 u98 98) u116 116),(R (R Z166 u8 8) u20 20)⟩,⟨Z1105,(R (R (R Z5414 u63 63) u117 117) u127 127),Z1105,Z1105⟩,⟨(R u40 (R u7 Z1986 7) 40),Z6076,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u57 Z3021 57),Z6892,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4834 u76 76) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z5671 u63 63) u127 127),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2244,(R Z6260 u77 77),Z2244,Z2244⟩,⟨Z3446,(R Z7097 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z689,Z4949,Z689,Z689⟩,⟨(R (R (R Z1574 u15 15) u23 23) u27 27),Z5772,(R (R (R Z1574 u15 15) u23 23) u27 27),(R (R (R Z1574 u15 15) u23 23) u27 27)⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),Z6448,(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,⟨Z3962,(R Z7384 u77 77),Z3962,Z3962⟩⟩,⟨⟨(R u84 Z894 84),Z5290,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1794,Z5860,Z1794,Z1794⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z6690,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,⟨Z4302,Z7631,Z4302,Z4302⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4432,(R Z7691 u28 28),(R u65 Z21 65)⟩,⟨(R u91 (R u84 Z948 84) 91),Z5350,(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,⟨Z1833,Z5972,Z1833,Z1833⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6783 u28 28),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z288,(R (R Z4692 u63 63) u127 127),Z288,Z288⟩,⟨(R u71 Z1167 71),Z5559,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u40 Z2038 40),Z6142,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u126 Z3208 126),Z6940,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z485,(R (R Z4864 u76 76) u117 117),Z485,Z485⟩,⟨(R u91 Z1385 91),(R Z5703 u117 117),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2279,(R Z6318 u98 98),Z2279,Z2279⟩,⟨Z3524,(R Z7182 u77 77),Z3524,Z3524⟩⟩,⟨⟨Z777,(R Z5027 u107 107),Z777,Z777⟩,⟨Z1637,(R Z5797 u107 107),Z1637,Z1637⟩,⟨(R (R Z2607 u98 98) u116 116),Z6512,(R (R Z2607 u98 98) u116 116),(R (R Z2607 u98 98) u116 116)⟩,⟨Z4060,Z7476,Z4060,Z4060⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4528,(R (R Z7739 u28 28) u116 116),(R u1 Z37 1)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5377,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1888,Z6006,Z1888,Z1888⟩,⟨(R u57 Z2940 57),(R Z6845 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4739 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1213 84),(R (R Z5586 u63 63) u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u121 Z2117 121),Z6182,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3355,(R (R Z6999 u28 28) u116 116),Z3355,Z3355⟩⟩,⟨⟨Z548,(R Z4887 u76 76),Z548,Z548⟩,⟨Z1433,(R (R Z5737 u63 63) u127 127),Z1433,Z1433⟩,⟨Z2332,Z6366,Z2332,Z2332⟩,⟨Z3637,(R Z7271 u98 98),Z3637,Z3637⟩⟩,⟨⟨(R Z809 u76 76),Z5054,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u65 Z1700 65),Z5821,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2652,(R (R Z6564 u28 28) u116 116),Z2652,Z2652⟩,⟨Z4192,(R Z7530 u28 28),Z4192,Z4192⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4587 u63 63) u127 127),(R (R Z7764 u28 28) u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1074 u117 117),(R (R Z5396 u63 63) u127 127),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1931,Z6048,Z1931,Z1931⟩,⟨(R u121 Z2959 121),Z6878,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4790 u76 76) u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5650,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2194,Z6224,Z2194,Z2194⟩,⟨Z3413,(R Z7062 u77 77),Z3413,Z3413⟩⟩,⟨⟨(R Z621 u15 15),(R (R (R Z4903 u63 63) u76 76) u127 127),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u126 Z1530 126),(R Z5756 u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2451 u127 127),Z6414,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3754,(R Z7326 u77 77),Z3754,Z3754⟩⟩,⟨⟨(R u65 Z856 65),(R Z5264 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1766,(R Z5847 u117 117),Z1766,Z1766⟩,⟨Z2677,(R Z6628 u98 98),Z2677,Z2677⟩,⟨(R (R Z4251 u63 63) u127 127),(R Z7594 u28 28),(R (R Z4251 u63 63) u127 127),(R (R Z4251 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4646 u63 63) u127 127),(R (R Z7817 u98 98) u116 116),(R Z189 u76 76)⟩,⟨Z1112,Z5513,Z1112,Z1112⟩,⟨(R u7 Z1993 7),(R Z6094 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 (R u91 Z3059 91) 121),Z6897,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨Z444,(R Z4839 u76 76),Z444,Z444⟩,⟨Z1328,(R Z5677 u107 107),Z1328,Z1328⟩,⟨Z2248,(R Z6272 u77 77),Z2248,Z2248⟩,⟨Z3471,(R Z7118 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R (R Z700 u77 77) u110 110),Z4971,(R (R Z700 u77 77) u110 110),(R (R Z700 u77 77) u110 110)⟩,⟨(R u91 Z1580 91),Z5776,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u57 Z2509 57),Z6460,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨(R Z3996 u76 76),(R (R Z7395 u77 77) u116 116),(R Z3996 u76 76),(R Z3996 u76 76)⟩⟩,⟨⟨(R u84 Z902 84),(R (R Z5297 u63 63) u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1815 u107 107),(R (R (R Z5865 u63 63) u117 117) u127 127),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u126 Z2813 126),(R Z6704 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R (R Z4312 u63 63) u127 127),(R Z7646 u28 28),(R (R Z4312 u63 63) u127 127),(R (R Z4312 u63 63) u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4392,Z7654,(R u1 Z6 1)⟩,⟨Z907,Z5305,Z907,Z907⟩,⟨Z1820,(R (R (R Z5870 u63 63) u117 117) u127 127),Z1820,Z1820⟩,⟨Z2825,(R Z6723 u98 98),Z2825,Z2825⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4659 u117 117),Z7837,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1121,Z5521,Z1121,Z1121⟩,⟨(R u71 Z2018 71),Z6114,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z6911,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z454,(R Z4847 u76 76),Z454,Z454⟩,⟨Z1339,(R Z5689 u117 117),Z1339,Z1339⟩,⟨Z2253,Z6294,Z2253,Z2253⟩,⟨Z3491,(R Z7131 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u71 Z736 71),Z5002,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u91 Z1590 91),(R (R Z5782 u63 63) u127 127),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 Z2541 121),Z6484,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨(R (R Z4016 u76 76) u107 107),Z7428,(R (R Z4016 u76 76) u107 107),(R (R Z4016 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4455 u117 117),(R Z7705 u98 98),(R u65 Z26 65)⟩,⟨(R u84 Z998 84),Z5355,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1853,Z5984,Z1853,Z1853⟩,⟨Z2885,Z6823,Z2885,Z2885⟩⟩,⟨⟨Z293,(R Z4711 u117 117),Z293,Z293⟩,⟨(R u71 Z1175 71),Z5570,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u40 Z2051 40),Z6160,(R u40 Z2051 40),(R u40 Z2051 40)⟩,⟨Z3320,Z6965,Z3320,Z3320⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4870 u76 76) u107 107),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u91 Z1390 91),(R Z5708 u107 107),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z6342 u116 116),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3550,Z7221,Z3550,Z3550⟩⟩,⟨⟨Z787,(R Z5038 u117 117),Z787,Z787⟩,⟨(R Z1654 u128 128),(R Z5805 u107 107),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2613,(R Z6528 u116 116),Z2613,Z2613⟩,⟨Z4084,(R Z7491 u28 28),Z4084,Z4084⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4548,(R (R Z7747 u28 28) u98 98),(R u1 Z42 1)⟩,⟨Z1032,(R Z5382 u107 107),Z1032,Z1032⟩,⟨Z1899,Z6020,Z1899,Z1899⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z6857 u98 98),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4748 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1222,(R (R Z5616 u63 63) u127 127),Z1222,Z1222⟩,⟨Z2136,Z6192,Z2136,Z2136⟩,⟨Z3375,Z7023,Z3375,Z3375⟩⟩,⟨⟨Z557,(R Z4892 u76 76),Z557,Z557⟩,⟨Z1459,(R (R Z5742 u63 63) u127 127),Z1459,Z1459⟩,⟨Z2401,Z6380,Z2401,Z2401⟩,⟨Z3647,(R Z7281 u116 116),Z3647,Z3647⟩⟩,⟨⟨(R u1 Z819 1),(R Z5204 u117 117),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1718,(R (R Z5831 u63 63) u127 127),Z1718,Z1718⟩,⟨(R Z2661 u116 116),Z6578,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z4216,Z7556,Z4216,Z4216⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4617 u63 63) u107 107) u127 127),(R Z7770 u98 98),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1082,Z5405,Z1082,Z1082⟩,⟨(R (R (R Z1972 u98 98) u104 104) u110 110),Z6058,(R (R (R Z1972 u98 98) u104 104) u110 110),(R (R (R Z1972 u98 98) u104 104) u110 110)⟩,⟨(R u121 Z2964 121),(R Z6885 u77 77),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4796 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5660,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2204,(R Z6236 u77 77),Z2204,Z2204⟩,⟨Z3425,Z7076,Z3425,Z3425⟩⟩,⟨⟨Z654,(R Z4933 u117 117),Z654,Z654⟩,⟨(R u126 Z1541 126),Z5761,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2461,Z6424,Z2461,Z2461⟩,⟨Z3818,(R Z7347 u77 77),Z3818,Z3818⟩⟩,⟨⟨Z882,(R Z5273 u117 117),Z882,Z882⟩,⟨Z1779,(R (R Z5852 u63 63) u127 127),Z1779,Z1779⟩,⟨(R Z2691 u20 20),(R Z6648 u116 116),(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨Z4276,Z7612,Z4276,Z4276⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4405 u117 117),Z7672,(R u1 Z13 1)⟩,⟨Z915,Z5310,Z915,Z915⟩,⟨(R u40 Z1824 40),Z5956,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R (R Z2849 u23 23) u63 63),Z6742,(R (R Z2849 u23 23) u63 63),(R (R Z2849 u23 23) u63 63)⟩⟩,⟨⟨Z265,(R (R Z4672 u63 63) u127 127),(R Z7851 u116 116),Z265⟩,⟨Z1126,(R (R Z5541 u63 63) u127 127),Z1126,Z1126⟩,⟨(R u71 Z2023 71),Z6126,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3123 u116 116) u128 128),(R (R Z6922 u28 28) u77 77),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z462,(R Z4856 u76 76),Z462,Z462⟩,⟨(R u91 Z1372 91),(R Z5694 u117 117),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2257,Z6302,Z2257,Z2257⟩,⟨Z3503,(R Z7136 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z749 71),Z5015,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1614,(R (R Z5787 u63 63) u127 127),Z1614,Z1614⟩,⟨(R Z2556 u117 117),(R Z6494 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨(R Z4032 u76 76),(R Z7449 u28 28),(R Z4032 u76 76),(R Z4032 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4480 u107 107),(R Z7721 u116 116),(R u65 Z30 65)⟩,⟨(R u84 Z1004 84),(R Z5369 u117 117),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z1868 u98 98) u116 116),(R Z5992 u28 28),(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨Z2908,Z6832,Z2908,Z2908⟩⟩,⟨⟨Z297,(R (R (R Z4720 u63 63) u117 117) u127 127),Z297,Z297⟩,⟨(R (R (R Z1203 u8 8) u20 20) u23 23),(R Z5577 u117 117),(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R (R Z1203 u8 8) u20 20) u23 23)⟩,⟨(R u40 (R Z2055 u8 8) 40),Z6168,(R u40 (R Z2055 u8 8) 40),(R u40 (R Z2055 u8 8) 40)⟩,⟨Z3325,(R Z6980 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R (R (R (R Z4875 u63 63) u76 76) u107 107) u127 127),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R u91 Z1421 91),(R (R Z5716 u63 63) u127 127),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2308,Z6352,Z2308,Z2308⟩,⟨Z3609,Z7242,Z3609,Z3609⟩⟩,⟨⟨Z799,Z5045,Z799,Z799⟩,⟨(R Z1658 u128 128),(R (R (R Z5810 u63 63) u107 107) u127 127),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2623,(R Z6542 u28 28),Z2623,Z2623⟩,⟨Z4100,(R Z7510 u116 116),Z4100,Z4100⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4560,(R (R Z7752 u28 28) u116 116),(R u65 Z62 65)⟩,⟨(R Z1049 u23 23),(R (R Z5386 u107 107) u117 117),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R Z1920 u117 117),Z6028,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2952 121),Z6863,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4775 u76 76) u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1226 84),(R (R Z5631 u63 63) u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6202 u98 98),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3382,Z7031,Z3382,Z3382⟩⟩,⟨⟨(R (R Z570 u28 28) u140 140),(R Z4896 u76 76),(R (R Z570 u28 28) u140 140),(R (R Z570 u28 28) u140 140)⟩,⟨Z1475,(R Z5748 u117 117),Z1475,Z1475⟩,⟨(R (R Z2425 u15 15) u63 63),(R Z6396 u116 116),(R (R Z2425 u15 15) u63 63),(R (R Z2425 u15 15) u63 63)⟩,⟨Z3663,(R (R Z7297 u28 28) u77 77),Z3663,Z3663⟩⟩,⟨⟨(R u1 Z827 1),Z5224,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1729,Z5835,Z1729,Z1729⟩,⟨Z2665,Z6600,Z2665,Z2665⟩,⟨Z4236,(R Z7578 u28 28),Z4236,Z4236⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z4624,(R Z7785 u116 116),(R (R Z162 u8 8) u20 20)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5410,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1977,Z6068,Z1977,Z1977⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6889,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4822 u76 76) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1288,Z5665,Z1288,Z1288⟩,⟨(R Z2212 u171 171),(R Z6252 u77 77),(R Z2212 u171 171),(R Z2212 u171 171)⟩,⟨Z3441,Z7084,Z3441,Z3441⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z4943 u107 107),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u126 Z1546 126),Z5766,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2487,(R Z6442 u116 116),Z2487,Z2487⟩,⟨Z3854,(R (R (R Z7360 u28 28) u77 77) u116 116),Z3854,Z3854⟩⟩,⟨⟨(R Z888 u20 20),(R (R Z5281 u107 107) u117 117),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1790,(R Z5857 u117 117),Z1790,Z1790⟩,⟨Z2735,(R Z6666 u116 116),Z2735,Z2735⟩,⟨Z4292,(R Z7621 u116 116),Z4292,Z4292⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4420 u63 63) u127 127),Z7677,(R u1 Z17 1)⟩,⟨(R (R (R Z942 u20 20) u23 23) u27 27),Z5334,(R (R (R Z942 u20 20) u23 23) u27 27),(R (R (R Z942 u20 20) u23 23) u27 27)⟩,⟨(R u40 Z1830 40),(R Z5966 u77 77),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R (R Z2872 u117 117) u127 127),Z6761,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R Z270 u8 8),Z4684,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u71 Z1161 71),(R Z5554 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u40 Z2033 40),Z6136,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u126 Z3199 126),(R Z6931 u77 77),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z476,(R Z4861 u76 76),Z476,Z476⟩,⟨(R u91 Z1378 91),Z5700,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2261,(R Z6310 u28 28),Z2261,Z2261⟩,⟨Z3519,Z7160,Z3519,Z3519⟩⟩,⟨⟨Z770,(R (R Z5020 u63 63) u127 127),Z770,Z770⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z5792 u107 107) u117 117),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z6506,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨(R Z4044 u76 76),Z7460,(R Z4044 u76 76),(R Z4044 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4510 u63 63) u127 127),(R Z7732 u116 116),(R u65 Z34 65)⟩,⟨(R u84 Z1013 84),Z5374,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1873,(R Z6000 u98 98),Z1873,Z1873⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),(R Z6841 u28 28),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4730 u63 63) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1208 u8 8) u20 20),(R (R (R Z5583 u63 63) u117 117) u127 127),(R (R Z1208 u8 8) u20 20),(R (R Z1208 u8 8) u20 20)⟩,⟨(R u57 Z2089 57),Z6176,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3351,(R Z6995 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u91 Z531 91),(R Z4883 u76 76),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u91 Z1427 91),(R (R Z5731 u63 63) u127 127),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6360,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3632,(R (R Z7255 u28 28) u116 116),Z3632,Z3632⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z5050 u63 63) u127 127),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u1 Z1672 1),(R (R (R Z5815 u63 63) u107 107) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2631,(R Z6554 u28 28),Z2631,Z2631⟩,⟨Z4112,(R Z7527 u28 28),Z4112,Z4112⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4576 u117 117),(R (R Z7757 u28 28) u116 116),(R u65 Z67 65)⟩,⟨Z1070,Z5391,Z1070,Z1070⟩,⟨Z1924,(R Z6040 u77 77),Z1924,Z1924⟩,⟨(R u121 Z2956 121),Z6871,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4783 u63 63) u76 76) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1235,Z5645,Z1235,Z1235⟩,⟨(R Z2186 u98 98),Z6210,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z3388,Z7047,Z3388,Z3388⟩⟩,⟨⟨Z609,(R (R (R (R Z4900 u63 63) u76 76) u117 117) u127 127),Z609,Z609⟩,⟨(R Z1497 u77 77),(R (R Z5752 u63 63) u127 127),(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨(R (R Z2448 u107 107) u127 127),Z6408,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3694,(R Z7308 u77 77),Z3694,Z3694⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5246 u63 63) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1736,Z5841,Z1736,Z1736⟩,⟨Z2671,(R Z6614 u98 98),Z2671,Z2671⟩,⟨Z4244,(R Z7590 u28 28),Z4244,Z4244⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4636 u117 117),(R (R Z7806 u98 98) u116 116),(R u84 Z179 84)⟩,⟨Z1107,Z5415,Z1107,Z1107⟩,⟨(R u40 (R u7 Z1987 7) 40),Z6080,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u57 Z3032 57),(R Z6893 u98 98),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z436 u77 77),(R Z4836 u76 76),(R Z436 u77 77),(R Z436 u77 77)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5673 u107 107),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2245,(R (R Z6264 u77 77) u98 98),Z2245,Z2245⟩,⟨Z3447,Z7101,Z3447,Z3447⟩⟩,⟨⟨Z690,Z4950,Z690,Z690⟩,⟨(R (R (R Z1577 u15 15) u23 23) u63 63),(R (R Z5773 u63 63) u127 127),(R (R (R Z1577 u15 15) u23 23) u63 63),(R (R (R Z1577 u15 15) u23 23) u63 63)⟩,⟨(R (R Z2505 u104 104) u128 128),Z6450,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨(R Z3976 u76 76),(R Z7385 u77 77),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩,⟨⟨Z895,(R (R Z5291 u63 63) u127 127),Z895,Z895⟩,⟨Z1797,(R (R Z5862 u63 63) u127 127),Z1797,Z1797⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z6694 u116 116),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨Z4304,(R Z7633 u28 28),Z4304,Z4304⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4437,(R Z7693 u28 28),(R u65 Z22 65)⟩,⟨(R u84 Z950 84),(R (R Z5351 u63 63) u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1834,Z5974,Z1834,Z1834⟩,⟨(R Z2876 u127 127),Z6787,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z289,(R Z4695 u117 117),Z289,Z289⟩,⟨(R u71 Z1169 71),Z5561,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u40 Z2041 40),Z6144,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R (R u126 (R Z3210 u110 110) 126) u128 128),Z6942,(R (R u126 (R Z3210 u110 110) 126) u128 128),(R (R u126 (R Z3210 u110 110) 126) u128 128)⟩⟩,⟨⟨Z486,(R Z4865 u76 76),Z486,Z486⟩,⟨(R u91 Z1386 91),(R (R (R Z5704 u63 63) u117 117) u127 127),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2280,(R Z6320 u98 98),Z2280,Z2280⟩,⟨Z3545,(R Z7192 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R (R Z779 u8 8) u15 15),(R (R (R Z5028 u63 63) u107 107) u127 127),(R (R Z779 u8 8) u15 15),(R (R Z779 u8 8) u15 15)⟩,⟨Z1638,(R (R Z5798 u107 107) u117 117),Z1638,Z1638⟩,⟨(R Z2608 u116 116),Z6518,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z4068,(R Z7477 u116 116),Z4068,Z4068⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4536,(R (R Z7742 u28 28) u98 98),(R u1 Z38 1)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5378 u117 117),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1893,Z6008,Z1893,Z1893⟩,⟨(R u57 Z2941 57),(R (R Z6846 u28 28) u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4740 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1215 84),(R (R Z5597 u63 63) u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u121 Z2119 121),Z6184,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3357,(R Z7000 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z550,(R (R (R Z4888 u63 63) u76 76) u127 127),Z550,Z550⟩,⟨(R u84 Z1435 84),Z5738,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2344 u77 77) u110 110),Z6368,(R (R Z2344 u77 77) u110 110),(R (R Z2344 u77 77) u110 110)⟩,⟨Z3641,Z7272,Z3641,Z3641⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z5055 u63 63) u127 127),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u65 Z1701 65),(R (R Z5822 u63 63) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2656,(R Z6566 u28 28),Z2656,Z2656⟩,⟨Z4200,Z7533,Z4200,Z4200⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4588 u63 63) u127 127),(R Z7765 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1075 u117 117),Z5401,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u40 Z1937 40),Z6050,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u121 Z2960 121),(R Z6879 u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4792 u76 76),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u121 Z1268 121),(R (R Z5651 u63 63) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2196,(R Z6226 u116 116),Z2196,Z2196⟩,⟨Z3415,(R Z7064 u77 77),Z3415,Z3415⟩⟩,⟨⟨(R Z623 u15 15),Z4921,(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R u126 Z1533 126),(R (R Z5757 u107 107) u117 117),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6416,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3756,(R (R Z7335 u77 77) u98 98),Z3756,Z3756⟩⟩,⟨⟨Z859,Z5266,Z859,Z859⟩,⟨Z1770,(R Z5848 u117 117),Z1770,Z1770⟩,⟨Z2678,Z6632,Z2678,Z2678⟩,⟨Z4260,(R (R Z7595 u28 28) u116 116),Z4260,Z4260⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4648 u63 63) u127 127),(R Z7828 u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1114,(R Z5517 u117 117),Z1114,Z1114⟩,⟨(R u7 Z1995 7),(R Z6096 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3071,Z6898,Z3071,Z3071⟩⟩,⟨⟨Z446,(R (R Z4840 u76 76) u107 107),Z446,Z446⟩,⟨Z1331,(R Z5678 u107 107),Z1331,Z1331⟩,⟨Z2249,(R Z6284 u77 77),Z2249,Z2249⟩,⟨Z3472,Z7122,Z3472,Z3472⟩⟩,⟨⟨(R (R Z701 u77 77) u110 110),Z4983,(R (R Z701 u77 77) u110 110),(R (R Z701 u77 77) u110 110)⟩,⟨Z1581,Z5777,Z1581,Z1581⟩,⟨(R u57 Z2512 57),(R Z6464 u98 98),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨(R Z4000 u76 76),Z7405,(R Z4000 u76 76),(R Z4000 u76 76)⟩⟩,⟨⟨(R u84 Z903 84),(R Z5299 u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1816 u107 107),Z5866,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u126 Z2815 126),Z6708,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z4372,(R Z7648 u28 28),Z4372,Z4372⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41481 ok41481)
