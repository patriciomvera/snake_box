import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s29296 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1026937269984591896) (lf 57349) (lf 57349)) (node (lf 125906229436549) (lf 918839882200645686) (lf 125906229436549) (lf 125906229436549)) (node (lf 5167996941) (lf 9150593986731289870426) (lf 5167996941) (lf 5167996941)) (node (lf 2056429) (lf 76972793430028) (lf 2056429) (lf 2056429))) (node (node (lf 42333143932933) (lf 9150449837458353291292) (lf 42333143932933) (lf 42333143932933)) (node (lf 16040452263) (lf 8265006138411358617658) (lf 16040452263) (lf 16040452263)) (node (lf 66526963769369) (lf 137998105378828) (lf 66526963769369) (lf 66526963769369)) (node (lf 3309873) (lf 108858631045140) (lf 3309873) (lf 3309873))) (node (node (lf 14161207443) (lf 1008916279237279788) (lf 14161207443) (lf 14161207443)) (node (lf 4161232946) (lf 8412724209487914467392) (lf 4161232946) (lf 4161232946)) (node (lf 57181383442468) (lf 1130514568150859812) (lf 57181383442468) (lf 57181383442468)) (node (lf 954862086109429812) (lf 855775195645329446) (lf 954862086109429812) (lf 954862086109429812))) (node (node (lf 12819112095) (lf 8412580087702768582708) (lf 12819112095) (lf 12819112095)) (node (lf 125907840311491) (lf 981896876067078220) (lf 125907840311491) (lf 125907840311491)) (node (lf 131957436235950) (lf 1130514569895690302) (lf 131957436235950) (lf 131957436235950)) (lf 774704900767711256))) (node (node (node (lf 1335429) (lf 1035951066443415576) (lf 1335429) (lf 1335429)) (node (lf 12416589989) (lf 131954818023478) (lf 12416589989) (lf 12416589989)) (node (lf 909391) (lf 1035953265735155812) (lf 909391) (lf 909391)) (node (lf 3227913) (lf 891789696731267084) (lf 3227913) (lf 3227913))) (node (node (lf 918828892453732493) (lf 10469851164) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12953460911) (lf 8855392020763685584954) (lf 12953460911) (lf 12953460911)) (node (lf 6308978770) (lf 138001460477972) (lf 6308978770) (lf 6308978770)) (node (lf 3244363) (lf 972878684648833046) (lf 3244363) (lf 3244363))) (node (node (lf 84022336846697872777953286) (lf 8855392013067104190508) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105565935583406) (lf 14228717652) (lf 105565935583406) (lf 105565935583406)) (node (lf 4353927054535982596134) (lf 1130514568285077542) (lf 4353927054535982596134) (lf 4353927054535982596134)) (node (lf 102261695397899) (lf 972878686393663536) (lf 102261695397899) (lf 102261695397899))) (node (node (lf 53330676293649) (lf 8412634130898297126964) (lf 53330676293649) (lf 53330676293649)) (node (lf 8412670172895966150788) (lf 123159530176596) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16175169712) (lf 134703731245130) (lf 16175169712) (lf 16175169712)) (lf 11543085080))) (node (node (node (lf 4630618117) (lf 774704904928591900) (lf 4630618117) (lf 4630618117)) (node (lf 1417261) (lf 1117009263874179126) (lf 1417261) (lf 1417261)) (node (lf 1513262256589733904) (lf 1130491476527284232) (lf 1513262256589733904) (lf 1513262256589733904)) (node (lf 3178773) (lf 855760901994168332) (lf 3178773) (lf 3178773))) (node (node (lf 1695889) (lf 7822230229749414133804) (lf 1695889) (lf 1695889)) (node (lf 3557187619) (lf 9150620990736868098106) (lf 3557187619) (lf 3557187619)) (node (lf 123160269373646) (lf 1130500273559961622) (lf 123160269373646) (lf 123160269373646)) (node (lf 3228009) (lf 891800694129475616) (lf 3228009) (lf 3228009))) (node (node (lf 48929945329673) (lf 9150593961442522431532) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115624272032) (lf 1035947774485250138) (lf 106115624272032) (lf 106115624272032)) (node (lf 66528037642343) (lf 16845176874) (lf 66528037642343) (lf 66528037642343)) (node (lf 14228185172) (lf 999907981276201030) (lf 14228185172) (lf 14228185172))) (node (node (lf 1008911880453062800) (lf 12080463924) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1035941177349128326) (lf 9150611997831264501844) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2056419) (lf 972852292208459784) (lf 2056419) (lf 2056419)) (lf 105557411676184))) (node (node (node (lf 1237127) (lf 109961632202780) (lf 1237127) (lf 1237127)) (node (lf 1062946280693858444) (lf 123152416636982) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1744981) (lf 134699302060040) (lf 1744981) (lf 1744981)) (node (lf 3178789) (lf 972868784883023892) (lf 3178789) (lf 3178789))) (node (node (lf 3288604689) (lf 1026915279751790636) (lf 3288604689) (lf 3288604689)) (node (lf 101716973740197) (lf 8412670166292385923136) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709958062240) (lf 1130512368859136032) (lf 123709958062240) (lf 123709958062240)) (node (lf 125351036649483) (lf 855774096133701668) (lf 125351036649483) (lf 125351036649483))) (node (node (lf 18143888187405) (lf 981883680853508148) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161633475) (lf 116561923440716) (lf 14161633475) (lf 14161633475)) (node (lf 1957999) (lf 1103512762401538096) (lf 1957999) (lf 1957999)) (node (lf 16107233392) (lf 891817186803892286) (lf 16107233392) (lf 16107233392))) (node (node (lf 55528894275589) (lf 8855473082258443518004) (lf 55528894275589) (lf 55528894275589)) (node (lf 58829979639883) (lf 131956428636256) (lf 58829979639883) (lf 58829979639883)) (node (lf 7986798647) (lf 8191210127429340741640) (lf 7986798647) (lf 7986798647)) (lf 1008911876090232856)))) (node (node (node (node (lf 548869) (lf 1117009263874179096) (lf 548869) (lf 548869)) (node (lf 10847144907794593103878) (lf 1008911876090232886) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 130305886871749) (lf 1035947768177016922) (lf 130305886871749) (lf 130305886871749)) (node (lf 7919747166) (lf 6493929530858903093260) (lf 7919747166) (lf 7919747166))) (node (node (lf 81000834017446539126980612) (lf 9150503880653881835548) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 35737416622125) (lf 9150449853951027707962) (lf 35737416622125) (lf 35737416622125)) (node (lf 123709622493385) (lf 134700912082964) (lf 123709622493385) (lf 123709622493385)) (node (lf 3195205) (lf 828750302432985110) (lf 3195205) (lf 3195205))) (node (node (lf 46731190509587) (lf 112161729380396) (lf 46731190509587) (lf 46731190509587)) (node (lf 137451705688242) (lf 9150611986836148224064) (lf 137451705688242) (lf 137451705688242)) (node (lf 130307497435301) (lf 137999715991588) (lf 130307497435301) (lf 130307497435301)) (node (lf 1026919677798285319) (lf 104465953177642) (lf 1026919677798285319) (lf 1026919677798285319))) (node (node (lf 1826975) (lf 13423247412) (lf 1826975) (lf 1826975)) (node (lf 112713432342661) (lf 8855446073854818779212) (lf 112713432342661) (lf 112713432342661)) (node (lf 131407076245678) (lf 1103512763341062206) (lf 131407076245678) (lf 131407076245678)) (lf 109961631989784))) (node (node (node (lf 1597575) (lf 1080989262411497496) (lf 1597575) (lf 1597575)) (node (lf 101166882275492) (lf 981896874993221686) (lf 101166882275492) (lf 101166882275492)) (node (lf 6375989319) (lf 1117018059967381604) (lf 6375989319) (lf 6375989319)) (node (lf 3178765) (lf 1071933684510441484) (lf 3178765) (lf 3178765))) (node (node (lf 253969) (lf 8412724189696705167388) (lf 253969) (lf 253969)) (node (lf 11879686289) (lf 125356808634426) (lf 11879686289) (lf 11879686289)) (node (lf 14967070931) (lf 138002265882644) (lf 14967070931) (lf 14967070931)) (node (lf 3260753) (lf 7453367393773962166294) (lf 3260753) (lf 3260753))) (node (node (lf 86871553228934) (lf 126455380754476) (lf 86871553228934) (lf 86871553228934)) (node (lf 105015844126878) (lf 1035944475950366804) (lf 105015844126878) (lf 105015844126878)) (node (lf 135805726941383) (lf 137999850209318) (lf 135805726941383) (lf 135805726941383)) (node (lf 12886007872) (lf 972874283515314224) (lf 12886007872) (lf 12886007872))) (node (node (lf 87046201075363972919787536) (lf 116560312827956) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 12027736546106338197510) (lf 131955623329876) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 811091) (lf 1130534363252768862) (lf 811091) (lf 811091)) (lf 1080958476085461016))) (node (node (node (lf 9463472261) (lf 7084360458003596869660) (lf 9463472261) (lf 9463472261)) (node (lf 26941055082509) (lf 15435874358) (lf 26941055082509) (lf 26941055082509)) (node (lf 1513271053890715664) (lf 1103478674856214536) (lf 1513271053890715664) (lf 1513271053890715664)) (node (lf 3326229) (lf 101165807435796) (lf 3326229) (lf 3326229))) (node (node (lf 1433759) (lf 8412526040109193527340) (lf 1433759) (lf 1433759)) (node (lf 12550840499) (lf 954873085050912832) (lf 12550840499) (lf 12550840499)) (node (lf 123160269275294) (lf 1130514567211335702) (lf 123160269275294) (lf 123160269275294)) (node (lf 3285391) (lf 101166075953188) (lf 3285391) (lf 3285391))) (node (node (lf 14698143901) (lf 9150611975841031946284) (lf 14698143901) (lf 14698143901)) (node (lf 1597507) (lf 1080987069293920352) (lf 1597507) (lf 1597507)) (node (lf 61030076604459) (lf 1103486374122078256) (lf 61030076604459) (lf 61030076604459)) (node (lf 1008922871206674443) (lf 999917876880851032) (lf 1008922871206674443) (lf 1008922871206674443))) (node (node (lf 2886000675) (lf 8412697181293080428596) (lf 2886000675) (lf 2886000675)) (node (lf 119310502109321) (lf 1080980466318524500) (lf 119310502109321) (lf 119310502109321)) (node (lf 1728691) (lf 828750301493461000) (lf 1728691) (lf 1728691)) (lf 119852807667736))) (node (node (node (lf 9739988966106397196292) (lf 981870486713974812) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 4228259887) (lf 125351439925302) (lf 4228259887) (lf 4228259887)) (node (lf 48384216547396) (lf 137998104690700) (lf 48384216547396) (lf 48384216547396)) (node (lf 3211559) (lf 111055640805396) (lf 3211559) (lf 3211559))) (node (node (lf 10805715085) (lf 7822257251347178405932) (lf 10805715085) (lf 10805715085)) (node (lf 134152768102564) (lf 119859653066816) (lf 134152768102564) (lf 134152768102564)) (node (lf 7181475939) (lf 137999447556128) (lf 7181475939) (lf 7181475939)) (node (lf 954848891969896476) (lf 101166210170918) (lf 954848891969896476) (lf 954848891969896476))) (node (node (lf 17594132365324) (lf 1116991671687888948) (lf 17594132365324) (lf 17594132365324)) (node (lf 46734412128323) (lf 8486457149184428113996) (lf 46734412128323) (lf 46734412128323)) (node (lf 62129856929839) (lf 134703329247300) (lf 62129856929839) (lf 62129856929839)) (node (lf 16643981323) (lf 909831585313407038) (lf 16643981323) (lf 16643981323))) (node (node (lf 11611185315) (lf 109963645501494) (lf 11611185315) (lf 11611185315)) (node (lf 99740291233317385788735498) (lf 131956697071716) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66528440295513) (lf 720652908340871180) (lf 66528440295513) (lf 66528440295513)) (lf 126457259802648)))) (node (node (node (node (lf 286731) (lf 15435874328) (lf 286731) (lf 286731)) (node (lf 15503581351) (lf 1116998268757737526) (lf 15503581351) (lf 15503581351)) (node (lf 129756131049668) (lf 9150666044325327929434) (lf 129756131049668) (lf 129756131049668)) (node (lf 3187075) (lf 738667307521572876) (lf 3187075) (lf 3187075))) (node (node (lf 112711552868493) (lf 8486457122796149047324) (lf 112711552868493) (lf 112711552868493)) (node (lf 62126769446929) (lf 1008916280176803898) (lf 62126769446929) (lf 62126769446929)) (node (lf 1117015867454554312) (lf 134701314785300) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3162439) (lf 6493992586751244533782) (lf 3162439) (lf 3162439))) (node (node (lf 46732801155093) (lf 8486421102795223040044) (lf 46732801155093) (lf 46732801155093)) (node (lf 4362592315) (lf 1080969471202246720) (lf 4362592315) (lf 4362592315)) (node (lf 1099008066820014244) (lf 1103478676869480486) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 112155286749195) (lf 891817184522125354) (lf 112155286749195) (lf 112155286749195))) (node (node (lf 1318945) (lf 1035937877538422836) (lf 1318945) (lf 1318945)) (node (lf 125908377247941) (lf 8855464088253328293964) (lf 125908377247941) (lf 125908377247941)) (node (lf 7584210993) (lf 134703328591940) (lf 7584210993) (lf 7584210993)) (lf 1026906483658555416))) (node (node (node (lf 873787397950718084) (lf 136347495776280) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 101166882259080) (lf 1117004865827602486) (lf 101166882259080) (lf 101166882259080)) (node (lf 14966972619) (lf 9150666050922397696102) (lf 14966972619) (lf 14966972619)) (node (lf 3293453) (lf 882806691430170636) (lf 3293453) (lf 3293453))) (node (node (lf 647179) (lf 1026906484061798428) (lf 647179) (lf 647179)) (node (lf 12953460881) (lf 981886980462428218) (lf 12953460881) (lf 12953460881)) (node (lf 1826911) (lf 16845176852) (lf 1826911) (lf 1826911)) (node (lf 3227993) (lf 828753601639006240) (lf 3227993) (lf 3227993))) (node (node (lf 18143619768341) (lf 8265123224305089069100) (lf 18143619768341) (lf 18143619768341)) (node (lf 4362584096) (lf 14631370842) (lf 4362584096) (lf 4362584096)) (node (lf 1108016365720846534) (lf 138000520839210) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 1638535) (lf 891817192172601406) (lf 1638535) (lf 1638535))) (node (node (lf 123705863938193) (lf 8486457135990288580660) (lf 123705863938193) (lf 123705863938193)) (node (lf 113812943986883) (lf 981901274113589332) (lf 113812943986883) (lf 113812943986883)) (node (lf 2023669) (lf 6051162634893771505672) (lf 2023669) (lf 2023669)) (lf 12080021528))) (node (node (node (lf 13221601413) (lf 8043591149838238384156) (lf 13221601413) (lf 13221601413)) (node (lf 26391299260428) (lf 1008926169741606966) (lf 26391299260428) (lf 26391299260428)) (node (lf 5704933395) (lf 1130507969201946632) (lf 5704933395) (lf 5704933395)) (node (lf 3277079) (lf 90162772344852) (lf 3277079) (lf 3277079))) (node (node (lf 1187857) (lf 837764092583657516) (lf 1187857) (lf 1187857)) (node (lf 12550824083) (lf 1026930679088971840) (lf 12550824083) (lf 12550824083)) (node (lf 53332690018337) (lf 1130493677161185312) (lf 53332690018337) (lf 53332690018337)) (node (lf 3187075) (lf 999889283538305060) (lf 3187075) (lf 3187075))) (node (node (lf 14698373279) (lf 1080958476085968940) (lf 14698373279) (lf 14698373279)) (node (lf 5570617411) (lf 1080989268317175908) (lf 5570617411) (lf 5570617411)) (node (lf 58830449360938) (lf 1130512369932877872) (lf 58830449360938) (lf 58830449360938)) (node (lf 1117009263874179079) (lf 130854232637544) (lf 1117009263874179079) (lf 1117009263874179079))) (node (node (lf 12013854883) (lf 8412724202890844700724) (lf 12013854883) (lf 12013854883)) (node (lf 118760746303624) (lf 125358956118106) (lf 118760746303624) (lf 118760746303624)) (node (lf 2007253) (lf 6493992579054663139336) (lf 2007253) (lf 2007253)) (lf 131948911968280))) (node (node (node (lf 1188963496839159814) (lf 1080949679992520732) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 7449468971) (lf 1117019159478976566) (lf 7449468971) (lf 7449468971)) (node (lf 1098997070630109380) (lf 1130494775330652172) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3326247) (lf 12348882964) (lf 3326247) (lf 3326247))) (node (node (lf 11879587985) (lf 900825490133614636) (lf 11879587985) (lf 11879587985)) (node (lf 531454995955236886) (lf 12885770304) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 15369789603) (lf 137999715483684) (lf 15369789603) (lf 15369789603)) (node (lf 11543085067) (lf 891813892429758502) (lf 11543085067) (lf 11543085067))) (node (node (lf 2214846487) (lf 8264979113515059462196) (lf 2214846487) (lf 2214846487)) (node (lf 11953868503918561476612) (lf 119860458373196) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7449960527) (lf 138002266783818) (lf 7449960527) (lf 7449960527)) (node (lf 1026943867054456843) (lf 8781650082664010203198) (lf 1026943867054456843) (lf 1026943867054456843))) (node (node (lf 125906229436579) (lf 981886979388424246) (lf 125906229436579) (lf 125906229436579)) (node (lf 120410416439491) (lf 136354877866086) (lf 120410416439491) (lf 120410416439491)) (node (lf 8121024600) (lf 792710503452540940) (lf 8121024600) (lf 8121024600)) (lf 1008918473160097816)))) (node (node (node (node (lf 548899) (lf 1008926169741606936) (lf 548899) (lf 548899)) (node (lf 11208532105) (lf 123158724870198) (lf 11208532105) (lf 11208532105)) (node (lf 1695823) (lf 8855473106447699329120) (lf 1695823) (lf 1695823)) (node (lf 3318163) (lf 828753600296828940) (lf 3318163) (lf 3318163))) (node (node (lf 112711552966797) (lf 119857237147676) (lf 112711552966797) (lf 112711552966797)) (node (lf 11216124835161333678096) (lf 8486421110491804434490) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 136354476007624) (lf 138000520839188) (lf 136354476007624) (lf 136354476007624)) (node (lf 3293511) (lf 792716001010860054) (lf 3293511) (lf 3293511))) (node (node (lf 46732801122309) (lf 8265096202707324796972) (lf 46732801122309) (lf 46732801122309)) (node (lf 4228341815) (lf 13691846732) (lf 4228341815) (lf 4228341815)) (node (lf 65427989127239) (lf 1103486373450989606) (lf 65427989127239) (lf 65427989127239)) (node (lf 109963646132282) (lf 909834881834975274) (lf 109963646132282) (lf 109963646132282))) (node (node (lf 53328528777241) (lf 7822338320538517733428) (lf 53328528777241) (lf 53328528777241)) (node (lf 8412670172896167502018) (lf 9150621000632472748108) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16175186156) (lf 138001997692998) (lf 16175186156) (lf 16175186156)) (lf 810742494416699416))) (node (node (node (lf 2483101701) (lf 7527046286976412385308) (lf 2483101701) (lf 2483101701)) (node (lf 58827831877675) (lf 1026937269984591926) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040845519) (lf 137997836255240) (lf 16040845519) (lf 16040845519)) (node (lf 3244303) (lf 7231979437793722482700) (lf 3244303) (lf 3244303))) (node (node (lf 81605370723245044590002182) (lf 810742494550982700) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8855301943827497320592) (lf 8855464078357723643962) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6510338079) (lf 1130493676490096662) (lf 6510338079) (lf 6510338079)) (node (lf 3318163) (lf 972878685319921696) (lf 3318163) (lf 3318163))) (node (node (lf 48930482233367) (lf 9150566939844758159404) (lf 48930482233367) (lf 48930482233367)) (node (lf 106115691389089) (lf 1638506) (lf 106115691389089) (lf 106115691389089)) (node (lf 1108016365720617126) (lf 138001997414442) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 1008918475777507404) (lf 1071961177267748926) (lf 1008918475777507404) (lf 1008918475777507404))) (node (node (lf 1008894837821505680) (lf 119858847760436) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 927851487757353094) (lf 8855446078252865290324) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 2056439) (lf 7453115184498247565320) (lf 2056439) (lf 2056439)) (lf 1035926877187244056))) (node (node (node (lf 188423) (lf 810733701947621404) (lf 188423) (lf 188423)) (node (lf 96768634421388) (lf 1080983764853276726) (lf 96768634421388) (lf 96768634421388)) (node (lf 14295916739) (lf 1103492968507588616) (lf 14295916739) (lf 14295916739)) (node (lf 3211553) (lf 999889283538255892) (lf 3211553) (lf 3211553))) (node (node (lf 139277) (lf 954857684640120876) (lf 139277) (lf 139277)) (node (lf 3557179428) (lf 8412634137495366893632) (lf 3557179428) (lf 3557179428)) (node (lf 123710025179297) (lf 1130500274231050272) (lf 123710025179297) (lf 123710025179297)) (node (lf 13422878744) (lf 972878685588357156) (lf 13422878744) (lf 13422878744))) (node (node (lf 119859250970780) (lf 864790088797044788) (lf 119859250970780) (lf 119859250970780)) (node (lf 15235326147) (lf 1117019164847833190) (lf 15235326147) (lf 15235326147)) (node (lf 15906676941) (lf 1103503966308384816) (lf 15906676941) (lf 15906676941)) (node (lf 15033171979) (lf 8781532989073698357310) (lf 15033171979) (lf 15033171979))) (node (node (lf 29140078338083) (lf 9150593965840568942644) (lf 29140078338083) (lf 29140078338083)) (node (lf 50032947060803) (lf 136354072559706) (lf 50032947060803) (lf 50032947060803)) (node (lf 8121147495) (lf 909801896485928968) (lf 8121147495) (lf 8121147495)) (lf 102261695397912))) (node (node (node (lf 106507) (lf 105563585773596) (lf 106507) (lf 106507)) (node (lf 11879702695) (lf 900825491073138746) (lf 11879702695) (lf 11879702695)) (node (lf 1777753) (lf 1130500272888872972) (lf 1777753) (lf 1777753)) (node (lf 3309867) (lf 972881979022753812) (lf 3309867) (lf 3309867))) (node (node (lf 5570207763) (lf 8412580083304722071596) (lf 5570207763) (lf 5570207763)) (node (lf 16711688377) (lf 8412697187890150195264) (lf 16711688377) (lf 16711688377)) (node (lf 57731139264581) (lf 138001058660388) (lf 57731139264581) (lf 57731139264581)) (node (lf 1116987273641295879) (lf 101166210678822) (lf 1116987273641295879) (lf 1116987273641295879))) (node (node (lf 6375596055) (lf 7822284277342989189172) (lf 6375596055) (lf 6375596055)) (node (lf 112713432342723) (lf 13691076684) (lf 112713432342723) (lf 112713432342723)) (node (lf 110620845065368920025317422) (lf 16443179112) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 1117015861950873696) (lf 8781650096957661364312) (lf 1117015861950873696) (lf 1117015861950873696))) (node (node (lf 12148056197) (lf 102261695397942) (lf 12148056197) (lf 12148056197)) (node (lf 119860459299010) (lf 8412724223781565628506) (lf 119860459299010) (lf 119860459299010)) (node (lf 1121531563521802424) (lf 891789696731086860) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 1117004865827602456))))) (node (node (node (node (node (lf 90117) (lf 1035944469373550616) (lf 90117) (lf 90117)) (node (lf 8412526040113556504708) (lf 954868679756480566) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 42336231399437) (lf 8486529214475047567450) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007277) (lf 1071933684510261260) (lf 2007277) (lf 2007277))) (node (node (lf 42334217805837) (lf 13423050780) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040583343) (lf 8412580091001303466042) (lf 16040583343) (lf 16040583343)) (node (lf 1549291054346960920) (lf 1130534357749841932) (lf 1549291054346960920) (lf 1549291054346960920)) (node (lf 3326257) (lf 999917870841004052) (lf 3326257) (lf 3326257))) (node (node (lf 1466515) (lf 1035937877001551916) (lf 1466515) (lf 1466515)) (node (lf 4161232938) (lf 8486511185782886891584) (lf 4161232938) (lf 4161232938)) (node (lf 55531914428452) (lf 1103500666968145956) (lf 55531914428452) (lf 55531914428452)) (node (lf 12080701492) (lf 101166881308714) (lf 12080701492) (lf 12080701492))) (node (node (lf 14966595743) (lf 9150449850652492824628) (lf 14966595743) (lf 14966595743)) (node (lf 125908377182403) (lf 9150566957436944203852) (lf 125908377182403) (lf 125908377182403)) (node (lf 1080995317645164718) (lf 1130522266477199422) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 810733698323546136))) (node (node (node (lf 1597573) (lf 123152416636952) (lf 1597573) (lf 1597573)) (node (lf 11879620745) (lf 136352864600118) (lf 11879620745) (lf 11879620745)) (node (lf 5302214727) (lf 8855473108646722584676) (lf 5302214727) (lf 5302214727)) (node (lf 3260681) (lf 909804095509184524) (lf 3260681) (lf 3260681))) (node (node (lf 918828892453707908) (lf 131951865233436) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16174686383) (lf 9150539925943575281722) (lf 16174686383) (lf 16174686383)) (node (lf 6308978762) (lf 134703328296980) (lf 6308978762) (lf 6308978762)) (node (lf 3178833) (lf 999900282413105174) (lf 3178833) (lf 3178833))) (node (node (lf 10256524826167014998022) (lf 9150539918246993887276) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 105565935583390) (lf 981901280421822548) (lf 105565935583390) (lf 105565935583390)) (node (lf 131407143526599) (lf 1103503965637296166) (lf 131407143526599) (lf 131407143526599)) (node (lf 109964048785472) (lf 101166881767472) (lf 109964048785472) (lf 109964048785472))) (node (node (lf 87045020344130017658339344) (lf 8486421107193269551156) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 8412670172896167501956) (lf 125358553464916) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 974947) (lf 138002266128458) (lf 974947) (lf 974947)) (lf 1026915279751708696))) (node (node (node (lf 2483200005) (lf 9150359765465805717532) (lf 2483200005) (lf 2483200005)) (node (lf 26941055131685) (lf 14630469686) (lf 26941055131685) (lf 26941055131685)) (node (lf 1513271052682756112) (lf 1103472077786349576) (lf 1513271052682756112) (lf 1513271052682756112)) (node (lf 3195157) (lf 720658405899026452) (lf 3195157) (lf 3195157))) (node (node (lf 1302663) (lf 98967589650476) (lf 1302663) (lf 1302663)) (node (lf 3557187603) (lf 1080966172667363386) (lf 3557187603) (lf 3557187603)) (node (lf 1008928926708908190) (lf 138001058545686) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3309929) (lf 1071944679627227168) (lf 3309929) (lf 3309929))) (node (node (lf 48930482233353) (lf 8486529189186280128556) (lf 48930482233353) (lf 48930482233353)) (node (lf 106115624206496) (lf 1080983770759037018) (lf 106115624206496) (lf 106115624206496)) (node (lf 66528037642341) (lf 138004682096682) (lf 66528037642341) (lf 66528037642341)) (node (lf 981901276059746388) (lf 108864000032838) (lf 981901276059746388) (lf 981901276059746388))) (node (node (lf 1335331) (lf 131953475846196) (lf 1335331) (lf 1335331)) (node (lf 119310502125765) (lf 1035944469642133588) (lf 119310502125765) (lf 119310502125765)) (node (lf 2056371) (lf 5903633718300100444168) (lf 2056371) (lf 2056371)) (lf 112155286749208))) (node (node (node (lf 1368199) (lf 918820090991263772) (lf 1368199) (lf 1368199)) (node (lf 1433647) (lf 1080987063388209206) (lf 1433647) (lf 1433647)) (node (lf 48933972369429) (lf 137997836943368) (lf 48933972369429) (lf 48933972369429)) (node (lf 3195173) (lf 999890383049900052) (lf 3195173) (lf 3195173))) (node (node (lf 270353) (lf 94565113970732) (lf 270353) (lf 270353)) (node (lf 1098979476296319140) (lf 8486457142587358347328) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 15101264032) (lf 1130514567882424352) (lf 15101264032) (lf 15101264032)) (node (lf 126452897726488) (lf 8781505953182282924068) (lf 126452897726488) (lf 126452897726488))) (node (node (lf 2147721236) (lf 1008905279020384308) (lf 2147721236) (lf 2147721236)) (node (lf 15235375299) (lf 8043735291414593568844) (lf 15235375299) (lf 15235375299)) (node (lf 62129856929895) (lf 1130534360165761072) (lf 62129856929895) (lf 62129856929895)) (node (lf 16107044875) (lf 8781541996272953114686) (lf 16107044875) (lf 16107044875))) (node (node (lf 10773132750418740527108) (lf 1116991671688314932) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 58829979607107) (lf 136354475212896) (lf 58829979607107) (lf 58829979607107)) (node (lf 16712130791) (lf 7453367386077380771848) (lf 16712130791) (lf 16712130791)) (lf 1035933474257109016)))) (node (node (node (node (lf 155655) (lf 14630469656) (lf 155655) (lf 155655)) (node (lf 10847144912193109417990) (lf 1026926274868150326) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 112713566560397) (lf 8855473103149164445786) (lf 112713566560397) (lf 112713566560397)) (node (lf 7919747134) (lf 7231799293808627335180) (lf 7919747134) (lf 7919747134))) (node (node (lf 81000834017453136196747268) (lf 116558702215196) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 62126769446959) (lf 918844287629230138) (lf 62126769446959) (lf 62126769446959)) (node (lf 136904298930389) (lf 137999446966292) (lf 136904298930389) (lf 136904298930389)) (node (lf 3227973) (lf 7969714098252183502870) (lf 3227973) (lf 3227973))) (node (node (lf 46732801122323) (lf 8043699245025388494892) (lf 46732801122323) (lf 46732801122323)) (node (lf 1564735) (lf 1035933474525855808) (lf 1564735) (lf 1564735)) (node (lf 1099008066820260036) (lf 1103512761596231716) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 1026919680147488820) (lf 118759604551722) (lf 1026919680147488820) (lf 1026919680147488820))) (node (node (lf 12819095703) (lf 981894682009878580) (lf 12819095703) (lf 12819095703)) (node (lf 125908377215173) (lf 9150593979034708475980) (lf 125908377215173) (lf 125908377215173)) (node (lf 1974385) (lf 1130534361105285182) (lf 1974385) (lf 1974385)) (lf 918820090991050776))) (node (node (node (lf 1335443) (lf 1117018059967332376) (lf 1335443) (lf 1335443)) (node (lf 96768164659336) (lf 1026932871938015286) (lf 96768164659336) (lf 96768164659336)) (node (lf 7449731143) (lf 9150666049822886068324) (lf 7449731143) (lf 7449731143)) (node (lf 3195149) (lf 7010555458514021908492) (lf 3195149) (lf 3195149))) (node (node (lf 647185) (lf 8486511165991677591580) (lf 647185) (lf 647185)) (node (lf 16174686381) (lf 131953878499386) (lf 16174686381) (lf 16174686381)) (node (lf 14967070923) (lf 138003205521428) (lf 14967070923) (lf 14967070923)) (node (lf 3293521) (lf 8781650060673777647638) (lf 3293521) (lf 3293521))) (node (node (lf 86871553228934) (lf 11543593004) (lf 86871553228934) (lf 86871553228934)) (node (lf 1581121) (lf 116561655185492) (lf 1581121) (lf 1581121)) (node (lf 135805726941351) (lf 1103512761730449446) (lf 135805726941351) (lf 135805726941351)) (node (lf 105560230330375) (lf 8781623053369664536624) (lf 105560230330375) (lf 105560230330375))) (node (node (lf 123705863954589) (lf 8043735278220454035508) (lf 123705863954589) (lf 123705863954589)) (node (lf 1468229558381068294) (lf 136353669906516) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 811059) (lf 134706147213416) (lf 811059) (lf 811059)) (lf 1116987273641295896))) (node (node (node (lf 11074084997) (lf 7527082315773431414812) (lf 11074084997) (lf 11074084997)) (node (lf 26391299309604) (lf 868406) (lf 26391299309604) (lf 26391299309604)) (node (lf 1728595) (lf 1130500272620437512) (lf 1728595) (lf 1728595)) (node (lf 3162391) (lf 855771894291628052) (lf 3162391) (lf 3162391))) (node (node (lf 1695903) (lf 8486313016404165951532) (lf 1695903) (lf 1695903)) (node (lf 12148170915) (lf 13423345728) (lf 12148170915) (lf 12148170915)) (node (lf 122610177917086) (lf 1130525562327777302) (lf 122610177917086) (lf 122610177917086)) (node (lf 3309935) (lf 855774093314965540) (lf 3309935) (lf 3309935))) (node (node (lf 12550643859) (lf 1035922479409578028) (lf 12550643859) (lf 12550643859)) (node (lf 4765294659) (lf 1117015866312949856) (lf 4765294659) (lf 4765294659)) (node (lf 60480320979018) (lf 1130507971886301232) (lf 60480320979018) (lf 60480320979018)) (node (lf 1026937269984591879) (lf 118759604682840) (lf 1026937269984591879) (lf 1026937269984591879))) (node (node (lf 11208532131) (lf 8486484157588052852788) (lf 11208532131) (lf 11208532131)) (node (lf 118760746303684) (lf 1117009263874359380) (lf 118760746303684) (lf 118760746303684)) (node (lf 9224480056518695862450) (lf 7969714090555602108424) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 123151745204248))) (node (node (node (lf 9739988966106397196292) (lf 1008892084880850972) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7449485359) (lf 1080989262411497526) (lf 7449485359) (lf 7449485359)) (node (lf 48384216547348) (lf 1130485979237498892) (lf 48384216547348) (lf 48384216547348)) (node (lf 3227943) (lf 104465953177620) (lf 3227943) (lf 3227943))) (node (node (lf 11879456909) (lf 102266124582956) (lf 11879456909) (lf 11879456909)) (node (lf 34638307581975) (lf 123158187999296) (lf 34638307581975) (lf 34638307581975)) (node (lf 7181492323) (lf 1130534359092019232) (lf 7181492323) (lf 7181492323)) (node (lf 1008892087498440732) (lf 828759099599880230) (lf 1008892087498440732) (lf 1008892087498440732))) (node (node (lf 10805813389) (lf 7084387492795500675124) (lf 10805813389) (lf 10805813389)) (node (lf 55531042086981) (lf 954875278302806092) (lf 55531042086981) (lf 55531042086981)) (node (lf 7584211047) (lf 134703463465030) (lf 7584211047) (lf 7584211047)) (node (lf 1008926172358901850) (lf 972881980096708670) (lf 1008926172358901850) (lf 1008926172358901850))) (node (node (lf 12148056227) (lf 918836583665713206) (lf 12148056227) (lf 12148056227)) (node (lf 113813212455107) (lf 136354743648356) (lf 113813212455107) (lf 113813212455107)) (node (lf 66528373178456) (lf 738667307118788620) (lf 66528373178456) (lf 66528373178456)) (lf 136352864600088)))) (node (node (node (node (lf 548875) (lf 868376) (lf 548875) (lf 548875)) (node (lf 1035923583015338118) (lf 112163608428598) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 112713499443340) (lf 8486529217773582450784) (lf 112713499443340) (lf 112713499443340)) (node (lf 3195139) (lf 7010501415318493364236) (lf 3195139) (lf 3195139))) (node (node (lf 95118293049477) (lf 954848890023739420) (lf 95118293049477) (lf 95118293049477)) (node (lf 11215908654132681342992) (lf 1080973874214862906) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 123159866671304) (lf 137999849668628) (lf 123159866671304) (lf 123159866671304)) (node (lf 3211591) (lf 7231862349700968775702) (lf 3211591) (lf 3211591))) (node (node (lf 29139004465157) (lf 918828889097732140) (lf 29139004465157) (lf 29139004465157)) (node (lf 4362592311) (lf 1116998268758081600) (lf 4362592311) (lf 4362592311)) (node (lf 1892455) (lf 1130500274633703462) (lf 1892455) (lf 1892455)) (node (lf 1105974) (lf 972881979022753834) (lf 1105974) (lf 1105974))) (node (node (lf 35736342749209) (lf 109963243241524) (lf 35736342749209) (lf 35736342749209)) (node (lf 117111747289221) (lf 9150611993433217990732) (lf 117111747289221) (lf 117111747289221)) (node (lf 7584161841) (lf 1130514570432561222) (lf 7584161841) (lf 7584161841)) (lf 1035913683047514136))) (node (node (node (lf 1089541) (lf 1117024657037197336) (lf 1089541) (lf 1089541)) (node (lf 32438747504683) (lf 14227767350) (lf 32438747504683) (lf 32438747504683)) (node (lf 16040714443) (lf 1117024657037197418) (lf 16040714443) (lf 16040714443)) (node (lf 3326221) (lf 909828289194442764) (lf 3326221) (lf 3326221))) (node (node (lf 385055) (lf 9150611967044938924060) (lf 385055) (lf 385055)) (node (lf 16174817457) (lf 8412724206189379584058) (lf 16174817457) (lf 16174817457)) (node (lf 6510338139) (lf 138004682096660) (lf 6510338139) (lf 6510338139)) (node (lf 3277145) (lf 747685506053357600) (lf 3277145) (lf 3277145))) (node (node (lf 13745439023113) (lf 8486484153190006341676) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738289045536) (lf 15034024032) (lf 35738289045536) (lf 35738289045536)) (node (lf 1108016365720846502) (lf 16845832234) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 125357748158475) (lf 909831590682116158) (lf 125357748158475) (lf 125357748158475))) (node (node (lf 123708011454621) (lf 954862084163272756) (lf 123708011454621) (lf 123708011454621)) (node (lf 127007083520195) (lf 8855419056655101018196) (lf 127007083520195) (lf 127007083520195)) (node (lf 2056437) (lf 630578717441228808) (lf 2056437) (lf 2056437)) (lf 981883680853491736))) (node (node (node (lf 13221798021) (lf 8264952078723155656732) (lf 13221798021) (lf 13221798021)) (node (lf 97318390243469) (lf 1026940568519524406) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107586627) (lf 1103489669972656136) (lf 6107586627) (lf 6107586627)) (node (lf 3293463) (lf 792723697592205332) (lf 3293463) (lf 3293463))) (node (node (lf 1140957193) (lf 864785690750533676) (lf 1140957193) (lf 1140957193)) (node (lf 837768498751226002) (lf 7822338327135587500096) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 6510338081) (lf 1103473178908606496) (lf 6510338081) (lf 6510338081)) (node (lf 3219847) (lf 90166933143588) (lf 3219847) (lf 3219847))) (node (node (lf 14698373267) (lf 1116987273641803820) (lf 14698373267) (lf 14698373267)) (node (lf 13356277955) (lf 1117018065336205412) (lf 13356277955) (lf 13356277955)) (node (lf 16175177957) (lf 1103492971191943216) (lf 16175177957) (lf 16175177957)) (node (lf 1117009264881107028) (lf 7305793463174249873470) (lf 1117009264881107028) (lf 1117009264881107028))) (node (node (lf 15235080355) (lf 8486511179185817124916) (lf 15235080355) (lf 15235080355)) (node (lf 118760746287240) (lf 126458467762266) (lf 118760746287240) (lf 118760746287240)) (node (lf 2007221) (lf 828753600028393480) (lf 2007221) (lf 2007221)) (lf 136347495350296))) (node (node (node (lf 13490004101) (lf 1116978477548355612) (lf 13490004101) (lf 13490004101)) (node (lf 4228243495) (lf 131948912394294) (lf 4228243495) (lf 4228243495)) (node (lf 134154915848402) (lf 134699569987596) (lf 134154915848402) (lf 134154915848402)) (node (lf 3162411) (lf 130854232637460) (lf 3162411) (lf 3162411))) (node (node (lf 792721505079361672) (lf 7822284272944942678060) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12953526453) (lf 131954281152576) (lf 12953526453) (lf 12953526453)) (node (lf 15504007363) (lf 1103478676735262756) (lf 15504007363) (lf 15504007363)) (node (lf 1035922479140667399) (lf 909828290939273254) (lf 1035922479140667399) (lf 1035922479140667399))) (node (node (lf 4228128799) (lf 837768493851426868) (lf 4228128799) (lf 4228128799)) (node (lf 11953940561512599404548) (lf 123158993305676) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7449960495) (lf 134704671424600) (lf 7449960495) (lf 7449960495)) (node (lf 1035951068658057312) (lf 1071961172301643838) (lf 1035951068658057312) (lf 1035951068658057312))) (node (node (lf 12148121765) (lf 1008908577555300406) (lf 12148121765) (lf 12148121765)) (node (lf 981897982156300482) (lf 16107044970) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 136905775325369) (lf 101164465160204) (lf 136905775325369) (lf 136905775325369)) (lf 1026932871938015256)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026940568519524376) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416589991) (lf 125357748158518) (lf 12416589991) (lf 12416589991)) (node (lf 647243) (lf 9150621011627589025888) (lf 647243) (lf 647243)) (node (lf 3350935) (lf 101164465340428) (lf 3350935) (lf 3350935))) (node (node (lf 774704907479523460) (lf 123155772080156) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11216124835161333661712) (lf 918836585679126586) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1117015867454554312) (lf 16443179028) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3342663) (lf 828759098526138390) (lf 3342663) (lf 3342663))) (node (node (lf 83417800140907063963435012) (lf 8412670155297269645356) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 106115691405487) (lf 1008918480139583564) (lf 106115691405487) (lf 106115691405487)) (node (lf 57731273252903) (lf 1130507971215212582) (lf 57731273252903) (lf 57731273252903)) (node (lf 12483354682) (lf 999910174259494954) (lf 12483354682) (lf 12483354682))) (node (node (lf 53330676293661) (lf 112162266251316) (lf 53330676293661) (lf 53330676293661)) (node (lf 7822338331541218279556) (lf 1117004865827848268) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 132507124990128) (lf 1103512763877933126) (lf 132507124990128) (lf 132507124990128)) (lf 94561624227864))) (node (node (node (lf 4630585349) (lf 7822194192156302082076) (lf 4630585349) (lf 4630585349)) (node (lf 90067113590792198824411146) (lf 1035944469373550646) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1071978770998051014) (lf 1103464381204840456) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 3260687) (lf 7305766414088694906892) (lf 3260687) (lf 3260687))) (node (node (lf 1187975) (lf 7084360466799689891884) (lf 1187975) (lf 1187975)) (node (lf 1466419) (lf 9150611983537613340730) (lf 1466419) (lf 1466419)) (node (lf 6376087631) (lf 1130494776001740822) (lf 6376087631) (lf 6376087631)) (node (lf 3342687) (lf 999900283084193824) (lf 3342687) (lf 3342687))) (node (node (lf 48929945346057) (lf 8412724198492798189612) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115691323553) (lf 16107765872) (lf 106115691323553) (lf 106115691323553)) (node (lf 9076870067985174806694) (lf 138002265882666) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 1026932871938015243) (lf 909834889216999492) (lf 1026932871938015243) (lf 1026932871938015243))) (node (node (lf 1008911880453079196) (lf 123157382692916) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 8486430125394151096454) (lf 9150593983432754987092) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2023651) (lf 675614712372822024) (lf 2023651) (lf 2023651)) (lf 98963160465432))) (node (node (node (lf 319495) (lf 8855247889082935050268) (lf 319495) (lf 319495)) (node (lf 129754184655012) (lf 1117012562409111606) (lf 129754184655012) (lf 129754184655012)) (node (lf 14295916691) (lf 1130514566271811592) (lf 14295916691) (lf 14295916691)) (node (lf 3244321) (lf 90166933094420) (lf 3244321) (lf 3244321))) (node (node (lf 2214731785) (lf 11543167020) (lf 2214731785) (lf 2214731785)) (node (lf 3557179412) (lf 9150503900445091135552) (lf 3557179412) (lf 3557179412)) (node (lf 15101313240) (lf 134702523744288) (lf 15101313240) (lf 15101313240)) (node (lf 116557292929048) (lf 101166076461092) (lf 116557292929048) (lf 116557292929048))) (node (node (lf 119859250954386) (lf 918833285130797108) (lf 119859250954386) (lf 119859250954386)) (node (lf 13624729795) (lf 131954818023530) (lf 13624729795) (lf 13624729795)) (node (lf 15906676909) (lf 1130525564072607792) (lf 15906676909) (lf 15906676909)) (node (lf 15301927012) (lf 7453376422963449479230) (lf 15301927012) (lf 15301927012))) (node (node (lf 55528894275619) (lf 8486529193584326639668) (lf 55528894275619) (lf 55528894275619)) (node (lf 58829040083011) (lf 125359358771296) (lf 58829040083011) (lf 58829040083011)) (node (lf 8121147447) (lf 855785093397463048) (lf 8121147447) (lf 8121147447)) (lf 1116994970222805016))) (node (node (node (lf 352267) (lf 8265006121918684200988) (lf 352267) (lf 352267)) (node (lf 12819243183) (lf 7822284280641524072506) (lf 12819243183) (lf 12819243183)) (node (lf 66526963769429) (lf 138001058463756) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178801) (lf 104460584468500) (lf 3178801) (lf 3178801))) (node (node (lf 5570224147) (lf 864785693569187884) (lf 5570224147) (lf 5570224147)) (node (lf 136352328261812) (lf 8486484164185122619456) (lf 136352328261812) (lf 136352328261812)) (node (lf 57731139264549) (lf 1130507971080994852) (lf 57731139264549) (lf 57731139264549)) (node (lf 98959670804487) (lf 1071957877524906022) (lf 98959670804487) (lf 98959670804487))) (node (node (lf 6375858207) (lf 105565196386356) (lf 6375858207) (lf 6375858207)) (node (lf 117111478853827) (lf 131955086458956) (lf 117111478853827) (lf 117111478853827)) (node (lf 132507192058063) (lf 134706147819630) (lf 132507192058063) (lf 132507192058063)) (node (lf 125351439925259) (lf 1071975465952804952) (lf 125351439925259) (lf 125351439925259))) (node (node (lf 15369412773) (lf 1080966172666970166) (lf 15369412773) (lf 15369412773)) (node (lf 119860593516738) (lf 8486511200076538052698) (lf 119860593516738) (lf 119860593516738)) (node (lf 136905573990584) (lf 909804095509004300) (lf 136905573990584) (lf 136905573990584)) (lf 14227767320))))) (node (node (node (node (node (lf 155653) (lf 116555346771992) (lf 155653) (lf 155653)) (node (lf 1368103) (lf 12885426230) (lf 1368103) (lf 1368103)) (node (lf 5167947789) (lf 1026940568922259546) (lf 5167947789) (lf 5167947789)) (node (lf 16779215084) (lf 6051207673089068548108) (lf 16779215084) (lf 16779215084))) (node (node (lf 80999653353768227677749252) (lf 8412634117704157593628) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1071961176731410598) (lf 8486367067296275890234) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1549304248956297240) (lf 134700240912404) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 3350935) (lf 1071978764487606292) (lf 3350935) (lf 3350935))) (node (node (lf 1728659) (lf 1080973873275338796) (lf 1728659) (lf 1728659)) (node (lf 3959832618) (lf 8855446067257749012544) (lf 3959832618) (lf 3959832618)) (node (lf 57181383196708) (lf 1130525563267301412) (lf 57181383196708) (lf 57181383196708)) (node (lf 12080021515) (lf 855780690384781354) (lf 12080021515) (lf 12080021515))) (node (node (lf 1302679) (lf 918844287226576948) (lf 1302679) (lf 1302679)) (node (lf 117111747322053) (lf 8412724216084984234060) (lf 117111747322053) (lf 117111747322053)) (node (lf 131957436039342) (lf 1130525565012131902) (lf 131957436039342) (lf 131957436039342)) (lf 85765531074584))) (node (node (node (lf 1204359) (lf 1080987063388209176) (lf 1204359) (lf 1204359)) (node (lf 12416491657) (lf 954875276826345526) (lf 12416491657) (lf 12416491657)) (node (lf 6375989323) (lf 9150621013826612281444) (lf 6375989323) (lf 6375989323)) (node (lf 3293449) (lf 999876089398771724) (lf 3293449) (lf 3293449))) (node (node (lf 139275) (lf 136349911810076) (lf 139275) (lf 139275)) (node (lf 132504104607919) (lf 119859250413626) (lf 132504104607919) (lf 132504104607919)) (node (lf 6107578442) (lf 134703462531092) (lf 6107578442) (lf 6107578442)) (node (lf 3211601) (lf 101165136936982) (lf 3211601) (lf 3211601))) (node (node (lf 10256632915856673923078) (lf 119858310889516) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 864796144299262110) (lf 1008922878186094676) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 131407143526567) (lf 1130525563401519142) (lf 131407143526567) (lf 131407143526567)) (node (lf 109964048203787) (lf 1071957878195994672) (lf 109964048203787) (lf 109964048203787))) (node (node (lf 87046200935750735069642768) (lf 918833287144243252) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1630279) (lf 126458065109076) (lf 1630279) (lf 1630279)) (node (lf 974931) (lf 1130534361910591562) (lf 974931) (lf 974931)) (lf 1035922479140667416))) (node (node (node (lf 4630683653) (lf 810733698457960476) (lf 4630683653) (lf 4630683653)) (node (lf 26941055131661) (lf 15033172022) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396716473472877428752) (lf 1130494775062216712) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 3227925) (lf 101165136265236) (lf 3227925) (lf 3227925))) (node (node (lf 1433735) (lf 8043591158634331406380) (lf 1433735) (lf 1433735)) (node (lf 3959873587) (lf 1116994970223198266) (lf 3959873587) (lf 3959873587)) (node (lf 123160269373598) (lf 1130507970141470742) (lf 123160269373598) (lf 123160269373598)) (node (lf 3342697) (lf 828753601907441700) (lf 3342697) (lf 3342697))) (node (node (lf 10671595667) (lf 1026915280154820652) (lf 10671595667) (lf 10671595667)) (node (lf 869299194036617376) (lf 1117012567778066522) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1621357445551800420) (lf 134702523875376) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 1008922871206674439) (lf 1071965575314260038) (lf 1008922871206674439) (lf 1008922871206674439))) (node (node (lf 2617548835) (lf 136351522422836) (lf 2617548835) (lf 2617548835)) (node (lf 110514274869385) (lf 8855473099850629562452) (lf 110514274869385) (lf 110514274869385)) (node (lf 1859795) (lf 828744803935240200) (lf 1859795) (lf 1859795)) (lf 116553870131224))) (node (node (node (lf 1630343) (lf 954848888547098652) (lf 1630343) (lf 1630343)) (node (lf 3288719403) (lf 1117015860944044086) (lf 3288719403) (lf 3288719403)) (node (lf 46734814781461) (lf 1130534357481406472) (lf 46734814781461) (lf 46734814781461)) (node (lf 3227941) (lf 91266444738580) (lf 3227941) (lf 3227941))) (node (node (lf 401425) (lf 1116987273641377836) (lf 401425) (lf 401425)) (node (lf 134152768102578) (lf 954868681233039424) (lf 134152768102578) (lf 134152768102578)) (node (lf 1859683) (lf 1130525562998865952) (lf 1859683) (lf 1859683)) (node (lf 136348502523928) (lf 8191237164420267802660) (lf 136348502523928) (lf 136348502523928))) (node (node (lf 2147721228) (lf 1026919677798301748) (lf 2147721228) (lf 2147721228)) (node (lf 8338874188302428700867) (lf 8265096220299510841420) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7584211051) (lf 134702926594110) (lf 7584211051) (lf 7584211051)) (node (lf 16643981319) (lf 7969903271426765963326) (lf 16643981319) (lf 16643981319))) (node (node (lf 10773348923200854310916) (lf 9150666023434607001652) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 99739700883462732043010058) (lf 126459138850916) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16645021926) (lf 8781650052977196253192) (lf 16645021926) (lf 16645021926)) (lf 112163608428568)))) (node (node (node (node (lf 286727) (lf 15033171992) (lf 286727) (lf 286727)) (node (lf 88859811120685952352403462) (lf 1035933474257109046) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 130305886871693) (lf 1080983764853407834) (lf 130305886871693) (lf 130305886871693)) (node (lf 7919616062) (lf 7453160222693544607756) (lf 7919616062) (lf 7919616062))) (node (node (lf 86321394720901) (lf 8043735265026314502172) (lf 86321394720901) (lf 86321394720901)) (node (lf 35737416605713) (lf 954873084648259642) (lf 35737416605713) (lf 35737416605713)) (node (lf 136903762026697) (lf 134701180551188) (lf 136903762026697) (lf 136903762026697)) (node (lf 3260741) (lf 8191075027137100775446) (lf 3260741) (lf 3260741))) (node (node (lf 29139004497941) (lf 8265060173910305767468) (lf 29139004497941) (lf 29139004497941)) (node (lf 35738356244535) (lf 8855473088855513284672) (lf 35738356244535) (lf 35738356244535)) (node (lf 1099008066820260004) (lf 1130534359360454692) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 13422878774) (lf 12348882986) (lf 13422878774) (lf 13422878774))) (node (node (lf 14966579351) (lf 1008916279774150708) (lf 14966579351) (lf 14966579351)) (node (lf 117111478853765) (lf 8486529206778466173004) (lf 117111478853765) (lf 117111478853765)) (node (lf 7584211049) (lf 1130514570298343492) (lf 7584211049) (lf 7584211049)) (lf 954848888546885656))) (node (node (node (lf 1597587) (lf 1080990361923141656) (lf 1597587) (lf 1597587)) (node (lf 101166211170440) (lf 1035940071326974006) (lf 101166211170440) (lf 101166211170440)) (node (lf 7449862223) (lf 1080990361923174502) (lf 7449862223) (lf 7449862223)) (node (lf 3244301) (lf 792710507210866700) (lf 3244301) (lf 3244301))) (node (node (lf 253963) (lf 9150593952646429409308) (lf 253963) (lf 253963)) (node (lf 132504104607917) (lf 136351925076026) (lf 132504104607917) (lf 132504104607917)) (node (lf 14698569931) (lf 138003608223764) (lf 14698569931) (lf 14698569931)) (node (lf 3342673) (lf 1071939182069088278) (lf 3342673) (lf 3342673))) (node (node (lf 10134634630) (lf 131952938975276) (lf 10134634630) (lf 10134634630)) (node (lf 35738356162593) (lf 1080980472224153684) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407143297191) (lf 1130534359494672422) (lf 131407143297191) (lf 131407143297191)) (node (lf 1116998269764829248) (lf 999895881279586352) (lf 1116998269764829248) (lf 1116998269764829248))) (node (node (lf 123708011454623) (lf 8265096207105371308084) (lf 123708011454623) (lf 123708011454623)) (node (lf 1468229558850871302) (lf 8265123246295321624660) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 679987) (lf 138004682096744) (lf 679987) (lf 679987)) (lf 864790088797028376))) (node (node (node (lf 13221568645) (lf 7822230220953321111580) (lf 13221568645) (lf 13221568645)) (node (lf 26391299309580) (lf 16107044918) (lf 26391299309580) (lf 26391299309580)) (node (lf 6107603027) (lf 134702523547656) (lf 6107603027) (lf 6107603027)) (node (lf 3211543) (lf 972865486348091412) (lf 3211543) (lf 3211543))) (node (node (lf 1695919) (lf 810742498040643628) (lf 1695919) (lf 1695919)) (node (lf 12148170899) (lf 981894682815184960) (lf 12148170899) (lf 12148170899)) (node (lf 1843297) (lf 137998776467478) (lf 1843297) (lf 1843297)) (node (lf 3342703) (lf 882795691481841700) (lf 3342703) (lf 3342703))) (node (node (lf 14698127507) (lf 8855473077860397006892) (lf 14698127507) (lf 14698127507)) (node (lf 5033730115) (lf 1035953272043389028) (lf 5033730115) (lf 5033730115)) (node (lf 60480320978986) (lf 1103489672657010736) (lf 60480320978986) (lf 60480320978986)) (node (lf 1026937269984591883) (lf 1071975470918910040) (lf 1026937269984591883) (lf 1026937269984591883))) (node (node (lf 12013838499) (lf 8855419039062914973748) (lf 12013838499) (lf 12013838499)) (node (lf 110514207752328) (lf 9150666041026793046100) (lf 110514207752328) (lf 110514207752328)) (node (lf 2040053) (lf 8191075019440519381000) (lf 2040053) (lf 2040053)) (lf 125351036895256))) (node (node (node (lf 1188959098322862084) (lf 1026906483658768412) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 3154468903) (lf 1117018059967332406) (lf 3154468903) (lf 3154468903)) (node (lf 46734747664404) (lf 1103472078054785036) (lf 46734747664404) (lf 46734747664404)) (node (lf 3260711) (lf 111063023042580) (lf 3260711) (lf 3260711))) (node (node (lf 10805715081) (lf 837764095804915756) (lf 10805715081) (lf 10805715081)) (node (lf 531458844581576742) (lf 125357211287616) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 15504023779) (lf 1130494776941264932) (lf 15504023779) (lf 15504023779)) (node (lf 109962705862667) (lf 855785095410728998) (lf 109962705862667) (lf 109962705862667))) (node (node (lf 10738704524) (lf 900822192135553076) (lf 10738704524) (lf 10738704524)) (node (lf 55530505150469) (lf 8855392030659290234956) (lf 55530505150469) (lf 55530505150469)) (node (lf 62129856897071) (lf 138001998348358) (lf 62129856897071) (lf 62129856897071)) (node (lf 1080983764853276683) (lf 8781623061066245931070) (lf 1080983764853276683) (lf 1080983764853276683))) (node (node (lf 15369281699) (lf 954865381221548086) (lf 15369281699) (lf 15369281699)) (node (lf 120410416455883) (lf 15435907174) (lf 120410416455883) (lf 120410416455883)) (node (lf 8121139304) (lf 747674506507747340) (lf 8121139304) (lf 8121139304)) (lf 13690830872)))) (node (node (node (node (lf 286739) (lf 16107044888) (lf 286739) (lf 286739)) (node (lf 11879637157) (lf 116561655005238) (lf 11879637157) (lf 11879637157)) (node (lf 129756131049612) (lf 1026943867457142880) (lf 129756131049612) (lf 129756131049612)) (node (lf 3252619) (lf 7231862344203410636812) (lf 3252619) (lf 3252619))) (node (node (lf 112710479093893) (lf 8855392004271011168284) (lf 112710479093893) (lf 112710479093893)) (node (lf 11216124826914795126800) (lf 1117002671233892410) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 136354476007636) (lf 16844668948) (lf 136354476007636) (lf 136354476007636)) (node (lf 3227975) (lf 828753600967917590) (lf 3227975) (lf 3227975))) (node (node (lf 46731190509573) (lf 9150503889449974857772) (lf 46731190509573) (lf 46731190509573)) (node (lf 4362592303) (lf 9150666030031676768320) (lf 4362592303) (lf 4362592303)) (node (lf 61029942616135) (lf 134702523793446) (lf 61029942616135) (lf 61029942616135)) (node (lf 119855827861558) (lf 104460584468522) (lf 119855827861558) (lf 119855827861558))) (node (node (lf 53328528793625) (lf 1080973873812209716) (lf 53328528793625) (lf 53328528793625)) (node (lf 125907840311429) (lf 1035940071595622476) (lf 125907840311429) (lf 125907840311429)) (node (lf 62129789796400) (lf 1130525565549002822) (lf 62129789796400) (lf 62129789796400)) (lf 85769020735512))) (node (node (node (lf 872488965) (lf 6641602571436743295004) (lf 872488965) (lf 872488965)) (node (lf 58827026571307) (lf 981901273039798326) (lf 58827026571307) (lf 58827026571307)) (node (lf 14966972615) (lf 1130480481410842632) (lf 14966972615) (lf 14966972615)) (node (lf 3162383) (lf 972878683977744396) (lf 3162383) (lf 3162383))) (node (node (lf 647199) (lf 1116978477548781596) (lf 647199) (lf 647199)) (node (lf 16174686353) (lf 1008908578226700346) (lf 16174686353) (lf 16174686353)) (node (lf 53332690034719) (lf 1103469879702585366) (lf 53332690034719) (lf 53332690034719)) (node (lf 3342681) (lf 909815090625462304) (lf 3342681) (lf 3342681))) (node (node (lf 48929945346069) (lf 981879283881033772) (lf 48929945346069) (lf 48929945346069)) (node (lf 4362469408) (lf 15302459492) (lf 4362469408) (lf 4362469408)) (node (lf 1071983720075411622) (lf 138001460477994) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 126457260073062) (lf 972881985465417790) (lf 126457260073062) (lf 126457260073062))) (node (node (lf 123708011454609) (lf 8855392017465150701620) (lf 123708011454609) (lf 123708011454609)) (node (lf 127007486189767) (lf 8412724220483030745172) (lf 127007486189767) (lf 127007486189767)) (node (lf 2007267) (lf 6493884492663606050824) (lf 2007267) (lf 2007267)) (lf 1008905279020367896))) (node (node (node (lf 882795696314450053) (lf 8412526031313100505116) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 130304007577741) (lf 1035947767908483126) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107586579) (lf 1103490769484300296) (lf 6107586579) (lf 6107586579)) (node (lf 3326231) (lf 882795691481792532) (lf 3326231) (lf 3326231))) (node (node (lf 2214731789) (lf 109962705944620) (lf 2214731789) (lf 2214731789)) (node (lf 1482805) (lf 112163071557696) (lf 1482805) (lf 1482805)) (node (lf 6510288929) (lf 1130494776672829472) (lf 6510288929) (lf 6510288929)) (node (lf 85770966892568) (lf 7010555471708161441828) (lf 85770966892568) (lf 85770966892568))) (node (node (lf 102265185861778) (lf 9150666019036560490540) (lf 102265185861778) (lf 102265185861778)) (node (lf 13624713411) (lf 126457259835494) (lf 13624713411) (lf 13624713411)) (node (lf 16175177933) (lf 1130514568956166192) (lf 16175177933) (lf 16175177933)) (node (lf 14630838362) (lf 8191237178713918963774) (lf 14630838362) (lf 14630838362))) (node (node (lf 1017911383462019235) (lf 1008905279691817012) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1663051) (lf 14630600794) (lf 1663051) (lf 1663051)) (node (lf 2023543) (lf 8191102041038283653128) (lf 2023543) (lf 2023543)) (lf 864793387331960856))) (node (node (node (lf 13490069641) (lf 900825489059872796) (lf 13490069641) (lf 13490069641)) (node (lf 7449468967) (lf 136347495776310) (lf 7449468967) (lf 7449468967)) (node (lf 134154714497220) (lf 137998104870924) (lf 134154714497220) (lf 134154714497220)) (node (lf 3195179) (lf 882809985133166612) (lf 3195179) (lf 3195179))) (node (node (lf 1204243) (lf 105564659515436) (lf 1204243) (lf 1204243)) (node (lf 136902151184565) (lf 136352327729216) (lf 136902151184565) (lf 136902151184565)) (node (lf 15504007331) (lf 1130500274499485732) (lf 15504007331) (lf 15504007331)) (node (lf 94565113888779) (lf 972878685722574886) (lf 94565113888779) (lf 94565113888779))) (node (node (lf 6375612447) (lf 9150422829054728552500) (lf 6375612447) (lf 6375612447)) (node (lf 11953940565910645915652) (lf 125358016593996) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449927759) (lf 138003206307928) (lf 7449927759) (lf 7449927759)) (node (lf 123154362876000) (lf 8191327254005001420868) (lf 123154362876000) (lf 123154362876000))) (node (node (lf 11611185285) (lf 1026922976333217846) (lf 11611185285) (lf 11611185285)) (node (lf 113263389532354) (lf 16643981418) (lf 113263389532354) (lf 113263389532354)) (node (lf 136905708437720) (lf 855760899175251980) (lf 136905708437720) (lf 136905708437720)) (lf 1035940071326973976)))) (node (node (node (node (lf 1106053) (lf 119853881704472) (lf 1106053) (lf 1106053)) (node (lf 11879637129) (lf 126457259802678) (lf 11879637129) (lf 11879637129)) (node (lf 647239) (lf 1117015860944126048) (lf 647239) (lf 647239)) (node (lf 3178761) (lf 855760899175432204) (lf 3178761) (lf 3178761))) (node (node (lf 918820095555379332) (lf 125354795368476) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11879702701) (lf 9150503897146556252218) (lf 11879702701) (lf 11879702701)) (node (lf 1794139) (lf 16845832212) (lf 1794139) (lf 1794139)) (node (lf 3162443) (lf 855785094336987158) (lf 3162443) (lf 3162443))) (node (node (lf 83418980732527781374738436) (lf 8486457131592242069548) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 106115691405471) (lf 112163608674380) (lf 106115691405471) (lf 106115691405471)) (node (lf 65428391780423) (lf 1103490771497566246) (lf 65428391780423) (lf 65428391780423)) (node (lf 102261695397895) (lf 111057654333482) (lf 102261695397895) (lf 102261695397895))) (node (node (lf 35736342700049) (lf 8043699249423435006004) (lf 35736342700049) (lf 35736342700049)) (node (lf 8412634141899923931268) (lf 9150666036628746534988) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 132507124990128) (lf 1130534361642156102) (lf 132507124990128) (lf 132507124990128)) (lf 864785690750451736))) (node (node (node (lf 1409392645) (lf 94568469331996) (lf 1409392645) (lf 1409392645)) (node (lf 90068884478223274941366282) (lf 116555346772022) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7584096335) (lf 1130485978969063432) (lf 7584096335) (lf 7584096335)) (node (lf 3293455) (lf 7969849200743446724620) (lf 3293455) (lf 3293455))) (node (node (lf 1302673) (lf 900818893063749676) (lf 1302673) (lf 1302673)) (node (lf 3691421747) (lf 1035930175990972474) (lf 3691421747) (lf 3691421747)) (node (lf 12913153249393756454942) (lf 137998775959574) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3178857) (lf 7969876233336327274528) (lf 3178857) (lf 3178857))) (node (node (lf 18143619751945) (lf 1008900881645305900) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115288670369) (lf 16644636792) (lf 106115288670369) (lf 106115288670369)) (node (lf 62129454243941) (lf 138003608223786) (lf 62129454243941) (lf 62129454243941)) (node (lf 112157300195339) (lf 107764488405060) (lf 112157300195339) (lf 112157300195339))) (node (node (lf 8265006124671624773776) (lf 125356405981236) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1035937878814244998) (lf 8486529211176512684116) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2023635) (lf 720650709317615624) (lf 2023635) (lf 2023635)) (lf 1116991671687872536))) (node (node (node (lf 581639) (lf 9150395794262824747036) (lf 581639) (lf 581639)) (node (lf 129754184654988) (lf 1026943867054456886) (lf 129754184654988) (lf 129754184654988)) (node (lf 14698569923) (lf 1103500665089097736) (lf 14698569923) (lf 14698569923)) (node (lf 3277089) (lf 101166210138132) (lf 3277089) (lf 3277089))) (node (node (lf 3288473609) (lf 981879282806997036) (lf 3288473609) (lf 3288473609)) (node (lf 29140413874196) (lf 116561118134336) (lf 29140413874196) (lf 29140413874196)) (node (lf 123709958062240) (lf 138001058627616) (lf 123709958062240) (lf 123709958062240)) (node (lf 196615) (lf 7231979450987862016036) (lf 196615) (lf 196615))) (node (node (lf 119859250970770) (lf 954862082686631988) (lf 119859250970770) (lf 119859250970770)) (node (lf 14161600707) (lf 136352864600170) (lf 14161600707) (lf 14161600707)) (node (lf 15906480301) (lf 134701986414640) (lf 15906480301) (lf 15906480301)) (node (lf 15436144742) (lf 7969885257028256448574) (lf 15436144742) (lf 15436144742))) (node (node (lf 29140078338053) (lf 1026919678201331764) (lf 29140078338053) (lf 29140078338053)) (node (lf 58829979623499) (lf 126458870415456) (lf 58829979623499) (lf 58829979623499)) (node (lf 974951) (lf 972878683709308936) (lf 974951) (lf 974951)) (lf 918839882200645656))) (node (node (node (lf 614411) (lf 8412580074508629049372) (lf 614411) (lf 614411)) (node (lf 16040468655) (lf 105565599039546) (lf 16040468655) (lf 16040468655)) (node (lf 53332287332377) (lf 1130507969470382092) (lf 53332287332377) (lf 53332287332377)) (node (lf 3211569) (lf 909834881834975252) (lf 3211569) (lf 3211569))) (node (node (lf 1237139) (lf 9150449846254446313516) (lf 1237139) (lf 1237139)) (node (lf 1531963) (lf 981890278997311552) (lf 1531963) (lf 1531963)) (node (lf 57731139018789) (lf 1103490771363348516) (lf 57731139018789) (lf 57731139018789)) (node (lf 98959670804491) (lf 7231979452087373643814) (lf 98959670804491) (lf 98959670804491))) (node (node (lf 1319071) (lf 8043645206227906461748) (lf 1319071) (lf 1319071)) (node (lf 125907571876035) (lf 136353133035596) (lf 125907571876035) (lf 125907571876035)) (node (lf 132507192058031) (lf 138004682702958) (lf 132507192058031) (lf 132507192058031)) (lf 1080989262411497483)) (node (node (lf 15369281669) (lf 1116994970222805046) (lf 15369281669) (lf 15369281669)) (node (lf 1679437) (lf 1008926170412744794) (lf 1679437) (lf 1679437)) (node (lf 2056411) (lf 972854491231715340) (lf 2056411) (lf 2056411)) (lf 981901273039798296))))) (node (node (node (node (node (lf 286725) (lf 1080980466318344216) (lf 286725) (lf 286725)) (node (lf 10846928735012479320070) (lf 981890277923356726) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 42336164282380) (lf 9150612001129799385178) (lf 42336164282380) (lf 42336164282380)) (node (lf 7449862207) (lf 675616912738271244) (lf 7449862207) (lf 7449862207))) (node (node (lf 81000833945388945089052676) (lf 8486421093999130017820) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1450033) (lf 864793390150582330) (lf 1450033) (lf 1450033)) (node (lf 12691900407449987481624) (lf 137998775795732) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3178821) (lf 130849266532372) (lf 3178821) (lf 3178821))) (node (node (lf 29139004465171) (lf 1117002670294368300) (lf 29139004465171) (lf 29139004465171)) (node (lf 12819325107) (lf 1026926275271098432) (lf 12819325107) (lf 12819325107)) (node (lf 125909316706469) (lf 134701181108260) (lf 125909316706469) (lf 125909316706469)) (node (lf 1008905281637974068) (lf 96764002959402) (lf 1008905281637974068) (lf 1008905281637974068))) (node (node (lf 1564831) (lf 954873084245606452) (lf 1564831) (lf 1564831)) (node (lf 125907840344261) (lf 1008918473831350348) (lf 125907840344261) (lf 125907840344261)) (node (lf 1080995317645164718) (lf 138001460822078) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 864776894657298456))) (node (node (node (lf 1335431) (lf 125351439925272) (lf 1335431) (lf 1335431)) (node (lf 12416589961) (lf 13690830902) (lf 12416589961) (lf 12416589961)) (node (lf 7449731147) (lf 1080989262411546724) (lf 7449731147) (lf 7449731147)) (node (lf 3326217) (lf 76972793610252) (lf 3326217) (lf 3326217))) (node (node (lf 139271) (lf 9150566931048665137180) (lf 139271) (lf 139271)) (node (lf 12953460909) (lf 123157785346106) (lf 12953460909) (lf 12953460909)) (node (lf 122610245066955) (lf 138001997414420) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244369) (lf 855766399552307222) (lf 3244369) (lf 3244369))) (node (node (lf 10256632915856606773254) (lf 123156845821996) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105565935485086) (lf 1026937276695609428) (lf 105565935485086) (lf 105565935485086)) (node (lf 127008828350631) (lf 134701315325990) (lf 127008828350631) (lf 127008828350631)) (node (lf 954868683179196480) (lf 7969849220534656024624) (lf 954868683179196480) (lf 954868683179196480))) (node (node (lf 87046201075363972919820304) (lf 9150503893848021368884) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1468216364241534982) (lf 14227947604) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 974899) (lf 134704670769240) (lf 974899) (lf 974899)) (lf 94565113888792))) (node (node (node (lf 4630814725) (lf 6862999529118679597084) (lf 4630814725) (lf 4630814725)) (node (lf 24741897609229) (lf 15301640246) (lf 24741897609229) (lf 24741897609229)) (node (lf 1513271053890732048) (lf 137997836435464) (lf 1513271053890732048) (lf 1513271053890732048)) (node (lf 3277077) (lf 972859988789870612) (lf 3277077) (lf 3277077))) (node (node (lf 1695879) (lf 8264952087519248678956) (lf 1695879) (lf 1695879)) (node (lf 3959840787) (lf 9150666026733141884986) (lf 3959840787) (lf 3959840787)) (node (lf 1008928926708908190) (lf 1130512368188047382) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3244399) (lf 7010510435711887654948) (lf 3244399) (lf 3244399))) (node (node (lf 12550660253) (lf 8855464070661142249516) (lf 12550660253) (lf 12550660253)) (node (lf 106115221553312) (lf 123158724952160) (lf 106115221553312) (lf 106115221553312)) (node (lf 1621361844068098150) (lf 138001058758704) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 1008922873824018516) (lf 972888582535184458) (lf 1008922873824018516) (lf 1008922873824018516))) (node (node (lf 2885984291) (lf 8265123228703135580212) (lf 2885984291) (lf 2885984291)) (node (lf 119310502125705) (lf 9150621005030519259220) (lf 119310502125705) (lf 119310502125705)) (node (lf 1859763) (lf 7969669054559328321544) (lf 1859763) (lf 1859763)) (lf 442392))) (node (node (node (lf 1122313) (lf 10469425180) (lf 1122313) (lf 1122313)) (node (lf 3288719399) (lf 1035953265466703926) (lf 3288719399) (lf 3288719399)) (node (lf 48933972254741) (lf 134699569807372) (lf 48933972254741) (lf 48933972254741)) (node (lf 3162407) (lf 96760244813844) (lf 3162407) (lf 3162407))) (node (node (lf 9731940489) (lf 7084387488397454164012) (lf 9731940489) (lf 9731940489)) (node (lf 134152566751396) (lf 8855392024062220468288) (lf 134152566751396) (lf 134152566751396)) (node (lf 6913040483) (lf 134700912672800) (lf 6913040483) (lf 6913040483)) (node (lf 810733703893778460) (lf 8781532974780047196196) (lf 810733703893778460) (lf 810733703893778460))) (node (node (lf 1946320908) (lf 1035926877187260468) (lf 1946320908) (lf 1946320908)) (node (lf 1613893) (lf 8412670172889455689804) (lf 1613893) (lf 1613893)) (node (lf 62129856929871) (lf 138001461477438) (lf 62129856929871) (lf 62129856929871)) (node (lf 16644104312) (lf 8191264200311683235902) (lf 16644104312) (lf 16644104312))) (node (node (lf 10773348927598900822020) (lf 864793387331960886) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 99740291179273090748661770) (lf 15301689444) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2039929) (lf 675616911396077580) (lf 2039929) (lf 2039929)) (lf 1638424)))) (node (node (node (node (lf 155659) (lf 15301640216) (lf 155659) (lf 155659)) (node (lf 15503515811) (lf 105560230330422) (lf 15503515811) (lf 15503515811)) (node (lf 130305886822541) (lf 1117012562409242714) (lf 130305886822541) (lf 130305886822541)) (node (lf 3162371) (lf 720652909012058124) (lf 3162371) (lf 3162371))) (node (node (lf 95118293082253) (lf 8412670146501176623132) (lf 95118293082253) (lf 95118293082253)) (node (lf 62126769446957) (lf 13423296570) (lf 62126769446957) (lf 62126769446957)) (node (lf 136904298930377) (lf 137999715434516) (lf 136904298930377) (lf 136904298930377)) (node (lf 3342661) (lf 738672805079711766) (lf 3342661) (lf 3342661))) (node (node (lf 46731190542357) (lf 8412634126500250615852) (lf 46731190542357) (lf 46731190542357)) (node (lf 35738356244511) (lf 9150620994035402981440) (lf 35738356244511) (lf 35738356244511)) (node (lf 1099004218327990436) (lf 137999849701414) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 112155286749191) (lf 882809985133166634) (lf 112155286749191) (lf 112155286749191))) (node (node (lf 14966841503) (lf 1026930678283665460) (lf 14966841503) (lf 14966841503)) (node (lf 125907571875973) (lf 1026932872340865100) (lf 125907571875973) (lf 125907571875973)) (node (lf 62129856913457) (lf 1103500669115629636) (lf 62129856913457) (lf 62129856913457)) (lf 10469212184))) (node (node (node (lf 1597603) (lf 131948912394264) (lf 1597603) (lf 1597603)) (node (lf 101166882275464) (lf 112157300195382) (lf 101166882275464) (lf 101166882275464)) (node (lf 13893198023) (lf 1117019159479009382) (lf 13893198023) (lf 13893198023)) (node (lf 3260685) (lf 855785093665898508) (lf 3260685) (lf 3260685))) (node (node (lf 385035) (lf 8486529180390187106332) (lf 385035) (lf 385035)) (node (lf 132503030833297) (lf 8486484160886587736122) (lf 132503030833297) (lf 132503030833297)) (node (lf 1126021967331868874) (lf 16442523668) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3178841) (lf 738678302637850656) (lf 3178841) (lf 3178841))) (node (node (lf 10604437638) (lf 136350985551916) (lf 10604437638) (lf 10604437638)) (node (lf 4362584112) (lf 1117009269243183188) (lf 4362584112) (lf 4362584112)) (node (lf 135805189808295) (lf 134701985955882) (lf 135805189808295) (lf 135805189808295)) (node (lf 116561655423060) (lf 882809992917844030) (lf 116561655423060) (lf 116561655423060))) (node (node (lf 106113677893777) (lf 8412670159695316156468) (lf 106113677893777) (lf 106113677893777)) (node (lf 12027736546106338197510) (lf 8486484175180238897236) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 64877763379250) (lf 630578715964833800) (lf 64877763379250) (lf 64877763379250)) (lf 918833285130780696))) (node (node (node (lf 11074117765) (lf 98966515908636) (lf 11074117765) (lf 11074117765)) (node (lf 24741830492172) (lf 16643981366) (lf 24741830492172) (lf 24741830492172)) (node (lf 5704933443) (lf 138001058430984) (lf 5704933443) (lf 5704933443)) (node (lf 3227927) (lf 999887084514967572) (lf 3227927) (lf 3227927))) (node (node (lf 927837191354318982) (lf 9150395803058917769260) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12550824099) (lf 1008916280579457088) (lf 12550824099) (lf 12550824099)) (node (lf 6510338137) (lf 1130534358420930582) (lf 6510338137) (lf 6510338137)) (node (lf 3252619) (lf 909817289648717860) (lf 3252619) (lf 3252619))) (node (node (lf 14698373277) (lf 9150620983040286703660) (lf 14698373277) (lf 14698373277)) (node (lf 5033746499) (lf 125357748207716) (lf 5033746499) (lf 5033746499)) (node (lf 60480320782378) (lf 1103490772168654896) (lf 60480320782378) (lf 60480320782378)) (node (lf 116557293109332) (lf 122058139566174) (lf 116557293109332) (lf 116557293109332))) (node (node (lf 15235063971) (lf 9150566944242804670516) (lf 15235063971) (lf 15235063971)) (node (lf 972888033719779464) (lf 123159932829786) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2007269) (lf 738665108498317320) (lf 2007269) (lf 2007269)) (lf 126450682740760))) (node (node (node (lf 1188963496369373188) (lf 85769020948508) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 4228243499) (lf 126450951569462) (lf 4228243499) (lf 4228243499)) (node (lf 48384216432660) (lf 1130493675819008012) (lf 48384216432660) (lf 48384216432660)) (node (lf 3309863) (lf 118759604551700) (lf 3309863) (lf 3309863))) (node (node (lf 11879456905) (lf 9150422824656682041388) (lf 11879456905) (lf 11879456905)) (node (lf 531458844581576726) (lf 126456722931776) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 15369789635) (lf 134701180600356) (lf 15369789635) (lf 15369789635)) (node (lf 954857684640038923) (lf 882806693175001126) (lf 954857684640038923) (lf 954857684640038923))) (node (node (lf 1302559) (lf 102266661453876) (lf 1302559) (lf 1302559)) (node (lf 55531042021381) (lf 9150539935839179931724) (lf 55531042021381) (lf 55531042021381)) (node (lf 7449960551) (lf 134703731900490) (lf 7449960551) (lf 7449960551)) (node (lf 1117012563415990362) (lf 999903577860980798) (lf 1117012563415990362) (lf 1117012563415990362))) (node (node (lf 125905692565667) (lf 12482723894) (lf 125905692565667) (lf 125905692565667)) (node (lf 120410282221763) (lf 131956831289446) (lf 120410282221763) (lf 120410282221763)) (node (lf 8121139288) (lf 76968632680460) (lf 8121139288) (lf 8121139288)) (lf 981896874993221656)))) (node (node (node (node (lf 548883) (lf 16643981336) (lf 548883) (lf 548883)) (node (lf 12416508069) (lf 1638454) (lf 12416508069) (lf 12416508069)) (node (lf 129756131000460) (lf 9150612004428334268512) (lf 129756131000460) (lf 129756131000460)) (node (lf 3293443) (lf 738667311682322444) (lf 3293443) (lf 3293443))) (node (node (lf 112711552835717) (lf 9150539909450900865052) (lf 112711552835717) (lf 112711552835717)) (node (lf 91882494649641645491191824) (lf 8412634134196832010298) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 136354006204616) (lf 134701985955860) (lf 136354006204616) (lf 136354006204616)) (node (lf 3260743) (lf 8191102048734865047574) (lf 3260743) (lf 3260743))) (node (node (lf 46732801187861) (lf 116559775957036) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362592287) (lf 954875284611039308) (lf 4362592287) (lf 4362592287)) (node (lf 61029942616103) (lf 138001058676774) (lf 61029942616103) (lf 61029942616103)) (node (lf 131948911968267) (lf 1071961172301299754) (lf 131948911968267) (lf 131948911968267))) (node (node (lf 35736342732825) (lf 1117002670831239220) (lf 35736342732825) (lf 35736342732825)) (node (lf 125908377182341) (lf 8855473095452583051340) (lf 125908377182341) (lf 125908377182341)) (node (lf 132507192107185) (lf 134703462809670) (lf 132507192107185) (lf 132507192107185)) (lf 1116978477548142616))) (node (node (node (lf 1409359877) (lf 774704901438930972) (lf 1409359877) (lf 1409359877)) (node (lf 58826892337187) (lf 1008922871206674486) (lf 58826892337187) (lf 58826892337187)) (node (lf 16040714439) (lf 134699301371912) (lf 16040714439) (lf 16040714439)) (node (lf 3211535) (lf 101164465848332) (lf 3211535) (lf 3211535))) (node (node (lf 647215) (lf 9150666010240467468316) (lf 647215) (lf 647215)) (node (lf 132504104607889) (lf 1026922976736215098) (lf 132504104607889) (lf 132504104607889)) (node (lf 6510338127) (lf 1130491477466808342) (lf 6510338127) (lf 6510338127)) (node (lf 3244383) (lf 855785095008075808) (lf 3244383) (lf 3244383))) (node (node (lf 18143619768329) (lf 8855419034664868462636) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115691389105) (lf 15436677222) (lf 106115691389105) (lf 106115691389105)) (node (lf 1108012517094375590) (lf 138001863180330) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 136352864723064) (lf 104465953521726) (lf 136352864723064) (lf 136352864723064))) (node (node (lf 864779649745649808) (lf 9150539922645040398388) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 127007486173379) (lf 1008922871877861460) (lf 127007486173379) (lf 127007486173379)) (node (lf 2007219) (lf 7231754255613330292744) (lf 2007219) (lf 2007219)) (lf 1026919677798285336))) (node (node (node (lf 73735) (lf 8486313007608072929308) (lf 73735) (lf 73735)) (node (lf 130303739076749) (lf 119853881704502) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698586323) (lf 1130512367248523272) (lf 14698586323) (lf 14698586323)) (node (lf 3178785) (lf 891802890870751252) (lf 3178785) (lf 3178785))) (node (node (lf 3288473613) (lf 918828887084285996) (lf 3288473613) (lf 3288473613)) (node (lf 29140480991253) (lf 8043699256020504772672) (lf 29140480991253) (lf 29140480991253)) (node (lf 53332622901280) (lf 137999447048224) (lf 53332622901280) (lf 53332622901280)) (node (lf 98965106622488) (lf 792723701350400036) (lf 98965106622488) (lf 98965106622488))) (node (node (lf 119857371906194) (lf 837768490630168628) (lf 119857371906194) (lf 119857371906194)) (node (lf 14161584323) (lf 1080990367828803686) (lf 14161584323) (lf 14161584323)) (node (lf 16175177901) (lf 1103500667773452336) (lf 16175177901) (lf 16175177901)) (node (lf 15033491552) (lf 882809987549134910) (lf 15033491552) (lf 15033491552))) (node (node (lf 1351717) (lf 8855446060660679245876) (lf 1351717) (lf 1351717)) (node (lf 50033081294923) (lf 131956025983066) (lf 50033081294923) (lf 50033081294923)) (node (lf 991351) (lf 792708304429465608) (lf 991351) (lf 991351)) (lf 12482723864))) (node (node (node (lf 900799099506311300) (lf 7822284264148849655836) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449600047) (lf 1117024657037197366) (lf 7449600047) (lf 7449600047)) (node (lf 134154915848388) (lf 1103478675124649996) (lf 134154915848388) (lf 134154915848388)) (node (lf 3244331) (lf 891817184522125332) (lf 3244331) (lf 3244331))) (node (node (lf 1543675923) (lf 8043645201829859950636) (lf 1543675923) (lf 1543675923)) (node (lf 16711622837) (lf 8265123235300205346880) (lf 16711622837) (lf 16711622837)) (node (lf 1876069) (lf 134702523777060) (lf 1876069) (lf 1876069)) (node (lf 1080958476085461003) (lf 999900283486847014) (lf 1080958476085461003) (lf 1080958476085461003))) (node (node (lf 4228112407) (lf 900825490670485556) (lf 4228112407) (lf 4228112407)) (node (lf 11953940565911115702276) (lf 126457528238156) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 7449927727) (lf 138003608961118) (lf 7449927727) (lf 7449927727)) (node (lf 1080987063388209163) (lf 999917871512141912) (lf 1080987063388209163) (lf 1080987063388209163))) (node (node (lf 15369347237) (lf 1035930175722176566) (lf 15369347237) (lf 15369347237)) (node (lf 119860593524939) (lf 136355548954736) (lf 119860593524939) (lf 119860593524939)) (node (lf 136905708437688) (lf 882782497342128140) (lf 136905708437688) (lf 136905708437688)) (lf 112157300195352)))) (node (node (node (node (lf 1204357) (lf 1026943867054456856) (lf 1204357) (lf 1204357)) (node (lf 12416508041) (lf 13422641206) (lf 12416508041) (lf 12416508041)) (node (lf 778319) (lf 9150666047623862812768) (lf 778319) (lf 778319)) (node (lf 3211529) (lf 882782497342308364) (lf 3211529) (lf 3211529))) (node (node (lf 918828891648401540) (lf 126454307012636) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 132503030849709) (lf 116560715481146) (lf 132503030849709) (lf 132503030849709)) (node (lf 51683154083914) (lf 134702925594644) (lf 51683154083914) (lf 51683154083914)) (node (lf 3195211) (lf 909828289865531414) (lf 3195211) (lf 3195211))) (node (node (lf 30238650343447) (lf 954857686116761644) (lf 30238650343447) (lf 30238650343447)) (node (lf 864796144299262110) (lf 1117004871196672076) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 61029808136231) (lf 1130512369261789222) (lf 61029808136231) (lf 61029808136231)) (node (lf 102263641948218) (lf 855785096081817648) (lf 102263641948218) (lf 102263641948218))) (node (node (lf 53330676293657) (lf 8265060178308352278580) (lf 53330676293657) (lf 53330676293657)) (node (lf 8412670170696942895236) (lf 119860995244116) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16175186096) (lf 1130525565817438282) (lf 16175186096) (lf 16175186096)) (lf 954857684640038936))) (node (node (node (lf 2483134469) (lf 8412490002516081475612) (lf 2483134469) (lf 2483134469)) (node (lf 90068884532267569981440010) (lf 1080980466318344246) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7584096333) (lf 1103469878763061256) (lf 7584096333) (lf 7584096333)) (node (lf 3326223) (lf 8191210129628363997196) (lf 3326223) (lf 3326223))) (node (node (lf 1433745) (lf 7527082324569524437036) (lf 1433745) (lf 1433745)) (node (lf 3959857203) (lf 8855473085556978401338) (lf 3959857203) (lf 3959857203)) (node (lf 123710025195727) (lf 1103478675795738646) (lf 123710025195727) (lf 123710025195727)) (node (lf 3211625) (lf 8191237162221244547104) (lf 3211625) (lf 3211625))) (node (node (lf 48930482233365) (lf 8855446056262632734764) (lf 48930482233365) (lf 48930482233365)) (node (lf 106115624272048) (lf 1008926176720978010) (lf 106115624272048) (lf 106115624272048)) (node (lf 66527500755045) (lf 16442523690) (lf 66527500755045) (lf 66527500755045)) (node (lf 1080976068271767563) (lf 972886383511928902) (lf 1080976068271767563) (lf 1080976068271767563))) (node (node (lf 1008911880453079184) (lf 126455917625396) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1035941177416278150) (lf 1026937270387376212) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 2023603) (lf 101164196724744) (lf 2023603) (lf 2023603)) (lf 102258474139672))) (node (node (node (lf 1122439) (lf 864776894657511452) (lf 1122439) (lf 1122439)) (node (lf 129753983254668) (lf 1035951066443415606) (lf 129753983254668) (lf 129753983254668)) (node (lf 14698569875) (lf 1130525561388253192) (lf 14698569875) (lf 14698569875)) (node (lf 3326241) (lf 855775192826560532) (lf 3326241) (lf 3326241))) (node (node (lf 139273) (lf 1008900880973873196) (lf 139273) (lf 139273)) (node (lf 3557064724) (lf 8043735284817523802176) (lf 3557064724) (lf 3557064724)) (node (lf 15101313184) (lf 1130507970812559392) (lf 15101313184) (lf 15101313184)) (node (lf 1105944) (lf 7305766427282834440228) (lf 1105944) (lf 1105944))) (node (node (lf 1286173) (lf 12080037940) (lf 1286173) (lf 1286173)) (node (lf 15235342531) (lf 1117024662405972080) (lf 15235342531) (lf 15235342531)) (node (lf 1080994217999302828) (lf 138000521297968) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 868363) (lf 8191246185913173721150) (lf 868363) (lf 868363))) (node (node (lf 55528894341157) (lf 9150611980239078457396) (lf 55528894341157) (lf 55528894341157)) (node (lf 58829174300739) (lf 15033253984) (lf 58829174300739) (lf 58829174300739)) (node (lf 974903) (lf 999900281473581064) (lf 974903) (lf 974903)) (lf 12885426200))) (node (node (node (lf 1155085) (lf 8486367050803601473564) (lf 1155085) (lf 1155085)) (node (lf 12819226791) (lf 8043645209526441345082) (lf 12819226791) (lf 12819226791)) (node (lf 66526426865689) (lf 1130514566540247052) (lf 66526426865689) (lf 66526426865689)) (node (lf 3244337) (lf 107759119400980) (lf 3244337) (lf 3244337))) (node (node (lf 12013723795) (lf 13423181868) (lf 12013723795) (lf 12013723795)) (node (lf 34088820293674) (lf 8855419045659984740416) (lf 34088820293674) (lf 34088820293674)) (node (lf 57181383442500) (lf 1130512369127571492) (lf 57181383442500) (lf 57181383442500)) (node (lf 109963243479092) (lf 7969849215037097885734) (lf 109963243479092) (lf 109963243479092))) (node (node (lf 10805829783) (lf 8265006135112823734324) (lf 10805829783) (lf 10805829783)) (node (lf 117111747289283) (lf 8486484170782192386124) (lf 117111747289283) (lf 117111747289283)) (node (lf 131957436235982) (lf 1130512370872401982) (lf 131957436235982) (lf 131957436235982)) (lf 131948912394251)) (node (node (lf 125905692565637) (lf 109964048203830) (lf 125905692565637) (lf 125905692565637)) (node (lf 5167996997) (lf 8855446081551400173658) (lf 5167996997) (lf 5167996997)) (node (lf 2056379) (lf 999876089398591500) (lf 2056379) (lf 2056379)) (lf 1008922871206674456))))))
set_option maxRecDepth 524288 in
private def p29296 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x357c82a85ff06420cac0c08fef084e1b1c699905f204631ea637c24318dd29ce539856b14dd33b68228ced1a2d425e01b8068a0eb17f40bc8d25200f41d48164ceda08a17fc676900719a933b67f790450d8e357c687854919760164213807d04d6180407081710b3634a42c78ff9048633b41128c45026e20ba84ac5ff20c1424e690851f1b254246369862a9ff33fe414a508f8a3e145c6cc508d809e026a845c07b00b60724833823d0cd242263698674a09f413c335508783660d1a842c05b20cd420e21a9064a0e317fc8388c2c9f73348462d906701ba3ee24a5c94b0aca418a840c6350da218a283fc049013541f62ff8565157941ee213842b1b2541e634d861b8172186c31f46198cce19bc30886190c3a1a6482350778c7202e2839c0b90c6a18e430886150c3a1a54823d04700d941ae3678694a0d319bc35c8698a0cf07241044d5f83162536030812e8d8f41a43638c4b01b641ac66c46c7a08a3fbc6a38d131a620724833827500b618042ff85c10b7208942cd85331abe096c28b82090cd61854363858d129a15e4838c239157d41562ff9054a0df0d3c1d75069830e41a48228d131fde41cc838906ea0e701ec698506fa0ce09d402d80b90c7218543358d31039241ba835c5ff20d60c82838d07320db408c66c50699fde419c8228d1304ea016c2ff85fd18f201e4698832120da41c483480b9065203348398cd91ffe33040bc902d1ab641d60d984c6a0e705c47ff8cc0a0e3072413a805b0c721854335906f8412145c6af506d8bfe0c8463c80d519b241ae19c8d46a0d301e40b781810172035466c50678bfa109c2158d519aaa3eec6a850658bfa132a831c94d0ade2542830c1810651417e03d824501ae003282ecfbb1b29416e03480050241412682480b8a0b30214149862b20af1b4c33e5055868e0c82826d04d0171414e367864e961b2c442b78b0ca0a3193c827c6cf0c71413631d904b9f620482824c63d052e1a0630c8680a08f00241d4400d84d617f41498ffb0cf6003402c805d0c2232f466386731f7608f42a48cc8a08b09fc8145043830e0ca2820ccf9048634ca81fc6d10c9540ee02c803901b604dc806c069201702e47fbcff70c3940162c78d409feb144c1d74fef9fde358c2ff900d06413fbe7f78ff50c020a1c12d4fef9fde05bc81d8ff51a8601ec1298d6304ca063c6d48ff30316333c02c818119d6038405c86350c2219ec12082930bfe3ff619583209fdf17fc7f7827f06513fbe805815f1fde35f47fe8ceb067206da7fed03b1fea094c6b18d431a5a016c132807b048217fc8028ffd0641406e80d8666a04705ac816500ba016408c81f8c64a04740ec7fa901904fe34b41298d630bfe0c841959022a07f08946be503d8da2199a81dc1871fea40e413d85ff201a0c9281cc60104b940de21884caa06b1b443485033817218e430a8695074d40c636986369feb3fd46be502f8cae0692816c5ff0bfa0562815c5ff03020ce41924ff59fea40a60c39018a04f02e431c86150c9e048a812c1871fcd3fd67fa8d430bfe02fc13f827b1a5a358c12182451a1a320c027809b02be0c84195833919d6408c1128c64a047408c09e8cb2a0470384802805b0346196c30a862100e14086103901f8ca21b24336501d824201a4325901b8da21872809c6d30c853fd67fa85fd12493fd67fa8d42a01b0cdc6be4ff580f6403c1959013201a17fc194826304fe09ec6968d6300b63fd280cc5ff0651405e30c866ea02b13a42a55013831e06046d484b309be249a808c66f0172186431e500f8bfe0c827ffc5ff0bfa3ffa806d005201733ac6be90098bfe401e19c8320a00b05bc2ff85fd02e23ffc66750038392081a800c4cb1b513ffe07e815c9ffb0cac7fa4ffb85263fe605c867b1fef1b4431a4ff58bfa0394149867b0c2218d405c841b083a3fc27f9c5fd085210947f8cd9d1f7636927f7c5ff1fdb02f47f5c0bf06513fa62ee860a973b07ec5ce4fe78bfe17f40ae4fe5886a132a191c5d70bd90c8619180c90641074e2e8838508e107460e881d30b953f8e2e682f90bed3f862e6848d0be93f7e03a83cc9fbb066426b4fdb8bae18327ecc287065d3f5e2e685f69fab177c3064fd3833e0cc27e8c19b06613f3e08281030b953f3619b859e9f9717342fa4fc98366138a152c2b7054a033a7e3c5c10b6a18127e2c559072210427e1c44d08aa0dc400d86870da2183a7e0c5df06260bb27dfc01f005a0e6a7dec4351f453e561ad8f949f7710bc1ad83fa973b174c17982e297232e445ce853d0a862e625cecb9d0a7e2e5a5c8cb93172215045c64fb9852a199c368867a9f6f02f406084c29f6b030406581b8877301941dc4fb380be03b403b4fb18d9219427d7c0c70061073e0e681cf0b953eb6032842f07713eae21883fa9f5301942fa85e307813e9e2cc85a104fa3e9621c80ce9f47060c2614fa1883611127cfc0ed02fe06e20e0c0ed00be0f2403b41bd8176030c0de41bb838202f40dd45fb891e17ea7cec5cd0bf53e6e07882b89f331b443514f9784fa161a7cac42f07e513162e981fb0a21130626280cb09813e4e10081f100613e462ed8f8f890217ba7c6c3dd093d3e2e2ae86049f130f742524f87820a055a7c2cbe108f62ea27c1c5db0bdd3e0622c845b00613dfe2f785a705b13df6162830d05fd) (ReplayFast.packedGroup 6 0x1e46a58d3504ca08f40e481c71a3633ec10b8d668c87352c2fe85ff06560d0c0be81592046057c63e8ca100f2035c01e80850c561b4c33e829304ca34d2310c6010c421c7c321834302fa408c12e4621865617fc38e86208c8717fc321471f8bfe1c7c47646438e3a2a1a144c11b20520a24321871d054e1c7e18c88e28e3b0c641888a0e8c87190c1438d87065e17042d982210c02143438e821b0b7223ec58382ab053a2c4429e832516151c7615382f9056625444a2854312a5190e1448643054e1c7447146438512190c507871d8632359a321c2890622359a144c5ff11da0aac153829d150e0a2483085ff158616cc2e085b90c02086c110850d13f22adc1898d870a7a2af4192c5330a6e10dc2c242898bfe061c192411ba0520a2408d85ff0c8627e438e905f150d1c762ff871f0bfa2ac4300834105420acc158817d1586056481180cf03662ad42598d770862105421f8a9a8c870a1c2d985c10c0217fc110850d13f22adc1638a8705f20bcc1598ac512e6190c56142c786260cba144c11b0bfe40a41448d4b058e188454342c79a623ffc6608d4b20c617fc1a189f902fa0b1c17582171a250a2683185ff0bfa0a2454382f9068627e456287d902fa05640d98f9115690a2683185ff0512188618989f885130a341448fff0bfe1c8438e8cc51a6a34241218d1b19f60724112823f18a2328433b905102661b3c3108068a0c717fc19f8a8720c327e482fc3131acd41560d983429a13085c10d8cfb0486352a08dc11b0632292a321c1df0a863422163c33d204631bc63c824719e908ce0be902282370c0418182c7058a0afc11986432052046a0cac0e301720654220411b848231447ff8cc520aa31f4073907f02d6328466f81311ffe3314073907f02d6337c0b88ca100b2048432586510da21b24320866d0236400c0218d1b043233ea82ac247048a33ec1118d4a8c8740a47ff8cc520aa337c0be902318fa328406981330c8541567ff8cc501b604dc3214fff830a3ffa321d05100ae0904034861d0c3e1b4436986670c86400c68d811b18fa091c1228cfb042a352a08dc5fd0bfe328408d815f02b2056c05e801f0135414601b8ca0a05340a4825c28304f60032822c2c506320c0281cc44d0b5d409629b8588a01f09941338d0ea01341841a350078b42161230ac429084a1852802c0e720fd323e64781311971062e030818b02513ff6143800c9f73412c02d863b0cda02e42ba820c9a531b443394c6f9a5231bc63a4da3826e01a26ccc5fd1a763eec69c4d8d8d9e19aa6a0c133024134de06e80d7186934a6124824519e130b632d8b0d8d9e188255fc5fd18b63eec62b49e180b6425a4a5c5491a411b1e09b81a28c2b34847dd8d1e8a77016405c9051024d00362ff8321129641145868d211fde1b1c6af89e11a1e01ec2fe8fbb1a3e10ac2dc85c10a76039465d86150c0217fc195833919aa05c4006859b1a5208e42c78515157d27862fe8fbb1a3e10ac65d805901ca09ac2ff90550642060484a832b019a41d4687807b0c2302e431a86110b2219ec14c494b8bfa252c82a9095019a27841fd802d2049308e07280b893c3252c5868d709297016c30a8b0d1abe3fbc363826b208a18042e085b9184608942cd85331296368c2c785171a7641c47dc494b844a075c2ff85fd1f76423c616894b03e6164455f89e119db0afc16c4c2d8bfa3eec8478c2d0b1e41f411c8d40985b20b48388c47197a04cc64a4c238c2a2c3436390451fde18042e085b90b3614cc6118d090b1e145c12d8cf120e2252a611c5c10b661804286822b19da30b412d8c230b1e158c6a082431295308e8318243049234e463a8d410a3e039c0248c23013e13f42058d36985b18048498c2d04b6252a676c05f0bfa3eec6d18c2d0b1e145c8318c23207213f407380491b1a0f1403b4c2d848634ea30ac5ff0642185458690451fde17f42e085b91a763eec29d8c2d1a1d33a60658328985b17f47dd8d390a3e2fb230acb0d0c2a35c482286151fde1b1c68b85b90b8217f47dd853b0c0216746b6851f0b2230b230ac07b161a357c36390451fde18042fe85c10b720ce42cd853319da426482f8ce902e2368c07086151f7610ac6cc4ced8bfa34846948fbb0b1e347c28a8c2c9903038406e8c40961b1b1c8228fef19da401c8028549161a0384807833919d12c367f790050a9242748038ced084e01f4363826b208a18540b781711ffa091467483390c0217042dc859b0a662c341478c2d0a2e408c6404b0d961615ac5864ffd839217fc11e86730c2219ec7fe829299d318042e085b90b3614cc82f8ce88c2b016c13585ff017218d431c86110c2a19ec335906706420cac2b58298a00b42748038ced00b63fbc213807d0d8e09ac072900519ae05c405c86390c2a19ac8048c47044a35046788517038a0822804c05b02e202e431c86150cd618d4308861d026e01a40038d410a2e0822802cfef0d8e01f42138ced200e42740729005208a18042e085b90302408c63a8c95049233c4112859b0a663504623858f0a2e04cc4165005a00a05c48048cd6a00b016c13590051ff142766768fef1abe1b1c8228cbd0a92426284dc67520af415c14a50998c0217042dc859b0a66333482fc58f0a2e30b2803cd5f1986415484a80cd030217fc190905f02f217f48038d76a0bf)) (q (ReplayFast.packedGroup 6 0x418e0998122a0c3015c09b8122a0bf015c82f43e98a920fa2678c26f19e1417e05c86350da2187402b803b00d941762698b10a0b72c34353504780ae41ca81dc6071a79404683d8d9d084636927fac2431a69368e31a80b891cf239c18c88d29b2b1a441348d349afb072466b4d779aee09d413b8d1a9aef34b41398d8a9adb41746cf4d0da0220822682c6071a8533fe18989ee94ff0c4c8384a078bfa17fc503831914fd01a602b806899cb2c3433f4071a01601c266cc0db12e7015c0384069807201a23acc13701b6099c7f9471f80f6335c26f84d30eb11c7602b900c8d2309bc1328d4a8757015c38f412592e604940be8189030e05bc06580c90186015c2fe871d1a4a361467280db026e34f46bb807b04de085c6828039207601a430e86d10d2233646cf8fbb07f6365401783490426144c1d54cd98196032421184271b2a36a4561c52d0b111c76092871d1a1e0494662861512e605f466a8137030e346c561816f00ae01ec137900c998b00dc64946158bfa185238ec41f12e605f40c38057198a1a44368861d0e3a00e466c8cff19bd336638e8039198a1a44368861d12e605f402b8cd919ae33fe06d8da299e309dc6a14cd9998a1a54367863902fa05bc02b806700f609bc6b680b901b6320410d8cd88e3b331434a86cf0c7205f40c3816f00ae1c7410b8cf119f6334403d826f19fd1c7666286950d9e18e40be818702de34cc38e807b1ada33ea38ecd330236032c06480c30c02072c10982150e3a35c42a490071a1935b602b826f19ba33fe06d80b899c30cb414c471d819603242fe85c10b723eec38e8530998b032c06480c300ae17f46628ce119fe072c10b82131ae2144c7dd83fb1ada0d241d44cff8196015c2fe8d011f760fec6be8cfe99e334cc10b8cf099c3015c0c38cc51fea032c2fe8ce11a7636646be83fa9feb032c06480c30bfa36047dd83fb1fea35fa670c07b198a25cc0be816f0196015c2fe826f2076338c7dd83fb19c235f61a483a6998b25cc08d817d030e05bc03e8cc50a9234d466b82771a66085c81d8cf0998b015c66290470a2641bc686852d19fe085c6b64d0d9a1a085c6be50478196032406182130b12072c6864cc580fa25cc0be818702de032c06490470b1201f402b851320de14b46bf8ce1198a34e2823cd8b19d6350c662c26f207525ce092811b02fa06240c38fff02de015c65d8cb7198a332c06d9061197a01ec13780b90c6a18e436886cf0c3a1a548238cc90a9225cc66750478196032406180570bfa3eec1fd8cc71feb00bc1a48ff5042525ce06580c900ae16242968513208e331a0adc4d3088d04960be8189030e3ffc0b7805720be049465b8cc51996036c139906120c602e431c86cf0cd6400c65e412582fa019c0ad812501b6320466c4125a0be05f47ff816f024a09cc7f98973026e322a80ed00319ad3fce02b901f0d7219bc1038015000e40720add05f02fa06240b78057024a09cc7f9815b19ca04dc80f86b90cde400c69e501f80ae1894329905a9fe70494139905f02fa05bc02b80db1916335c09980f72006407c090415b824a09cc82f816f0196032402b815b0d9218ec33682070416004428980b90b12192e2168ff282b7192c0ad504fa09e082a325d05f02fa062425984df1489056e32e8651024a417c0be80cb019217f48388607140e056c159858519d5049682f818702fa05bc02b905119be036c09b80690c3a1b443258124a0e317f42ff831113e1056e0b780570bfa17fc09b8121034603d40ad505fa0be41c2390cfff02fa32dc0c38cc5065a0624665906102de032405c86350da219ec14c858b0e4141c67ff8189199641840c38cc504e605f465b80db02de015c83180b90c6a1b4430e8c87006e04f4034506380f632f2830c5fd084a10a46648fbb198d417e0be818700ae0bac8288cdf01b604dc034861d0da2192c82f415b82be056a82fc18702fa337c09b816f00ae328407b8122a0af352c1758cc0a063006c05c90310c2519e635c86789fef09f42c44f9980c20634095468b8d9e1a2a34dc6850d35342684080b898e318dc05c4b118172111c7cc8634961709f42cc4ac381b6034c66a823318e12af61be8f9292e704cc4b943258b8216e41924ab780ae034c042806b156b2c343164a9b98060f745c6423b80f608ea543c311065d25ce09e8cb692a31ab43428632928b19e435c863091f703ac129908c8c37186c35648058f2a1eec4d9810f10b11e563ca810d0222224a3cac805022e1e52476c67900361f6635c86168e433ffc06581890b0a332c3038cce8e3f3fdc0354675803e01240b6815a8ce718f405c46219ffe3312144c13105b5056615f82da8237046c14490291ffe18846a58cc500b2056466f81710cea032406581891b0a34d4070807b04ca19cc6c585850b12162c2898ff9211610a468d852d1afd19ce21686728ceb3ffc3108cc502b2337c0b880591a9617f42ff815d005a34d433a871f1b1619cc20c842707f63602339c26500f60384339471f99be1c7421c8d8509be134c5ef471d8c02401a33acd4b1a6a099403d80e10bfa03341fd8d810e3a0a0468d908b0392144c11e857f0cea162c82b471d9a9634d4132807b01c2362c21386738b223fe20acc6211a9617f42ff817d02b2408c0af8c7d194201e406b803d010a18a4368867318fa) (ReplayFast.packedGroup 6 0x35b465383c11a0a072403d80570a2641f483384250cde332c65686b905d604cc80f4ca7998e33ac6534d6d992a33ac65e46518d2a0e9480386951ffe335c1d28aa5214219446908d05999232a4675c2eb02663fca66bc1250bfa132c85b4aa5824a036c06e906d212919461a7842300fa42842fe85ff024a057407a8fff00ae02e431a86370c721b4436986cf0c3a184c327866b0ca22a9465d906319252a962fe85ff024a057407a8fff00ae072400d8037190e0bac80146519ffe325465e86511a1d1a561d28057083210e421b80df216e3ffc34886951b26331c653807d1b311a561d280cd0d223ffc21c90b70d2a144c7dc46918d22365469846958c024272328c13313c10e9608d812500ae17f42ff8aa5074a18846c5815d20a200b465081330ca201ec13885491b020fec20c843101be36140bc900c8ca334d41d2c1250d2a41941d28aa51aee1a5409285fd099642dc6758d6d0bfa17fc092815d01ea3ffc08d805700fa109c2a48d0f192a32f409982eb02421944364863b0172036c0698cd7204631d2675d0b70bfa17fc092815d01ea3ffc02b8d431b52341403d864b0ca21b2431d8ceb01710e9634a81250bfa132c34a81250bfa0e941fd8d39805a3f9a675c0db01a633aa1d2caa5074a404485b8d770d2a015c06f903b00f6424c05c4695954a1a5469c8fff19e242dc06f84190236015c81d807b017218d4368861d1fe215246b6c6071ad93fc606f8057199e36768388cb29a73046c0928d9d210610c469c85491b25341602b8ccf196634146964fb981be106402b90791a7633246548da580f6366601b813320191a562dc8aa50876031c2fe85ff024a057401585c1074a03342988212887717fc2fe812502ba03d47ff811b087610c434a8d4182ee333c664894b8a9232f234accf101be106408d80570d2a366403d80b90c721b3c327894b00ae147c6678cb31a0b0bac6a0469581be106402b90791b4a348469d8cc91a0a32a221dcfff074a17fc2fe812502ba03d406f8419216e10ec34a8fb899d733ac8118c829f7342dc67880571b5234f46928ccb195a341603d81c905d604cc7dc469599e2037c08d80571a0a366403d80b90c6a18e436886cf0d461a548408ccf213e34b26cccd430a3e343a682ccf101be015c682807b20e52a9609285fd0bfe09f406f8aa5205a0574012908b0c423284099905100ae106421984371b0235fc1a790ba954b2a946cc827d1fe216126ccc27d154a16146cc8125204a01941528a069fe3049415a90a6954b2a9421c90b7086e106406f80571a7201ec13780b90c6a1b4430e90c4954b10e485b84330832366406f81250bfa17fc7f88d3b00f609bc7ff815d199203d455283190a753fc67f88439216e106406380df04fa049402b85fd0bfe3ffc0ae802b01ea084c289906f20f21a5c13786c9197a325432890629fe310e485b84330832037c09285fd0bfe42346908d3b04e601ec7f8508d887242dc20c90ad069e01f406f80572065366606f827d024a17f42ff8d99205a0574012908b0c42328409990510236015c20c8433086e360485e8d7ea11743040674d9981be42fc0928d9920cb430c8164d998bfa037c85f90251f76419413e85850b12144c6cc826f00f6049402b90a5216e42cc05c86350da21a8c84590b11a41422e2c580df02360f74221506584fa037c85f85850b1616242898d9904de01ec02b85fd083a419485b80b9211a18d431c86d10d9e1a8c34a908b0886367c1fe83f6a17f10e485b8437086610646cc826f00f609f402b80b90c6a18e436886cf0c3a193c85f90c580ae3ffc6638ca720e300dc83850bf824a015c2fe85ff211a3ffc0ae8cc901ea418c6544ff19ffe057466480f5213d366609280df1b323fc481690bf2187429c860c0eb01e205b285fcfff197a325409980370236015c21984371a7634e485ec3e3217701ac1d390b9a06a18726ccc0df04fa049485c90250b120e942898d991a1e01f420d8273210642dc85850b981be10cc21c84371a1e34e469d90b704e6106413e908d82360f7484650b782ee05ec7ff8ccaa11b01f402b90790172144c31a85810da2162c846507980ae01f483c906e955f14dc5574a7f89963612503ca7f140d35b62fe8d6c9297252c6964d518bfa3542849c6390d9e1a5484950078c02401a84ec5a10b013fc620c841d0842106c7f88ac3213a364a827d04f017142d613690028d3f1b4c34f509380ae424a859c5fd083e106c6b650b180ae02e431a86d10c3a01b40038d0c855f0abc06750af81e206e2849c3a5074e0eb41a4834f2152424c6d250ad84de42ae1398d0ea15317f41fd50a780c609e406750258b8216e4812509d8bfa0fec1aa802907ee180413c909d019d2b0e1408ac2a14b17042dc827d0b12420c29b507d80ae41f26cec43508723672803c281200d409613e902490eb0cb443a5065824a4192851c2eb1fe5428613482731a25427e175853aa103015c2fe90810ac6110c1fe83a706920fe284ec0eb082d362e7f78d8aa13300d40445097961a19da823c0dd0846411a837c41b00ae41ba1d4c0570751425606e80d318f1423e05c86350da242363518442a117107c840c057075941f62898d0c8c7f18fc05c507b99e241ea7f8c5fd1fe141ee69a82711b1541d605c86350da21874036503ba076350a838c13300d5))) (q (q (ReplayFast.packedGroup 6 0x42847ff8cc900b20bac10386670da219ec6aa811b0bfe0d0c67180e1065a279c14982391a75022e08d8fff0b6617f42e186010bfe01f431d805f043e089462b832502fa408c076902d02ba09840af801f05ce01dc3258209011631bc1ef832b0366190c03e85fd02ee03947fd8419084a0f842638d2505d623721efc5b30b7206fc17d848f0be9022e325860104c2315c03e85fd1a26326463c8cf51a62415c0218247038a081c46e866f07ba1ae4318808a8413315c65d8cc1199a32e46358c8718de071406b803d010a18b431586cf0da61994335867d03ca082429e8294864b3ffc62b807d0346188468d8cdf1a96361c67d817104ce03840e283251fce032406581891b0a107c68685130a2e16246c54325838a099c03e811b01ea328402183251a1a08241ef87d8864b01f428b851b1b1635fc21b8cca83470d0c7ff8c570c7601f408d90a1140e0f841f183dd0c8e1cac05e81a319aa33441758d7d203a19bc35c8617191603dc19241a382ee42847ff8c5714de1944070832d01723fec31a82410da241fc32b815f034529be66b8a6f065a31bc7fd4a6f98f233d46988247007e2a92395cfff18ae428432385fd0bfe057407a872b19aa334464582eb038a010c10387d980361f64337472ba05a057c0bb90a11ffe315c32880e1065a02e47fd86350da2195c0d1c1a30262323c1218c948ca3315c6898c9919ea415c0e290210bed191e7ff8cb7198232e40b980e1065a3fec1218cbc8c7704946288c4b0c6e09a431d463780fa05f4816815f20463ffc0928c4b187a34dc61a8c3904d201640bb803d0c8e021431586d30c6e308a323c125048a311a31ec05d0e56331c56186508c7701f47ff81251896320461e8c4100b205dc1968c3901ee04c431d818918be1094813463b824a3ffc61e805900fa17f4816815f03461974364863b0172106421284cb18bd17de07b81310241065609281950436087462743258086006a0cac125032a192c53f817d01e2408c08d8fff14e6318c1928c7d0c02105431e43258b663ffc08d817d204629cc2dc8c450bee170411186010a1a318c15082b30c8e0c946b88601082a29bc6414a73867a089c5394c7d8bfa17fc0ae80f5004a046c7ff860104fa033c20a8419087242dc6788d3b199231fc03d8c7c99e333c45034c6398c6330a622c125189d29ce50381250c02311462d8c3d05d60f7420a8a72832b04940ca8a7e8d2b341450341958d2a089c11180ef032918f631e8d708ceb17f42ff86748c7b281c32883dd14e60bac68785491a5906561a0864b1ae217042e181d5140e017c7ff8c570236180403e83e107c60f746998cc302ee318c53984150822012468b81c9200619bc35c863d0c2e1aac684807706f200c407a801b032a322c0218cd09a1318f432980b9024203dc0718c8a9a0b0f746618c6314e533c61ee8a7298c70bac68b4a7394e6280262bc05900b632ea34ac11b1ffe04946228c5b188230f4139817305d61a546328549188d1a5603e805b024a1a5420d80b90c721b3c3358c57041a07246234c5784fa04942898589086e318c28d8c56825305fc0944ceb82fe033a66bc0e101aa31e2561c4371585332e0e280e50836099c02d8c231a1a18d428986d10afe19ec2c58cca999f177c2d74ccb9fea0a52539c31114e533162c984469967134c0d34cad80b6082238ec4370b8216e430085a10e3932a631d80b89847106c6114c838c0216646418dad08022e42649c05b05d6413a539c5fd0bfe27e44f883dd13d529be537856f14e529be2fe8a5514de0f745164c7d81b214ea552cd09011129fe62882271acd278615080ce92970a8c067471d8a6e160234ac12501c63102325c64b04de09b468d464ba15634d2323c3250b0110ee0668328874b1b243234125874a412c2ff812506520e921d5c27b06510e9609280570bfa17fc1d283ab1a9618840ae8aa5005a10ec6c083fb07f21064219843107fa34d483d8d8b1b0a01ec0bc8ca9017110ee1d58621194204cc1d28aa520a2046c03e843b1a3634d434885491b16192c38e81791b0a10e4803464b8832108c5618d7e887701f41d58621024a3284099902d02be0e94552905113c2187c369862b087605c466f902318fa1004043443b874a0eac6a586210bfa04946508133154a278430e86d10c6a099c03e8057017210642128a7e87570e9409285fd075610ec34886950c9617f409280570bfe3ffc0ae8aa5005a0fec1fc841908620ff44a58c93195202e403d80791a7a31d4811871e995318d436886a3194f16442214c9380ae350c6678da51965252e6ad86071ac51a562199006887717f41d581250876192e81b90b688770e9485085fd07563eec1ea843b1aa2347c06e8fff194d10ee1d5864b0bfa04942ff815d005a10ec1fd464b824a10cc30acd3921510eae08d86151ffe350430a85fd024a0e945528fff19e2015c34a8cc9195234ec01b813300f60eac05c84190c96132c6cf46958c2a17f409283a5154a3ffc678805700fa1a5405c8419084a109c80046958236194402b86350da2187434a854920e2325234ac6350da2187402b8d9c8ca3252c6674615874a1a54803869519ae1a5409285fd09960e947ff8aa52142015c3288d0f198a32ec6498d2500f604cc30a900c8ca30e9434a86511ffe049455285fd0bfe0574012802d2142) (ReplayFast.packedGroup 6 0x24412e503784ca071c121823ca05f10ac28a83aea05b164414c5025830a25327f9c42f1fe5408e1858308a043095480fc0eb013d3c5e11c85651e2d12ee25d85710c11407604c816ca037139c2805019854e0d1a808c2f705c9403617c8f9ca00f07cc17150038aca182a800c5c50a153fd622b81d29fe70d6c1dd43a38aa616821ccc39900460e8a7f8c5c10c093f1e1aa839a9f870af416c4fb988ae11ca7d6c45708e90c0e18883029f530acc2cd4d858bae36127d3c1fb05d13e9607884db03063e9a7c3c2bd06260bba799c1ed00613a7e23c84da9b5b15942a74da98b6e18126d2c1b30681368e2788030894712cc2514d9f8bae17ba6cec2b3068d36662358d958b4a17ba157c457095d0a7e14f82ae9b27137c6c3c1b10356033a6c2c4790bdd36060c884de9aff045c0b34d7d832205926bbc1fb05c535c61c584709adb01f403d8d4a9ac70bcc1744d5b8baa17ba6aac2a7067d35460cd81649a9713a42a84d47889a12926a1c05b0d3241ac80b9077002232b26a0c0e9019d34e61a983c3077134de028809c9a6b0fdc1fd8355082d34ce84886929a630d3c696c3af1a2742e403644a9886a05f468984a90362130a692c03b1a4303740364d1f8092027268dc18501fa0552689c4a91f0d343e2c685150af132ee0428cbb0349073e2e581cf006213bc1014d0d81b201042028088986b090c0e38c349a1316c43024d05830206fa680c03900d933ee29185290b9533e62e8860499eb0d7c1ae85ca99e3406c656408b81163cca675c72b0735338e7d384da99c3107c34a4cdf806a10140358cdd956a021a18fc26d039201ec02d86730cf20c7a66bc06119d5335606481b699a309c483b4ccd8aaa1812665c31d019d33260c78ca0998f13542204cc386960e9a660c513077532f60d280871977424432c4cb9995a00641d74cb784ce145c2c7857899430a0c7d24c99886a0efa64ac97320b61102647cc2d0349322e1a98c87886a0ee2641c405010d31fe2ac841498fb13540d24c7b858a0c0263cc009074d31be2e6860498d71a548174c658506161a631c4670239317e1a98194928b2514042431f847e0bf418f4c5b8a260652628cb0d00d9313e2e985cd05f5312e28d871f2109311e1a583ae98830a0c61ec437019d30e61c28410986b099484d823c98470a0c1934abf805603fc1728202956f0e1c2ac8aa59f8e142a53fc30b066129ce17e832b063d29be58689728fb32c340354759a12e01b2395c35906ae172a390c61d207e048a33bc2570c0919b60f186650ced049e3368fb1024d1c7e83483ae8e3b01e482c46d380f22a92368c05b1a191b3e02d904e8d9b114c7e146cb80fa411a30cc05d0c311b2606f844082b7107c0ad46c589621c7a361c26919c10fa603e83e88d8301e455b46bb8b9a3ea235cc0cd0e391ad60b890608d6705c43ac43a9883a0ea2358c079213117ee2e685fa80db015c036406f80ae01ba035c05700d5081e02d8206811301e4044423d80f608f2042c07901090f9e03e83e6874f01741d343af80ba0eba1d6c05d0759083602d820c8417016c105412780b2049a091c0590245048602c812087cb01f41f2408780f2021a11fc07b047d1ab636786c08d3b1b3c35846658d9e1992322c6cf0c891a563688da28c1f1b4430746918da21a72342c6850d991a3e34286c48d131a1435d467b8d0a1ad233ac6850d5919be342868e8cd71ae436546678d721b0a331c6c90d651976364865c8c271b4c30946518da61a2230bc6d30cc5006e30b801a8c27184c00d460f8c1e006a327c05b2169192e82590188c8f178c7f0464389b23ef2286c5cf0a190b9e2e982e68427018c10944738ba211ca257c5fd095d0eee03283ba80ef017c03b412b80c204aa285c5cf0a1514462e785108a1f173c28744778ba211da238c5d108e111d62e8847485cb174c17242e98ba60ba2171c5d305c517e62e685f8861317fc18443bd80ca0ef21dfc065077d04960928abe8c7b178c7e5463b86b63eb20e0c04d038118e60928c648c6f049462f4635824a316a315c125189518860928c468bef049462045f5824a30f21f1c12518a10f862ac860487bf050c0d2412d80c204b2094c06102510f0613480e1065a0a4a097c06102fe04ba104c55d0821068e0c184d90371065603283c08237060c26540b983061322045cef305d63a7a021c08b1ae2010c0458d66808702e40be902300fa3ffc045811b032a0cfc31b8a0707c20f740d18691198601640bb8209043231bc67c8c9d18f6010c06b8aa4841306540458d4683473ffc045811b032a0cfc05c817d20461804631841519e102e60458d67032a022c622807d02360cfc50383e10172086434881a30d22351c66e817700b2038419690411ff5068e03e8fff196e3304323832d0c7902e67ff808b0236065419f8a0707c2311403e8c5718c642840d1820902de0f7c6a38cdd0bfe03841968ffb0172279c31c82390d9e325432785f687bf3ffc65b8cc101c21c82104cfff02361a5433a805f0b6617f42e185c10c0217fc816815d005605b417280e70132080c285838700ed022e0ca8fff024a022c62d8d811aaa332410f8225214201646908d0105d60714103866f0d7218c4104817d204640b463f815f064b01e406b8249007e0212104c1950116049462d821f1a42089468081c51b02)) (q (ReplayFast.packedGroup 6 0x134c6b68770815b1d7c3be873b07fa027c02480a102be029400180ad00fa01ec78d8dd91cd205ac75a813d00d6188c32e84d303491bd638291730de21d7c39d83fd0dea030407383f5005e008c1aa836106b61df423a84e50e0a1cec1fe80a30aa6080c37b46f58ebe1cec1fe876320fa028404f80230092013c37a83f5085e139437bc73b00f6154c37b877b1da205ac26f8eaf09a61dc41b587488ef70f3439981df22ed1bde03e8079080d1bd60118fad07f11bc68b9870500f201ec378877f0dea154c8ba877a8de31c148b9807900f61bdc8be8ecf03ae093c3784ecf80fa01ec0c480791c46154c39d877d07fa3b3c8bf80eb20423c7483e801d00923c6427e8733079a0a8c21a80cea2ff01ec03e859f0ac2153a8bec7050e760ff48bdc43109560fda37bc73b0efa0ff4272c6f70abe01f403c807b049e101c2a881d706ce13942875179886a34e23bec55b0aae35b43be46f18de21d8e2ab87628deb1dfc2ab86f4a2ef0dac3775173a2e61d7a8b8c36b080d1cfe24484da8e7b06cc26f473b80fa01ec39d85530ab21cf46d6873e8e7745c439d85550efa1dec8b9c07d00f636b28b8d17722e615748b8517780f601e48bac1df049d45ce6b686f4a2e335b439e516f8bc63f8a8b6c48d08e216f47e5516b8b8e14da8b4c0dd0c3334b430c50e5839243928b3c5430a8230828b2c36b20c5458e80d850109d22e52833c56b0aca2d525cccbc706d62e625acc53d0a862d625a9cb5320ce2d32650c05f01ce32828b0c4d5088d347e0738d1ea2bf24ec1b58918a2bb13d4018515b869a0ffc1f25159808e13f41b944c7886212ac26345818396084a2bfc57f019a16028abc26901ca2c462c98b10a2ab014404d51538bb217b28a8c2bd0b5d43e628f90f8a29f05ac04e514d889a11a265ec03d1979452e3348caca29312ac0ab514782e20384813514585d61c4a8a1c171228303dc091513f82f2048a89ecfb9073544ee1478334a26f058489b513980f60724309513781aa021a65ec161197944d67e591338b7a11ca898c5c508e944be80084749fcf030c0128fe68d670bac359512d8aa6434a895c4bd0d12195230dc61b088944a611c8f7ca24f15ac892c3131fd1001606e82670d2a409c30e800500d5448e0e486d0a10b09b484251218c2e19f288fc5570c0944762d382daa23713b428641a183421b4229cc273214514d629c85bb0a6944660618f4f817606fa7a0c5d70c113a362ae8099082d37560e290fc8dcf031c01486e69b9b030c05d81bf1d2d1b9e2aa83f48dc7373436f86e3026e444423c84d70ead1b8e06186e301761b7c0df86e7018e030c03084c91d1934b600c80071a59373637186df0e521d5c8848dcc8dc70be46ea8fd70bc644243718f4100c63d3c77b51178aa6142a88ac6510c3d3a5e030805f1d2d442e0c884d69a6734cc0434dd585f23f5c2f191091e82442c6ea51138ab61812888c73100ca017c1e8510f99ca0a526e6c0c30176017c0cf81bf1b9944362ee856b0c11442e3ae8f4f8a363d3a884c0c701861322883cddd0272371274bce631d2e36fc030805f220b04c46e24e9780c2398c02f8dc89cc7398c09b813d1c89398e72481331d11049e093820c9bab018c030805f1baa3a5c0998e629e8301947a0510386263f52373c757033e1ca236ac6e70da94406032806321ff13b429b50fd84ce1b4230cc619195907562e285c903a943ee0e290f984ea32b287bc44118a3314435350f58092039c03b46a188360ffc1f283710d161a82879c437077543c606580c1037d43be06080bf0b1143b620583f386aa0fca875c05902f219ca874c0e902d6026a873c4ab1f294396136820ca1c7040409550e188660d8c1fa50df8bb6293236dc3d50a951b5e36b86db0f22044444746db821a045c40046d78f6e215408789ae8dab1b5436d81170dad1b9e86f86e702221ba286fc10f021a1c023cdc79b01061e123e6c7cf0a7e1f3286ec5ff0c09074e24681d2a1b716ac16e50d98b4617b286bd0cd0b52152a86ac5a908ca140a869c4ed0a15434627384fe9f8f143428580531f8d433e16682e6a19b12cc24f50cb8aba026412e50c986fa0e3c01850c786260cc2862c0510145430e7748ef30a923bea860c1f305d133c6678806c9d373a6c77582eb1e3d42fe7868e37048a3c8a85ec5e109d616ba85dc2c5216b0c6483c50b38492386a705c40107fe382a856c5e31fad3c5e18c8f16a157154c30250a585661682850c11105b5427e2448470a13b150c84dc5db0bd9426615e8ed5821a0b6a1ecc2bd05b50f5e1eb83d9206138ae12382431c55384e70982451da9425e2748500a12b11ec6cc507f88fa41fa849c11108d50c1611c8304a11b00d4698c4231a61422e2e98604a10712cc2504ab5806a01ac55a86b0a1030c34198507f889a11aa83ec051013d41ee2b78fe8a0f308e417f4f7580f609943394ebf80fa109434a4ebd9d7a133c26a8ebe9d7b3dd42698ebca0e703c4838c181019d41b607890698306033a025c04b00ed2d5e2a18b56a0cf150429f8b50a0cb1134250506389d2140a830c40107fe37da82cc28f065d415e6fe813b1bcd414620e8d139a260eb261ac5491869413e01a8401010d412e2968212a08f416c22147d98fb218b2631c04518c5409e02c9026a083071c123823aa077030405f85848123) (ReplayFast.packedGroup 6 0xda41fa8561110e0d8c8a451b187aa46c28dcc14f237a46e28dfc1df1f8546f68de8d7f113946f644281df237724346cf846720c546e60a791b1945e20fa8afc29f07aa20d442c915f23060fd4219866d06d2215a8afc3d522be21628b8c5bf1fc5457e42588551aff0dac6a58407048e4592084c54f1c4604246bf811707aa24ac8af808322e22f9a8afc913171d35fe1ea854f119904262a781088cdb446c29a82150b3d04260848e230cda35fc08b8b8521ef0f541b4890d20632e4c4538b8c9aff045c1ea8a2f12920da445389428cdb19b42eb8727170b020c6bf47278e121c9a486c1df05bd1c9e08b8fa705be077c5c2466d8bae19b4384ce9f0bdd19b63368fa7121919b608b8fa705b6457c87b41098212153e8c1872686d313ac2b7854a821304242ff83d5145e31bc4ef41158cda352a084c29f1c460bf41ea854f21ba16dc184830b021216d42d8866d022908de2b08fa8822b388480a85610a61042603d89a111921c242eb8235046e020c306816502ce101c305817501c604540848369084240c2336c36b202a09c42039165010602040e3866d208136061ea8a2f9c9e40524eecd5102ca36044e8454f9a96153c4d088c90ac2020c8d8824c934b0a1c2d04913922628bc0ef919c849f020c12748cd919a27744d2836b236f020c20351b5919a26940418164a367013c04e51b1850e166a8c6d18d1b3146be08b91ad85b643de2d6846c9c9f15842cc4e219342268c70dc56f2029229e31e886988f2387a393c3f50dd710cc2cc42ad88f6367a14fc35b085e0fd212ec4330b1107360668326812f07dc12d40918122031c04b84df21ba05f42db830921ee46ba04bc5ff18de024404b83d5039a2e8414f825d062628ca14fc4a315bd07360e6817d0122032c1fd8355082e01fc2ff8c6f07aa0ab414f46e99f06290a156c2ad1afe226a156ce1b1afe351c4348f83114d0a7e04881cd01960fec1aa809707aa105c03f89bb1a8e21446a8897c839b02440e6815684bb2eac89b8fda83d312cc7ed41cd805a435c1fd40978bfe0ab412d825d209619dc1fd85b7005a0c240c38156812305440a983ed07de46ac8d986eb01221d1c0f4409181221c9c37491b11c9d024614f8091012e096c0e691ad06111bae1f68151235646cc2ff8c6f236a393c03f8e210dd5393e155825c9c43393c0de84951c4146d61f6815102a60fbc0f451b389be43742db8309235e02ec0db51b180fe35428d7c29f012246b6141859e812f0a7c018809704b907a614f825b04ba025c0f48030a3570ab42d04091853e024406750f7886643da8d4cf8108e5469e2e890dca34b032c19351a3893211ca8d0c1b32039467e18582eca33b0af416e481d903a175c8cdc47f0bdd031e01480c6a3330a1c19a519798de2faa8cacc6f17e9464e2d682d8a2fb27948be89d8a323177c8c7c3130c15031e06383fa9d1b0d9c746518386c6460a8c6c47b17bd462e1898a74a3130e1c8695187830a03f40ab51858bfe38aa8c1c3550a1546062198584a2ff4334607517d9846273a8bbd11d0bd939a61c38e68a2eb066c0b4517389ce14f427f515b8b9a43728a9c4931f3945262f18530a2730f342494bc58aca15bc5e2513789662e7a87bc2ab0b39433622690cca1af10cc839c2ab0b3d4146072908ea09710cc2ce502d819206fa555c311155540862b28f409fbf123c26d4fa7822e425278ec5fd0c093c6e08b83d89e33045c2354ed1870e0f32767c56b1fd13af60be80ce9d6b0e5420b4eaf8a860c8a741c11705bd39a60fb85109c9f11ec3b34e218daa3882715c5cf0c0938a60cd8b149c4b11ec59e4e2385561682375c7070dd635fc3a34e219c9a134c7414e1f88d616b416d4e1b88f2133c26a8ebd08ce393a4cbc47b132d384e23d847d0f7932ee06f90f681ab035465d471d81ae1c72708c53f22a532f606a8cbc8d430d343504e0f9c56384a6ecc0e520590f7e06d83de9a1f037c8284cdf8856343a641c05b2271308e2b290d696af14fc5ab477f81b2320a3bec27b20e51dee2aa85a08d87036466f415b81c6056a213c0e10d850fa621383e88d8300d436047718836456a3b1c189098d1d7e0c491488e9b00f489b473b8a7a406a382c28120951bde0c78c228de30bcc7d346b181a61ac2377c2c906111bb6376807900f6093c37746ed8dde077c3a644e58aae155427280c10142027c0a7802307f113962ab855507ee0fd40a78023014512b60278202815b02b403c807d095a01ec71144ad8e0a45cc3af873b07fa1d8c25684e48dcf0d5423a44ad8e0a45cc3b180ad0e760ff403c807b0aa612b406083f5005e008c1aa835b040638447ef86ec895b02b403c807b095a10cc2178e2100f201ec7148771014a004c001807900f601b430e9035205e389a256c7050e760ff425686e70ebe0fdc0a480cf054645fa256c705015a45cc378807900f6389439d83fd095a008c37b83f4895b02b403c807b0e0a45cc37887631c4a1cec1fe84ad0def10cc37b87719b66386c399c2270b3d1bde05280030dee01b2256c07900f6154c1fb83f5095a00bc1aa82031c3e384471384fd1bde11d436b46ed8e66077c37646f7814a02c403c807b0c4e19d4223815b099a3ed470746f58a3e1862056c70522e61bc43af873b07fa1bd43be84e5015a03a426f875f00fa01ec2a98f1b1d6a)))) (q (q (q (ReplayFast.packedGroup 6 0x177430442d78f2a02041ea883f1a8e0f5416b89390f16077c7e18a5a85af175c43b84e9238a367c23185af08ce0b5c8314877855a2fe241fcd47138e0ab44e74839939226746bf88c48f2b0204048836fa1ae0fda048c36f0121184e0888d9886df0aac86542dd83be395c72a8e59083e01741b782dd05860b04309869319851e2e60b90cd180d1d2e0ef90968e1703a404d444f8b6216d429842379616097208ac5bf0b8e14c2084d1830dd60fea040c081021215542ab814f022a08dc5b58893123e020c3ca8166846f0454084814f010208dc2a9888f0aae20ec0ef870a846f113c08a8109029e02042a983d50e4e08dc0ef874b03be15548de42378aaa0a7c2a9855707aa248c80a82370ac2452429a85c7040a236418482bd0bbe467a393c78b1471113e08a8081021215542a9844f0e4d1d2e0418cce889f0a7c1ea844e8e4f155c2a985550e4e0a7c1ea9015046e158429a91b1134623ca393c29f07aa246c227c5d7164d045608485570aaa053c04088c1133221340418553135e26cc2aa8999053e0f5443e408182120f540a78081114215542a9855717ce1d2c466408187aa02042278d7f0212154c0a78727022a21b43c5c2bd0dae0b6a393c44f022a2e1404046f38cce1a62227c081022a04240a7844f0aa6155444281df05be04443c5444f822a020408485550aa6471c08b83d506d240c42eb872683b716b416e4081822a02040ed844f05fa0f54236c36b202a352c2b99165080e078482080d91289113e04081db022a045c1b591ac83b704242ab8555029e045441c811707b2235a040c1090aae053c08a80810aa620fc08b8877114e2522040c0ad0aae0f5445f890d107a0dac2ab82fd07aa045c203808106d640546a585730ade1bcc8b2846d03b64104227845111d924362aa85571c36244245fc5530aae0da44a14115821215540a7829f0aa60f5408a88bf121a26046bf898e93470acc2cf498f8aaa266a4c0c9a110aa020c4c0898f22de277a4c7c5df080e0d9c5de898e930327744c0490d934635fc48649a38aaa154c710490d8aa60da44ed48bf822a04242aa855307aa256c6bf8964822b053c084855707aa0bf42a98555106a232408a88be9163268c6bf89da9083075c7e14751908222c48df886e8e97045c486811707b2238a385cfc310c90426084870b029e222a11ac21b1fad073e2b0859e821308d43858e230212054c0e783ef0e5e1bb40af85a111f63ccc20b46ed8a2214341ca8da287db0b642d582bb0a961584184859f06163f6211ac70b0bfe08d463784db08f20f543a88d9f145e2f0211ac5ff18de08d211bc91b1c36247211ac3d51c460424385823507da0f5411b83d50dda2e9a380c2b3067d1bb637681df202a418c2b083672396167a376d1c315c108de48d891f046e23ca1f6c3d51c460424385823507da1c044d989af1c9e25e211ac9a9174e08d448b847902be1bb43a58bc103be418c1b39195165d1d2e2eb85ed06d2162c7fb8331066a0c5418b8287051a167c2b090151e821d2c5da8545096e1ab483b4ff7832e066c3ff423587fa162c11a4bbba332167a11ac2350ea3367c5e542359fee1bb46cf8bc10ea22eec6a590150336135c11a85710972181c847828d06653fde6cf892296172c2c2d04ed18b323fdc2d041cf8bfe053c0e7470ba30a1c2a0e7c387082e142c80285c71da201940e74f33872a3cca8cac417200a0f4a0e7c5cf070e105c28585110b8a16ec02781ce9c9f40542b08e4e8e171c2c2ff91972329472e20b828700fe09428cbc70b1b0217fc8cb51c385661dea385c70b238647266c284daa387053c6cf847b1135221e15a859e8e170424711870b2386045c44391c92396077c8ad919d14e9472e2ff8c6f12a547262ff8c6f1851471e0ef8e82a387042438583d5238628bc08b83d507b229b41b488a714cd470e084870b022e470c8e2c2df05b616b42d3846d09fa17b28e1c1090e1621de08b88771f4e2f6a385c9c11b021c2a727c151054a1672385c3d51c9e0fb438589651302177c86e85b702a20a942cd85612046182a727ca2f12ca393c8c8494b856a252a8e0c47f0f6d46e651e91bf177d46361b581df09ce140a74fc46305b5221e08b918d10ef3a7c6cc454f891e3f2a084c14f0212153c4268893053e0f541b4889110ee223c8c183f5086619b243bc3d511260da4448829f202a158429a82051f5221dc8af88648a9f153c44349a586ce43dc59548879c460424443891f16d6020c4d98bbf03be269412850f78bae2ef62f784790795221e2a781091c46221a444c04f0145221e1ea829f110e22245de8237846e40525dec5ff18de2f02444c3d506d228bc14f8bc1177a2b8437583f506c645244448a38910f221c2eb91b9164f4704041840721ee0d9c2f7847907962c9a8e0cb6703be46f616c82bd144946e61b4891b123a40542b0853523623ea447951b1840a23648afc2bd1f8143de0ef8ccfa02a09442b082870b3d221e4608999135e020c43ed0150ac215bc4d8840706ce261c2cf8535043a0f32084c14f021222842a78e23029e04248af83d52372457c1ea91b110fa221c6bf88b306d245bc4574887910a43dc43184e903be435415e8cce90fb0a7c1ea88871afe21f445983690dd622bc1fa85e306c614c443688898ac24642443c29f07aa222444286eb202a) (ReplayFast.packedGroup 6 0x8d417789df128a2984570838b087e2d0a570c39116e1298625984a307ba296c1c88b7a93bf08d417789450716277c21f8b5a93bf0e445bc49dd8ade408c7f44235846a0bbc4a287bb17ae10fc5b8423593ba0bbc11a894509663f144ef84a307ba2dec52dc5650c12169425049df97e612cc886843f163a2e6c3238b9493bb0bbc4ee8d9f0902202a4eec4b30942112c23a49018aa631ba177cbcf13be0e445ef8901128a27741c88b8905de307c1ee836922de30624efcbdf128a1eec5f089dd96e6263e2b283dd0a9616a47c44901928a263c1b3839107162d2458d83dd134236b415d82d9080e091c48049a187ba0c2418588b2931f367c4c0c47908ed25162a9918492674644528491f8a6e14cc489c437077123262a9912e8eef15648c444bb8ea217144ee4235829e08d2177c77717fe2c1453182bd0bbe0c4c177919109760cbc16d833101ee0a242b99146916b15641c890d2916715942a585a30c1522be0ef8fc3149522862e7855921b922160eb885989da143a411c24905bd1fde1aa83f88f7711d42ac90008f4f24d460291bf14ad1d461c886eb8ab2142a11ac9a10ab2469a0b1d1bf14c102064a2898f0102058c37588b282c702040a782350ba217fc1ea88b3110a227c637855302c61eec42c89d5033246d20b1c7511046115c3fb88a1116a1e9c0cc81628fef2e3c3fb810d1225208e5c3893d115e208a442c885116522d608687a69167020411a894508ae174486e8557029e0f544648b9b116a22844a9489f8aae437243bc5890b3d08d604088b3046a1bae24584da846b08d404088b3119a0fdc1fc836106aa11c42468433114e1bac2ab83631f7645241fc836107aa227c48f88770946262a48fc4e9123e386c23684a303be24ca48fce1b17b9227e4ef83690946300a373c4b317a108d604088b308ae1b9c4a2829f07ea10cc44f85e30a6a08d42cf489f8102115c4a286e707ea10cc45386eb0aae0f5444f48af8106260244fc457029e22bc44f8e1b137d227e0a7891f1c36227a48fc91f202a0af42b78a48923f13a422b901505b611b42b7810d03be1e92457c369123e22ba517c1df20c5277e1b48c1293bb0e4423a49db89d630924e4c4b3220526be2598be2934b01dc11848b3916625144c749a187f20d541b08474931f0fe41aa836108ea02024a2c081119b1744465c55521b922ce04085d107aa115c0a790dd0aae155446588b310ba269c45088ce9167232c04084570ba243742a98557029e23344218945116523364658081119a174486e8557125d233604088cb119a174486e85550aa6155c4a48b93010620ac4c0c10d02cd2516274894383be11b62368502927302442f7491f971a22844a1490d89e207b4286490ba23a17ba476c4f103de1432471c1df1f8621ca466c1df08ae11b483148cb8102232622b8d8508e52286041840708db0d9c23a43ed9342020c464410986d2306a048c47908e50206040810908da15548ad809085af228448f409185ae0fb45df809113662f2c040891f03be3eec16c85ab134a140a048c09108db02041fc846d0aa6460a236c2d707da11b448f91b9136522860ef8fc3147922162ff82dc87db22142aa915b07d9221604088851141229e2a98598914302041fb80cd07da032c1fc832708663eec1aa82d7061216fc45084df03222eec56e48a19fae3f2c399913887db0fb48e183ed010222161fb843313450fb6040810901020b5c45083ed114e3eec1ea83f707f210cc1aa8e1b15c6167c29a821d079a2b221f6c8a101020b5c1f688a71f760f541fb83f9019a032c2198363202a15bc4428bc690730c9c18443ed81020b5c41c88a107da229e2aa8d8087db3eec1ea83f707f210cc1aa836907da43dc59448a191420b5c8e48bc091430b5c04088a1175622fc1ea8fbb114e40542b084a31b3e11e459288c58b3e14d410e83d0917f2eb46cf84810ff9229e7088ba491430b5c5d143ed8b320fb429a855703be46c241cc2d7135102462ab8090903b17645f647ef9f06077c47144e58aaa1662236c08106dd04262a9810885bb155463742d781020b5c2ab80ad09ca154c2aa83f707f2032c20c8433005e00b401183550406229c2368fdf02560b744e08be710fa1fbc0ef892a8fdf39547668ee51c2a3a4c773810b022209c406c8179204d0b7604082d708da1fbc2aa83f9004600b41fb836308663eec8a48557005e154c10183550692032c05683d505ba351c1b48c028fdf15541fb83f91f760d8c219914907aa15542ab8553114111b604088a707aa11b46a3881c88db20e404082d70aae154c2aa83f707f200bc011820306aa0d2401680cb015a3eec1ea88bf05bb0bf40ab815f08da35fc16e81111a8e1fba236cd4708d922fe04082d70aa6229c26d847907aa351c6cf8c0690730f5404082d70aae15542a98d47107122c61b5914c914f020416b855507f20fdc219802d0196030427289a302ae06fc0b648a186d222c4465489389d2454446f446d88da242a442c327061216fc29842d7a2b60b5a43ec36b163920768e48c0e85af020416b887d103a11348e489e309b611e48498830903b2074607487d85ae02041ea887d219a2f7a43ecc0f055a2ff23cac36b08d10b5e8ad879505ae020426f86eb07f634d401190e885af020408482d690ef0da44e9483f8bb217ba3c5c56f08c7)) (q (ReplayFast.packedGroup 6 0xf7480a457383be0b6211acacd159225dc4788457128507a608883d88343077c8b240c7829e031a085c4390985042618586ee818f22840d0810b0bce0424063823503d215cc3a387390ed6368c3ba41e98342042c2f38109059207a45fe8bff0dda2e7457b46ed8aca24ca0f4c1a117be068408585e702120b2411a81e916ca26845dc41e9834208d408585e7021207a42eb82c90bde11fc4d087f083d3175c7c285ee8343228408585e70212031c11a81a103d215cc156874e83d30ab45b5843f1791068611a810b0bce042406381a10ae61bbc18581e9055a1d0a0d0c2350216068437682ad087e2d8a376c2ad1765068611a810b055a12cc810876d16d9042e0858bf503421bb44e0410b8342042c38389c70dda3002383c8a10216031c383810917061dbc21f857318211c1e0d086ed1371042e450810b018e1c1c0848b8b0ef215cc16489a1183d1c1e11a81a10dda26b422688c88dd30b2417a82e4821722840638235021604243748b6f0ea60f74611857317991ba6374810b834208d4376810b089a12cc7c6899a8ddb0b243834573859215cc6098553222e1bb4286477388620fda383c2f71aed1bb60a58abc894707ec28740c7914208d40638ba1018e2cfc5a380c71b462c6a063c2351646031c6a582ad1689031e0d082350bfe128c4428c171202031c1c086ed130e27544bf89ad118e1c1c4e389d705a2351c1ea8772930f128c4428c17018e0e0437681a1046a261c2518885182e031c1c086ed0342352c4c546ed8ab21bbc0c3814b131a1bb401387ba931b07c43dd4885910a2dcc11a8885162e22146a58b70910b2ccc11a85ff1662221459583dd1846240459648859a962cc23ddc031018a184e19386ee8ae7080417344a3834208d445084a3131a15cc4ce8d4b133115ce4dc899307ba308c1b489950ae62642251c2f522a506860a7823505aa2dfc0d08a3d174d068616a88850bfe240411a82d5110a06842518b7f0f761db44c7861314691eee6d18fe30b7e178c4ee8bd2894708d416a888503422dfc45084a316d6352c5c044a3914245bc2514613a26e2b822b9c5530bc644b488d85731fad128e25191710c251db64ef8bb28e2b044470f4571857a0b6c3ef811115b906860a78b7f046a27245d885710a261eec56981a10aca1c5421f8ad68e2b464421f8a288343296449b876d15fe0af40d08fc28ae327245bf8715046a15c24c2cc0b14aa2bec420c5652321128e25184b31a960f743c58b688e2b2ec44e48b7f046a305c0638bc50702052c0a38559130a171c168850d10821c524c2c559182e0c2419380c513092f162598d4b0f162f1451d919115c5031e60b8559018e306a5d8c8850bfe24022b9c05309da0e6c1a982170a6d15c65698a4315d246442b78bd2834346448818fc1218e07642b9857109720682572c5bf1fad2b4e2518d4b09660f745699103144927264e48b7e8f7722142f184ed0ab2305c3dd850a939308d44e48a3d9a962f524e4cbb115ca272451e4d7f851e16525e7c38f0a1d2ede1ee836896ff053c11a8b7f17be2e845db8bce8ee727741478d7f09da1dcc6094d7f8ab21054286807f03ae09425bfc8850bfe15646374985930a2d22532c0c10991235e5708a64917f15943044885829e042240ec43107e91c462b28744821304244e28109137608d44d4847b177d042e4ef899882132284085810883bb3a7c85e410997b20774226810917ea2f8c5be84cf1f191c3e10785368dd335fc5be410983ba45341b386e91a962e2c1ee898f021244b460f46e9a29a30745cd83ff22fd077611a8baa8217042c5e781dd08f61ba2309c9dd16fd077611a88be823311fc309410b91420774708847b089a3e0c8a6836708d6042c08c870f08f611347c485ef1efe221440e470f89ee235c387871108f6351c1a683730d0e183c0ec8f7e9c232f7c5dbcda316e51d262a9911a8e8b12c47a045a98aa614420eec5a903ba08d44ef8ba68b5308d45b04407833e0cd20eec23509ee1d243a28919176e2d941ee8a37057a0b640ee81d91f1216a422984550aa2183c123868706ea101a6d6cd9508d1368e2268f8896472c5c59189df165535fe1ee90cc9a9711348414ccf83fa144260dc50b182713c42778b488f770e0488087bb0a191fae60987ea983311ec5994c178ab2025475a4c1388fa2d2a607c2bd0bb60bb24cbc98d132e261a5dec2d106112d0e5998e25170a2eaa4c2c1ed0dd91eee0f68b48818f031c20842358f760e441c18397177a08d416482e505ce0bd40f88b431692051c7a742358f760e441c585ff177a240411a89bb138610fc4c24bbd977a301e1648c0583f60b9a5dec235177a271411a8bbf975a17ba5dec9cf13892eee27585630a992eb62ed895e8f77053c3dd4b878a6e14c410885848f771eec25d8bad05920b9423a82e705ea116422d82011f2602ec88c8b86975b1eec8b6823513112e4e25989b8971b10fc4cd49cf9376267e24087b09193271c4cf8f8913a91eee23b849908ea116c22c85c50f76232411a850f139e3e4c5c4c05f00ca0f324e7cd8513c6273c4d383dd22f92e1e04f816c970b12043f34b49829600c25a1c16d20fa052c05d803085a30b3c1688030964f17bc58ec5db14892c162e790aa846b053c11a4ae18aca177c3044a6186aa0fd24efc3dd09450bbe1ee8c22846b) (ReplayFast.packedGroup 6 0x36720e6cd9f0399168e2d185ea8ae7437c2f741cd839a15cc16482bb138a2eac16c82db03be04443d54573818e0b242df854f131215cc47f48af92aa077c4f247798962136a0e6c1cd0ef222c40a788ae916307343bc8baa915f2f644588b7c8ef3053c3bc8bd5174e22c45bc4779829e1de445788bf11622424499899a917f2d8448b89a903be464c7c448af973e24945b881a113711de60a780c70ef222bc59088b1163122be17b85fa8ef32e7c4808b70839b031c0e687790366053c45784df028e132c21c85551f5122be5fa8779018e2fdc2b2873d09621dac304477997ea1de40a78bd90dca2eac2aa846906ce277a3bccbab029e2f643728bf70aca24bc57a88bf08d213f451e476b8bbe293a387c5e30a9d073606381cd0366224c59c80c7039a06cc44985ff05ba3f8c2f18b3b11fe058c59b41cd8e1e07340638ba70ed62ce20e6c5ff018e0b743878779039a2cec3b5c44d1fbe12c425041cd893a031c2ff82dd0ed617542f1857f0aca22bc47a88ff11b6123c7ef88930626060c7b681cd099522be0b18b3714922bbc7ef83130dd11dae3bc80c70a9e15946a38acb11fe1dac51e84fd22991de62ff82dd17521de42f1891702c62e923bcc0c71f96123c590470f8bfe031c16e870f029e3f8c2f18bd517ae1de44924893891e138a3bcc16305f217ec5a0470f8bfe0b740a7870f0bc61de44498a57181a449c604489393ba26123bccaff15fa23dc0b18afa8e1f031c2ff814f05ba1c3c3bc893514ae30343f7c31320b11de606385ff05ba053c38787790fde46fc8c88565126d1fbe46e8a5903be159445f47799486031c38785ff05ba404442089cc8e1f3f2c2478acc8dcb11345d541638a7a158c51e40c782c6031c49642358902203a048c0911f05031e11a80c702c6291c7c8880e846b031c52d8163846a1b94164870f13aa058c49e470f8dca172438780910ef21c3c27482350dca17244a189268ef31b94164823513961de2387c8af0fde261c11a814f0e1e246446f89310bb61134449470f91921c3a457c98709d208d437282c90576258c4d685db029e40e44e347ef930e2c9c11ac6e50b92267c04886e5115e268411a82bb0fde0b6211ac9a1115e08d44a9899f0dca172423649a1915e1b9416482351b3e278a4cfc8af0dca0b244c3899f08f60b5e16b89b2933f367c4c34573857615ca457c99f115e1de427486e50b92250c59589a0933f1de437282c9133e2efa457c8af0ef21b9415d857314fe2682457c7790dca0b2411a8adf1b3d1de611a892f0ef2261c27486e50b92250a3bcc6e505922b5a372c6e5124e1de437288ae962f13cc8ae499d8aaa30e2464c1df13391c3e8df8a3689eb13d43874779962e1de44e788c8962f0b941798779162e175c1738147029617bc23c8b1b88e611643964b178ef21b94464898b174123266cf87788f773e041bf84748ef31b9411a89d90dca08d44c382e70ef2052c58b46e58f762c6c37288c909662c8c595c4810f412c8e0ef82d90b5a128258dc6e513921eea372c7bb16361b944cf4b1b8f761b945df4adf9c2626a253fc47b122d232653f814f119129fe372814f137111b60ef82d90b5611b24c6c36708ed1eee11a86e5131a2b5a372c6e5130e0ab456f472d83d607e43dd46e585ce1b940a5823503f207ac3968f830e262c5a396c479090211cc36f8f808dcb0b9417982e7046a052c58b86e50e5a067c53f8308962f07e40f58af71f0211d4239837b09312bde0f581f900612b7e4c3897d1b3d2b6604386330cea110a56bc2351389275e2aa8416930f275c4c34ad385920bcc17249d7846a275c0a78d4b17b12af616482e694b708d45f54a5592a211022d1c5a30a0124064809164947b425c2ca82430e7128a60fc82e693bf360420849d7846a2eaa4e5cf8312c527267bf81df13433e0c46d499da0c6119c16f499383be24ba4c7c9c5131b293c8df892e931711fc4064987846a2f8a4bec4810ff525de2af86048e870dac58d42358e8608d4496c0c717b522fe3b590148e8708d449382350e8626ec457c1df1f8629123b6c4791f9508d6063823517ce031c11a814f0eda1b9c5e885ff13be18242b28b7505ba2fa211ac235029e22fc457892a917f17fc46488bf13be24b416e8909126746fc513492d925a46fc52648c9924a46fc521464783be1cea11ac2350bfe191c0a78b9311920b744e089330f1645bc4e5493393be266a464c7530c1227042b289c28dd312c430646478dd208d2203c5df0c1508d6063814f080e08d43238bd112ee2dd2323cb0715b2277c57c4235880e08d432389771266191e56a89df15e108d63a18407029e23244be8ad715fa23dc0ef874709d21e2c8b28afb15be191c11a49778966440c4ef8a4a926712cc8818a269203075c17348f1833e431a464c8c92206290a464c74f033e431c52148bf8966296a442c47d0e291fc608882de8eeb0bdc2fc476b87aa0a3c128807f20c60d9c2094407829e101c47a876b2206236a203c14f0bfe0b743ba84070b4a440c52645a589662f5a203c7f12206101c25085a50c1215945254407851e101c40547f1851e101c3a747758bfe0b74579874715d2128457885a5117d1dbe1898a688edb177c523476b896624923a9c5df12bd1d3e259880a8e8f12cc57447438592404239cc4e90a991c1e0328c3c8ddb))) (q (q (ReplayFast.packedGroup 6 0x208e1358dd88fd704c48a14723831e328238fc55b11d90f5e03e83d68e33016482645e58a3e1c7c87c4507807601aa19ac823066913c61228e2e872b07dc88d4211842214ca15ac27d20d90a8e7378ddd02663a8212ec4b31fa906ae06480cb0b0905162e78553028a07ec57d414589e2154c2e790dd15fa16642b081ab04ba0e440a2425d8e461cdc38c85d70622182a0d5c55316161664896825d082105162a981450b420ad424b81aa828b13c42a98145072244ba0a2cafd0936051402f80610176030c0df872f0e6e30644e4414589e20e542a9890d028a142c27785e51196126c57e8b4309820bec1908f35122e3d220a2c4f115fa0e542a9890d028a13b428382fb0fd602fc15189a48fd70bec1098ad7056a08a20a2c14509e2154c4868395070217960a68030828b154c28681d7119605144cb87eb19da26ca0a2c8cb0aa62434278839515fa0e040188105020603f40a2849b0982173c2f2851305f60c847858f351d423d246ba896100f609bc0bb85cb122615f4295857b1e7e3bd406784290392034436845e58b9e0bec2f28d750b952c6e1518aff8afa167a1cac553072a333a57ec5532149232e27885cf119513c62a985cf09e207dc57dcff10a192b86073809e95bf06cc6ce44f18aa616842a984f12236088c1108c451c5513c6278893d844608846228b0489e30a8c15a82b3127a154c288850d072e13c41098ad785f601dc1164aa588f2138a49ec553127a2a92567c49709c524f62a9893d0b412b3629585ca952306cc0b649458962137249ec2b5127a154c54881fd0a0e088c10a822107363f1c0148353128a11e40d5c4e30356338a4a2d07d092e25123dfc3110f7d25167a58f3f1e1638d46ee8f471dea108c28d80d304da186249ec3a31f7e154c4a285cf056a41f454881d703fa141c0f68223044224f41cd8fc705a631141a9872b0bca144c2488e351e8e3cfc6ee80d921192a4615982a30aa6173c88d850d0b82171c2dd84f119d6084c0268a90927b265c7e1893c95230bec11648dd872e2372546c0bf205929fe0be815c860708e41814a5b9cc637248828dbe94af250c0214a3d84860cba517c38308b211d2514c5530a19288e78190b31d91278e7858f21048a38d24efce0f1e0a38741248eca93ab0c4c18888d08eff01043bf49cd85920b924e5c18702b922fe5ec88bf17e927264d086d8938f0d5401849b3952211ec54649a1934239346e081371c8d26864cf8dc7027a3a2a4cfc1310266372a11ec5490479264e8548042931f26bc5ec48138c1a3f544094987850616224c2c5df1f0d25ae188833092c70fbc20849619e6a3d243038f4c92b312bc1fa814d1f5d1b963728bd89287412c1fb493d942a286423d8a22920b00e4687474b8e96241248bc917126f0c445474933970a2cca080c1010b9524c628685c705cd24ae16582cd006123761c188dc922f1d1c567400580b60012482ca8906322842480d13717411fae3f58b2e91bb433c17382cb00612326562856f158106c60d88af491630c4467f48138bba29c23d4c311153d1e9e79a8f21065a3ae23b6cddb1cd604f475b474f8e9e20323b5ca7b0632280a3a5c313062227f2396c5d70ed5186e1888ece8943023c0b643eb92b20c644b542d78636332a0d8cadd08fe1f7a0a3c14708f2186c0d841cd886a0f420d8c14708f2031c0d8855509c6136c0a7816b082a34d41f58faa8363051c23c82d7039a0e4c25085d7036217b2250c14708f20734458847907261cb20e6c2d7028e0734250847f1d5e1ea2250ceaf124107360e682d70942051a396ca17237e2622309c91708fe1e82250c4a11752427451944a188fe204c40a87b10a861d2a16bc14705ae11e425083931679128623c80c709b612c40a78bd90dca128216bc14708f20b5c899876c85af0b5c495814f11fe031c7ef84b10c26419449b8ae111b9184e4908ae111b10b5e0a38479226a07340a382d70c262ce40638fdf0962053c4e090650f4d184e16b861311922622309c0c711263f7c0d584b1029e05ac265843108260d9c5179065139a2b844b042d796420b5c06388931fbe06ac0a7816b099610c42098367145e26d44bc884112b907360a38479018e138c06381ab029e184c06684cb09b5051e6cf8147018e073430d848909162cf230dcfc9018d051e30d89c9028d186e0a3872d177d0fe60c884e287270e1423b41b18a8624120a3c1cd028e24c43968933138a264c06385d11196053c0d881ab05f611cc23b8ed908b2014c1fc839d0e7e132c21c89008363138c06341478bfe07342e8872d126224cc4bb80c7029e052c1fe84cd03620bec1c98147099604ac06680c1083210e4218832705723cd47908ea11d723d1c7a6827702ee038402c807d0b22186a1c9c0c709c206c617d80c7204a3a840d884771cde0e4c1c280771bba24d609988169267073489a8931839a031c245872d131d24b605f80bd064d249e0d584de92331724239490185f63c2c5fa8f4d0a923d1a47bc35307791eee117804b04511cb616482e505e607343dd85ff018e174416482e7029e051c172814b05ee085c396802908b211d439583530bca14d42bd857d0996364a3ddc7bb039922fe1ee8b7c91630b24173814702962c6a3ddc5d10bfe18142af82c905ce051c0a58a290f7600a439647bb83d61eec57b45eb85e6) (ReplayFast.packedGroup 6 0x38042968ded04ce144c6f7807b0392421436886710cea3962731c41b1cc318ec6fd4e59830610d426484cd0b26106c2248dfb1caf0ff414f4d6d8256438c07f8cfa9a87379c82b90a299bf04ac6f34bb5976a208c28a826b0b22039420e805d1cae0ebc34c906b0cce19ac35385450a8e337c2238d6d1a8641da72bc59104d6039428a841d00ba004c1d6869920d6199c35390770a8e111c6a1c31709723f6a5dac515083a19fc83583ac920b2414541c2171be524167008515120a37aa506c47f09022ed24fbc5570556350a4fac9f514160c6454149f586260c444fa49d5941a0c4c18889f691cf27544734e558b0208c26e4ceb91b9204ec7444e539412390e18c8a809c1304ec0a081431c851b1e06d86c69c0b381412382431c11381670282451d211e7e3e687d28f031e043cf883b022220d23cfc10d021e23023c0c79f0f02045c3cc4e4f880a0ffc6fd4c5181be314459f4e4b97323092723c41d22c138d66d58d970a3e349a717c05307412ad60698ab499d701442e785d119d538ae1ff8b3f0a921a9434f83e699d70d546754b3f87fe2cfa712c2752161388606f84471b37416c0354d1d9a3a145c28d8d9a9a3b34ac28a8d1c9c3b005c1d34e1b830e0c2242bc7931122044442b47bf8f7e1f02226c44d093d27ce188831313e5055608181549c2b0c6450b4e118bba177c50e4e0f871621626eec1fb0e91376624484e2921704344854dd78902367a6e8c48908e5373e16285ae9b9b091c1228e529b970bdc8564db59d6e04dc74e4db1826639aa6c0cd811b9636c41218db49b9709141238dd09b8f075c6764dc1843e14da6d9c5bf22d5368e1218df09b2737ac27e8df69b0336cc6e782491bad35d62ab8c6e9a8707cc12d42c38586041c16d4c7d9a8626da4f2c5cd0ba2174c4f28c7d1799356e076804a9a9726a4087884e9a8f180c2d04d4386d6269a699c4ab1f45343e8538532987b16ac16c497d987a25f42338d0f022234cc2e7880f1a6b436427f4d338b9a205a687c5cd0ba627142e98cff88fe1ec261ecc3d0b9a174467f8481175533fe2e887fa987b17445d085d10ff630f44be85cd0ba604fc6bc8ce703660bea665c1b309b930f62e885d3187a332c23f888b021a26a2675c40b0741339606c86d5080234ca671c1772281141e06f8506999717342e98cca999f100465d4ccb938a17342e88bab022e2292653c47b08fe2082650c897022221724bec5cd0ba2174c4be89c519422eaa4bec97d08fe173c653880f0a862052653c97d08fe11ec23c880d0dbe329a4bec4790b9e17445d187410a862ea4653897d1741329e3018ca699530ad42cc4ca78b423e942714ca18222205a641c47f101d31f60888832987b17442e987b10f1e045c3fd461181ca184261ccef91d4a0bac79b450d85e61c021fdc2f91aa90d861b084a707f507de0fb855b0a190ad621c82b496ff03742c98b7e9847015c06e82651951306e017802700422ef2034cbc500d130662598f4095c3012457042ff86320b1417f43958ab60e5260bc439181114462ac851098273cc428d8eec950b146c5b44a0d950a0c6450646f588561bd2608c0d300d930360b980e30c7d302e2458fca95572aac5794c0985061612600d107028604dc7504bdf84fe08aa5eac24504ca0a4a5e2cce505252ee61a78423075d2ec601a806a973b17bc2ed8a16971306344a64b858d02109a308c26b0c212d8e1368b628e5700bc01682d30e552e0e0988df2970301ec13282431ff52dfe132829896eb013403b83c909c519be337863291572dd428d8edf09fa3d4a43fc8ab0f26067c43f4b759d8e13f477e4b7381c631f25b8c0ed037d2db6217835b03292dae28b90fb0ce21a3c2a24b699a860ebc00980190da12d961aa881c85e3016402d82f096c7320c8a54b618aae096a5a3d05322812d1606e910f00d92d061408580967f106c2214b3380a6080a597c2f703f62cae57282e28b47150c2d14b278c2624ba46bc5651e82235a591c54106452c2e0c08ad781da06e24e4c0e5083e3fea4d9c51f0a2e3d0a4d2c26722d125660728ca68eab015c83a468381ca0a5422186750d051c6e1ff91588e0705e48a046e3883a330a36ac423069e0e9a2f9c0fd0ebd1796233837088d73bd41758f34837b0e2c2ad90d28053075c116401d8052361436f8767003a3f5c3ab876705f21ca44ac8fd2805300743ab8029037a17e43b341bd80c2017c36f8481054500a60de8d9f005206f60de87570ece1b8c3aa8fb90e8211f436f41bd80c2017c38187670dc61d547dc87410dbe044472389a1018602ec03186df037e044419c8e79228a398200ec46b0dc61d5400e814f0e26411438d401d88d60314061801d064e1b8c3aa85e50eae134423c81bd1f721b544ac8e4a8bcb00742f28729018a030c03280630ece178c19387130eba0c4c2f98f5d1dfe146c7b545f3803a030c05d85f3037e3a5c36f49598e520c4c38945e58bce11ae00e82fb1b9a1b7a204c42b038a1792014c0290ead00763ab8409003903ee07d80f708d510260148d5a86030afc180402989021b7a00ec7670b7a3f9c06180bb0052007401386e3221240342f987550e621b7c74b81b9095e31bc5c4840912b11d563ab84b30ea9265e031805f056608ba4b0c38b222d245e15f85ae921b0b1418682ec91db154c465c38b21a5)) (q (ReplayFast.packedGroup 6 0x31a463381950a2633ec1058e030ce2164433a8447099a1322254c27f095104866788df51e86379c16880f5005a00940908127032a36bc2899057026e34e46f48df71c021df401d8e6b1cb21c5a678cf431bce0b4407a802d004a05dc09081950a26049c6d79057026e34e46f48df71c02396401d8e6b0e321c5e3678df11bda164c29687550b3e1c5a367ccf10d9d049e00983c7024e37a238ccf431bce0164168802d0e3209e413d8ded1bea37bc0bb807b1e9a39ac83b47199e86379c16880f5004a01a40678edf01a203c46d78de9026e05c409087191f62000c311806a8953009403480cf1e86379c0168c6918ce05e40b88dff1bd212a40818f4e9ea71acc6f64d939b26380a7a7cf3f03293d366c68c5b21c938967128e008d0b1a1470046f58dea36ba7a1c06912993cfe293852f0b95364e0168d9285a33cfc1688e0304d62a0a168cf3f04c600ac1098f3f005a007c0128c6918ce3d0c16881050a493d0e13180691bde09bc1948df4959b084c292c52515993cfe7a38dec8da305d477344b98a2e09d465686710cea12e2013c02b00d2337c2898027041e37b2013c0271d1609d42108e6b03861b42013c02702f205c40bb8dff1bd237d421a877c9e671a6c6fb8f310dc637e2798c4d51cd638042c98e5708913afe7358dfb1c9e106c2204e61886e01a413e8ede8e37099c0098de901c210dc0b8805b078e19a428983bb1fe632641a483531bf637fc6fb8ebf20c21a1c8ac8e008cd3099c07081c5195a19a480b86510e3637fc20f90eb00fa398238dc4370c7645e41dc8dfb1bee0d2438d8e009e07036c0a1c14300d508f6138823c990f321c1ad83531bee104c72787e49a870f1c31d406980d2107c0c48dfe80d33cc47358d4300d23c0a649c3c7077202be011807680d301a46f68e6b015e05bc1398c92824f04e46fe40af9cd601a46f680af030a061c6f381271be939ae06f80e31e65350e2898f3f1bf2350c6d780131bd23d0c1e283c71bee37f426a8e6b1e7e37e45b680691bda016c0b78e4f08821a8c34a8f4784da37ba7a1cf3f1bf2032c1df4d438a263cfc6fc816f01963d0c6a183bb1fe60d4c6fd8df700fa417a7a1c0691bda09cc7984d438a26350c79f8df902de0f0c6fb803b0eaa39ae03e8e6a9e7f3c0c798817d1bd2107407180691bda09cc76581269e63061c6fa4d4380d237b40b78185030e350a712c2751c49350e6a18df49cd72db46fd40699e6239ac03481371e053cde07080dd1e6737a40098dae80d337cc10f818700d23cc60be8de89e43037c785c41f0ea93c1632a869b07593c0e0c28de69cd7163c6d74a838d6637c2034c6b31be236bc6fa832d04d2036c5418deb00d2090c6f746b3843637ca342c065019e09fc13d8def1bda37c403d81c90d0a037435990fc897309d420c8435085e37fc6fd80df1cd612e42234da381be1d526c9c52d086e0652620c0f119ad2dae20d834d07cd1bce10e8e9f1be1004e009858f843e37ca009ce0101da37b42c780131bfa07043798df9078e3ecc0258def004600cc6f58d9303923102379c0131bfa1bcc6ff81c11bee37b4700851b069610a41d78699202e011e8428dee80272dac2c78e0101da017c0098df9086e37bc75e858f1bda380413e8df101ca164c6b681c904da37dc6f58d93008e090c74b912103c931068798513210a19a430b8df303ca089c6d1458f8b1e2dae0e08dfd009a38040768077078a004c6fc458f9c0237b4701858f1ada2daa2c7ce010b1e3ae25b5cdeb1b262daa342c51b0a2e37e46208e02841b37bc03d82791be20a04701805904c6033406480e50842164431f86850af215243038dfb1bfe12ac265412782ee0164175812720ee14ec6c680150419049e0078011024d3bfe2c89050820304ac07f81009dfb0cdc37b4a7384ca090c0348a7304753b9e20f905c9dcb37cc10b8dea9dbf017c07780ce9db305cc13486949d9b01ec13790769cb302ac05a841d0836107c2108df91bf637fc7018b6d056a39646f84c4b815602d4078841d0836107c2108df11bf237ec6ff8e031cb22db2379c05f01da07040c184d91bee2dc47668df90696107470086f30872033c13182811bde312c6f64ecd878e32648b784989d97146c7004ec982f240946f34ec780723a9275ac4211c053a9606f806c8de7004c6fe81c11bee0d2c7018bb50b1a37c411186f2802703b402f841d00ba3ad4009834f1bf63b1c75284331d92146c6f68281019e05bc0c181811bfe37d426791571d713b2620e83ac9d6b3ad4763ce03176a3ae275ac41d074e3a96076805f083a1a6483590170d4e3b1c75a8df11d4a3312763d06b0d4e107421c8dff099e331475ccdf11d6b089c6f94cc581ca3312752c4cf1bfe060c0678263050237bc6f681c90a3632b274fcbb51c013a5e12182948de714546c9902f0de615121b0c43106c13a4e03d91229d23039413a86f4996f12ac7dd46b38a2e42143388685196e15243598dfa996f108465b4e798a2e39e4745c07b1bdd39e613386d11cdf07246f74e258a2e33c47124d6d844a37ca359cbb51bf23eec6b686b31be935b60bd84ab1bfd1ace2558dff02f2357c6f3418d8a26099c6788067050e31a463390b1083a108420f8df91c0637fc0328e591bd203cc6648df50d66379c0c68d6c99e3000c0088cf09cd701f420d90b09cb3) (ReplayFast.packedGroup 6 0x37fc6648684804f37bc0c682931bf2009c1068ded04ce00446d78f3700ae01a403d81c91d263dd483b85130cf22c341688df706a6068c7f990f3077637ec70180cd0a92184411f832b06220c7c6fa41a3802236bc0138b0d05a237dc1498df90786068a168c03b1d4906360088daf016a0a4c6fc8027041a37b420d8dfb031a2db208fc02500d2047c66f4293804e08346f68267002236bc79b841d1d961862106c2d10502380c0138591084237bc03d827f1bea098c0318f37002236bc0128069052637ac0e58e9f1bf20c3c6ff81950a2604ac6f3817704190c3e0088daf00ae00940bd8f0b0d2a00cc35184c6852701ec02b80390486071c036861d0c4a34a43409037047612e4149830f0ace1a52168c063004e0a1c0348e01019e0b4429d8df9176a19a2168c0111b5e38040138f37004a01a42c78df90a5a10d42178e031bfe37ec107812b076e0b422c7c513083200446d780270b2601a45da8e03087210cc6ff8dfb20de1a6483586810d4e33140ad84cd1bd206fc1958b7f1bdd12e61328e96876f05e46f3427580763142013cdf11c023d4c01380690a2e146c7018df9008f09f43834027802236bc013806300ca39ac6f68df91be608846f581c5007201b430e9035207a32b405b83ac804f011c70180111b5e01a40138ded04ea12e40678e6b04f637d47a18de702ee0bac21086ce804f163c0238e0300d2429c0138df9042a37ac73586f2804f10640128435076e0ed46ff87050066009c7d74705802236bc2c68e6b1d4a189431386670cea151c22385e7099a133c24c8dfc8b1f163c7a946f3802236bc01c84191a25163e0238e03002236bc13a84b91bde39ac842903d0c3a163c6fc842b0c31163e0088daf12e601b401d8f431bee415c1a983c3077512e613a80111b5e106473586191bf2163473784b8808f00446d7806904fa033c7358437086637e46fd906f0d32405c69880391bd608540238dec898f00c4105c35306b637dc59f8dfa816309ac83b40119d72163c01280690022337a009c267083a146c66286a720d6363465c401184ce3cdc70080131bd205c40088df9083a2a12008c4c7002637a40b88e011e6e00446fe83c71cc637cc73c82251c061c6c6f540118022004c6f4817104ce016c70085931e6e017c7738dff041601d405884210836380c6fd8cc91e6237d45c286aa8163099c02d8b108023099c700807d016200446fd835b085e33143538d8d18b632b2263c0131bd201a426684d31bfe1bcc03e84c71bf51bce0098de902e235b40098de909aa37f42698dff099a3cdc7008deb038a1bcc6fc9179086a0f1c1dc84930deb0d7423a46f3883a146c87e46b5883a311a334ce03086637ec21c8dff069e01f402e8e6b083237bc1328ec9206514ee6f885931e6e10dc2178e031bf6084c0e58deb186a37ba168c05700fa09ac20c8eff0eaa418401983531f5d065635984351be206541a98df700760d6c6fd8c5104f3164c70041a39e6e00940348b0d034625ca0c6cf370319068e0959056824314e46f64025824237e420e8e6b034637b40908df91e86379c16880251bd205c42914025824237e40d18ded004a09e4701853b1bfe0ad46f880131b5e3b2c4d24279824237e40d18ded0a3e39ac7a18de705a22da40b88de900261bd20d1c6691bde01ec16882791be23cdc7a18de700b209fc6fa817720ee414c07a81a31bd2409c35a8b83043e36ba0d1c0131b5e19a413c8df11e6e3d0c6f3827f1bea05dc6f7807b019a02fc29d8dff05a203d4034902720ae068c26c814d098519a60828103005631a463386f30cd236bc09089051bf11bce5668e028cd304843798df88ca710c4699453b8a7637b47a18de702f21acc6f88df31e6e087c10b8daf1bd600e4329453b9cd63d0c6f38179024237e416885239d962da2093c279042504866348c670a7604846f68103020a3cfa090c5231b5e14ec28981211e86379c09380a9023e37bc842903d0c3a25ca093c2d10a76144c0938e6b1d2637ba291c58f0a76049c7a18de7002637a40b88e6b18d2319c6f982271be2380473c8e030a52148c7e741278e0a36bc0908f431bce049c3348df505d6163e2c78dec8cd31c146d78419004a01a433480cf05063ad2334c075190e107c6ff41278e0a36bc0098de90a76144c7a18de7024e04e45c18dfd044e087c11284211be237b46f586691c051c1620c81211e86379c012802b00d21c6409b84211bd2380c3828ded05d637d41418c4b019d1c6638c80ab12e51c6607a80b51e861c846f3453b805a14ec0ca4717807639ac62884431bf60ff4873465385a237bc03d87548a773d0c6f382d101ea00b401580cd083210d42178437042637fc6fd8e031bda05e403e8e6b204e0ef46f381271c4a36ba090cf431bce0b4407a8121083210d42178dff1bf605e403e8e6b0a75048601681210771082e0098c87027237a2090cf4302423ec431187171b5e082c6f686531be21c6482b83c31a4a37da38ccf3712e5194e38c84211b25082e38b8daf02423ec43118653202e0b44254820b1be202ac38c47178242195433a8013078a0f1c6f48df71bfa135475f8f331be21c647308eb484170b44105806c89533484105c007040d04867a18de719e237d409080a9016a05e46ff8103020a12a41058dec8d0b1a14701420b8e3237c4168802d00d2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32867b98f690a923c52643c4010d6131e62c685931e55082668f820920092e4e5c989ba98d3020c0024c6786a60f1406083b898bf08e412741239e0a048a62dc42b0759254620d840108822544044423f9f0211d2103c23f040d31461d98114989717f42e5845f88be11740184c4794ee2c541868ac68c9f382c32784051c1930d62108591088d0cee078833b0571147e7618ec10a3e3aca611c4e30306136a0cac195008530466d88dda830f10cc1fa4155830e0c1c0aa4c0181020aba5eac1df19d92f3e51987c708fe293a5ddcdcd00092ed64a789550a7a25225d8c49507952dfe03d826520ed10562d0841501d62dfa5c2c5c908b2116c57b82e6970724cc59e4615831210c430a4b7f882a45542084b6b8182032c0db4b69891211da3dec2ab07451ece09c8dba85470a8c3fe81170f651e5e3cb8ca1021e04344db479790121e5c08b87bc92af0c4c188895696c70afc8504b599e3e164479c426f84e609bc7744b57983e38a445b418b81fe062a4b5c19f12d52d560718e4681af035c5ea46c782e21b1a5a9c07b184525662108958828f13dc0a34b2189120e4a588c3ff16d52b362ae8e68957f15542084a8581a62ec2541c03518211c0e09a870290273f6c4094a73803e2afa4cfc135133d26d638c8b3c8deb0d4c37a49aba25645024d2ce55045d262e074914e8cdb154c2bd83b50cd9261e29f8b54920b155c67c48958faa031a0e9c1d30b7a3f82446c2b1035e0d1a42dc2b70745215e2f1911b042e43fa428c3d318be0f423ffc4390b091f562ae90dc8f7f173c889477d891640321c8c3912259025e2ad82a7012d1d5637983088e431c84618856f18651c862b2856b185d1c6e6da8dda84a3020c12847198fce11fc59047179952168230cc6191c0a381a383c0f1037d1c167588e95026e374a379c27f042507260e48b628d9f449c472466f883a110a295c04106e219bc0434525854a0d0a0e8c52b0a4a074416946cb85620d1a359c18f050610e434cc4cb029e0ca2342c14f099519e60b881a48ce304fc6314511870e1442334c4011bc5193e7058ea88c3301fc7028e8f04923a62308ccf50771163e05f8cd48acf215c2b3810f022e1ee22b3c803021a26c205ac0e9014102ae24186af0d3a40d432d83a7016a02ac0d2437589fa01bc88a83748a7708e45dd4539930e0c22291cae505c9131e166812c8973174c7eb82e10b9512a64588a0488fb155c8d543bb89da2f3a1dbc0eb045d0c7e2ae8260861f0c3c087811110b50c3e44a810d13690a8e151888d021a26aa151c10f0222214211fc23f08fe12045d04279994e2e92136c43120d1009e0138e2d1c2e090c713423f97c611f45d5420d8b1a16447964207840e205a105c2a3041639140a08dc4841704ec09a8dbe840f081c4c587fe840f11ec3fd41a39d5637940998e84832b305c7f7417784da3a4a0b3cc011b910486322811c823f063c26440b1883e05ec34a4071850641c2034c0e1016100ce3df831306321f52013c0271e0e091c76b402784920914769402581c63382008cb5316ae2d645af400780a2271a002c0051bda1acc0088007004900167a38004800f001401380f11be209946f74005804e02ec0028e590022001c012c0f3004d001e00280b51e86379c01380d1002236bc07884211bd2380c20f8007026e37fc6f68df31dfa14e46fa4007883a37e40088daf083e10846ff8e030a5a0652002c0331e86379c01380111b5e001409b8df31bd20ce44964005804e05dc30e8d29006600146f68e8b00e237c406880bf002236bc0348def1dca071c53940058066009c06880bf002236bc03480051bd60714003861d1a5200940908df114e637ba012c0051bd60714003861d207a081c01380d1002236bc02b811f1d161a52003c0051bd600446d780390419001600280250c3a001c33890170d363a2c0088daf004e3d0c6f382d11bee415c06890eb1bfe45e46fc8c791d49001e0138f431bce00446d78005026e37a4012861d05a237dc00386a301e237c482b80d1195a081c289811f034638046fc8e790b26082c1e190f31c05001e0088daf000e3a92012c0111b5e001401380d100ae40f47458695023e193c6f7400580663d0c6f380111b5e001419581770c46009432e8de902e2059c3634025867237ca002c1211be200cc7a18de7002236bc745800502f237fc0bb861d0c4e40f433a80251bf23a4437b8e02804b009c7a18de702f237fc06080bb002236bc012823f1bee09e438b423f80a60d4c01881c3195a144c62f4177804e034400889731b5d00160908df11e86379c00880051b5d048674580719e86379c01380f11bd205c406880111b5e015c03840339e86379c01380d1002236bc6fa8177006637c40788de9026e04845418033804e03440088daf00ae3d0c6f38df502ee3a2c83b8d8d0d2a18740198ded05d612a2019cf431bce37d40bb80111b5e015c01380d11d161a5430e830f1bee08fc01980391bd6072c01380bf017600446d780250426144c01889c706a637ec3658df8847f3d0c6f38df502ee00446d78057004e034474586950c3a08fa187c01105a236ba149c4d90ca508fe0088daf041b009c068806c8347009c0688522831b11ec56e4027852637e4013818d086a3b246ff418d852637e40088daf004e3d0c6f381771bea0634034806502f2) (ReplayFast.packedGroup 6 0x1e061e987191f860f4c38c85d9857a176238ccd9f0bae11e438b8a371f1e1f121e9c3d306ce1c646d6847908f61c5c44d45d98f020b6a1e9c5d90212275c802806307a51c662ec85db1e36466c2f7847908f61c5c3da45d98e321764422886d10de46ec41b47198e32238445c883709fa46ba38cc5d9108a077c43645d982121c641b385d9200a175c2f7847907a51c668d789c112ca13a420a45d986ce275a1c1c99b0b420a1c1284145870a26747fa891c821305142a08109167505160a28b36821305141c1810903f628a42e287190bb224e42f388208e3328743f48f8308fe11e42398b28821305141c18a7912062cdc084907a89bb154c0fd8930874717bc2ed8a4887070e0c26e8145074621fc59b854110c22d6a26ec9890e320e0c26e85d10aa643740a288d5143e28745a589e889bb0e0c0a2890309ba14fc45e4903828a261c5a748d5812217147e181d7145122f650d8861857a42f441fc44b01211c662ab8a7921ba0aac6a344dd943a240c5a643838e320e0a1d1ca1d0a8228821c1cf83028a20fc50e4145828a0e541c143978af6033a1c1ccb9028a27fc2ab91a714f1051665c814513fe0e0c0fd839683e307c439843978eba21621c1ca170706075c4304383997205144ff84ed10b20e5c1c1891f0121051626e874903f6137465c88b50e92075c2a985d121ba05147e189c1117a42ec4b641458bce05141d148619f8626221d1c8d510c2284c1288287074513764998b9d08f217a44c08a1709ba2b2a4c0c9811a672b4c53c4981966a260450b4d25a2060c4c2688330923f16f448f4d138312132226ec31309b933e6505886d1fa2297267ac1ab065133867bf81d719c22162678c46f022e257a670c3671b5932e638c8d9e957342ec55c4c8395c205b25d1c0c1057126c613e822e87030e043754995809e05b24c8c38b0912116243fc9950a82264222cc87f08b211c222dc1d710fd116622c845b1361117e22f84ae96d70a9c8434b67822242524d8c1fd03da00c248ecfbb079521fe28785c508e11c262eb8ed108721c22410c9b50bdd1d3e3a78f48831b063457546db90fe065c0cd8820882b13942aa86db0829246e29f8aee8b1337642448c2316d6252c6ec859f0b1e16223c8cc8317450fb636b80050f220fb408c888f1236020c5b343ed87da21523c8c7910fe6020c3d14891a18a2b841e94803974a11fc40847a58a7e159c3d288911362247465c88028f4b14fc6cc847f0f261ee48e387a4846f13942aa823708292d2e27582bf0bb220fc2d7847916951e566ca87948db7158436d4a9b95363082400c81f08f6200266fc1b9068533565ed86e70c191e0636b81df0f012bfe26d8c2309c612fc0da80cf054a2bfa532c0bd14c930662bd853096030e3423b4af99602306457c491386a6244a664c3f906611c5e2aa84db0e2e138a65cc19702d11cde39b84e2995b11e47bf4c4b87aa0aba61cc43904fa033a5decb6d07992e165f0848110291ede6eb87b6959f0a3c54346cb836a1b2a48cc2d71231097618c825c954b14342f581811fd606e253cca17208a2a3a26ec331032213724a2c9451fb524ce4998b9c8dd306cc5528d9e89bb1ba426e49ff86462b3c59a49c7938e11ca49bc93713fe24dc18c8a7896bf155c7114903932246fc4814905920a031a5a5c44b08e505a619a8168930326248df88fe85530d9c4c0429d853a0aa40674b4981be34c21bfcfb908e6116c1bf4b2b965610041ff8e3096573cec2028e32818b03141ff84051b712c7e1328ee8923f1cc4107891e845308b411480ef00ed2c5e87a816c95ef43d412a822a92570ac44954acf8a862cea549c1b3159d08fe07580a0803b007411f4a3d803a3af24f0c01d1895117e00e845e938f00745c24717803a1c5a4a5c01d129509b600e826c932f007458b4525803a1492003c01d000d01c600e8070925700744f04919803a2ef215ac01d0569237600e8b488fab00744e342d7803a0b5a3b3c01d23511d8600e892a8ebb007446e475b803a2bda3abc01d21911d0600e906c8e7700746a04737803a361a39ac01d19910a9600e82a4819f00740674031803a00c2398c01d1f011cbe5af8b1f087e2d2a389c7d5028d153627482390a991b7e2e98ccc84bf157404c825e8cd30dac868437f94fe05b217ac37f08e103163348db6803b007436f82f50dbe007480686df018a1cc217ac2f51656007436f82f90e621b7c0eb9111018a007436f90ad0eba265c59787610e761d6a386c34b08111bfe48c82e48db304dc0988c368ab7302c2459132874f10741d3446ba0d61b52173c1f315790196173805f8b9211d200ed11100be11ac00e873705ee1bfc032872f0e1a07a436c401d80be156c00e82f70dbf11ac3b3455b88d64444247876688d73614888430d861a28f47be431f81320c7a061c55b18dd017e02f86de817705d40d2406388f23e0a030c46b1d41017e031876700be1c4c7c1847f0e81017e39880c30176018402f8735037e1224105473580c61d9c030805f1b0a059a394c4750b920b92062c48f00390196245801c80c71ca406280c30176018c030805f064e01942fd87570e261b7c0df819f0e0a1c6c1758e8880cb031406183270e520194031870d06262a4c7eb85e318261cd2549c06300c230e2545ca8b087e2a4a654c3870dd5329e2de848d1ae1)) (q (ReplayFast.packedGroup 6 0x154c1c78109011607644b0838b226105163e5847f146d02865e984b317b9022e0508237003604242f3814516421cfc2448dd918463f2425889c705f60abc0a790250ee6046c7f280cd08720f44193859f043a0fa4045827915da2a6c1898c1284f3440c48d4145814208dc00d8109018e367c23c814507a60ca211bc0a1003609e43748d9f08f2136c2588237072e14fc3c84397a2060e5a11bc7cd046e11fc29f8a38855f179c157881284f3006c13c8d9e87d3292429f8a4687b715541bc841112c63eec1e642af93ea14fc4ea40a180360abc0508553071f1c242cc40a1855e042400d838f0b12367c23c801b055e0e3c05083db0a7e2bb466489f506260b244ee8a6887b711e411b8719072d08de51d847f0f9902861c7801b055e04242c4838f003608dc1e980a107da14fc6cf87a5072f2b8c23f87e2871f0abc6cf84790566167c2b0874509b50abe08481d91b3e11e4157837f87161162157cd9f003607641bf83db072e14fc1c783690f1615bc1ea84b123220abc57c4397872e1f8c2408b02872f0c4c36d833086ff006c6cf810907b60dfc0ec83970a7e0fa445489d109e3426440f43e989021edc4308826872f0f6c5f2837f07d212041cb89d287d30e5c3dc43db8f9a120452f853f14b90f4e877888684f309e429f8382871f0e3c3b78b06871f33e460a8d25160d0e0e506880086ff17ac179850d0302093c03a81b8849f0acc126c231045e160413f833e8037042400d824f06fe1224126437f849e367c23c89c70212093c6cf801b11da0dfc06384790bd2273c1c18ced1f7211cc225891709f627d466a4383955227bc8df88ea86ff04241278d9f08f2051400d80c703420ca623b907d06fd0ab639482e504cb0e341bd8760835f0ba40fc81ae849f006c0ec81091b3e11e4126cb1b0e6e15ec1da88c483b3367c0e2c5e7040d06be3b082e4834302fc05e80c1035e0ca4292416586f2041e1d983cc8037006c6ee810902ca041c2f38d9f08f2093408485e7034206c20b2c1c502ca07644358dd70f090716083816510be21ec7c8878682cb05940e281090bce367c23c824d99920c4c0d08bce838b059408381090bce06840d88d9e8343122437041658bce04240b28d9f08f2081c0a281d9148a12046a8818d8f361f0a0b2c10702ca06842ed85ef08f2063400d8abd03d607e43b3416582ca07140ecc2c7050e073c8c841c582ca041c6cf81c506623f440cb87ca838b00cc24089f2836b13c47844165820e04240b281a10bb606d42ec41a19412375c3e0416583420a1c0b285db0bde11e40a281c5043606d47ea860b0962158429a829f055e1d1c57541c5864206ec0da8fd51d6e13448228a80836b00cc7c88e42834306842ed818d0bdd068650482ad1405059650588d313ce283c27482390aa209341ea8083133a2802083c01b0bd614340c08b1b01032b4c194401b8212006c3bb912d06ce1d240eb85130b1613dc2a286bd0d7e1a7c08389c102ca02040d088491f06431c692831308f206444a28852834320d44e0912d06fa0e3c336885b123242ec42340818212006c3bb912d06ce1d240eb85130b1613dc2a286bd0d7e1a7c08389c102ca154c04085a1050e0e0c16388ba82cb256c42286fd0df622e42eb91b704a2093c07283dd07b60fa41328f410162182a083c01b0e92075c0838fc310cd041e084801b0e92075c3bb88ed0aa63f0c0eb85a1050e3a0c46c82511449020657e801b8212068400d810712be176c2f784790dc2176c2f78081117634944634081938205944bf90bb220625c42588081055e2e4a0b2c5db0bde34944bd4107803604240d0810712bd044e4e785ee820f176c2f781b5139d006e00d889d0036041c8df883c820f219c00dc16503420f4c2d582bd0a26162c08483970a8a199c7c182db08f20434083811305b23ee4370801b038a0764607831311f11b867dc8dd90e7e308c6e8811b1fca16f42e28c1880370af42ed82f1003516ae08481a1036a059415e85db07a6144c2c583970a8a17bc33382db08f20434083811305e20b647dc801b03b21e8a00dc7f3104e207c370881b0966006c2298f8c872f0af42ed82d909f60a8e41f85ae82cb0a8c0d083d302120e5c51588e11416020c0b281910336376452e439791b606840ef8f7f05b211e42d5898d0a050a8e0d083d30546291a0dac2b3091237646118b1b0b3e06d41cb42a391b60acc0ef82a30bae33b416c89f905761c9c18442a383be0acc16f8f7f021a11e47dc87c3039e40541ee87c883430f4c0d082a3109a23044cc895d0f0625e46cf831308f233243f44783810625742ed82b30e4e35f41a14727861617660e7860a854706841518865111e46fc41d42a383421c9c0d082a31f860b7c08687c48547077c2ec88d88343068415183d310aa212c3ca847f0f051e0623d89ba854706844af82a323823e0a151c2a307a606843c0847f138245943d7478183422efa151c1a112be367c23d847f137a11e44e083d3021213f415189bb08f21eb438cc31319910a8e44887af0f321ed48db808315fe0f74151800483431c641e981a11f860f4c38c85d90343218c436886f034220da38ccf1b0e31076e08b81db1e311c6608b91c5148d0f4e08483d30aaa0e144ce8417200a0f347d68fba87a7470c1e987190bb617bc23c87170f021fa64bc8d251359) (ReplayFast.packedGroup 6 0x369484381b30756063c26f41a185e627340ee82b31b3a1c040d08aa483bb34cc17982e50b7e3f5c1668d6303e607e43b085c9139a077415883ed07d20f3c63285eb055a125410382a10cda0d6c23d84af0bd2116400d8f768cdb272c2f784ae8bd70ac4179815505c90f3e1f685c70b7e0ecc5c342b185e6077469982e50b7e3f5c6b181f90ec207ec15684950cda0f3c1d886be85430a841588223019e082c0a485ea8d7f0cfc1118850879f125419f8215079d19b61d98db304320f421e7c223079e082c1bd820700c21e7c7a5461392920c1455d41a183420fb4038859e8a5f08bc29783ce8beb17d4050853d0dcd17d6050853d17b517be1aa83ca8bd713043a745e992aa30cc56390bb14ed176e54b8a2b171e42ec48745d998223a722d5c743164916662cc89468b4b29745598c151e2e24ea2ccca6b1572309a29dc53b14e915465108551142516262ff90550c5614347fe458182e23ffc2fa45738bfa295a2b3ce4f20c239f22b1c18f124d0e664e383988ab3402419f4551887e286229dd04515890d962de83648a4b149428b851b1e89149677885151df514466ad8d9c8a1f02fc06481b88a1b0a0c67a44f1806e00d400244ef845e1bcc19f44c581b606a2240c04b05d111ee63c8f7b0b223ca222dd067167511662d28be08877171c1b244178ac62f921fcc81717c6066445243ed819a33a21f4c18f0876047a1e9cf451df6146c7a843bb9d9e2fb21d1cecf17850e5e18c8ece870728fc51d861b13d90e0611c856f0e710dfe613912718410dd64798ae715c614ec53d433b8aa61312032c1fb00c90ca62ff8904864f039461a420181c608020f8c0e303e101963ae8064864709ec19d430f89de0e02165c41b1c550abe01c83748547038476c402582ea009211bc80317e1080620e8cc683e305d465941dd825a0b3417241db9c3620e20ecc09500a9044e0898a3e828b11e42718206823337041e6410980360c8a048c5ed0bb62c7424087c680c71cc46e8401b8212006c2a0809100c605144c881db03b228ec4b381190f9d07660ec8109012205140ed8063132207c20ecc1450212018c048899103b1076e03181450212006c04885411322076c51d87cf08fe0e8a0edc10900c602440a2899103b607662f38bce828b006c2a0806303b207740a28a3b14be259c5b387ce828b018c0ec81dd012205140f8c5ef175a338451941dd80c6042400d85410122077452f81fb0a2215ca0eec1d900c602440a281db89da128c1b38dad1465076600d854103b20e8c04881090716216411a81ed00390766048837f0211024600d8543148e018e2ed85ef0036018c1c1810903b2018c24485db0036150c0ed809117ce408480184b10626332c57641db821207740ecc0631f06076c00d406383b2018c08441d983b20f4a031c38b00c611620ecc10903b202440f8801b0bb626442f78479072a179c3098fc903620fe489d41f18212264400d854110063e0a0ecc10903b23012089cbc9124242ec550401b803608dc089406580ca11d410081f0846f006c52682370212006c15181dd21be2fcc5f489c309d220fc8a842a38212264411b41dd8912271a0ecc5c705960b343ab84a2831b094c80f4113970a0c9a048c109022606340488991175a0fa44d4418d812215442c0809183ba07642a18541031a044c084801b0bce26445b4916714ce0e140488b910896115c7c48c0283bb07642a1818d022604242448b010bce26445b48a4701223f0c157873103ae0f14107822d04560bec19e84e283b3006c0898109031a437c4c882a30a4906360c681d90a82077451d856707b107762a081190f9e3c6c3c941d98036076451f8807061e0f620ecc01b21be06340ee85ef08fe20b40ec882e83bb006c86f919b0fa1076615e81dd0bdd0636194818d111611fc3c7418d865207641ca81090eee08d4051818d072e0f6411b832908f2044c402871109b50e5e3e28a2511b20434634418d822e11fc00283d903190ca60ec839502121ddc11a80a306523e0c67088648653242c1948f83031a0012194c90b022e116a11bc01b038a0c9a11ac1fd077507661cb85430dae07641cb81db8a861e420eccd9900363e0c11b41c5975211fc40a4113838a2eb408941c5838a0ca42a0810903b6076420b838b07d9076e0ec8109038a0e2c276850f03ae32b422c41d98652150c44e8d9f0652150c11a84f114b907160ec81c5177d07661e981d9028b051423d8a3283b3219c0ec83290a8214340ed8a368a1b242c7d387c4882f0e2c3bb85591f8a105c5b683cd159a4012194c01b13860ca428645818036270a1f6c3ed14be15ce21f8a2c8aa3150c4de437f88f20dfa292c01b1499143600d850d0036242c7c187d08a1b3e0c43844f589ea1e044d644f588f626a222dcf830f890fb67c182bd08f2116c16c43e999fe17ba1e9c5e7040e3e0a0edc1db08f629120edccf103b60d9c0eb885914910e5e00d8a4d13860f6418788a31e36201a151c2a32132228a151c2bd105e20a427482a28707150c1c1432980362e120ecc01b03b20e5c2a18f8306510e5e00d81d9064d0e3e5f7853f17d10e0e11a8bda8653297451c89651f4e21b2193c01b0ae50abe2de84f50e6109e615e89fa82773a7409d8dda846f28fc2a18a3883b33e142a1838280372d7c00d408b9b520c2200dc01b0116))) (q (q (ReplayFast.packedGroup 6 0x5241d884c8830306042608f7086bf0fbc1b2435988b60204132c3211e71049e20b8b0706fe29a2089c1f304bd0196030816709e629e41bc83b304ca45241cc4061805e0204190806106b20eec21d806503e60684263406580c20d4c1af84a30102059c19080650b32169421f85da80cb0204190806106be0d4c251802f06b20eec0b382dd076210ec394835d024e0ac40d081d704161dd42ea806502260dac5bd853d20062e52089c3a306ea044c420838284170f1c10584c9095e06047b38f711bc23d542c68274834310ac17141278102042439482dd06423d5c7b48f730e42049c3ba85bf05c6075c0d04127878e049c0eb83ff22c510ee04084a8885716fc09383c70ee90eee1ac806106be0d4c25187290102059c1dd832108b63d6422885ab0aa231ec54543bb810224da1acc061076629e2032d06307762fca030c0610a460204158406180ca01841ac80810212059c8a48c510a621d2c80385d5050617a2030c06106cb10ac172426589e60d94298406581020c8403080430212059c21d849b00ca2cbc3a5872104c9126e040832100c2010c2e990c112ed124605f89a48877174c08a8d77200e25da215c5c90875099624d8b431ed90186132850d00c110267ac84fd1dc50bce7b98f611dc21024780406186aa059c1b18265229201841e68b2f0abe00b4096805f0ba63c74179406182ce0d8c1329149165e0d54394808107aa24dc190845b00c2114480a887d1eb109961aa83630102059c13282b107330d5439483630a6a314429882e3092a086410a852e85e71304040832102be2b8425482f303023d7c7aa8f711c7e14542c68405172d0bce2608f731ec23d5c7208f6f1d4e0174215807901b21dfc050845902f218a42b6869484cb1ca425184910731059e0d7826505ba148c040810906ba1d2c2f7816685bb0d6c0d7426581020c8417982dd00861b7c13240a3957629b405189488a9b2f2c551854d12450d5e23790d508d109961328dcb0afd09960408321021206ac3a5826505ba06bc01683570bde0572132c729092a099216ec2f30c1e186c16e85b91fad186e04082f3035e04241aa87290e96183c5d885550642126c5a18d832115183e0d783ef005a06ac0ae42f38a460bca2f7c4af0872344a2d1c039169113ee05f80c10b0d0e661cc84fa85e74304179447b82122bd2179c0810b46271c179847b15c20ba411181090e96081c2ebc3210bae3c9c71e82451e25178628d8e4a88f702042d183d108f50ae613e82b88baf0c844738f651c7a1004484447b938e2d0c23d45a389320ab424a450d95ca401a179c1af0866438404085d305e60fa42ea85610952182a27dc3cb14f10fa6011802f13c20fda179c2f307d217bc0d743e9835e0bcc1aa872907d111ee190847a85e716fc0d783550e520bca254c4a9063222c453e4451969a2d4450d912715a101865948b2d1592449c50a403f821201e43a5832105aa0b8c76e82bb09f600fc12381c700c21be447281e30bbe19842d784510c1d0e8e1d18bc886672aec6158b090c363092158c1090e421d2c7f4828e8543175c5cc85e11461049e118812704590a3e0848721161e46445384167931e0ac2051d0bb1851018635f892280bf273405181670bf643040b3805f010204243a5872d0c1a17e425885610b3e137c143819106662bd202fc05f05d207ec03088171b3e07147578790836304241508bf680c30ba40fd83cf0102017c0eb850d0642168c09d8223043201840d88e9d02720cc2030c32100c23c9c6cf828e8b47028c02f808105d2075c0fd850d08f2168c6cf8219078e17e42b0853517ee3b3c5f845a381020ba40eb81fb00be143419084791b3e1db42c78f9b17ee168c2fcc72d0c15168e2b08b588a1b27d43a5850d03620c4c5e7450d8b462aaa263c1090afe143209dc13b1e69059e2918166890314040c0860d1faa17745244167939a1204040805f02ce00cc190826482cf0ba40f98081064207ec0dd805f09020f3c0b38207044608643d38061140912e629e88328903017c24a42f39fae1252132c2071e69017e17280a304ca017a051c0a30902020449686ef14f1028e4e680a2851f2394508828f14ed082e06482f31349028e25c82e50b7e17e417284b90146020419084c704161b5a36dcf651e2615247b646d7806626d479a46bf979641e455144b981460ba417285c90b8616fc2e384b9092d19b63d4876a8bd71d2c286c7211e71028e05186fe85eb042440b40a381460204190848b05ca0b3409681090e96176440b40a3a182273405182f507d302040848f9d16860c843a58f3485eb124c051c9cd010206ec190850d1f3a0ba417281f90b920aec166876105ea17ac051812d17060fa22fac7db0fa60b142f5450d8a1a0b922f5c1090a7700cc3d587db20f220c2286c5bf1fae1262282c0cd174511ee49b8f3487d3296c11182190f4e01844f188d2879f29cc09642f3819202f415c42a18e5a0a0e8018bf483bb159461441a1a12e14148b1901b06d62f0a0c0c5f508b1020617981a10e0236740c082b30b3e0a0c04041a185e606843658d330ba61bc486082e905ca27340fc85c30b7e1d840ee8fd701360f3c4bb837908260f541ad83cb08f2367c39082a10a750f3e2e385bf076614c46d9850d042a0cfa1d5c56b0c150ac6396860c854340544ed854a83bb) (ReplayFast.packedGroup 6 0x2b2c1028b3b1082285a102c205166a00bc4c49073055b23fc0ef82ac840b45bc56585e3005e26242768533142e08148af42ad9f86285a0ffc5df05d907be0ff81ef00610aa6278806a854b00bc17d41f78f7e17040fb428583be0a12150c32100850a3e2e783e0850b00bc4b4428188360ffc3644279860e0b4a132d03f206a10a470e913e84af43c427d902d0b0d04fe4d08e0904ae267c09f8dc284af38243d98dbc847f08fc0b640af877e0ef406080ae840700ac00f8202847f05f4383420da00a08fc444823084173f7445b41fb83be1fc20fcc0051776092473341f3908604343d541eb871a11d20eec9d91c2626da0dac1df0369076e5de84108123006c04841d189123f220dad0db0a0106ae2dc8d08812317c40a584791f9202420a5c01b005e06d40d581d12136052c51941d1a13621943c2847f0be1073615f8278838b187c03741b58be20aa469a41b18896245a0d7c02f12bd06ae5d685ec8347329c7f041a1805e07420cec25715ed064e07186d0831b0d341654181854a0b5c19f41778faa117a0b3c0d912a105762e78afa801b0a9c006414b822e45da041c083124505260bc89aa809f013c0c6413b839a2142089c92316de020c44b40c989fa2faa040cbf717d614f45f840619776394202fc4e70a4100fe2a1838e805f017c26e8081005e00fc03082f702121d2a030c05f16be00bc17b803f0212018406489fd11ca0c0c53a40c980be00bc17b8109022601842c5813b17d60cc40c9819d058a177c197860b0c1a09ac216890d05e20bfc03d817701923fe209dc02f007e0bdc096c1091559044e01782f7021200fc04085f4819b27cc72940c989ce177c305890d061a145c28040638872136a01fc0c90102018c164803f0a71032602f82c90102018c2be81da80c7017c0178abd0442167a02fc02f05ee04245fb8081019200bc17b82b100be020401782f7021203243a5839500c6033482c840711c903362b2905912a50326603805e80c3020401782f708f5017e040802f05ee017c084872100c21d2c0648fe91861032602f8081021200bc17b872100c20c843a5857f019a032414740cd82120cca064c53d1ee50186040802f05ee017c17381090e4201846188b15224a29da030c06102121c8408480c90a7a03346bf86ce819b2c4c0b188fc81932c3c6188a710fde253a062c541071d01960848bea80bf020401782f7021204b4173805e80c704245898a1111fa42ec544405f810200bc17b8109025a00bc09d82e1042e088411281f903d6075c08982f7010200fc81281db0192019429a83b30eb6054c08284cb029614d47dd80bf0212163c04d805f0786104c5be80c50ace24d4327405f80c204240ae847100c60d9c02f90630199017e084898f15ea017c0d1820d0291017e084805f0bf1057608484e10376081c4c789a100be3de20a4cb57066104ee55e8081005e0bdc084812d8e9606c2030c10900c229b48c88b08824f159c06281330c9d04560e28bf6822700bc08482f7167903368c58b12807f00fc18440a3841e08aa050c61902663602030c1dd1855017e4188565106500be4e680810ba60184084832105d200bc66685b91fae1d2c1f182230ef500be17481fb03e600bc02f8061079e07e40eb80810642042453c85fb055a1d2c05180a105ca05b41668a7f019a176410c82230b3e158408984db0956175c5e78b27036a3a6a089c3210e96176415d83c9078e044c7978e4b022a184c61441158a9a11941b584e7153a28c41508dce822739d472f8e770bc239ea066c8310ff220ac8b2880881470204017810914f217ec3a582e903f607cc1e7832105ca0aec0d783b31b6608642ec853a80c3273429180610afe020408483210bd502860c6809f15c21242030c9cd00c101960668c090611018617281af1b96020403283b30dea0182032c2cd0b9204546d9828103561ffc8c084af02b901864da8497064212a479a402f80be00bc1649007018d00fe06691a4805f06bc01789f7005e29e4030805f02ce0ab44438081064210ec01f84e51f3a3f5c23c85bd0b7e17542f182e31e72075c03280a101460dac1ab40a397ca41ec5f340a1814215bc5bc40a1972a244454c90bb14590196016812d064218342588901095e05241f881bf019e252c14282190e361fea030c37d067500fe040832102ce29e4017843b0142042444380a3007e0d9c1aa835306f241f403088c900ca139c27f85030a2a3d6c7888e3b0a92091c4a9406186423dcc7b181130a32182a01fc08102ce00bc53c8109055a028c190843b0142221c1a48023007e15541ed859f0822088c10e835b05e610244558065119100fe19080a3013e049c464806100ca139c09d836b09fe3c3c2818e3903ae00fa09dcadb146224548948b9a824f3d647f48b9881430424156802d076631441cc853505c60864103812d092a0282089c0651581028609d86db106101964a78c2f217629c2030cbcb0ade2f1a017c16701020184032802f06f224dc22d8264805f059c030805f02260c3c032808108760d640c0802f024e1662017c08102ce018402f802f02260c3c190843b00ca0d640c081090e42028416e835d076206840eb835f04163e721afcca120362fb2050c30f06be13040508f6f1eaa13f427c84808143116476780a083030c3c1908f7303020fbc22e835f095e)) (q (ReplayFast.packedGroup 6 0x64c09c8e5d007a0c1c042862904ea1a54776826b0d663bea09cc1411d62019c6e980e71c32035477a8193079203bc000813903163a54179878882733bac7588eed068a21d206ac0671ba6039c70c81411d62064c0338dd3054604e40a08eb100020cec26a80671ba6039c70c80ef1dd60c1c06a433b82e605c4776818b1d290a8e0738e19007a397209cc1411d6200042e385bf017a345468b813902023a52033c1411d62019c18f833b1d2a05c41518ef509aa0d5c311865d07be064c1db8e1885470504758833b1d2a05c4033831f00ae03448bc8ef1083a0a8c0758eeb19b22c345bf8ee88677000407f8f98863f050400085c70b7e02f468a8d1702021c120a0c0010b8e16fc05e8d151a2e03b46e9835f02823bbc06080bf0e823bac05e873b1c3203b46e9831f06750d7e08081431d29050605e80bf01821cec70c84050e823bac0768dd3060e1ac455a862902821a4426c8fb70ec60d6624e87711de50d5e66c8dd285e70bb407680f31d610bb66e9814382663972079c1311cb900060b382ed0182000405f82f31d621d0477581431ba603cc19dc30715690cce20d8ef285db00041fe82ec81e7050c6e980f302833bd40a08e5c861b345468b860485e7050c6e9803501e63bd40008f030c3e42441868eef063e0bca186c1431ba603cc77a80351e06187c848840505e5050e07380ed1c323ac40a1819382c239720a1c0e71c32050c777840501e63bd40768eb109aa03bc77580d10efe18cc33a82f70891050e0a18c671de1050e0738e1901e63bd400081431dde0c7c0768eb101e63bd410086a52122039c70c80ed05e63ac20a1c0ed1d62039c70c840504021a9c08fd06b0dc503ce06880f31de2047c70c814301de03b47758eb1061a3bbc2028ef90b26064c337430d823e3864000831f0286047c70c80f31de200040768eb1083a034453284cd032611020a1c11f1c3203cc778841d0002030405f8dd305463ac43a08eeb02860ff4000811f1c320bb62008ef3080a2d9477742a39c32374c20e80d103220bb4178862d0d4e0a8c777830d08820c7e1fe8401061f2d94779430d899a3edc179840109563bca151ca850c3a40d4371411f81ce03a46e98eb105e2336400080f31de203a475880eb1dd6107406880c10c4a189c34086750546111c2668427023e3bb2151c0eb061909d6185832d05460d1439240f381e6059e0b38e1881e703040008ef922f23bbc068840501e63bac078827505623bec1878b6d1de62cfc2c58f9685631084158430f9dde101400080d11a2a345c67d83611de6106c2208305899a299213aceb103271a9484882f281e700048bc8eef080a01fc68b8d1501823be4143859303260f1c6e980f3028613647d1827508423bcc77d8b6d094e33ea0c9cc990c222cec294859e8287034477c8a830b26411a000c0011dee134c75880ed01e208ba000cef700023bc40b38e1903263ac4076830502863bca182c0ed1ba600d420f8cbb01820ff42028a611ddd064e03c805d083e03440ba8305032641dc1768dd301de0c3617b8eea860b0c146e980ef163e3baa182c175083e034406082ed0d4e1adc22083fd080210147798eef060a0fca176cb0d05d90bde2c98ef882cf03ac073822e8007374c7638ec480033bdc20f800100063bcc1ad82f71c32039c0758dd31dd609ac0b38efb0d4e061c586840b06190bde77b841f061e18b43198b0d0cea059c77580f101de0bda187cef70002000c779835b061e374c07780ed1dd63ac41358efb030e0ff4179430f8166107c068830f1dd603c47588e5d027a05846478a84861f059c3538b0d1505000e20f80030d4a424458f8eeb01d603c470c8eb108020bca186c2d11ddd000e06884410802386407581671dd5000677b841f0002386407380eb01d23bac0b38dd31d62034417880570d4e1a8c5868025000601aa000cef7083e034403c80011d2a01640bc86950c7e1a8c344844107fa10047798f95060b127425e40019dee107c06880c1017e000475880ed1882374c775803500da189c33a8167998a3be20a1cdd3006a107c667400180f23bdc20f8143004a015c0008dd301de3bac1828ef302ce0c1e1228ee8860b015c6e980750c75050e06880c10c3a1a8c220840508023bbc7798d390c763bd41e28dd3006a050a181c0591d290bfe638817105f7409474a42f79ba63ac4176c2ed15090bce3a68e5c85e33ac46e982ed827a3972174ccb1195e1812173c31307550b96039805485c716042fb42e187ba22ca16ec3310322407216bcced03ae0cbc1438b6085a72a1c1438dc7063d0b36084879683f31f2c3e1843f0fa1028609d84da80c302840fc8060859300bc4de40918bce024417d42c580f63342158c58d08850ab653b809114d5081624e84c081870ac41628acb055a2cd457e82c9018623fc1028b37055a2cd459c82cd151e228458c8bb7029e2cc2166c2bf0609030e1668205166e2cec2b582ad166a030c2ff857f151e38546c542cd96762cf41028b23166d0b264418a1721321f9a162c2ad166a081459b82c50ac215ac4538b3a855b0b2415642cb9f6600843aa87ba85930b245658b3902122cf41fd830b040a2cdc2b78e110c150b2659c8205166e15bc708918f142d0ac60178988840b0ac4102856122de2b2c162d191142d081610282b182122cf2102cb3922de) (ReplayFast.packedGroup 6 0x107477a858b00063bdc26784470d4609940a041f1883a397401e802908023bcc1fe80d9000613545aa86a90cba06940ba881d1ded069e0d3858b01b2397401e807f03e23bc41e3863b1de6100420d80870c6619d42228229038245e475884d31ded08a61e3863b0006104c3f641f18b16397401e841d03e23bbc202802883e3069c0eec00100cd069e2c580d91cba00f40018dd30d863bbc542818b0c3a189c20086751de6064c778841d088e13340d387631ded069e001815b04ca05047584193878618ea0bfce5d02c2134c01a40cb80f23974001800101ee05e4813914104c6193451e90910e9a3ac2023c26505f500660008019008e02be0268192808f00641a984cd1cba000c6e9803701be02bc1dc80cb08323be46cd8046815f374c06f8e5d006e13340018001078601ac77c861d0c4e40fc33a80af008e106421080cf13623bea023c001088e33142c68eeb008e3bea057cef51cba062477b84e10e0605fc74a40199dde069c05781dd0032107c0c48ef680333be40018dd30a0e189c33a84cd0d9233141fe84051dd6006470c41dd8196000464940af834e3bbc26681dd09b23bdc20f81e71ba60f1c24b90ad015d079e0018507035a189c77986751cae1b220eec1a71dde39740018eb103ba374c283861d207e25343f58e9483bb0f1c31d82fb1dde3bcc1ff841b00fa038c2668e5d0006000402c8171197a3864104815f0cf231ac32c865f04c61a7c33a80cf1622111421b85691df506de87a8e18835b141c82d8280834f39747778ef508ce000c3fd403b80763c0a09cc003078a374c06f813881770ff42058333088100d60698003150a00d43118ef70cba02ea0c9c3c500ed062e54280d319b905be27a81dc82cf098c067406f9ba6000c037413987fa102c779841b192900d60718003006a2a1430f9091010e413c1fe830e825710d43b181891de604e426141019ba6000c53740ef8fe61fe429f87f481a313542678eb11f7a3bda059c34b0d2641ac32886a722b23b141118eeb01ca164c33740a98a7e12e200cc04f0459000e0b3801901a23ac468a8d17031603bc0c98dd3025600040b380d11d62062c07781b7020202a4059832b1a2e345400c81930482181433b82551dd62f1400140ef82ce006407790f51a3e17ec590802f059a3972077c0d101de3ac2080c18b02ce00640688eb11a2a345c0d681931ba60404095c70b1cba007c099812b1d29040668b8d150032059c0c98dd301be0cac0808ef1083a017433b86051d8a09540b741939a3e3e2c802418b82ce0344758800102fa06e2077c17f01dd05be7758b811dd1059e00c80d102d63ac209ac01b0a8d040600c80d11d62040487a83c71dea397409a8140828709bc7904141825e3a52080c10101df0bb474a401982023a5400c80ef1de9006600c8eef02023a54000806705d90406068812f1d6103fe13e843319ad03be09a8e5c81cf3e147ce8bf68053036456c40199c32006407382871ba6015c202804101b2034475880ef05a232ec30f8627161a133484886750efe1ac4221815f0482162c857832302de3bb47668029049503ce0948e948033039c70c822300323b12077c421083e3bec15a8ef680330344758800102fa006420c8421053a252c49582b91df5006677c84fd080a010406c80ef0efe18b4332868b22b20ddc72e80190222079a077c0d11d6205f4000815f0372133422086a71cba1a2c087837681cf3be470c840500820364775859301ce110c3529091060e0222073c41d0836107c7788ef301ab32dc77b40d1a04a03cc74a40bd880a14aa033c3c9009a08a411187ba8003000405e8e1901ce0bc405e8e1901ce374c0758eeb00ce3bdc0008eb101a23ba402b8175083e2dfc5868cd8817b39740338ef700023ac4269841f01a200f40b081011dde02f452a8086817b035406083fd08020fcc7794001818202f405f873b01e238647758307000218b405e80bf01821cec70c80ed1ba600d406a80d11a1a321c0448eef1de60ff41f940019cba02f405f80c10e7638640768dd300022c34542813301fe3a5206ac49d01aa057c0338ef7083e00040aa8eed02f63ba40778e1901ce03ac0748dd31dd63ac45a984d3065a197417884c481df000406a815f1dd201ec0aa8eed04de019c77b817b01de374c076814081df019c77b841f006a368a06ac00101aa38640778eb101fe3a540788eeb01da374c18381430d8103fe07f812881df019c77b841f0002134c0ba80ef1dda062c74a84bd0d6e414c0abc7eb1cb904062028a550efd03be0338ef702ea134c0c8800101a202f408081a503e20cb477580ef0e0a03fc095410180ce3bdc32f867502b6181c2c5903b1df5035681280671dee03a475884d301ce034474a87050cf2196c586835680cf019c7778101063e374c283861d0d22035400080bd0206055c3af83588283064c7584139893a1dc2080c1411d62039c70c819301aa00040aa80ef1dd603540a08eb11dda0d14196887881ab057c0338eef01aa374c18f86c302cd03560af80671dde00040a08eb10676171c2df80d1017a345468b80ef01ce3bac70c8041080a1dfc183862f0c6218cc32e86810cea256477d86b31dda0cb413481a7052e10f408083030da5019e00081411d620cec06880671ba603bc0738eeb1c3201e406a8ef522f20f24778805d083a)))) (q (q (q (ReplayFast.packedGroup 6 0x36c035861d161a003c77890251d2a05c40c480071de6108c02e807d00021a5413180cf08723bec1628ee88033000403380071de6003c7788423069e3bbc00c80250d4a00a41d7805d00fa038c59f82ff0b16144c131856d1df610e42c140199dde00640038ef3001e3bc42118e5d0006133407183ff035a11046e986a521221d340db4029800e3bcc0078ef108461a4c83586a7004a133407183ff088100960038ef30d3e08143b84019804a006472e80251dde01140038ef3001e3bc41a784230006133424780e307fe1104353906b0d163be435a83730a2613dc0548abf01dd00960038ef3001e3bc41a7842300ba397400180010792374c77c80e3006e01ac080861d206a0ebc29287351dda05cc0144019801e3bbc0038ef307fe038c7788ef90312005c33786a70d4a41ac34f86b50ee2149424e810a802f00042c9858d1dd630e477d400f800e3bcc00191791dde003c1e38dd3035a141c266861d0d2204aa007d179086a0ee41ae800f08ea0062007cc99215a1262003ce5d002e3ac4003804d1c31001e012917b002e3ac407180071dde000c77b841f02ea134c00781a502be347c6e985070c3a00d40238ef0806b001c0f38eee801f001c777800f0006196c58685071ba600d46a18ef0806b001c777811f0cb500a67668ee8802f050400780350006001c77780171ba6141c30e903f227e00a201ace5d01ea03dc0794017802e38640038eef001e00040248077078e3bc477c834b083a00d405981f1075e14942198071007a3bb481f806f1dd6164c1348683048243a2037c003000203fc15a8e95227e3bda01ec34b1cba011434386a322b20dcc762853d044619bc0728eea806b005c70c804907fa262a00bc00f025e3a541498ef702f2397407b805900f2001c77780450006000406c8017083e3bc4217863b147a0f1c131900b00dd005e20e913f0caa1a6c6614007801e397400180071c32064c778801701b2058475881c11ba60aa430e812f1d2a0994014c2931ded001e1aa8e5d000600042058051013a057c0148dd3006e037c035861f2026001c1d08461017a0472003c001081641f438f800700a20004205809d029a1fda014c00100ce003a012c40d0619003e0078ef7004a057c07340259dea00f470c800f1dee10c425590ed1dde397400180251d2a03dc6318641206a1b8c65b8ef0804b003c5c48ef6801f00f470c8ef507aa397400184cf00fe00a40b58eb102ea021c07181a50cb6195c32f90530d3a19d43818e95030a003c777840b02b600d41fa400f81c6133c0018175034a197c33a865b0d3a191432b83d51cba0004338815b0016003c01a8167004900a603f803d1c3200a477a8e5d0006347c2058eef08ee119c3c6407f807a38640148ef5099e107c72e800302be347c1fe840b1dde0114233807f08821a9c345869d06ee052c243407f9dea00f470c815f07aa00a468f840b1dde397402283fd099e107c00180a7014a038c0728eb11dd601fc47d8e951dd23b140e381490d9a1292014cdd301be00a2043c4d11cba000c1a4835506b63bbc7788467015500f672e803d009a3ac201ec087007a3bdc2558dd31dea032c778843101a6005c0af85f31f46048474a40cb810e00f406a4087810e092c777842f002e10140af807f1d2a035406c841f0195021e7788ef51cba000c00b80d902be01fc74a81210ca63bdc26780868243397400184cd010e3bdc073c4ab0ebe00b47d5408781ee10740bc826502461a8c35784471646121203fc5f309b63e7a029ce5d009b058400b403d9ba6034c0144035a06a133c7798003085e10cc7788efb0b1a316c28e85ed090900a677a84cf1ba6000c72e803700d6188c33181090909005e72e80bd002e397401e8003006a01341aa80291ba6062c54283fd0c3e404c08e846100fe08b402983d1073501fe72e803d000601340148dd31cae062a014c017009a092c00b80351dea013472e803d000600a41fe807f023a192433d8b651dee133c241407f824200d4026801706aa00a41fe807f1df2021c2c681871df5021e778841d006a3bd406c8003088e1a9c34e801b090901fe2308ef5099a10fc07340299de2107401a8ef5009a036472e803d0002021c014862d0c6641ac33a84410402133c7588ef7075a09b477c85930a4a09f4775404d81b2397401e80031de61004043862d0c8a047400b80031cba00f477984010316374c026846100fe33947788353078a0e7c63f839a806b036472e803d0006069c6e980351de61f648274035834e374c06c807f00060aa430e903f006a3ac41498ef7227e050201ac01702fe00d477b84cd0ec5069e0ee80179dde000c3618dd31cba069c77a801708c208a477883c70032124a114c77f023e18b20f8ce5d017b03dc17d40178efe18b432280d9007a02f400b811c834f1dfc316864501b2119c63180170179048606c8e5d007a000c0d38ef503e23bbc233877f017a18b400b812083e3162c72e803d03e23bcc200841b005107c60f88353034e3bd42c58e5d007a000c1148ef7099e107c0148e2107fa374c7ca804d078a44f2114c1f1034e3bd41148eb109aa00d46e9824b878a18ea114c1f106a6000413682291ba60f1458d8ff28453397401e800303160ff440e41f1834e3bd42c580d91cba00f4778841d00520ff42008ef306aa07c4758881d1de2) (ReplayFast.packedGroup 6 0x367415990ad1fae17ec12785bf0595008604e86cb15be1c0418e8d9d056611f43bd859f041a00841668e710302006c2bd843300c6093c73681c120c228c41ec89a680430acc2cf80810566167c3658701063a0c6c3dd80a900ee0604010857b042502a6159859f0d961c0418e824f0af6060204ec2b30b3e0274159857d0ab10276127809d056636742cf833f00ea02a204ec51121ea11f404e82b3065602bc00d890714462a5411c8b5c815f3c8c71b8f0d217e035c33e90911db6042419288cf021a39c2055c10917e1027685682b3013a268c1a3833f01530fb4038402599520092053c5ff0541029664d8c9d0c0902860f988ce813b02fc06082b710ed02066ec873f1ba212240318457023500fe01f8080813714f45f5403f807e03145f240878a862fc203fcc3d0a0501be08891ac80d716842fd870f091e089c0504067865e33b414381d704b5016618982c706620a440274053820609e2027c2bd2322440c7e18fc1085a05d46ea404d8c1212c4625854a80931eac46781111245011e19a9174805300a447240458bc6302a01ec48f201900d62a985a1127a00d201dc33d054900d62a9815c80530a1453640259fae454c2dd875080331e5c0024017831e1a6200ac4ed0a1634e442b400f81ba40dc01c8758801712541038da6800f00644d983d2800702fc13e8d0e8003002c758800307fa000477780071de610040078e188007000c00c8dd31cba00dc06f806b0c4e19d40038ef308363be400a8ef500163ac42208443099e3bdc0c180168003397400c8dd3006e000c0e28e5d002a3bd423380030032374c0038ef3069a00dc77c82af1d8a002c75880010ca20dc41fe84031c3205ac8d940158186397400c8dd3006e00540058eb1000e3bcc03e800300020f0c77c8eef01be141c0d683ff0c3a189c34886750ee20ac424e8efb0c8610dc0388ef71dda12d40a14019802a000405780191dea00540038ef31cba000c7778045069a0ffc23383710d421a3424e86631df2006c24384cd01a1006600a800b1d62001c00183c7038243d459584130fc900560058eb1025e005474a80071de63bc436a8e5d01ee001c779834f0846000c00086930d2e1a7c7d883e7227e338c77b8eed0e6a430a00ac3fd000e3bcc0058eb108020ffc70c8eef001f01444c5400b80060004005817500a6038c2698e1900323bbc00a83fd1a6e057c0d2865b0076014c70c80191dde000400a83fd00a2027c0078353073a0e5447b401580a63864007802500ae0052012c00b09a6038c0038ef3084a05d403e8003004a41dc6388c6b20a642240af803b00323bbc1a9802902ae3a52014c00100a6386400c8eef00a2026c12080fd1a3600c417e81c304763ba2012c0191dde003c0128e95006a00ec48980291df500ee778800708d63bca01ac0531c32006477780510016134c07181750962001c77980030002196c35381a503523e840af828b01363bac12980fd230e05dc0ea84ae804b002c26980e302ea000c012815720a6196c0d4826f065d00a61388ee8804b397407b800b09a6038c0038ef3084a000c17b84450d4e414c89f401980a6386400584d3000e3bcc212817500060ffc0d68dd306ce038c22086a90cba06940af8208801f002c26980e3000e3bcc2128e5d00060094778800f1dde01141a683ff035a11046e986a7078e1a2c2f28ef4801f009477880531c32002c26981751cba00041e183c51dea374c0078139003100960298e190016134c0718175000e3bcc0018001069e00a477780251dea0e9c34b906b0cba1a9c01a8b728053001c779834f0016134c071842507fe1104353906b074d00960298e190016134c0718175000600041e481010cb61a9c01a81a48033057c69b4015a1ea374a007c0371e0630b41ef400b800e3bcc20d80191dda05cc0078ef5000e3bcc03e8e5d0016374c01b80db04de00ea005c0191dda038c005826f0029002e0078ef51dee001c7798e5d00b2002c02e8e951de200a477784670049005677b80151df610e400c8eed02e6003c77a80071de601f400086730d02014c70c8049007a057c04d82410312033c13e83c11dd500f60b980071de601f434a865700062dca00ac01500a6386201dc0570075005600c8eed04ee05cc0078ef5000e3bcc03e8e5d002a374c02b803701b600ee8058f02802b005477780191dda09dc0078ef51dee00a4778805d02e6001c779807d0006000407184d5181a31ac33a803582be02ec69b4029878a322a00ac00f1dea001c7798e5d08ce005402c800b1d2a00961ff80071de60d3472e804500060dc4343868d0d220e941f2811d093a057c8c34015801e3bd400c8eed01c6001c779807d02e609dc0128dd3069a39742338045000641dc63886450d1642241b883fd0806386468f8ae102be09046318015047a3ba2012c05701b6402c01d4019801e3bd477b80071de63974001800100a6038c26a8e190e6a3bec00c8dd3006e06b47818e211dde1874313859100a234a433a8eeb0176027c02782411dd23b140e3823c8033003c77a80011dee014c70c87351df6038c26a80191de2001c779834f1df21634817906b0d4e2d5200cc0010e6a3bec0c780071de610d400c80cf04c609ec7748eeb064e1644355818d0cd63bbc2bc8353078a330200cc0070e46430a007c0031cba3bdc00c8dd3006e)) (q (ReplayFast.packedGroup 6 0x4242da85b10b9a0f1429b803b17e100062e685d1000212546b985cd0ba2081a000c0c31af2000c6a28009099a00142e785cd0b26002c1e383c91ad635a40098001043233dc27e801b1855002e0018d450b26002400285b30b9a180c27184db01da1cd419f8d650116006c6234005800a00260018d46800b00140078009001600dc2e6859319ce04f417a4037800a0024301859305d1002e02080050012180c2c9800b05d217342e885d3054a06cc16640058006001411780570b9a174c4e1800f01be002400285cf00c6099c627832b05320ab433f8b0d1a0201b401b919c80c7037c6278cd300060cac1a1808500da189431386810cea0a64411815b016e34ac6918447060a1cd202bc00f01be002400285cf0b9a010402b832b06720ab403182410106346413482990cfe2c340368085806e3242041c5cf0ba6099c14c867f161a34040368037191a327c10182eb02523212031c0df053619fc586806d006e324464f82eb025e321202bc5cd054a01060018005045d003e61b800f02122792007c00f001100e60848c7c801f164c63040098006312406f80051a22026c004861d00ae000c64b8133197e357c6a4827301622e246ac4009800601b401b8c96800b0014007800901ba009e0018d5d1a0e090c69f400980060014301800f04b600e401380088073173c2e6801b1769009e0018d5d1a0e009c2bf8daa801f085c0e58005000616dc2e68b410de61d54277810901a90026004821718990026630801b0b9a173c0018c490b2630ac2e986031886096c4574005800a3184001800f001200142898603007236ac2968d9700c635e410b8040801f00240028083001e14b46d58039804e341c10b8d78804f00e42e685d30b22270c13585cf168a077c0848c2a801f000c04180df041e002400285130b9e174c6cb844f00c610742b08b331a5a341c01c8d210c3a187c81a8617177236846758d3f004e003c80a81e481070014630404184c2341c67580391a42368485c906e801300140018d5c800b00240018005042e3512004c00900060014624851319e63b1c31282310cce0242004c003000a312406180df0a2617342e886030b1a35842968d4f079a0f4420e84790012085c6968cf31d8e00e430e861f1a6240d484886171aa60ea4675835118ee098402081e503c6022404285431e32020a004c0031a8a00162c980e10a26001413580a5042e024406f85130d7a1a3c81a862700da34040048d0b075214b467e40a5800a09ac28980e101c635ec35e868f0a5a40d43138d6b1d4a00241d440058a26038410785d30006037c2e780a50462038c356868f0cfe189c14a8ea51506090401b800481c7144c09a40a581be173405280918a8e15142e98090814b1ab433f80a50531038606185930a26038c0848c5d0b26000c2e785cd0c06174c2a38c2b0d7a40d462682171886038445783c304c231546758bb918b1038e2e685d10229021e29e808681c3310c27e8c528083000c0208c7718da090c63940d79a3a38d201dcca50a363242001c0c3000600ec113809b01ae30fc81286d91875035e001809b01ae322409990251969035e04d8137027a409464240a586560a9204dc5cd05e900ee00185cd007635e42da85b1043a000404d8d6b0a3614dc012409b8b9a17441e381451ae500ee17a8cdb0c06313409e80a4800716d42d880f1007635e40be801b0006026c28983b51ad614dc2278215043a10cc67b8c4d0b4635ba04dc0f1007617340be8d790036000c20c8bf101ae000410a821d19ee313406e82b3037e133476380df20b6026a06ec5cf0b9a00fa06bc51b0a2e35ac21b8d7a800716d42d8892b1296033c00180d68077173401d409b8b9a2fc42e7809b088d002e2e685d100150366084898e81af16dc2e6827b04fa0c2406ac74b0e423622033c31100cd03162ee84e722a246441ec8313130a0cc416380f90aee15d409880bc80bf15ac2ee860b0c1205ec02f859504e60312069c10d05bd032e8938058800b12b400240bf92560d0a03ccfc319da27aa027d191220610b418982bd065e0cc47e18fc101c205d405f4025804a2bbc5248313005e26fc197833101c2013a012c02f1022032c5f280ab05f23f8c01085bb17de01e40128bdd087e2dda065c0ab201a032c5d280d1891a030a065c811005e02ac4df82f9000e07ec4944079815600bc806881109162e944df811105b600bc4df82bd1491008617c802080b301e402c404f80f2013a034c07900d102c603c80b0818b01e44e440bf80f2375205ec079228d02ee03c9048816701e47fd40af94b6205a049c09305c902a60868816813b04245ec404b98362372020c041048e0924697404199de09146794007a032027405482a704b20a9c80680ed008242b423e804b04320f1c2bf800717de02b62c685931e4902a604e80ad1aa9010604e9019201a0cac0e08f3d1aaa0a9c0568e37008202a2056d0f50bf605ac58540a99e46090471b80a904320962054c0ed00021eec13385fb0e3a057c585409da15a0a9c126408199da1f5a03ec40f02d901e608480790ed101ee0888ba080f3020403c807b18ea08cc03e807b1a761b1430a8d3c810300bc0568c6e80ef00bc4bd4021856602746ce8701063a008457e847d0b3e031c0dc8ad721de08bc118820f0a5a2ccc031c3cd0185008604e80210d96) (ReplayFast.packedGroup 6 0x424397410b82120fe2080c1090e4103fe08489ae81fb04243b240fb82122eaa07cc10917ed03de0848a4e81eb04245f140f382122712078c10916dd03be084891481db04244d340e782122df2072c1091715038e08488ac81c3042445b40df8212260a06ec10912e9035e084896881ab04244db40cf82122902064c109124503160848954817b04244a040bb8212307a05bc109153902ce08488ee816304244fe40ad82122a8a054c10911c902960848a7681430424440409d821224ba04dc109119d0266084885c81230424452408f821221ca043c109112d01d6084814711422faa005c109001501c60a6800280bb115c00140459f8633b44684043895e000a006c00d0c020a9c12d400d8086088c10c8225068e0cfc446800d0d7201c2021cc45065601141f18043054e0f54092805d0bfa0904315826901ca432c1fb8773083210cc85b80bb0b2218e2022c5fd0c020904195833902da0cdc10b8d5f05c6023c04c862b18ae403c7fe8c810e6a18dc022858b128602ec2128634808b315c1958c09083202ca004c1f70012074402282a720aa0fb402b8b6b05f20424396830b05062fda022c1b309420a9c82a80452052020a022c1b3054e415458b8589000e158c067827f033a2a42004cb6b05f22a4c08481b316be0a9c0048589008a415412c808f0e7a063c03a84bf17be033a03acb6b05f21cf425891a100061b9403a8bcb1f1a2dba03ac003117e1132004c73d16d6087c1128b5f054e41546af82f9182e06cc03a8b751f9206cc1e385350212205c5f58bf10e4200240438bf68013002428f81311d59022e0cb810d02d101de0a78002808b01140b6404d891e030a013c02715e60134502808b15da00bc8df897a809b2d7c47a4027818600bc4bd804d15aa022c576847b004e1c3c2a780250b72191c03188f4804f2bac0268ad5004e2b74017897b110a1f7a026c47b009a2bac0458aed01861c3c24780250a7a3f2c2de91730cd20d9c84f8adc809b01dc0458aed15e213a42b282ef000628143ef85df03d20132045c47b01162b54017897b15e2024443c809b072a178c47a8a05057a42d453e80c7181615c204dc03515e62bc42b2809b004901360268adc81372edc00184eb0bba18242588369029e0f5453e81b1095d0246017897b140a42643ef408b805e25ec3ef8a05097607a456e408999da075c12f40858e1e0092000c00107d1020e000911e80ff0004666407d80020682036c0010e55018e0008f8a80af000444f4045800219da01fc0010b95009e0e980268053205c01480a1021a238a014c02905bd009e5908027007e000c0848be3149e0974556404180022252013c001004e2c8444a4027964204248d38555007e263c40b802708f20e4a013c02700823f74452404191ae307201fc3851f5900de0848bf480530f6401440278416307a008c9c5021a2292004ce7f1cca3a0472d870d1d0d001e0008604800b000430281b300f9000e061802f1372027400181a30011000e01789b9013a000c806848d17a2202c5cf81fb124a0be4003400395d200bc4dc8011101600140cf84cd004e07ec0ef8fc319da28d4001913b14b1000e001832913e100464058005033e431c4058005033e009c89d8010800b027401f8005006e294c0d180c2806f001401f809d006e156c5fc8bfb006a449c5ff4037800a00fc01b8bf9006a2ffc4208bfc806f011404e4005807e001401a8bd0800b027401b80050e1e030a002c00517662ebc8938a34806f00dc5284005800a290a01fc03f1016009c0ef8041237e0b7c0888a348083156c04e403f804e077c7e18a50804f249401f800100060b541958bd1008215747c5871305a606ac2e08a07014e0c8401383d51f760f8c6b38369043e2aba020c09d065601046ba836f014d010652180cb17ad00fe0fb892480770c4416b4037857a0c4c01b88f10ffa26147e0832f0662440c13384b709a203ec05e4037974207a440c402780062ac416989c08037077c03f401386ce2da4061401194a600d452c400f818a013a005c0a907b100265218b9f000b07a44054003805e26e452188992132202a000c0050186000400185cd0ba2180c2ce800b022a11e410384db184601d400785cf079610d40678009007e36ac2c88d5c801f00140618001078a113c00186030b36002c2e685d1022a08dc06b821f015a35e2005c0010006180c2cd8001000a173c2da85b10b9a002c0078da71ae6087c299803e801f00140088225001d00460008005078e113c2e785cd007e35e2007c005078e0f240008011001e36aa008c001000a0f1c22780dc801f00146cb8d911a0e087c3868d26801717342e88497000200142e785b50b6217346d380110a66087c6b94009800216d42d882108003001400082250186001400580030c0616841e483c70002002408485cf0b6a16c42e685d10ba6046401f800f004e0122007c0030c06096a005c00912fa369c00580010006173c2da85b10b9a180c2d0800f0a6e00fa007c21f0009002e00480c3021200141e2800b0026000c30185a10b9a1744233800f179a164c67940138006180c2d081091a9a164c4f2400f8b9e17342e8846709fa2f02005c0030c0616842e785cd1aae340c6c7859309fa30aa004c5cd0212173c0048ca300160324646400b8c060ba2004c60305d20014000821f0186))) (q (q (ReplayFast.packedGroup 6 0x24401780f303be0b0c00d825105b20db4009828d0b5a0b0407f83d7093d002e00b804900ca003c001800b006d007600e8b5f013a0194004805d08da005a00ec049005200e400e80c5005e026c06580a8807300a404e82f5007201340298acf0091014e024896b017500a601480f5009b0024061805d1ba100a6001800b025a012418882f51fa6012200ec01d0091006600b80530052006201bc4a9009900a6001800b00ca00a40244019805e027400182f500a6019400c80a101be077c069401980ca00dc27482f500a6024420a801880a7005c01c8053014a0272029c0af025a0b4c024c003004d00e6057812c8053024408d800f016100760178003003a03840728098803b0bd400cc1972276022c4e140118006009c04881090661000e0028011000603d412e80f68007000c0964011800600bc004805d0032004401b807508ea0d9c1c58065010e418a008c0090032017423a837b06ce007409b83c9002206f403281eb006e01c4018906303ae0a9c051401d800600bc07982f5012204340244019801201748d14003806e007400c80f900121cb42b28609096203fc099813100060f5480a8065145e07ba00ec02f003a014c079802900c900760088019001222d400e88cb02290076004803903da07f4284801c8073004400488b50032383c08a40198072004400488cd0722019400c802f007704840794039801200bc159803901b21cb40e78608807300dc01c802f15fa019400c80e701e6077c01d80b118be023a01dc037003242ec0964039801200bc57e8065003203cc0ef811e803311f404e4011802211f404e801915fa004200cc02f000a0044055803700ca00242ee856f0c120e0406c812c8023001401b80ab0022002407f84b102660f541b440118202118c0554009802e002407d80670122045c07440098032023409680190112006401d800900220bd45b18ba1087e03c200cc03b000a006401b8039019242ec067403980ae0066029812c802300ec07c847d00ce00440298039003203240568ced03be2bf40324019807202cc00c4039805e035c033801100a600bc06e803b01f211f404d90bb006d006601780f900ce00644dd80d505ea05bc83f846f02562c1403f803900c90066033801100a60122008c02f059a004407c8067092a081c655807e8023019c00c8011092a081c0858e4c803300ec07c847d016a00bc079802f007603e423e8067059a00641038e1f0225019e002803a808f0c44180403b807603e401b8027108203da01dc09f005e019c06a80470192002c01d80ac808f019c01780d5006a0194023801a80cf00bc03380f28167044417a409f805e037c56e8067817e011e013802f008e03ac03380ad01aa00ec06480ad006a0292033c017008e03ac04f85571d1a019c1b587bd00c9019e03380b6813f011c05e809f006a01940fd82f4813f027c67680b2817b0d9c0eb85a900ca021e0ef809c808f047404380e306ce027401780bd01e6011c04840e3810e00d4032836b023a00bc17a82cd01c600d40328e1f05be11e438b80ee81c703b404c877b032e466205ec02f1376038c05e91c71d0601940eb85a8810f047401780c9010e048c06a411d801604b4017803b01e503ae2ff8b05015d011e08b804681d3081c70f405796c60bd2029c08d018d000e001800b000a00bc0058057054e002c167808d01d2014c66f40e98016023412c80e902aa0d0a02bc057001611f407c4057806e1cb4092400b80ae00bc079808d01d600dc00580c11daa0bd2075c0e101cb023c06580a081830aec2d38124814b2f54032400b81c2002c05240bf80de0bd2057c0f700ca027c8df8016813f0274046c037011a0c2c03b85ff013e020c004802701f20b8416e80e6811b027c00485ff010601dc05780f9006e15940468065004e114c22a85ad01ee0a9418989cd1d9e1ce40ff80f3039207847e140af811a019418482bb0e5a00dc27485ae813f01dc02b80f90082023403280370aca027c37680e4813f00dc17780e6811b17fc3df404d860202c2002c04d005e001407b83d901e501d6094809a8093047416d4017805e03ca002c0050185004601782cc800b00bc0028011007a0b32002c1b309be02340d98009152200440c480171b4a0d0c05f82f9044e03ac7e48435092e05041e6800520f9005e0d99029009a0bd4812800915220124570813f015e004424b8ae100ea0c6c00b80c1086a41f41e6407595c23fb4821809f04fe26541154049809a0bd4017800900220124147807500ca04a40ef811119da02b2057c1b3009a40940c48009152224ac19b83ed015e01d4570404d809a40320a0c615032a188431a8549006d023654881b30e7a0acc1a390550282023439a8fcc82832a44004873d056641540a0807f013e03047f681890d0905060c4864a8023030c2448fc90efa00bc00882f4827b07b4051411f8652047a09cc02f001e1ec209bc05d08e504d629e802482670174021400382a2000a098c153000504ae2fe8002812707d40494021805e0082000c363000104a601b80dd2176035a092d0232005048e04582f48243077c08fc2d9023b0afc15e80b08237056408682f481df03b40ef80ee81b312c460080d88213065c17a40478336011a014c1090051004608480108227042408940af821202ba024c109009100660848018822b) (ReplayFast.packedGroup 6 0xbc00087b1001a032c3e34001805e002c000801b02222ea400580010036044402980171082002c5d3400192be0004189800c8003030c00089c31d9e00a2000c01d000226ec04d800d003e0054012401f9386362c82c88c300c62e3200ec00b12be006c00e89bb1a9600340cf85df0c1a12cc03b908112dd007604480c2803700bc00d89c1003a1d4c80189c2803b0074006401b803e006c1ec8a4b16c60b6c06089ee803f0f64526401b87b2005e519800b8186015c005400980ca01d4004813a802b00542b78a4a802b00542b7802f138100560068313065e15d48af805b130a0af41ec8313066205c41448b4700d1002e23985bd00bd00263998008800f089c0044005844a0022000c05d00020014024400180020174002c085018500060618001000e005c002855701060aac2b94005804e022c05c80170002001c02b80050a26161400583c3076600e40178019137600545538093009500565b180470075002e004805708f2017428985310a6a1714279821f07ea0f3402183670072453400c4007800e018a000c0010016001c03f400b8012009c02b804101160054002847900ba064404885850016135c00f801b170e14cc1e183c7042e083c0ec8030803700bc4cb8095071201cc1e684130a4e0f5411581d700b2008c01081cd0fe2006c0224021805e0082011c02f05b200864e080131166270a00fc4b300e100560048007005e0174279806d07660462003c0090116001402e85c100d640ac4c9835b0a6e087c0b240018012022c002805d000e170c035902b0002264a003c007005a007c015802708f2064446e807100420052003c027011611e40c880070b8a13cc06383f50172005402180218966135a00ac02f003226ec553809716c600da003c027025e005402b847900ba0644003802300e600841b383c31c5e01442988537013a031c03e844b005e00cc2348061010e23a418088c08043001c0398020801700bc0058018807300bc01e4021804604bc017808b018e0fd40b5803f00a9001e0138007005e04bc00a805700ba05f40b58099011e00842cf80c700720f34561829f045600fe0eb8059005e049c03c899a807300bc03683a08043157c00ac009004e017427680c300f6022c00a8601007e00840be808e8043002411a8035004204f43ab8107006100ce026803313be0cc401c405981021ec201bc3310075006e89d8052801726ec005803b03d200da005c9bb00360164005893e80b344ec0f488248037298c89d88de8033019402b8ba08013003400c80250186006c01a808d00122f848938a448013006c0048057006a016451991271751016600d8035013e016440a409f813e449c44287c6813f00bc00d85dd006a270c17381ae8037028400680a5005e023404f80a71376006c1ec40a791e20296017895f013e023452280a3910a28ca050c7c7101e04e4006409f8012015c061405991e2293201ec09f087e028401e87b100b207e2050c43f133602844428a2481430164006409f93862934027800c811b002403280c2802f023400b403f820a040c01f4005800a2a3204ec005047d01ae00280a6800701ac0014015802a000a04dc00504ad02660028706812f00140664091800a3e6a019c0050065023e0028b70811b0014496408b800a43c2044c8930005021e002866c810b153c001407b8e1e000a03acfdf0005019e00286f680cb123c001405f9f96000a02ec5e30005015e246800280a7001456e404d800a0c82024c005037500f600287dc807700143f04039800a1e7201bc005141100a60428002804f18f400140218006178c10d8221072a43fc42c802107860ecc35d4021800a141200ec31312bd005e0028d04802700144ab83ea8023431c4af400d804e001600182f9000600348068479000a1c54009800500760044006832b004a1e3c36e8117002e203c29e81b500bd005e001800d000a00dc008878f022e3f8c2dd809719521e841068c690fd9001600b87fb002e004444580170022001400e8ba1002600ec006810d033239c47248fb50a1e161c2c68e728023005c00881b3001a00845d08a4503d22032010c003004200448068479221612cc03b4013802e00745d4801d102a000c0068111002500860018fd7215a00740068025004200a43e38b6313dd00a60f487d7072e2052010c5d5002e2ea45198a9f06320eaa008c037068e0a9c001802900ee409401e802102be0cac6418a5b040a00446ef8ebb1d46036c4b98c2d0d8d00a61a0834704f6410a010c00306820d1c13d8037007a0104821401d800642b401a91c308fa008400e8017001a1e843fd8025231a203a010c7ed003b0084001400d800600bc3d88021000600bc006899b006e00f44dd843f138500360018017201a00a400e91c3156e003401789c1137a230c4e1800302c645bc012400d801a018a00ec01d006e0b241c38038807745bc001403980063f8c2dd86ea803b470c01789c300720074017884f000642b401787b1021e04d47384039805e005c4d440378006005c8068029800a124a00ec2f90005006e03d89ba803342b4001401780060344806401390d24032008c4b31019002e06588de80133e74001c02f0006009c00480f301f2032c07b4009806a00bc0058009015e019401d809c801301240088315062e002c032801d0032002407e80e7013a)) (q (ReplayFast.packedGroup 3 0xc000807b004e11e400287150015001e003802f001a000c4428008800f0004005800d001e23c4003400f8186006c03d8bda8017006c0504009801e1f1a000c025005e0002002c00b1741000600080050019000600080078036291a000c0030002177400a80c300161f140518609174200643bc40018a26030c008800106ce0022000c0010ef6001c2aa81da8023289c1b58009800601bc3e34005802a4642001c0c3000600343d889bb033e0042001c00100f601940428b5f0012000c38b85bf09b6019c21c8597027614e40028ae10026277c461401b806a000600d8001001a00bc3d887d1062620bc83d804e8037) (ReplayFast.packedGroup 0 0x14017800d00060004289804f002d001600380c3005e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29296 : (runProg 6 (evenMask 217) (s29296,get4 s29296 0) p29296).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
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
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4013 := (m.poolC true [11, 42] [2] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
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
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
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
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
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
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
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
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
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
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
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
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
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
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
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
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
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
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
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
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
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
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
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
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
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
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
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
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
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
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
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
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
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
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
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
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h40 h43 h46 h54 h58 h61 h63 h64 h74 h76 h77 h84 h85 h91 h94 h104 h107 h110 h116 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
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
  have u13 := (R u77 Z599 77)
  have u20 := (R u84 Z970 84)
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
  have u191 := (R Z3882 u208 208)
  have u69 := (R u77 (R u71 (R u65 Z231 65) 71) 77)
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
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s29296 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4862 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z910,(R Z5432 u91 91),Z910,Z910⟩,⟨(R u40 Z1928 40),Z5821,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u126 Z3197 126),(R (R Z6899 u74 74) u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z265,Z4989,Z265,Z265⟩,⟨(R u71 Z1174 71),Z5514,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2261,(R Z6096 u116 116),Z2261,Z2261⟩,⟨Z3550,(R (R Z7156 u74 74) u116 116),Z3550,Z3550⟩⟩,⟨⟨(R u65 Z428 65),(R Z5251 u36 36),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R (R Z1470 u13 13) u30 30) u61 61) u157 157),Z5632,(R (R (R (R Z1470 u13 13) u30 30) u61 61) u157 157),(R (R (R (R Z1470 u13 13) u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z6380,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨Z4274,(R Z7603 u116 116),Z4274,Z4274⟩⟩,⟨⟨(R u71 Z739 71),Z5346,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1744,(R Z5728 u117 117),Z1744,Z1744⟩,⟨(R (R Z2873 u117 117) u127 127),Z6580,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,(R Z4734 u76 76)⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4884 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1007 84),(R (R Z5451 u36 36) u91 91),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u40 (R u7 Z1987 7) 40),(R Z5853 u117 117),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨Z3353,(R Z6975 u85 85),Z3353,Z3353⟩⟩,⟨⟨(R Z297 u69 69),(R (R (R Z5025 u43 43) u107 107) u117 117),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u84 Z1213 84),Z5548,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R (R (R Z2318 u13 13) u46 46) u61 61) u173 173),(R Z6136 u74 74),(R (R (R (R Z2318 u13 13) u46 46) u61 61) u173 173),(R (R (R (R Z2318 u13 13) u46 46) u61 61) u173 173)⟩,⟨Z3665,(R Z7253 u28 28),Z3665,Z3665⟩⟩,⟨⟨Z514,Z5274,Z514,Z514⟩,⟨(R (R Z1601 u91 91) u127 127),(R (R (R Z5663 u36 36) u43 43) u107 107),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R Z2635 u179 179),Z6428,(R Z2635 u179 179),(R Z2635 u179 179)⟩,⟨(R Z4407 u117 117),(R Z7693 u28 28),(R Z4407 u117 117),(R Z4407 u117 117)⟩⟩,⟨⟨Z778,Z5367,Z778,Z778⟩,⟨Z1763,(R (R Z5754 u43 43) u107 107),Z1763,Z1763⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),(R Z6666 u116 116),(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩,(R (R (R Z4775 u43 43) u76 76) u107 107)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4933 u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1076,(R Z5471 u91 91),Z1076,Z1076⟩,⟨(R u40 (R Z2052 u36 36) 40),Z5972,(R u40 (R Z2052 u36 36) 40),(R u40 (R Z2052 u36 36) 40)⟩,⟨Z3412,(R Z7007 u116 116),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z322 71),Z5198,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1244 57),Z5579,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2448 u107 107) u127 127),Z6192,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3795,(R Z7472 u116 116),Z3795,Z3795⟩⟩,⟨⟨Z561,Z5296,Z561,Z561⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5682 u36 36),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2671,(R (R Z6488 u85 85) u116 116),Z2671,Z2671⟩,⟨(R (R Z4554 u43 43) u107 107),(R Z7751 u28 28),(R (R Z4554 u43 43) u107 107),(R (R Z4554 u43 43) u107 107)⟩⟩,⟨⟨(R Z810 u76 76),(R (R (R Z5386 u43 43) u107 107) u117 117),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1817 u107 107),Z5777,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2958 121),(R Z6744 u74 74),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4800 u76 76) u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4954 u36 36) u91 91),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1128 u94 94),(R (R Z5490 u91 91) u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2136,(R Z6022 u116 116),Z2136,Z2136⟩,⟨Z3488,(R Z7103 u74 74),Z3488,Z3488⟩⟩,⟨⟨(R u7 Z342 7),(R Z5216 u91 91),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1316,Z5611,Z1316,Z1316⟩,⟨(R (R Z2505 u104 104) u128 128),Z6324,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨(R Z4027 u76 76),(R Z7537 u116 116),(R Z4027 u76 76),(R Z4027 u76 76)⟩⟩,⟨⟨Z663,(R Z5319 u91 91),Z663,Z663⟩,⟨(R u65 Z1703 65),(R (R Z5708 u43 43) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2825,Z6530,Z2825,Z2825⟩,⟨(R (R Z4610 u43 43) u107 107),(R Z7780 u116 116),(R (R Z4610 u43 43) u107 107),(R (R Z4610 u43 43) u107 107)⟩⟩,⟨⟨Z884,Z5409,Z884,Z884⟩,⟨Z1885,(R (R Z5799 u43 43) u107 107),Z1885,Z1885⟩,⟨(R u57 Z3033 57),Z6853,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4831 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4866 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z940 u20 20),(R Z5436 u91 91),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1956,(R Z5828 u117 117),Z1956,Z1956⟩,⟨(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),Z6906,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z270,Z5010,Z270,Z270⟩,⟨Z1184,Z5519,Z1184,Z1184⟩,⟨Z2279,(R Z6110 u74 74),Z2279,Z2279⟩,⟨Z3633,(R Z7192 u28 28),Z3633,Z3633⟩⟩,⟨⟨Z447,(R (R Z5259 u43 43) u107 107),Z447,Z447⟩,⟨(R (R Z1495 u85 85) u94 94),Z5641,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2605,(R Z6396 u116 116),Z2605,Z2605⟩,⟨Z4289,(R (R Z7643 u28 28) u85 85),Z4289,Z4289⟩⟩,⟨⟨(R u77 (R u71 Z746 71) 77),(R (R (R Z5354 u36 36) u43 43) u107 107),(R u77 (R u71 Z746 71) 77),(R u77 (R u71 Z746 71) 77)⟩,⟨Z1751,Z5735,Z1751,Z1751⟩,⟨(R (R Z2877 u117 117) u127 127),Z6598,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R (R Z4739 u36 36) u76 76)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4891 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5456 u91 91),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u7 Z1995 7),(R Z5858 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3372,(R Z6981 u85 85),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z304 7),Z5036,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1220 84),(R (R Z5553 u43 43) u107 107),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u77 Z2334 77),(R Z6148 u74 74),(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3692,Z7266,Z3692,Z3692⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R Z5280 u43 43) u107 107),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z5667 u36 36),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2656,(R Z6444 u116 116),Z2656,Z2656⟩,⟨(R (R Z4434 u43 43) u107 107),(R Z7728 u116 116),(R (R Z4434 u43 43) u107 107),(R (R Z4434 u43 43) u107 107)⟩⟩,⟨⟨Z783,(R (R Z5373 u43 43) u107 107),Z783,Z783⟩,⟨(R Z1788 u36 36),(R (R Z5758 u43 43) u107 107),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u57 Z2945 57),Z6708,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4781 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4939,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1088,(R (R (R Z5476 u43 43) u91 91) u107 107),Z1088,Z1088⟩,⟨(R u40 (R Z2056 u36 36) 40),Z5986,(R u40 (R Z2056 u36 36) 40),(R u40 (R Z2056 u36 36) 40)⟩,⟨Z3420,(R (R Z7072 u28 28) u74 74),Z3420,Z3420⟩⟩,⟨⟨(R u71 Z330 71),Z5202,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1268 121),(R Z5588 u36 36),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6212,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3823,(R (R Z7502 u28 28) u85 85),Z3823,Z3823⟩⟩,⟨⟨(R u77 Z629 77),Z5301,(R u77 Z629 77),(R u77 Z629 77)⟩,⟨Z1659,(R Z5690 u36 36),Z1659,Z1659⟩,⟨Z2735,Z6498,Z2735,Z2735⟩,⟨Z4563,(R Z7763 u28 28),Z4563,Z4563⟩⟩,⟨⟨(R u1 Z823 1),Z5391,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1859,(R Z5783 u117 117),Z1859,Z1859⟩,⟨(R u121 Z2963 121),(R Z6783 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4805 u76 76) u91 91)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4958 u91 91),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1137 7),(R (R Z5495 u91 91) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6032 u74 74),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3500,(R (R Z7112 u74 74) u85 85),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z362 71),Z5225,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1340 u74 74) u94 94),(R (R Z5617 u43 43) u107 107),(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨(R u57 Z2512 57),(R Z6344 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z4082,(R (R Z7568 u28 28) u85 85),Z4082,Z4082⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5325 u91 91),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1717,Z5712,Z1717,Z1717⟩,⟨Z2829,(R Z6538 u28 28),Z2829,Z2829⟩,⟨(R (R Z4615 u43 43) u107 107),(R Z7785 u116 116),(R (R Z4615 u43 43) u107 107),(R (R Z4615 u43 43) u107 107)⟩⟩,⟨⟨(R u84 Z891 84),(R (R Z5419 u36 36) u91 91),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1897,(R (R Z5804 u43 43) u107 107),Z1897,Z1897⟩,⟨Z3079,(R Z6886 u74 74),Z3079,Z3079⟩,(R (R Z4844 u36 36) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4871 u43 43) u76 76) u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z950 84),(R Z5441 u91 91),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z1971 u104 104) u110 110),Z5835,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨Z3318,(R Z6947 u85 85),Z3318,Z3318⟩⟩,⟨⟨Z289,Z5016,Z289,Z289⟩,⟨Z1202,(R Z5525 u36 36),Z1202,Z1202⟩,⟨(R Z2289 u107 107),(R Z6118 u74 74),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3642,Z7204,Z3642,Z3642⟩⟩,⟨⟨Z456,Z5263,Z456,Z456⟩,⟨(R u63 Z1557 63),(R Z5647 u117 117),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R Z2612 u116 116),Z6406,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨(R Z4327 u91 91),(R Z7653 u85 85),(R Z4327 u91 91),(R Z4327 u91 91)⟩⟩,⟨⟨Z758,(R Z5358 u36 36),Z758,Z758⟩,⟨Z1755,Z5740,Z1755,Z1755⟩,⟨(R u40 Z2888 40),(R Z6622 u116 116),(R u40 Z2888 40),(R u40 Z2888 40)⟩,(R Z4745 u76 76)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z4899 u76 76) u117 117),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5462 u91 91),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u71 Z2018 71),Z5866,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3378,(R Z6993 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z310 7),(R Z5043 u117 117),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u84 Z1225 84),(R Z5562 u117 117),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2401,(R (R Z6164 u74 74) u116 116),Z2401,Z2401⟩,⟨Z3727,(R Z7413 u28 28),Z3727,Z3727⟩⟩,⟨⟨Z547,Z5285,Z547,Z547⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R Z5672 u36 36) u43 43) u107 107),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2660 u116 116),(R Z6452 u85 85),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨(R (R (R Z4478 u36 36) u43 43) u107 107),(R Z7734 u28 28),(R (R (R Z4478 u36 36) u43 43) u107 107),(R (R (R Z4478 u36 36) u43 43) u107 107)⟩⟩,⟨⟨Z799,Z5377,Z799,Z799⟩,⟨Z1792,(R Z5764 u117 117),Z1792,Z1792⟩,⟨(R u121 Z2949 121),Z6717,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R (R Z4790 u43 43) u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4944,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5481 u91 91),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u57 Z2093 57),Z5996,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3427,(R (R Z7083 u74 74) u85 85),Z3427,Z3427⟩⟩,⟨⟨Z334,(R Z5208 u91 91),Z334,Z334⟩,⟨(R u121 Z1280 121),(R Z5592 u36 36),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2461,Z6296,Z2461,Z2461⟩,⟨Z3866,(R Z7509 u85 85),Z3866,Z3866⟩⟩,⟨⟨(R u77 Z641 77),(R Z5307 u117 117),(R u77 Z641 77),(R u77 Z641 77)⟩,⟨(R u1 Z1674 1),(R Z5695 u36 36),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z6508,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨Z4581,(R (R Z7768 u28 28) u116 116),Z4581,Z4581⟩⟩,⟨⟨(R u65 Z851 65),Z5397,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1869 u104 104) u116 116),(R (R Z5790 u43 43) u107 107),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6795,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4810 u76 76) u91 91)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4963 u91 91),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u7 Z1145 7),(R Z5501 u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2183 u110 110),Z6052,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3506,(R (R (R Z7135 u28 28) u74 74) u116 116),Z3506,Z3506⟩⟩,⟨⟨(R u71 Z368 71),(R Z5235 u36 36),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1365 u28 28) u155 155),(R (R (R Z5621 u43 43) u107 107) u117 117),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R u121 Z2542 121),(R Z6356 u85 85),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨(R (R Z4219 u43 43) u107 107),(R Z7590 u28 28),(R (R Z4219 u43 43) u107 107),(R (R Z4219 u43 43) u107 107)⟩⟩,⟨⟨(R u7 Z710 7),Z5333,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1734 u36 36),(R (R Z5717 u43 43) u107 107),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u63 Z2839 63),(R Z6548 u28 28),(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z4651,Z7795,Z4651,Z4651⟩⟩,⟨⟨Z899,(R Z5423 u91 91),Z899,Z899⟩,⟨Z1908,(R (R Z5809 u43 43) u107 107),Z1908,Z1908⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z6890 u74 74),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,(R Z4852 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4876 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z999 84),(R (R Z5447 u36 36) u91 91),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1977,Z5844,Z1977,Z1977⟩,⟨Z3326,(R Z6961 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z293,(R (R Z5021 u43 43) u107 107),Z293,Z293⟩,⟨(R Z1207 u20 20),Z5537,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z6128 u74 74),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3649,(R Z7227 u85 85),Z3649,Z3649⟩⟩,⟨⟨Z460,Z5270,Z460,Z460⟩,⟨(R u63 Z1566 63),(R (R (R Z5654 u36 36) u43 43) u107 107),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2621,Z6414,Z2621,Z2621⟩,⟨(R Z4374 u36 36),(R Z7661 u85 85),(R Z4374 u36 36),(R Z4374 u36 36)⟩⟩,⟨⟨Z771,Z5363,Z771,Z771⟩,⟨Z1759,Z5745,Z1759,Z1759⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),(R Z6648 u116 116),(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩,(R Z4768 u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4926,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1032,(R Z5467 u91 91),Z1032,Z1032⟩,⟨(R u71 Z2023 71),(R Z5960 u74 74),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3385,Z7001,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z317 7),(R Z5193 u91 91),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1232,Z5574,Z1232,Z1232⟩,⟨(R u63 Z2411 63),Z6180,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3756,(R Z7449 u28 28),Z3756,Z3756⟩⟩,⟨⟨Z553,Z5290,Z553,Z553⟩,⟨Z1638,(R (R (R (R Z5676 u36 36) u43 43) u107 107) u117 117),Z1638,Z1638⟩,⟨(R Z2664 u116 116),(R Z6468 u85 85),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z4526,(R Z7740 u28 28),Z4526,Z4526⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z5382 u43 43) u107 107),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1813 u107 107),Z5771,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u121 Z2954 121),Z6725,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4794 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4948 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1123 u85 85) u94 94),(R Z5485 u91 91),(R (R Z1123 u85 85) u94 94),(R (R Z1123 u85 85) u94 94)⟩,⟨(R u121 Z2117 121),Z6006,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3470,(R Z7092 u74 74),Z3470,Z3470⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R Z5212 u91 91),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5602,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2487,Z6308,Z2487,Z2487⟩,⟨(R (R Z4002 u36 36) u76 76),(R Z7527 u28 28),(R (R Z4002 u36 36) u76 76),(R (R Z4002 u36 36) u76 76)⟩⟩,⟨⟨(R u77 (R Z649 u69 69) 77),(R Z5314 u91 91),(R u77 (R Z649 u69 69) 77),(R u77 (R Z649 u69 69) 77)⟩,⟨(R u65 Z1695 65),(R Z5700 u36 36),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2815 126),Z6522,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R (R Z4595 u43 43) u107 107),Z7775,(R (R Z4595 u43 43) u107 107),(R (R Z4595 u43 43) u107 107)⟩⟩,⟨⟨Z869,Z5401,Z869,Z869⟩,⟨Z1876,(R (R Z5794 u43 43) u107 107),Z1876,Z1876⟩,⟨(R u57 Z3020 57),(R Z6823 u85 85),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4822 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4982 u43 43) u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1161 71),(R Z5509 u36 36),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2242,Z6060,Z2242,Z2242⟩,⟨Z3524,(R Z7141 u74 74),Z3524,Z3524⟩⟩,⟨⟨(R u1 Z396 1),Z5241,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u84 Z1438 84),Z5626,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2563,(R Z6364 u28 28),Z2563,Z2563⟩,⟨Z4245,(R (R Z7595 u28 28) u116 116),Z4245,Z4245⟩⟩,⟨⟨(R u7 Z723 7),Z5342,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1739,(R (R (R Z5721 u43 43) u107 107) u117 117),Z1739,Z1739⟩,⟨Z2848,(R (R Z6562 u28 28) u116 116),Z2848,Z2848⟩,⟨Z4666,Z7850,Z4666,Z4666⟩⟩,⟨⟨(R u84 Z904 84),(R (R Z5427 u91 91) u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1922 u69 69) u117 117),Z5817,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R Z3120 u128 128),(R Z6894 u74 74),(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R Z4857 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4863 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z915,(R Z5433 u91 91),Z915,Z915⟩,⟨Z1931,Z5823,Z1931,Z1931⟩,⟨(R u126 Z3204 126),(R Z6900 u74 74),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z267,(R (R (R Z4993 u36 36) u43 43) u107 107),Z267,Z267⟩,⟨(R u71 Z1175 71),Z5515,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2264 u36 36) u43 43),Z6100,(R (R Z2264 u36 36) u43 43),(R (R Z2264 u36 36) u43 43)⟩,⟨Z3551,(R Z7167 u74 74),Z3551,Z3551⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R Z5253 u36 36),(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨(R (R (R (R Z1471 u13 13) u30 30) u61 61) u157 157),Z5633,(R (R (R (R Z1471 u13 13) u30 30) u61 61) u157 157),(R (R (R (R Z1471 u13 13) u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6386,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨(R (R Z4278 u43 43) u107 107),(R (R Z7633 u28 28) u85 85),(R (R Z4278 u43 43) u107 107),(R (R Z4278 u43 43) u107 107)⟩⟩,⟨⟨(R u71 Z740 71),Z5350,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1746,Z5730,Z1746,Z1746⟩,⟨(R Z2874 u117 117),Z6588,(R Z2874 u117 117),(R Z2874 u117 117)⟩,(R Z4735 u76 76)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4885 u76 76) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1008 84),(R (R Z5452 u36 36) u91 91),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1990 7),Z5854,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3355,(R Z6976 u85 85),Z3355,Z3355⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z5026 u43 43) u107 107),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u84 Z1215 84),Z5549,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R (R (R Z2319 u13 13) u46 46) u61 61) u173 173),(R Z6138 u74 74),(R (R (R (R Z2319 u13 13) u46 46) u61 61) u173 173),(R (R (R (R Z2319 u13 13) u46 46) u61 61) u173 173)⟩,⟨Z3689,(R Z7254 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R Z515 u43 43),Z5275,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R Z1602 u91 91) u127 127),(R Z5664 u36 36),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2651,Z6438,Z2651,Z2651⟩,⟨(R Z4422 u36 36),(R (R Z7695 u28 28) u116 116),(R Z4422 u36 36),(R Z4422 u36 36)⟩⟩,⟨⟨Z779,Z5368,Z779,Z779⟩,⟨Z1764,(R (R Z5755 u43 43) u107 107),Z1764,Z1764⟩,⟨(R u57 Z2939 57),(R Z6668 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4778 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4935,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1077,(R (R (R Z5473 u43 43) u91 91) u107 107),Z1077,Z1077⟩,⟨(R u40 (R Z2053 u36 36) 40),Z5974,(R u40 (R Z2053 u36 36) 40),(R u40 (R Z2053 u36 36) 40)⟩,⟨Z3413,(R Z7038 u74 74),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z5199 u43 43) u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1245 57),(R Z5581 u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2449 u107 107),(R Z6196 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3799,(R Z7488 u116 116),Z3799,Z3799⟩⟩,⟨⟨Z564,Z5298,Z564,Z564⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5684 u36 36),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2677,(R Z6492 u85 85),Z2677,Z2677⟩,⟨Z4558,(R (R Z7752 u28 28) u116 116),Z4558,Z4558⟩⟩,⟨⟨Z811,(R (R Z5387 u43 43) u107 107),Z811,Z811⟩,⟨Z1846,(R Z5779 u117 117),Z1846,Z1846⟩,⟨(R u121 Z2960 121),Z6749,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4802 u76 76) u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4955 u91 91),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1129,(R Z5491 u91 91),Z1129,Z1129⟩,⟨Z2140,(R Z6024 u116 116),Z2140,Z2140⟩,⟨Z3489,(R Z7104 u74 74),Z3489,Z3489⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R (R Z5218 u91 91) u117 117),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R Z1336 u94 94),Z5612,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),Z6328,(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,⟨(R Z4030 u76 76),Z7538,(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩,⟨⟨(R (R (R (R Z675 u13 13) u30 30) u46 46) u142 142),(R Z5320 u91 91),(R (R (R (R Z675 u13 13) u30 30) u46 46) u142 142),(R (R (R (R Z675 u13 13) u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1704 65),Z5709,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2826,Z6532,Z2826,Z2826⟩,⟨(R (R Z4611 u43 43) u107 107),Z7781,(R (R Z4611 u43 43) u107 107),(R (R Z4611 u43 43) u107 107)⟩⟩,⟨⟨(R Z885 u20 20),(R Z5413 u117 117),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1888,(R (R Z5800 u43 43) u107 107),Z1888,Z1888⟩,⟨(R u121 Z3046 121),Z6857,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4833 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4868 u43 43) u76 76) u107 107),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z942 u20 20),(R Z5437 u91 91),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1957,Z5829,Z1957,Z1957⟩,⟨(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),Z6909,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z272,(R (R Z5012 u43 43) u107 107),Z272,Z272⟩,⟨Z1191,(R Z5521 u36 36),Z1191,Z1191⟩,⟨Z2280,(R Z6112 u74 74),Z2280,Z2280⟩,⟨Z3635,Z7198,Z3635,Z3635⟩⟩,⟨⟨Z450,Z5260,Z450,Z450⟩,⟨Z1553,(R Z5643 u117 117),Z1553,Z1553⟩,⟨(R Z2607 u116 116),Z6398,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z4290,(R (R Z7648 u28 28) u85 85),Z4290,Z4290⟩⟩,⟨⟨(R u71 Z748 71),(R Z5355 u36 36),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1752,Z5736,Z1752,Z1752⟩,⟨Z2878,Z6600,Z2878,Z2878⟩,(R Z4740 u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4892 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5458 u91 91),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u7 Z1996 7),Z5860,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3373,Z6983,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z306 7),Z5037,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1221 84),(R (R Z5556 u43 43) u107 107),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u77 Z2336 77),(R Z6156 u74 74),(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3694,Z7291,Z3694,Z3694⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R (R Z5281 u43 43) u107 107) u117 117),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1606,(R (R Z5668 u36 36) u117 117),Z1606,Z1606⟩,⟨Z2657,Z6446,Z2657,Z2657⟩,⟨(R Z4453 u117 117),Z7729,(R Z4453 u117 117),(R Z4453 u117 117)⟩⟩,⟨⟨Z788,Z5374,Z788,Z788⟩,⟨(R (R Z1789 u36 36) u43 43),(R (R Z5759 u43 43) u107 107),(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,⟨(R u57 Z2946 57),(R Z6710 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4782 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4941,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R (R Z5477 u43 43) u91 91) u107 107) u117 117),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z2083,Z5988,Z2083,Z2083⟩,⟨Z3422,(R Z7073 u74 74),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z331 71),Z5203,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1270 121),(R (R (R Z5589 u36 36) u43 43) u107 107),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6224,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3824,(R Z7503 u85 85),Z3824,Z3824⟩⟩,⟨⟨(R u77 Z631 77),(R Z5303 u117 117),(R u77 Z631 77),(R u77 Z631 77)⟩,⟨(R u1 Z1663 1),(R Z5691 u36 36),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z6500,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨Z4565,(R (R Z7764 u28 28) u116 116),Z4565,Z4565⟩⟩,⟨⟨(R u65 Z840 65),Z5392,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5784 u117 117),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u121 Z2964 121),Z6789,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4806 u76 76) u91 91)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4959 u91 91),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u7 Z1139 7),(R Z5496 u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6036,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3501,(R (R Z7128 u28 28) u74 74),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z5226 u43 43) u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1358,(R (R Z5618 u43 43) u107 107),Z1358,Z1358⟩,⟨(R u57 Z2518 57),Z6348,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z4094,(R Z7578 u28 28),Z4094,Z4094⟩⟩,⟨⟨(R u77 Z680 77),Z5327,(R u77 Z680 77),(R u77 Z680 77)⟩,⟨Z1729,(R Z5713 u117 117),Z1729,Z1729⟩,⟨(R u63 Z2830 63),(R Z6542 u28 28),(R u63 Z2830 63),(R u63 Z2830 63)⟩,⟨Z4622,(R Z7792 u116 116),Z4622,Z4622⟩⟩,⟨⟨(R u84 Z892 84),(R Z5420 u91 91),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1898,(R (R Z5805 u43 43) u107 107),Z1898,Z1898⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z6887 u74 74),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,(R (R Z4847 u36 36) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R (R Z4872 u43 43) u76 76) u107 107) u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z969 u91 91),(R (R Z5443 u36 36) u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R (R Z1972 u104 104) u110 110),Z5838,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨Z3319,Z6950,Z3319,Z3319⟩⟩,⟨⟨Z290,(R Z5017 u117 117),Z290,Z290⟩,⟨(R Z1203 u20 20),(R Z5529 u36 36),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z6120 u74 74),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3644,Z7207,Z3644,Z3644⟩⟩,⟨⟨Z457,(R Z5264 u117 117),Z457,Z457⟩,⟨(R u63 Z1560 63),(R Z5648 u117 117),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2613,Z6408,Z2613,Z2613⟩,⟨(R (R (R Z4334 u43 43) u91 91) u107 107),(R Z7656 u85 85),(R (R (R Z4334 u43 43) u91 91) u107 107),(R (R (R Z4334 u43 43) u91 91) u107 107)⟩⟩,⟨⟨Z764,(R (R Z5359 u36 36) u117 117),Z764,Z764⟩,⟨Z1756,Z5741,Z1756,Z1756⟩,⟨(R u40 Z2897 40),Z6632,(R u40 Z2897 40),(R u40 Z2897 40)⟩,(R Z4746 u76 76)⟩⟩,⟨⟨⟨Z35,(R Z4901 u76 76),Z35,Z35⟩,⟨Z1025,(R (R (R Z5464 u43 43) u91 91) u107 107),Z1025,Z1025⟩,⟨(R u71 Z2019 71),(R Z5869 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3380,(R Z6995 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z314 7),Z5045,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z1226 84),Z5566,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u63 Z2404 63),(R Z6168 u74 74),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3729,(R Z7421 u116 116),Z3729,Z3729⟩⟩,⟨⟨Z548,Z5287,Z548,Z548⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z5673 u36 36) u43 43) u107 107),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R Z2661 u116 116),(R (R Z6456 u28 28) u85 85),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨(R Z4491 u36 36),(R Z7735 u28 28),(R Z4491 u36 36),(R Z4491 u36 36)⟩⟩,⟨⟨Z800,(R Z5378 u117 117),Z800,Z800⟩,⟨Z1794,Z5765,Z1794,Z1794⟩,⟨(R u121 Z2950 121),(R Z6719 u85 85),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4791 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4945,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1114,(R Z5482 u91 91),Z1114,Z1114⟩,⟨(R u57 Z2100 57),Z5998,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3428,(R Z7084 u74 74),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z335 7),(R Z5209 u91 91),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1282 u91 91),Z5598,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u40 Z2463 40),Z6298,(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3868,(R (R Z7510 u85 85) u116 116),Z3868,Z3868⟩⟩,⟨⟨(R u77 Z644 77),(R Z5308 u117 117),(R u77 Z644 77),(R u77 Z644 77)⟩,⟨(R u65 Z1689 65),(R Z5696 u36 36),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2809 126),Z6510,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z4582,Z7769,Z4582,Z4582⟩⟩,⟨⟨(R u65 Z853 65),Z5398,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1870 u104 104) u116 116),(R (R Z5791 u43 43) u107 107),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6808 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R (R Z4811 u76 76) u91 91)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4964 u91 91),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u7 Z1146 7),(R (R Z5503 u91 91) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2185 u74 74) u110 110),(R Z6054 u85 85),(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨Z3517,(R (R Z7136 u28 28) u74 74),Z3517,Z3517⟩⟩,⟨⟨(R Z386 u104 104),Z5237,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u84 Z1431 84),(R (R Z5622 u43 43) u107 107),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u121 Z2547 121),Z6358,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z4233,(R Z7591 u28 28),Z4233,Z4233⟩⟩,⟨⟨(R u7 Z713 7),(R Z5336 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1735 u36 36),(R (R Z5718 u43 43) u107 107),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u63 Z2840 63),(R Z6554 u28 28),(R u63 Z2840 63),(R u63 Z2840 63)⟩,⟨Z4654,(R Z7796 u116 116),Z4654,Z4654⟩⟩,⟨⟨(R u84 Z901 84),(R Z5424 u91 91),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1919 u69 69),(R (R (R Z5811 u43 43) u107 107) u117 117),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z3107,(R (R Z6891 u28 28) u74 74),Z3107,Z3107⟩,(R Z4853 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4877 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1001 84),(R (R Z5448 u36 36) u91 91),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u40 (R u7 Z1981 7) 40),Z5845,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨Z3328,(R (R Z6972 u28 28) u85 85),Z3328,Z3328⟩⟩,⟨⟨(R Z294 u69 69),(R (R Z5022 u43 43) u107 107),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1208 u20 20),(R Z5538 u117 117),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R Z2294 u76 76),(R (R Z6130 u28 28) u74 74),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3651,(R Z7238 u28 28),Z3651,Z3651⟩⟩,⟨⟨Z461,Z5271,Z461,Z461⟩,⟨Z1581,(R Z5656 u36 36),Z1581,Z1581⟩,⟨Z2623,Z6416,Z2623,Z2623⟩,⟨(R (R Z4386 u43 43) u107 107),(R Z7675 u85 85),(R (R Z4386 u43 43) u107 107),(R (R Z4386 u43 43) u107 107)⟩⟩,⟨⟨Z774,(R (R Z5364 u43 43) u107 107),Z774,Z774⟩,⟨Z1760,(R Z5748 u117 117),Z1760,Z1760⟩,⟨(R (R Z2926 u116 116) u128 128),Z6650,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,(R (R Z4769 u76 76) u91 91)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4927,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1044,(R Z5468 u91 91),Z1044,Z1044⟩,⟨(R Z2024 u104 104),Z5962,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3386,Z7002,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z319 71),Z5195,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1235,Z5575,Z1235,Z1235⟩,⟨(R u63 Z2415 63),Z6184,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3757,(R Z7450 u28 28),Z3757,Z3757⟩⟩,⟨⟨Z555,Z5292,Z555,Z555⟩,⟨Z1640,(R (R (R Z5677 u36 36) u43 43) u107 107),Z1640,Z1640⟩,⟨Z2665,(R Z6472 u85 85),Z2665,Z2665⟩,⟨Z4531,(R Z7742 u28 28),Z4531,Z4531⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z5383 u43 43) u107 107),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1814,Z5772,Z1814,Z1814⟩,⟨(R u121 Z2955 121),(R Z6731 u74 74),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4795 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4949,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1124 u85 85) u94 94),(R Z5486 u91 91),(R (R Z1124 u85 85) u94 94),(R (R Z1124 u85 85) u94 94)⟩,⟨(R u121 Z2119 121),Z6008,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3471,(R (R Z7093 u74 74) u116 116),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5213 u43 43) u91 91) u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5606,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),(R Z6310 u28 28),(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨(R Z4010 u76 76),(R (R Z7529 u28 28) u116 116),(R Z4010 u76 76),(R Z4010 u76 76)⟩⟩,⟨⟨(R u77 (R Z650 u69 69) 77),(R Z5316 u91 91),(R u77 (R Z650 u69 69) 77),(R u77 (R Z650 u69 69) 77)⟩,⟨(R u65 Z1698 65),(R (R Z5702 u36 36) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2816 126),Z6524,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R (R Z4598 u43 43) u107 107),Z7776,(R (R Z4598 u43 43) u107 107),(R (R Z4598 u43 43) u107 107)⟩⟩,⟨⟨Z873,Z5403,Z873,Z873⟩,⟨Z1877,(R (R Z5796 u43 43) u107 107),Z1877,Z1877⟩,⟨(R u57 Z3022 57),(R Z6839 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4824 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4984,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1163 71),Z5511,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2254,(R Z6064 u28 28),Z2254,Z2254⟩,⟨Z3545,(R (R Z7143 u74 74) u116 116),Z3545,Z3545⟩⟩,⟨⟨(R u1 Z402 1),(R Z5243 u117 117),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1443 u76 76) u91 91),Z5627,(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨Z2564,Z6368,Z2564,Z2564⟩,⟨(R Z4253 u91 91),(R Z7596 u28 28),(R Z4253 u91 91),(R Z4253 u91 91)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5343 u43 43) u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1740,(R (R Z5722 u43 43) u107 107),Z1740,Z1740⟩,⟨Z2857,(R Z6566 u28 28),Z2857,Z2857⟩,⟨(R Z4679 u117 117),(R Z7851 u116 116),(R Z4679 u117 117),(R Z4679 u117 117)⟩⟩,⟨⟨(R u84 Z905 84),(R Z5428 u91 91),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R Z1923 u69 69) u117 117),Z5818,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z6895 u74 74),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩,(R (R (R Z4859 u43 43) u76 76) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4864 u76 76) u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z917,(R (R (R Z5434 u43 43) u91 91) u107 107),Z917,Z917⟩,⟨(R u40 Z1937 40),(R Z5824 u117 117),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z6903,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨Z268,Z5006,Z268,Z268⟩,⟨(R Z1177 u85 85),Z5516,(R Z1177 u85 85),(R Z1177 u85 85)⟩,⟨(R (R Z2267 u36 36) u43 43),(R Z6102 u74 74),(R (R Z2267 u36 36) u43 43),(R (R Z2267 u36 36) u43 43)⟩,⟨Z3613,(R Z7171 u74 74),Z3613,Z3613⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R Z5255 u36 36),(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨(R (R (R (R Z1472 u13 13) u30 30) u61 61) u157 157),Z5635,(R (R (R (R Z1472 u13 13) u30 30) u61 61) u157 157),(R (R (R (R Z1472 u13 13) u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z6392,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨(R (R Z4279 u43 43) u107 107),(R Z7634 u85 85),(R (R Z4279 u43 43) u107 107),(R (R Z4279 u43 43) u107 107)⟩⟩,⟨⟨(R u77 (R u71 Z742 71) 77),(R Z5352 u36 36),(R u77 (R u71 Z742 71) 77),(R u77 (R u71 Z742 71) 77)⟩,⟨Z1749,Z5732,Z1749,Z1749⟩,⟨(R (R Z2875 u117 117) u127 127),Z6592,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,(R (R Z4736 u76 76) u91 91)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4886 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1010 84),(R Z5454 u91 91),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u7 Z1992 7),Z5855,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3357,(R Z6979 u85 85),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z5027 u43 43) u107 107),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1217,(R (R Z5551 u43 43) u107 107),Z1217,Z1217⟩,⟨(R (R (R (R Z2320 u13 13) u46 46) u61 61) u173 173),(R Z6142 u74 74),(R (R (R (R Z2320 u13 13) u46 46) u61 61) u173 173),(R (R (R (R Z2320 u13 13) u46 46) u61 61) u173 173)⟩,⟨Z3690,(R (R Z7255 u28 28) u116 116),Z3690,Z3690⟩⟩,⟨⟨(R Z518 u43 43),(R (R Z5277 u43 43) u107 107),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R Z1603 u127 127),(R Z5665 u36 36),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2652,Z6440,Z2652,Z2652⟩,⟨(R Z4423 u36 36),(R Z7696 u28 28),(R Z4423 u36 36),(R Z4423 u36 36)⟩⟩,⟨⟨Z780,(R Z5369 u117 117),Z780,Z780⟩,⟨Z1765,(R (R Z5756 u43 43) u107 107),Z1765,Z1765⟩,⟨(R u57 Z2940 57),Z6672,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4779 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4937 u91 91),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1079,(R (R (R Z5474 u43 43) u91 91) u107 107),Z1079,Z1079⟩,⟨(R u40 Z2054 40),Z5980,(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨Z3415,(R (R Z7043 u28 28) u74 74),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z328 71),Z5200,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1248 57),(R Z5582 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6200,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3800,(R Z7491 u28 28),Z3800,Z3800⟩⟩,⟨⟨(R u77 Z626 77),(R Z5299 u117 117),(R u77 Z626 77),(R u77 Z626 77)⟩,⟨(R Z1657 u128 128),(R Z5685 u36 36),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R (R Z2689 u20 20) u36 36),(R Z6494 u28 28),(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,⟨Z4561,(R Z7753 u28 28),Z4561,Z4561⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5388 u43 43) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1848,Z5780,Z1848,Z1848⟩,⟨(R u121 Z2961 121),(R Z6754 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4803 u76 76) u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4956 u91 91),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5492 u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2145,Z6028,Z2145,Z2145⟩,⟨Z3491,(R (R Z7105 u74 74) u116 116),Z3491,Z3491⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R Z5220 u91 91),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R (R Z1337 u74 74) u94 94),(R Z5613 u117 117),(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨Z2507,Z6340,Z2507,Z2507⟩,⟨(R Z4042 u76 76),Z7543,(R Z4042 u76 76),(R Z4042 u76 76)⟩⟩,⟨⟨(R (R (R (R Z676 u13 13) u30 30) u46 46) u142 142),(R Z5321 u91 91),(R (R (R (R Z676 u13 13) u30 30) u46 46) u142 142),(R (R (R (R Z676 u13 13) u30 30) u46 46) u142 142)⟩,⟨Z1706,Z5710,Z1706,Z1706⟩,⟨(R u63 Z2827 63),(R Z6534 u28 28),(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨(R (R Z4613 u43 43) u107 107),Z7783,(R (R Z4613 u43 43) u107 107),(R (R Z4613 u43 43) u107 107)⟩⟩,⟨⟨(R Z887 u20 20),Z5415,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1893,(R (R Z5802 u43 43) u107 107),Z1893,Z1893⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),Z6882,(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩,(R (R Z4838 u36 36) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z4869 u43 43) u76 76) u107 107),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z943,(R Z5438 u91 91),Z943,Z943⟩,⟨Z1960,(R Z5832 u117 117),Z1960,Z1960⟩,⟨(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),Z6911,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z284,Z5013,Z284,Z284⟩,⟨Z1196,(R Z5522 u36 36),Z1196,Z1196⟩,⟨Z2282,(R Z6114 u74 74),Z2282,Z2282⟩,⟨Z3637,Z7199,Z3637,Z3637⟩⟩,⟨⟨Z452,Z5261,Z452,Z452⟩,⟨Z1554,Z5644,Z1554,Z1554⟩,⟨(R Z2608 u116 116),Z6400,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨(R (R Z4322 u36 36) u91 91),(R (R (R Z7650 u28 28) u85 85) u116 116),(R (R Z4322 u36 36) u91 91),(R (R Z4322 u36 36) u91 91)⟩⟩,⟨⟨(R u71 Z749 71),(R Z5356 u36 36),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1753,Z5738,Z1753,Z1753⟩,⟨(R u40 Z2884 40),Z6608,(R u40 Z2884 40),(R u40 Z2884 40)⟩,(R Z4741 u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4895 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5459 u91 91),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u7 Z1997 7),(R Z5863 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3375,(R Z6990 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z308 7),Z5040,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1223,(R (R Z5557 u43 43) u107 107),Z1223,Z1223⟩,⟨(R u77 Z2339 77),(R Z6160 u74 74),(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3696,(R Z7292 u116 116),Z3696,Z3696⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R (R Z5282 u43 43) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1614,(R Z5669 u36 36),Z1614,Z1614⟩,⟨Z2658,Z6448,Z2658,Z2658⟩,⟨Z4462,(R Z7730 u116 116),Z4462,Z4462⟩⟩,⟨⟨Z794,Z5375,Z794,Z794⟩,⟨(R (R Z1790 u36 36) u43 43),Z5761,(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,⟨(R u57 Z2947 57),(R Z6712 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4786 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4942,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z5478 u43 43) u91 91) u107 107),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u57 Z2089 57),(R Z5990 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3424,(R Z7078 u74 74),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z332 71),(R Z5204 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1271 121),(R Z5590 u36 36),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2454,(R Z6228 u116 116),Z2454,Z2454⟩,⟨Z3825,(R Z7504 u85 85),Z3825,Z3825⟩⟩,⟨⟨(R u77 Z632 77),Z5304,(R u77 Z632 77),(R u77 Z632 77)⟩,⟨(R u1 Z1666 1),(R Z5693 u36 36),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z6502,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨Z4567,(R Z7765 u28 28),Z4567,Z4567⟩⟩,⟨⟨(R u65 Z845 65),Z5394,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5786,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6790,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4807 u76 76) u91 91)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4960 u91 91),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u7 Z1141 7),(R Z5497 u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6046,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3503,(R (R Z7131 u28 28) u74 74),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z365 71),(R Z5231 u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1363 u28 28) u155 155),(R (R Z5619 u43 43) u107 107),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R u121 Z2535 121),Z6352,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨(R Z4207 u36 36),(R Z7588 u28 28),(R Z4207 u36 36),(R Z4207 u36 36)⟩⟩,⟨⟨(R (R (R Z704 u74 74) u94 94) u110 110),(R Z5328 u36 36),(R (R (R Z704 u74 74) u94 94) u110 110),(R (R (R Z704 u74 74) u94 94) u110 110)⟩,⟨Z1731,Z5714,Z1731,Z1731⟩,⟨Z2832,(R Z6544 u28 28),Z2832,Z2832⟩,⟨Z4639,Z7793,Z4639,Z4639⟩⟩,⟨⟨(R u84 Z894 84),(R Z5421 u91 91),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1899,(R (R (R Z5807 u43 43) u107 107) u117 117),Z1899,Z1899⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z6888 u74 74),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,(R (R (R Z4850 u43 43) u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4873 u43 43) u76 76) u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z997 84),(R (R Z5444 u36 36) u91 91),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z5839 u117 117),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨Z3322,Z6951,Z3322,Z3322⟩⟩,⟨⟨Z291,Z5018,Z291,Z291⟩,⟨(R Z1205 u20 20),(R Z5530 u36 36),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2291 u76 76) u107 107),(R (R Z6124 u74 74) u85 85),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3645,(R Z7217 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z458,Z5266,Z458,Z458⟩,⟨(R u63 Z1562 63),Z5650,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2619,(R Z6410 u28 28),Z2619,Z2619⟩,⟨(R Z4338 u91 91),(R (R Z7658 u85 85) u116 116),(R Z4338 u91 91),(R Z4338 u91 91)⟩⟩,⟨⟨Z765,(R Z5360 u36 36),Z765,Z765⟩,⟨Z1757,(R Z5743 u117 117),Z1757,Z1757⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z6644,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,(R (R Z4747 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4921,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1027,(R Z5465 u91 91),Z1027,Z1027⟩,⟨(R u71 Z2021 71),Z5956,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3382,(R Z6997 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z315 7),(R Z5052 u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1227 84),(R Z5568 u117 117),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2405,Z6174,Z2405,Z2405⟩,⟨Z3732,(R Z7428 u85 85),Z3732,Z3732⟩⟩,⟨⟨Z550,(R Z5288 u117 117),Z550,Z550⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R Z5674 u36 36) u43 43) u107 107),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2662 u116 116),(R Z6460 u85 85),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨(R Z4494 u36 36),(R Z7737 u28 28),(R Z4494 u36 36),(R Z4494 u36 36)⟩⟩,⟨⟨Z804,Z5379,Z804,Z804⟩,⟨Z1797,Z5768,Z1797,Z1797⟩,⟨(R u121 Z2951 121),Z6720,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4792 u76 76)⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4946,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1118,(R Z5483 u91 91),Z1118,Z1118⟩,⟨(R u57 Z2102 57),Z6002,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3430,(R Z7087 u74 74),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z5210 u36 36) u91 91),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1288,(R (R Z5599 u43 43) u107 107),Z1288,Z1288⟩,⟨(R u40 Z2472 40),Z6300,(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨(R Z3974 u76 76),Z7513,(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩,⟨⟨(R u77 (R Z646 u69 69) 77),Z5310,(R u77 (R Z646 u69 69) 77),(R u77 (R Z646 u69 69) 77)⟩,⟨(R u65 Z1692 65),(R (R Z5698 u36 36) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2812 126),Z6512,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨(R (R Z4590 u43 43) u107 107),Z7773,(R (R Z4590 u43 43) u107 107),(R (R Z4590 u43 43) u107 107)⟩⟩,⟨⟨(R Z859 u85 85),(R Z5399 u117 117),(R Z859 u85 85),(R Z859 u85 85)⟩,⟨Z1871,(R (R (R Z5792 u43 43) u107 107) u117 117),Z1871,Z1871⟩,⟨Z3018,Z6815,Z3018,Z3018⟩,(R Z4813 u76 76)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4979 u36 36),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u7 Z1148 7),(R (R Z5504 u91 91) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2187 u74 74) u110 110),(R Z6056 u85 85),(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨Z3519,(R Z7137 u74 74),Z3519,Z3519⟩⟩,⟨⟨Z387,(R (R Z5238 u43 43) u107 107),Z387,Z387⟩,⟨Z1433,(R (R Z5623 u43 43) u107 107),Z1433,Z1433⟩,⟨(R u121 Z2548 121),Z6360,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨(R Z4239 u117 117),(R Z7593 u28 28),(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩,⟨⟨(R u7 Z714 7),Z5338,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1736 u36 36),(R (R Z5719 u43 43) u107 107),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u63 Z2842 63),(R Z6556 u28 28),(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨(R Z4658 u117 117),Z7812,(R Z4658 u117 117),(R Z4658 u117 117)⟩⟩,⟨⟨(R u84 Z902 84),(R Z5425 u91 91),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1920 u69 69) u117 117),(R (R (R Z5812 u43 43) u107 107) u117 117),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z6892 u74 74),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩,(R Z4854 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4879 u76 76) u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1002 84),(R (R Z5449 u36 36) u91 91),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u40 (R u7 Z1984 7) 40),(R Z5848 u117 117),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨Z3351,(R Z6973 u85 85),Z3351,Z3351⟩⟩,⟨⟨(R Z295 u69 69),(R (R Z5023 u43 43) u107 107),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u84 Z1209 84),Z5540,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2295,(R (R Z6132 u28 28) u74 74),Z2295,Z2295⟩,⟨Z3661,(R Z7248 u28 28),Z3661,Z3661⟩⟩,⟨⟨Z462,Z5272,Z462,Z462⟩,⟨Z1582,(R (R Z5659 u36 36) u117 117),Z1582,Z1582⟩,⟨Z2630,Z6422,Z2630,Z2630⟩,⟨(R Z4405 u117 117),(R (R Z7676 u85 85) u116 116),(R Z4405 u117 117),(R Z4405 u117 117)⟩⟩,⟨⟨Z775,Z5365,Z775,Z775⟩,⟨Z1761,Z5750,Z1761,Z1761⟩,⟨(R (R Z2928 u104 104) u128 128),Z6652,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩,(R Z4771 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4928 u43 43) u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1046,(R (R Z5469 u91 91) u117 117),Z1046,Z1046⟩,⟨(R u40 Z2038 40),Z5964,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z3388,Z7005,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z320 71),(R Z5196 u36 36),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1239 57),(R Z5577 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2423 u43 43),(R Z6188 u85 85),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3793,Z7464,Z3793,Z3793⟩⟩,⟨⟨Z557,(R Z5294 u117 117),Z557,Z557⟩,⟨Z1649,(R (R (R Z5678 u36 36) u43 43) u107 107),Z1649,Z1649⟩,⟨Z2667,(R Z6484 u85 85),Z2667,Z2667⟩,⟨(R Z4539 u117 117),(R (R Z7746 u28 28) u116 116),(R Z4539 u117 117),(R Z4539 u117 117)⟩⟩,⟨⟨Z808,(R (R Z5384 u43 43) u107 107),Z808,Z808⟩,⟨(R Z1815 u107 107),Z5774,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u121 Z2956 121),(R Z6733 u74 74),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4797 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4950,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1126 u85 85) u94 94),(R Z5488 u91 91),(R (R Z1126 u85 85) u94 94),(R (R Z1126 u85 85) u94 94)⟩,⟨(R u121 Z2126 121),Z6014,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3472,(R (R Z7097 u28 28) u74 74),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z340 7),(R Z5214 u91 91),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z5608 u43 43) u107 107),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z6312 u28 28),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨(R (R (R Z4013 u43 43) u76 76) u107 107),Z7531,(R (R (R Z4013 u43 43) u76 76) u107 107),(R (R (R Z4013 u43 43) u76 76) u107 107)⟩⟩,⟨⟨(R u77 (R Z651 u69 69) 77),(R Z5317 u91 91),(R u77 (R Z651 u69 69) 77),(R u77 (R Z651 u69 69) 77)⟩,⟨(R u65 Z1700 65),(R (R Z5703 u36 36) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2818 126),(R Z6526 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R (R Z4602 u43 43) u107 107),Z7778,(R (R Z4602 u43 43) u107 107),(R (R Z4602 u43 43) u107 107)⟩⟩,⟨⟨Z881,(R Z5404 u117 117),Z881,Z881⟩,⟨Z1879,(R (R Z5797 u43 43) u107 107),Z1879,Z1879⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6844 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,(R Z4827 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4985,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1165 71),(R (R Z5512 u43 43) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2255,Z6068,Z2255,Z2255⟩,⟨Z3546,(R Z7146 u74 74),Z3546,Z3546⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),Z5245,(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨Z1447,(R Z5628 u117 117),Z1447,Z1447⟩,⟨Z2576,Z6374,Z2576,Z2576⟩,⟨(R Z4255 u91 91),Z7597,(R Z4255 u91 91),(R Z4255 u91 91)⟩⟩,⟨⟨(R u77 (R u71 Z733 71) 77),Z5344,(R u77 (R u71 Z733 71) 77),(R u77 (R u71 Z733 71) 77)⟩,⟨Z1741,(R (R Z5723 u43 43) u107 107),Z1741,Z1741⟩,⟨Z2858,(R Z6568 u28 28),Z2858,Z2858⟩,Z4683⟩,⟨⟨(R u84 Z906 84),(R Z5429 u91 91),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1924,(R Z5819 u117 117),Z1924,Z1924⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6897 u74 74),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4860 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4865 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z938 u20 20),(R Z5435 u91 91),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z5826,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u63 Z3231 63),(R Z6905 u85 85),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z269,Z5007,Z269,Z269⟩,⟨Z1182,(R Z5517 u117 117),Z1182,Z1182⟩,⟨(R Z2268 u36 36),(R Z6104 u74 74),(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨Z3632,(R (R Z7172 u74 74) u116 116),Z3632,Z3632⟩⟩,⟨⟨Z446,(R Z5256 u36 36),Z446,Z446⟩,⟨(R u77 Z1485 77),(R Z5639 u117 117),(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨Z2596,(R Z6394 u116 116),Z2596,Z2596⟩,⟨Z4286,(R (R Z7641 u85 85) u116 116),Z4286,Z4286⟩⟩,⟨⟨(R u77 (R u71 Z745 71) 77),(R Z5353 u36 36),(R u77 (R u71 Z745 71) 77),(R u77 (R u71 Z745 71) 77)⟩,⟨Z1750,(R Z5734 u117 117),Z1750,Z1750⟩,⟨(R Z2876 u127 127),(R Z6596 u116 116),(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R Z4738 u76 76)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4890 u76 76) u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1013 84),(R (R (R Z5455 u43 43) u91 91) u107 107),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u7 Z1993 7),(R Z5857 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3359,(R (R Z6980 u85 85) u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z303 7),Z5034,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u84 Z1219 84),(R (R Z5552 u43 43) u107 107),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2332,(R Z6144 u74 74),Z2332,Z2332⟩,⟨Z3691,(R Z7263 u116 116),Z3691,Z3691⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z5278 u43 43) u107 107),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5666 u36 36),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2655,(R Z6442 u116 116),Z2655,Z2655⟩,⟨Z4430,Z7701,Z4430,Z4430⟩⟩,⟨⟨Z782,Z5371,Z782,Z782⟩,⟨(R (R Z1787 u36 36) u43 43),(R (R (R Z5757 u43 43) u107 107) u117 117),(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,⟨(R u57 Z2941 57),(R Z6694 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4780 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4938,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1082,(R (R (R Z5475 u43 43) u91 91) u107 107),Z1082,Z1082⟩,⟨(R u40 (R Z2055 u36 36) 40),(R Z5984 u85 85),(R u40 (R Z2055 u36 36) 40),(R u40 (R Z2055 u36 36) 40)⟩,⟨Z3417,(R Z7049 u74 74),Z3417,Z3417⟩⟩,⟨⟨(R u71 Z329 71),Z5201,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1254 57),Z5584,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2451 u127 127),Z6208,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3821,Z7492,Z3821,Z3821⟩⟩,⟨⟨(R u77 Z628 77),Z5300,(R u77 Z628 77),(R u77 Z628 77)⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5689 u36 36) u117 117),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R (R Z2691 u20 20) u36 36),(R Z6496 u28 28),(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,⟨Z4562,(R Z7755 u28 28),Z4562,Z4562⟩⟩,⟨⟨(R u1 Z817 1),Z5390,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1853,Z5781,Z1853,Z1853⟩,⟨(R u121 Z2962 121),Z6760,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R (R (R Z4804 u43 43) u76 76) u91 91) u107 107)⟩⟩,⟨⟨⟨Z141,(R (R (R Z4957 u43 43) u91 91) u107 107),Z141,Z141⟩,⟨(R u7 Z1135 7),(R Z5494 u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2151,(R Z6030 u74 74),Z2151,Z2151⟩,⟨Z3498,(R (R Z7107 u74 74) u85 85),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z361 71),Z5222,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1339 u74 74) u94 94),Z5614,(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨(R u57 Z2509 57),(R Z6342 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z4058,Z7545,Z4058,Z4058⟩⟩,⟨⟨(R (R (R (R Z677 u13 13) u30 30) u46 46) u142 142),(R Z5322 u91 91),(R (R (R (R Z677 u13 13) u30 30) u46 46) u142 142),(R (R (R (R Z677 u13 13) u30 30) u46 46) u142 142)⟩,⟨Z1712,Z5711,Z1712,Z1712⟩,⟨Z2828,(R Z6536 u28 28),Z2828,Z2828⟩,⟨(R (R Z4614 u43 43) u107 107),Z7784,(R (R Z4614 u43 43) u107 107),(R (R Z4614 u43 43) u107 107)⟩⟩,⟨⟨(R Z888 u20 20),(R Z5418 u91 91),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1894,(R (R (R Z5803 u43 43) u107 107) u117 117),Z1894,Z1894⟩,⟨Z3071,(R Z6884 u74 74),Z3071,Z3071⟩,(R (R (R (R Z4840 u36 36) u43 43) u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4870 u43 43) u76 76) u107 107),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z947 84),(R (R Z5439 u91 91) u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1969,(R Z5833 u117 117),Z1969,Z1969⟩,⟨Z3317,(R Z6934 u85 85),Z3317,Z3317⟩⟩,⟨⟨Z287,Z5015,Z287,Z287⟩,⟨Z1197,(R (R (R Z5523 u36 36) u43 43) u107 107),Z1197,Z1197⟩,⟨Z2285,(R Z6116 u74 74),Z2285,Z2285⟩,⟨Z3641,(R Z7203 u85 85),Z3641,Z3641⟩⟩,⟨⟨Z453,Z5262,Z453,Z453⟩,⟨Z1556,Z5645,Z1556,Z1556⟩,⟨(R Z2610 u116 116),(R Z6404 u85 85),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨(R Z4325 u91 91),(R Z7652 u85 85),(R Z4325 u91 91),(R Z4325 u91 91)⟩⟩,⟨⟨(R u71 Z751 71),(R Z5357 u36 36),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1754,(R Z5739 u117 117),Z1754,Z1754⟩,⟨Z2885,Z6614,Z2885,Z2885⟩,(R (R (R Z4742 u43 43) u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4898 u76 76) u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z5460 u91 91) u117 117),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u71 Z2016 71),(R Z5864 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3376,(R Z6992 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z309 7),Z5042,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1224,Z5561,Z1224,Z1224⟩,⟨(R Z2342 u110 110),(R (R Z6162 u74 74) u116 116),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3725,(R Z7399 u85 85),Z3725,Z3725⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R (R Z5283 u43 43) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z5670 u36 36),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2659,(R Z6450 u85 85),Z2659,Z2659⟩,⟨(R Z4474 u36 36),(R Z7733 u28 28),(R Z4474 u36 36),(R Z4474 u36 36)⟩⟩,⟨⟨Z798,Z5376,Z798,Z798⟩,⟨(R Z1791 u43 43),Z5763,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z6713 u74 74),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,(R Z4788 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4943 u43 43) u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z5479 u43 43) u91 91) u107 107),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u57 Z2091 57),(R Z5992 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3425,(R Z7079 u74 74),Z3425,Z3425⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z5206,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u121 Z1279 121),(R Z5591 u36 36),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u40 Z2459 40),Z6232,(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3854,(R Z7506 u85 85),Z3854,Z3854⟩⟩,⟨⟨(R u77 Z635 77),Z5305,(R u77 Z635 77),(R u77 Z635 77)⟩,⟨(R u1 Z1672 1),(R (R Z5694 u36 36) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z6506,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,⟨(R Z4574 u117 117),(R (R Z7766 u28 28) u116 116),(R Z4574 u117 117),(R Z4574 u117 117)⟩⟩,⟨⟨(R u65 Z847 65),Z5395,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1868 u116 116),(R (R Z5789 u43 43) u107 107),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6794 u85 85),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4808 u76 76) u91 91)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z4962 u91 91) u117 117),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u7 Z1143 7),(R (R Z5499 u91 91) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6048,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3505,(R (R Z7133 u28 28) u74 74),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z366 71),Z5233,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1364 u28 28) u155 155),(R (R Z5620 u43 43) u107 107),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R u121 Z2541 121),(R Z6354 u85 85),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z4215,(R Z7589 u28 28),Z4215,Z4215⟩⟩,⟨⟨Z705,(R (R Z5331 u43 43) u107 107),Z705,Z705⟩,⟨Z1732,Z5715,Z1732,Z1732⟩,⟨(R u63 Z2836 63),(R Z6546 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z4642,(R Z7794 u116 116),Z4642,Z4642⟩⟩,⟨⟨Z897,(R (R (R Z5422 u43 43) u91 91) u107 107),Z897,Z897⟩,⟨Z1902,(R (R Z5808 u43 43) u107 107),Z1902,Z1902⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R Z6889 u74 74) u85 85),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,(R Z4851 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4874 u43 43) u76 76) u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z998 84),(R (R (R (R Z5445 u36 36) u43 43) u91 91) u107 107),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1976 u104 104) u110 110),Z5841,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨Z3325,(R Z6957 u116 116),Z3325,Z3325⟩⟩,⟨⟨Z292,Z5019,Z292,Z292⟩,⟨Z1206,Z5536,Z1206,Z1206⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z6126 u74 74),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3647,Z7224,Z3647,Z3647⟩⟩,⟨⟨Z459,(R (R Z5268 u43 43) u107 107),Z459,Z459⟩,⟨(R u63 Z1563 63),(R Z5653 u36 36),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2620,(R Z6412 u28 28),Z2620,Z2620⟩,⟨(R Z4359 u91 91),(R Z7659 u85 85),(R Z4359 u91 91),(R Z4359 u91 91)⟩⟩,⟨⟨Z770,(R Z5361 u36 36),Z770,Z770⟩,⟨Z1758,Z5744,Z1758,Z1758⟩,⟨Z2908,(R Z6646 u116 116),Z2908,Z2908⟩,(R Z4749 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4922 u91 91),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1030,(R Z5466 u91 91),Z1030,Z1030⟩,⟨(R u71 Z2022 71),(R Z5958 u74 74),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3384,(R (R Z6999 u28 28) u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z316 7),Z5054,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1228,(R Z5573 u117 117),Z1228,Z1228⟩,⟨(R u63 Z2409 63),Z6176,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3753,(R Z7444 u28 28),Z3753,Z3753⟩⟩,⟨⟨Z551,Z5289,Z551,Z551⟩,⟨Z1637,(R (R (R Z5675 u36 36) u43 43) u107 107),Z1637,Z1637⟩,⟨(R Z2663 u116 116),(R Z6464 u85 85),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨(R Z4506 u36 36),(R (R Z7739 u28 28) u116 116),(R Z4506 u36 36),(R Z4506 u36 36)⟩⟩,⟨⟨(R Z805 u76 76),Z5380,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1803,(R Z5770 u117 117),Z1803,Z1803⟩,⟨(R u121 Z2953 121),Z6723,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4793 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4947,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1121,(R (R Z5484 u91 91) u117 117),Z1121,Z1121⟩,⟨(R u121 Z2115 121),Z6004,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3469,(R Z7088 u74 74),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z337 7),(R Z5211 u91 91),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1296,Z5600,Z1296,Z1296⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z6304 u85 85),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨(R Z3986 u76 76),(R Z7520 u116 116),(R Z3986 u76 76),(R Z3986 u76 76)⟩⟩,⟨⟨(R u77 (R Z647 u69 69) 77),(R Z5313 u91 91),(R u77 (R Z647 u69 69) 77),(R u77 (R Z647 u69 69) 77)⟩,⟨(R u65 Z1694 65),(R Z5699 u36 36),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2813 126),Z6518,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R (R Z4594 u43 43) u107 107),(R Z7774 u116 116),(R (R Z4594 u43 43) u107 107),(R (R Z4594 u43 43) u107 107)⟩⟩,⟨⟨Z864,Z5400,Z864,Z864⟩,⟨Z1873,(R (R Z5793 u43 43) u107 107),Z1873,Z1873⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6818 u85 85),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R (R (R Z4817 u43 43) u76 76) u107 107)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4981,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1149 7),(R Z5506 u91 91),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2188 u74 74) u110 110),Z6058,(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨Z3521,(R Z7138 u74 74),Z3521,Z3521⟩⟩,⟨⟨(R u1 Z389 1),Z5239,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1435 84),Z5625,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2560,(R Z6362 u28 28),Z2560,Z2560⟩,⟨Z4243,(R Z7594 u28 28),Z4243,Z4243⟩⟩,⟨⟨(R u7 Z722 7),(R Z5340 u36 36),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1738 u36 36),(R (R Z5720 u43 43) u107 107),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R u63 Z2843 63),(R Z6560 u28 28),(R u63 Z2843 63),(R u63 Z2843 63)⟩,⟨Z4663,(R Z7849 u116 116),Z4663,Z4663⟩⟩,⟨⟨(R u84 Z903 84),(R Z5426 u91 91),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R Z1921 u69 69) u117 117),(R (R Z5814 u43 43) u107 107),(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z6893 u74 74),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩,(R (R Z4855 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4883 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1004 84),(R (R (R Z5450 u36 36) u91 91) u117 117),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u40 (R u7 Z1986 7) 40),Z5850,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨Z3352,(R Z6974 u85 85),Z3352,Z3352⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z5024 u43 43) u107 107),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1212,(R (R Z5542 u43 43) u107 107),Z1212,Z1212⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6134 u74 74),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3663,(R Z7251 u28 28),Z3663,Z3663⟩⟩,⟨⟨Z499,(R Z5273 u117 117),Z499,Z499⟩,⟨(R Z1600 u91 91),(R Z5661 u36 36),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2632,Z6424,Z2632,Z2632⟩,⟨(R Z4406 u117 117),(R Z7688 u28 28),(R Z4406 u117 117),(R Z4406 u117 117)⟩⟩,⟨⟨Z777,Z5366,Z777,Z777⟩,⟨Z1762,(R (R Z5753 u43 43) u107 107),Z1762,Z1762⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z6664,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩,(R Z4774 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4931,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1049,(R Z5470 u91 91),Z1049,Z1049⟩,⟨(R u40 Z2044 40),Z5970,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨Z3390,Z7006,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z321 71),Z5197,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1242 57),Z5578,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2429,Z6190,Z2429,Z2429⟩,⟨Z3794,Z7465,Z3794,Z3794⟩⟩,⟨⟨Z559,Z5295,Z559,Z559⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5680 u36 36),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2668,(R (R Z6486 u85 85) u116 116),Z2668,Z2668⟩,⟨Z4543,(R Z7750 u28 28),Z4543,Z4543⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z5385 u43 43) u107 107),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1816 u107 107),(R Z5775 u117 117),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u121 Z2957 121),(R (R Z6738 u28 28) u74 74),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4799 u76 76) u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4953 u91 91),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1127 u85 85) u94 94),(R Z5489 u91 91),(R (R Z1127 u85 85) u94 94),(R (R Z1127 u85 85) u94 94)⟩,⟨(R u121 Z2128 121),Z6020,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3475,(R Z7098 u74 74),Z3475,Z3475⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R Z5215 u91 91),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5609,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),Z6316,(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,⟨(R (R (R Z4014 u43 43) u76 76) u107 107),Z7532,(R (R (R Z4014 u43 43) u76 76) u107 107),(R (R (R Z4014 u43 43) u76 76) u107 107)⟩⟩,⟨⟨Z652,(R (R (R Z5318 u43 43) u91 91) u107 107),Z652,Z652⟩,⟨(R u65 Z1701 65),(R Z5705 u36 36),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2821 u117 117),(R Z6528 u116 116),(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨(R (R (R Z4607 u43 43) u107 107) u117 117),Z7779,(R (R (R Z4607 u43 43) u107 107) u117 117),(R (R (R Z4607 u43 43) u107 107) u117 117)⟩⟩,⟨⟨Z882,Z5406,Z882,Z882⟩,⟨Z1883,(R (R (R Z5798 u43 43) u107 107) u117 117),Z1883,Z1883⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6845 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,(R (R (R Z4829 u43 43) u76 76) u107 107)⟩⟩,⟨⟨⟨Z247,Z4986,Z247,Z247⟩,⟨(R u71 Z1172 71),Z5513,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2258,Z6080,Z2258,Z2258⟩,⟨Z3547,(R (R Z7150 u74 74) u116 116),Z3547,Z3547⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5249 u36 36) u43 43) u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5629,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z6376,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨(R Z4266 u36 36),Z7601,(R Z4266 u36 36),(R Z4266 u36 36)⟩⟩,⟨⟨(R u71 Z736 71),Z5345,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1743,Z5727,Z1743,Z1743⟩,⟨(R (R Z2872 u117 117) u127 127),Z6576,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,(R Z4711 u117 117)⟩,⟨⟨Z909,(R (R Z5431 u36 36) u91 91),Z909,Z909⟩,⟨(R u40 Z1925 40),Z5820,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6898 u74 74),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R Z4861 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29296 ok29296)
