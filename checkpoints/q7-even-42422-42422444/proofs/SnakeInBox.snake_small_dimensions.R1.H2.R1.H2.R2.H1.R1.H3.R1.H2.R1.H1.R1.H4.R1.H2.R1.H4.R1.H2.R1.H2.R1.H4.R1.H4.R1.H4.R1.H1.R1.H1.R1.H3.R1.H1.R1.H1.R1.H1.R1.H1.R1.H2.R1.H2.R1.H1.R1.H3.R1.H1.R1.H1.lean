import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s34959 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342697) (lf 101165136936982) (lf 57349)) (node (lf 4362346513) (lf 8412526040109193527340) (lf 4362346513) (lf 4362346513)) (node (lf 97926090784102505085681668) (lf 1035951067651424352) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1108016365720846534) (lf 138002266832970) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 106507) (lf 918828891043889196) (lf 7969786163542802956324) (lf 106507)) (node (lf 11879637157) (lf 918833288083767348) (lf 11879637157) (lf 11879637157)) (node (lf 58829979607107) (lf 1130500272888872972) (lf 58829979607107) (lf 58829979607107)) (node (lf 958563) (lf 828744803935240200) (lf 958563) (lf 958563))) (node (node (lf 3288604689) (lf 102262634921995) (lf 111063023091786) (lf 3288604689)) (node (lf 16040468655) (lf 8486484160886587736122) (lf 16040468655) (lf 16040468655)) (node (lf 14698569923) (lf 1130494776270176282) (lf 14698569923) (lf 14698569923)) (node (lf 3227913) (lf 8781316788803793485836) (lf 3227913) (lf 3227913))) (node (node (lf 1269787) (lf 126452897759334) (lf 1269787) (lf 1269787)) (node (lf 1396146124410372118) (lf 8855464086054305038408) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 6510338079) (lf 138001461329958) (lf 6510338079) (lf 6510338079)) (node (lf 3391803) (lf 6272586620770541846548) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597573) (lf 3391859) (lf 82470352060438) (lf 1597573)) (node (lf 1335331) (lf 918828887621337132) (lf 1335331) (lf 1335331)) (node (lf 1026932878649892996) (lf 1103463281693196296) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 13282160193960349040712) (lf 134703462613062) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 81000834017446539126980612) (lf 98959670804491) (lf 101166210678822) (lf 81000834017446539126980612)) (node (lf 58827026571307) (lf 1026919678201331764) (lf 58827026571307) (lf 58827026571307)) (node (lf 42336231399437) (lf 1103472078591655956) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056403) (lf 7305658325498614562824) (lf 2056403) (lf 2056403))) (node (node (lf 14161191059) (lf 109960223457352) (lf 111063425941578) (lf 14161191059)) (node (lf 11216124835161333678096) (lf 8265042170506912530496) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1540282755513466950) (lf 1103472079396962336) (lf 1540282755513466950) (lf 1540282755513466950)) (node (lf 3408153) (lf 6272613637970259607564) (lf 3408153) (lf 3408153))) (node (node (lf 120409073901723) (lf 8412490002516081475612) (lf 120409073901723) (lf 120409073901723)) (node (lf 1126002723126591642) (lf 981896877006602316) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1585320401457315920) (lf 138001058709546) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3162439) (lf 747678908983590932) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630585349) (lf 3473789) (lf 765696604417376282) (lf 4630585349)) (node (lf 29140078338083) (lf 981879284820557868) (lf 29140078338083) (lf 29140078338083)) (node (lf 48933166964805) (lf 138001058430984) (lf 48933166964805) (lf 48933166964805)) (node (lf 1080994217999302828) (lf 134704670638160) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 253969) (lf 98965107064884) (lf 7453367404769078444074) (lf 253969)) (node (lf 1417261) (lf 109959216431158) (lf 1417261) (lf 1417261)) (node (lf 5436465223) (lf 137998642249748) (lf 5436465223) (lf 5436465223)) (node (lf 206716307144792) (lf 7305793433487435923464) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 46731190509573) (lf 125351037141003) (lf 1071964470836527172) (lf 46731190509573)) (node (lf 16174686353) (lf 1008911877701107776) (lf 16174686353) (lf 16174686353)) (node (lf 66526426865737) (lf 137999447359520) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195173) (lf 765688909446594572) (lf 3195173) (lf 3195173))) (node (node (lf 88521223397525) (lf 8855274910680699322396) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115691389089) (lf 119854821228628) (lf 106115691389089) (lf 106115691389089)) (node (lf 7181459491) (lf 134702926528560) (lf 7181459491) (lf 7181459491)) (node (lf 3293521) (lf 891794095449096212) (lf 3293521) (lf 3293521)))) (node (node (node (lf 13221798021) (lf 837755301926486044) (lf 972881983854805024) (lf 13221798021)) (node (lf 15369412773) (lf 837768493851426868) (lf 15369412773) (lf 15369412773)) (node (lf 48933703852041) (lf 1103512759717183496) (lf 48933703852041) (lf 48933703852041)) (node (lf 1080995317645164718) (lf 7231754255613330292744) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1695883) (lf 123154362794038) (lf 108864403341382) (lf 1695883)) (node (lf 130303739076749) (lf 1080990361923141686) (lf 130303739076749) (lf 130303739076749)) (node (lf 62127843418185) (lf 138001461198870) (lf 62127843418185) (lf 62127843418185)) (node (lf 3227907) (lf 5534689831825006821388) (lf 3227907) (lf 3227907))) (node (node (lf 10134634630) (lf 119854821228555) (lf 1071975465952804952) (lf 10134634630)) (node (lf 1482805) (lf 1008916274136907848) (lf 1482805) (lf 1482805)) (node (lf 1558297154224275530) (lf 1103490771363348516) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211569) (lf 7453376395475658784780) (lf 3211569) (lf 3211569))) (node (node (lf 10805829787) (lf 981870487788011548) (lf 10805829787) (lf 10805829787)) (node (lf 13624713411) (lf 8486511200076538052698) (lf 13624713411) (lf 13624713411)) (node (lf 1099004218327990436) (lf 16845881528) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3473755) (lf 720658410730946582) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 548869) (lf 3457387) (lf 104463671820310) (lf 548869)) (node (lf 123705863954589) (lf 94563637575724) (lf 123705863954589) (lf 123705863954589)) (node (lf 112713432342723) (lf 1035953266674679908) (lf 112713432342723) (lf 112713432342723)) (node (lf 1108016365720617126) (lf 138003609010270) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1155211) (lf 94567328809004) (lf 104464611344420) (lf 1155211)) (node (lf 11879637129) (lf 1035926877187506228) (lf 11879637129) (lf 11879637129)) (node (lf 113813212455107) (lf 138001461116940) (lf 113813212455107) (lf 113813212455107)) (node (lf 679987) (lf 7969669054559328321544) (lf 679987) (lf 679987))) (node (node (lf 10805715085) (lf 105562176651328) (lf 130854232637520) (lf 10805715085)) (node (lf 12819226791) (lf 1008908578226700346) (lf 12819226791) (lf 12819226791)) (node (lf 46734814781461) (lf 134702523695130) (lf 46734814781461) (lf 46734814781461)) (node (lf 3178765) (lf 6493929530858903093260) (lf 3178765) (lf 3178765))) (node (node (lf 50031738740763) (lf 126451891093515) (lf 50031738740763) (lf 50031738740763)) (node (lf 1531963) (lf 1080973869248757832) (lf 1531963) (lf 1531963)) (node (lf 123710025195679) (lf 1130514568285077542) (lf 123710025195679) (lf 123710025195679)) (node (lf 3522875) (lf 6493974571253223391252) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597575) (lf 3375481) (lf 6051252716781923729434) (lf 1597575)) (node (lf 6644080675) (lf 8486421102795223040044) (lf 6644080675) (lf 6644080675)) (node (lf 98531217785703672605851654) (lf 1130488177992351752) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61030076801067) (lf 1130525565549002822) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 112710479126669) (lf 918833285130780683) (lf 104464745562150) (lf 112710479126669)) (node (lf 90067113590792198824411146) (lf 1035926878395613236) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1495237412451287052) (lf 1103478675661520916) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1728691) (lf 7305703361494888349704) (lf 1728691) (lf 1728691))) (node (node (lf 12013756563) (lf 112157300195339) (lf 1071975471321563224) (lf 12013756563)) (node (lf 132503030849709) (lf 918839882737614912) (lf 132503030849709) (lf 132503030849709)) (node (lf 6510288981) (lf 1130496975696117792) (lf 6510288981) (lf 6510288981)) (node (lf 3162395) (lf 7969732107153134878732) (lf 3162395) (lf 3162395))) (node (node (lf 8043618172539944263818) (lf 810733700471226396) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 864796144299262110) (lf 8486529206778466173004) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 123710025179297) (lf 1103490771766001706) (lf 123710025179297) (lf 123710025179297)) (node (lf 3342663) (lf 855780696156143636) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2483200005) (lf 3383707) (lf 999900282681540634) (lf 2483200005)) (node (lf 10773132750418740527108) (lf 1026915280154820652) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 57729796874311) (lf 1103490769484300296) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129856929839) (lf 134706147213392) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 647175) (lf 1080962875944468532) (lf 8191327239711350259754) (lf 647175)) (node (lf 26941055082509) (lf 123151745450038) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989323) (lf 1130488178931875862) (lf 6375989323) (lf 6375989323)) (node (lf 2056429) (lf 882780300735184904) (lf 2056429) (lf 2056429))) (node (node (lf 99516339626117) (lf 9329000532) (lf 108858631127110) (lf 99516339626117)) (node (lf 3691421747) (lf 1035933474525855808) (lf 3691421747) (lf 3691421747)) (node (lf 6510288969) (lf 137999447556128) (lf 6510288969) (lf 6510288969)) (node (lf 3227943) (lf 792710507210866700) (lf 3227943) (lf 3227943))) (node (node (lf 720662262378037388) (lf 8412616103305648078876) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115624272032) (lf 1080987063388209236) (lf 106115624272032) (lf 106115624272032)) (node (lf 15504007363) (lf 1130512369932877872) (lf 15504007363) (lf 15504007363)) (node (lf 3424597) (lf 999880487445594132) (lf 3424597) (lf 3424597)))) (node (node (node (lf 319495) (lf 1026906486007955484) (lf 882793493264105504) (lf 319495)) (node (lf 125905692565637) (lf 864790092555223092) (lf 125905692565637) (lf 125905692565637)) (node (lf 110514274869385) (lf 1130484879725854732) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129856913457) (lf 5534689829625983565832) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1433759) (lf 131950724382774) (lf 12752191592) (lf 1433759)) (node (lf 1062944631225090188) (lf 864793388674187322) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 101553901283135817486237712) (lf 1130512368188047382) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3293443) (lf 6124985642184786214924) (lf 3293443) (lf 3293443))) (node (node (lf 5972877333) (lf 123153356161031) (lf 5972877333) (lf 5972877333)) (node (lf 11363716796102272647188) (lf 1080973869248577608) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 122610245066955) (lf 1103500666968145956) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326257) (lf 5903633724897170210836) (lf 3326257) (lf 3326257))) (node (node (lf 10671579287) (lf 1008892086491807772) (lf 10671579287) (lf 10671579287)) (node (lf 14161600707) (lf 1026940568922259546) (lf 14161600707) (lf 14161600707)) (node (lf 61029942616135) (lf 134703731900490) (lf 61029942616135) (lf 61029942616135)) (node (lf 3408225) (lf 7969732112650693017622) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 548875) (lf 3285391) (lf 7969876227838769135638) (lf 548875)) (node (lf 123708011454621) (lf 7527136367765052981292) (lf 123708011454621) (lf 123708011454621)) (node (lf 112713432342661) (lf 1080990361923174502) (lf 112713432342661) (lf 112713432342661)) (node (lf 57731273498697) (lf 134706147868782) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1155085) (lf 1026915279751708683) (lf 828759099599880230) (lf 1155085)) (node (lf 12416491657) (lf 8265123228703135580212) (lf 12416491657) (lf 12416491657)) (node (lf 8043708269824413548682) (lf 134699570298892) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2007267) (lf 6125039683181291503624) (lf 2007267) (lf 2007267))) (node (node (lf 11879587985) (lf 105562176946240) (lf 891820491110137924) (lf 11879587985)) (node (lf 1450033) (lf 1035930175990972474) (lf 1450033) (lf 1450033)) (node (lf 102762974708232082422267924) (lf 1130512368456482842) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3293453) (lf 5903651734897633214476) (lf 3293453) (lf 3293453))) (node (node (lf 85232590957989897410068490) (lf 8053932043) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 172627285327898) (lf 1008918473160163404) (lf 172627285327898) (lf 172627285327898)) (node (lf 1008928926708908190) (lf 1103503965637296166) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3440961) (lf 7969714097152671875092) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1335443) (lf 3506553) (lf 855771900465643546) (lf 1335443)) (node (lf 11476967587) (lf 981879282807242796) (lf 11476967587) (lf 11476967587)) (node (lf 127007486173379) (lf 1130493675550572552) (lf 127007486173379) (lf 127007486173379)) (node (lf 1630363545428901930) (lf 1130534361642156102) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 112711552835717) (lf 98965375320116) (lf 792726999885283370) (lf 112711552835717)) (node (lf 102816082665643) (lf 1008908577555300406) (lf 102816082665643) (lf 102816082665643)) (node (lf 130305886871693) (lf 138001461182484) (lf 130305886871693) (lf 130305886871693)) (node (lf 958565) (lf 101164197216264) (lf 958565) (lf 958565))) (node (node (lf 3556941843) (lf 112159515148364) (lf 8191246189211708604484) (lf 3556941843)) (node (lf 12953460909) (lf 1026926274868314176) (lf 12953460909) (lf 12953460909)) (node (lf 6510288969) (lf 138001058627616) (lf 6510288969) (lf 6510288969)) (node (lf 3326235) (lf 7453232280287582666764) (lf 3326235) (lf 3326235))) (node (node (lf 18143888236565) (lf 8855247889082935050268) (lf 18143888236565) (lf 18143888236565)) (node (lf 105565935485086) (lf 8855473095452583051340) (lf 105565935485086) (lf 105565935485086)) (node (lf 123709958062240) (lf 138000118448170) (lf 123709958062240) (lf 123709958062240)) (node (lf 3375437) (lf 999900282278887444) (lf 3375437) (lf 3375437)))) (node (node (node (lf 10000343173) (lf 3506559) (lf 7453250305681208459296) (lf 10000343173)) (node (lf 12148056227) (lf 1035922480349102124) (lf 12148056227) (lf 12148056227)) (node (lf 57729259986953) (lf 134699301863432) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449960495) (lf 1103512765085892696) (lf 7449960495) (lf 7449960495))) (node (node (lf 81605370723245044590002182) (lf 102263909990454) (lf 891817191635730480) (lf 81605370723245044590002182)) (node (lf 97318390292645) (lf 119854821228598) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449862223) (lf 1130493676490096662) (lf 7449862223) (lf 7449862223)) (node (lf 3129454) (lf 891787499989942280) (lf 3129454) (lf 3129454))) (node (node (lf 98966046916740) (lf 8053751819) (lf 8781650087062056714310) (lf 98966046916740)) (node (lf 3959840803) (lf 105561170198592) (lf 3959840803) (lf 3959840803)) (node (lf 15034163400) (lf 1130494776941264932) (lf 15034163400) (lf 15034163400)) (node (lf 3195179) (lf 101164465651724) (lf 3195179) (lf 3195179))) (node (node (lf 87971467526284) (lf 918820093004709916) (lf 87971467526284) (lf 87971467526284)) (node (lf 1597507) (lf 1080989262411497556) (lf 1597507) (lf 1597507)) (node (lf 57731139264549) (lf 138000521101360) (lf 57731139264549) (lf 57731139264549)) (node (lf 3359063) (lf 6125012669280108625942) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1368199) (lf 85769960259595) (lf 891800694129475616) (lf 1368199)) (node (lf 56628540137507) (lf 8855337974269622157364) (lf 56628540137507) (lf 56628540137507)) (node (lf 972888033719779464) (lf 1130491476795719692) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1657386792662138928) (lf 855765302187819016) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1187857) (lf 9329115190) (lf 972885284000301124) (lf 1187857)) (node (lf 3288719399) (lf 8486421110491804434490) (lf 3288719399) (lf 3288719399)) (node (lf 1728595) (lf 1103500666028621846) (lf 1728595) (lf 1728595)) (node (lf 3416479) (lf 855765302456254476) (lf 3416479) (lf 3416479))) (node (node (lf 2214764553) (lf 1035953267681312868) (lf 2214764553) (lf 2214764553)) (node (lf 99517816152213) (lf 8855419050058031251528) (lf 99517816152213) (lf 99517816152213)) (node (lf 1126021967331868826) (lf 1103512761596231716) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3473717) (lf 828744804740546580) (lf 3473717) (lf 3473717))) (node (node (lf 14966579351) (lf 8855473069064303984668) (lf 14966579351) (lf 14966579351)) (node (lf 8338874188302428700867) (lf 8855473103149164445786) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029808136231) (lf 134704671424600) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391845) (lf 747680006884605974) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1106053) (lf 3408241) (lf 8191246163922941165590) (lf 1106053)) (node (lf 1008911880453079196) (lf 864785694508711980) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 918844288368394372) (lf 137998776573974) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 66528037642341) (lf 134703328395332) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 42333143932933) (lf 94567060668460) (lf 909828290939273254) (lf 42333143932933)) (node (lf 101166211170440) (lf 8412724202890844700724) (lf 101166211170440) (lf 101166211170440)) (node (lf 981897982089117834) (lf 1130534357749841932) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2023651) (lf 720650712538939400) (lf 2023651) (lf 2023651))) (node (node (lf 1812127763) (lf 1008916276754251848) (lf 1071964476205285444) (lf 1812127763)) (node (lf 62125695672337) (lf 102262635315258) (lf 62125695672337) (lf 62125695672337)) (node (lf 6376071191) (lf 1130525562596212762) (lf 6376071191) (lf 6376071191)) (node (lf 3244303) (lf 855768600991186956) (lf 3244303) (lf 3244303))) (node (node (lf 102814874558611) (lf 131950724448368) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015911211163) (lf 1080976068271833164) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690018385) (lf 1103512761730449446) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178821) (lf 8191093040436098662420) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1089541) (lf 3375485) (lf 6494019610548032061466) (lf 1089541)) (node (lf 12013887651) (lf 94565114216492) (lf 12013887651) (lf 12013887651)) (node (lf 1035941177416278150) (lf 1130496974085505032) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16175177901) (lf 1130525565817438282) (lf 16175177901) (lf 16175177901))) (node (node (lf 7527046280383705464964) (lf 1026919677798285319) (lf 909831589742592042) (lf 7527046280383705464964)) (node (lf 783720904639398026) (lf 109956800512054) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 129756131049612) (lf 1103500665894404116) (lf 129756131049612) (lf 129756131049612)) (node (lf 2007221) (lf 882809989696618504) (lf 2007221) (lf 2007221))) (node (node (lf 3557007381) (lf 123154362794068) (lf 999906875724660804) (lf 3557007381)) (node (lf 132504104607917) (lf 105561170018368) (lf 132504104607917) (lf 132504104607917)) (node (lf 991321) (lf 1103490771094913056) (lf 991321) (lf 991321)) (node (lf 3522845) (lf 7453250294686092181516) (lf 3522845) (lf 3522845))) (node (node (lf 1279039888305635348) (lf 85769960472604) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 21475368992) (lf 1080976068808933452) (lf 21475368992) (lf 21475368992)) (node (lf 7181475939) (lf 1130534359763107882) (lf 7181475939) (lf 7181475939)) (node (lf 3178833) (lf 104463537602580) (lf 3178833) (lf 3178833)))) (node (node (node (lf 11074117765) (lf 774704907143184412) (lf 999900283084193824) (lf 11074117765)) (node (lf 12148121765) (lf 98963160481844) (lf 12148121765) (lf 12148121765)) (node (lf 57730333745221) (lf 1103503963624030216) (lf 57730333745221) (lf 57730333745221)) (node (lf 131957436235982) (lf 1130534363252768862) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1433745) (lf 5637586955) (lf 8191327243009885143088) (lf 1433745)) (node (lf 130303739125925) (lf 1035953265466703926) (lf 130303739125925) (lf 130303739125925)) (node (lf 14966972615) (lf 1103478675795738646) (lf 14966972615) (lf 14966972615)) (node (lf 3162371) (lf 74773770665992) (lf 3162371) (lf 3162371))) (node (node (lf 253975) (lf 119855827992666) (lf 1071975465952673872) (lf 253975)) (node (lf 12148170899) (lf 918844282260521032) (lf 12148170899) (lf 12148170899)) (node (lf 15034163400) (lf 134702523777060) (lf 15034163400) (lf 15034163400)) (node (lf 3457325) (lf 972881982512627724) (lf 3457325) (lf 3457325))) (node (node (lf 6375612447) (lf 85769021194268) (lf 6375612447) (lf 6375612447)) (node (lf 5570617411) (lf 131948912394324) (lf 5570617411) (lf 5570617411)) (node (lf 13134604253569890156580) (lf 138000521297968) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3539287) (lf 828750302432985110) (lf 3539287) (lf 3539287)))) (node (node (node (lf 13490004101) (lf 94567328563244) (lf 765702101975515172) (lf 13490004101)) (node (lf 10847144912193109417990) (lf 8265060178308352278580) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1663051) (lf 1130494775330652172) (lf 1663051) (lf 1663051)) (node (lf 132507124990128) (lf 666607518621007880) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 5435957261) (lf 1026922978950807610) (lf 972886383511928902) (lf 5435957261)) (node (lf 7449468967) (lf 1026922976333430842) (lf 7449468967) (lf 7449468967)) (node (lf 5704933395) (lf 1103512760656707606) (lf 5704933395) (lf 5704933395)) (node (lf 3547567) (lf 666609716033650700) (lf 3547567) (lf 3547567))) (node (node (lf 1261056276323024916) (lf 1080989264223535204) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 1098977826827436180) (lf 8855446071655795523656) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1826911) (lf 101166210785318) (lf 1826911) (lf 1826911)) (node (lf 3408183) (lf 675621313334919188) (lf 3408183) (lf 3408183))) (node (node (lf 4362346527) (lf 1080949680529866780) (lf 4362346527) (lf 4362346527)) (node (lf 55530505183301) (lf 1080983765390327898) (lf 55530505183301) (lf 55530505183301)) (node (lf 135805726941383) (lf 134706147819630) (lf 135805726941383) (lf 135805726941383)) (node (lf 3539301) (lf 104465953898518) (lf 3539301) (lf 3539301)))))) (node (node (node (node (node (lf 90117) (lf 3359083) (lf 1071957876451164182) (lf 90117)) (node (lf 6510092321) (lf 810742498040643628) (lf 6510092321) (lf 6510092321)) (node (lf 97926681079912863791333380) (lf 123153356243040) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1108016365720846502) (lf 16443228240) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 221195) (lf 918828891312324652) (lf 792723701350400036) (lf 221195)) (node (lf 12416508069) (lf 981883680853753908) (lf 12416508069) (lf 12416508069)) (node (lf 99739700883462732043010058) (lf 134702523580428) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 958547) (lf 7231799291609604079624) (lf 958547) (lf 958547))) (node (node (lf 5436088337) (lf 102263910498362) (lf 972888582535184458) (lf 5436088337)) (node (lf 11745452199) (lf 981886980462428218) (lf 11745452199) (lf 11745452199)) (node (lf 14698569875) (lf 765696606900404250) (lf 14698569875) (lf 14698569875)) (node (lf 3260681) (lf 5682272791614206427148) (lf 3260681) (lf 3260681))) (node (node (lf 32437539397651) (lf 1080990363466727526) (lf 32437539397651) (lf 32437539397651)) (node (lf 170427993604118) (lf 1026930674257133640) (lf 170427993604118) (lf 170427993604118)) (node (lf 6510338079) (lf 1103489671985922086) (lf 6510338079) (lf 6510338079)) (node (lf 3440955) (lf 6493947549655459119124) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1138823) (lf 3424627) (lf 8191327228716233981974) (lf 1138823)) (node (lf 2617548835) (lf 8043699245025388494892) (lf 2617548835) (lf 2617548835)) (node (lf 1630279) (lf 1103464381204840456) (lf 1630279) (lf 1630279)) (node (lf 13282196226605860044872) (lf 138001997496390) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 81000834017453136398098442) (lf 837768496066019380) (lf 1071957877524906022) (lf 81000834017453136398098442)) (node (lf 58826892337187) (lf 8855464075059188760628) (lf 58826892337187) (lf 58826892337187)) (node (lf 44535388872717) (lf 1103473178103300116) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056371) (lf 7305676339897124077576) (lf 2056371) (lf 2056371))) (node (node (lf 10403111059) (lf 112159246417996) (lf 118760007204944) (lf 10403111059)) (node (lf 11216124835161333661712) (lf 8412616123096857378880) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1540282755513466902) (lf 1130493677161185312) (lf 1540282755513466902) (lf 1540282755513466902)) (node (lf 3424537) (lf 855771899526119436) (lf 3424537) (lf 3424537))) (node (node (lf 120409073868947) (lf 774704904928591900) (lf 120409073868947) (lf 120409073868947)) (node (lf 9224227823600260169882) (lf 8412724216084984234060) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1585320401457315872) (lf 138001461362730) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3211591) (lf 828755799856988180) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1409392645) (lf 3506557) (lf 104465953931290) (lf 1409392645)) (node (lf 29140078338053) (lf 8412724198492798189612) (lf 29140078338053) (lf 29140078338053)) (node (lf 57729259987013) (lf 134702926200840) (lf 57729259987013) (lf 57729259987013)) (node (lf 1957999) (lf 138003608223824) (lf 1957999) (lf 1957999))) (node (node (lf 647185) (lf 98963160465419) (lf 909820588586516522) (lf 647185)) (node (lf 26941055131685) (lf 112155823800374) (lf 26941055131685) (lf 26941055131685)) (node (lf 6376005711) (lf 1103512760522489876) (lf 6376005711) (lf 6376005711)) (node (lf 2056411) (lf 7453367386077380771848) (lf 2056411) (lf 2056411))) (node (node (lf 46732801187861) (lf 126450682986507) (lf 8781560015069509140550) (lf 46732801187861)) (node (lf 132504104607889) (lf 1026926275271098432) (lf 132504104607889) (lf 132504104607889)) (node (lf 5973385289) (lf 1103500666699710496) (lf 5973385289) (lf 5973385289)) (node (lf 3227941) (lf 8781415867995595816972) (lf 3227941) (lf 3227941))) (node (node (lf 88521223397517) (lf 837755300651417628) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691323553) (lf 1026943867054456916) (lf 106115691323553) (lf 106115691323553)) (node (lf 15504023779) (lf 138001461411888) (lf 15504023779) (lf 15504023779)) (node (lf 3342673) (lf 891794097059708948) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1105927) (lf 85770967351324) (lf 104464342908960) (lf 1105927)) (node (lf 15369281669) (lf 837768494790950964) (lf 15369281669) (lf 15369281669)) (node (lf 57729796874249) (lf 1130534357481406472) (lf 57729796874249) (lf 57729796874249)) (node (lf 131407076245678) (lf 7305541231908302716936) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1302663) (lf 126453166161974) (lf 12752191568) (lf 1302663)) (node (lf 792728653582860428) (lf 126451891093558) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 62128917192781) (lf 1103489670912180246) (lf 62128917192781) (lf 62128917192781)) (node (lf 3252619) (lf 5682263784414951669772) (lf 3252619) (lf 3252619))) (node (node (lf 10604437638) (lf 119856096542810) (lf 10604437638) (lf 10604437638)) (node (lf 29140480991253) (lf 1026930672914825288) (lf 29140480991253) (lf 29140480991253)) (node (lf 1558297154224275482) (lf 1130512369127571492) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3244337) (lf 909804097522712588) (lf 3244337) (lf 3244337))) (node (node (lf 10805829783) (lf 981870488727535644) (lf 10805829783) (lf 10805829783)) (node (lf 14161584323) (lf 1008926170412744794) (lf 14161584323) (lf 14161584323)) (node (lf 9003074083391570215076) (lf 134703329247300) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3490139) (lf 6272631657866327261206) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 286727) (lf 3506539) (lf 7305793441184017317910) (lf 286727)) (node (lf 123708011454623) (lf 94566053494828) (lf 123708011454623) (lf 123708011454623)) (node (lf 125907571876035) (lf 1080989262411546724) (lf 125907571876035) (lf 125907571876035)) (node (lf 9076870067985174806694) (lf 16443228264) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1269899) (lf 981879282806915079) (lf 1071961175925571620) (lf 1269899)) (node (lf 12416508041) (lf 98963160727604) (lf 12416508041) (lf 12416508041)) (node (lf 120410416455883) (lf 1103489670241091596) (lf 120410416455883) (lf 120410416455883)) (node (lf 1666395640378834994) (lf 8191029983444245594120) (lf 1666395640378834994) (lf 1666395640378834994))) (node (node (lf 11879456909) (lf 1026926277217255488) (lf 118759604682840) (lf 11879456909)) (node (lf 16040452263) (lf 1008908579166224442) (lf 16040452263) (lf 16040452263)) (node (lf 48933972254741) (lf 138001058578458) (lf 48933972254741) (lf 48933972254741)) (node (lf 3195149) (lf 7231799293808627335180) (lf 3195149) (lf 3195149))) (node (node (lf 85231410240267290920763402) (lf 131950455947370) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 32439015923739) (lf 109959216709704) (lf 32439015923739) (lf 32439015923739)) (node (lf 123160269373646) (lf 134701315129382) (lf 123160269373646) (lf 123160269373646)) (node (lf 3350935) (lf 828750302298767380) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204363) (lf 3408249) (lf 6125039693076896153626) (lf 1204363)) (node (lf 2886000675) (lf 918828889097732140) (lf 2886000675) (lf 2886000675)) (node (lf 113812943986883) (lf 1103469878763061256) (lf 113812943986883) (lf 113812943986883)) (node (lf 61030076604459) (lf 134703462809670) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 112711552868493) (lf 918833289358835764) (lf 7453376409769309945894) (lf 112711552868493)) (node (lf 90068884478223274941366282) (lf 1080962874132480052) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1495239061920055308) (lf 134702523645972) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 9224480056518695862450) (lf 104465953783816) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14161240211) (lf 1080976068271767563) (lf 130854635290728) (lf 14161240211)) (node (lf 12953460911) (lf 918839885153534016) (lf 12953460911) (lf 12953460911)) (node (lf 5973385289) (lf 1103478676466827296) (lf 5973385289) (lf 5973385289)) (node (lf 3195163) (lf 738667311682322444) (lf 3195163) (lf 3195163))) (node (node (lf 8043618171440365453450) (lf 8412526031313100505116) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 105565935583406) (lf 1026932872340865100) (lf 105565935583406) (lf 105565935583406)) (node (lf 15101313240) (lf 1130512369530224682) (lf 15101313240) (lf 15101313240)) (node (lf 3162443) (lf 104465953882132) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630683653) (lf 3408255) (lf 6272631663363885400096) (lf 4630683653)) (node (lf 10773348923200854310916) (lf 1026915281094344748) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535120453641) (lf 1130512367248523272) (lf 44535120453641) (lf 44535120453641)) (node (lf 7584211047) (lf 138004682096720) (lf 7584211047) (lf 7584211047))) (node (node (lf 385055) (lf 98965107179572) (lf 104465954111536) (lf 385055)) (node (lf 1351106279510458380) (lf 125351037141046) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 7449731147) (lf 1103469879702585366) (lf 7449731147) (lf 7449731147)) (node (lf 2007277) (lf 891787498379329544) (lf 2007277) (lf 2007277))) (node (node (lf 810733704834072708) (lf 131948912214027) (lf 1071965570347958342) (lf 810733704834072708)) (node (lf 3959857203) (lf 8855473088855513284672) (lf 3959857203) (lf 3959857203)) (node (lf 8120967257) (lf 1103512761327796256) (lf 8120967257) (lf 8120967257)) (node (lf 3309863) (lf 104465953816588) (lf 3309863) (lf 3309863))) (node (node (lf 87971467575444) (lf 8855337961075482624028) (lf 87971467575444) (lf 87971467575444)) (node (lf 106115624206496) (lf 123153356161108) (lf 106115624206496) (lf 106115624206496)) (node (lf 15504007331) (lf 1103492971191943216) (lf 15504007331) (lf 15504007331)) (node (lf 3473749) (lf 81370840432660) (lf 3473749) (lf 3473749)))) (node (node (node (lf 581639) (lf 85770967531548) (lf 7969876233336327274528) (lf 581639)) (node (lf 125906229436549) (lf 900818887158333492) (lf 125906229436549) (lf 125906229436549)) (node (lf 119310502125705) (lf 1103464381473275916) (lf 119310502125705) (lf 119310502125705)) (node (lf 62129856716849) (lf 5903624711100845686792) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1695903) (lf 8053506055) (lf 130854635896942) (lf 1695903)) (node (lf 1062946280693858444) (lf 8043645209526441345082) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 101553901350691461298487312) (lf 1130514567211335702) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3318163) (lf 6272559594774731063308) (lf 3318163) (lf 3318163))) (node (node (lf 2214780937) (lf 123154362990688) (lf 2214780937) (lf 2214780937)) (node (lf 1387172460461588500) (lf 109959216529480) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 122610245066907) (lf 1130525563267301412) (lf 122610245066907) (lf 122610245066907)) (node (lf 3375413) (lf 6051207677487115059220) (lf 3375413) (lf 3375413))) (node (node (lf 12819095707) (lf 1026906484061798428) (lf 12819095707) (lf 12819095707)) (node (lf 15235342531) (lf 8855464095949909688410) (lf 15235342531) (lf 15235342531)) (node (lf 61029942616103) (lf 138002266783818) (lf 61029942616103) (lf 61029942616103)) (node (lf 3490145) (lf 828753600967917590) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 548883) (lf 3309935) (lf 882787997316579350) (lf 548883)) (node (lf 123708011454609) (lf 864785692092792876) (lf 123708011454609) (lf 123708011454609)) (node (lf 125907571875973) (lf 126451891126374) (lf 125907571875973) (lf 125907571875973)) (node (lf 66528037642343) (lf 138004682752110) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 24740957921293) (lf 94565113888779) (lf 104465954029606) (lf 24740957921293)) (node (lf 12416589961) (lf 8412697181293080428596) (lf 12416589961) (lf 12416589961)) (node (lf 927853687049044106) (lf 1103500665357533196) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007251) (lf 6493974564656153624584) (lf 2007251) (lf 2007251))) (node (node (lf 792721505079361672) (lf 105561169854475) (lf 972885284402954308) (lf 792721505079361672)) (node (lf 35737416622125) (lf 8855473085556978401338) (lf 35737416622125) (lf 35737416622125)) (node (lf 12544308434414017740820) (lf 1103492969715548186) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3326221) (lf 6051225687487578062860) (lf 3326221) (lf 3326221))) (node (node (lf 87421711769747) (lf 9329115242) (lf 87421711769747) (lf 87421711769747)) (node (lf 1414162721943142426) (lf 1026932871938080844) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123160269275294) (lf 1130525563401519142) (lf 123160269275294) (lf 123160269275294)) (node (lf 3473729) (lf 8191075026037589147668) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1597587) (lf 3539321) (lf 6272631660065350516762) (lf 1597587)) (node (lf 12013838499) (lf 1008900880974118956) (lf 12013838499) (lf 12013838499)) (node (lf 927851487757353094) (lf 1103473177297993736) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1630361895557480490) (lf 134703731048522) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 112711552966797) (lf 981883680853491723) (lf 104465954062378) (lf 112711552966797)) (node (lf 102815948431523) (lf 102262634922038) (lf 102815948431523) (lf 102815948431523)) (node (lf 130305886822541) (lf 1103489670777962516) (lf 130305886822541) (lf 130305886822541)) (node (lf 958549) (lf 972878683709308936) (lf 958549) (lf 958549))) (node (node (lf 5704425491) (lf 119855827861588) (lf 891820485338775620) (lf 5704425491)) (node (lf 11879686289) (lf 1035933474257272896) (lf 11879686289) (lf 11879686289)) (node (lf 8120967257) (lf 134702926397472) (lf 8120967257) (lf 8120967257)) (node (lf 3375389) (lf 828755799320117260) (lf 3375389) (lf 3375389))) (node (node (lf 18143888236557) (lf 810733702887145500) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015844126878) (lf 1035940072535146572) (lf 105015844126878) (lf 105015844126878)) (node (lf 15101264032) (lf 1130525563669954602) (lf 15101264032) (lf 15101264032)) (node (lf 3457357) (lf 882809990501924884) (lf 3457357) (lf 3457357)))) (node (node (node (lf 11074084997) (lf 3539327) (lf 855780696961450016) (lf 11074084997)) (node (lf 15369281699) (lf 1080958476085968940) (lf 15369281699) (lf 15369281699)) (node (lf 48933703852101) (lf 137997836746760) (lf 48933703852101) (lf 48933703852101)) (node (lf 110620845065368920025317422) (lf 134705073422430) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1187979) (lf 109960223064118) (lf 972881984928546864) (lf 1187979)) (node (lf 97318390292621) (lf 1026943867054456886) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893198023) (lf 1103473178237517846) (lf 13893198023) (lf 13893198023)) (node (lf 3129438) (lf 8781541966586139164680) (lf 3129438) (lf 3129438))) (node (node (lf 810733704834072708) (lf 9329115220) (lf 1071965570348154950) (lf 810733704834072708)) (node (lf 3959840787) (lf 1080969471739166784) (lf 3959840787) (lf 3959840787)) (node (lf 1835225) (lf 1103475378200330276) (lf 1835225) (lf 1835225)) (node (lf 3244331) (lf 972878683977744396) (lf 3244331) (lf 3244331))) (node (node (lf 1302559) (lf 918820093944234012) (lf 1302559) (lf 1302559)) (node (lf 4765294659) (lf 125352379449428) (lf 4765294659) (lf 4765294659)) (node (lf 57731139018789) (lf 1103500667773452336) (lf 57731139018789) (lf 57731139018789)) (node (lf 3408215) (lf 6272586621870053474326) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1630343) (lf 85771236081692) (lf 1071944679627227168) (lf 1630343)) (node (lf 56628540203047) (lf 900818889574252596) (lf 56628540203047) (lf 56628540203047)) (node (lf 110514207752328) (lf 1103472078054785036) (lf 110514207752328) (lf 110514207752328)) (node (lf 1657386792661942320) (lf 7305577260705321746440) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1140957193) (lf 102263910203450) (lf 999906881764573252) (lf 1140957193)) (node (lf 7449485359) (lf 918836585679126586) (lf 7449485359) (lf 7449485359)) (node (lf 696403) (lf 1130525562327777302) (lf 696403) (lf 696403)) (node (lf 3449251) (lf 7231790286609372577804) (lf 3449251) (lf 3449251))) (node (node (lf 5972959253) (lf 125351439925259) (lf 5972959253) (lf 5972959253)) (node (lf 101716973625493) (lf 981894677983346760) (lf 101716973625493) (lf 101716973625493)) (node (lf 1126021967331803290) (lf 1130534359360454692) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3506485) (lf 855766402504769556) (lf 3506485) (lf 3506485))) (node (node (lf 14966841503) (lf 1035913684256079900) (lf 14966841503) (lf 14966841503)) (node (lf 1613893) (lf 1035947769116541018) (lf 1613893) (lf 1613893)) (node (lf 131407143526599) (lf 134705074077790) (lf 131407143526599) (lf 131407143526599)) (node (lf 3424613) (lf 7969741119849947774998) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1138821) (lf 3457393) (lf 891795196571336726) (lf 1138821)) (node (lf 8265006124671624773776) (lf 7527172396562072010796) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 8412634141899923931268) (lf 16845881461) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129454227529) (lf 1103500669115629636) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 42334217805837) (lf 94566053412875) (lf 101166210482214) (lf 42334217805837)) (node (lf 101166882275464) (lf 1008905279691817012) (lf 101166882275464) (lf 101166882275464)) (node (lf 1679437) (lf 1103464382010146836) (lf 1679437) (lf 1679437)) (node (lf 2023635) (lf 7969714090555602108424) (lf 2023635) (lf 2023635))) (node (node (lf 10134659219) (lf 1026930672914726923) (lf 972886383914582086) (lf 10134659219)) (node (lf 62126769446929) (lf 1080966173204283450) (lf 62126769446929) (lf 62126769446929)) (node (lf 5973270551) (lf 134700510019610) (lf 5973270551) (lf 5973270551)) (node (lf 3260687) (lf 7305604284502109274124) (lf 3260687) (lf 3260687))) (node (node (lf 120407060603027) (lf 6641602571436743295004) (lf 120407060603027) (lf 120407060603027)) (node (lf 1126004372998078634) (lf 112158239785036) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 53332690018337) (lf 1130534359494672422) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195205) (lf 738671709728833556) (lf 3195205) (lf 3195205)))) (node (node (node (lf 872488965) (lf 3391869) (lf 7231889373497756303386) (lf 872488965)) (node (lf 15235113123) (lf 1080958476085788716) (lf 15235113123) (lf 15235113123)) (node (lf 1035941177349128326) (lf 1103478674856214536) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906676941) (lf 134703731245130) (lf 15906676941) (lf 15906676941))) (node (node (lf 7527046286980976582794) (lf 1026919680147488820) (lf 972881984525893674) (lf 7527046286980976582794)) (node (lf 837765199746654346) (lf 1008916274136809526) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 129756131000460) (lf 1130522263658627092) (lf 129756131000460) (lf 129756131000460)) (node (lf 2023654) (lf 104462732099592) (lf 2023654) (lf 2023654))) (node (node (lf 5704491029) (lf 123151745449995) (lf 107759119499332) (lf 5704491029)) (node (lf 132503030833297) (lf 981890278997311552) (lf 132503030833297) (lf 132503030833297)) (node (lf 53332287332425) (lf 1130512368859136032) (lf 53332287332425) (lf 53332287332425)) (node (lf 3178785) (lf 765688907835981836) (lf 3178785) (lf 3178785))) (node (node (lf 1279039888305635340) (lf 8264979100320919928860) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 175926222913568) (lf 1008926169741606996) (lf 175926222913568) (lf 175926222913568)) (node (lf 7181492323) (lf 134702523875376) (lf 7181492323) (lf 7181492323)) (node (lf 3211601) (lf 7453367392674450538516) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13221601413) (lf 810733703893778460) (lf 101165808025632) (lf 13221601413)) (node (lf 11611185285) (lf 98964100005940) (lf 11611185285) (lf 11611185285)) (node (lf 48933166948361) (lf 1130525561388253192) (lf 48933166948361) (lf 48933166948361)) (node (lf 131957436235950) (lf 134706147213416) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1695889) (lf 9328820278) (lf 972874283515314224) (lf 1695889)) (node (lf 130303739125901) (lf 1080989262411497526) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040714439) (lf 1130500273559961622) (lf 16040714439) (lf 16040714439)) (node (lf 3187075) (lf 8191327221019652587528) (lf 3187075) (lf 3187075))) (node (node (lf 450583) (lf 119856096428122) (lf 130849266532432) (lf 450583)) (node (lf 12550824099) (lf 8855355999663247949896) (lf 12550824099) (lf 12550824099)) (node (lf 1794139) (lf 138001058660388) (lf 1794139) (lf 1794139)) (node (lf 3506477) (lf 104463000731660) (lf 3506477) (lf 3506477))) (node (node (lf 2080595991) (lf 1080949679992766492) (lf 2080595991) (lf 2080595991)) (node (lf 5570650179) (lf 8053932116) (lf 5570650179) (lf 5570650179)) (node (lf 125909316706469) (lf 1103512762401538096) (lf 125909316706469) (lf 125909316706469)) (node (lf 3359067) (lf 7305631311597431685142) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13490069641) (lf 837764092583575563) (lf 7969759141945038684196) (lf 13490069641)) (node (lf 15503515811) (lf 8412634130898297126964) (lf 15503515811) (lf 15503515811)) (node (lf 50032947060803) (lf 1103475376589717516) (lf 50032947060803) (lf 50032947060803)) (node (lf 132507124990128) (lf 5903633718300100444168) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 2214731785) (lf 102263910383674) (lf 999907981276201030) (lf 2214731785)) (node (lf 11879702699) (lf 102261695610938) (lf 11879702699) (lf 11879702699)) (node (lf 745555) (lf 1130534358420930582) (lf 745555) (lf 745555)) (node (lf 3383707) (lf 7969660049559096819724) (lf 3383707) (lf 3383707))) (node (node (lf 1261056275651919880) (lf 125353386246244) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1098979476296204436) (lf 1008916275747618888) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 6510338139) (lf 134702523793446) (lf 6510338139) (lf 6510338139)) (node (lf 3424567) (lf 7969669061156398088212) (lf 3424567) (lf 3424567))) (node (node (lf 4362346525) (lf 7527082324569524437036) (lf 4362346525) (lf 4362346525)) (node (lf 55531042054213) (lf 1026943867457142880) (lf 55531042054213) (lf 55531042054213)) (node (lf 135805726941351) (lf 138004682702958) (lf 135805726941351) (lf 135805726941351)) (node (lf 3178857) (lf 909828289865531414) (lf 3178857) (lf 3178857)))))) (node (node (node (node (node (lf 155653) (lf 3391851) (lf 891817189890899990) (lf 155653)) (node (lf 87046201075363972919820304) (lf 810742498980167724) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 97926681115941660810297348) (lf 1080987063925211232) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1071983720075411622) (lf 16845881424) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 352267) (lf 94567060373548) (lf 104465954013220) (lf 352267)) (node (lf 11208532105) (lf 1008905279020630068) (lf 11208532105) (lf 11208532105)) (node (lf 99740291233317385855918090) (lf 138001058463756) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 811091) (lf 7305586267904576503816) (lf 811091) (lf 811091))) (node (node (lf 5436219409) (lf 900825487650652224) (lf 118759604551760) (lf 5436219409)) (node (lf 12819226795) (lf 981886981401952314) (lf 12819226795) (lf 12819226795)) (node (lf 119860928987282) (lf 1130496975293464602) (lf 119860928987282) (lf 119860928987282)) (node (lf 3293449) (lf 6051207673089068548108) (lf 3293449) (lf 3293449))) (node (node (lf 50029725442067) (lf 1080990361923141643) (lf 50029725442067) (lf 50029725442067)) (node (lf 12953526453) (lf 8855473093253559795784) (lf 12953526453) (lf 12953526453)) (node (lf 778331) (lf 1103490771497566246) (lf 778331) (lf 778331)) (node (lf 3473723) (lf 855768601528057876) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1204359) (lf 3506547) (lf 972859989864153110) (lf 1204359)) (node (lf 2885984291) (lf 8265060173910305767468) (lf 2885984291) (lf 2885984291)) (node (lf 6912794691) (lf 1130485978969063432) (lf 6912794691) (lf 6912794691)) (node (lf 13282196226605860028488) (lf 1103500669249847366) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 86321394720901) (lf 864790093561856052) (lf 882809991709884454) (lf 86321394720901)) (node (lf 58827831877675) (lf 1026919679140855860) (lf 58827831877675) (lf 58827831877675)) (node (lf 1495239061920104516) (lf 1130494775867523092) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1859795) (lf 7453250292487068925960) (lf 1859795) (lf 1859795))) (node (node (lf 12013723795) (lf 1008918475777507404) (lf 12751536208) (lf 12013723795)) (node (lf 11879702701) (lf 8855337980866691924032) (lf 11879702701) (lf 11879702701)) (node (lf 1540279456575832086) (lf 1103473178908606496) (lf 1540279456575832086) (lf 1540279456575832086)) (node (lf 3490073) (lf 6272631652368769122316) (lf 3490073) (lf 3490073))) (node (node (lf 6862900449933387776138) (lf 774704905868115996) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115691405487) (lf 1008918473831350348) (lf 106115691405487) (lf 106115691405487)) (node (lf 1585320401457250336) (lf 1103489672254357546) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3227975) (lf 855777397621211156) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2483134469) (lf 3539325) (lf 882806692369694746) (lf 2483134469)) (node (lf 55528894341157) (lf 1008900882584829996) (lf 55528894341157) (lf 55528894341157)) (node (lf 40136939708425) (lf 138001461084168) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856929895) (lf 16442523728) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 385035) (lf 98965375500340) (lf 8191264189316566958122) (lf 385035)) (node (lf 26941055131661) (lf 112157300195382) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449747535) (lf 1130534358286712852) (lf 7449747535) (lf 7449747535)) (node (lf 2056379) (lf 882780299124572168) (lf 2056379) (lf 2056379))) (node (node (lf 46732801122309) (lf 9060565076) (lf 972886377069412422) (lf 46732801122309)) (node (lf 8855301943827497320592) (lf 8855464081656258527296) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 8120901717) (lf 1130525562998865952) (lf 8120901717) (lf 8120901717)) (node (lf 3162407) (lf 7453277316283856453644) (lf 3162407) (lf 3162407))) (node (node (lf 86322065875085) (lf 8412580074508629049372) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115288670369) (lf 1035951066443415636) (lf 106115288670369) (lf 106115288670369)) (node (lf 15369789635) (lf 1103489672657010736) (lf 15369789635) (lf 15369789635)) (node (lf 3375445) (lf 909808493958610964) (lf 3375445) (lf 3375445)))) (node (node (node (lf 73735) (lf 85771235786780) (lf 1071961175657136160) (lf 73735)) (node (lf 99517413499013) (lf 864790090139303988) (lf 99517413499013) (lf 99517413499013)) (node (lf 57730333745161) (lf 666609718516678668) (lf 57730333745161) (lf 57730333745161)) (node (lf 1974385) (lf 7453115184498247565320) (lf 1974385) (lf 1974385))) (node (node (lf 1433735) (lf 9329000502) (lf 118760007991384) (lf 1433735)) (node (lf 1062946280693907620) (lf 8053932086) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 62128917192777) (lf 1130511268676403222) (lf 62128917192777) (lf 62128917192777)) (node (lf 3260675) (lf 5903624713299868942348) (lf 3260675) (lf 3260675))) (node (node (lf 2214780949) (lf 1026943867054456843) (lf 2214780949) (lf 2214780949)) (node (lf 1387172460461703204) (lf 1035937872303784008) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1558297154224209946) (lf 1130514568150859812) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3260721) (lf 8781559983183671934988) (lf 3260721) (lf 3260721))) (node (node (lf 12819112095) (lf 8412724189696705167388) (lf 12819112095) (lf 12819112095)) (node (lf 15235326147) (lf 8855446081551400173658) (lf 15235326147) (lf 15235326147)) (node (lf 1099008066820014244) (lf 134703463465030) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3318163) (lf 6493992586751244533782) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548871) (lf 3539307) (lf 7453367393773962166294) (lf 548871)) (node (lf 106113677893777) (lf 8043618180232095678508) (lf 106113677893777) (lf 106113677893777)) (node (lf 125907840311491) (lf 125352379498596) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129454243941) (lf 16845881448) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1400971) (lf 981879286095626284) (lf 8191327236412815376420) (lf 1400971)) (node (lf 12416589989) (lf 1080962874132299828) (lf 12416589989) (lf 12416589989)) (node (lf 120410282221763) (lf 1103490769752735756) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023669) (lf 675614717875765256) (lf 2023669) (lf 2023669))) (node (node (lf 10805715081) (lf 1035933476472012864) (lf 1071975470918910040) (lf 10805715081)) (node (lf 16040583343) (lf 8855464078357723643962) (lf 16040583343) (lf 16040583343)) (node (lf 12544308436063486623812) (lf 138001461231642) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3244301) (lf 7453160222693544607756) (lf 3244301) (lf 3244301))) (node (node (lf 85232590831888008332066826) (lf 131948912394251) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 172627285393450) (lf 1080973869785677896) (lf 172627285393450) (lf 172627285393450)) (node (lf 1008928926708908190) (lf 137999850012710) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3375425) (lf 855771900062990356) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1335435) (lf 3424633) (lf 6272613645666841002010) (lf 1335435)) (node (lf 3422871587) (lf 8855355984270085161004) (lf 3422871587) (lf 3422871587)) (node (lf 127007083520195) (lf 1130491476527284232) (lf 127007083520195) (lf 127007083520195)) (node (lf 1630363545429098570) (lf 138001997692998) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 95118293049477) (lf 98965106884660) (lf 8781559997477323096102) (lf 95118293049477)) (node (lf 90068884532267569981440010) (lf 98964100431924) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130305886871749) (lf 138001058529300) (lf 130305886871749) (lf 130305886871749)) (node (lf 2007157) (lf 882806691161735176) (lf 2007157) (lf 2007157))) (node (node (lf 7748434236364146507923) (lf 1080976070084001868) (lf 891820483728162884) (lf 7748434236364146507923)) (node (lf 16174686383) (lf 981890277923520576) (lf 16174686383) (lf 16174686383)) (node (lf 8120901717) (lf 1130500274231050272) (lf 8120901717) (lf 8120901717)) (node (lf 3244315) (lf 8781388846397831544844) (lf 3244315) (lf 3244315))) (node (node (lf 8043618172539877081226) (lf 8486313007608072929308) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105565935583390) (lf 8855464088253328293964) (lf 105565935583390) (lf 105565935583390)) (node (lf 123709958062240) (lf 1130514568553513002) (lf 123709958062240) (lf 123709958062240)) (node (lf 3195211) (lf 891813891221798932) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630814725) (lf 3441023) (lf 828753601639006240) (lf 4630814725)) (node (lf 10773348927598900822020) (lf 1035922479409578028) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57730333745223) (lf 1103492968507588616) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449960551) (lf 1103503968992739416) (lf 7449960551) (lf 7449960551))) (node (node (lf 647199) (lf 98964099989515) (lf 101166881570864) (lf 647199)) (node (lf 1351104630041640972) (lf 7114227766) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6375989319) (lf 1130491477466808342) (lf 6375989319) (lf 6375989319)) (node (lf 16779215084) (lf 7969885227341442498568) (lf 16779215084) (lf 16779215084))) (node (node (lf 85771907383428) (lf 131950724382804) (lf 8191327255104513048646) (lf 85771907383428)) (node (lf 3959873587) (lf 1035933475465379904) (lf 3959873587) (lf 3959873587)) (node (lf 8120901705) (lf 1130534359092019232) (lf 8120901705) (lf 8120901705)) (node (lf 3326247) (lf 882806691430170636) (lf 3326247) (lf 3326247))) (node (node (lf 87971467575436) (lf 900805695434719260) (lf 87971467575436) (lf 87971467575436)) (node (lf 869299194036617376) (lf 1035953265466703956) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1035953273856082082) (lf 1130514568956166192) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3490133) (lf 8191327227616722354196) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1122439) (lf 85771235967004) (lf 8191237162221244547104) (lf 1122439)) (node (lf 8412526040113556504708) (lf 8265042163909842763828) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 119310502109321) (lf 1130485979237498892) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129454063665) (lf 6493920521460625080328) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1695919) (lf 9060679734) (lf 909834889216999492) (lf 1695919)) (node (lf 1433647) (lf 864793391090106426) (lf 1433647) (lf 1433647)) (node (lf 101553901350691461298454544) (lf 134700241387542) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3326211) (lf 6493920523659648335884) (lf 3326211) (lf 3326211))) (node (node (lf 5972959255) (lf 123153356161035) (lf 5972959255) (lf 5972959255)) (node (lf 101716973740197) (lf 8265123239698251857992) (lf 101716973740197) (lf 101716973740197)) (node (lf 122610245001371) (lf 134701181108260) (lf 122610245001371) (lf 122610245001371)) (node (lf 3391797) (lf 6272568606372032331796) (lf 3391797) (lf 3391797))) (node (node (lf 14966579355) (lf 8855464061865049227292) (lf 14966579355) (lf 14966579355)) (node (lf 14161633475) (lf 1026940569861783642) (lf 14161633475) (lf 14161633475)) (node (lf 57731273252903) (lf 16443179088) (lf 57731273252903) (lf 57731273252903)) (node (lf 3514795) (lf 855775198732140566) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548899) (lf 3342703) (lf 891795194960723990) (lf 548899)) (node (lf 864779649745649808) (lf 8043645201829859950636) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 125907840311429) (lf 1080990362460094566) (lf 125907840311429) (lf 125907840311429)) (node (lf 62129454243913) (lf 1103490773510832196) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 42334217707533) (lf 94567328989228) (lf 882806693175001126) (lf 42334217707533)) (node (lf 101166882275492) (lf 981883681927544884) (lf 101166882275492) (lf 101166882275492)) (node (lf 981897982156300426) (lf 134699570495500) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2007219) (lf 828750301493461000) (lf 2007219) (lf 2007219))) (node (node (lf 1204243) (lf 105562445381696) (lf 999906882167226436) (lf 1204243)) (node (lf 62126769446959) (lf 1035930176930496570) (lf 62126769446959) (lf 62126769446959)) (node (lf 12544308436063486509076) (lf 1130514567479771162) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3162383) (lf 6125012663782550487052) (lf 3162383) (lf 3162383))) (node (node (lf 102815008792731) (lf 131950456012912) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015911276715) (lf 1035940071327039564) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610177917086) (lf 134701315325990) (lf 122610177917086) (lf 122610177917086)) (node (lf 3522881) (lf 720657311219318804) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597603) (lf 3187075) (lf 6493992588950267789338) (lf 1597603)) (node (lf 15235063971) (lf 1026915279752036396) (lf 15235063971) (lf 15235063971)) (node (lf 8486430125394151096454) (lf 1130494775062216712) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175177957) (lf 138002265931850) (lf 16175177957) (lf 16175177957))) (node (node (lf 6346382602072256233604) (lf 1008905281637974068) (lf 972878685991010346) (lf 6346382602072256233604)) (node (lf 102816082649251) (lf 105558753935414) (lf 102816082649251) (lf 102816082649251)) (node (lf 129756131049668) (lf 1103490770289606676) (lf 129756131049668) (lf 129756131049668)) (node (lf 958517) (lf 999900281473581064) (lf 958517) (lf 958517))) (node (node (lf 46731190509587) (lf 119852807913483) (lf 7969903274725300846660) (lf 46731190509587)) (node (lf 16174686381) (lf 105560230494272) (lf 16174686381) (lf 16174686381)) (node (lf 794713) (lf 138001461280800) (lf 794713) (lf 794713)) (node (lf 3473693) (lf 7231889365801174908940) (lf 3473693) (lf 3473693))) (node (node (lf 15944730714125) (lf 85767544553500) (lf 15944730714125) (lf 15944730714125)) (node (lf 1581121) (lf 1080976068272013388) (lf 1581121) (lf 1581121)) (node (lf 1859683) (lf 134701583761450) (lf 1859683) (lf 1859683)) (node (lf 3490125) (lf 891817189756682260) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13221568645) (lf 9328574471) (lf 104465953980448) (lf 13221568645)) (node (lf 125905692565667) (lf 94566053920812) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729796874309) (lf 1103500665089097736) (lf 57729796874309) (lf 57729796874309)) (node (lf 132507192058063) (lf 138003608305758) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1187975) (lf 112159514787894) (lf 104465416650800) (lf 1187975)) (node (lf 130304007577771) (lf 123152416636982) (lf 130304007577771) (lf 130304007577771)) (node (lf 14966972619) (lf 1130494776001740822) (lf 14966972619) (lf 14966972619)) (node (lf 25636487262) (lf 909801896888844296) (lf 25636487262) (lf 25636487262))) (node (node (lf 98966516703364) (lf 1008926172358901850) (lf 8191327257303536304202) (lf 98966516703364)) (node (lf 12550840499) (lf 8043699260418551283784) (lf 12550840499) (lf 12550840499)) (node (lf 1777864) (lf 1130496975964553252) (lf 1777864) (lf 1777864)) (node (lf 3309867) (lf 1071957875780075532) (lf 3309867) (lf 3309867))) (node (node (lf 2214846491) (lf 1026906483659014172) (lf 2214846491) (lf 2214846491)) (node (lf 5033730115) (lf 1080990361923141716) (lf 5033730115) (lf 5033730115)) (node (lf 13134604255219359170628) (lf 1130525564072607792) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3424599) (lf 6125039690877872898070) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1122313) (lf 810742494416699403) (lf 828753601907441700) (lf 1122313)) (node (lf 10846928735012479320070) (lf 918833285667848244) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 118760746303624) (lf 1130493675819008012) (lf 118760746303624) (lf 118760746303624)) (node (lf 132507192107185) (lf 666607517010395144) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 2214731789) (lf 1008908580441292858) (lf 107764488405060) (lf 2214731789)) (node (lf 3154468903) (lf 918836586618650682) (lf 3154468903) (lf 3154468903)) (node (lf 6107603027) (lf 134700241584150) (lf 6107603027) (lf 6107603027)) (node (lf 3482023) (lf 7305577262904345001996) (lf 3482023) (lf 3482023))) (node (node (lf 5972860937) (lf 1080989263955099748) (lf 5972860937) (lf 5972860937)) (node (lf 1098979476296319140) (lf 8486511190180933402696) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1126020317460381850) (lf 1130496976098770982) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3522869) (lf 7231799298206673846292) (lf 3522869) (lf 3522869))) (node (node (lf 8191210140627843104918) (lf 1080949679992946716) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 46734412128323) (lf 1080983764853407834) (lf 46734412128323) (lf 46734412128323)) (node (lf 131407143526567) (lf 138003608961118) (lf 131407143526567) (lf 131407143526567)) (node (lf 3457381) (lf 6494019608349008805910) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 909809593470238742) (lf 1204357)) (node (lf 1008911880453079184) (lf 8043681230626878980140) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1026930679425286276) (lf 1103458883646619656) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66527500738633) (lf 134703328591940) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 80999653353768227677749252) (lf 94567329103916) (lf 972878685722574886) (lf 80999653353768227677749252)) (node (lf 101166882259080) (lf 1008905280631341108) (lf 101166882259080) (lf 101166882259080)) (node (lf 44535388921925) (lf 1130485979774369812) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023603) (lf 720650714149552136) (lf 2023603) (lf 2023603))) (node (node (lf 10403094675) (lf 1035937874518523976) (lf 108864402686022) (lf 10403094675)) (node (lf 11215908654132681342992) (lf 900825484228100160) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5570617367) (lf 137999044902938) (lf 5570617367) (lf 5570617367)) (node (lf 3293455) (lf 7453178237092054122508) (lf 3293455) (lf 3293455))) (node (node (lf 120409073885339) (lf 7527046286976412385308) (lf 120409073885339) (lf 120409073885339)) (node (lf 1126004372998078618) (lf 981896876067078220) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332689952801) (lf 1103478677137915946) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227973) (lf 828753600833699860) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1409359877) (lf 3416479) (lf 7305676349792728727578) (lf 1409359877)) (node (lf 8338730055520019054755) (lf 94566053740588) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1646665) (lf 1130500272620437512) (lf 1646665) (lf 1646665)) (node (lf 15906676909) (lf 138002266128458) (lf 15906676909) (lf 15906676909))) (node (node (lf 7527046286980775231620) (lf 1026919677798285323) (lf 104465013997610) (lf 7527046286980775231620)) (node (lf 837764100167843978) (lf 1026930672914726966) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1695823) (lf 1103503964429336596) (lf 1695823) (lf 1695823)) (node (lf 1693419988130267224) (lf 972881982244192264) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 5704425477) (lf 123154631229524) (lf 8191327254005001420868) (lf 5704425477)) (node (lf 12953460881) (lf 981890279936835648) (lf 12953460881) (lf 12953460881)) (node (lf 66526963769429) (lf 1130514567882424352) (lf 66526963769429) (lf 66526963769429)) (node (lf 3277089) (lf 7969759128750899150860) (lf 3277089) (lf 3277089))) (node (node (lf 1279038238836817932) (lf 8412553052910864777244) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 175926222913568) (lf 119853881704532) (lf 175926222913568) (lf 175926222913568)) (node (lf 6913024035) (lf 138001058758704) (lf 6913024035) (lf 6913024035)) (node (lf 3244369) (lf 882786896194338836) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11074183301) (lf 810733704162213916) (lf 882809991307231264) (lf 11074183301)) (node (lf 15369347237) (lf 8264979113515059462196) (lf 15369347237) (lf 15369347237)) (node (lf 57729259970569) (lf 134699302060040) (lf 57729259970569) (lf 57729259970569)) (node (lf 1080995317645164718) (lf 5460866824533992112136) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1302667) (lf 119852807667723) (lf 8781623053369664536624) (lf 1302667)) (node (lf 97318390243469) (lf 125352379449398) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040845519) (lf 134702523662358) (lf 16040845519) (lf 16040845519)) (node (lf 3195139) (lf 972852293282758664) (lf 3195139) (lf 3195139))) (node (node (lf 86871553228934) (lf 119854821228551) (lf 999917871512141912) (lf 86871553228934)) (node (lf 12550824083) (lf 918844283200045128) (lf 12550824083) (lf 12550824083)) (node (lf 52232909840411) (lf 138001461313572) (lf 52232909840411) (lf 52232909840411)) (node (lf 3522861) (lf 7453367388276404027404) (lf 3522861) (lf 3522861))) (node (node (lf 6375596059) (lf 85769960718364) (lf 6375596059) (lf 6375596059)) (node (lf 6644392003) (lf 131949449314388) (lf 6644392003) (lf 6644392003)) (node (lf 1099008066820260036) (lf 1130534360165761072) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3391835) (lf 720658409120333846) (lf 3391835) (lf 3391835)))) (node (node (node (lf 900799099506311300) (lf 837764098019508268) (lf 8191120070829955956772) (lf 900799099506311300)) (node (lf 15503581351) (lf 8486421107193269551156) (lf 15503581351) (lf 15503581351)) (node (lf 58829979623499) (lf 1130496974353940492) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175186096) (lf 6124994647185017716744) (lf 16175186096) (lf 16175186096))) (node (node (lf 3288473609) (lf 1080966172666970123) (lf 108864000032838) (lf 3288473609)) (node (lf 11879702695) (lf 1080966172667183162) (lf 11879702695) (lf 11879702695)) (node (lf 6107586627) (lf 1130491477735243802) (lf 6107586627) (lf 6107586627)) (node (lf 3178761) (lf 8191020978444014092300) (lf 3178761) (lf 3178761))) (node (node (lf 1261056276323024904) (lf 125352379449355) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 170427993702438) (lf 8486529204579442917448) (lf 170427993702438) (lf 170427993702438)) (node (lf 6510338139) (lf 138001058676774) (lf 6510338139) (lf 6510338139)) (node (lf 3522871) (lf 675621314945531924) (lf 3522871) (lf 3522871))) (node (node (lf 6509830173) (lf 810742496564248620) (lf 6509830173) (lf 6509830173)) (node (lf 55531042086981) (lf 8855464099248444571744) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407143297191) (lf 138001864179780) (lf 131407143297191) (lf 131407143297191)) (node (lf 3228009) (lf 972878684648833046) (lf 3228009) (lf 3228009)))))) (node (node (node (node (node (lf 286725) (lf 3441003) (lf 972881983183716374) (lf 286725)) (node (lf 106113677910173) (lf 918828887084285996) (lf 106113677910173) (lf 106113677910173)) (node (lf 97926681115943860034904068) (lf 8855473108646722584676) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1108012517094375590) (lf 134705074126942) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 614411) (lf 94563637493771) (lf 972881984123240484) (lf 614411)) (node (lf 12416589991) (lf 1026919677798547508) (lf 12416589991) (lf 12416589991)) (node (lf 99740291233317385788735498) (lf 134702926233612) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 811059) (lf 675614716265152520) (lf 811059) (lf 811059))) (node (node (lf 9731940489) (lf 918839886160166976) (lf 12348883024) (lf 9731940489)) (node (lf 16040452267) (lf 8412724206189379584058) (lf 16040452267) (lf 16040452267)) (node (lf 48933972369429) (lf 1130500273828397082) (lf 48933972369429) (lf 48933972369429)) (node (lf 3326217) (lf 6272568601973985820684) (lf 3326217) (lf 3326217))) (node (node (lf 50031738724379) (lf 126452897874022) (lf 50031738724379) (lf 50031738724379)) (node (lf 12886417588) (lf 1035937873511891016) (lf 12886417588) (lf 12886417588)) (node (lf 123710025195727) (lf 1130512369261789222) (lf 123710025195727) (lf 123710025195727)) (node (lf 3506491) (lf 6272613642368306118676) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1335431) (lf 3252619) (lf 1071939182069088278) (lf 1335431)) (node (lf 3422855203) (lf 8412634126500250615852) (lf 3422855203) (lf 3422855203)) (node (lf 6912860231) (lf 1103466580228128776) (lf 6912860231) (lf 6912860231)) (node (lf 61030076801099) (lf 1103503967784779846) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 95118293082253) (lf 900818890580885556) (lf 972881984257458214) (lf 95118293082253)) (node (lf 58827831894059) (lf 8855473082258443518004) (lf 58827831894059) (lf 58827831894059)) (node (lf 1495239061920104460) (lf 1130496974890811412) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1859763) (lf 855780695350837256) (lf 1859763) (lf 1859763))) (node (node (lf 14161207443) (lf 1026932871938015243) (lf 118760007336024) (lf 14161207443)) (node (lf 106114751783085) (lf 900825486644019264) (lf 106114751783085) (lf 106114751783085)) (node (lf 1777753) (lf 1130494776672829472) (lf 1777753) (lf 1777753)) (node (lf 3522841) (lf 7453223273088327909388) (lf 3522841) (lf 3522841))) (node (node (lf 8043492070650799079562) (lf 7527082315773431414812) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691405471) (lf 1008918474770874444) (lf 106115691405471) (lf 106115691405471)) (node (lf 1585320401054597152) (lf 1130511270018580522) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3293511) (lf 7453250299084138692628) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630618117) (lf 3359103) (lf 972878684917268506) (lf 4630618117)) (node (lf 55528894275589) (lf 8486529189186280128556) (lf 55528894275589) (lf 55528894275589)) (node (lf 48933703852103) (lf 1103489669972656136) (lf 48933703852103) (lf 48933703852103)) (node (lf 7584211051) (lf 16845176912) (lf 7584211051) (lf 7584211051))) (node (node (lf 647179) (lf 1080962874132037643) (lf 909820590197129258) (lf 647179)) (node (lf 24741897609229) (lf 112158239719478) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214727) (lf 1103466581167652886) (lf 5302214727) (lf 5302214727)) (node (lf 3113076) (lf 7969876220142187741192) (lf 3113076) (lf 3113076))) (node (node (lf 99516339626131) (lf 7114227723) (lf 999907975236288582) (lf 99516339626131)) (node (lf 1466419) (lf 1026926276210622528) (lf 1466419) (lf 1466419)) (node (lf 66526963769417) (lf 134700912672800) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211559) (lf 7969786150348663422988) (lf 3211559) (lf 3211559))) (node (node (lf 88521223348365) (lf 864776898415689756) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115624272048) (lf 123152416637012) (lf 106115624272048) (lf 106115624272048)) (node (lf 15369789603) (lf 1103490772168654896) (lf 15369789603) (lf 15369789603)) (node (lf 3391829) (lf 972858889278717972) (lf 3391829) (lf 3391829)))) (node (node (node (lf 188423) (lf 1008892087498440732) (lf 7305793446681575456800) (lf 188423)) (node (lf 125906229502117) (lf 8412580087702768582708) (lf 125906229502117) (lf 125906229502117)) (node (lf 119310502125765) (lf 1103463281961631756) (lf 119310502125765) (lf 119310502125765)) (node (lf 62129856913489) (lf 630578719991365640) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1695879) (lf 131948911968267) (lf 122058542874718) (lf 1695879)) (node (lf 1062946280693907596) (lf 131949449314358) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 101553310987325458780586000) (lf 1103490770423824406) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3285391) (lf 6051198665889813790732) (lf 3285391) (lf 3285391))) (node (node (lf 1543675913) (lf 123154362876000) (lf 1543675913) (lf 1543675913)) (node (lf 1387172460461703188) (lf 109958277005384) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1558295504352788506) (lf 134701180911652) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3309873) (lf 5682272796012252938260) (lf 3309873) (lf 3309873))) (node (node (lf 14966595743) (lf 1008892085552283676) (lf 14966595743) (lf 14966595743)) (node (lf 13624729795) (lf 1008926171352268890) (lf 13624729795) (lf 13624729795)) (node (lf 1892455) (lf 138001998348358) (lf 1892455) (lf 1892455)) (node (lf 3375457) (lf 855774099220496406) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 286731) (lf 3244399) (lf 882787995705966614) (lf 286731)) (node (lf 123705863938193) (lf 837764096744439852) (lf 123705863938193) (lf 123705863938193)) (node (lf 125907840344261) (lf 1080989262948466788) (lf 125907840344261) (lf 125907840344261)) (node (lf 66527500755045) (lf 130854635348078) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1663115) (lf 1008900880973791243) (lf 828755801064947750) (lf 1663115)) (node (lf 11879620745) (lf 98964100251700) (lf 11879620745) (lf 11879620745)) (node (lf 120410416439491) (lf 1130512367516958732) (lf 120410416439491) (lf 120410416439491)) (node (lf 2056437) (lf 6272586614173472079880) (lf 2056437) (lf 2056437))) (node (node (lf 11879456905) (lf 1080969472745799744) (lf 130854232637544) (lf 11879456905)) (node (lf 8781505959783715651750) (lf 1026922977675739194) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12544308436063486623764) (lf 1130511268944838682) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3260685) (lf 675616915288408076) (lf 3260685) (lf 3260685))) (node (node (lf 85232590957989897477251082) (lf 131950724382826) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 172627285393434) (lf 981896874993287244) (lf 172627285393434) (lf 172627285393434)) (node (lf 123160269373598) (lf 1103500667102363686) (lf 123160269373598) (lf 123160269373598)) (node (lf 3408193) (lf 720657309608706068) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597579) (lf 3449251) (lf 6493974574551758274586) (lf 1597579)) (node (lf 11208532131) (lf 918828890037256236) (lf 11208532131) (lf 11208532131)) (node (lf 127007486189767) (lf 1103472077786349576) (lf 127007486189767) (lf 127007486189767)) (node (lf 1630363545429098538) (lf 1103512763877933126) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 112710479093893) (lf 98961684070411) (lf 7969786166841337839658) (lf 112710479093893)) (node (lf 96218878664867) (lf 1080962874669400116) (lf 96218878664867) (lf 96218878664867)) (node (lf 112713566560397) (lf 134702926299156) (lf 112713566560397) (lf 112713566560397)) (node (lf 991349) (lf 891813890416492552) (lf 991349) (lf 991349))) (node (node (lf 1220629) (lf 112159246712908) (lf 7969885260326791331908) (lf 1220629)) (node (lf 132504104607919) (lf 1008911876090396736) (lf 132504104607919) (lf 132504104607919)) (node (lf 729173) (lf 134702523744288) (lf 729173) (lf 729173)) (node (lf 3277083) (lf 828753600296828940) (lf 3277083) (lf 3277083))) (node (node (lf 1286173) (lf 810733701947621404) (lf 1286173) (lf 1286173)) (node (lf 864796144299262110) (lf 1026932873280389196) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15101313184) (lf 134701583564842) (lf 15101313184) (lf 15101313184)) (node (lf 3260747) (lf 972878684514615316) (lf 3260747) (lf 3260747)))) (node (node (node (lf 9463472261) (lf 3473791) (lf 747685506053357600) (lf 9463472261)) (node (lf 11611185315) (lf 8855473077860397006892) (lf 11611185315) (lf 11611185315)) (node (lf 48933166964745) (lf 1130514566271811592) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449960527) (lf 134704670769240) (lf 7449960527) (lf 7449960527))) (node (node (lf 647215) (lf 98965375615028) (lf 1071957878195994672) (lf 647215)) (node (lf 1351106279510409228) (lf 8053751862) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 7449731143) (lf 1103472078725873686) (lf 7449731143) (lf 7449731143)) (node (lf 25636487262) (lf 8191246156226359771144) (lf 25636487262) (lf 25636487262))) (node (node (lf 98966516703378) (lf 9060679764) (lf 972886378143219782) (lf 98966516703378)) (node (lf 3691405347) (lf 1080969471202246720) (lf 3691405347) (lf 3691405347)) (node (lf 15034163400) (lf 1103473179177041956) (lf 15034163400) (lf 15034163400)) (node (lf 3162411) (lf 909828289194442764) (lf 3162411) (lf 3162411))) (node (node (lf 86321998758028) (lf 8412634117704157593628) (lf 86321998758028) (lf 86321998758028)) (node (lf 106115221553312) (lf 125351439925332) (lf 106115221553312) (lf 106115221553312)) (node (lf 1876069) (lf 134701986218032) (lf 1876069) (lf 1876069)) (node (lf 3539285) (lf 1071938082557460500) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1237127) (lf 85770967646236) (lf 891800692518862880) (lf 1237127)) (node (lf 1368103) (lf 8412616116499787612212) (lf 1368103) (lf 1368103)) (node (lf 118760746303684) (lf 1103466580496564236) (lf 118760746303684) (lf 118760746303684)) (node (lf 1657386792662138960) (lf 828743704423596040) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 7600842271574581133446) (lf 8053506059) (lf 107764488208452) (lf 7600842271574581133446)) (node (lf 3288719403) (lf 900822188109135930) (lf 3288719403) (lf 3288719403)) (node (lf 101553901350691461164236816) (lf 137998776270870) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 3350935) (lf 828743704692031500) (lf 3350935) (lf 3350935))) (node (node (lf 5972877321) (lf 123154631426144) (lf 5972877321) (lf 5972877321)) (node (lf 101716973740181) (lf 981894677043822664) (lf 101716973740181) (lf 101716973740181)) (node (lf 1126021967331868874) (lf 137999715991588) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3424565) (lf 6493929535256949604372) (lf 3424565) (lf 3424565))) (node (node (lf 12819095703) (lf 1026906485001322524) (lf 12819095703) (lf 12819095703)) (node (lf 15235375299) (lf 1035947768177016922) (lf 15235375299) (lf 15235375299)) (node (lf 61029808365607) (lf 16845832272) (lf 61029808365607) (lf 61029808365607)) (node (lf 3375461) (lf 7305658333195195957270) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375473) (lf 7969885235038023893014) (lf 77978150488493595035746308)) (node (lf 1008894837821505680) (lf 864785693569187884) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1026932878649893058) (lf 131949449314410) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 66527500755017) (lf 1130514570298343492) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 24740957888517) (lf 1080958476085461003) (lf 891813892429758502) (lf 24740957888517)) (node (lf 96768164659336) (lf 981883682867068980) (lf 96768164659336) (lf 96768164659336)) (node (lf 981896882577490058) (lf 137998105378828) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2056439) (lf 7305631303900850290696) (lf 2056439) (lf 2056439))) (node (node (lf 1812111379) (lf 109960223162440) (lf 107764891058244) (lf 1812111379)) (node (lf 62126769446957) (lf 1080966172667363386) (lf 62126769446957) (lf 62126769446957)) (node (lf 6376071239) (lf 137999044706330) (lf 6376071239) (lf 6376071239)) (node (lf 3211535) (lf 6272586616372495335436) (lf 3211535) (lf 3211535))) (node (node (lf 120407194837147) (lf 131949449314315) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015911276699) (lf 112157300260940) (lf 105015911276699) (lf 105015911276699)) (node (lf 1843297) (lf 137999850209318) (lf 1843297) (lf 1843297)) (node (lf 3547567) (lf 7305649324896429572116) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 828753601236353050) (lf 7158066364012550996100)) (node (lf 11476983971) (lf 1035922479140995116) (lf 11476983971) (lf 11476983971)) (node (lf 1035937878814244998) (lf 1103475376321282056) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16175177933) (lf 999910175803162698) (lf 16175177933) (lf 16175177933))) (node (node (lf 7526974222789667537028) (lf 1008905279020367883) (lf 1071957877793341482) (lf 7526974222789667537028)) (node (lf 6862972516324592599178) (lf 105561169854518) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 112713499443340) (lf 134700107169812) (lf 112713499443340) (lf 112713499443340)) (node (lf 2007269) (lf 101164197412872) (lf 2007269) (lf 2007269))) (node (node (lf 46732801122323) (lf 123151745449991) (lf 972885277557784644) (lf 46732801122323)) (node (lf 106114751766673) (lf 1080969471202066496) (lf 106114751766673) (lf 106114751766673)) (node (lf 729161) (lf 1103489671583268896) (lf 729161) (lf 729161)) (node (lf 3490077) (lf 7305676342096147333132) (lf 3490077) (lf 3490077))) (node (node (lf 18143888187405) (lf 1026906483658768412) (lf 18143888187405) (lf 18143888187405)) (node (lf 21475369008) (lf 112158239965260) (lf 21475369008) (lf 21475369008)) (node (lf 6913040483) (lf 138000118644778) (lf 6913040483) (lf 6913040483)) (node (lf 3539277) (lf 972881983049498644) (lf 3539277) (lf 3539277)))) (node (node (node (lf 10000375941) (lf 9060679691) (lf 972878685319921696) (lf 10000375941)) (node (lf 125906229436579) (lf 1080958476622889004) (lf 125906229436579) (lf 125906229436579)) (node (lf 44535120437257) (lf 1130522262853320712) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507192058031) (lf 1103512765488545886) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1302673) (lf 9060384822) (lf 972874282441506864) (lf 1302673)) (node (lf 95119232770189) (lf 123153356161078) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714443) (lf 1130496975025029142) (lf 16040714443) (lf 16040714443)) (node (lf 25636487262) (lf 972852292208951304) (lf 25636487262) (lf 25636487262))) (node (node (lf 1237015) (lf 1008926172627337306) (lf 118754235842640) (lf 1237015)) (node (lf 12148170915) (lf 8265060189303468556360) (lf 12148170915) (lf 12148170915)) (node (lf 15034163400) (lf 1103478676735262756) (lf 15034163400) (lf 15034163400)) (node (lf 3375405) (lf 909831587729326092) (lf 3375405) (lf 3375405))) (node (node (lf 2214846487) (lf 1035913683047972892) (lf 2214846487) (lf 2214846487)) (node (lf 5033746499) (lf 126451891093588) (lf 5033746499) (lf 5033746499)) (node (lf 13134604255219359170596) (lf 134701986414640) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3490135) (lf 6493974572352735019030) (lf 3490135) (lf 3490135)))) (node (node (node (lf 9740205138888510980100) (lf 810742500255236140) (lf 7453250307880231714852) (lf 9740205138888510980100)) (node (lf 10847144907794593103878) (lf 8043699249423435006004) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 118760746287240) (lf 1103473177566429196) (lf 118760746287240) (lf 118760746287240)) (node (lf 16175186156) (lf 7969660047360073564168) (lf 16175186156) (lf 16175186156))) (node (node (lf 3288473613) (lf 1026922976333217803) (lf 108863999836230) (lf 3288473613)) (node (lf 7449468971) (lf 1008908577555513402) (lf 7449468971) (lf 7449468971)) (node (lf 5704933443) (lf 137998776467478) (lf 5704933443) (lf 5704933443)) (node (lf 3514795) (lf 7453151215494289850380) (lf 3514795) (lf 3514795))) (node (node (lf 5972959241) (lf 1080989262411497483) (lf 5972959241) (lf 5972959241)) (node (lf 1098979476296319124) (lf 1008916274808094792) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9224371956382669815962) (lf 1130500274633703462) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3359031) (lf 7453160227091591118868) (lf 3359031) (lf 3359031))) (node (node (lf 1318945) (lf 85769960898588) (lf 1318945) (lf 1318945)) (node (lf 46734412161093) (lf 119854821359706) (lf 46734412161093) (lf 46734412161093)) (node (lf 127008828350631) (lf 16443179112) (lf 127008828350631) (lf 127008828350631)) (node (lf 3506533) (lf 828755799991205910) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1335429) (lf 3359091) (lf 972859988790345750) (lf 1335429)) (node (lf 1008911880453062800) (lf 900814491527741484) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1026932878448541828) (lf 1130480481410842632) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 66528037642313) (lf 1130514570432561222) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 81000833945388945089052676) (lf 98965106638900) (lf 999900283486847014) (lf 81000833945388945089052676)) (node (lf 1400875) (lf 8486529193584326639668) (lf 1400875) (lf 1400875)) (node (lf 44535388921869) (lf 1103469879568367636) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056419) (lf 828753600028393480) (lf 2056419) (lf 2056419))) (node (node (lf 12013707411) (lf 109960223342664) (lf 972888582937837642) (lf 12013707411)) (node (lf 11216124826914795126800) (lf 8043681241621995257920) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6375923735) (lf 1130534358689366042) (lf 6375923735) (lf 6375923735)) (node (lf 3326223) (lf 8781343810401557757964) (lf 3326223) (lf 3326223))) (node (node (lf 102815008776339) (lf 774704903452196892) (lf 102815008776339) (lf 102815008776339)) (node (lf 1126004372998013082) (lf 8855419052257054507084) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 53332287299617) (lf 1130500274902138922) (lf 53332287299617) (lf 53332287299617)) (node (lf 3342661) (lf 855775198597922836) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2483101701) (lf 3441021) (lf 7453250302382673575962) (lf 2483101701)) (node (lf 1351717) (lf 981879283881033772) (lf 1351717) (lf 1351717)) (node (lf 44535120453701) (lf 134702523547656) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906480301) (lf 1130534361910591562) (lf 15906480301) (lf 15906480301))) (node (node (lf 139275) (lf 1026919680415924276) (lf 1071961176328224810) (lf 139275)) (node (lf 837765199679471754) (lf 1080973869248479286) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5436465227) (lf 134700107366420) (lf 5436465227) (lf 5436465227)) (node (lf 206716307144808) (lf 104462732296200) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 5704687637) (lf 125353386082388) (lf 972885278631592004) (lf 5704687637)) (node (lf 16174817457) (lf 8412724209487914467392) (lf 16174817457) (lf 16174817457)) (node (lf 6510288981) (lf 134700912476192) (lf 6510288981) (lf 6510288981)) (node (lf 3178789) (lf 8191120057635816423436) (lf 3178789) (lf 3178789))) (node (node (lf 1279039888305586188) (lf 837755299711893532) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 106115691389105) (lf 1080983764853276756) (lf 106115691389105) (lf 106115691389105)) (node (lf 7181459523) (lf 104465416757296) (lf 7181459523) (lf 7181459523)) (node (lf 3260753) (lf 882786897804951572) (lf 3260753) (lf 3260753)))) (node (node (node (lf 13221666949) (lf 85771235541020) (lf 104464342712352) (lf 13221666949)) (node (lf 12148056197) (lf 8412553066105004310580) (lf 12148056197) (lf 12148056197)) (node (lf 57730333810761) (lf 137997836943368) (lf 57730333810761) (lf 57730333810761)) (node (lf 131957436039342) (lf 6272523563778688778248) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1433739) (lf 119856096297014) (lf 107764891713604) (lf 1433739)) (node (lf 130304007577741) (lf 126450951569462) (lf 130304007577741) (lf 130304007577741)) (node (lf 53331750395977) (lf 138001058545686) (lf 53331750395977) (lf 53331750395977)) (node (lf 3219847) (lf 1071931485487693832) (lf 3219847) (lf 3219847))) (node (node (lf 86871553228934) (lf 119855828107354) (lf 8781650096957661364312) (lf 86871553228934)) (node (lf 837768498751226002) (lf 981894675970031688) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 50033349713947) (lf 1103489671851704356) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178801) (lf 7969876222341210996748) (lf 3178801) (lf 3178801))) (node (node (lf 6375596055) (lf 8265123215508996046876) (lf 6375596055) (lf 6375596055)) (node (lf 13356277955) (lf 8412724223781565628506) (lf 13356277955) (lf 13356277955)) (node (lf 1099008066820260004) (lf 16443228344) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3440987) (lf 7969714098252183502870) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1138699) (lf 900814488306286603) (lf 765702103586127908) (lf 1138699)) (node (lf 1035923583015338118) (lf 918833287144243252) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 58829174300739) (lf 1103478675124649996) (lf 58829174300739) (lf 58829174300739)) (node (lf 16175169712) (lf 6493929528659879837704) (lf 16175169712) (lf 16175169712))) (node (node (lf 5435957257) (lf 1080966174479351866) (lf 1071965575314260038) (lf 5435957257)) (node (lf 12819243183) (lf 102262635135034) (lf 12819243183) (lf 12819243183)) (node (lf 6107586579) (lf 1130493676758532122) (lf 6107586579) (lf 6107586579)) (node (lf 3211529) (lf 666609717644263436) (lf 3211529) (lf 3211529))) (node (node (lf 1261056276323008520) (lf 125353654681700) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 170427993702422) (lf 1026930673317609544) (lf 170427993702422) (lf 170427993702422)) (node (lf 794719) (lf 134702926446630) (lf 794719) (lf 794719)) (node (lf 3359035) (lf 6051225691885624573972) (lf 3359035) (lf 3359035))) (node (node (lf 53330676293661) (lf 8043591158634331406380) (lf 53330676293661) (lf 53330676293661)) (node (lf 46734412128261) (lf 1026943868396666976) (lf 46734412128261) (lf 46734412128261)) (node (lf 135805189808295) (lf 138001998397510) (lf 135805189808295) (lf 135805189808295)) (node (lf 3309929) (lf 999900282413105174) (lf 3309929) (lf 3309929)))))))
set_option maxRecDepth 524288 in
private def p34959 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x366c1848dfb05ca48ce11b82bea4431b149204d9b998a1d9436486c51b36074c9108d4d24860b946eec3050765366e6cd8ddd1bf71b1491983aa9b3733146cd8c9901121d9416086c90d8a0c441728305057e00c490a8d1f0106493c6dc81011a9a48fc6fd524f8d8a0c1464c8089057e009c90484bd241e03bc0f98e589b730bc403486c5249a486a662ccc503a632643b282d71b72021416e8ddd05de07cc72c920f03de33ec03381e51a9a040406887150db61d7c160831d0d8a49361da83aa9117222c3a25227838648ea662d227198a49346314cc5a4720394662524d852237ea71fc8350e89326664c80dd1c7d32663b2924b248635343648c9905d238fc0f78cfb02d6493271fc76524960bfc3628e3ea49b0a3c6314e3fa4660eba6b9c8370e55326664c87652496490c6a680f524420bfc04082c10d8a1b0c16882bf1ae600c401a8045242a347c0d9809d0e121b6c394924d075e03ac0f981ef0932396467d8e3f023215740c6524d8eca48cc925c6c90d8a0b9c175808d060a08c415f524989aa1652923c8350f414916260806b03ba034438a86db0f7215ec27347af831a034439586e7906e1c5a006c18d0e561cbc36f86e70e2e1ebc068800d0905490e0f286c505fe0f0c1d747658eca37ea91dc6c50d86392e04581a88ecb1d9403680e518c648fc91d8d4c8ecb1b14725923f0eca3774920c3bf075548fe36281e507820eba3b2d22b1b721d941618d731c9635341488c63247748e40f7922982d633ea90ac1eb0ef9392e3b2922b1b721b1407482ff1bba0b0c6b983ab07823534662829118c533160b8816b198a33ec506c11b02b9222e41a86fc8ecb1b14725888b0eca0eaa445c6c3111a222c914922b1b72035c0f981ef03d6079472c8cfb1a3e046490a923a8ecb1b141d983b5245636e436186c51c96283451f82a7111a222c91480850ec9392e9158e4b1b711d9606c80ed05fe37743b28d4d078237ea91ec849103d48ee71f91bd0a3e38c2919c3bf1bf548ae362808d2455392e042922d076a48cc91486c507660bb418482ff1b3637740348e4aa42703b42ca4e4ba426392a91cc6c50765468604791a0a46f1bac3a552358b7218b437dc6fb100548ce0f985851cb148c64258805907a2012917c74b01a21bac38e522d8d8a0eaa90ec6c50d864872915c305057548a691092279a9a37ec912c6c524470f041d5522183a61b1436181d503ae347c67d921f8116487213ac22b04e9487609181aca4370c7490cc0d1242f1d7c41a8714a4271b0c082831d0ebe1b6c38a80d1097e130490647658d8a1b0c080831d0ebe1d9436d86e70e2a1cf4068920f1cb216442cb8205035e484c0d48d1ea42b347c6a69213241e020c36286c30aba28fc50682a7031a1cac36f871701a2040c7255213835e06c40d98cc51932484602b80b4a41f1b0c26684c9241b38c48de8e3ea4171b1407180e507654826362920781ae206e06c83b28deb1bd440d5205908e1b42901c26123751df636286c3075b022c0d643ab875a03a41d546f98df21df28f7d1ef0efd48068fc85a08d83143c3e686c10def1bdc41851ff80f611ca8c4c8470da506e60c381b88de31bc441d9188a3fb20ac3b6c83d0ed947ee18883b6a3eb1acc279850e8b4b1b1c2d291f51075211e42386fb8df620e641c86c6a3f347a43f447c984060ee23c6c78d0eef21243bb46f38f921bcc41fc83f0d8d47de2d087c723eb20f43f451f389f6158a3b7c76f07721bcc3c851f1908e47be424876aa3db0d9c8d2c6c7234a1dba8f5c3b90f1e47a6378883b0d8d479e0ad837e9047208c34551e5905e1f22392c6f70e49478e1df867ca3c31f8c3f68786a3bf1f143edc8490fb547763ed88491051476e10885b2a3b31a2c3ef882f1045475e3e287d190921f428eac6c5073a0e7c1ad82b8868720bc3b7432f86860cbc07745cd806200cc2e651d38152083c0e651d18a6a473e0ad8522a39b1a7c34886cca3970c1415b51c986060ae28e3c401002e1e6441a86d8a38b1b3c33788471092205a8e1c6b30a5613cc28651c1803a00cc20c51bf873a0e840468231060a0ae28c8c3e7232146f604784d307ce12628ddc6b9070a0dd25d4cba92376183430c8bb2a3772ee43078bb097532ebc5d68613175146e68dc8ed708923b328dcd1af1db2113476551b7800e00041788277236b0c7c8d9c745106a1d7a1d0c6c5074146c606d80eb042d46be22f84471da110ce0398432a35b01b4086807ca3570d541ba51a981c2039c01b51a78d8e1fcc8d2c82f107d08d611982350d55468e03984d30865468626a8498a33f19dc33f8301233b13740774505824214128cdc1e70b194666086806d08da01f210fc11b0299086e06a80e30435086610f80d70431465e0888344a32b20d43dc5193860219828c8c08f09a612422c7c6b904c217922c5c58f01d6162a8c7c6c7076e20ec41e878e84af09ac12b8036a31b20ec378882b0d81462e2a586c0a3131abc363518788fa15848c2c6c70fb6460e4248838a3030c1c15d517f846e0ada3f8c83d0fe11a86350869322fb18fc366517b88fa159a8bcc1210256072a8bbc6d122eb20a48b9c849108d45c635785390d8145be09581a6a2db14cc2968bc8a2d71abc3605169869a0e328b3c237060609fa8b2c57b09f6158235ec6af0d79458e27084e5174d) (ReplayFast.packedGroup 6 0x1a7c34b8305057e4a440189215253636e40808cfd0cf2180c6a486690bd62fc44f88c1108fa02cc5d8529b83ae076c67e5299986a1d9426580871b7a203c00686c52532335c046830505760afc94882c10062333490a8101199207546dc52998c564a1a94bc75124a3494418f52878d921a7c34b86790c0633dc911c6690bd63042642cdbd19be372494880ed03ca1b141d58c8503b6077c3618d0b244637d2642cdbd1b924a4418286c507560ed40f287650996203c6d08cc5190a489c68587651b924a441828da10c5630d42658087101e0bcc364867b1bde04143359286a52b0b0c63a529380a246b261ac00d186a35f2939c6c303b6077c6808d93244749cc91d4c35801a1b1461a92231a4d30d63b2800d101e36f49498d7519aa019c265808705e604040eb8d970cd248641618d51052205ac61a529399aa019c265808705e61b14046830505760afc1608031242a34040ed92911a4e040490c86691b2d4a463628c1ea51f36242f88e1ea51b20dc3855219a4320c7a945c5f10bd638b2943c22b00d21b143618bf5250e1b6c3af924d06414a260828d8ca3071a2c3639183103d4a1e38a874f01a2062415652858d5e4622941d1730fdd48f6345923d0fdd4a068d385d6a4ff016405a527d810a01a41158dd905561d1c41b8750a4a7494c3a4527184220f3a90ec0691bb1345e26c925e86330bcc361866b24ea0c641528bef010a48746c68e231a2e376426792710e91499e3629267182149ee6c48c4f1bb203f48da4a4d949a191c064527981ee0b2418f52778112013c05a52758d8a191c58849f18d8a1b0c5f88b13030e27c23d0c03b249e01dc13b86fd002a1b6c3d08428a4e31b8c0c4926e8f531ea4377c0d10dde1c7a927c7450e961b6c37586fd0f4e493a937c71901a149b66ad82f30d8a1b0c9208d051b5636c461c84cf0cd62fc4589818924d3034438a87190db61b8c37e87a5249f493c03b5265904e1e9292ac1ef247149263a587e50f4d4876034806b1b0d38d604282f30d8a1b0c71a84c50cd630445f88b13054a0c7c3af86db0e2a1d140688dd90312340271ac6c31b1a388c6ec84cf0e961bac3d3842907ae492471a4ddd84420afa6ecc22b04ed36f60f78c8180de058a407cc81101e30f407d921d1a59293e0e38214901f00343b292551bba36f46bb8d9f0456499417c80690d921b1434f8697052219e43018dd905ca17ac13b87490dc6203c6e88667149e194c933c2a51625495664081e51a5a040c6e84dc98d8a4952691c51f1b91320664080890eca49940068d7705f201a43628d2301d2074c0f58d070106034438c86e30e9237642f58277044208ac15f8d9e9a473204044800d1aee1d949348ddd1b3e48e4076926d1a46499a936c22b05f201a493692611a0e499417c80690e921b8c38c80d103ba497c6ea4ddd8d8a3772935c5f1085149a63628083010a341c6cf877d060a00c415f5267a4ca0be403486c501a21c64371874907660c146cf822b24d9487636292690755348e044921d1a46489c6964c818eca49940068d7705f201a436286c32496320491580811b3e0eac935926f24ce03441d980df01da4874696927119b6348c0ef923b1baa49ce1088590a43b07540eb8d07243a336a938c6c324c2341c0ee85951ba949be11582f900d21c64371874924db09dc2f58dd8a4d71b141d58c8101ea34b4934c3c11b79499e04081d303ca034407a8d2ca4cb1b0c26584cf1b9a46f46e452638c560f5c2ae8486a4c3022c90e525f8d861652006c6c506120034723c1d3076537ee33586691c8d0326527864d14a500363b28dfb001a0c2436280c9183f07941d940c98d8a4954925922b06121b14141828b07560ecc1da81f303de032492f8cc518e231b40b58c1ea4bf34b461e816b19b5331604282c501ee002a064c6c30192132c26884cf198a49768de8e289bf70034925922b06121d943628dfb0765496e08a8119242a341292cc09d063a495e3859251906e1d82006c00d05061b1492881e524ab0f3c1d54b4b969e19345a55253904e1c62928c30924711d9e3758766a49f0024214400b85e61b0c18e921b0ebe002c033806b0db6335c674874f237a0aac3158ceaa483020c0428d049ab7041407e8c52801b0c24362800d0765348e68381db19b5334668281db19ad30c604481c7242100360f781e5001a3344691816b1ab60a2c618400d83ca07bc0068d2d19b605ac61e828b1b7900363b28309011232640068dfb044a0bdc04281e503de07cc0e980710d8a1b0c34f8697058648cc1d5827f076a0c74300875f237a1b6c3a782ab0c5633ac0338cc4a46704040828d409bf707940f581ef03e6074c6cf8d0519ae36cc69482f30106019c268810101a21c5436d875f05e61b141d583b5064235ae3348db68e5f2044397400d8062485401a801f0d920c240448c9905ca1d9436286c304f60eac90483b3076a02e405a80eb03a607cc0f781e5093606bc24c83cf051619e40068d6b19b633446648ceb19e60b0c315855d147d35ae0338cc50c5635ac529864b149935ae31586c31bf60b0c67f8d6b1ade15743348bf49bf734b40b58c3c801b003466b4cc585ee02146e68d651a7a38e4161810109a2486a006cd291b3e34146d98dad02020bcc041811909a215740064c998d8a48ca3b2c6c90d8a1d9464c8089198a)) (q (ReplayFast.packedGroup 6 0x22c3628e3c9b73378404582c10d8a3574148828d188a370c6dc8c89058a368c11882bc9b73369c67081ab835636e2723c1eb076533fe16086c51a1a48ac6d583b31a0a07bc0f28cc919fa342c67f8c2982d630a271ec2bd057600c4074877c9c2f088415e454b8a9637ee8c686c69b9330c41e74cff85260a4468382c319fd36de6db8d3503c206b408e8db982ce32c26dbcda71b6705ac6704da783d249820d5c08b0d861b1408e81c50355203e6d586c503d6369c40783ae9b570c3417f800a901f07ac362880f06560eca407c1eb101e0c3491c4da783d61b14188800b1b0f0c341d94d6f869a0e3a618c109186135ae682862b1a29356e33f865e8dc71b8c61a4d558d3e1a5c6a4c6070cc530d6188800b061a1b149168701983e0f3a371d22b06221b8c005830d247e495491c80eb03a607ac0f986630cbe49043328d49051617f461a8d5519ae30946668cf305de019438092189aab30d40338d551a52351469d82ef099a48626aac0671aaa0bbc90c870102d6316a6aac16b18711c0626684c918961c0470f4d498d861a7c34b8cd51aea349c6c9860700ce0bbc08091bd243213246c440c9899a13240644d1d820e49da653c11d2429304606b80dd24211b8e6088a4d061a48fc9159233061a0bc413780690d3e1a5c91c80eb03e6198c32f866503d6181c9208423194e486437184c91b65334603781ef02b9329e18682f100d236e425e86630cbe179c33291b51bb13046526830d0d8a391a526c311001527c61e0810d04291e861a587a08e8b074c69481d503ae34149308cd68db71b6c94a8c7c8e031b0c8de86eb82d633a2371c6c31b5a46f46d546df904e1d2236dc2c9058a355218cc8270e0103266c491bd1b0d002e36283ab0192003436f8d890eca203c6de86db13e235d404286c3237a361c26786970d3e182c9448cd506321b2436283b50782349c0eb800b0cf2365c15286690bd22c4a36dc6c3237a361c2678cd500ce4a2417986c51b920eac0f29291076a03b418292731aea021406887151b1a1b6c335875f064103266de8765101e0bcc36180690192482c6e492092522037c07683050e8a46f424c802100660f441f092150dc633a46728cd7099e17c46ec874b0dd61e9c214843d088a01f461246e3a4821b0c8de806905e636846f38d0b0456133c2f881db04ee1d2437187191bde261608280d08e8b032436f8dea819301a418c86df1b7a1d9440782f3001a1b2434f869701920a4433c86030e8a33ac6278e3d0cd217ac0b58d3d247e0c146d6926724f51d16148823f00d20bcc36286c3237a356c9458745149a097412c8dfb130a2fc45898c07154e193c90c86b1069606243d0c36523de0e3a3bfc8490efd1d1636191bd251627c46ad82f30e8a19a493a82a51b6d1d1603492670c9e30e46d58cd71b6e05ac0b384511a52329c3d081e5247e0f0463e80d9149d032618c86df101e00343b286c90d3e1a5c33c8603019235946b789f10cd217ac1728d5524ce2932064c69f0d1e1b242ef829718221d144f882e5019219a43228db705862932064c08f01920b0c1648dab18fa36dc2f88107009e301c05c85d3095e369a4f8c08f0d8a1b0c6684745844601a417986c9251e38f44f88277149a19a43a282e50db60c143af9291063e040469e4c1180da1b0c8de8e3d13e219a42f580c9180e492c2e98107009e385c234807c93e30b04161922b1b590c6636283ab0dbe36f436286c3063227c46758cd7011e33424f8c3190dbe203c00687650d8a1b0c34f869713e2023c8de860b182235d4668c305057e00d424c8c8581d60eca608c6c3237a30441828dab0be22b7e0ad8ade98231b0c8de808f0d8a0ecc07581f3093200d415f8dab1763147c6d949f18d8a36b46c4808d060a0aec15f9291058200c469e92150202075c68a83b3010607cc6dc84d11c710c6636f89f11bd600344f88dc9252203b406f8765101e1b0c24c8033242a35f434b869f0d8646f430586c90cf60bcc6f385f118220c6493e49f1810a1b7c6de880f001a1d9436486c30d3e1a5c1e086790c06321494392231762075c71e810113e246f42678e2c992f1b0c8de8e22990b1b0c6c48d97237a19a46c385e9182130d608080fd18591b7e407800d0eca30d464286df0c56325c080922d07822ec264bc7650dbe18ac94c8c85186a132c043880f05e600344f881d303ae076c66882c517620f04364869f0d2e19e43018b4b062e30442f58c97244e34725a5cb490c962d2a668c22b0d8a0aac3a786db0ebe493418e4bb18d921a7c34b86790c06488c6a449f180d20bcc36280d10e2a1c6436d86e30ebe1d246ec83ab076a192c19046dfa532321461a80690eca132c043880f05e627c49158d6b0dbe34a40eb80d10e321b8c3a4816b18720a446db8d550bd6088c13b46df8eca203c6de8087099630d4642929913e235ac5d8922b24b601a417981e5247e0f0406c80ed042a06bc36f9227038231f465382c91aaa0a440b38c388dbf021c3618cd11a0a034438b86df0e5606342ae85951b6535ae91581051b612ec69158bb103ae48946944bb180d20bcc6b5921893e34a646428c3500d21d9426580871b7a203c17986c90582492c4f882e5052236dc61c866901fa48640e981d719a2489c69449f1a49602241609299186a1d942658087101e003436486c50d86) (ReplayFast.packedGroup 6 0x3ac07185e70be210ec6744c6d942a1c046648b4b19e6037407586c501d21c7466b8cd5057649dc575808303a60194331865f0bce31b460c82f1066a336a60cd22f04ed1c7650a8b4b19e649dc66a8aeb0e02332404181d301d603a403282f5183233ec33185e704ee1d2c3f2871d01a231b607f8cee9833285466a82f5169633cc93b87011992020c60c81d301d2019436186c518da33ac2ae862b16060e2c6709291199a03ec0688717106e1eb42438c9d87b60f748c14c6d95d61c04664808303a603ac06e80650d8646f424c8ce9006600841e883e10be23394020844508521e8c3d28837104e1b7438c801701a2045c07d80f3193a333463681c702992d2e50a81f103e63382575c0e901ba1b14110822b057e335a50ac7011a5234340b58d35253e294c0ab80e925524a8467e80651bc233145a58e13142a370c07e8d2c942b03ac074865f0cc60374361869f0d2e1b1430391bd1c0215745758b3b066a0aec50a82a51b452d2e3808d0d0106294c0e980e900ca1b0c17c84d11696370c41e82770e961f9438e80d11a1603cc7008c890aba496c59d862b1b452d2e17c806501fa034438a8719106a209c3af8749064209dc33286450bce2d2a662c7011a1a020c52981d301ae03a406e80650d8a081c1e28dc301fa0bc46968e1309a2486c16082bb1b4633141618c8924fe3572696c2f101d603a4331865f0bce199413b91b3064134a6074816b19fa4a7c0759291245a376417882f505f234b46948d4d24560ce432f4dd981d603a406e80650d8a34c41df8d2d01fa4a946a686630cbe179c33283210ec6209c3a482771bb23772952c643001533f60b5870101d24aa49528d0d252233f2954c1e703e634d2952c0e902d64a841da929f01d60374362922d254a294c08c808303a603ac07480e300ca1b0c70280ff0986034438a87170e3220d441b88270dfa1b7439587ad0e9209dc2f386631c2617c46ff91bd1c0215740c681af25520f440048435087a01da954c0d701ba019400b8483007200ec24d80b71911342e3618d0a907b17ac7064821907a208434552a781fe3812952c2f105ea0be46e18da31c260aec19a865ea54703fc6a052a19c124a446a2529f82d603a469392911b014a7618c876294a703a406e86c5044208ac529529b8b2e162a94cc5e70cc54a561778dc2a51703ac07484c7099638a472c92898bfa198a064c6c30191342e8de8d0aa50f16742764ddd9bba34a2929c16b1a89483e268920ea413494c13c4701a41207ac380527ba4b631b293bc6c30992133467591bd19d148260f081eb24111b9e00b80d10dce1b723aac7e50ea949ce08d9266a49b08c4926526780de07c40af479d904e1e72930c11b19a1496e04486c505a60aea92ac71701a1465606884ed232a1c52614c08d185149462058256a49b1b1404682d10579492e18c870ca46715ec2b142a9810a0aa235fc6af0d7d489617d82be98531b146144d5590961e0641e87809a2b1f0c3c587128e231d543f287109933022408582dd24fd30d641687908ddf1bbc3e14c29846e0c0c15f4b4f827204fc4ec46e98fca1ba250bc6bf10771b1c415883d10751b0635784f50a8a1b0237bc6f70f991e8635a87a0912b212c3eec83d0fb920b6417882c8f8f1c74068474f9a1a1c066d38ce08dc71f5c3f68850835b20f43e341ab86960d9a0d4c6c30d8a06ac50b86e30e0222546d38dc319c2019c3a78d350202075c0d480e901d607b470481ad1b460afc64c80351b0212641788e01010e132490c86651693197c61441ad8202021417781ad1c26197c33186650bce486493e84cd1b0217f46ff41ad89a22d220d4cda719c21d3c69a81d700ce370c38086c30d8a06b40d48031006604740e88c351b462d3c68a8e13169212f42658d19893238025a4c2ef010a04045a44d1599c2341c26e84db1c12342e28f8dfe9a0f1b246ad4b4f9b86368c177808502021c0436180ed093238045a7830b1b0249f411585e7055619643a8866524a12d3e6e18da305de02140808b4f1c2530d66d38ce103ae040403386c30d8a38f415f80b301da0bb418384951c2638040438b4f89962d265a792188e9f1c046e186c30d8a07840d681a9244e00c408e81af191232c404080f7008602743858709106e20d43b0874f16920afc1768307063e30a67098b4f8cd638125a4cc890102370c6d182ef055608ac1128d811aba0a0c6f04b439b861b0c36283b5079607840d681a9244e00c408e81af191232c404080f70086027438588370ec20c7417682ef14a70afc6d148958dc63432380c6c9011a022417388948dc71b141d58a170356203c68386e3001636ac36283b50e02340417880691b561b0c91c923f01d6074c0f98cfd1aaa346408091bd1a2a021c264921a8dc71b8c92580891b561b2464c8c3505060b9250bc1ab142e203c0d58c29142f37841888c1b1c1a463c34f868f051a1b242ef8a53050e1a5c50b8b43066a0c945a7860d1a162d22529c331067e294c524861914a9342e301860709b6197a614cd0b248633f46d5829324aa30a2908c211079530a66148cc8a4170d2c1b2c6b506c933fe2bf86d2835706ac67f4db99bc20a0c1438d5d0586370a0d5c80f058238f46d18da719c237846dc82c3058e370c64482930356311264bcc971c0148260b58d34a31b38042658e129c7b))) (q (q (ReplayFast.packedGroup 6 0xf8425d8029019203bc0858d0695d7157406486c51b0e380238ec10b0cfd1c06362808d060e0afc01a86c309ae1262375c5e71831132e07f844b2489055e068803f1a5903260ab81e5254e03220faccfb1cb1055e57580c981921c0407580e90d86055c0fa8d11237a4a2466b41f582ae1c040648c292482074c07580e900ca1bac0fa81e303ca079c5d88b0101a21c5c41b872b0f5a37fc94486c31bfe46f46d18e1319c204640c8838b1836380464e848683eb2d240648c290e3a07d407480eb02ae2ec43b282f7099630469108da08e3b07d406484cb02ae2c043758701185249040e9806501a21c7491081ef1a6205ac66f471d8e2e20dc3d6872b2482074c361871d031a004c6d18dff1c2646f42438e008e3b035c06e86c3035e368c7098dff1a6a46f40d881b31c0232c4644862b00ae121424d80b683eb03240ab8b010e0230a492081d301d603a4032871d03ea1f0c0f7878b17621c7e38f80d08dd7055c37581e503ce060a5d8cb4b05ee37fc9448e12969730a46d146eb8dd62d260f98579169634d2375cb490dd6494c67946eb96921b0c2ae86eb237a34f40b58cea8dd7055c3758d3a83eb132c064870103ea48840ab80eb01d24a246f34b4982ae07bc0c14b0181d603a43618b01241e38a49458b4896034a2471484c31c451d46361920c8e3b055c06480eb01d2197c94486651c5234ec7168cfd1c45060e3618dff1c1246f42ae8e0082af1c040648c292482074c0328cef19ee055c68f8d051a1e0bdc068415799de032461486c30d8a1d440c18bb11606055c0f98da31c261c743158e0082af1b0c3a881830d8a2ec4581815719de108c380869f0d2e07d43b2864d0c022c025d8c157176207cc6d992a897631d440ab8cf719de1c040648c292482074c0328bb11a0203425d8cc110ea3055c0fb87508307060c0ab8cf719de1c040648c292482074c0328ce51a1603446938bb09a17055c2658701019230a492081d30e2e20dc395818d0232342c6704ce582ae33dc6778701019230a492081d300ca33940688d011a4f07cc691cda305ee384a680c0c918521c045d8c1f517621d92672cc110af207cc5a592a89823055c265870103ea4884698816b02ae03ac06e86c319e6157467584991a4e0f84672415799ee33bc38080c9185249040e9806502ae07bc6808da31c260bdc0688717106e1eb438e92631c011c7638080c91852490467b81d300ca33bc7098da305ee034407580dd0d86126469383e11bf9060e0c1871d03ee078c3a8c1e51a52348a38ec71d03e61d425d8c2f717611d4638e81ef0996488466f851f1be91c760d78cf719de132c38080c9185249040e980651b46384c69a82f7036206cc0688cb119121c5c64c8c11106e357416086dd0ea21c726a2c0d11a5b1c5441a86fd00ed343e677870101d603743618cd70932349c1f08d0e99f7147c67d4cd7819230a438081a91ad6347a243c62b090d2ec65d88cd69a4f1c5441a86fd00ca0104222807699ef33bc26784cd1cb2079c0f892291a9933be67b84cd0982390c0f381f11a8205ac6774d198b3a465267bcd191c1a07bc0f98cf69a3334646918d271a6a078c694c51f19c1349e265922103ca34c2691d2a91c1207946a24d199a3215e40f98b4a9a33132c68c8e09244237d268cc45101d603a432f86650cc6179c0328d1903de147c6914d1981d603743618e050b3a13b43de88270f4a10a41e883d71a31348e0fb84cb0e0207d4685d22119bd336e18c87bc8997032407580e90996370c0f781f3001a336c6ea92891a4533de72a851f19ed325e228806524d12d268de8e38942b0e2c8c1471d819230a46d18701248203ac06e80650d8600fc112801705560f443158d188997285406480eb01d2197c00684cb01d603a45a444cb819203ac0748a150cbe00342658c291b72368a265c0c9185203ac0748a150cbe003438e8e131a16131426584cf192d342e38080c9185249040e980652431340670481f119c133361618da298db1c540684b4b9c1207c46d94a158d9219fa38ed2951b45032638e81e3142a349c07d87011a02020c66681d300ca2d2c6c980c901a21c5441a87b901d603a4636865f0cca365c6c68cfd8b3a118c2764a53a42e0c8250acccd01d603a463686630bce1c740f181ef169628540e980650e9e34d45298e09010603ec60c8ce98d8613242668e01237a37fa666c0eb01d231b432f871d03de03743628ce905e20bd46d18ccd1b8533a638e81ef1b01333619a82ba98db1c740f78c6d1993384c17c8d8098db1c740f78e130e3a07bc5a58c6d1c11331692e8e3898db31b438e81ef198a33246c08ccd03de294a666c4d103a6019404181ef183217c42f380eb01d2038c06e86c51bfe368c15f80350875332638e81ef0e023432662c71d03de1c046868c6d01ba03ac361871d03de078c26881d300ca020c0688717106e1eb4662849907a246f438c88270f4a33246938d411a76112c9354cc98e3a037436180eb03de13440e980650106034438b88370f5a331424a849b237a1c5441a87b91c0a37fc2ce844b09cd331604184d10d861b1460d8e010aba18ac581848707163272636c71d03c62bae07d92a28e3b2d2c50a870103a603a406e80650d8a332466a8cf301062bac93b871d19ae0afc01a8c6d19f60be46628c1901fa03cc93d8cda998b) (ReplayFast.packedGroup 6 0x370c3148b4919ca368c26a866b0f4b38043158bf48c53060c009815718522d2c00686c90cf6370c691838b8896020c03286c301a21c5438b8719106a20dc41386fd0e561e946d18c110716339460d866b17ea18a43268c9d07b2460a608c183010601946084b4b81da032436284dd191e03b406486c50766135c0768013010601943648b4b252a31f25a5cb4b02af108c00981830d3e1a5c36481570cf6182c6728bf10cd631d46e14bf18d862fd43268bf082af03b406486c509ba055c647c3b31691055e07680c90d8a0ecc0ab4c75819203b491c415789ba382407680e10896004c04180650d8a31d46d182bf046236046e18d5d05e2055a63ec0d11626179c63cc67f0cb531d626b80ed0896004c0418065252a034438a8b13106a179c3dc865b0cca2bc2638c59516912c5e20484728027004c17e80c90d8a0ecc58b4c118322001403b4b4983ba382258bcde1050e004a589c719104e1e945d88e009623032417f86c5075e0efc9218d30942b4824068448785ea09d2009c01301920bfc91c40139c0a004c24384bd18e9121e6c0801301921b0c2ca81830106136426e84d51bfe339470085f107ae2ec424387a30e1720dc3d646eb811a0bec0774495811e1252009c18301060194361870b00262c047048d811bfe077403991bd1c0228546648ce501a21c5438b8835106e1bf43d6848707a20054685843d0dd5285606483010cbe198c50a85e71c1a368c23182f515e52c0636184c3097e3312375c6eb08692bce03280d10e2a20d437e8077000e306250ac6c5011a0aec1eec33b01dd0f6e088821680271c2c0c1808300ca1b0c07080ed097a382460d8dff03ba46f426d8e011992339406887150e2e20d441b87090e561eb4243800900260f6c1ee819115e628546d14af38d8a2d2415d8c890582127c0504487890e120c6d1849f16923222385c18301060194361869f0d2e108c260844b0e163294664860b1c12360467281dd15e51c2e22584c10846060c04180650d861a7c34b8e091b0207743858ce51992182c579c5f101a22fbc38a8647106a1ee4578c57f09d91c2e26081830106019426b8e0107ae1c2c5d885ed1c191c2e3d187a5106e209c3d687190906034424f82f519122d246d14183830603ec07e80ff1c0a37449218d4089970c345804185861a356a0c1c1830d8603240c2859489331b0c23dc08f093106160c184d909ba06146ff800b019203b4362818309b233ac0c2c18309ba0614702800b019203b436281851c0a0ebc1df8dee830b060c26e857908f606140068c1b231106160c184dd0d9211ec33d8ce5030a0bdc22584d509b212f4041818100ca1a7c34b86c50c161c2c31584cb01a206243a2864b162d1c2e06480651b9a4a3c71a44cb8e32209c3d28715106a1ee422586c3176217c46bb858b0cd6341a23dc18309aa11ec70092211bd511ee23d818309ba33940c284d90d921b1431584cb1622192c33b8b1689971a7c34b860088f7060c26a80ed01921b1426584bd0106060c26e8ce5030a0bdc032818901a21c6441387a50e2a20d43dc844b0d862ec42c585970c9613b20c2c18309ba061423d8c29001a368a23dc18309ba1b240c2867b0896339426a84d9097a03b407081810d3e1a5c362860b0e160aec160847b03121d142f88cef1aed1d163629275162511ee3a2808300ca11ec6e6866b24311d1617982f91aed1c2e03280751b3e35d42f8926c830b06146148c111b4506160c184dd19ca135426c84bd01da038404180c900ca1a7c34b860b0e162bcc57881851692368c6ba924305f234143a287a8830b32240c2924303aa31c2578c6c90122127c25c8af095e71b146d6928f1c020aec93a83af06722c4a578c6c515e61934578470b830612f4076808301921b140c48187191e1c2c0c28b491b460ebc1df8da0830b060c26e8ce509aa12f463e818518f1323e0c184dd19ca135425e8dad1b12061617c81848e1700ec24f809f0e1620dc3dd8c8e9a2301c417e80ee994b1a7c34b8ca49a1f01943754d0b80ca002403b4d078b2e13b2679c30b1ab532961808d48991f1b0c225929b09cd31d6064925e88f7020c03280d101921b0c1eb847b2426023438b88370dba1c5441a873f0106019436282bb057e0b0400f8031044208c46a8803f002e092408b836102a2329223dc08d00ca032436186c50be2165407682bf044230620c2c08d01060194068818301921b1417d924d16920aec15f82c10442061468b8e1f0e2e20dc36e8715106a1c2404180651ac6323c01f847a830b020c03280d10e2e20dc36e8715106a1c2463a803f19e6362463c83d7030933ce0328cf298eb1c5c41b86dd0e2a20d4384808300ca359463a83d7007606160c2809c9a0b17c45d88db09a031b2467ec3071ab533de36180c919ed33ee3618cf789ba1652679c5f1183133be36486c50cd619ec3268b1696930bec92d41838b0a38240c185850016032436282ff16920eba23dccdf013a11ec0c2c185002d33ae6ff83af077e379a672c7651c25337e01d80a099af0c643a94bb1897e01941eb8bb0993b01945d8c44b08512d261df8df49603032491c4aeb8f7213a20c1c18315d60c347044aeb81921b141d98e0889970ecc700418381061b0c575808f09ae125424d8b0105da0c3470284cb03052c063648aeb011e1b0c26b84950932)) (q (ReplayFast.packedGroup 6 0x175635885d48baf1ac42eb47fd905e208a3eac82f0fa91dee417877a8e4720bc39147f3905e1fca370c8270dc11fb641387fc8e87209c3a147ab906a31b236cc8350db11e5e41a87aa8f2b1e5c3ca47898f2e1e223bac7970ee91d763cb875c8e731e5c39c47278f2e1c9a3f5c7ed0fd51f8e3f687e28faf1fb43eb47cd8fda1f323dac7ed0f691cde3f687369013207440447b3903a1eca3fac81d0fe91bb642486ec90072124401478b8f162052400c78b10011f0e3c587c28f3f1e2c3cf47e58fca204a3ffc7e50ffd1cf6408873c8dbb20dc36e479b906e1e6a3a0c8370e811b1e42286c6904b210c363481f90821b1a345c8250d151bb640f868a802f1bb400b46e58dca005a370c6e1002d1b7636e80168db31b6400b448780d2121a0d5c6b5035527c60f289f0982336ac91c4bf1811a47225f7c08d239512460478490817b022405e40b9811202e22efc6b70bbd0de635c83788927023c2494497811e125a13fc07104fd0afe04682be856f023415b42b9811a0ae215dc08d05752d2e046917e857b023415e439d8d8a0e722b8c6c30ae115ce36185728aeb1b0c2ba456f8d8615ba21ac073086901f6036807c816f022405b40b5811202d205dc0890175057e037815e8bbb1adc2ee45e58d6e17922f0c6b70bc1178e35b85e286ef1ae41bb437b8d720dea1bac6b906e90e8e36283a2873f1b141cf439b8d8a0e6a5a4c08b22dd069e04581a6834b022c0d245778d8615da21bc073086d10e603984388e33023438c4b438d7246aa589c3e723452c4602a9198960301c48b34a53801a318a506c00d18b526160068c56907b003462947ad801a313a3d2c00d18951d7e0068c3c8eb3003461c4751801a30b23a7c00d18491d2e0068c5e8d1f071c34747498c761b323a2c1e30e5301bc50646e98236058603781608db720743ac468f8212022405b917d01690576037815c8abf18fc172416380de078c0b14485a30a459221dc073087511fe0f38594871716a413bc1e70b2506a63848189906a1ca2024cde107160624700808b0d1e1a8c364827505160a4402481e1244e48ec17581c11c7a0de46e186db16860e1a024cda70abe021c0c0874f1b0234d46e18e0d1aba075c1788101044601243be80e901d607b47048ce91832179c2f5866319c9012611182f1010e06040d48115023a32c40248485183209dc23f86e8890b021c2f585ed19ca37fc26d84851c091ba600b86e90e951c6e019841e8e331b149124715801a31022afc06700d233520c4c189001a157a0aec1e302b91a5e0f180ee8c4f00d420f455f988a0a2c6f0418983123432116c08d230106261c586c9010638046c08dc3045a157c672918d0c4e079c702867b020a062438a8de0831333946c0869f0d2e345c3058dff0e3217c40c487448e2b003462282911aba088c1788069107a3062313c7510abf157c0f38cfa890b088c08284bf05e201a42428c190e2a179c41a86590cc61d7c3328307199a0c7a2afcd8101062d2470484c91bc2370c0068c450522357411182f100d21b2470281051832179c2af830718f1157e6e181051aba368c16192190cda3832116c38b1c0234d438d918d19ca370c08081d51b020bc40348c1b01061a7c34b86c90cf2180c70687490bd6488c2af8c190c4e08b48c147519c1215743a4cce51b861a7c34b86c90cf2180c706866917e11cae18386628e37190c60d920481a303443358a528e2f174c603462980d209da265c71b01a1121625f8984871709d41498de084eb003462241f5865603ba0c7c32d01dd032607683b2801b00346d586c501920ecc006418585fe0eca006c00d0e9e343436186c5011636da0c1c66b09d1004e92386fc801b003407e80ff1ba2004c00680fb1621055e3cb87950779004e953800d8026003400584cb001b381400684c1098a12fc5808cf70ea1003600981570016004c36481570cf600340c1862903ea061406486c318e2055c664862900261b2433d800d0306020c03286c519ca36040c7866b0e3202342f3921918320b0470b41858c52004c36481570cf600340c1818503eb30a40c7c6c319ca37fc6d1866b237a1e920c2c62900261b240ab867b001a060c0c284d916921b0c0c1800d02ae004c364867b0c5206148de8cc901da038404180650d8a3394700866b17ea486431582c10576368a0c2c69f0d2e38c4305871882af03243628d87001a004c0c281570e01061600680c90d86055c638800d0c52055c0098183010601943618dff1b0246f468082f11c02368c068822b0e2e343c41b86630cb21cac3d680df01b2199490c82c1058a0b0c6448d5d00b202e405a849b035e1214152818e82af136c6ff400d8026060c361869f0d2e1b2421181850cf6055c0068d9b0c161c645f88d770be2191c5f7415782ae03243618c71030a07d46148d230306004c364867b0716370a0fac013030a055c0c184230d2e1a7c30586c90cf6032436185951b861c640fa806f04e91c663358bf084eb03240b181f4830b055c00986c9030a004c0ab870101921b0c63882748e031b24679427582ae112c009808301920194380929501a21c6441387491b022bcc13a85e70cc603940ad816319c11c06314870105e23602380c157010601940688da30e020c1c94c8b128c53004c6e141578026060c36186c902ae30a45a5800d0cf6) (q (ReplayFast.packedGroup 6 0x4b6615283930c5e4b5e4048784a05b0224046808b1e2e40b40db8f80a5ab00ec6aec4c71ab94b4e37d862ea5a3207c37a8672a583061c4ad4f8d8b7218642eb4f2384b20ba278ccf1925823e340da8f22a0631e043bc4f199e3240c2967d1850ac54b361bf916b0df220ca965c6b90d994b261a591eca58f00ac06e815ea58b1ff442652c38de614327c2c6af10753c667c281b71e314b060d881b31de14afe02d80b8a57b1ad48f452bb8c9a481295cc2a510721dfc1c652b7847208ec35552b58d5608ec1d0513d810e13243d5506d84460922835d06b0b32167c836506ba27a167483552b382160b4c05c52b183d60e640d252af82224ab60f280ee895b12b436652ab82224aa60f380ee8873136c21c42b785f60b4411882b6a1a30f141e090d0a54f36343c852a580a601f25c2c61d0c322e12951c6130c2e183c5c052a18b72176294fd27d01de022c1d0529b893e12747795299862e463a94bc6b523114a5677d816f1dc14a460848ef8a51f19ac629c62b18a54a2e2ae8482a51301740a8470f8e5e1c3c04f528783b604640c5527f99b613a2925d24b013949f6046830501dd49ee36e86fe8553089416382a8a4ef02ac17342ab85de089416182aaa4eb133c2f48428a4db19ac190526b83d249a6091815ea44f134c913526383d60e6418283a8a4bf0e645f7525d8fc6214492dc6470d9d496616f9253821602e285fc2a50c8e42fa8bad1750da5493e05981d0a49b12742d052498b6e175a922c4f30a52143a921c5b70dd948ee279923aa48333fc2d187eb10a148ee2948cff0a1e4794426523984b20dd20aac11d0349053e0aa801d029d48be32386d0a45b1ad441c522b901239624c4c3050761250e4a18988a45320246d3522787ce10d2912c7390379488e35992218de6143a90bc5d50fe6201a909c6f30a29483e31a867e88431ad440f4417882e0084210520d8d3e1b32904c3e1083147361a4877506c9472e35385e29287250c8e4c6f1105637f28dfd1851b0d212642484a8a36b0d541d051b389e606b428651af84ce0de28d5c0b3033a073a318c839100618c28d1c33f0cf1467629e916aa33309841bd519586920dfa8c6c81f101218ca8c0c253006d45fe4018756a2df149c2d551678a5a38b42874e598c8e18c272ad1e50f05390e10883c89c7306742b84e358b8e00da718c57d0ac938b63e6883122d538a63ef91e50a1d388e19f83ce87bb171c2e2803686530ca41ee4e1fa2d630d661a83b89c2f083c10480ee9c27149c8b54e0d905a45c2704c317059538160a181bc9c031d741664dfd8a5a45aa6fac52d1bf537be13083749bd7020c0438de789f6159a6f0c3931bbb1dfc3994dd98d6e1b326eac7390d8d374641c834b0efe0e4a41dc83b0d79373619c867a9b870d2c1c94db9860e36de11882b89b2f021c0408d969b671ac44124db1870a2d0a6d6c087010a36226d3c6b1103d368e41688069b4314cc6cfc6af1bf5366e19883c69b2f138c2534d9383fe06ea6c6c82d22d536262dc86329b0f13d42b34d81860a0e647234d7780d21e9c932923724de003c3144d75811204240774d6b87be119c2194d6580b602da6b1c49508f60f8425d4d5d87ae11442c6c429002601da2b5c4d903c22d242b5820f0b19356e02080fd08ba01da6a8cf650be23d826a6c04f016d2d262b58b489a93036c06c865e8ca7199c2f486529a8304a41aa81a4846b1aac11a80370b8a09b2698c11d03c207040d24c53858608946294a4f822234c45274d3d807e01da69dc033023e048421d85f38be617e43554d358cea0d12698c3c51862071c02b82dd1a090fae17f834487d30fac1f486aa9a5b222c3144d2987ca1062693c7fd0fbe1582691d19f0b55347e235807c9a2f130c3d54755a34a0da2156c2f50456021403487c70eaa0ab234bc06f0d2d343e07482149a1b18dc3664d0b874e03ba683c1f319d534160a68155023e0dd2680c59f09cd33ee3148015085133de26e8cb099e7136421d4cef85e217ac334865299d70c348ce4ce989b210e2672c34b07193386251809e99bf0d9466bc76d0f1e0eda66ac17120a133363bf883899930f7c2194cc585e217ac33491b50c512bae3d58aea99630c343304ca5806209b264ec14704a200da647d1a506c91c46388809c855b0ab41c483a899130e240c54c7d863201da63cc4db07be10d263ac6b9070d31c6376876a98db174c7b14c638bda210c90e4c5f87a610a262dc30d18af136c0774c5385de4a5c1554c4f8f72139a625c30d076131168d385d8988300c4092837704d930f68e685dc98730f7c20e4c2da3d21de2614c1af1a39309666b807698371e541dc43e587ca0f8c3554c1983ba1eaa170c2e10d991d4e12487430ea528563f585a0908303dc02282c9108121263da8824908b10f42ab468f80ae1a3a421d249085121060409258906f01a460c483580d22852417c06b249d209e261928690471b148df481d8982327240ac08119bd204e17a927c902311848d7407780ca01da2ecc6b10bb1062e041818a8143020405042ab810a0aaa0c6c083031906460418190885301ac214409d8102027213cc06904f1120e0438482813f020404f40a38102028a1b4c6b506d10d9e35a836686d71ad41b545118d66144228ac6b30a29144e35985128a1f1acc28742ad810a0ab2286c6b30a19) (ReplayFast.packedGroup 6 0x1cc037806d1db63a2c28d8ecea38b192c8e2530f9d6605b4740530b9f164c2c737806f00da4c360b28e80a61701bc7c5806d1d293e2e7c5816b02e23dc27c5cf8b02ce3f62984ce8702ca39d282cc16b20b1285650a8850a60f1b4c982c3b70f2a214a981c019004e18ec31f826ca5ff4bfc8e84f7982d605c47bc53019faa3f842f68fdaa0df05ac83751cba06a06aa133c63d04ce472c1ba52ff8fa21f9a8ebc4f325fa475c8e852fd827e491297dc2f1106d20be41786288f1b1e341dc52f984464bde17c8628a5eb139c63ecc7d0f794bce027810700f94bc626d8434a5bf03ac06d821ca5b7036c06c8662a58f0f8424852c18aba06423e3c06703be1f1a90bc109038602d28fec3ef0d5546462b69190a317017c20f504985fa0b4c11b82b8a05f049c0af4fa3842616ba7c6ce170b5d3dde40487e09ecf3d9c09c813f13a93d9e4d5813b150d3c4e789885b027e218a789c13b027222b2787c6c50d993c2e1fd8f038b721752681c3f90c3a17524c7c1e524f9255e2be89570d0a18b44add2310d9d255e2be925d11d125260e681cb00ae02e2496c5c30bb923fe2ef85dd00c24822255c81f0f6612aa47dc64711e316e490b862c91d315f42b048e58c8e4a842dc87ef100618b2471c63f01660b9a46fc40b082600da38dc01d0e35236e35a902c911b223404948d58112023431e826705d12236044808d0662222612c82e28a4309641bd40938126240c29088ff0d5e47a4425922f11f521b6696807690b31abc240c5471bf5024e963809309023e044368859011e00ac00d808b029a2224279813b02b64b947b38f770af215742b9888c90db06c47c092c711aa21b4152808d02b63fda46ac1b101c2037404588d50ab6061c2ca8585209123560d888d5054a023c045895b0ae615d44a4857909e24b9246ac0df01ba02341d990b290ef16ec8c148658d6621861a692b88a4306c406f80dd067e148242fc12f0a1d14861d983c6890314842bc848110ab023c04585728c931924787849d1e15192624f84a1201d14860d880e101be03741d9859321cd12062c2857f12ad0d462719200812f47e42d1409391e24b1c047808b0d5e21846d0892d10ca217c46d809311be15cc2ba857909e21a6c352852d10ee20e48f487d722e620ac29086cf0d7a108c2f486430c02238a049c8db0d5e0224045818709ea1b1c41c87390fb6200c6c385630126235404d8f03037a05940dd40938992061c42a808900fe023404588c911d2239415284811e2e3f4c6818093012e077c343835306a218bc36e864924a925e630c8a1690cb21846d081b1125a21944bc82a5069a0224015801b011a340c79981b5029a3e8a4bcd1c9129125368b986d090cb4724432493d8f9a1432496cf81239224f247cc6350d9923d623e916491a30cfc33f48a38c861b4243cd16b257a20aa43bc6af104921868e4888883633c4c0d88861114621e41c28877069a22242a2813f1189232631b8f86918b0d9c3ba88bf906645aa451c3312052022404682e705c618fc31e823f114625e44c7892d0b720e14464920b0ee21fd42ec83fd1299228e11f838522e220ac3f8876d241623147c688be90fb1fd43b8486183623c4c044808d10fa40a447f886110561afc30c833111f209741714861836221f478988d111ea21843b688a2a0530224046833925b5228e1c288a31f4b0d2409c83669edb0d241b348f58d5e3e0496f88f5047e23cc097837311460d247b6836891e7022404581ce83633c4c0d888f311a13e06044808b25e123ce1c288a306923e04430813906ce1dcc3e692e311e53e0645183490d5e02240458f81042223d48c5882b0eda22c64588366836306c41c28f8380360224015808b1eff05440e74f6da3fa462a0d8c38503620f141e08f6d0056006c0a5808910ba3bc41628fa89edb0f04015801b0296023442e8fa49e230d0c90541b1870a4b1c0d8885f1e220a944364f118056006c0a5808d10ba056c7b641b18056006c1c2814b258e022404581b120523dfc7c18f0302ca3c42814c3850056006c0a581b1054a40a4047808b0aea15cc278857912924b9447250298056006c0a581b1054a4b027c1c2c5058e06dc817828d20513dfe044808b1dc60b141638f83051a3dfa912d2250d8d40b68d2920a9f0f023c04484b88363023481681b1036606d47c341b1a05a02240468eeb03623c82960d2c110d94bc610881cca5df1abc976c53d1bf54bae29f92e989ea143a458c12f039d217642e813b027222c242ec85d027e2192973c34d0eee479a971c4f30a5e143a789c9031e264b8c439818712c623c4047808b0ae615d42bc84f112a64b960ad852f0276148c8eb850ea5c723c41a6808901160e1446792e18d6a073c09791eca5bb11f4319503986ce40d63ba87ce9f03022404581cc9e2702240458f8110e64b8496f889d25ba0224046808b1e26264c1528f17059240e2789c089011a022c7899033058a40d2970c385011200ac0459289039d4b7e044808d01160b8c96ec3c503993e0696e92df035e0224015801b011a022c1c2814b119e04e47718f7f058e3e0296fc1af011200ac00d808d01160a341c2814b119e04e47718f83058a3e0296ec8f1069a2274044808d071e1e0c1a1833105c608fc9058385119d410e0c390429a07023404583931a06333296dc63905cd))))) (q (q (q (ReplayFast.packedGroup 6 0x22f26d3c3fd1091365e41686be925708442d74929810e0214493ce590df71ad437d48af8d6a021c04288af0c6a18ec494892b118f1bec72c48af915e1ad4493863712ee25cc37d90f6916f36b41228e01101922be35a88c7116e18fc45748c7810a020412282cd0eba230e35a86c6916f1ad445b48bd827e4b8a45bc8a9112522be454892890eb21d46d388bc91531bec6d64875915e231c43a8087010218ec46188a92262201c4058809105a1ed44278d97094e22dc336866b227616ac29386bd119944ee2bc86cea26322bc46390f7810e021472c48af918618d445e8dad10161ed404380810c6e22a445784a89b4f230c9148dac90eb02040428da7118e18e431a8875118622f46d6880d0eba0b2a6d3c087010a230c72c880d0eba20240408085059621d431e8da7117922be1fe88ae9b47368c8b550d18d4e181a836c3550739406e26b83070cb920be003882ea0170ff49504ed98c36185430f8c089ceb39d48dc42d187420b4441148119cea3b644088edc9ceb44c473a4f31828648ea76acbd707fa2eca769c60d0c3618645c34b7d97064a8c5be4ceb80da041c6754d4d820e3532768c051043d290e52183fd14653b3e0f681549d9b172c01b4ec98a7a3e12757c3d5093a120a754c3a107652fc611b8bf09d47013422a85d30805048e0918cd08cb708bc13f46598cb203b432d4ea180b602d2743c0830232076c3734e838a5e14d429c8bca9ce714b42998938907b0d248c141598be24bda006c06f00da00340ac931f1d0d1bbe3868743049505660ac800d00de112c2289020801b0564377844508961144006913a8ddf0034377453189ea1432006ced5001a10f429847518ae211ea298c7510a623f2c366475180da20f43a8400d82ca00322d3d1f90b4d399e2b681a6890f02040438f3082b3003424381589a6b0b2417888411a6a0ed4386874320da0d841c34e6389661b3269ac2c90139121e0b3807300de121a48cc45d1c29121e80a84632035106e0db80f5013d056603680731d9605644088ecc82b301b40398ecb123200340378e851d5e31243d2843d005200640ad816502b23a5c2d48ecf0d9a121c31f863d08361bba243c4c300e201cc0368ea101ca0354731848705e20be475490d11a6a3b4a243ce7300e201cc0368ea101ca018c013926f0dbe121c7334e7381ca01cc0368027010a399e15c8ea29cc7039406a807300da006407c81051cc63aa405c8637078a0d1248cc06d00e610f448c85571d991bbe039806d0dde3b0476584551da11bbe03686ef1d063b22377c443087e399a006ce730dde01cc036800d1d823b44039806d08aa3b2a741c44926811d3e037806d0a3e1d3a006c00d0dde39cc28f806f00da3a0c2218e8c9ce7402c22e84571ce64cea837c2c90141402e73986ef00e6402c89650138c6a24b2739c451088a0034377806f0a3e404a377ced5087a00a401280190dde3f2c20e815106e6177c34f906e8ddf01b4739800d00de147c73484511ef913ae37784ea9ce701cc0368e7300e601b43d2843d20dd419e1529168a01f192c3684ed580da3b5480790671d61403e76a844b26413b5603680731d5e403c87b483d81ce03940148499247e0122006c83d1daa00348985133845620da898c44f08a2112c8ab4ed5801a3b5441e512f85ea487276ac0731ce920f6006807300da46e4768807300da46e476e807300da46e42238ed88e971d043b0458d8c721b32298c02900321adc20e400d8b1a0034298883d087a3b5421f874aa0df3f2c99c474b80da1d2c7e58ec88e9701b43a5906ea1fb009400c86b902a141be0368c5d0d993b562c6800d0a6220f4733c06d1db1211676a84a11ccd20f621e806d0052006422484431d8a20f44224531801a163421e807300da00a400c87a51d9614c422a88451d8114c6006806d00e63b42006c531001a111422b807300de451c80a85a920dd419e2289106a01f118c87e400d801a14c2805c46322653f2e0148019083a18ec20c4845883a106431d9338801b003421e80290032211420e84191d171adc3a4484580e601bc422844b2262402c2d49066908b44e480785a902d641a2298c8450a623a2c22893109d17039c07185931d153f06766912f08ba453a298c53112d610f449c8541266d39d673a846108c6453a73ad14508ca45222c6c07300da1634739ce731f82118c7e1458d8b1a112c7e5458d80da163473a45318b2e14c49969335087a155c99f534188863b1299fc06d1dad4cf62e185dea673009400c92cb02a1285650a86cea66b4ce442293110a624cd2988c44f2622457299dc07322914ce621e846508a24cde2ab933581ce038c039859322993f2e2288fcaa6671db41b546098c121a64302502b83ae40aa996d33308c61184996843d00e6155c8a7506782d6419a999c53100e64cb403688451d994cc631f80b309754cbe11192faa65b01b4224844b088e211476e532381ce00a4991532b87ae120a994c899119609144bd532790561db41b2532581c6035410e930aa64718dc249532180e601b475784491d6d1636039806d1cf211247394007802a001c2c6531f80e601bc0368e8d08923a1298ec6350bb94c2e037806d26154c6e31e86cca63304fc28a531789e6143298ac07300da11d266fc34919bd4c4e94e831e923314d429b8918a623039c07185929d17) (ReplayFast.packedGroup 6 0xa7c23c8c41993a37ec6204c9d8d6614f46204c6d85a633f2625c53b0a7a29ca620caaf118e2ab25c2c50b1f92166c7c74b4b81fe4bd25a4c25f1939283608d8c40931b04149364653899e194a4bbc4db1a7525ce0448cea92cb011483749578c8e255a4a5c1dd2581251e3078b84925303e467048fd85fe4aba457c4f325c922a631b867e904f040c413487f897e3aba20dc043083521d63069248902b07cc62547a5870a46623adc0f310291d3e071806d00e61e9436180e70e9e1654506460586aa0e6a243c1ed16910b661818b4a817b18e431b80c5017a036c05d80b910f6008424b40bd8c7218dc0628495092621ec01080bc818b224444780b8817f0164136407f925221d4457849b0d6a1d6c302807f017e46e40408085010e3ce4457863d05b225dc7938dad10161ed463684a8817f18140418081010e01fc78e80851e7218e405f80ed05760e647ab40bf8c0a01fc05f80810c0a0214043807f1e7218e40418f1d01b234b415d40bf8102021c06280bf1ec1031e11882b9060e0bec33e40bf80e6020404280871e72020c78e80bf0cfa1bac0f58f56818b020404280871e7218e45f88423090e021c04080bf1aa218244a140bf8c72020c04080871e3a021479c8d2d045901fe43a89290eb622bc24d86b5115246e443a892911521814457849b0102021431a807f01b62244249803500420f841f3826d1e6a3cdc7928f3b087e47fc43f407f90ea24a406288a90c0a22bc24d8081010a031c47e807f09ae134c79b8081010a3d0c79d8947017e00440018081010a112c03b86fd248e49d47a0407f8c0a0214040808310ea22bc24d80c5125222a406388fd1e2e4c8c3ad807f092a065c077832d1ab523f6041808117e21bec07684d709a60ae415d80350476125c0ce85711e2a3c7c78d869b24391bee24a8493006a0fb471c82bc818f1bec43a86051252031404080851e7e22bc24d8f3b11fa0084063849291fb181404080851e7621d449480c511523cfc457849b11fa031e26b84d31e6e031c4a3ce5f1e66246e149867c818f02fc001844b018e01da47ec081010a18d4249803500660f841368f351e4a3d040a585d31ece3baa43fc91b048a21fa063c0bf018e020404287070f8613b4413859723623c82447c01f0042221e15c80ed09251bee43a892911522fc43ad88af0936221c076830709260f9c37d488797e222bc24d82b9006a124c26b84d30df7021c042860912861bec2dd86328f6317c4417460590ea24a4062875b115e126c35a87b1110e46e447e81090b5e042c3ad8887010e020404286350c0a431486190510b3a223c45b89648c0b03645f882b9057608c430249418d0a159a47ec75b110e22bc24d80b900ae013c05d8083010e021447e903f1d4a3e9c0e18cd491fb126c05c801f17e20ae417d849b0172013c02c8296912f06742b94887915e1b2c36480870102021431e863905c20b6c4bb90771b5a202c3da84a90ba6431a3d8c875125203143ad88af0936020c042889701b6041c24a8493006a00841f083e71296224405e887b110e21d4457849b017a18d413687b0912f1d6c457849b0106021445492bf017602e400f8021009e016424b849301da134c15c887b0f62221e44b864111fa453c1a58785072521ee0ce87b78ae21aa41d047b1915e020c04286350f621edc819907d20f2070c2d7904b0b3a25941fe893a8f6f11cc3db891b07ee25023dbc245110d1ec6041808701020214254903b0f621edc0ce877f0eba224c43d48a992961d6e4578087010202143ad4893810602146e1489181b2036c15c8035092503164948875115e021c0408085018a1d6e4c688930c6a25cc12282cd0eb61ed44a340c590ea24a435a8081010a47e474780c5115208fc3638e01112122a60418087010a40fc0f680811e7218d435a88af1152126c03f90771ab6042c92c90c721864afc00c804f21823a9422b85d3123611cc19684d901dd356e04280870d6a19f43218630818b3a3c43a892923f21ad44548bf1018a036415c82bb04620d04302c083010e02043028f1d1a5b0e648204605820e0a5a062c8750d6a24a44548bf11d1e47e431a800f018a021c040903d090e18147a292a3046209b415c8f6300a601841838e651eba3d946ad85eb1a5918160418081010e3c740f68bf1090e19d417d8f631eca0ae42f580270476250c37584d90c094a8e040808701063c740f6807f052e01b433e922989ba0c1c0775041810e02047ab503d97e222bc24d80b9003e013c02c82b905f60a5a747c87512521ad445788a9093602fc0088003018e020c0438081010a13542498495006a00841f083ef07ce15b49148f17207640f405c810720823a3c21f80770dfa491c214923f8b764632914c08301022fc415e82b901b20c1418380b9073a3c7c78d8f150d3a48762f8860b128547e635a88af1152126c8dcc8970c82207c8a7c0870102021436d87b310120b342548633047e0fcc2da85e0a28b13646b548a98c7a18e44548976912322bc04380811296225c31a88911b5a202c3da9144929722bc04380810c7a18e44bb8dad10161ed425483fd1295224e4c68639112524a64948874a293138c2d0494789520ff44a351458952221e1fe888691ef37540dd487b8102021447b887b2277091416649299252251c4c89131917a1bdc8b850f79c5a)) (q (ReplayFast.packedGroup 6 0x1a0c3198f770acd250641c918d0fb6250252fc1550d42297c64ec9e7057e03b423d892787de249a530c2fb1979279e11d89e694bf0a7c23c8d5b0d6620e43ed8a6119d6327452f8a93030e26aa530ca61152a26bc0c38d869a5b0afc01a847a99fb14f467e4aab8a7a15045bb46a193161a824fac61f0d7924b6207892c937b1db40d68d2c93171b146ec476f8ede3db2493c3e10bb91a8657b8155053e11e44de898b124e26ec350498b93ea1ad44c58de093eb26ec79b49bd93ea2aac35a89bd1e7e3d5c7008f449eaf1ad44bc4f458d822fa279fc6b51e7d2aae4dd8aad12f22a824facaab17b22fd44fa86c1182d3d0e26b865e9e7f2fdc79dc4f51e6926f64de8bda9e733c545fb4d979b2e201a79bcceb15453cd641c8f338fb63cc62c285609e4f1bcc2894f15a30a3c52792c64b0d9d27d64fa814317b13c8619a867a9e374ccc4154f1589ea23a2789c585260d3abe26b8e75866a19f2408ce7510213a9627a8d8723be14326d1cda3180538060a189ea9b4715f45fb4cfd89ea45ac8ee88e895a704145754a5989e629623f3c7db0fcd0556569815498830c147c64b099c5a1452569c08f091a02cc5848c41039e15c42818cfd05d608c402e8ad299fb0bec15f801f02a13106584848b091a066c0cb80b3188233f41754c41811e310267eccfd06661baa67ec02701ca0afa620c23104b62b4a584c0b309161234047819d056646ac0e6857102421aa41ce8b0900320542584c03711fa01741754b078ffa201c31947358462178a350cceb0e6a18c20aac1550d4215c257ec6b3104a2b563e688bc95a70afc072803694b3050c8b349e78462177a4e0c5710d2626fe36186cc937b25e45e7498b8d6a37d467588c7181d26062bf9188918314cc95348bb8d6a050c910486991762794569886917fd22ee9778f3113dd21ae4358bc71b422f6a435c86b13ce300c56a88698a5a21a2435d2ef1e6227da434c3490286231239ac64715451cce72c86470677202442786d082ab0cec0aa46ad881e11ca19dc6ad0676310447286c308f20a7c0c0848b1176023c4e087330d9a1adc35a886919d621ac65781430e6921a635a89bf195e050c700433b8d5a122c24686c3053e023c23c86cd06762e1443482b303462302434c6b7003233f447288688677260415981a3091a023c2d7898b01aa02ac19d80369317068410a49818d861b34356848b053e023c23c8fa315fa00644728a59170a1adc67e886980e21a4434680730c161adc35a89bd10d2262c4c081430c96330a52cc339115126ee35786b3151d22ee4e085af03c206940188025057e1bac65e46ad88f20a7c36186cd11761adc3568181193a333452c48bb89161234361829f011e11e40d182b30d9a22ec460cafd006e02ac2d784bb022226ea45dc6b71176230446588ad0b7218cc2968da29537105425d433b867612ec4ddc06105d505560aa86c31376376423c829f03022a6c58386b51ba22c22583c6b519d637445834e8f8d66050c7034e5f84ba178a64ec6c7103e1e244048c9c9c0f46941b54e0384ba17926f0cceb103e48ac5e849cb939a18644e54d558a7614f45c549bd99d6207c915897490d737444de486990d233ac4354d3b801a245a67ec8ad128a24fc35a8cea99c33c4c6704155937627046208154997b0c1c33c4303846e0c0c15f4c41803e007415f80e90349270606c80d7057e00c40d241558d8637640aa48e5823a054a1c9c1ff16a505562458393097626ec361808f07e6060414f84790d9a23940aa89c115ef0cd433f415582aa0bec15f8027006203bc0a981e1027e2bda0aac73305d608c415f80e902aa04fc65748e5811e1b3423c8cbd05f60bac33f8c41047e2a1c54588e5151932f639982bf004e03bc0f08d331c0616747034c41853e11e433f8b85188126ee1c9848b091a1b0c04781a307320acc36689bb15fa00dc25d806118db0ccc1754af7997a32dc2ce8c9e937700640a98f13195d0e4e245848d012212bc05880ab072626ea54dca991aa22a6a4ddc08f03021b0c14f84790d9a1ab435b886715fa31b44dd8dd115ed26ee0c086ad053e33f40a18dd1137533f63998cfd01d205546574cfd8e660afc0188153195d31b654c8ceb15352bf615881a101dd219e45a886719aa24e21c9c2d305ae02443618c6d1a7617941c94ae99aaa1b421c9c29f08f20e4c6ad49c19cae1cd635a88391ba2200c72c8afc87271ad4047873303020a7c23c83930e6a19fc3638cfd1ba21ce46c98ae88e6b2bec4ec8b35069637846c94733860a4ac40f5802501dd0e4e35a8181053e0f2c0fb81e1034a00c415f83070cf6395c4e081bb0e6a1ccc404877f0c661a1c2dc839315f1395e35a8e019ba22bea6adca87151635463588cea9a770a7c047847903460acc01b8945115a1ad467585e5127d31b616b85e518d933867c88fc70b3a3f3252cca611ade2962636c09119c231b2696c50f0d120d9a4e0c6cd1ba22704323857f1cad33f66e888391382200c72c49bf9ba226fa670c6b303020a7c23c8ce119aa37444df8ceb137933863598181053e023c23c82b1034203bc6708cd510d233ae2dc918c99c321ac66ac6b3028648925c2c3070cbd166e293859b0b32167c835850b1f25166e5c291390b3641a264ec6330d0e16e41c98a5e98831acc33d8c4098db0b4c636867b0d66) (q (ReplayFast.packedGroup 6 0x41a44d649a788f226bc4d389ab158b0ff43598825107e33ac3da87f309520b1c80541358ea62bdc09a906b02861acc34084791e762b1404d8da7104a1ed43e684a907e60fdc5bf846f0a4e47d26d3c6b31b4d2b165628baaa0ef0fb48fe4f3b8d6628ac79d8a48a0df0914703506b88f21d4c42441358ea604d2834c81f101218c2828d33d14071824140867c917308fc99e4135826a2bdc45c9051028641a404d8cd50302280a834c6b30d8e1dd47b18baea0a311e452586b3054522e645c81430d6620943e68ba3013633540c0857109e240f6296850e97471acc363877514fa2e8a7b1c24506d52e8e0a192ef06d609145d148b9917229f68b7887894871afc1b583670ba63f1a45cc8b925de289245cc6b3104a1f34363877502864bbc1b38a431f8d04d609a8753924e3d8a318c5bb0c9a18b2151cfa724690506451867681331acc04c8cea826b29fc3408af7071211e43188f0f0f6e060409a86910d1a02640a042a18c86468a0a0c6b314fa48d43218600826b02143598a7b140222e415082a301364624363882523d21ce43da884b037606f425484a70da207640818141026a0fd426286e681330ff43598825107e48d43da87f305ee12a4805809b013208943a982a88c631acc67586310d8e29ec50086430eba026c81e82ca910f221c44780c5033a3dfa825d1cd0d8d4106188867e958b28ac562824506921d5281fc4d701dd29fe57b8f61092600d4530ca61057121263598848940715c41f68f62910f00c401988869093280c5508a7f07fa026c424503d862219e281dc31105c940ce2a08dfa9f9320948d283670f9a3f1e34485129f4f190c33b4f938f9a145253eca7b14fa3d9632692349ec7124c7b0c4d70ced3d763bb837c9eaf055c4064f458a06068c2b84f3f8a4e14cc2d58bc69e770ff4793c4f31e4d3cde35a8f1b89e6488272fc52917fd33861fe931690cf15fc04b468187ce134c249459b833a270210dc59b04361a04075847b07de219a60dcc1b10a5277e12e82e490cf0f8472f459b82aa086c4f6808f0b3616bc78788670d2a0e6c6e18f448b37086c2cd886b0d6a277c6708bbb17862b242dc83491b2713ec8c149df8d6a2ef447b8bc690d72a0c5428a8f10d315f4942459b82aa1a04433821b01d611ec1f084bb012200cc010815308f21acc6c9886b0466166c0f583a1068e277c27a88690b72460a4efc9df14b22f9a433c1e103ca0e7a2cdc39f03021acc2cd8df510cd166e359859b19aa20948f487e31056361c8b589e29b27086c1198a9d1b262a42340c1550d020e8434a8f0e8d03086c34081a69b2716149424ce18d6a260247bc57d2311219e66a89e88d0300cc757847a84671acc4c0421b82aa1edc0d081a30302122c246808f1e42364c340821b046624e479b42338d6a08cc484886319c207fc04888f68467023c1948f1b1e760b941198f3f0735086e047815509161edc0d08f211b2606047ab801911ca3384048821b10cd338619a82e6843714a410d855319c13d5e047815509161edc0d081a3091a3cda6c9c5af1e1e1a541cd8f4501aa0852340c9bb02aa3c843db81a10302122c0478681150a26a44568a6506521b1c17387390122364a340c08f02aa123424587b70342068c34088b51e6d1a064dd868125da232a340c155011e123424587b703460684790868107363d161948f1b1e7f0c3433e468186b63cec29486809e770ca401b80b105cd3cde19482e505ce02c412780369e430ce433f4f1b865249dc0774de18106020466a4dc389ae3c82696cf1b22d5327630c861d14e12c362c2918893c307f44e2492181d60ec248fc1fb1c3d241630c861b1715231e35786b1154922c600689208d430034482468190b622d445288cb03fe387a2d1c00d123d05560aa86810166168c35088b1075a073c944815105d6007c17d82be916300c401982bf01da11ea350c0e901d634b2319c1811b85168e3408155053e11e436286a1161a168c3198dd90d6a3782319c6c51bb2168c35080b3053e11e44f088c70d6a18cc3438567107e06041a188b093c31ad44f0497986920da22d1c6a10d8a168c4bc8c9d1bb22f3a64ecf5717b125e63628dd90d42168c64e86a10b461ad45f4897917e927b601489ec8b471a845fb8bdb0d6a02cc23c85a316a247a441c878f0fb6361c0c081cd1caf07dc1dc4d5b8d6a12122d1c4f508f224ac2d14cbd86220ef257dc4f515f5327609f86c0961b0554586868097d706046c345a3980615f447487df0fba47943f485290b46143c0fb812f249d2c365868f20918f13d40598479100e202c8f287e3118d2c3626b847b07c24cc2581c03300420542350c6c51bb21a8257dd16b105606b43ee850f1b0e297e0978181039d27b6073847a928308740e646a1853e11e46ad8479053e1acc35084f5016620fc41c91e50fb6231e6c38181039e04bc289878787e64cc2350ca9519d62a4a340c1550d420a7c23c8a5f0d021e1c57d8c9d0d6a33ac4638bd113da25045864afb8d6a0a7c23c8c9d13c333ac4638bea8f0f1a8452f847913c21e1c4ec84f50d6a3cd23c3c29f08f21e1c35a8f3b15f51e1e0c38dc30f0e1f8c6c38e5693c305543508a5f160627845de8143197938068f78ce4997b1ad49644941830e361c8f08dc28d031a0433b46838f9a1fda340c4d7060e34b22b3c9410d02) (ReplayFast.packedGroup 6 0x4d61d8839e8133026409a86370c6a18e444287f903fe2e5c4ec8a3901362f3c12286b5103e209436d8737059a0a7c3db8181169e06f20ffc7f9026a18e431b888501321d7431a89d50c72267c12286b5107e0d0c0ff48498a3e3bf23aec7f90d6a04d431c8637110a026431a847913361d741228849048a18dc561899d86921ad4647475d8d6a18dc34086350c721d724cdc6b5107e0d0c4ce8aca9093026c40f92350db643023aec47923d248d43ae877921891fe609a86390c6e221404c89fd14ea26a404d8635150e1ac4545863714ea1a0423c881f246a1ecc321864d09522a241f983f9134d129e14f8d88813304d431b86350c7211e44428099094e27ac4d789a320f22742253c6370c6a18e435984a71092050c837871182863cea253c6b317562a84524809b0286209439b87cd037e07dc92287f8813311e4388899b158a04d431a86390c6e221425380990d6620fc1a189b7133b0d247b38366894f266c04c8711026a18e431b8885017a01fc253488f8ffe1e9a253c09b02861acc7a28479103e209466a86db0f661cdc0c084a7037e15c43db81d502060fb414f8bf1111e124c91f82cb059a054c25e932f1dd1266e3888099026a18e431b8885133618d431b917f139d266e04c8711026a18dc31a8fa317462eba388c099134226744cd838908f2091a154cf930fed091e1fe86b3246a207c67586510fea1ecc80584a9094a091c15480f90e21266e4d0899d133602624d5c6b31f91267609a86390c6e221404c899d02861acc41f83431eda281a4d0c1350c7218dc44280990c6a268452c8a4a93370ff40a186b31e4d026609a86390c6e2214340863508f202644cd8ac5135526d619f867c935718dc359883f105a37f4540499b94f626ac04d8aa50d66207c41f87b3105a12a41f983f714de384c2374099826a18e431b8885026a18e423c83890c6a18dc4cd8a01013227ea49fc57f0d9d2216443887a8ff316bc5fd4235868219fa09ac98b026907fe4d689b4826b07fc5c9813515ee11e42cd899f13b226a44ea82451f4d07fe0ff8b93011e2bdc09a8f45046a123469d8415035e19fc64c9181097510562f285df082a38d23a9c6b50d8e1e543ba83650d0e18b432191fb0cf907fe5c9813509162bdc0ff85ab0a4e16bc04784790ea61fe4442893f048a46e44a28ad5166924fe2d7893f15aa2cc2442c5af110a2b5450947f98b5e22b456a8a648ea707dc51b875320822f6a3a9c1f70ea641045e982450b72430c3f787f910061e543168643197a19ea3a9c753146928de5458753150d1d7651a8f65146d07fe23c8af7026a2e4c0ff91df0d6a122c0478479227247d43ae8f5717b51d7623c8f3f0d6a1b1c40f875d0fea46628fcc533178547d68fa9167166947d635a848b011e11e443c8f5797a6253c7ab8b38a3df0cfc1e351998d6a47bc12292352542190c1f991990cf947be8b38b30a27328d451c91391425477e23c8135172607fc245808f115a2a2c5438a6513763d5a0ffd1df03fd21f643e836aa3c32f0c30e8b60a3bf1ad48eec6c70f2a47360fd83b883ff2a2c5438a85137607fc91a86430d8e1e5465e867c9eff4c14368498f8406169a2f1cf450916067443d85710d4a1aa4411839d0bc60c142578415057207347bf8027131d08d6362840f046a17742f2819d1e371a9c41146ad8d663c6a11ac40f0976177468e86a70d5a01cc11a5181882a460211ac6b7081e12ec2ee85e50d4a1a6402c8234a37311e47d3c5b91f4d1d4e2dc8752a3571acc9614f579e1e1a4c91a85710c863d5a8ccc4bb06220244167517f848a45be35986c70eea04fc1b55167867e22a27d3cfa72185453e1a4932722d541068b588330f2a41041de475383ee19dc33f864306221d4a861c5b925420fcc25d86770cfe024432183110c5a45fc1674fa78fde200c7d3862c9eff02a47bf4fa3848a3a3a56acf0f1f46430a3b9cad50ee5430e34a820b065e03bc33d83a520a1290e41f8343105a47945215051860e0e6a151c47905453d5e0d0832f0cf52e4e35991e9109605020c7c341031d29fe2d585271bf5275e3078a168ea73d5c316413594fe21ec09a875313521ad44ec868108f2207c404863113ae2e4c4ea89270926135c8284b9388f2276435a881f101218c44eb86c70df21a0491a86430c1209bc86189b48ea71d4c5c950c787e61ad48f4882b10f241ac35f845916cd2e4e57b8135172628e45cb809b15162f3c12286b50d8e1d7482082cea0d721e4293846e97271d4c09a8af708f21a045c990c720d544e61509234a18f1ad423c82a317a541ae54386b105452e4e83590c70d5e20943da86c70eea1d745c9809b095244e412290c1246944e61f986af23d220ac43c86bf0a4e11642378b6297272e4c122836506922b0a863c6af103e202431886c70df228d451b9235218b190c3048a0984de2824861c34906f94306167864320fb0c4433e506b8d5e27f453a8a87013616e491a8825107e190c32687b50fe62a242548d0307e6269e535867d0c120a24239413594fe21ec57b8135134e41ac4e889a320f21d4c4f55079848a0ff44fb86b3104a20fc3e687f30bb21a14296850ca0d71d4c57b8a7f10f604d48e4906b08f2274c56289eea0d71acc23c82a31341369e12289ad86920d924d3c6b30d0211e44cd89af134e249c24984d720a2)))) (q (q (ReplayFast.packedGroup 6 0x312c2a38a6a9a0729b42a08a84963b151c58e4ceb9592150455d4cd581ba299a647c4f32355310604580231725302e599839a9803009c11e82b501dd2fee2bf91d697d7022c016892697d33ff475981671f5d279e49389e7074119162dd86450c5d1f9e2d087e70ac92f8e26a8592979f181c300827d0cbd2f1629c8f8497870f2414683ca975701b40398472974707940e54b95817207425c9c39d073e02345994b89811602341cf4b65966600dc0cc8926969f0d244ec4b3386b60d7401b47c9a3d21e3c3e44b298396073c084821c95f7305c18b8a5495ef15ec8c34ad5946e26b2566c317076d2b2e17d82b891f31adc47c4ac387c2124a550c47d12ad2a6627184df16e1152626f8549131d2a5627184df1711169610185a49527211c3674a8b841a0f2a544c64710722a1e8b98a4894ff177478d85e494fb20e48b9922e931718d44c54a778c0e180c53ac4db086529be22f84a494cf03a40f991d494b30c5c7bf492d8c7624b249fc647127d29262c286ce948713ec79847938db61e4c1db4a3f8d4a180a41dc5470c3e20ea51cc6b70c763c3a51bc23f0bc1221e2e185e08bc721ec443863b0bc5288e164836a94131f543ef4a019402186430f8b7e9403302c30e8b8893ff18ec2ee49fd8c723c3a4f6c13913b31ad48f641358d6204d23b7c13903f61dba4ebca411b4e2b424dbc5bb181126be2be86d2934f2b5c4d1c245133924f602b810b0169249e1d0839d10fb0c1415c47f38a4e367a318c6371e1d125e2e382530bbd0a8e2e382550bbd086e5898608837b21f495041558d5e383441f40bd8c62300204cc099037a02f41518bcf02aa2a2c5ed8099147209148de86b5107e0d0c3f983650d0e431c2ec415582aa026424b821b0ea718d4493421b817a0a8c10d8a3915162f3c122899d15991cd6326833b0c61121639a82b885470a8c8b382a30132125426b89b487df18e46e642a3813206f415143638a662f12151c099017a0d8c24283ef16720a8c35a91bd08f2125424b84d707c23d945998b290b721ad440f87f50cfa1824681828908e62c721f7c485013202f41b1875305461ad48de8479092a125c07680eb09ae0fbc6759235053e19344d38bd690d70ec41cd4753813202f41b184850ea60a8e35a863705451d4e2dc91bd08f2125424b84d707c221ac3a986b5172a207c83587f51a062d92435c60f1b2e18c2242c485017a0d8c53e8bd2890b02f41b1809910d61ad423c893d178212145e5493d934611e48de893d0d6a48d441f8643105a356c43c86bf0a4e478433e8609051211d24d1c7f7177524f635a89d70fee2f12435c0bd06c62f4c5e187f78a6621e23a9c6b510721ddc40186770ea6182431c824514110d8e05e8099127a026443587f70c6e16bc1b1815513d91fde05e8099150646f424a849714ea03b407584d707c216143fb493d837a2a1a435c0bd013221aa0aac63902a91fde1d8911521ce0fe448d847314d51c4678186c1927a1fda1b1c4d7048f18dc33b421b813226da0dec6350379054e35991e8826b469c78140bd8436026431b89fd0c72125c01a80210c6a09b401980bd237a11e409a82470b56149c360836302a62d3c4d7871113450d8e359836302a2073c0c091be8d8321e460642478d6629fc55641358d82026410d8639017a18d431b89fd092a16bc0768497006a0ae4010826d0066135c07591bd011e11e44ff89d9071204d40d78151039e0604123813f135d091e35991bf048d27fe3608099043618e405e86350c6e27f424a85af0b56149c0768497006a0ae4010803309ae03ac359808f08f220943f189d9026a05440e781811b0e21e45f646c188f2026410d86390c6e125426b849701da00d415c89fd017a18d42d7803301d6023c36089d99256069c8ea83c30cf91b062d585270d8216e401080330d6604d44ec84f502a20ec40e7839b03020d1c8ec8d868d8307dc5528a931c3e299c4958f670d8127f604c821b0c6e125c24a84d70c7203b401a82b9004200cc07580db017a26d409a821d02a20742123c2471445269e1d8839b0d3a180210dc9ff0132086c4fe4363947e2a545f48bf7048a16ac293813f1a59086e04c836313fe280427a847904362ab42d58527027e143c79987c48437026423c89a7043602cc2d5852715f5280654a913117ed27fe1b1809913fd1cd62e3873493ff11e44ff84f50d663cd24ffc6b317ee4bb45f149cf90961b421b1c9cf06c602644fec5af1ec227b64f6808f08f6358c01081091e1e485c05a8695074231041ce49eb80c210724d3cdc309290d8e04c81bd06c5267e32686ce8ff30fdc29d850789ea46aa1b1c9cf013211e44f5836309ea1acc89887f9134d0d8e23c86b306c629044d38245107e0d0c4d68ad086c71acc4fe85b9133e20fc43c85070fe61ff42858363254127f64e88bde93d727ac35989fd1e2a2a724fec4f50d6633f454c87f98b72463441c9183053e1f6c1a387f893d71acc54892ed152d27665498a77158a27fa4eac3b123a9274629e8878939f02640aa89b79d5e12520aac21b02aa0cd447149af8d66091441f8f971f320d0c8f283690d12145c28749a985720e6a4d3c6b317fe3c545f649a1821202d24cfc6b31485266e2938474910b1a3434886008ff32fac1d0475d868e0e820ffc69d0d4e180209ac1a7026906f64938f6108f5) (ReplayFast.packedGroup 6 0x90c31a80bd13ce060427e92ef126513f62be84850da6248c425847d0fba38c2121c097012a090c3fb84fc8ff31abc4c747f786aa1abc32392ef14622e3c271895d24062cb227ed2ef177d090e04b84850afa1abc12187f6812f025c6018a39012e2f6c3598bf70a5213f204bc09717ce28e404b8241012a2e845208bc112be1fe405e8bf88ff31acc1aa864709c625749018b3c8fcf15fc29f8a14812f025c120809512d602f45e586b314fa301204bc097012a0d5490140979472090404a80971736253c23e8957017a2f7204bc0950afa090435984f5012e1f9c05e9187125d025e359857d12ae11f429480968fcf13d43599187177102f61aa8beb1276370c31a80bd263a177c0cc92508b4709842f04241812a0d549018a39048115261aa863b13ce066449d8beb1b8617742ef840d04ad12162be853d1b1a21343694241812a0d54120854917962f1c5dd8b910d5e11f453e883917921f6c31a84850302379a2a4c2410b4615246018ba516ee2aac79845a38d662db48198be68a9302541aa82410a921acc78d81810b4640cc5d345a388fa0fdc7418ea48a931acc5ab89890c6a20e424287db03023aba04bc0971655090604a83551e36060412085490b4615f45cb8b6717b6137c3578547240115265e08b2d171e1abc2a445a38b461f9c42c8b9a8fcf15f423e84df1d061f9a2d1c86916d5090604a83551e36060412086350ff235542d18b9d16de365c47b45a389ea168c43b87c48b470d5449d8beb0a1a0fcc2ee85a31b851fe63fc86b3105a14ec41d8dfb174120ee3fc8937105b1acc9768b728ff302541aa8f1b0482060427a86350afa37343ef87e30fba20b48f288510fd2267c41d853b0ff214342d083f308aa404c35e8bb2907720ec8ce8b5c907715f423e883b0b8623fc294858b0a9e455241dccfd170d090635983551e360604120896917ee2dbc41d8bf492d335542be8dcd0fbe1f7441687e90b422a545db8b5913ea2ed2120c3551e36060412086b312d227445d0883b173d274635983551e360604120893712d32d5450e8b1f16e22a644b4498996ee29f45bc49698c8e257618b92d0812f080c04b42418d66090249dc14904d60de249bc3f711ef137c29d857f23ee470a47ac493004222e60a88f1490ef1f6c6e647f791ee2efa3dbcf150f6b016c0e7457b89f615ec8e845498a922d7a3d9c64714b11d761ce87538dca035c0f289488dcb0e844c4839c8ce30c5c33846e188261782342c3490a95178e2c291868b4f15e436944ff8d6a20943f184fe8a9704fc4ec44ff89ea12a2240ca39012a13fc24089bb0a962a045478a9d0b4e2aba2a5c4811376152c2f1465181b6164a2f1c481150a26ec6fa4481812a12042e0c579252d169e271852923d21fa40ce85a70b4207dc2bc81cd0f6e03142b944ff833a18d427f8481090a1aa42ba87530b7f1354249448587420e7418284848a0f04bc0e544ff965e18d498e89e70826102c354835b06ba46a42498574890306742f18572828b0a7c3174095812a26ec0a28a971bea2a0a0a2c095028a2a3c51c8a81153a26ec27a8af71559051604a89bb11ee0512121c647152509068c28dcc828b37d45424137827e4baa05ec63513ce29fc1ad835d11bd025651c8095017a2f045f38529017a2fdc5e08ad109e60d2435a883f068646ac43b83f3028a2fca05ec481017a14a424080bd09fe13d435a883f068620943f181af07122e9c4b68969148a2b5c4d683490486090409b89d889ff14a460140bd89021ad428383f31072200c8b984fd1e662e9c23e922f017a404c60244fd8a0e20943f58c03176e3ce42be924c89031ad441287e317962f6c47a8b9a812b02543fb86b51bea2eea04aca39012a44c424044f9853e1d7227bc635267912a62c28562894b18d42f244818fee1ad421e81af0b9e0e2449d893714662f1c5c8847d104a20fc3da87e306862b241a4836706ca090c12081370d0a13f427f918d0db20b1c3cc8405095104de8c387fd22f607742df81170dc9025651c809514d604dc2528a8114e62a3c54b8aad09ea11f424044a5812a29ac4dd8dfa826f29ac53c8a6d153a2a1409b8a90812b28e404a448187ee137c28684a50f661f2a0a2c5c315a904de1fb85c0812b120409b86b513a2209436388390f6a1f343f5877510063ccc5b98ad117ee25744b08a41174214ec1fb84df069246ac28a84ab0b42129434284f709f2051404a84c90b060d9412082c70dc218bc328926e826f12040d781368b8338b429841378d6a0e2441287b50f9a1f8c45c8ad7174e2dec4b689691a062f9c6018f2706920fdc8c3918308fa12a462581dd0b8216fc02181370dcb062c39786e491731ad441c91730d8e1dd443c8541155633ac5ab8b6d08fa48bc1a4906916f20d945ba86351171120635a8a6f1e662d7c2408bc09e671ad447b4a6f8d6a2e445e58b6117762f1c23e8dfb104a285c3da845914dd3cc61fb85069e4f2e9c6818be722f6300a78dcb2f1046249c00f80350832178278ac1cb039e042405c4eaf89ea45ea242c485057238d600f80350831384e02a82969b9b13d49194dc38b8e17145b24d97973a0fdc5b74a9b8c7602bc54d4d5b95ae14ec5604b2f8d4e171c4934b1d963a2cba696cbdb25762f5a681cbe709ea2f2a625c513179529ae5358a73153a14ec5474a6b9a06)) (q (ReplayFast.packedGroup 6 0x50434a86c5015e2a0a062ca81155a28144ae8a96815f0d541a38095015e06a457e809504220d545ed8683178213ec2c280c48d070d541ae84ad833a12020d4c6b1151e2ab452d85b909e61a2c3eb892b0af2473a057c355068e129c34180af035216e452a8bf7182e29e45a841a98d62364c36040af86aa0d7434a86a9012a06bc3628389033a38e42ba8589011e12340af89d501ca2ccc1c38481007202bc2d48f53095a44147fe904721e224a40d492868d0728f45ed8acf0d0616e459644a78d622a3c5568aaf0b72191c27984a68d8313cc3ef4683947a2f6c5678bc109f62d52298c35506ba1aa404a819d1c7215d42c388f48a1b006c0a888f289ff369c81a8530894f4b1436843a794ae091455742b58d0614c20a0c09502820e9c10886fb0d820ad45fb858504762b9215ac50d0dc6060427f84a707fa290415a8a9689ff2e8427f8a808a1b0254108875d07fa13cc28687cb0fea1f24805475d97422b1c2c2823a8d8305041d3819d0d811bee0a083a70d8206040ce8bc109f6161443b8ace8d83208c49391bb0df50e9e36083a714de2a52371c6fb124d1b0635883a7161a2f021d3c19d0eb90ad627982450d81050604a814104220e9c15a85af059a165426e863723450b360ca8cd4856b05041d386b1056a2c345fb42b5828229bc15a40c58b721ac45ee8a8f0c8e1b3c062884c856b0e9c5fc8647074e2f04279809515a2056c5b286e30d9d08ee279815b10ee148c0c087d3039606b442f41418d6205045a88b0d17ee166c57d8a55012a067449383a1056a0a7c5ab8209039a02443c982ca82832fac04a86c5047618dc965859b16da1b1431b92cb015229bc0488a4112be2a5c5b7824507420a7c166875722e605022cdc637012a06742cd8027124d08ee358823b161a2fe452087b3167908ee04a819d073a249c1d0829f17e20c1411d8b5701d6162432f8e39112e1a6c23c87351b12202442786d10c8e180c60a4b6f832a070c8cf85ae96db18dc25c809909aa358a2cdc19d0b360e741d091d30b0e162493e4b658af224aa5afcc1b0da12d6e06d8594874f06741ce83a5074e2d5a5acc847201d2d5e5f58095033a249c8e9802701de122c2c3889696ab16e44d349e78af216ba4d3c6b1134d275e1fd8b5c8fbf1ac456889e713ad03164c48ace812b03143ef809516aa14e45ff4b55818a1f7c04a8d9f17fd2cbe2e48ecc963f06741ce4a158b0a45d2062ca150a72031250aca8b01891b8e3718522934f09141a48a149273094412f803690d3208c0e083768fbf368406247db885e181a3e4c23f237508ce1d8830d06121822062c0c5012a2ffc1198bd2818b249452280c5134e2a7209bc7df23ca04da388d2c50da503161aa86b90f92249460180c51272340c6d8823f104606043888c050c622e9c79387db20151c461aa8823030224e45f38c030b7225ac5f586470e2221a45bd847908fa0e14128825f174e0ddc5b281c5081212da062c9250d6203145868be694cf18dc25d40c5924a0d540ce882306f241b493083a117d61f2456b86e514ce07942b980c5039a14bc2a984af02b640447f485d3204924e61aa8b2e8f9328f43e48b1f151d1f265e587c912722f0259dc64724b648c431747c986aa1f24597c19d104646ea3e4c7c917952cb612286b11b4e0d244a2876b0dda15e42788e38963f09144ce8ace8f931ac43e44af79a2a139a2b1c56315ab1f8c6d947c98f922ce2562c5b90d6220f2283c1810a0d2aae1a0867c95331ac451e8a8f048a412c56747dd97ee1f745d04a95905a2e82548c6b11be92a2e3588dfa95071904366487782b621da53fca8b01dd255e1fe83fb16b521de43b85628d071a0c95046c18d82402a4a6c18112ad205e4a688168953060427d84a894f30c5c78947118c360fec2a1871094df1ac4586495789f616144ab4a6d835a4b8a519c47d148528c618b9304943b0d9c0b2837e942b31c44d649f589b218224f3c34918e127463238922896312c4970499f869204fc1b3498f8d6646224c4c3490ff925a62bc918892cf0174652495b92b623da49cc57d1271257623e8ac492b31acc54949578ac61f8c42886d292ab191c47b49458da647c44d64941926e212a49cc6b1231124de35891e892674bcc14b49258d622602491c33b11ef16e431748b98d8a4ad449348918eda1c8243bca090a4521a66c388599eee18b241dc07318ad129e23e83fd0a623a943e581811012129c1d0482d87fa323a3fcc2450fb91fbe41287cd25f91f6e3ed87ee8fef0fa421d47dd8d66469c8054753860e0ae237dc01f006222e22d2c3f7226e44d424f8f5e89fb04fc81c448183960734121c05702a102562408095033a0d5427e8243012903162b986fb018a224407589408a932f8c2ba424386aa0674411906d07422d0c121906d06aa1d4a27ec927004e1522242d17722d5090e0ce83a70782252406d88910b26225a120c12702c102f697f85a0812f28248b240959472090c04b809506aa09042428635017a279c49c892512aa259c0c08eaf0fbe39cc6c644858486025c24291c9178d121612180970d5e121453e8bc8890b472404b42439472025c04a8241048613f405e8945090a256227ec35509fa2ef45ce8bf50a7a138c3fc9203167513f61aa86af0afa12145cb8bd909c6480c2d28b348487025c04a83550482) (q (ReplayFast.packedGroup 6 0x45ac33e85af10660c440fb81568817220444182610b86178427b83f3145a187c50d8413081629e45108379025e15145844dfb89aa12423efc5390fbd37d608682169ba30a7c6724875a01e4a0c43a4dcd86720f2a6e1c6c3259536ce0308b6c9b631fa442585a10cce1b3a653c52d194e45aa0c1c105030535160328d448ceb19d43664d97820a0c7c27487c30ed1364e24e8ea29b1b0f4c220850b0801356e0b8816b1edd348e691914e9aab01c403682989a5303f403b46e79a521b9a69ac79d08051b9e37388ca9a53368445a4d23847e0a5a685cfff20b23ad2421c4cf0446210a681c1431ed90e3e1a5838e991f20843bc83808dcf22d42bf80e701c6164c647894f004a00640a88553027e3f32213c425084e1b9a67ec15b11d9337e28f909e916b337c45a496b82ce059474e48b58aa622d2470c06f00da3a3245ac96b00e601bc45a8539202d22d6681800d19fa25ac037806d0a723a246858fdf16ce03ec45a83731fd245c4111803f105201dc8b986fd1c7e056436848b592d614e445a88e106924b344b54d0b80de038c06a821d0782401a681c96b00de14e47fe4cfd80de01c44b585390aa63fca675d27b00ed337e0ad88e099ab0d341be4ca7a36620aa652c07300e21822647ce73129e14a44b5498d85e626324b9c63d1c0525960f9897281ef03dc4b242a38c7a0a8a463c6b5118d31c68de8048944703cc69a483d8d6a20f2421c5f1108605621ded1e9107e1e3c1a18a230779315e1628f4a866f1acc9094327866e0c9c07744fd917a0d2c27e4c4b82764882620c05f2382053261ec25d2679306e0aa8ae497eb09f43014bf380be10625f5c2b1073d231609c88c48d7b0c049554631a2ea1af229dc0e901d6197a014c6b70c6a00a4130898a805318d4468867f0cee0c4432180291efe1a82014c635005218c4464867f0682155429d4bd98116023c2ba46318c6215644688e8317b12f8e8ae914d08a23b6a5ecc38717930eac872432d865a195c33e48d18c6a2342318c0290d6e18c2535c0dd01be0ec462040298c6a1adc014825d131748342ef48ff820e02e242fc2111c45176e0b881651cfd150629c885e805318d40148c3c8a7b03742c940298c6a00a433f435f8bf61aaa129c21103a100a61a08253131618d429e82630bb60a3c140828d083223fc017802907be0d7c293853b8b660824691435fa57e2de42aa910b21f242d47a98eb32206427426384510bda03cc17a882e84a7483c8e0863513161adc188833f06824afc29e823f04c6176c129828f051a14ec20c88ff06be1c541ef83e50d76179c2a78f532216440c87c8eb3220a03e496a453d867e0cb431a86b7267a177c34f86a70d32171c694827f00aa150229dca6b0a76337c29e4541870e0a6229ec53d0a812f1e0f083ac977f07440e6811d251109ae02f815084af09ac12b4bbd83ca1b925ddc2a51ba12e7e0e881cd028e2e7a1c8c2a507212ed67c58e95261a39ba5d9c2c3076d2e961618ce4973f022c01b4b9d811602341d04b978c6a177a5b6c08f16d92e460f9839c971f06640a381ce970f2e1c8578f47058e42025c3cb8705860b2479e4b879e520b1483d48f5833623d25bcc2fb05752dde2c985729253011c4944b7584620af25b7c35506ed2d563a781cd03a2022c5aa811d194e017c0248b6d87c200da5b3cb671f2239dc0b58f7a96cf2d6c74481711fbd2d6e0b281671d352d5e18282be95332a645024b55806a00c436183ad242a03ac596c4990091151e2c2857f17cd14f667585470a792ca606b8b5a93771ad44dd4b21861a198a58ec1930396078c0964b158a06066c58a85bf0ae92c562b785710926066c8d44abb89f613cc5e04ab9832e15c229ecab9157614f4560425784ae29e40a38376961715fc5854afba1a6421c16190ba954f049c3554a9994c60a945564a958bbe1a9c2e285c706f22a2e0a3803694f30d5c1ac8036942f0c2c13f486990d22ca2504cb190c9a2c52302c5390c09275e05984b88a83356c567453b8a822c9c59c853b1681150658e85410a7a2c824eac1671d79269e08f81210d5521a60f381ca89bf137c434495f814e073247ac5030ae121de0f983b090d30fdc29d91368faf0e94685479390d20dd2302c52f1671122605785270f2612222cdc6b1142d158e26c8474896314bc43b44a78a5e2f72244c0af0a4e025425386370c6216cc2d586950412166c37281c30972358c24491a0894f129c29c80ae894f02bc3028527012a16ac2bc82cd094e16543eb80e101da13ec4ea81810ac5129e362819d0dca1aa41a386950df6129c25886cc90bf14bc42f48778a6e2d9a42fc53716d518160578527012a16cc1aa809504121b8c3728379033a181407687f98b2a16aa302c3b11b6e18123efc52f14791f5e2978bc08f97479c57247c982b6282a062c4fb08fa16140628a090ac11e4e8ed80948ebb183c30c8aa68df706742ba46e38412070437246c181b2035c1d8468b82b62b92341c3df086d1846557861b14e514c62dc862c89ff0a6c9528294856b184460a40c58b0a03120a0c3851c4502be54580ae818b13ec8e740af8282031405741a987fa275a062c6950c620d5435885311532031415a85b909fe13d40d4883d141513fe52087f917410ad652a8bb717ee2b941fe84fe835313d42dc8245056a0ff44d38ac6815f) (ReplayFast.packedGroup 6 0x3f143de926f09da16048c44fc5802a002433582f3020a3f1418f82c10bd2112418c86df00ee18a472e8ee9050a3b9c1618bf11dd53f16224866b020a13043b1876924ca1f0c93a818309da0f441eb857f09363bdc2df8efc9b433bb4179810508961ec47748da105063bba6d0ceed1dfe17a4225866b09820414773803f00ee1c1438387ff0f86188c6d084ec9f7b130477c4f69a4d63b8a7b0cf611d8e112c89b4f61887e111476b4f4b80f211da791c54523f11f5631c83350fa921662dc88588cb7196c14e4e95a0ae3a540b78fd89e1305bc0ba81771ed13c1678282c705863c22782cf05058a3f9276ad29b1f7939d673a8fc509423be273ac4a3093a3bda71bc539180614fc5ed4c7d81fe31f44194e2987a649d26cdced518113616260859f088e13b25cfce5b1c5617c46ca4b7780c2107a535c05b0d6e0f847b04833893a20ca0d8c1b105d126d62cb854e92df25bc2f585ed1c5d25be6cc85e91b09256668a84e892a7016c7a54915953e11242318c488b230e840f5839a8ac313d47148560875f16441d780ee834b04a40d248cf83f62d7a0a1c1431f8e2762439c33f05391bc6279903c8747023c046808b07461aa42ba450d89ea04ec28744f78112023479141c984c213da0d8c01b005a233a011c1b1105645c401141b18de2008a06ec0df01ba0ecc6cd402381ba034c01581b112de154c48a8023042e2234286402392a614fc044808b004607244ac81fd10e5008e0118089005e00ac00d802d136924564b789530a7e037401180d3011200bc015801b005a245410e820312b226d60a68b9f02a12566044808b03923e4409d88729263008c044802f003600b45cf40939f9a024a467c33504d9216623e88590ac10ebe07080dd011e022c5bb41b18362233c44e8959136a25fc46489311326240c1528a6b12c611f406f80dd011e02341d790b894d7023c045857312a615e44c749598362190c464893112b2264a4bfc02f003629aa4acc0e101ba023c4ac89630b2a11f427d85851c6e461a4acc08f01162562467c1b1119224c44c9808f011640a44bf8643119e25662b989530af22562467c915005e006c4b1847d119e29ac481497f9cea06c2467c643119e25fc5c4c6b12469233e46a9024836340cc81c89631f0221cc06f80dd03620ecc7e688cf0d6a2c320d8c08b1712240c0d89042a073037c06e808d01162f643548ea91b3540ce4c9899901c2037c32f8647206540d63599298a067037c06e83b11c1f1b447078846911b3f34446502d854a2ba48b45025919e1ad4044808d231e40b4188823f05c5405e82a816b1ff13eae0b38faaa023056c7fc500b8c763e1a801c6b5231d3ffe14586069b373f7c6cd4ffb8c8648127fbc69d21a13dae0ad8f6a9fe70b0c7764fe99dce174c779453d81c214f26cdcb891b36024a7efc08d01160e7c0d84fcd811a022c8da4fc98c6e12e220ac63b08293e9e01985011a0315d4680856e91f712ec25c83f308f223ea7ccc2e9021602da3eac25905c91e460ad83b70faa1e4254fcc5d153e39127becf7d151d3e5e35c8aaf027e2f727c9c10d25492a8e225845715453e2e34a86cb011a02245ce82e701253dbe365867e95473dbc7154a9f889638aa3aec75d153e184c5514f7d87fa2a027bdc0ff01fa373a7bbcd110c0529fe3438364864f0c9c53f45d5a47a17527b7ce1d00c23d2a7b3c22305e218a27b2d2470f313d86257841e9ebf127c5a54f57828627327a9c05518713d2e35b8c389e8f2d8c30c8b689e7f1adc5ea4f3d93ba04fc4d9485d825e1ae4479885c97ab2f4c5ee860d17ad2f3635b8bd50c2618645e64bd58d6e2f443078bd49e771af433b4d8d80963632068c10501a13ce61c291ee9e6b45a41db829f20750fb61f6856908f53cce4d380369d9f15d4767856e9e630acc1d045df84ba18f42ef46bd89ba1af25c8c1ed17213ca60ed81d51cf53c9e07e866d145923fe2ce8204809f013c47f4f1b965a0f840244f138c8e18ba61ec63d18793b6e26e8e729d9b18ec2f24eb5823a04842b84eb38c1a4712757d0e10bda424a752c52f17ad3a7624683f09d370bc4508c5ed14211ec626787b09d1303cc03b4e7f860e0afa3eac77b0faa0dfc34485249cef39dc85585e9215939de2f685eb22851bbe02282c90dde03da739c30d0cbd39b6987817702d63ff2734c309052d38c608c818c9c5b13549634e0d82da39a218ed29d0639380e0b58f7c9aef0f5c26384289ab718e431b8a1f01362d72680c1ed0349329e0f88c808bb7356c2ed8e6c81a30bcc0684b09810a0bbc161921a945b0bbc1904a2b80aa01f423685b294531e7c3894a2780a20542512c10d0439288626983e70875286e2f592f90e9a20043104a119aee10a40088015106d230e3ba88c2940f111c68049fb87c216fa1c0c06700d20e02451c63905c9220e07e931300ed2206185865a8c4f0184313826c906712fc274440b80c209b20abc15713f628843428a0682af28bc0ab8a290c1e184c5138a2d0c6a163c1f98ca71441055e503840b144e186430e8a2d1436055c128825f10662204441832d0cfa0a04146860914560ae42168681006e056c5068ffb200618ac7fb48338c8612142968a2082af055c50891bb067e05041c291ef06aa0a540f2827d0765055e0ab8e0d1099055e45186d319fe28842bc8a250a5a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31a463381df03ae076c77e8ee51dc615ac094879a8f473314774479b83a610ea329c6531dfd197677b85e7144110a67f98ef8868317ac77f42ed95a632020e9c5f70bfe1aaa093c79b024e3c041798cee824f1e6c176803104fe049c26d8ef509ae3bdc1eb84dd1dfa3be43cd80cf022a00cc00e8025005631a463385e71dfe112421487a31ae6074c1c48b3312960d7c0958ee283a70bb456983b31de1049e3cd82ed004a00ac0188ad301de049c15f8eeb05de3bb41a081d3208d0d061a0865c824f00ac17680250f3600cc00e803118d2319c59981271a3309fc1afc5f506bd049e3cd82ed00622b4c09385031dc209fc2fe8ef50a3e165477e479b85da0094015803115a63ba417c82f105ea3c047768eeb0f360ae4194865e8f373ba477882ed15a60ecc17c8f0109ae3bdc26d8ef507ae137477e8ef905ea3bac77880cf022a0e241cc8ee312961cb49329043208118a60ec8d188b0717ac17c86290e9a1f0c2c1422180622b4c2c085e7044209ec77442218f3600b40138ad3044202140438eeb1dee0bec26987c78fca03bc72e81111fd1088617c84c51fe6088441b479b805a009c0ef81d71dfa3b9477884d911f91d1e178874b1dca040426d81d700d211ac3a385e7086a489c67483d107be3bdc77e8ef3227a4a6c3cc8ea31dfd1d1e1788101044618a43a392370f36364c77e84c30f8e021c7e34d9389b62c4c8a284331dee3bcc1e88d931dfd40be0b68ee495a73bc40f781f31dc23bf456985191df52b4e5698e5d205e3bd423580eb01ae10cc010807ca0d305b477d4ff381fe040c7f94ad395a63bc2817d02f0a3e3bf40f98ef0a0b34adc15f502f9dc207bc7785025820203f47f9cee50e963972631c2f318c53fa60b58ee499df3bb4662c2871ddd318e334832095a707940f790591dc9194e039802301de49f418482ff1dd63ba4776808504562b4c07e865325f5160e17c84bd09b2134c77e8ef91dee118c07f8fe50b0613b262dc0ff1a891a5e088869694370a246778eec8e971d2c436c28b1ddd1d2e77f810d1dd2286c3a58efb162221b477a846b18b646b49528eeb004200e47738fe904563fca436c74b1df6318c77e8b111de6286c7748eff004604342f6844307a6133421487a724ca48dc3de912f1dd60c1c4368ee10d2e135c77c8ef7204a3bb40828c658cda20ca436c74b1df6318c424474b9df2319450d8eff00460434036902f1dea136c62d8eeb0e9603bc34b81e71dc2146477e474b94363ba477f83011dda0414336886d04560bd47798ee71fd201341618cc50e96092a7f9d2f10bce44bc3a387411dde092c1498ff29437286c632cb111df6015477f810d00fa11a477c902f1de9286e77f8ee91e023bcc8348c651df611644368a1a98cb3c048348ef31dfe3ba46328a1b08aa3be2632ceff021a4a942358ef918ca3bd2834ceff0cd240a250dcee71fd2286a7b4c43d08ba10d41ef8ef298b7136c086806d011a0c1c077869703ce3b8477e85191df611ac8d6802114e92b4e01185ed0bd63bd462d8f0085ef19ac56941d3810a17f477a806b1dfe03c406d80d701b2034c17b8e5d021a1f9477c8ee51dda130433682ef0586074c90c42f78bfa3bd477f80f1007e114403b86fd0e0a0bdc3b38eed05de0b0c18f866d1df10bde77c82f70982131477a85fd1e010bde0888ee501e2035c0428c6918ce3da417b8f010bea17ec553905982d63b82553c15f024a2a9a7b4c06502d61eac77081d51ed1415e4458076a0ab0efc40a504b8a3e160268cc4c31a31411e77782831dcd1f96036810f01dd030e06180cd098212fc26184c51dea3bdc77e8f01011e288435e87e51dd9318e036810d1622079c2d48ef3208e3bd477c83d3098210fc77f802318ca137407782ed060e0c2c7758c631dd1411e235855683a7074c0eb81d51dc249a4771504388923bfa820c429207b17b477f503b83be07747b48ee0a07300fc819c0ff00ed223e447842898cb40bc77d8b111de60f4c78080110cce3bb41478c64a05f008c817810d00da145c77e8d071de140be780801120533bb4812c2931ddd3f16082866d09d933be0088efe998b0b0c18f4c658bd23bcc7f4844324ea223e447862087db13541f64af3810a44ca3d8c10505f2112c3d8478b8ada46f2329c5eb225e1d343c58af30c56194c77b4af399de13446329188801f19a42f5887d010a020c0078eeb1dc633141cc830505820aea43ec2f100d220dc90c822104560b0443e8eea90db0a4477746539df2004477a91bd1de2074c3298ee303b6320477046538ada3bf40ef81231dc107c677c85e705e2000c6348c6715e6130426284c31dea3c0477e87e51dca05ac77081f10ca5000e001800f10d91f962f381e709b201cc2fe8ee91dfe0bc40118fc501de3be40868e5d08c63f9477b87e516253f9604384bf15e51f9608684d907161f9423b4fc59dfe17f477482f10bce0c1c7758085045644bc41b874d0f863f1477c8fd9897e3f1e5898ef69f8b079c26c843d0b26165c77c866d097e13bc77b849b0d011f968a283e103ce13546348c670ca64a5472e84690865194e0af902f024a17ca2c0c15f1dc100462f4844905e619ac08284c100d6319400884290f4e49943ff87e50f7a188432984ed126e20e442588031b5a49bc2c186d28023004433582f3020a1124260806b18ca) (ReplayFast.packedGroup 6 0x3e1aa837880073bc400182ed1dc2003c72e816b1dca3bbc1e086c08007030c77a80030022136481d8efc8023030c77a800f1cba000c1768ee11de2033456981db1dc6022c03981df1dfa341c32940039df203340618ef502b2004477482f1001e397481280d11de6010422b8d450006021c32e40d181a23bac04680cd01863bd4039815900223ba4178800f1cba40940328ad307be049c93780871dee134c07783071e0204ac2f38003087a2c4a095c0111dd20d044a1412781863bd40938433024e3be406680c31dea05640088ee9204a136c2698f011dee19ac04384370bce21f477840d19df203340618ef502b2004477482f1001e3974812806515a60214579926f0bce0c640948ef307be049c91392f1086a3bdc78080ed0c5603441da82ad1de1049e0078e5d1df20c640948ef301863bd423381268253010422b9032819b003c72e82ed252a033477e84c31df103360618ef5228a3bcc77c800f1cba03340618ef502b2004477484bf08ae3bdc0948a2081873be40ac80111dd20bc40078e5d204a112c260903d105d00460958ef900e205641888ad31dfe008c07780c303e23bd400882368187003c72e8eff02b240940618ad308523bd42fe84d909a63c0477e8ef704f6057c17c81908853179c25e800f1cba118c0ac866d204a2b4c0088f0109ba135c77e8ef717621e9c93287670f7a3f1441385971dca08741da8f2706463bac1608bf085f3077c770422b8082115c63e415982b23bb2110c44b2065056677f87a302b2008c56985eb0bda3c0477a8301107505660078e5d044201bc03880731dc210a47748ef508a23bc4777828d1dce00fc03b86fd02b208ac78042d1807e415a115d055109108861688f0100462b4c1108ee90456252c077422185f20b44780802315a634441108ef505023b9c214843a844312f406184d9086210bc77c8efd08f600e411091a888f7003c72e8ef908c6199c7f990330e0e1f0c27685970b32155c77d42f985f21e8a21dc00f1cba00fc0618ad31aba3bdc26a904b1df90be61688f01001e397456982f904561bac7758429225e38fc37e847b1dea133c21d447b801e39747b4800f1cba01dc02082ed1de64a541ef8467086908ae17c800f1cba12f4214843b1dea13642698ef91dfa3bdc33384631fca160c0ee822b1dc63bc47758399056e088c773443b88a220ba168c023001e397456983011df203bc7f984db09ae3bd477b8bb10f4e48dc6ae803f1dce0a04774912f1de23bac15b8399072a0b42007d0291df210ec0618ad3001e160213cc2f1098211242f68fc50f7a499436f8cfa801f0bc48128eff0e963b940eb800f1dea13042248a10801f1d2c77281d71dfe409413c8efb08d63f647788eef001e0a4478087471dcd0e26260843f18bd08de78084dd0f363bf20f8ceed0cda409426d84d31e023bdc13f822f046e3b9c6298eea8323118c032808705e612f417b8d45253600e41ef91a882b338fc9238159002a49d2094d02503e1049e0618ad302be4a52061c03301863bd40c88ee3024e12f426684c70ad63bf2093c42901863bd41768ee10a363bec0948ee9106a3bf4012802b024e075c7728ef10e9616a41c48e5d1e0211ec77c87b11dda4aac1e192de88f703b41c5412788f604a47748ef101863bd481e81291dd2064477182ed1dc2019c093803115e620dc77582230732497c9318ee7056e0b041da921b1dd911ee41a8efd03223b8c01980871dee135423d456b9dee11ee2b6847a825304a4095c3091de104a60c88ee3025604a40188c6918ce1d3477c856b1cba030c77a8cc51b411d3668c8f008ad7030c50d8ef4871313741c5419181863bd41768ee11092030c77a8fbd1de200ac2b58eed0e9a0094569902510da03bc1768ee103b6020c0338127022a49546b983b3071206443e3c55b165115ae2b58f0105da3b84012802b15a60c043e3886d8ad63c041768ee101863bd426e8848906b030c77a879b85da147c770474d8ad63c041868ef08ad710a41768ee102b6030c77a84cf05da3b840ed8127010615ac77485f1106915ae018856b0e9a409477682fd85fa09fa3a6c56b0e9a0bb477081db0106030c77a81270f363c04777828b1dfe39742f48c968f3715ac0188a168e9b030c77a8031099e285c780456b9dfe030c77a8fbd0852179c1768ee103b6020c0618ef5024e3bbc1458c971cb910ee4368ee881870bb4770815b05da3b8403381270066030c25e84d909a6136c77e8ef71df23c040ef80871fe61c7c3e185191df610ec21b843d08ce3bcc77f8667106510ee06184d91dfa0bb477084bd03be3be47f9812709a63bdc04380670e3e1f0c26d8f0101b60074217807d1cba3bfc231866715e1030e01980c3086509e63a5902e818710f41768ee100662b4c6348c671de2030c06080cd03be075c0ed8efd1dca3b8c3a58129025639742b58ee9087609e42f992910ca7194c78042798f363bb4093803315a631a4633843b0bce17cc13c8f010e9a19ac3e184ed0b2e164a2b5c3090ad5030e778843d05da3b840938033004a00ac677843b1cba179c94a816b1ad63b947798ef91dfe23f40208ff30186364c7768ee90cda17f46a2867d11cd364e001883499df1d2c23590691dc91e6e3cd894b85fe3bc23cdc2ed1dc200940158ad30f8d15ae015802515a603bc1768ee10066)) (q (ReplayFast.packedGroup 6 0x2296130829882f301cc037806d004a00640bc88a502a210c45da93250b524724465813f1ee23eb428f8fb0914b05e4288806f00da009400c894f02a22ed40fb8bba82f30394071806f00da05e41d88af28de30d5458f41798de2253c452812f19fa14bc0fb817914da1c82378c8a5025e07dc378853922d620c4392815b02f11bc6452812f11ae3a1c378916a914b038c0fb851101ca01bc036843116de149c1d48e1f00de404447646f780de01b42aa82ec8de31bdc37846a18692479a330c639259514464528511122245ac41491730d4214444888661121a144433280e701ca197c65246618cca039c072806f0bce192c3098661120e147c813490780e6454a350cf250d421b3a452c9110a5a2422350c643194a2432288c90f122214e4488916b105606b4350807300da24242798907114a04fc23983f30a21241e3a786b91a1a23e44838ce112153bf6106895e8f6b017c3da4efb964244aa68bc3051a2d3be609d86f09def44ac890862b21793bd6333866d21b9280658d861b15dd24165008c0d120a305a779ce831c9d3bc631d933c88070f7c23480db08650e262518047087e0f4c1c48f6508053bbe04080871e393bb62c28b3c9dd71ac43598bd29a2b12fc24f84e71a2a0282774c6390cfd3b9e21681fe8d571b0c35588e78a06140401b46498c92239c78684a320393b9631f84ba9dc7131433584ec9dc304441e183449db341cc83885f1209d3b4e2d981e70b550be617c80489d9b45b4602852917b93b2e76581d503b63f52765d02b1fa1124e7d58eaa8347135c249412d8346140c0964c65820a11546324ec3811a48a260cc08318313b0604187ae872f07ac1cb81a49d4301b40288f329d2b091446d4e899496295c43a8a509d0f14bc29c8ace85ef131417b4e81a2b219a486b4e718a36425a737ca5114ae183452545dd8c7a177415188de8efb0e1442f449983da13543be8033093139b634e86a70c05397625c8ea1096938a606d80eb042937fe07b925724f11cfe36c873f049532760c38c9c9beb39c40b78f728bcb353417145dd8bba0f7413485e484b7093c12d80369bbb08542d64da193de186c4fc4d93a3964ba2666cf3d027604e45474813a152204c85e4c9d999a35ba308cc9d0c2136167ca896b1fc1347e35986b514c92d163268b5e918323045a24393980a0e4c4fc4d19847e1e8268bc69d0d2a1a8c354905899a304946684d118d4e1a7435186a9256e0c0c73f86029183080c4604d0f820636125aac48d1f4d060e2628182962b00c458a45cf8d8a2d52244c5cf091102be2e780ae898f131c9954cfb88c640e2677c63f1b852f365e68f3e998b0ce44514c9780763a225c2c4d717091e6e0e3879a8f4707043d14c7183d2487a600cdff0d8631c211dc52f04750d6e1ad8c0098fb019c7434b15803a2c523c9c3550f25262635a8988941b00745064b5b82d22d6a634cb130971196e32d829a88c31abc35a8a9688b7110c714444188b63d84227844708823b1222dcfc108c2116c2298eca88c344b42308ec0918323041dc4c6797c2025262fc15b203d314e1188e7e955b05545564c4b869a479a61ac1531095301e0c392ce97d3137432f4be5977e0baa5f0c63f1e1d2eee61a917097331adc98d4b7d89e61acc62546f382761bcc97147d98d6247720bec52502fa1c9c3ec49df8c7a0cc44ef4b6194362c041cd4b2da16e3d5416290ce96432c8460a864d182d2c86323864b18252bce80b8eaa902f1ac43598b628cdf205c3374af19e7619fa569c5350a5e14dc5b04ab980be1072462c8c51e0a3c1a30bc15b0c2d2a360ce8926945341347f5816b1d3d286e184827e942f07ac1d841b9830e07ec0dc8ddd1add285609c8b4e9423130427449db808e1004514809e8feb1ad440f86c70fea1dd453f85d693af3c4440347ef8d6a1fba267c06b099d0cbe19783ca92af255c5b483f9173126c619e83ce929707340f9830d09ba251e2ca819d0765250e0ce8594881f103c76648fd9d8a127c76148e78c924032462c0911e0a3f8c1648ff491230fa4219487d803e00c40a6486d81b2343a424c031006a38d420a841c907705240a38b2e906f0dcc9444835829e20be513811d039902ee08480ba8f63496c9418f028993132494547a980ba01640e747a7854a19121c6c62f25ae0e32395c72b16420e6a0d3c11d034d1e8e08e81e1034d1e6e084876580ae02da3a6c35902c1185e09c817911223db215ac6b914f22cb4355401180223b6415a861d0c2e301a15aced9056a303a387c58915710ad62e78ed90569133e71484cf0f5103d602380f503661c3c0c6474b89c619ba2c0c1490b011d1e0a4800e8dd718e479046e194f20de236fc5e10d4e0de232ec5c30dc1194e0a483788b0718fc175458184ca003a2b5c56b027604fc4d8456b93b604e45464565811e01c4185903e86c715141b144cd811e135495440cd819a3d2479582c31e8111ee2bf8be0887715fc5f2443583c237d21d6c1ed075910c65f484311ee205d4740443182de05a473744298d6a2eea1a0c47d24ba159217ccedb0ec90bd617a8af285db39b474a42ad8692231211bc359028e46ba0f8ca1522d506464a683a082b307cc2c9412b8c7e275a093c30d255903460288d1e819b033485882c72105033616482c520fd030e0818d1680232df44a38ed31719) (q (ReplayFast.packedGroup 6 0x5545b5842715de24943be8a7304222dcc4ca8d931337149c2d9499582aa109c492877d027e29ca492c155132a2dec4928b82932b05545c18b270d6247ac8c481f713cd261e79c81411037079440d8216923f272448f8b22930725a42d64945816607322e8c6b10b0a13ec38885d112890fd61fa8abc92ab0a944aa48178d0a2daa1fac3f51789109e40b8427171a20e48b9922f171525ee2dc8b8a92eb15147a349718cda448a4a7d2b705791b76935906c86cb0d943b888090dba0fba49cc2a5160d24be46d8aee91ef0a9447b461783fa14d430b478d83f61e32199c325066603ba422c0ff1ab912862508845093e12747a64845a1da128c7a740198032211424e84a31cc912867a89101094243ba48ec2ef211d01be03781ce922f14e45c14911a062312a3c6c78d189524264848a72921f0a6414a890b821e01f2484c245143d23f682d8eb702d64002476c1eb1745239e43e837883eb0cf40fa400d801a3b0a355c00d0d55238600688e684b7003412d45dd801a177246fc00d15e1063e006818e8dc3003437044cd801a1332424c00d1091235e0068f8c91a70034597483b801a20ea15ac00d05690cbe006832e919700346d94127801a049a193c00d064d0f7600683dc875f00341d741f5801a07d245ac00d18151af600686bc9163003454a48ad801a2db212bc00d04ad1f5e00687d6914f003453c48a5801a24e244fc00d166522660068b92882b003420a4879801a237a43ac00d255521be006927c90c7003494f4329801a0ca242dc00d1ae9215e0068e168feb00345a447f3801a341a077c00d01dd00de00680368fa7163405747d18a8202ba3b9c47d171116f65c68b5d035216f45bd474f97c2122237bc5b9054a0e32373cb8b0b721ff2213c4270a962a445b446dd8c8614c2213c4270a9518c623c8b888a97152c5b145bd89c644da2a5d1c91705149635c8d0c8a1b061c2868e551add148e12287f48a231ae48be44278c322f12212c63f01660ba21facabf0c322b021a7cb250c322c9a156c6a90df506a65b581a9170509c61ae8355029504f67ab8b6a80e71604038c00d10f638e415988e680df2f1c0e8406d838e053a031c3991c95009e00681491515009601882b3178d006647e8e60801b018c037806d004a00640138151070a0034038852705d901c603182ad003201c409e8027084a24ac2bc834f194a01cc11f802502a20fd41388630869f0d3c212c00d00c60064012802702a20e14037806d01a90d3e00c8063004a009c0a88385055a04f419f8e431db624aa06ac55305d901ce00c8063004a009c0a883851aa901c60318019004a009c0a8838500e201b4452402780c60ab409e833101aa00640068b95001a009c03982ad0e9e398c0e8400d801a018c15682110aa64c52013c2ad00c61ae401382110dcd009e00c86b9027a018c19880270d6e09b4038806d069e0efc14c434f80da0d3c0998d32869f01bc0368ccb193605c4611407397560036458874f00e601bc036800d069e22d42ac843121fa1b347e5844125de245a1a7c2ad1162003403182110ded0ab6212834f055a227c29c8878855b0ab442d913110c50ab68b8882b035a14e41568ef91159109600c8025069e052c06a813d00c60cc405a806f113221bc46581390006026c49784251162103c47693291ed5109609e806306621d3c00c802704da4c0c6ec434f827a018c19f807300e201bc1c2834f0f4a0ddc7fb8425132a23b44bd930b02b624241e19008884b04f40318385069e0dec038807306ee3fdc138930b078643a21fac13d00c60cfc4ca897b10ea261a1a7c02500320532139c3d3108509c61308063067e09cc138890b04e7183c30c898284e3018c19f826112e905f63b98978827b05f4138813d069e227c139882b105206b43e893150aa6018c29388ad09e63be40ad885b16ca148a1a7c271027a0d3c039806d08ea149c87b88d6869f04f4138807100da4c542938d2284e701cc036899b22d509c60be88cb11da0d242a5894e82fb018c038806d070a0a6a09ec8b1027a0036031800d1a760e1489888a6827b01c4036829a826705ac0b28c2081cb38fc37e8d2881c704642ad818c80c7234c3f980e5130e144407180d500e601c4036890f129e04f409988ed04e6018c10e817d02ce3a5c74885ed12d505f6039807100de4c02031c0e5130e243c4a7813d026623b43598857001a01cc038806f00da018c279815b02fa3fbc73e84251fe203fc67585bd069e323a0bec8d301ca261c4a7890f11da056c27985970a2204f4099827310ae149c006807300de018c13884271fb605f429285a90fa6405480c81ad01fe130c5a58ceb07ea4c5a213c0e5130e253c48788ed04e2056c09e813310ae00340378063084a17b436e86ff11c240cc810427390ae01cc038806f00da018c0b88165040207e47428e7d04e209cc213490f929e234c27986f38a4e488a0bcc6b30de5039e1a486d1109621345af876d0ef62872072c90f02f2244403880730c12039c072897b070e072432f4911926e01c403986090c86273a487c07100e6182432188d30a4e1212469c8d3001a4c54458891d0a7201c403986090c861212469c0e501c60ec4006807300e201bc98a88d302b63fb480285ed201124365d991689217184c4b849098c3218344c349078c7a3cd22c1c0b30b05) (ReplayFast.packedGroup 6 0x1b742f585ed21fd1b7684b85e92145137e8b18bb917ba137c60242a99b7a1b720a0c2a9183e21cc0a083851a0f4a4c1bd4873983e0aa41c288729a0b44fc89b84631d8d33f602f897a983f0aa460f82911f26388a60fc38519fa09641548f39067e109c14d8309183d33f60a082a899d70b5c1d04905806a10ca258cbdb07ee2eda154c2a9070a12c42aa910b02aa2412670c4bb09290aa60aa82a899af44fc76e845722ad106620c881187be2042665c03300420532662cd0506f5329606c80e9042d02de05b80d920b129b61868a6c90370f3c40d83c6963f2c7c652846308aa3ab2652ceb708ae43d25efcbdf0c36323e2c28bec97bf16145fc4b819702458486d866b22ad0d3e35383f0855315046478385069e155446a8bdf0a663ff4154861b02b62b72154c2a90ba3056c56742a982b626e41548adc869f15541c288d517ba27e409d8faf10fa0d3c2138a5716360af42e84af9854a4b4a154c13b055128d657c82a514690aa61fd82a91e15323e4e68b7d16d52b5e0ad8ad6990b0a9451e443b8b0a10ea0acc0ed190903260f980c902b1087e1ba837700ba087a640cb7d17b5235659088d4920b2e2c60b89050c2a2f7c6094c6d80be2ae459fc03302992c7e8838eb108ba43ba464c8c906f52c563618b9893eb0b342ca865513e91c062c1842505f641620d8c639011a02240d882e68bab16e42ea425b806a0cd412d86390e0112362468574895b2c542564b1da66222b409548d58cb24432458ced30429177631a893b116108de46a82370bb927860b08c81024a2c724e2c9c503f6278459f419f8056067a1d1c3a3163d01c642a807098af04147714aa38d2a3442424c02d1091279621e8aa291ff040c4f24415820623fa0f5c9950829018e0f5806298170bfc7704b1580662c524cac5c51329301e0418eee8d5f1abc7754719872a345a174c6c905d61c6417443bd8d6a0ef2511c03b14450bde17982f686b700b41ad4849803e2122061c1d901852a8e2318aa2940f14e475249e58982281a47fc1d911fd095e12b8b06938b271410189e497bf0e142e182610b461e94464c05f1a0914ce374816106b20dda1a7c34f06620e1491c82590d7214cc46442338b2208ca5e2c63f015631b25ddc3f10d36181a435c59110d52eb61758bad05d12ece2128583175b0c9415f4bab9cfe18225d1c8570395232614e8d111a9a22223e8c63711921f425cad1b1042e04341af829a9727097c02f837a9713149c2d98e8287eb0fd45a14b839ffe11ca5c0cef51d0108ce119839a8a5b09ec29645338c7e14ca570c5c9085a10242808e9c90f7035c43d487983e6061232ec6a706ae0d6443c85a285bb0b749294533870a1ae412c8331069e48e468882e48a5b0acc11e426384c61972202c5330a5a2a1200bc0170f3e1012307cadb0c1e2b825bfcff902de3aaa5b8c5cd0d76269a5b6c57f112d2d8e0cc8036916b2c04172489988ea11dc216841e8343068444c85730d522e4244cc1a10ae9067e019801d116a2264158819f01dd2d2604c85728c431ffc3104b338b764b62597c02304c222c223dc58508f52c9696d8aaa86c70d8c3078f22825b0d740964b238caa215a578cb0704be09445784a3f8c121a0451f4b1f913e2c7a583c37506f605244534af1804e229c1bb4abd885a009a54ac33f23de0f3c0f2832d076528fe2b7869b147d0cbe06c80d701b608341d9832e95233a0c5b34a8b98ae42ca50bc35516862a2c50b882295170d545a18db7073529e602e803691cf0d5c47349398c86091a499c34d12711f5631c87d504b20cd4580893305d50e0e32a80ee84df09bc1c14a6d8a760eca50ec2611de1273e0a7800293970fdc5d649c984220252469c8d30c05265620689fe92f7269c0a6405980b201740e84975866249c24a0c5cd134d247e36287d2922f1b142924909831e0a5a46fc9410da1225e2c28bde90f7081c0cb8948905709ac51384768ca3035c328435f86be19f2414d18b08e51c0615982e486bf1c047b7835e902f009c0e847d18b56237c2d9475580c2384a373c5950b5d1afe19a8ee88c23215c2d945d1854a42d22cdc4fb0b0a301a242ccd72415084e10989b0884f0d548dd838507eb097c4118b6f06cb04740a6434f86aa0e1491c41f183e22c8c1a78bc483e307c4357836507ea47744e543f583e2166c1b2c917123d07c60f8842707ea04f41b285d11e8e12146fe45d18d7e12164149173105620143b6819d0da615e471c887b112e1aa414f8479163e1b946c488ed025e3db45564365978a18643088b71069217420f8c427027a25fc1b28427178a18645b8897503e1109e5c08541090a191c5bf43658fa201ce0ce83550de201cc0f986e4827b109c0aa8ac1124a205c5778b83139a0d343588b6b12f629cc09e836512121d521b2c6e716e61b0c31c86cd0d2625ec539834d1a061dac3bf8d6f19ca060414f8575198a11e411f8365171525ee3738b730d860d3496586611ab6287c5c582a50b7245a41c687850c861b6c83e82ca8dcf0d34358818709ea35bc3738782902f109c0aa8ac115de26545bd8b8312f6205c539497b96d60d344bd8b730d8619845c58865143d25ee358857d09ea25ec3884995924a109c0aa8b83132a2bbc3be8a731582272450f8da725ce1daa4e4c6c3042237342c686930e1e0ecc18683ee932b)))) (q (q (ReplayFast.packedGroup 6 0xa1412c8c99047e084c5f78159024e0484234860902aa0ada090c38501ba061414783c7079e07941d98dab04c2097c0a686b916e2024c1c280dd030a0a3c1e383cf03ca0ecc6d58213111a0564093825904a22fbc13081410d5e0a1412f814d024204740198c9906e2087c35c860908d605540c3857512d21d420c3c11d237a1df425b81870ba214bc23b8bb915ce03145fc418581ba096421380dd04be09440a6811d04b20e141b88185078e0f3c5f781e51d520c2414d42b7856e3a220c2c0dd012622340a081850b560cac43c8bc30ac621d2197c0ef085e11d20c2c0dd04be09840c286bb029a1ae40aa85cd0cb22c8452989a6830b037412f8093029a06140a08527111a09841c286af065604bc1098bc3041616a40778eb5085e11cc1f98155066e27745e0859b15fd03760498141070a1ae48dd8b430d461a7435380c912f601e406e8385053903761c28b4301ba06161e1818503e616bc04940dd870a024c5a180dd02821ae48dd86a70d3a1a8c064897b00f20cac67e82130792082c077832f085e1d7a197c47302810b6629889b70c5903267219271042206140f985ae81270e1416c825901922dbc049848d067e388c8f7832f130d12360a0838501920ddc16c82590126097c4538b6f0a6615240ac87f51962154c741848d170205545c947f582b21a9c34e842d179d15261c284d39d06154c872448d851e10c20cbca4b16662c3a064c2d904b20e1404980c9067e388c8f78197012a0cbe1978159024e19f223dc1550a8d065e1c280c923de388c0f2833f05b20dc412f81410d72261c0cb86c50d361a944bd43cd869a081e152864d0719065e10b8ca5172a01ec32d40c985b2096423d809505b20964049825108f6009c2a4820706e2097c1c286b9091a1b0c0cb88e109a634c41e680c90d7641dc2b7468f96da49022a4c2d908f6096404a85488aef01ec14d454985b2223423d87f50282081c12c8385091a14040cb8ae109a607041e680c914da0ecc1848a3e89a715242b8448d870a0b647418553040e09642c581551726151c86c915d0cd2457c53690e488f70b6412f814d023a081c1b88259070a208c40d447788de25dc5c0433d87fa2f7215bcb211659081e44682d9056e1fd40a0833d06560a3c1308259070a1ae429985531d06261410382ec832f14040cb848d10f5081e10380ef0d9a0fc62158b170c810ade16c833d051e22341308259070a05041f888a5141a048408e868f056e41b41e187d709a610bc26c857708ee23f423d8d0a856f0b6415b868f111a0fc4452838504b20984506833d06560a3c35c85531d0626144bb8897023a04842ba8eb5099a0bb244bce830aa646f42c581550efa151c69d468f85b20a3c526814088f715fc23d860d112d11de21d8d0a87e30b6412f8b3e85b30e145a1837506ae0b6419f8f39052a2a5450d42d991aa0e141bd837505b20fc42c18d1087e30e1458342d991aa1ae41c2837b06ea1a8c34e86a706ae223423b8ea1028201ec3548b4317c60a5416c83f104fe286c07480ed079a164c698857087e31aa413e842d03fe2b8443d80ef0aca13742b742d9870a2354741855308ee442c5ef838516860a5416c86b906f60dd4351869d0d4e0d5c4468ea102821aa413e842d03fe29b40aa8f43079a0fc43478409170e345c0ab4be3870a2354583cb43103523560a0838506ea11dc35c837b0d461a743538357111a3a8458385531d06055446a4bdf9d06154c32c858b17bd2dee32c8b7a97bf0554590854722bd2dee8b08f8516412c1e2168c5a88ef0e1414e8141070a22341958477160e2dec3af4b9394ae305c58d8ae710ca2f725bdc42d149b154c23a447782820e14464855308ed15362a6845e8927124c7fc49cb93962f424d8ca4b0c36295a4cac6c30d92012478d8ce0902327bc5f68b0f193a2b723beccd715c91d7e1ba829906ae09fa36fc6c524221d7c5368a4c8a9b204420e45379b0a05c4701445f8a6e2c7c232845908be3b12292c5430a9a277220cc41716f50f8e73a8ed51f75099e019841c84af3e4c683414182820e1412b8c1f06f505061c282570282052494989b100f9095e2aa814104ce10641c283e3081a402c12b43e3870a14cc21886df04ce1ae40a08419070a476c569853300c210741f083df07c6149417681c10aea442c3be8c6702791df62c58be317be187c21d46df828210641c2837b028e1b7c80581ea8dbf099c1c28b9316861074408813c8833099c0a091c10a8214940b0838523b62e4c20c86de84cf34140a085410a4a0e148ed82670a66024c12b8995163e1b7e6cf877c8bc3178436f85c70b8a009a3becac10efa317a682c14123b634140a085410d72319c58f813c9a0b05048ed85410a4a2dee58f81550b792c7e6828b1f08aa115c76e4b1f9dae11748ab477d971a2d742718b7a8a4b05043be814100522c7c2a08417130a149258fcb1f02821df63be8550963f05041c286eb23b602540148b1f027934ee8aa915f0c5643224b5c96b1d19348e56e80c517d9345e5208a0b018a2952462c15b11892f7e5ef8be3089a43ea66bcc0d13ee2c6466b8bf6830f19244e98af5145e2e8415281871fa5326664c8dc89a230f1c1e7879b0e320b8a66bc6b1193914de29b8cd698b70a247fb4c1f851e3e4c1e74873a13a05bc7f540f398b635140798f508dbb) (ReplayFast.packedGroup 6 0x1b24321866306be00bc1f2846f0a4e0dec83b85010d5615bc2da85790dae212c3f882570bae17647578d9a86f71abc12b8d2d09e61f742878a870f890dd613a835f08e60f9420f435f87d246a43fb430d8126035414c81b904c2096410f83ab061a0ddc4798af1085a3fdc1428492861b0bb42698299065a03540dc825f04a20dc4186835f03820dd42c385a9004618421bac85511c215c21afc32d04be094449885af11c2161c2c4818f01de0d7c2bb430d81aa1ae426982ed01260eac0dc82590532051c1d6832d04be09841ba828f04ea19d41868a0307be107a1bac67d00462c8a186c0d508e610b429042998372098412c8b7501260eac0aa830c8373024c1d580d509a61ae4176815506f60dd40a386a90d461a741ab858d1a1a23e44a7830d07062c9414c83f503720f440e085750ae20f9c1f085a908dd0f462d985af129228ac235856d069d06e60aa83ab061a1abc1a383ad04ae06e410484f307a10fd629080d487a310f43748347025e0fdc1e883f307c211b428985ab0f8a11fc26e83f52486281a1e8c3d1069d0fde21580d10ff10f461e883e7092a03b426b827f0fea1e421c1c6b90d4616343548147065a0e0c2d783ad0b0e16245ec80ef031e01ec14e4383865a08241078521005e0e0c77343ad8b5e2ca41d68948861b105c49285550a820fda176c0d50d720bb418686c51f9a0d545a18b6f15e248e435d907707ca208c0e284b701aa0c341aa923916860bb413081551642094454686590d5e443c5d4865b140e2d64253465b815e348c606430d85da1964049815507560c3216ec2dd0172013c32d4345956e231450c42ed89a6035404983451f9a0d545a18b6f15e248e437486e3142e036413e85bd0c1210b42aa92a505d916f60768e7320a10d1606a852101260eac1a2842d0a821554872434581260d1491c837510f2134c6f7865d0756165c35c888d050a16f244bc6ad17b9223613a887b962e2a0a43cc281108718243a8cd490b2519761d589250a8215543a8434581aa0d14290c02315e10d160498345085a15042aa8bc8868b00bc1ab809303fe3fdc1858e7f1a923d0c1a785210cba287461e85410aaa0d1495f81568a4314840ff465f8cbe210a269c0d509a60d5491c809490bf255c4e5484581da2482421c08d0756264c44e8903217e2662416c1551641206e5ed8c8515fd153e12c8bb286773a0c2a78b930676186c89343f5a24e44a480383f5223617a456f465b81b2196a1a7c6a9069d1fd63d290850ba6444442190a48f4b44642e9908a8f2344ac88e9089108642a23afcf5b224a128c88b4751a236448c224912686772c3c56e8a4b06762f4a37bcbdb15fe1bdc51e466395e246a406f86628e9b00fc42241578756055c8698f59058a42ea2e6c5ed1b3517262e48bba8b270c041a241578756447c89191271eb2127c0ab4533866e2b3a290c6430d5e4812258cb910b2507c620b81f08923191c5ee445f9f320b921f8c0111df50eee1dd83f117a50bf684391130ba6449a12bc15504ad0a6614e82fd05310fee0aa8b210da10fe65ed882d176d095e5878add181a0d3412b43f7a22642ec25883bb146a0fc61fb83fb175d0eee1fc83fb17350cee4328c0c84af2c3c95c8a4a83730fc451e40d588be095c06a833b04b223242908cc500ae3b9403c8ccb025e48e4354809307560554374853315e638a42d48d310ae212440dc433b8676095c2e6826104ae035419d85cd01260eac10f83bb0a6601ec45885b287770554357852723d24624902878f0af2190c33e85af062207dc1dd89c716fa2ce22e6c0930d720dec1ba88c9198a04bc35486a306b2015c03c8d0d08e605543408d01037116f686590e92126438c13c90e08677024c19d82610d5e05548f4884b0aa21f7c3028563a532129a2a8c549245e32044fb454997ba2df44fc453396fe439219dc09304ae331403c853306760dea299c86d232e0a7206ac4d306aa035412f8b6f06ca096441144d381260eac26944a183fa07ec5a0443197ba48ec60240d584ae0dec66280790126086437480d485b342f486a82c51eb5095e16c843104ae15542d9448d82b62b9a23bcbb9158e28bc59583170f2110c6218845f86aa2dbc5a1825f2472053408e88228863117c1bb85550e9a10c222fc55501260eac21382611192129444381550cb22c842a09128884f332c55c83b287eb447c85d862b22510fc65ed92b915fd0ece0498925070b155422f433b8dd20eac579430d964243aa0dcc4a10372274a16cc093061a48e41aa855105b10c36186835507e90c362a8830c86573a0c5c08b92861b024c16cce83179106e657a8ac7174206e459542b78d624a020f8c1f10b79087e5068160842703a406b834483cb49ac930839c830f414c832866b20bd0616829866d20bd05068f4884b245e04868c4857f180503763238c0c819348ec5ff4093870a03248f78e2303ca0cfc049867d061a3ba442f8427076503261c280930426050435c80dd0f4a14841bd837716de223412f86a3114e032405a8121150610245aa84b708f20f9c23785271b3e2c843be833b05b10486353869d085a18047fb8a6d05020f1a06ec0dd04c2096412883850126084c0a086b9111a04847219271004e0a3c06487d707e23c3a090c0dd04b2109c04980dd04a2223413083850282061414783c7079e)) (q (ReplayFast.packedGroup 6 0xbc109815501aa0d6c1d580df057a0aec0bd827b050e0a2c13e822d0aa60de41ac81610d5203840ff84730a7635242b28be90ade01bc02d92bf162e229a070c42f08ce215c14c80e10ba606142468fe6845b0eac13a80df0d72009c216887a82f7024c1ad82bb0a4e0af40aa80df042603541c18379075a04bc41d829700ea11b423586090c8608b4368823d02f6009c23c85c882f7212c42688050e4614c4345817a85770af4049802f02aa0d6c06f83ab01aa0aec13d828705162fc41d9837906b205841bd87df0c0a07c46fa831707a305d475343b3804e10b423a42bb81260af40aa835b01be0eac10986b101aa0e0c1bc814702c20eb415d82dc875b0de441d8b790ea208f455e8608857b0af404982130a4e1ac41a2c155108e154215ec093005e05541ad80df0756084c35880d5057a0dbc5518383050e0d121c1c0931cda3fdc6a4842d0b26229c1bbc079052d0d1615d8fb715f6269409d8a3c857b024c017815506b60eac1bc82bd050e2fc4374837b04261ac415d42bd86f2024c017835b06ee0a4c15e42dda24e401c869897109190af668e81550756084c358887d1da20af41a2837b0fbe07c418b82dc86f72bec3e4900686ef0de4049835b0756084c35880d50bce10f414b8311127a2de416e90a71d7a3d6485d8c97111644ba1adc093042603541bb81570a4e02ba109c15501ba303c5258a59168d055e0498355001e0254371833702ae01ec10986090b7a2fa42d842139f9a003c41d8355085a10bc01385b117220d6a0abc09306aa003c371829702ae084c23a85b10de210bc2ca437781260d5419b800f06e203521bac9f713f216e459d437190fa249c1b2807906bf0a5c565815707350cde13e8bf110d506160c28337030a19b42ed43379ef23aea176c9c323ba2bb216ed18f0c0903968538fb721a63af485d803d01ca44ba16cc4111e9500661f1801902ce1922070cebf01c2418a15dc7df0c0a14e42b1421b866e065a0f8c539094d07962789223032f27748ee8b3882af1b041f540e182d6402206ac02f0126055c00881550cb20384590835501aa003c7e7829104b2208c0f88ede81ab024c0ab80e106aa065c0aa8b210cb2004406a81490dc60794839902702d6086c76f42358d760f920cbc02f02ae004404981550cb2038459081971dbe0a440078051043701f436083f0832f024c0ab80e106aa055416e8b210cb200440cb914118da003c7e78259104607c69358167204d065e0aa8b210cb2115c8ad415781aa00bc0f892f305260a44145815702aa065c0e88379041e1a74353807d004229da0cbd2f300a201f46a48609043630e42a08555096e2e045c68bb90b4a2f720abc093005e07c4148828b02aa055c00783ab05ba4bcc1bc83591cda14ec6a48d41042a057c78c8da11f7240240b2906282af024c01781f105260a44145815505ba4bcc028929306de01f406c80db0d8235244ca8157178a31040cb8da1046a303c5a381fb030d08d6358861b0469065e3af912521aa44ac3358bb882af18240aa85e70d720b6415d889108662c4c34d80331a02055c0cb42d98736241415c41f18d7207c41d982d904b20bb400783790d521a8c34e8701082d0d3e104833285db0b6412c83b303e21ae455c8417006a18fc05982e90d990b660f8809305da0eac49285550a820b6219dc58504750bb604981550d5e150405782ed14950cae076884513510b765c689cd164e2e2c32388ce82af36844d883ab02ae303c4088b47062e36fa0f8c2dd02aa155404981f107560b64292854316722f6c0fd849116bd0bb66079299168d0b760aa8427001e097c04981f10aaa153214ccfb31d7205c482e4257963627e45738bdd0a1a2fe206ec0dd181d07c635789cd23ba2c9a06ac0d50aae00445698b7a81ab00bc049829905260a4414582dd03e24bcc06a83791cda074429d8a2481ab1564741892507564bcc028807d01b62654195841704ae0bb406a432b8ab21ae48be81551a920caa16ec093005e0a6414881f1043224941d58e830ab2418489389c505da0b720f8c6b906aa003c028807d01ae1b941b28c67082e3a0c2ac81f102aa095a0cbcef7032d0c3629b896b1cf10bb630f861d11822ff216ec61b07250b668918ebd08c6449a14cc0930d723a0c2ac8419130a0a641d5892522fa055419d4299805e3a0c2ac841901261ae41aa8c6705320dcc12c82190ab23a0c411926b16cd0a660498e830ab2106435c8c670d5e003c6368b1f02aa273459384a123d5095e26f83bb226d08d68ee8b52843f10e433b41b980aa08d403e40e18cb205541d583f081bf055406f80e10cbd065e16c881282af1ac430e8a010c362b9c64e8bf881ab15647419126805f024c35c80d509a60bb40178355168627f44118a170f2606540ce80ed0dcd00be04986b905da0eac0dc802f1a1a09d414788a8805f06e4130825909a60354176821f16ea097c04983ab02aa0a6418682dd005e0ddc4798f1503a20d645788181178e124c142828f0cfa190c0cb85ab0ada055c3ef8a8b2195065e1d58493068e1abc236846b069e11e412b90df1b360d7c0cb8c0c86bf1bdc28483fd0b6e2edc57a8a2f12662b1a12bcfb31f3e3ed42e68fb8805f0bb414c81b904be096418686bb04c2035435780930d720554128823f075604bc0a3837106ea0a14147867f0cfa) (q (ReplayFast.packedGroup 6 0x31406485e102aa2c8432c814904c21d1c7e6800f028e0d540aa81eb10922fcc06f8b61151a22b41ef86151cee2e2c5ae847d16e505260aa83fb1462294206ecbd7206a2942064c01904c20d540498a1d110e30f471a8095124e0cac54681950aaa1fe2062c0dd028200640378261001e0d5447380c516c2104c0644141803209840078355012630f419b837081bb01bc00c8261001e0d5405480dd00be0312096c2b300e503160aa836507420a7c062900f1096214c40287950c8a47344fb40dfa01e19bc42786f50ce2287c2708a2e81bb02a41aa801904c2239c5b080c881ab16ec35992d28193006413088e7001e0d5404986b90b46163c35286990c7a22e41b2805106bd03160aa83fb186a2f5a054c01904c2003c50e8c41110d01be049815516a2191c037407988da119c421829680df1b44425815316710066049801902aa1964590806f0756383a037c01901260554590806f00e60a7c03c8c171246303a03cc093003201bc039829f02aa2c8403c80a90d622d62054c923182501e66068c090b7648bc9188f1280e709640078355012621ac1d080d9064a157c17181c50ec901be0aa8b2111be084a02dd26b0dca07bc1ce401980b603540378023003201e4357807306ae0d6455180a91ff607fa054c42d085e00dc0568889069e205a039c02f00b6035403780230032096403c80a906f201cc09785270d5e055444b80df018902d65878c4b15b901ce05a80d5005e016c0378023003209641bc814900f202a4237841f006a01cc44c807b05260b8c0e38a2a818b055406e9204816b03540378023003209641bc883b00f210b4217802704f608f41578610815309642a78bc50b061094059812b003e00c413d8293064a2e14772860911a6119c8de869b0e1e0cba03cc09300b6006412c83ab0aa63a0c893908700f2024c0aa802f06f23edc1ac8161200e12340b381651d7a41841498a250a762e0203cce830aa605541d5812f0dd2401c2e880c90ba6056c299407386062eaa037c05b0032096401780d500de2a8c0398ff703fe0a1c1458d4905c6157c6b2847280e701cc293809300de0d64353869d0d52035400c805b075610b4217846700f21a0468080c480f318fc77284f701620ad2039c02f00de0354039817b1fed01ce017809302aa02d4037835902c20dbc35480d50032096402d86af075610b403981f100f21a0468092050c8e1df203cc2590c7e0b6427b86e080e70bf48038fb708d22752037c02f003209641bc8ccb0126035402d88e70d5e01bc039852700f202a441482930bc903160aa80b50d5e037c12b40a9805e04bc12c809302aa157c149828708e618241f986430da2212c0d68515032d01e62938379025e055405a86af07561ae4211846718021444340807903ca3b3a03cc4231802332c3be850504ae191c2f987a5225501ce049802f01aa006412c805b11ce01bc6658155016a0eac35c807905fa01cc02f841f0abe0a4c23a407981260554357860503e248148f5864703f627da039c42318021ba417e9127200e017c246814d224625dc333912880df1ba40378155016a0eac14f8303057e39fc192886d0c120a5c23582dd0b6218140f88579030e07ec1ba406f82aa1abc1d582190aa63a0c83081410725016e00c8259012603547e68355001e0aa409780a900b601cc013842d04660a7c03786e3018a055403c40c581661024772407980f204b4491864715ce2fe45dc84a7018904b65728bdb06762fda03ccbd315ba2fb4647823a80df05542a98e830b16151c846915d2046123403785d30ba214540d68db115ad01be5ff8b4704061a3a02dc02f00320964007835501260354357806f0466016c096852700f2182414581550d5e04bc23983f3043501e629d86e506ca01e402f8472825b04b4304817b851611d2096c53b1a9200346ee40a98b9614b2037c0d5085a006412c800f025e00bc1aa86c50126055435c86af016a01bc143827d0bfe17dc0e98cfd12f613c4282805705d618fc34081a1032e1b941d8848701521bcc2d540a98aa63a0c17e406f81aa10bc00c8259001e0d547e6806f0152149c2358467052e0b4c7728155016a1abc2a4815501bf481432383f881530354217802f003209647e68355001e01bc15880a901be01e403d814d01de067c5c889f10b61037e06a801904b20d540078fcd00de1ae414b82d51e1d02d65e9817913dd02a6357805b825e055402d843080df0e842c8836506660dda02dc1550281006604980d5005e084c02d80190756037c05a8093087a179c1b98291051a0a0c5ba806f04ea08fc0aa85530152190c368884b109a214c3f887810ef61e54072812d08e60fcc2ec92a10d0e1f2a096c36d0d7210b42f988a51cae45e2072c15516a22adc50c906715d902a6141828d05220dcc0aa8609061e10b421788a51746215c935819b0326074418680ef030a02a460b8bb914ae2f744ae8bf880df01bc07240b58126084c35880b50a4e0d1205ac093005e016c1488019051a0dcc0aa83ab00de449c86991230cda1522037c7df0c0a07c418b83d11f510066017805b06da0a0c148825f04a20dcc06a80931f9a208c195926b01c203a42de8609085a22940968595033218248de842301b2055443680b500de149c23384b7003211da037c5b100dd03866db886a80df0864548405b8126) (ReplayFast.packedGroup 6 0x24b401440338b06314c4714025804a2514045924f023a09740f54025804a00d4019802116390096007825d004a00c405986b705d21d22012c0b30c7a12e454d8f870332122c11b91a9030a109401281ce833318f435b89bf1ac504b62c0835503322e3c675812c856f0d2c4f642b58d6a1b1c3c488db047e400c6728311053e228a154c0b305521e3c3b687810356297c1c742a987720edc0fb8311128a160c0c08d1885470aa415142af8ef6479a154cbd70d6a2b8c8d2899e8547003c55442998c8e292213ec155199909d60078aac84df15b46fd419f833e003c0aa8aa484d32004133c1550c4509860aa87ff0c45097e4b2894a81131fcc044894a84b7199c274425982aa2b9a12bc1f310dd09561528e010355094627d85851a4d08f611e8b690d0a2afa11ec00f14e108de1348255006d08d641781d08467003c1c3422d8462003c136414387fa050a110cb990d3e177a10cc2450431086e35a8e068433003c52d4213887e2842103c10524322bac160849b009d037e17080de84072d9c784820316b605cc73d42039e1238347354201977a0e720fec01d04cd07e67c78e9902ce3f720f7c031003a09b20f2c29f0c89074e5108683096907262dd92d2837322b425c41a9979607f44ee419f955e1834554419b953a14fc547402d805a00da0cbc05d04d905863b6878102c10656059924f030e07320c9c0b30c7e144410885cf0975061e08e826a830b09ac25d417b823612020b0c1ab0a0e0e3a0abd2610246072a0a9c55523b505263cb8c4e805b00b412d41478886133a0a2c1030c5103d60ea80f4828336040e6412d8066051c37040e981f23452072c6b713150386198800a8137026c51e40df8f523c5206ec1b9052d03261dd81a8818b1ac462240b7867a2ee205ac52f17a5024e51e8b9b01362772039cf79261101be72f8bd280b7176c7c48e9302ce3f5a017c03f0441009e0c788a880332b6c3098ad8801f00bc013826100322e5c34f81c9001e01bc3ea402f8126003c00c802704c205545cb86a70b6a18d40e4802f00b601cc05a89b915ca2b8c0fd8b44816b02d41a6878d13ee081c4f940b594161e344d2407393862824467405b82aa28645a68b51156e0f34576402f92762cba013c093001e0eac00c802f004e18e405b4027805e003c0aa807301260eac00c805b035e02dc31b8027158e23ac55988ef15ba282c57286b123d607e410082a50d62463c36389232572354418987890c9e0d4c23e87af0721009e00c800f02aa01cc33280c5016a1ac48f581f904021ac41a6918f23d21b1c902918905e61de43c484d119aa0e048b4808505ea009c90c40b5981a292c83387830ef602d2062c019005e024c00783ab016e18dc0aa8b0f14de2c143588937240a46243bc8643141215e40ad826f147d02de965827501530a4c33f405b80e6055402d8add0fb226e202dc073001e055404980a90f1a27dc4d2805b13dd02a658786b105d901ce00c86bf0126055455b800f15da2444072405b8d622182013c5b70d6247a436392050ef21e3c3c48cd5121a17ac15b400f801e00643628660801f0d547e68019004e003c13085dc801f006401380950d72003c1aa86c500b61f4c29380730e5613742d540738032009c35c86c5012a00bc007805b0fa6149c7e685410cfa246c23a85ab1da613640c7405b8d5e055460692bb1811009e0078093004e0d5439580ed065603844734027805e006405b802f0126006448d800f06aa3f344738b61065601cc484400f8d8a006435c858d004e006404983551f9a0cdc04a800f0cae195443588d71b6e0ae440a8747006a0e8c4fa400f8032009c04a809306aa0cdc7e68609001e2aac217832d01de0b3446b400f8032024c1aa8337004e00bc05b8095122e182434083551f9a003c41d86e30c06155434d85ad0df627d2013c0190d7e009c00c835501260cdc05486570caa21ac6db805a8153006401780a9016f0a3433e40a98126009c00c8355066e1824217805b801e0d547e688e7124e01cc1b2818f06ed009e00c86c50d72009c02d8259066a18e4175800f25e6015c14b85fb0bea25ea02dc09306aa0064013865710d636dc47382b8804f006435c89fd01260d5419b8609005e016c01385550a820dcc14880e110da2d9a039c0e905721642013c355001e239c665832b08650066049801904c205540138c1716a62b9c0398b1b01522c84368884b10a61e043ca9067120e295a054cb1b15ce30f452b80799222419a039c073015201e40a04073803209840078355012605540138b53182e19645908c150da216ec4258805016e051403940b78da2214c3ca884b100a305c52b862f16be0a7c1db81fb07420b0c16289f9038a3cb2054c0c9015101be130840f0d7218f411b89730bbe0a8c20986a50d322eb405b845e804f024c013806f02aa2c841d586591c1d01be00c809302aa009c61e806f018a037c3d980dd1479037e5ed80dd8d664812062c64714aa40d45ed406f82aa2d44072864715d1009e0aa801904c201bc0628027081e08dc03c8b2106aa055406e86d11096214c4028795159a295451786450e6a0a7c23e83a1033a290203cc01904c21d1c7e6800f028e0f742d1823706aa024c0ab833700f1009e06280c9003209847e6800f06aa1b1435c85e101be04b411a802681bf00641308fcd00de))))) (q (q (q (ReplayFast.packedGroup 6 0x52618b872c824b043474f8005072e07040b38f9c823f04940ae411380be427c0ee82dc81c70424797909b00be427c261800505d203c42ce909319a23fac069909500be427c06d851f0a320c0c84b40d389462bdc494405f82260524069904d000a035c0838f2f00be06cc0db90371f3a0694028827080bf017c84a909b020e3cbc0a4800501a6413408f89290e1206248498cd1072e2ca47f580e3206d052608981af00be425406982e92136043c08390911e5e128c49487130f86060c851825f2125017e002909319a2017c7f5411f83ae424c6688fea82270cac069c0050d4e1a7406d80d71af635f40868e9f154e0e2c439405f800a017c08680d32099017e00280d701b23a7c08981671f3a047c02f814d02a208341aa83a881a705947ce800f023e09aa031c0632136126c15e400581a63a7c002909d10e605d47ce80d70e51034e002909d00c60ba484d80f101ae041c0868f2f209a167c0699095094606340d781b703663e7481b82d9034e42642ad84bf029221fa0c6c1071e5e426c06990950946001484e810d209a167c087909105d203c449487130f860c3c27740d381a6100c84b40d3820e3cbc040810d209a043c8488005213a018c84d80f101a642540d1849b093e42641f08e2d04de156c81b81b303aa084c0c681150232499c7f54213898201ac2cf87310e5e06243e184cb0e76343c18a82048347426c086904d020e3cbc002909d01ae23fc3dd928d08363e7428d87291fd503a60d3903681a7043482681071e5e426c07884a3008e23fc3de87bb0f3a4a3428d8d8d013e3fac7ce81af1da10016031909b01e203a484b81091e5e034c087810d2122413400290950946011c850866d04261eec385928d0f8e08aa002c0d302123cbc84d805508da001424d849f24124262002c0d302123cbc074909700c60434826909b09820ba407880d70ca22ca42cb855b09ce1eec6b9870b251a08ac263841b000a42647ce856d05b249cc81b8ecb0319034e0848f2f213603a484b84c100c6036c06c80d31d3e0aec82688752122068c24d806302123cbc84d82bd893e426425189fb21290aee0fb8112845703c406b841b013e131c176410980c6041c0848113a09a0b4c74f40e9822603a4797411381b6018c8509145212a0ba484d80f10946044c8488111021e3a7c115825b21460aec5109099106619948c9425b898a096a15dd0952136128c03182e901e235ec6be85f307da426425f84e7046f165c328422ba09a1eec94682370599044e0319145212a426c25180911afa35ec06d90a105d20c4433682bb08d63a7c08981a30b52466c11584c52132428c51085690be50aee6748891047a17e433e41a385d2426c07890a1192e19b493f406380c6426c84f859d209a0434088829a80c7427c031909701d23cbc0d1904d021a0aec17a90988577043474f803b2136130c1748b4b2136036c24d84a3158642520d1c08100d6426c17481a3028a0af474f810f061e42420d1c2bb2136130c15e8e9f021e42441779093211e0c343dd870b251a068c84c83d7093e1324241851f206e156c7f5839918e1068e84d80f101b2068c07b9075046236dc73f82c107320bf405141a38936128c84a83e103450af603a81f701ae0af215dd0a3064a4244088904d021e3a7c06b851f05763faa192c08100d6426c26182e901e20bcc62b87b90f56306416ec1df05b90c3e33690a081d3042c083829a805f3a7c017907480c7426c84f84c301d2018c84c83e7064a3cbc083810b1d3e4244179830d21461ef40d18319095e0c3a192d09f2136130c19287130f860c348488111021e0cae826832b1d3d0c9684f80e900c642641f380d3064a3a7c087810d2122413417982ef2146423c0d1849b237a03dc20d90751f3a3ad41188a78864b426c261832521220444826832b846e05c47ce432585d20c343de83178632325a17ec1b3206d08de03a80d7062d018e84d84c301ae0bf43de87bb06321c2c94680632122042c088810f1e5e413424f841b046d0c5e3948a2880c70ba484d82ef2126423c18b8f2f00c6425464b84031d3d018e43f89290ab615740d78063206d0c5e08381091d3e41340b88a2924c23e72187c12921290bf6174909b01e2139c24f8f2f02160bf484840e9a136427c26182e901d23cbc083810b0212424417e8e9f00ca426c26180f10f723064514926b206d0c3617482fd213503a684d909f09860ba407880db010203a47f5806703be1eac3dc84e70946425428c83039ad64272074d09b213e130c17480f101b6036406980e9209a043434b8e9f212200ec03b87070f860bf67e290a085eb3a7c01d909b09860ba47af40e98102426c84f84c305d2036417a80c300ca000474f810f21220bf484c80e905820b2416290751b6e423a17ec0651d3e01ec58942f585d2426c07880db0f72139c251849f212a42646b58b13213a11a40bb8e9e85d3426c06d843d05d242742298447212a332484b42ed9f3a0b6484c42e9a136036c17490a108aa35ac84a42e9a136425c22490a085bb40dc9358fea85b306bc0d99037023a399a16acdb9211d0b4e514817124e63e7211bc23714510b3620d8f9c857f413474f82bd94520aee0b882378e523e720c9c193046d09766608cbf0d9908de10880b3032a3b920f5c0b311f506660e7829f0c6506163c78cbc8117) (ReplayFast.packedGroup 6 0x5e0a7814d00ba2d0a00ac4050335001608d805100bd000684d8043002a00148268d7b1afa01140518e9f003a00040218005209a011410a80530182032c1da8d7d1af600540518017212e0b0436682e105be424418e802e808b005c84b8005008a4132029c06300860054002904d1af635f410580a31d3e014c00ecc3113423e7400e816702be3faa029cd7d1af6005402180a31d3e03fc1da8017212e130403582e10d9a41d416d82df00a5028e6a6917d1a39018e00b9097000a41340008043042e01160f18feb03ce337a021c015000a41340e38f9d008a010a029d0911612423a022c015000a41340e38f9d002e425c0518feb02d2427402285a919bd011600b9097002a001482681c7008a028c7f581c310d2337a022c01525e610f4002904d002e01141e19092808b428482683b5212e13040359091020a19b402290a30dba318c1348768808b070c0e38295212204147ce9037022e06bc6bd8d7d078e037c4b2849b213e07740714017802a0014826804525e611ac007909d00da3e740b48016808b0054002904d008a3e743cd8c310c7e35ec6be86cc808b001482680439d3e059c00bc1631fd5005600a90950146005c07580431d3e21cc6b58005209a005c0f3909f212e028c28f8fea80870014826801703ce427c0518feb002a425458885192139005e00b8005209a424c17f83c30761005e000829b09fe005c7f58005209a005484a8b11213a11a47384017802a425414d9091214219b4002904d1622427400b920f03e1005e002904d03c6005484a829b000213fc234909709824244850866d052a015400b8f2f01f2010c10b82150b2e0ed47e287c10ece28b4191908f058208b2021cf2f000a413400a90950536000427f90a10e8a3e7402181e308d2425c26090910cda005c0d7801b09361c6c0af401b81f2256404f4017800210f427f4015802a115485040159e5e128c02383f3002a005c0228053011e426425b83d50802003c015801b1156054409f8f9c80a73a7c25180f9000a413406881290dfe1c1c94687c30eb613a416086651816424a022c0151d3e3cbc3cf8044802f005474f90911e5e0c5c251870d0f7a1d6c07b818305820b1483a82d52145005679784a3008e005c00d801d00a6014483a8f9d2142174c0618063212203dc377870d002a34d2031c4a3008e001482680d100c6035c84b879d08d6101c285909c818742842e984a3008e0014826800109fe034406b87430f3a3a8c061840681af128c07c8005209a1c343de892909ce06bc0da8597086a40da031c005209a108c1c486dd0d7a427c28f815d1fd5005e000807d1e5e128c02380f92142005c14790750ba6018c851866704b61ef4932879d0fda116c2038625212e1514235909c80c7001482690a10046000403e801701a23cbc147907500c640dc2e9800f00ea128c0238d7b1af235f435e909f01ae1d0c3ce8ea3080e00541e9824d212e04fc2358f9d12ee20aa06bc4a301f21c343de892909ce06d48f485990e4205fa068c4c50986428c35e909e80c7008c002904d0002078403184bd098a0ccc0c781f50b26428a031c005209a078485085d30946011c07c806301a624a42cb870d07b61d0c3ce81c11d46101c7ce80c3802a04fc1264063800a41340f0800f000206bc10b859709ce23943de8f9d0f3a04ec2034017a142003c79784a3008e03e484882950cda005c81b806309d21eec9468929014206bc16082c5211e08b4472920f0ad63e72031c4c1097e130c84b90990f16427a00bc66d0046128c07c8005209a000400b818309d2428c25e81272125005e3dd928d125206bc0da814f1f39001600080051d3e028c7f5816d02ca42747ce80d100c6014484b909521360f4c21f84c1001e040c85080d7206e046400b8f2f0366128c0698929018603d4078859d0e26158484887c318c9005e0518feb02ca3e740028e9f00a200040b6909d00c6425484d80d1212e0f4c21f800f0206035c81b8119010613040eb8067002e03c407180e9185103c60518feb02ca3e740028e9f00a200040b6909d00c6425484d80d1212e0f4c00780d7206e046404190a100ce35e41479075009a3a8c3cc86d9044e08a428e9182802f4284000849b01720b04074828f2566005c83a908f07fa0ffc112873e81d3428484882950cda081c16b891c802f0a3c9599075211e01342e98225002d038e04190a121220a54336820709d20bbc3dd9093211e35cc11882d719122fba06bc11d02a1030e25189da814736f4849406388da0154487828f09fd017e0078150808b1c1c64b400580ea07dc0b88f9d0dd228a2000c0d7000a00047978107057d000602f909f000a413484d859d09860ba4078808100c6139c3dd87b90f7e4a3439e80e3082a027c00080450076030c83a8e9f051e424418980a281c703cc7ce8005209a038c06b81af036603a2079d09b00be427c002904d0b3a130c17480f1008606dc069909501e62bdc04f40f381c6426c06d849b093e4b1c84c400581e63e740868e9f000a059c08f8fea81e7038c02f909f0f4640dc0ee800501ae036406d885b1e5e02040868e9f00760444848909b00be427c26182e901e60bbc8498719211d038e02f80050d52156c2b8800501c606bc1cb909281c7001417481091e5e038c826810d1d3e044c08f8feb029238c481b81252125)) (q (ReplayFast.packedGroup 6 0x5ac1498c5c82eb1b2c35c814f02e903b6348868d01da00ba0eec6b904fa326a0ecc2ff060207465908e10838730fc0b58d2e8363391462e8027153e31e422b8e1c8287118c70c413d986631242f88c60815709943294083a3d21b1c42581b080a313cc4c4402782aa009c055401d8d6a2d6400e402d86961ad440f89d90852236c404812f030208fc3d382a3267a221c31d87b6805330f44ef81e50545009e013823d15820d245c5922f055e2132013c0ab011e2b042a5802716e62dac27a8ac51715009e055813d143e0144014854b048a050c0ce80270192105c0e180830059070e2a0891e828704f450f80290a9609144974029805201460a186b70c6a3c3c5608143027a1ad457791a50c6a287c4d6823f267a0a8c0288b8a8287273409e8a1f0a963e8c5b5413d8156070c0a180290279070e35a8361028606744b48b48828708842a581c316ba1ad44e6883f23ca050c5b541c3804e088409e41c189aa09da0cbc23f22dd02fe05f8197000506fe1e583c91fbe07d20ddc68108dd06c636886d309a20d243ca87750df20edc1dc89ad06fa04040ec81b0820f041c59b8b350c8e003c68f9204820f1afc0478b311426003c53289a31569007600e8106836f007410341b5803a471a0a3c01d028d051600e81448367007417b41b1803a4cba0d3c01d09d5069600e8aea8347007438f41a1803a1eaa072c00f08c21b1c3ba80e4833f04fc4de419b83361344261914a8337451c2629150830f061c16382c91b39061e6a982c51aad04de1e58c74818f12040a74097906e0dcc4b3408782b60962037cecd06c601bc30682a2810b0214867866d2211021633386692199020e0638d5e80d704bc0354081896607340c381d0803b055400e86b5033d00766ea801d122602144388083010207ec0dd4085810a1d5c4018136810b021c44d801d122602040428e09132e023c4be913b033d021e0418081010a025c362819b033a26440438f1718de301c2c68997170a191c78f4087812e066c4c880871012213c05685a700e1066e4b08deb0fc2202409bc991010f021c0428dad12fa023c72c8996812f240409b877f12a21acc41c407f8f3616ca00ec01d12fa1adc03f8083010e26fc4b080970fc6379a04bc01d12fa023c4cb8991010e02144058e58803b01fc4c88dad1016254400e88710106021c04087370fc638146c388cd1b86258200ec991001e23340d0819b012e08440438085034625f46d6880d0f12224c4808733132e18e419c801d014e16bc044867a834706840418087010a2c542b389608343226c4c88087010a003c46681a112fa023c39989968343020404288b68337025c90883311136025c9088311010e0204042833f132e0b2c3ab88031cb2264209bc893033d025e4b6819b001e068409b8087012e236209bc137010e025c4504137810e020c09b8d86834322cc49a88bd0f9e1dd44cf88dc80ff003c03f419b8d86021c042800f119a26440cd890111261e144048e591b5a265c47c897c83372644007819b10e2020c0438095033a030477e81a1132e27f45a486951a262e4426a83ae8343021c04287328337066c0cfc00f1199066e6f08950833332dc654866b198506360aa80c880e701cc0fc4037806e227c798417584fa05a66558cad0d99058e0aa8a5682bf1f5c1ce414182820b8a05ec4fb017905760078063027e057200cc0190c32056c307401982b600620aec15517a9053630c82a2802f047469881c1002d031635886c7018a1dd453f414b827e26aa0a4c155141502f629a80bc81bf067406f413b82aa2272096c6b52006236c3638311047e1e246e882e481cf191c0734107a3d2212c3c7883f0ef6463c1dc831b020d049635885d4805700ac096411f83b638c208bc155155d01be791806e82272e745b1892682131ad441f89ab06860fcc51b836a820f0d2436886d3133a0df426881d9265d040e0aa8a9c81fb13ec3fe40f9801e2974558868500b903d662e8e2b088a3872069c0f901a503ce502813f147903c60aa82a281d708fc122840f17d903a61de81be81cb2a5c4f18fa515a102360468a0a812f025c2bd40e38d6a2092058c647155902ae0078a72811f18d433f808f051a0a3c38a88f881330f14119408f8c6a0392013c027011d023610c8adc804f009c3618637259602642b686cd005b1a541d040278c6e023c01386c30ada1b3435c8098804f18dc047848b011a27040168589004d00b6016808f0c6e2704530848b047212c2047c6370d861b3431b84b90d261bec01686370e3a3972016c637005a023c0d0833501620bac17280ab001a19ea058c08f0c6e1b0c36688f919de00b405882d7097102c619a8695036218dc173839b01561fcc33c408f805a18dc361856d0916023c3668695066a2e441ce83a110de02ac074408f805a122c047835d17220ca4454402d81c63d1442a856f0a023f24058802c81d318dc17382eb14ce0acc46540e3801e026206fc2ad0741036631f81ea81af1ba412089e0803b0b9c0e682b30039034666689ce819707cc4a340c3a5e608d2060c2b1074a0e7a051c057023a07140a5406b816606642124035806a008413640638eba067a02fc0fd055600fc612405d9592003c54286b500a7056c616919480a316ec1e640458aa63bca021c2a5069a0e32017c0d906023dda00ec39916ad) (q (ReplayFast.packedGroup 6 0x1c1204dc017001230ec6e78463004e03fc2f386cb0cce376c2fe8dc708e611d42608527017e0a0c0038d5719f600fc37e86ff1aba491c94687411b96207453583d918fe0bac5f880ed04960924050809d0c3222ec04d40bf802e36ec004c5e701ea0024334866d1c9217f47108451004e11cc00b8f7b027a00fc69e8d5d0dfe38cc94684d714d6324407b849b1585002607a85e7023e10f405f82f301ae0a0c13380171ef6179c3fd8801248e1c1c03b8d3d001204f46b8881d0bfa358206bc0bf05e6179c07a811f087a37b40888df90ff620042fe92470e0e37948198009103902fe2f380f5023e10f413d86b9022e005c7bd86b7026604f406b829d02221fb440087630e0e0c7c8198c97058200f405f40d7887a005c7bd82670fda1d8c06b8320827b359c1418dec826700fc69488830e0a0914310411f8d6e009c08c845108c6388470c8c390bfa105c4a980611c92126c648811f1acd03d635b8c510cda03d401381190892311c624841712a630e42fe849b183a01846308c2f023f0bcc6ff40f598a219b42f381f102aa315421e8c510cda005c35b86cb0d72188c60787fb248e30fc1418c2f01ea0e9c23382eb189229ac6bb8c4c8223179c21e8266821f18340a640fb8ba6348207acc2f0ba6311a076c017030e31fc63982c318f5034e2488bda8193005c14b40c792de2e7a04cc5ed054500d665a85ed194500be0b88d46802f005c01a80c7004e034c04c802f09b633240998c46818f00bc00b809914ea008448540998192034c01a80170d6e1a44346860700220cd404c8c491c420a3c08780c68133005c0698035004e112404c8c50819300d406440d3806a03ea017c035005e03261448287187d00be06980170d6e1b2c0648293005e087c0088df6805f034c0178017004e1adc076801112de0cd4151861d148d03b607680c982aa034c01a80170d960a8c06481d30279034e348868d0c06034c44240c9806a005c35b80c881a71b2c00b80350d6e0a241408c6118ba30bc0aa80d318d2032620b80c9188d034e0aa8035002e2c4c62686b712a641246238c370ba618ac6064035806a005c3658b1301a6044463440d38d6e005c20b811e806b005c01380351c56113c0694035802e009c23284510aaa3892017c017004e1adc348868d0d720b040178035051e27ac1408a77086e03d2099c4590aaa315208fc017004e15042aa8e1b08ba393a07ac0f5023e2464624411f88861144623402f826600bc04cc2931bd900be099802f0132005c013811f18a2050e71084511c8904ce01780990582005c013810f122a047e00b802712a60e12087c0170d96013c0878b130223254c25a410f852637941498017004e11246fb4099802e009c35b86cb19220264645841718d212e464683e10896107402a8c1c8133005c0138455192900be01780910582005c01386b70d96026408780c718d2105c08881190286311a08cc45d08aa3142088c6b7002e1b2c04882c1005e026408780c718d2105c01382931bc6116422a85551c81031e01386b70d96388422a84631c2a031c624410f8132024400b80270d6e1b2c7228e2b18d2105c70e845301a715547274099802e009c0698451088a026470e40d381a603ee62e80ed852637da069c091002e009c35b86cb0886112470c8c51018f105c0fe884901d9026617d801710920ae2017c091002e009c35b86cb005e105c0fe8c690132031c228884901a603b602a81b881a730dc1638c2e805f024400b80270d9600bc0698c690132110c06340d3802e1adc0c640c79ada0b1c6da40999ac20b1c6d4402f9abe0b1c6d2401780461ae400b802f052602640a7827d193e30840b5817703ba32e42a98ca70b5d026600b802f052610f436586b9035e03b4615809924d6308c0b6813318aa04740e2855304d6307425d8597188e11cc62885af01a6464425f8c4c813300bc149828701da30cc00b8c2b01321a4434686b90396073458180c70216308c0b68c550aa616bc07d86030fe6310a07dccf3189217b407840ed802e00bc0768d33077e08ca076c01702d605c407681cb24d6326a076c017005e05dc0b580fb035e0a3421e86b9018e33c466785531a7a165c37f8703251a1cf4076811d038a09ac6358ce3125233b2076c0fb035e331c0ea820501af0ed411940c78d7249ac0bd40998d961ae46a38c5d03c605c467a825d24d6031a017c017005e026461f8d2f0d961ae40e1817103d205a4063c11b018d02666fb86910d1a0a2414780011ab202646f285ed0c0e1adc15185391be205d406b846d19ba378c0ad85d315b102662358b891be100be6fb801701da0264087828900020554151818f005d03b600b809901da1a4434682890fb61f9204ccd2f0d9630fc0e181710e5205a200bc6910d1a044404c8df703c2055401780170bce10bc6f28607110a0a0414484d71ab230fc6f6874d1bd1005e088809903c237dc0aa802f097a10f4151818f00020a041448d59187e005c19f821d1bda165c67d80ff19b607aa00bc6b70d961ae4031815d179a05a452780170e8a053c6418d0919ba06bc0ed8119192e05bc37e81890316364c08f418f8bda17ac6f284db1bf100be348868d031e03bc01781d883c31a4c0f381e11be615c40ba820908f507ae35b86b909da19940318afd1799079658d86471631070e0e18cdc83c7) (ReplayFast.packedGroup 6 0xb24525403b800e2c4400381f700ea005c35b86910d1a1b2c235867f170605740bf40398002001c00b825f026d00c628f8e4c805f394c72785171c55000600085531d0637c2000c0070d6e37b400080271bee11542248de31ea63792000cdf7002e36ec6f6801b0b2e001c35b866d005e11ac2368de51bc609e400082851ab2174c0aa8c0e805f008c00385b30b5604343f98dde800f001c00dc0171edd00263358e44800f00e400d8031000e002401d866d005d00ee0b88d3e8013001c01c801b00621ae402f80091a7e32dc944811b02d633b2004c6cb0d7219b46a3825d2512046c0b58cf4800f011c00d809b0062001c35c803b1b16002465b814f007a06bc0e38d6714463242004c00900761adc0ae8e44801300ec023801b0136179c004803d196e00fc2a98e831c8100f600b8f7b0d6e1ae40a78097035e071c1608069192100ee02380390136009c0188007002e1a4434686cb0d7219b401e86030c0e10bc0228297007e09740a78f830412083c093803a807f1ae4119821104f900f601880390cd619b400b801b1ef6026c00386cb0d72365472d803f0dfa325c03b8c95007a01b412e403f85e2019401f8e53098630640d08e0b1a36077c0918cf4807f33dc705403b802e1adc36586b9029e025c0e38f8305ce0c1c19382328073005c003829b00c21ae408b801700363dec04d8031000e1adc01c82f118ea0ed419082590ec60d2418c8d3d00ee00f402089790ed61ddc1bf816b1a42327c69b8b03029e025c0ca8b768073005c7bd8d8b18ea349400b83b507963e2c01c80770e0a1c1c3b387c30642263441380cf1b32364427682370fe500e635b86b9007200f4020803b007e328c6c18c771a9e05440a780a3012e251438d4061802e006c7bd809b0062001c0238061076a0f046bf82f106421d8c18c8c9700ee00f465786b9029e071c64340698076492c64b40618466011e00b80070535006e04f8c21014201846238031000e30cc178806918a2041404d86b91606053c0d7801b18b2022463084c5008e126c24e84a3189a30746fd826f0486071c2ad8c27022a046c7948ec08113028404481f118a9022604d8c51000e30cc034803105e2018462380a1013e308435c814f0036316461f80170d6e1b2c14b8553012e16a45f280a70112310a023cc3f014200c40038c3305e23144082809b09d21f043b38321076a31d200dc1af0986051461581c7183a128c023801a813f027c050c03101423142059c22300d21adc35c80b314f603260aa8f7c816704fc09881b480c331440188061014319b462e40618062017c03080b3183a03240038c3305e23144082809b0d6e0c7c3b487c3019a093c050849b093e1c6c4658c4c8143005c36580b301363144018810500be307403080c9000e30cc178831f0ec24a343b487c3019a0b9c6cb80a1030612fc8db8c61189a179c80d40cd8d721adc3138a3b14ae126c97784ee81931adc16082c5045a30da059cc5d016631445358c4d097e017c018800718660bc4082809b0d6e19b46cb831f09361d8c5bb926507be31242f68d768167017c35b86b9058207bc62880310d724a246108c5d0cda027e0aa8f96813b0034172409b800e005c14b843d0d6e026c04e8c4718a227ac1ef8c490892317204ec09b18a2115462e409b8136027470c81191c89027604d843d02861adc00380170eaa30e204dc9e500bf001c06440138d6e105c365801280af1ae40a74031802e373c61d8f7b00621bfc946801700ae32a40b38cd91b7a370202bc0170d6e1ae4581814f035e015c63f803b1252027c6e2849b2315015e35c814f002e090c0e3811b1a5605ac66c4031802e1adc35c81291b8a00c469e8c9700ee355c63f803d195236ec04b8b03029e02cc8c54031802e04a46e286b70d9610f422584171b8e004e4a98c688013001c00b8c511b16373c6b38f7b05a23d9a003c007002e00246e7813d00260b0c5808dae8027005c00380091c8a026c14186cb116a0272004c009000e004c02f8b01058203b405f80310d6e1ae40ae8ca11862015c0a88d21023605ac6674031802e055435b86b900c60914607866d0cce376c185827f0062005c35b86b902ba090c65440bf802e375c6b682c31b69017e0038b010026005c0048f7b000e1b2c172809d1bae35b46da805f087a2a7c0d892271cb64a3c71d405f802e001c365801305ca027402f8008813b1adc0aa8e6e80bf005c6eb8d6d00be196472d409b8026005c14e4013845e001c4408a1b02aa0742004c009050630fa004c00718ba055435b8017187631443368c0f0d721b2c61788b5074d001e0048c5d002e001c04d80090bce1b2c72280bf1cb617f47158a9f013a37dc1418012817f1a443468643019a1802003c09b001202fc00385fd1c8a396c066c0cd1ada0a0c6fb40cd8cd60bcc35b805f087a115c70e841712a6126c6ff8c9480bf00fc35c866b022e0bcc35b88831a5209143838c0f17a21f0c7648c56800f005c05f8f7b04f6026c00485e70d6e1ae47228e2b110a2a7c04e84c10c860fcc20580071ada00fc69486fd0dfe491c3a08d771c7629ac5f88db5019a017c478824a817f002462e409d953e11cc013401385d635b4535803f1a5238ec0098bb08137002400b8dd68013026c00b8009050636ea04dc09b002e002461d8dcf08c6179c6ab8cfb04c2)))) (q (q (ReplayFast.packedGroup 6 0x2fdc4aa85b90c8e2904316847902550016002861b001e009c54b8017148203ac0088b0517ee275c4aa40179096005c00cc0111609005e0078a97000633fc36982a917ce064c77640058006001406c8bf68027003c54b40118002000c3a78a3917d9003609a8bf6801300045f04007801e3a5454b4005801e2a5c2918a40800705540724001800a003400185270d7200040a78f8308de001c21780391712215c7414007801a000c2938005000211bc35c8b031d0633cc2d54001800e001400080170d9619ec00181f1033221742938e830b563b4c03d800d0d6e11bc26c80ef0072057472d80091bad00360038005000211a444280170d9619e400181f1140e031c14580851bed00160028001000e1a44346800d006a0a2c301400d8002005c365867b004e000c35b8885002238ac2238e44800b009c00180051bca11346fb4005804e000c0098de308b237da001c001002e1b2c33c80030002001c35b86910d1a003400c8e4f000a37c465c828b0c06057200cc00700360a4400c401b8002001c23588850d6e1b2c6fb815d000a05a200cc00708d611b421e80010036006472d401b8002001c235888508da005c35b815d05160014063819919421c5c6594019800e38ac70e8d6d051609cc6ca400d8aaa000400386b70d221a3400640038002001c35b86910d1a00bc001801b001b393c0088603051637c2001c001002e1b2c33c802f19e2000472886b71c9e000c71288850031000e001802f0062350c0f38007021a393c01180750d6e11a426c80ef007205746f8817f05221c9c45f800c80730004348868d17e900c6000802f1ca2005c6e98e4f0cd210f4678806705e6001c0eb803108d2386c72084c50366128c0db8c928063393c0008e511c4a22142f480f0805f000c0008007002e1b2c0178679110a00c421e846d0aa6165c2d4803f007a01043348039007634da020c0170d6e33646e38019803217a41514039807a001c01c8cdd19ce33b4145827919a500e635b815d003200e415185e91c2900fe00080171cb633d46eb8e451c56351c03381d705e6315c08284c10f86068a01ec001000e005c6ed8e4919f237e46a58e2f020a13040eb828b1d36366201dc0071a7e34e469784c107a617a414880fb111d00e6033866905e6001c35c810103ae051c7108cb5098a06dc41a40318002221400b86cb0cf2001c35b80270022396c67a8dd71c8a38ac17984c500ce19ac082843f1c3a105c588849b1a8e075c4da81a6805f001c23585548007000c01780310aa900d600980270002005c365867b0d6e00449138e5b1bae391470e84b50cd6217a018c001002e001c21e846d08d638547158dc71c5e339c7138e21033619a4179806703be04140d284a3036e3232017c0030002005c365867b000e1a4c7288dd319e216ac7268e411c4a0bcc268806703be19ac082843b0ade2c4c21e8469034a126c0dd4003800600c467840038aa6001c2aa846d0b5e000c2118001110a001c14580c7054645ac4188725007633d428f8e528007000400b8df919ba37cc6f68df71bc636ec17981df020a051a000c00700020a4401e8007005e005c365867f08da11ac000800302aa1adc348868d0d722e0c0ae8dd71ada00d407980bf20360b2425a804f192900d601e8007005e005c365867f00061adc000869108da1a342358b8302ba0a2c6ca8e2b1c3a0f4c02581551c8a35b435c8ccd087a0b94998901b0166127471d402f800600f40aa8007002e1adc36586b9006a00e401784691ada38742858a8f17a609147418a3d00f616ac769809c805f000c01c8035007a055400380170d6e1b2c35c8ccd1d0605cc2978a8f17a601ec6b6802f1a8e0914104809d01e500e67278035800600d400080170d6e1a4434686cb0cfe00e4303815c80730a2c0034035800600f40aa800708d2003401c80170d9619fc285803517ba355c3368d668073005c365867f02aa371470c866d1f2d00d635b850b0ba62f4a006c0170d9619fc35b8dd3007235a2001c03d02aa000400380170d6e1b2c001828b001a374c6b48e4f006a11a433f80399c82386c33685d3181d00d66c78e4f0d221a347128607013100360018001001a1ae40038a27023a00f4002828b002e11ac23680351c3a375c6b68e451b2a33d468d8e2b009a0414178822307a6130463e40358aa61a4400080030d1a001c01e846d08d62e0c365800d01521ae435b8063179a053c01a803b033e1c8201ac0390b5d00360038001051600f40aa86910d1a1b2c12e8cb908d611b45c180350545000e293803d000e005c36586b9007e0bac001814f046a01ec74187df041203b400685aa80071b2c00b803f05d6000c3ef403f82aa1adc01f8041008a011c65085d30169011e29386b9029e01b401c85ad1d05011600386cb0d72097403680051a8e05b467a403f8d961ae401f825d00da2e22020c0070d7232cc03680051a6e05b4671403f800e00041458527007a055400b86b70d221a3436586b908d219fc303806f054616cc03680348007005c6508ca90592000a01ec03f004e05540008007002e1adc36586b905224bcc06182eb199a015c0688ca119520b24145803d04ba03744d8403f82aa000400380170d961ae40868291252601f4979801f00aa0bac01e80f30ea603b201ec6cb002e0bac35b825d194232a465980030ba6) (ReplayFast.packedGroup 6 0x3c4dd8059014b29f400e4059801e0cfc0028117169e0962002c005009f003c13e4005842216bc052812f0422072c000825303da003c0278e43079606fc149810b23b613642aa80f708e6001495f404f825e08440e5880f24d6000412980d7009e080c07d8555009e04bc0e58059074a032c06d84d9257e11ca02cc04f240e391c05c830900b20a5a06bc12f001e000406b80a50422072c0c08e8b00b601040448245027e1e8403540fb8422072c93581ed00023e0412981f5077e05645da805b009d03de71e849905f21d643d6862b003902960978253042224ac19f83cf24223e0407b80a50fe6478a07bc12f04a6000410881cb12560cfc90880f7004602e406d920703da250a07bc1ed182103d632380b2808716e4021809a81930324020408b81160262079d1eb03f6019a013c4e5004d03be2ad859481db156c24a40038ae2000a075c573000503a62ba800281cb123c00140e38b0e000a070c5890005037e0ce8002816b140400140a18a06000a04bc6c3000500ce04b81170c7202840198002814308844638b0c812f088400e88c714f9022e0bc80668113004c00e809d205a026a041c0b3127e007203dc00f017901d603884fd010901b61a5834900d9018605e8245017d00fe8f580b4807b18f400b401d81161acc00e80a10d8e1dd406f8c1a803b022c359801d00f600fc01e8074807f007404a801d00c209d201ec03d012e20e43bf918f001e00fc556401d983600f40418003001e2ab43618097005e00740444061807a025c04586b300f647ac94c81f70112023c020824511b6018403a80af0a4e260a041c08b09ea1acc01e80971836003c556883d010648b41a492050bde3d7206fcd0304e9034e0aa80d28083055402040dd82aa0792016c155005900a60aa802881b30554585409382aa024a046c1550119035e0aa80f281a3055406840d582aa2a62067c155035102de0aa80b6819b055440d40c782aa2d4a062c1551735030e0aa8ac6817f055451740bd82aa2a0205ac155165502ce0aa8bb8816305545d340a982aa27a2051c15513f102860aa89f6813f0554534409d82aa298a04dc15514b502660aa8a8e812f05545a8408b82aa2f6a044c155182d021e0aa8ace810b055451e408182aa291203ec155143101ee0aa8a5480ef0554602407582aa2c62039c15515e901c60aa8a0e80df055458d406d82aa2aca035c15515fd01a60aa8a0480cf05544d9406582aa26e2031c15513b9015e0aa8bdc807b05545ed815500c62c6401e800300ae27dc359859a80af09d40aa803d00ae00046018da300ce305c0318b190d6a20fc36383430f1200d45db8e3706a1018e0aa8065176e00f4001805700c600046018da31836019c60b84e30179019e375805680cb002402b406382aa003c0318aac807b09d40aa803d00c727dc09c8b4f15c901860aa8bdb1d1e27da01ec15500c2015c0008c0315ca00f42c08aad17f62f6a01ec15500c2015c4c9803d01be1bec15988e0807b055402b8061033a030401e807117d215e477e8c170002300c031804113261354266815f128a2edc34084e31d6607fc1514063962a015a030c15517b62c6427e827480af055402b8b19001e2ab40308063042205844258b650da5018e0aa800f155a1ad4090406182aa27dc02b8b19001e0adc5564057801e015a02fc99b0061015e0aa805713ee27245728aad00be000c07187e3169e04bc25481ca80bf055402b89f700b62724256405b82aa122451c804080af05545728a15155901565f580ee809b0554572864715cd012e0aa8a570c8e2952009c0b1022d003647a8002800308840a981550422003c35f833100021b7c00992110282029c49581f31f0200342c38e6901dd00360208211001e1afc1988001242224ac2bc819302ae000c55d8b8900960034097813f00e6016c08b8aad1efa19b43d8404b97b62e6c0698858801b000c97487c522e608ec12c829915c90006495897505160a4435f8211066248440ab81931db60384108807b1456003c8ed843d042211ac30486bb0002055402082a316420034087815d010e02dc7ba400d801a3b640b290268003000451340478a56009a022c1fb027203a2020c00f154a2b743428bd2807f2e9446d403d8c7200ca01dd0f321da15748224039888211c4013401380262efa01ad20b035608fc035400180022502019c001137d00c6000891e805f00042c640238002343200dc00122f9006600089fc802f0004787401380020b82008c00118cd00367df8fa11f863e6c1398fce800b000436682110101000e0aa8011000a2fb400185d3001e2a5c0a58bc08007000c5d0800517da00341fe8bc0801b00140068bec80232b44007899d152d001e12280c4800b08840028bf917ee2b44917884d0ef6003c3508a96800b000431a8f0f0031000e001800517f20044582800717da00940458bf714822f0415182a50c9a0352003c011160a000c00b8b3d000e29041548012802f00445828ad1000a2fe40018bf70b72005c52089390085005e19c803307dd001e0088007160900164b18003000a2fb4012863b1536005c2068019113e125c089401997ee29045828bc10d66003c54b834b2571005e5fb8647000600145f68a9b004a290400b85b50d4e17142e3811317822c143598af8802f00144ff8bec800b006400288050006)) (q (ReplayFast.packedGroup 6 0x5e0a5800b801e002c04f8afd020d002e007803d0076002c0358099056a0214035808f005d002e01e800f07e626ec005803307fa005a019c00f137600cc00bc0412026005a019c00f007600cc03489bb1072463c4018311008900fe8f58981231207dc4f38102801700f401d800b0c721e1c01f83fd0442010201fc12d00e5002e01e803b007e002c047804107fa0fcc09f8f630ee21b6c40480450622121416780730122299a022c67d1152007432188f700e5002e00588db00e100fe1f9823f094a01041fe8245017e22a412383110c863dfa01ec6bf007a01141f9800f137600fc3f780f2808b00f4047804107fa1afc007827d008a023c0208f370436149c3e88060808b023c02080bd00ce22a449b81fb030900fe0078103015202047d18e8f008208fc252403d8d7e003c4dd808500c602643638739008900ee36288f9000500e657e805d00c6185c043403789c6248c3a58673054e174c42084aa8057096402b856b02f9006600c800f0066002435a91e910960074917802a802f005c00e4031853e007a017ce950081007e00f80f08057031c051876f04b100864dd80a4803f007441681c88007002400180948037040c00a8866800700440208009015e149c00d80df003e1aa41aa800301d216fc0108b031e29007e06f8b9d073a0e844938305003e3c5403f81cd10ae038c2d5401b803601ec00580410036268c061401b803a11f402085b90d62094452183470fc2202496e829f0321002e004800f00d21ad4005801d09f6006c02084890bc602fa00dc00b0012007400780690d6a023c54481628017002400780690d6a00740058017a57603c2005c01d0012005c008801b001601043208031008e0212005c009002e002c007806900fa18d40b180e70291006e004801101be003c034801b0b86098c78a8085025e042200dc01700220034004813b0082190401885270b560cb407186108023002402d400b8016003604a80098012253406f40098d8a00bc01e80410d620024006839f073a0a7c1a3801d0b72006c01c80fd100d00360088001001a07cc004884501dd0036362801b0022000401e80410d6200dc0fb800d005647ac083402b802200f400080410d620ff401f400d8022000401b820f005600244bf86c5005e00f402086e5108a0ec411983470d3a1a9c0938309003a03b401d87b5083e0f7c27d860b024a057400640398c5e4b7407a4037839604bc006402b80220824476812f128a003600484fb007a0104358801d0b7200341a383550dda00cc3b58366801b00f4020801d0d8a00bc1d0829f001e00cc00689231356034a006c9d1016d0026008800112fe00240158037039e0134025800d04d6289c340803908e61552026c011000225fc01b81cd00aa083c0264055873e0e7415886a910ae038c0014037802200044bf80ad014e00dc071805901c2015202cc011000225fc0568037014e013201bc00d000602d401b404d8022000400480e304ae0162015c35520da160401583a1006e0ac405a80e9000603940f9885712be218a008c011003200f4020801d0b72019406f86b100be012c07485790a7a13c435480b501421c441d08037053e02ac49180330692013202fc06501be01b4060801d08f21a047a1873501e2017c34d86a50c0101b603280df002e01b41cf839d05b61aa40e680e90382000a036c06501be016416d83950402073202cc01d01be0e84354869d0d4e03a400184790d02016440a87350612182c078406580320074008806500ee02cc23e803d008216e4358806d0d1223a43f18851135d01960088065007a010400e864700f21dcc0584079803a00f402085b90d622a8433284fb0106212c402882109f23c4a032c1810032019403b8011016200742c2834080db02cc23e825080cb00f40208ad500ca28cc00e40658afa00640c08011010622548f9405f818203a400186811e8613540ff84b080b321dc1cf404b81be03aa024c0d501720334152813f01f214fc79b404380961ad400580490086001402c8fa506d60234047804d24090166461804b8016003c045400b801624aa024c00f00ce00140324043801e00cc00280490d6a1bac02188388093003c4618032808745cc7b68259245e0072005c00f0016010c019400b80160014024808f0082012c00e8059048a06f402f80c307fa021a02fc005169e012a02cc049001e012c00e808f008216e4463800502920d247b6876b0dda13cc042404b8092003c04d801d00d2023c020804b042201e402f809c8097003c04d857900ce22bc04c4049801e26ec00785c10af20222021c005169e15e44c78086801715e402c800f000a002c000805b242200740f98c1100463a2c02080430096004c12a80dc808700744ad86d501aa212c3b680f68017459c02c8043001e026c002800b043627640468a3900d9002e00d822100160124020801d009a18c2021c00f0086036c00b80fb00ce02744dd8c9c81b7003c2bc863b118e03ec0444043801e010c31b863b118e15e404480db01f700145a7408980262a4a021c017000a032c00e8017012e006c0078069013a0224150808f00860102032cb4f00c90226007808881ef01b41b3400b80363b6c00540db907245cc02686ce81af08fc00789ab07e6221c02083fd00c102260448068819701b44ec40b9810a01a427e807080b3) (q (ReplayFast.packedGroup 4 0x1ac07c8529004e03642d04003801a0d84002866500061ad4008823f081e007405c8049005a007c035813f01ad005607c84e300e5004600680148007000c0088015a2de236c0354011800601041228074800b001c00286eb001600440068017002a021403588db048a23440204015802e04fc00a4017801e026c0058011001a003c04e8099000e0014375806910ca007200ac00f137600140058017104a1f340818099002a4bac28a809711f2008c06440178016004400680ca8023003c0a7800f04fa0044002800b0aa63a0c65d80228023002c008804f0aa63a0c7c886ad019d004600380050dd602ec0fb800f001626ec00d800f000e0014375800b04fa03447418f370125002e0218006800b00140058011014605e402b400b80ae01bc00784fd022d00160078057000a010405b814b022d001600e80570d66001c007800513be30f40184005822e015c35988250f9a1b1c3c48775107e001c0b1801701e2002c12c823f20ce0d241b4802b00de001400640178b76014412c400b80ae001c44383f309e64c5c28980051d99001e003800b0d6a005c0298258802f002c35a80a48017001c0078021022d001e017800f002e0264003808500320ad40354007802e003c04c808f0082002c0034017805e003c4dd8017007d00be007809f020e) (ReplayFast.packedGroup 3 0xe003c0218001000a19944dd810323d215fc42580130d9d00060058039000a001c00180010012003407c806b0022009461e801501e2192c3f340118082000c004800d00d6004403983fd000a001c00080f90a7e4c640d687e901b24522008c0030012003403580070662065c2c1400d80061ad441c86c70efe1dd401a8003000e00042108809001a06bc00e8041000a199495e88190d6a001c1da84fd11b60174069803701890036003800500520072001c00700861ad4001801d001a02144308086801b13f4001c003000a1ad400688250fd6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34959 : (runProg 6 (evenMask 217) (s34959,get4 s34959 0) p34959).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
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
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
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
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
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
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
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
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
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
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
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
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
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
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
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
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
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
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h31 h43 h46 h54 h61 h63 h64 h76 h84 h91 h94 h104 h106 h107 h110 h116 h117 h124 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s34959 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3800,(R (R Z7255 u28 28) u116 116),(R u1 Z3 1)⟩,⟨(R u12 Z775 12),Z5202,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1734,(R Z5845 u124 124),Z1734,Z1734⟩,⟨(R Z2660 u116 116),(R Z6580 u31 31),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4210,Z7518,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z997 84),(R Z5371 u124 124),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1888,Z6060,Z1888,Z1888⟩,⟨(R u57 Z2935 57),(R Z6754 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4415 u124 124),(R (R Z7754 u28 28) u104 104),(R u7 Z342 7)⟩,⟨(R u71 Z1165 71),Z5561,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2126 121),Z6244,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3353,Z6900,Z3353,Z3353⟩⟩,⟨⟨Z599,(R Z4694 u117 117),Z599,Z599⟩,⟨(R (R Z1365 u28 28) u59 59),Z5695,(R (R Z1365 u28 28) u59 59),(R (R Z1365 u28 28) u59 59)⟩,⟨(R u43 Z2408 43),(R Z6416 u31 31),(R u43 Z2408 43),(R u43 Z2408 43)⟩,⟨Z3591,Z7056,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3835,(R (R Z7285 u104 104) u116 116),(R u65 Z23 65)⟩,⟨Z811,(R Z5258 u106 106),Z811,Z811⟩,⟨(R Z1764 u106 106),Z5958,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2689 u20 20),(R Z6634 u104 104),(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨Z270,(R Z4255 u91 91),(R (R Z7595 u28 28) u116 116),Z270⟩,⟨Z1027,(R Z5404 u117 117),Z1027,Z1027⟩,⟨Z1931,Z6114,Z1931,Z1931⟩,⟨(R u121 Z2959 121),Z6811,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4506 u124 124),(R (R Z7785 u31 31) u116 116),(R u65 Z422 65)⟩,⟨(R Z1207 u20 20),Z5591,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R u43 Z2210 43) u59 59),Z6294,(R (R u43 Z2210 43) u59 59),(R (R u43 Z2210 43) u59 59)⟩,⟨Z3433,Z6934,Z3433,Z3433⟩⟩,⟨⟨Z641,Z4931,Z641,Z641⟩,⟨(R Z1498 u94 94),(R Z5730 u124 124),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6456 u28 28),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3642,(R Z7105 u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3877,(R Z7338 u104 104),(R u1 Z39 1)⟩,⟨Z869,(R Z5290 u124 124),Z869,Z869⟩,⟨Z1820,(R Z5992 u28 28),Z1820,Z1820⟩,⟨(R Z2821 u117 117),(R Z6674 u104 104),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4298 u117 117),Z7661,(R u7 Z304 7)⟩,⟨Z1076,(R (R Z5452 u91 91) u124 124),Z1076,Z1076⟩,⟨(R u7 Z1984 7),(R Z6164 u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z3094 u28 28) u59 59) u64 64),Z6856,(R (R (R Z3094 u28 28) u59 59) u64 64),(R (R (R Z3094 u28 28) u59 59) u64 64)⟩⟩,⟨⟨Z458,(R Z4567 u106 106),(R Z7817 u116 116),Z458⟩,⟨(R u84 Z1227 84),(R Z5636 u124 124),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2256,(R Z6332 u104 104),Z2256,Z2256⟩,⟨Z3489,(R Z6980 u116 116),Z3489,Z3489⟩⟩,⟨⟨Z679,Z4976,Z679,Z679⟩,⟨Z1638,(R (R Z5766 u106 106) u124 124),Z1638,Z1638⟩,⟨(R u57 Z2525 57),(R Z6498 u31 31),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3694,(R Z7153 u104 104),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4068,(R Z7457 u31 31),(R u65 Z71 65)⟩,⟨(R u84 Z905 84),(R Z5336 u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1836,Z6026,Z1836,Z1836⟩,⟨(R Z2876 u127 127),Z6723,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4342 u91 91),(R (R Z7734 u28 28) u31 31),(R u71 Z326 71)⟩,⟨Z1121,(R Z5500 u91 91),Z1121,Z1121⟩,⟨Z2042,(R Z6200 u31 31),Z2042,Z2042⟩,⟨Z3321,Z6884,Z3321,Z3321⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R Z4643 u124 124),(R Z7851 u116 116),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1288,(R Z5665 u106 106),Z1288,Z1288⟩,⟨(R (R Z2316 u46 46) u61 61),Z6374,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3546,Z7016,Z3546,Z3546⟩⟩,⟨⟨(R u71 Z733 71),(R Z5032 u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1692 65),Z5818,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2610 u116 116),(R (R Z6536 u28 28) u31 31),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3738,(R Z7200 u116 116),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3806,(R (R Z7263 u31 31) u116 116),(R u1 Z7 1)⟩,⟨Z788,(R (R Z5212 u91 91) u106 106),Z788,Z788⟩,⟨Z1739,(R Z5855 u124 124),Z1739,Z1739⟩,⟨(R Z2664 u116 116),(R Z6592 u31 31),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4216 u106 106),(R (R Z7537 u31 31) u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1002 84),(R Z5377 u106 106),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1898,(R Z6068 u31 31),Z1898,Z1898⟩,⟨(R u57 Z2947 57),Z6760,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4430 u106 106),(R (R Z7762 u28 28) u104 104),(R u71 Z362 71)⟩,⟨(R u71 Z1172 71),(R Z5568 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2145,(R Z6254 u28 28),Z2145,Z2145⟩,⟨Z3372,Z6906,Z3372,Z3372⟩⟩,⟨⟨Z615,(R Z4703 u124 124),Z615,Z615⟩,⟨Z1447,(R Z5702 u117 117),Z1447,Z1447⟩,⟨Z2431,Z6428,Z2431,Z2431⟩,⟨Z3596,Z7071,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3858,Z7293,(R u65 Z27 65)⟩,⟨(R u1 Z821 1),Z5263,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1788,Z5968,Z1788,Z1788⟩,⟨Z2732,Z6644,Z2732,Z2732⟩⟩,⟨⟨Z288,Z4271,(R (R Z7603 u31 31) u116 116),Z288⟩,⟨Z1044,(R Z5410 u124 124),Z1044,Z1044⟩,⟨(R (R Z1949 u46 46) u54 54),Z6126,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2963 121),Z6832,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4539 u117 117),(R Z7793 u31 31),(R u65 Z430 65)⟩,⟨Z1212,(R Z5598 u106 106),Z1212,Z1212⟩,⟨(R u43 Z2243 43),Z6304,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3441,Z6955,Z3441,Z3441⟩⟩,⟨⟨Z649,(R Z4942 u106 106),Z649,Z649⟩,⟨(R Z1600 u91 91),Z5738,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2487,Z6466,Z2487,Z2487⟩,⟨Z3651,(R Z7119 u31 31),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3881,(R Z7359 u28 28),(R u1 Z43 1)⟩,⟨(R Z885 u20 20),(R Z5299 u117 117),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1824,Z6002,Z1824,Z1824⟩,⟨Z2829,(R Z6686 u104 104),Z2829,Z2829⟩⟩,⟨⟨(R u7 Z313 7),Z4304,Z7682,(R u7 Z313 7)⟩,⟨Z1088,(R (R Z5466 u91 91) u106 106),Z1088,Z1088⟩,⟨(R u7 Z1992 7),Z6172,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3197 126),(R Z6861 u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z483,(R (R Z4576 u106 106) u117 117),(R (R Z7825 u104 104) u116 116),Z483⟩,⟨(R u57 Z1239 57),(R Z5643 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u12 Z2260 12),(R Z6344 u116 116),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3501,(R Z6990 u116 116),Z3501,Z3501⟩⟩,⟨⟨(R Z700 u110 110),Z4996,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5771 u106 106),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u121 Z2547 121),Z6508,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3710,(R Z7164 u104 104),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4098,(R Z7463 u104 104),(R u7 (R u1 Z100 1) 7)⟩,⟨Z909,(R Z5350 u124 124),Z909,Z909⟩,⟨Z1848,Z6032,Z1848,Z1848⟩,⟨Z2885,Z6731,Z2885,Z2885⟩⟩,⟨⟨(R u71 Z330 71),(R Z4360 u91 91),(R (R (R Z7739 u28 28) u31 31) u116 116),(R u71 Z330 71)⟩,⟨(R Z1127 u94 94),(R Z5511 u106 106),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2053,Z6208,Z2053,Z2053⟩,⟨Z3325,Z6888,Z3325,Z3325⟩⟩,⟨⟨(R u12 Z550 12),(R Z4665 u124 124),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R Z1312 u28 28),(R Z5669 u106 106),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2332,Z6386,Z2332,Z2332⟩,⟨Z3551,Z7038,Z3551,Z3551⟩⟩,⟨⟨(R u71 Z742 71),(R Z5040 u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1700 65),(R Z5824 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2619,(R Z6546 u28 28),Z2619,Z2619⟩,⟨Z3759,Z7211,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3823,Z7268,(R u1 Z14 1)⟩,⟨Z800,Z5236,Z800,Z800⟩,⟨Z1751,(R Z5863 u117 117),Z1751,Z1751⟩,⟨Z2669,(R Z6598 u31 31),Z2669,Z2669⟩⟩,⟨⟨Z247,Z4231,(R Z7578 u28 28),Z247⟩,⟨(R u84 Z1010 84),Z5390,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1919,(R Z6082 u104 104),Z1919,Z1919⟩,⟨(R u121 Z2951 121),Z6780,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4462 u124 124),(R Z7769 u31 31),(R u71 Z368 71)⟩,⟨Z1182,(R Z5577 u117 117),Z1182,Z1182⟩,⟨Z2160,Z6268,Z2160,Z2160⟩,⟨Z3378,Z6917,Z3378,Z3378⟩⟩,⟨⟨Z625,(R (R Z4715 u117 117) u124 124),Z625,Z625⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R Z5710 u106 106),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨(R Z2451 u127 127),Z6438,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3616,Z7078,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3863,(R Z7298 u31 31),(R u65 Z31 65)⟩,⟨(R u65 Z843 65),(R Z5269 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1803,Z5976,Z1803,Z1803⟩,⟨(R (R Z2743 u54 54) u61 61),Z6652,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z292,(R Z4276 u106 106),(R Z7641 u116 116),Z292⟩,⟨Z1051,(R Z5424 u91 91),Z1051,Z1051⟩,⟨Z1960,(R Z6136 u31 31),Z1960,Z1960⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z6843 u28 28) u104 104),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u12 Z443 12),(R Z4548 u124 124),Z7800,(R u12 Z443 12)⟩,⟨(R u84 Z1219 84),(R Z5611 u106 106),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u43 Z2247 43),(R Z6312 u28 28),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3449,Z6965,Z3449,Z3449⟩⟩,⟨⟨Z653,Z4949,Z653,Z653⟩,⟨(R (R Z1604 u91 91) u127 127),Z5744,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R (R Z2505 u104 104) u128 128),(R Z6476 u104 104),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3671,(R Z7134 u28 28),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3885,Z7428,(R u65 Z63 65)⟩,⟨(R u84 Z892 84),(R Z5305 u124 124),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1828,(R Z6010 u104 104),Z1828,Z1828⟩,⟨(R u63 Z2840 63),Z6698,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4316 u91 91),(R Z7698 u31 31),(R u7 Z317 7)⟩,⟨Z1103,(R (R Z5486 u91 91) u124 124),Z1103,Z1103⟩,⟨(R u7 Z1997 7),Z6180,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64),(R Z6867 u116 116),(R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z490 u76 76) u106 106),(R (R Z4583 u106 106) u124 124),Z7831,(R (R Z490 u76 76) u106 106)⟩,⟨(R u57 Z1253 57),(R (R Z5648 u117 117) u124 124),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),Z6352,(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨Z3519,(R (R Z6996 u28 28) u104 104),Z3519,Z3519⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5008 u117 117),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1659,(R Z5776 u106 106),Z1659,Z1659⟩,⟨Z2564,(R Z6516 u104 104),Z2564,Z2564⟩,⟨Z3716,Z7175,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4115 u124 124),(R Z7472 u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨Z932,Z5360,Z932,Z932⟩,⟨(R Z1866 u104 104),Z6044,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z6739 u31 31),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z334,(R (R Z4364 u91 91) u124 124),(R Z7744 u28 28),Z334⟩,⟨(R u7 Z1135 7),Z5537,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2083,Z6218,Z2083,Z2083⟩,⟨Z3331,(R Z6892 u31 31),Z3331,Z3331⟩⟩,⟨⟨(R u12 Z557 12),Z4674,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1322,Z5684,Z1322,Z1322⟩,⟨(R Z2344 u110 110),Z6398,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3568,(R Z7043 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u71 Z749 71),Z5048,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1706,Z5829,Z1706,Z1706⟩,⟨Z2632,(R Z6554 u28 28),Z2632,Z2632⟩,⟨Z3776,(R Z7222 u104 104),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3827,Z7275,(R u65 Z19 65)⟩,⟨(R Z807 u76 76),(R Z5245 u124 124),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1760 u106 106),Z5886,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2677,(R Z6610 u104 104),Z2677,Z2677⟩⟩,⟨⟨Z265,(R Z4246 u124 124),(R Z7591 u28 28),Z265⟩,⟨(R (R u84 Z1020 84) u116 116),Z5397,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R Z1923 u117 117),Z6100,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2955 121),(R Z6788 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4486,(R Z7775 u31 31),(R u1 Z398 1)⟩,⟨Z1198,(R (R Z5582 u117 117) u124 124),Z1198,Z1198⟩,⟨(R u43 Z2196 43),Z6284,(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨Z3385,(R Z6923 u31 31),Z3385,Z3385⟩⟩,⟨⟨Z631,(R Z4724 u124 124),Z631,Z631⟩,⟨Z1487,(R Z5714 u106 106),Z1487,Z1487⟩,⟨Z2459,Z6446,Z2459,Z2459⟩,⟨Z3632,Z7092,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z35,Z3873,Z7332,Z35⟩,⟨(R u65 Z854 65),(R (R Z5273 u106 106) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1816 u107 107),Z5984,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u126 Z2813 126),Z6664,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z296,Z4289,(R Z7654 u31 31),Z296⟩,⟨(R Z1072 u117 117),(R (R Z5444 u91 91) u106 106),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R Z1974 u104 104) u110 110),Z6154,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6848 u31 31),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u12 Z452 12),(R Z4562 u106 106),(R Z7809 u104 104),(R u12 Z452 12)⟩,⟨Z1223,(R (R Z5615 u106 106) u124 124),Z1223,Z1223⟩,⟨(R u43 (R u12 Z2252 12) 43),Z6322,(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨Z3458,Z6976,Z3458,Z3458⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4964 u91 91) u124 124),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R Z5750 u124 124),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R u57 Z2512 57),Z6492,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3689,(R (R Z7143 u31 31) u116 116),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4056,(R Z7450 u28 28),(R u65 Z67 65)⟩,⟨(R u84 Z901 84),(R (R Z5323 u91 91) u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1832,Z6018,Z1832,Z1832⟩,⟨(R (R Z2872 u117 117) u127 127),Z6708,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4331 u91 91) u106 106),Z7727,(R u71 Z321 71)⟩,⟨Z1109,(R Z5494 u91 91),Z1109,Z1109⟩,⟨(R u71 Z2021 71),Z6190,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3317,(R (R Z6876 u104 104) u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u43 (R u12 Z500 12) 43),(R Z4634 u117 117),(R Z7845 u104 104),(R u43 (R u12 Z500 12) 43)⟩,⟨(R u121 Z1271 121),(R Z5659 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),(R Z6362 u28 28),(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨Z3531,(R Z7005 u31 31),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5017 u106 106) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1674 1),(R (R Z5783 u106 106) u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2585 u54 54),(R Z6528 u116 116),(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3724,(R Z7192 u28 28),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4196 u91 91),(R Z7507 u104 104),(R u84 Z183 84)⟩,⟨(R Z942 u20 20),Z5366,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1871,Z6052,Z1871,Z1871⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z6746 u116 116),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z338 7),Z4400,(R Z7750 u28 28),(R u7 Z338 7)⟩,⟨(R u7 Z1148 7),(R Z5545 u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2093 57),Z6230,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3339,(R Z6896 u104 104),Z3339,Z3339⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z4684,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R Z1339 u94 94),Z5690,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2401,(R Z6409 u28 28),Z2401,Z2401⟩,⟨Z3574,(R Z7048 u104 104),Z3574,Z3574⟩⟩,⟨⟨(R u12 Z764 12),(R Z5054 u124 124),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨Z1724,(R Z5835 u124 124),Z1724,Z1724⟩,⟨Z2656,(R Z6566 u28 28),Z2656,Z2656⟩,⟨Z3783,(R (R Z7248 u28 28) u31 31),Z3783,Z3783⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3801,(R Z7256 u28 28),(R u1 Z4 1)⟩,⟨(R u12 Z777 12),(R Z5204 u117 117),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1735,(R (R Z5848 u117 117) u124 124),Z1735,Z1735⟩,⟨(R Z2661 u116 116),(R (R Z6582 u31 31) u104 104),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4212,(R Z7520 u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z998 84),(R Z5374 u106 106),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1893,(R Z6062 u28 28),Z1893,Z1893⟩,⟨(R u57 Z2936 57),Z6756,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4416 u124 124),(R Z7755 u28 28),(R u7 Z343 7)⟩,⟨(R u71 Z1167 71),(R Z5562 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2128 121),Z6245,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3355,Z6901,Z3355,Z3355⟩⟩,⟨⟨Z605,Z4698,Z605,Z605⟩,⟨(R (R (R Z1366 u28 28) u31 31) u59 59),(R Z5696 u124 124),(R (R (R Z1366 u28 28) u31 31) u59 59),(R (R (R Z1366 u28 28) u31 31) u59 59)⟩,⟨(R u63 Z2411 63),Z6418,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3593,Z7057,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3837,Z7287,(R u65 Z24 65)⟩,⟨(R u1 Z814 1),Z5260,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1765,Z5962,Z1765,Z1765⟩,⟨(R Z2691 u20 20),(R Z6636 u104 104),(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨Z271,Z4260,(R Z7596 u28 28),Z271⟩,⟨Z1030,Z5405,Z1030,Z1030⟩,⟨Z1937,Z6118,Z1937,Z1937⟩,⟨(R u121 Z2960 121),Z6822,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4514 u106 106),(R (R Z7787 u31 31) u104 104),(R u65 Z424 65)⟩,⟨(R Z1208 u20 20),Z5592,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R (R u43 Z2212 43) u59 59),Z6296,(R (R u43 Z2212 43) u59 59),(R (R u43 Z2212 43) u59 59)⟩,⟨Z3434,(R Z6937 u31 31),Z3434,Z3434⟩⟩,⟨⟨Z644,(R Z4933 u117 117),Z644,Z644⟩,⟨Z1499,Z5732,Z1499,Z1499⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6460 u31 31),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3644,(R Z7108 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3878,(R (R Z7353 u28 28) u31 31),(R u1 Z40 1)⟩,⟨Z881,Z5292,Z881,Z881⟩,⟨Z1821,(R Z5994 u31 31),Z1821,Z1821⟩,⟨Z2825,(R Z6680 u104 104),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z306 7),(R Z4299 u117 117),(R Z7673 u104 104),(R u7 Z306 7)⟩,⟨Z1077,(R (R Z5454 u91 91) u106 106),Z1077,Z1077⟩,⟨(R u7 Z1986 7),Z6166,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6857,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z459,(R Z4571 u106 106),Z7822,Z459⟩,⟨Z1228,(R Z5639 u117 117),Z1228,Z1228⟩,⟨(R u12 Z2257 12),Z6334,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3491,Z6981,Z3491,Z3491⟩⟩,⟨⟨Z680,(R Z4977 u124 124),Z680,Z680⟩,⟨Z1640,(R Z5768 u106 106),Z1640,Z1640⟩,⟨(R u121 Z2535 121),(R Z6500 u31 31),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3696,(R Z7156 u116 116),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z88,(R Z4082 u106 106),(R (R Z7459 u31 31) u116 116),Z88⟩,⟨(R u84 Z906 84),(R Z5338 u124 124),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1837,Z6028,Z1837,Z1837⟩,⟨(R (R Z2877 u117 117) u127 127),Z6724,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4352 u91 91),(R (R (R Z7736 u28 28) u31 31) u104 104),(R u71 Z327 71)⟩,⟨(R Z1123 u94 94),(R (R Z5501 u91 91) u124 124),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2044,Z6202,Z2044,Z2044⟩,⟨Z3322,Z6885,Z3322,Z3322⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R Z4644 u124 124),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1296,(R Z5666 u106 106),Z1296,Z1296⟩,⟨(R (R Z2318 u46 46) u61 61),Z6376,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3547,(R Z7025 u116 116),Z3547,Z3547⟩⟩,⟨⟨(R u71 Z736 71),(R Z5034 u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1694 65),(R Z5819 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2611,(R Z6538 u28 28),Z2611,Z2611⟩,⟨Z3739,Z7203,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3808,Z7265,(R u1 Z10 1)⟩,⟨Z794,(R (R Z5220 u91 91) u124 124),Z794,Z794⟩,⟨Z1741,(R Z5857 u117 117),Z1741,Z1741⟩,⟨Z2665,(R (R Z6594 u31 31) u116 116),Z2665,Z2665⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4221,(R Z7538 u31 31),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1004 84),(R (R Z5378 u106 106) u117 117),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1899,Z6070,Z1899,Z1899⟩,⟨(R (R (R u57 Z2948 57) u59 59) u61 61),Z6761,(R (R (R u57 Z2948 57) u59 59) u61 61),(R (R (R u57 Z2948 57) u59 59) u61 61)⟩⟩,⟨⟨(R u71 Z363 71),Z4446,(R (R Z7764 u28 28) u116 116),(R u71 Z363 71)⟩,⟨(R u71 Z1174 71),(R Z5570 u124 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2151,(R Z6256 u28 28),Z2151,Z2151⟩,⟨Z3373,Z6909,Z3373,Z3373⟩⟩,⟨⟨Z620,(R Z4710 u117 117),Z620,Z620⟩,⟨Z1464,(R (R Z5703 u117 117) u124 124),Z1464,Z1464⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z6430 u104 104),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3613,(R Z7072 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3859,Z7294,(R u65 Z28 65)⟩,⟨(R u1 Z823 1),(R Z5264 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1792,Z5970,Z1792,Z1792⟩,⟨Z2735,(R Z6646 u116 116),Z2735,Z2735⟩⟩,⟨⟨Z289,Z4272,Z7612,Z289⟩,⟨Z1046,(R Z5412 u117 117),Z1046,Z1046⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z6130 u28 28),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z2964 121),(R (R Z6839 u28 28) u31 31),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4543,(R (R Z7796 u31 31) u116 116),(R u65 Z431 65)⟩,⟨(R u84 Z1213 84),(R Z5606 u124 124),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u43 Z2244 43),Z6306,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3443,(R Z6957 u116 116),Z3443,Z3443⟩⟩,⟨⟨Z650,Z4946,Z650,Z650⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z5739 u117 117),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),Z6468,(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨Z3661,(R (R Z7128 u28 28) u31 31),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3882,Z7399,(R u1 Z44 1)⟩,⟨(R Z887 u20 20),(R Z5301 u124 124),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1825,Z6004,Z1825,Z1825⟩,⟨(R u63 Z2830 63),(R Z6688 u104 104),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4306 u124 124),(R (R Z7688 u28 28) u31 31),(R u7 Z314 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5467 u91 91) u106 106),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1993 7),Z6174,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3204 126),(R Z6864 u104 104),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z487 u76 76),(R Z4579 u106 106),(R Z7826 u104 104),(R Z487 u76 76)⟩,⟨(R u57 Z1242 57),Z5644,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u12 Z2261 12),Z6346,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3505,(R (R Z6992 u28 28) u31 31),Z3505,Z3505⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z4999,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z5772 u106 106) u124 124),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u121 Z2548 121),Z6510,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3712,(R (R Z7165 u104 104) u116 116),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4106 u117 117),Z7464,(R u7 (R u1 Z101 1) 7)⟩,⟨Z910,(R Z5353 u106 106),Z910,Z910⟩,⟨Z1853,Z6034,Z1853,Z1853⟩,⟨Z2888,Z6733,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4361 u91 91) u124 124),(R (R Z7740 u28 28) u31 31),(R u71 Z331 71)⟩,⟨(R Z1128 u94 94),Z5513,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2054,Z6212,Z2054,Z2054⟩,⟨Z3326,Z6889,Z3326,Z3326⟩⟩,⟨⟨(R u12 Z551 12),(R Z4666 u124 124),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5670 u106 106) u124 124),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2334,Z6392,Z2334,Z2334⟩,⟨Z3563,Z7039,Z3563,Z3563⟩⟩,⟨⟨(R u71 Z745 71),(R Z5043 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1701 65),Z5825,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2620,(R Z6548 u28 28),Z2620,Z2620⟩,⟨Z3762,(R Z7217 u28 28),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3824,(R Z7270 u116 116),(R u1 Z16 1)⟩,⟨Z804,(R Z5237 u106 106),Z804,Z804⟩,⟨Z1754,(R (R Z5864 u117 117) u124 124),Z1754,Z1754⟩,⟨Z2671,(R Z6600 u31 31),Z2671,Z2671⟩⟩,⟨⟨Z261,(R Z4239 u117 117),(R (R Z7588 u28 28) u31 31),Z261⟩,⟨(R u84 Z1013 84),Z5391,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1920 u117 117),Z6086,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2952 121),Z6782,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4463 u124 124),(R Z7772 u31 31),(R Z386 u104 104)⟩,⟨Z1184,Z5578,Z1184,Z1184⟩,⟨(R Z2161 u46 46),Z6270,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3380,Z6918,Z3380,Z3380⟩⟩,⟨⟨Z626,(R (R Z4716 u117 117) u124 124),Z626,Z626⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5711 u106 106),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6440,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3617,Z7079,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3864,Z7308,(R u65 Z32 65)⟩,⟨(R u65 Z845 65),(R Z5270 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1813 u107 107),Z5978,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6654 u104 104),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z293,Z4283,(R (R Z7643 u28 28) u31 31),Z293⟩,⟨Z1054,(R (R Z5429 u91 91) u124 124),Z1054,Z1054⟩,⟨Z1969,Z6138,Z1969,Z1969⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6844 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u12 Z444 12),(R Z4558 u106 106),(R Z7801 u116 116),(R u12 Z444 12)⟩,⟨(R u84 Z1220 84),(R Z5612 u106 106),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u43 Z2248 43),(R Z6314 u31 31),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3451,(R Z6972 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z654,(R Z4950 u124 124),Z654,Z654⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z5745 u124 124),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),Z6484,(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,⟨Z3675,(R Z7137 u31 31),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3886,(R Z7435 u31 31),(R u65 Z64 65)⟩,⟨(R u84 Z894 84),(R Z5307 u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1829,(R Z6012 u104 104),Z1829,Z1829⟩,⟨Z2848,(R Z6702 u116 116),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z318 71),(R Z4322 u91 91),(R Z7701 u31 31),(R u71 Z318 71)⟩,⟨Z1105,(R Z5488 u91 91),Z1105,Z1105⟩,⟨(R u71 Z2016 71),Z6182,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64),Z6868,(R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z491 u106 106),(R (R Z4584 u106 106) u124 124),(R Z7832 u116 116),(R Z491 u106 106)⟩,⟨(R u57 Z1254 57),(R Z5650 u124 124),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R (R (R Z2291 u76 76) u106 106) u107 107) u124 124),Z6354,(R (R (R (R Z2291 u76 76) u106 106) u107 107) u124 124),(R (R (R (R Z2291 u76 76) u106 106) u107 107) u124 124)⟩,⟨Z3521,(R Z6997 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z705,(R Z5010 u124 124),Z705,Z705⟩,⟨(R u1 Z1663 1),(R (R Z5777 u106 106) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2576,Z6518,Z2576,Z2576⟩,⟨Z3718,Z7176,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4116 u124 124),(R Z7488 u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨Z935,(R Z5361 u124 124),Z935,Z935⟩,⟨(R (R Z1867 u104 104) u116 116),Z6046,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6741,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4384 u106 106),(R Z7745 u28 28),(R u7 Z335 7)⟩,⟨(R u7 Z1139 7),(R Z5538 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 (R u43 Z2086 43) 57),Z6224,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨Z3333,Z6893,Z3333,Z3333⟩⟩,⟨⟨(R u12 Z559 12),(R Z4679 u117 117),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1328,(R Z5685 u124 124),Z1328,Z1328⟩,⟨(R Z2345 u110 110),Z6400,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3569,(R Z7044 u31 31),Z3569,Z3569⟩⟩,⟨⟨(R u71 Z751 71),(R Z5049 u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1712,(R Z5830 u124 124),Z1712,Z1712⟩,⟨Z2651,(R Z6558 u28 28),Z2651,Z2651⟩,⟨Z3778,Z7223,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3829,(R Z7276 u116 116),(R u65 Z20 65)⟩,⟨Z808,Z5247,Z808,Z808⟩,⟨Z1761,(R Z5918 u31 31),Z1761,Z1761⟩,⟨Z2678,Z6614,Z2678,Z2678⟩⟩,⟨⟨Z267,(R Z4247 u124 124),(R (R Z7592 u28 28) u104 104),Z267⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5399 u117 117),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1924,Z6102,Z1924,Z1924⟩,⟨(R u121 Z2956 121),Z6789,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4491,(R Z7778 u31 31),(R u65 Z415 65)⟩,⟨Z1202,(R Z5584 u124 124),Z1202,Z1202⟩,⟨(R u43 Z2198 43),(R Z6286 u116 116),(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3386,Z6925,Z3386,Z3386⟩⟩,⟨⟨Z632,Z4921,Z632,Z632⟩,⟨(R Z1495 u94 94),(R (R Z5715 u106 106) u124 124),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2461,Z6448,Z2461,Z2461⟩,⟨Z3633,(R Z7093 u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3874,Z7335,(R u1 Z36 1)⟩,⟨(R u65 Z856 65),(R Z5274 u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1817 u107 107),Z5986,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u126 Z2815 126),(R Z6666 u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z297,Z4290,(R Z7656 u31 31),Z297⟩,⟨(R Z1073 u117 117),(R Z5447 u91 91),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R (R Z1976 u104 104) u110 110),Z6156,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R (R (R (R Z3069 u91 91) u107 107) u124 124) u127 127),(R (R Z6851 u31 31) u104 104),(R (R (R (R Z3069 u91 91) u107 107) u124 124) u127 127),(R (R (R (R Z3069 u91 91) u107 107) u124 124) u127 127)⟩⟩,⟨⟨(R u12 Z453 12),(R Z4563 u106 106),(R (R Z7810 u104 104) u116 116),(R u12 Z453 12)⟩,⟨Z1224,(R Z5628 u117 117),Z1224,Z1224⟩,⟨Z2253,Z6324,Z2253,Z2253⟩,⟨Z3469,(R Z6977 u104 104),Z3469,Z3469⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4972,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R (R Z1630 u30 30) u31 31) u64 64),(R Z5761 u106 106),(R (R (R Z1630 u30 30) u31 31) u64 64),(R (R (R Z1630 u30 30) u31 31) u64 64)⟩,⟨(R u57 Z2518 57),(R Z6494 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3690,Z7146,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4058,(R (R Z7451 u28 28) u116 116),(R u65 Z68 65)⟩,⟨(R u84 Z902 84),(R (R Z5325 u91 91) u124 124),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1833,Z6020,Z1833,Z1833⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z6710 u116 116),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4332 u91 91) u106 106),(R Z7728 u116 116),(R u71 Z322 71)⟩,⟨Z1112,(R Z5496 u91 91),Z1112,Z1112⟩,⟨(R u71 Z2022 71),Z6192,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3318,Z6878,Z3318,Z3318⟩⟩,⟨⟨(R u43 (R u12 Z503 12) 43),(R Z4636 u117 117),(R (R Z7848 u104 104) u116 116),(R u43 (R u12 Z503 12) 43)⟩,⟨(R u121 Z1279 121),Z5660,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2295,(R Z6364 u28 28),Z2295,Z2295⟩,⟨Z3533,(R (R Z7007 u31 31) u116 116),Z3533,Z3533⟩⟩,⟨⟨(R u7 Z716 7),(R Z5018 u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1677 1),(R (R (R Z5784 u106 106) u117 117) u124 124),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2596,Z6530,Z2596,Z2596⟩,⟨Z3733,Z7195,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4199,Z7508,(R u84 Z186 84)⟩,⟨(R u84 Z947 84),Z5367,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1876,Z6054,Z1876,Z1876⟩,⟨(R (R Z2928 u104 104) u128 128),Z6749,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4408 u117 117),(R Z7751 u28 28),(R u7 Z339 7)⟩,⟨(R u71 Z1158 71),(R (R Z5547 u106 106) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 (R u43 Z2095 43) 57),Z6232,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨Z3341,Z6897,Z3341,Z3341⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R Z4686 u124 124),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨(R Z1340 u94 94),(R Z5691 u124 124),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u43 Z2402 43),(R Z6410 u28 28),(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3575,Z7049,Z3575,Z3575⟩⟩,⟨⟨(R u12 Z770 12),Z5197,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1726,(R Z5839 u117 117),Z1726,Z1726⟩,⟨Z2657,(R Z6568 u28 28),Z2657,Z2657⟩,⟨Z3793,(R Z7251 u28 28),Z3793,Z3793⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3803,(R Z7258 u31 31),(R u1 Z5 1)⟩,⟨Z782,(R Z5206 u124 124),Z782,Z782⟩,⟨Z1736,(R Z5850 u124 124),Z1736,Z1736⟩,⟨(R Z2662 u116 116),(R (R Z6584 u31 31) u104 104),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4214 u106 106),(R (R Z7522 u28 28) u31 31),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z999 84),(R Z5375 u106 106),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1895,(R Z6064 u28 28),Z1895,Z1895⟩,⟨(R u57 Z2945 57),Z6757,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4422,(R (R Z7759 u28 28) u104 104),(R u7 Z344 7)⟩,⟨(R u71 Z1169 71),(R Z5564 u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2131 u106 106) u107 107),Z6248,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3357,Z6903,Z3357,Z3357⟩⟩,⟨⟨Z606,Z4699,Z606,Z606⟩,⟨(R u84 Z1431 84),Z5699,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u63 (R u43 Z2413 43) 63),Z6422,(R u63 (R u43 Z2413 43) 63),(R u63 (R u43 Z2413 43) 63)⟩,⟨Z3594,(R Z7059 u31 31),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3840,(R Z7288 u116 116),(R u65 Z25 65)⟩,⟨(R u1 Z817 1),Z5261,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u43 Z1779 43),Z5964,(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨(R Z2692 u20 20),Z6638,(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨Z284,Z4262,(R Z7597 u31 31),Z284⟩,⟨Z1032,(R Z5406 u124 124),Z1032,Z1032⟩,⟨(R (R Z1945 u46 46) u54 54),Z6120,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2961 121),Z6823,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4526,(R (R (R Z7789 u31 31) u104 104) u116 116),(R u65 Z427 65)⟩,⟨(R u84 Z1209 84),Z5595,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R u43 Z2213 43) u59 59),Z6298,(R (R u43 Z2213 43) u59 59),(R (R u43 Z2213 43) u59 59)⟩,⟨Z3437,Z6947,Z3437,Z3437⟩⟩,⟨⟨Z646,(R Z4935 u124 124),Z646,Z646⟩,⟨Z1581,(R Z5734 u117 117),Z1581,Z1581⟩,⟨(R (R Z2478 u46 46) u64 64),Z6462,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3645,(R Z7109 u31 31),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3879,(R Z7354 u28 28),(R u1 Z41 1)⟩,⟨Z882,(R Z5296 u124 124),Z882,Z882⟩,⟨Z1822,(R Z5996 u31 31),Z1822,Z1822⟩,⟨Z2826,(R (R Z6682 u104 104) u116 116),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z309 7),(R Z4300 u117 117),Z7675,(R u7 Z309 7)⟩,⟨Z1079,(R (R Z5460 u91 91) u117 117),Z1079,Z1079⟩,⟨(R u7 Z1987 7),Z6168,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6858 u104 104),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z460,(R (R Z4574 u106 106) u117 117),(R Z7823 u104 104),Z460⟩,⟨Z1232,Z5640,Z1232,Z1232⟩,⟨(R u12 Z2258 12),Z6340,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3498,Z6986,Z3498,Z3498⟩⟩,⟨⟨Z683,Z4985,Z683,Z683⟩,⟨Z1649,(R Z5769 u106 106),Z1649,Z1649⟩,⟨(R u121 Z2541 121),Z6502,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3707,(R Z7158 u104 104),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4084 u106 106),(R Z7460 u31 31),(R u7 (R u1 Z89 1) 7)⟩,⟨Z907,(R Z5342 u106 106),Z907,Z907⟩,⟨Z1838,Z6029,Z1838,Z1838⟩,⟨Z2878,Z6725,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4356 u91 91) u117 117),(R (R Z7737 u28 28) u31 31),(R u71 Z328 71)⟩,⟨(R Z1124 u94 94),(R (R (R Z5504 u91 91) u117 117) u124 124),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2047,Z6204,Z2047,Z2047⟩,⟨Z3323,Z6886,Z3323,Z3323⟩⟩,⟨⟨(R u12 Z547 12),Z4651,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5667 u106 106),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6380,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3548,Z7026,Z3548,Z3548⟩⟩,⟨⟨(R u71 Z739 71),Z5036,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1695 65),Z5820,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2612 u116 116),(R Z6542 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3756,Z7204,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3809,Z7266,(R u1 Z11 1)⟩,⟨Z798,Z5227,Z798,Z798⟩,⟨Z1744,(R (R Z5858 u117 117) u124 124),Z1744,Z1744⟩,⟨Z2667,(R (R Z6596 u31 31) u116 116),Z2667,Z2667⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4224,Z7561,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1007 84),(R Z5379 u106 106),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1902,Z6074,Z1902,Z1902⟩,⟨(R u121 Z2949 121),(R Z6762 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4450,(R Z7765 u28 28),(R u71 Z365 71)⟩,⟨(R u71 Z1175 71),Z5574,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2157 u46 46),(R Z6260 u31 31),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3375,Z6911,Z3375,Z3375⟩⟩,⟨⟨Z621,(R Z4711 u117 117),Z621,Z621⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z5705 u124 124),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R Z2449 u107 107),(R Z6432 u104 104),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3614,(R Z7073 u31 31),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3860,Z7295,(R u65 Z29 65)⟩,⟨(R u1 Z825 1),Z5265,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1794,Z5972,Z1794,Z1794⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6648 u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z290,(R Z4274 u106 106),Z7622,Z290⟩,⟨Z1049,(R (R Z5413 u117 117) u124 124),Z1049,Z1049⟩,⟨Z1956,(R Z6132 u28 28),Z1956,Z1956⟩,⟨Z2965,(R Z6840 u28 28),Z2965,Z2965⟩⟩,⟨⟨Z436,Z4544,(R Z7798 u104 104),Z436⟩,⟨(R u84 Z1215 84),(R Z5609 u106 106),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u43 Z2245 43),Z6308,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3445,Z6958,Z3445,Z3445⟩⟩,⟨⟨Z651,Z4947,Z651,Z651⟩,⟨(R (R Z1602 u91 91) u127 127),Z5740,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6472,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3663,(R Z7130 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3883,(R Z7413 u28 28),(R u1 Z45 1)⟩,⟨(R Z888 u20 20),(R Z5303 u117 117),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1826,Z6006,Z1826,Z1826⟩,⟨(R u63 Z2836 63),Z6690,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4307 u124 124),(R (R Z7692 u28 28) u104 104),(R u7 Z315 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z5469 u91 91) u106 106) u117 117),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1995 7),Z6176,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z6865,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z4580 u106 106),Z7827,(R (R Z488 u76 76) u106 106)⟩,⟨(R u57 Z1248 57),(R Z5645 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u12 Z2262 12),Z6348,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3506,(R Z6993 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5000 u124 124),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R Z1657 u128 128),(R Z5774 u106 106),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R Z2556 u117 117),Z6512,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3713,Z7167,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4108 u117 117),Z7465,(R u71 (R u65 Z115 65) 71)⟩,⟨Z915,Z5356,Z915,Z915⟩,⟨Z1859,Z6036,Z1859,Z1859⟩,⟨Z2897,Z6737,Z2897,Z2897⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4362 u91 91) u124 124),(R Z7742 u28 28),(R u71 Z332 71)⟩,⟨Z1129,(R Z5519 u124 124),Z1129,Z1129⟩,⟨Z2055,(R Z6214 u104 104),Z2055,Z2055⟩,⟨Z3327,Z6890,Z3327,Z3327⟩⟩,⟨⟨(R u12 Z553 12),(R Z4667 u124 124),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1316,Z5680,Z1316,Z1316⟩,⟨Z2336,(R Z6394 u116 116),Z2336,Z2336⟩,⟨Z3564,Z7041,Z3564,Z3564⟩⟩,⟨⟨(R u71 Z746 71),Z5044,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1703 65),(R Z5826 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2623,(R (R Z6550 u28 28) u104 104),Z2623,Z2623⟩,⟨Z3763,(R Z7218 u31 31),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3825,(R Z7273 u104 104),(R u1 Z17 1)⟩,⟨(R Z805 u76 76),Z5239,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1757,(R Z5866 u124 124),Z1757,Z1757⟩,⟨Z2672,Z6602,Z2672,Z2672⟩⟩,⟨⟨Z263,(R Z4240 u117 117),(R Z7589 u28 28),Z263⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5393 u117 117),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R Z1921 u117 117),(R Z6094 u116 116),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2953 121),(R Z6783 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z387,(R Z4464 u124 124),(R Z7773 u31 31),Z387⟩,⟨Z1191,(R Z5579 u124 124),Z1191,Z1191⟩,⟨(R Z2162 u46 46),Z6272,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3382,Z6919,Z3382,Z3382⟩⟩,⟨⟨Z628,(R Z4722 u124 124),Z628,Z628⟩,⟨Z1484,(R Z5712 u106 106),Z1484,Z1484⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6442 u116 116),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3619,(R Z7080 u116 116),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3866,Z7309,(R u65 Z33 65)⟩,⟨(R u65 Z847 65),(R Z5271 u106 106),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1814,Z5980,Z1814,Z1814⟩,⟨(R u126 Z2809 126),(R Z6656 u104 104),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z294,Z4286,(R Z7648 u28 28),Z294⟩,⟨Z1060,(R (R Z5433 u91 91) u106 106),Z1060,Z1060⟩,⟨(R (R Z1971 u104 104) u110 110),Z6142,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6845 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z447,(R Z4559 u106 106),Z7804,Z447⟩,⟨(R u84 Z1221 84),(R (R Z5613 u106 106) u117 117),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u43 (R u12 Z2249 12) 43),(R Z6316 u31 31),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨Z3455,Z6974,Z3455,Z3455⟩⟩,⟨⟨Z657,(R (R Z4956 u91 91) u106 106),Z657,Z657⟩,⟨Z1606,(R Z5747 u117 117),Z1606,Z1606⟩,⟨Z2507,(R Z6486 u116 116),Z2507,Z2507⟩,⟨Z3677,(R Z7138 u31 31),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3914 u91 91),(R (R Z7444 u28 28) u31 31),(R u65 Z65 65)⟩,⟨Z897,(R (R Z5308 u117 117) u124 124),Z897,Z897⟩,⟨Z1830,Z6014,Z1830,Z1830⟩,⟨Z2857,(R Z6704 u116 116),Z2857,Z2857⟩⟩,⟨⟨(R u71 Z319 71),(R Z4328 u91 91),(R (R Z7703 u31 31) u116 116),(R u71 Z319 71)⟩,⟨Z1106,(R (R Z5490 u91 91) u117 117),Z1106,Z1106⟩,⟨(R u71 Z2018 71),Z6184,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R Z6869 u104 104),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z492 u76 76) u106 106),Z4622,Z7837,(R (R Z492 u76 76) u106 106)⟩,⟨(R u121 Z1268 121),Z5655,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R (R Z2292 u76 76) u106 106) u107 107) u124 124),Z6356,(R (R (R (R Z2292 u76 76) u106 106) u107 107) u124 124),(R (R (R (R Z2292 u76 76) u106 106) u107 107) u124 124)⟩,⟨Z3524,(R Z7000 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z707 7),(R Z5015 u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1666 1),(R Z5780 u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2581 u54 54),Z6524,(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3719,Z7189,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z141,Z4191,(R Z7491 u28 28),Z141⟩,⟨(R Z938 u20 20),(R Z5363 u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1869 u104 104) u116 116),Z6048,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2908,(R Z6743 u104 104),Z2908,Z2908⟩⟩,⟨⟨(R u7 Z336 7),Z4396,(R (R Z7746 u28 28) u116 116),(R u7 Z336 7)⟩,⟨(R u7 Z1141 7),(R Z5540 u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2089 57),(R Z6226 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3335,Z6894,Z3335,Z3335⟩⟩,⟨⟨(R u12 Z561 12),Z4682,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R Z1336 u94 94),Z5688,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2346 u110 110),Z6404,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3570,Z7045,Z3570,Z3570⟩⟩,⟨⟨Z754,(R Z5051 u117 117),Z754,Z754⟩,⟨Z1717,(R Z5832 u117 117),Z1717,Z1717⟩,⟨Z2652,(R Z6560 u28 28),Z2652,Z2652⟩,⟨Z3780,Z7227,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3830,(R Z7278 u104 104),(R u65 Z21 65)⟩,⟨(R Z809 u76 76),Z5250,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1762 u106 106),Z5954,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2680,(R Z6622 u116 116),Z2680,Z2680⟩⟩,⟨⟨Z268,(R Z4248 u124 124),(R Z7593 u28 28),Z268⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5401 u124 124),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1925,Z6104,Z1925,Z1925⟩,⟨(R u121 Z2957 121),(R Z6791 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4494,(R (R Z7780 u31 31) u116 116),(R u65 Z418 65)⟩,⟨(R Z1203 u20 20),(R Z5588 u106 106),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u43 Z2204 43),(R Z6288 u116 116),(R u43 Z2204 43),(R u43 Z2204 43)⟩,⟨Z3388,Z6926,Z3388,Z3388⟩⟩,⟨⟨Z635,Z4926,Z635,Z635⟩,⟨(R Z1496 u94 94),(R Z5728 u117 117),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2463,Z6450,Z2463,Z2463⟩,⟨Z3635,(R Z7097 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3875,Z7336,(R u1 Z37 1)⟩,⟨Z859,(R (R Z5275 u106 106) u124 124),Z859,Z859⟩,⟨Z1818,Z5988,Z1818,Z1818⟩,⟨(R u126 Z2816 126),(R Z6668 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z298,Z4291,(R (R Z7658 u31 31) u116 116),Z298⟩,⟨(R Z1074 u117 117),(R Z5448 u91 91),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1977,Z6158,Z1977,Z1977⟩,⟨(R (R Z3092 u59 59) u64 64),(R Z6852 u31 31),(R (R Z3092 u59 59) u64 64),(R (R Z3092 u59 59) u64 64)⟩⟩,⟨⟨(R u12 Z455 12),(R Z4564 u106 106),Z7812,(R u12 Z455 12)⟩,⟨(R u84 Z1225 84),(R Z5630 u124 124),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2254,Z6328,Z2254,Z2254⟩,⟨Z3472,Z6978,Z3472,Z3472⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4973,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5764 u106 106) u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2522 57),(R Z6496 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3691,(R Z7147 u104 104),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4060,(R Z7453 u31 31),(R u65 Z69 65)⟩,⟨(R u84 Z903 84),Z5333,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1834,(R Z6022 u116 116),Z1834,Z1834⟩,⟨(R Z2874 u117 117),Z6713,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4339 u91 91),Z7729,(R u71 Z324 71)⟩,⟨Z1114,(R (R Z5497 u91 91) u124 124),Z1114,Z1114⟩,⟨(R u71 Z2023 71),(R Z6194 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3319,(R Z6879 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4641 u124 124),(R Z7849 u116 116),(R (R Z540 u76 76) u91 91)⟩,⟨(R u121 Z1280 121),(R Z5661 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2310,(R Z6368 u31 31),Z2310,Z2310⟩,⟨Z3534,Z7010,Z3534,Z3534⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5019 u106 106) u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1678 1),(R (R Z5786 u106 106) u124 124),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2607 u116 116),Z6532,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3735,(R Z7197 u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4200,Z7509,(R Z189 u76 76)⟩,⟨(R u84 Z950 84),Z5368,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1879,Z6056,Z1879,Z1879⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z6751,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z340 7),Z4411,(R (R Z7752 u28 28) u116 116),(R u7 Z340 7)⟩,⟨(R u71 Z1161 71),(R Z5548 u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2100 57),Z6236,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3351,Z6898,Z3351,Z3351⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R Z4687 u124 124),(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨(R (R (R Z1363 u28 28) u31 31) u59 59),Z5693,(R (R (R Z1363 u28 28) u31 31) u59 59),(R (R (R Z1363 u28 28) u31 31) u59 59)⟩,⟨(R u63 Z2404 63),(R Z6412 u28 28),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3579,(R Z7051 u116 116),Z3579,Z3579⟩⟩,⟨⟨(R u12 Z771 12),(R Z5198 u106 106),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1729,Z5840,Z1729,Z1729⟩,⟨Z2658,(R Z6572 u31 31),Z2658,Z2658⟩,⟨Z3795,(R Z7253 u28 28),Z3795,Z3795⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3805,(R Z7261 u31 31),(R u1 Z6 1)⟩,⟨Z787,(R Z5211 u91 91),Z787,Z787⟩,⟨Z1738,Z5854,Z1738,Z1738⟩,⟨(R Z2663 u116 116),(R Z6590 u31 31),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4215 u106 106),(R Z7535 u31 31),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1001 84),(R Z5376 u106 106),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1897,(R Z6066 u31 31),Z1897,Z1897⟩,⟨(R u57 Z2946 57),(R Z6759 u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4426,(R (R (R Z7761 u28 28) u104 104) u116 116),(R u71 Z361 71)⟩,⟨(R u71 Z1171 71),Z5566,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2140,Z6252,Z2140,Z2140⟩,⟨Z3359,Z6905,Z3359,Z3359⟩⟩,⟨⟨Z609,(R Z4702 u124 124),Z609,Z609⟩,⟨(R (R (R Z1443 u76 76) u91 91) u124 124),(R Z5700 u124 124),(R (R (R Z1443 u76 76) u91 91) u124 124),(R (R (R Z1443 u76 76) u91 91) u124 124)⟩,⟨Z2429,Z6424,Z2429,Z2429⟩,⟨Z3595,Z7070,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3854,(R Z7292 u116 116),(R u65 Z26 65)⟩,⟨(R u1 Z819 1),Z5262,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u43 Z1782 43),Z5966,(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨Z2731,Z6642,Z2731,Z2731⟩⟩,⟨⟨Z287,Z4266,(R Z7601 u31 31),Z287⟩,⟨Z1038,Z5409,Z1038,Z1038⟩,⟨(R (R Z1948 u46 46) u54 54),Z6124,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2962 121),(R Z6830 u31 31),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4531,(R (R Z7792 u31 31) u116 116),(R u65 Z428 65)⟩,⟨Z1210,(R Z5596 u124 124),Z1210,Z1210⟩,⟨Z2242,Z6300,Z2242,Z2242⟩,⟨Z3439,Z6953,Z3439,Z3439⟩⟩,⟨⟨Z647,Z4941,Z647,Z647⟩,⟨Z1582,(R Z5736 u124 124),Z1582,Z1582⟩,⟨(R (R Z2480 u46 46) u64 64),Z6464,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3649,Z7112,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3880,(R Z7358 u28 28),(R u1 Z42 1)⟩,⟨Z884,Z5298,Z884,Z884⟩,⟨Z1823,Z5998,Z1823,Z1823⟩,⟨(R u63 Z2827 63),(R (R Z6684 u104 104) u116 116),(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u7 Z310 7),Z4303,(R Z7676 u116 116),(R u7 Z310 7)⟩,⟨Z1082,(R (R Z5462 u91 91) u124 124),Z1082,Z1082⟩,⟨(R u7 Z1990 7),Z6170,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z6859,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z472,(R (R Z4575 u106 106) u117 117),(R Z7824 u104 104),Z472⟩,⟨Z1235,(R Z5641 u124 124),Z1235,Z1235⟩,⟨Z2259,(R Z6342 u116 116),Z2259,Z2259⟩,⟨Z3500,Z6988,Z3500,Z3500⟩⟩,⟨⟨Z689,(R Z4989 u124 124),Z689,Z689⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5770 u106 106) u117 117),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u121 Z2542 121),Z6506,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3708,(R Z7163 u104 104),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4094,Z7461,(R u7 (R u1 Z99 1) 7)⟩,⟨Z908,Z5346,Z908,Z908⟩,⟨Z1846,Z6030,Z1846,Z1846⟩,⟨Z2884,(R Z6726 u104 104),Z2884,Z2884⟩⟩,⟨⟨(R u71 Z329 71),(R Z4359 u91 91),(R (R Z7738 u28 28) u31 31),(R u71 Z329 71)⟩,⟨(R Z1126 u94 94),(R (R Z5506 u91 91) u124 124),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2052,Z6206,Z2052,Z2052⟩,⟨Z3324,Z6887,Z3324,Z3324⟩⟩,⟨⟨(R u12 Z548 12),(R Z4658 u117 117),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5668 u106 106) u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6382 u104 104),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3550,Z7037,Z3550,Z3550⟩⟩,⟨⟨(R u71 Z740 71),(R Z5038 u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1698 65),(R Z5821 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2613,(R Z6544 u28 28),Z2613,Z2613⟩,⟨Z3758,(R Z7206 u31 31),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3821,(R Z7267 u104 104),(R u1 Z13 1)⟩,⟨Z799,(R Z5233 u124 124),Z799,Z799⟩,⟨Z1750,(R Z5860 u124 124),Z1750,Z1750⟩,⟨Z2668,(R Z6597 u31 31),Z2668,Z2668⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4227,(R Z7568 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1008 84),(R (R Z5380 u106 106) u124 124),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1908,Z6076,Z1908,Z1908⟩,⟨(R u121 Z2950 121),Z6767,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4458,(R (R Z7768 u28 28) u116 116),(R u71 Z366 71)⟩,⟨Z1177,(R Z5575 u124 124),Z1177,Z1177⟩,⟨(R Z2159 u46 46),Z6264,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3376,(R Z6912 u104 104),Z3376,Z3376⟩⟩,⟨⟨Z623,(R Z4712 u117 117),Z623,Z623⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z5709 u106 106),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6434,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3615,(R Z7077 u104 104),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3861,Z7296,(R u65 Z30 65)⟩,⟨(R u65 Z840 65),(R Z5266 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1797,Z5974,Z1797,Z1797⟩,⟨(R (R Z2741 u54 54) u61 61),Z6650,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z291,(R Z4275 u106 106),Z7639,Z291⟩,⟨Z1050,(R Z5415 u124 124),Z1050,Z1050⟩,⟨Z1957,(R Z6134 u31 31),Z1957,Z1957⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6841 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z440,(R Z4546 u124 124),Z7799,Z440⟩,⟨Z1217,(R Z5610 u106 106),Z1217,Z1217⟩,⟨(R u43 (R u12 Z2246 12) 43),(R Z6310 u28 28),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨Z3446,(R Z6961 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z652,(R Z4948 u117 117),Z652,Z652⟩,⟨(R Z1603 u127 127),(R Z5741 u124 124),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),(R Z6474 u104 104),(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,⟨Z3666,(R Z7133 u28 28),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3884,(R Z7421 u116 116),(R u65 Z62 65)⟩,⟨(R u84 Z891 84),Z5304,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1827,Z6008,Z1827,Z1827⟩,⟨(R u63 Z2839 63),(R Z6694 u116 116),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4308 u124 124),(R Z7696 u28 28),(R u7 Z316 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R (R Z5471 u91 91) u106 106) u124 124),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1996 7),Z6178,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z6866,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z489 u76 76) u106 106),(R (R Z4582 u106 106) u124 124),(R Z7828 u116 116),(R (R Z489 u76 76) u106 106)⟩,⟨(R u57 Z1250 57),(R Z5647 u117 117),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R (R Z2289 u106 106) u107 107) u124 124),Z6350,(R (R (R Z2289 u106 106) u107 107) u124 124),(R (R (R Z2289 u106 106) u107 107) u124 124)⟩,⟨Z3517,(R Z6995 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5006,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5775 u106 106) u117 117),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2560,(R Z6514 u104 104),Z2560,Z2560⟩,⟨Z3715,(R Z7172 u116 116),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4114 u124 124),(R Z7469 u104 104),(R u71 (R u65 Z125 65) 71)⟩,⟨Z917,Z5357,Z917,Z917⟩,⟨(R (R Z1865 u104 104) u116 116),Z6038,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z6738 u28 28),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4363 u91 91) u124 124),(R (R Z7743 u28 28) u104 104),(R u71 Z333 71)⟩,⟨(R u7 Z1132 7),(R Z5530 u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2056,(R Z6216 u104 104),Z2056,Z2056⟩,⟨Z3328,(R Z6891 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u12 Z555 12),(R Z4668 u124 124),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1317,(R Z5683 u117 117),Z1317,Z1317⟩,⟨(R Z2342 u110 110),(R Z6396 u116 116),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3566,Z7042,Z3566,Z3566⟩⟩,⟨⟨(R u71 Z748 71),(R Z5045 u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1704 65),(R Z5828 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2626,(R (R Z6552 u28 28) u104 104),Z2626,Z2626⟩,⟨Z3775,Z7220,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3826,Z7274,(R u1 Z18 1)⟩,⟨(R Z806 u76 76),(R Z5243 u117 117),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1759 u106 106),(R (R Z5869 u117 117) u124 124),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2674,Z6608,Z2674,Z2674⟩⟩,⟨⟨Z264,Z4243,(R Z7590 u28 28),Z264⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5395 u124 124),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R Z1922 u117 117),(R Z6096 u116 116),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2954 121),Z6786,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4474 u106 106),(R (R Z7774 u31 31) u116 116),(R u1 Z392 1)⟩,⟨Z1197,(R Z5581 u117 117),Z1197,Z1197⟩,⟨(R u43 Z2194 43),(R Z6276 u104 104),(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨Z3384,Z6920,Z3384,Z3384⟩⟩,⟨⟨Z629,(R Z4723 u124 124),Z629,Z629⟩,⟨Z1485,(R (R Z5713 u106 106) u117 117),Z1485,Z1485⟩,⟨Z2454,(R Z6444 u116 116),Z2454,Z2454⟩,⟨Z3620,Z7088,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3868,(R Z7322 u28 28),(R u65 Z34 65)⟩,⟨(R u65 Z849 65),(R Z5272 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1815 u107 107),Z5982,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u126 Z2812 126),Z6661,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z295,Z4287,(R Z7651 u28 28),Z295⟩,⟨Z1070,(R (R Z5441 u91 91) u124 124),Z1070,Z1070⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z6150 u104 104),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6846 u28 28) u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z450,(R Z4561 u106 106),(R Z7808 u104 104),Z450⟩,⟨Z1222,(R Z5614 u106 106),Z1222,Z1222⟩,⟨(R u43 (R u12 Z2251 12) 43),Z6318,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨Z3456,Z6975,Z3456,Z3456⟩⟩,⟨⟨Z663,(R Z4960 u91 91),Z663,Z663⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R Z5748 u117 117) u124 124),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R u57 Z2509 57),(R Z6488 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3679,(R Z7141 u31 31),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3967 u124 124),(R Z7449 u28 28),(R u65 Z66 65)⟩,⟨Z899,(R Z5310 u124 124),Z899,Z899⟩,⟨Z1831,Z6016,Z1831,Z1831⟩,⟨Z2858,Z6706,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4330 u91 91) u106 106),(R Z7723 u104 104),(R u71 Z320 71)⟩,⟨Z1108,(R (R Z5492 u91 91) u124 124),Z1108,Z1108⟩,⟨(R u71 Z2019 71),Z6188,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u63 (R (R (R Z3237 u31 31) u59 59) u61 61) 63),(R Z6874 u104 104),(R u63 (R (R (R Z3237 u31 31) u59 59) u61 61) 63),(R u63 (R (R (R Z3237 u31 31) u59 59) u61 61) 63)⟩⟩,⟨⟨Z493,Z4624,(R (R Z7844 u104 104) u116 116),Z493⟩,⟨(R u121 Z1270 121),Z5656,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2293 u76 76) u107 107) u124 124),Z6358,(R (R (R Z2293 u76 76) u107 107) u124 124),(R (R (R Z2293 u76 76) u107 107) u124 124)⟩,⟨Z3527,(R Z7003 u31 31),Z3527,Z3527⟩⟩,⟨⟨(R u7 Z710 7),(R Z5016 u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1672 1),(R (R Z5781 u106 106) u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2582 u54 54),(R Z6526 u116 116),(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3722,Z7191,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4192,Z7506,(R Z164 u20 20)⟩,⟨(R Z940 u20 20),Z5365,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1870 u104 104) u116 116),Z6050,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),Z6744,(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z337 7),Z4399,(R (R Z7749 u28 28) u104 104),(R u7 Z337 7)⟩,⟨(R u7 Z1145 7),(R Z5544 u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2091 57),(R Z6228 u116 116),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3337,Z6895,Z3337,Z3337⟩⟩,⟨⟨(R u12 Z564 12),Z4683,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R Z1337 u94 94),(R Z5689 u117 117),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2347,Z6408,Z2347,Z2347⟩,⟨Z3572,Z7047,Z3572,Z3572⟩⟩,⟨⟨Z758,(R (R Z5052 u117 117) u124 124),Z758,Z758⟩,⟨Z1723,(R (R Z5833 u117 117) u124 124),Z1723,Z1723⟩,⟨Z2655,(R (R Z6562 u28 28) u116 116),Z2655,Z2655⟩,⟨Z3782,(R Z7228 u28 28),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3833,(R Z7283 u104 104),(R u65 Z22 65)⟩,⟨(R Z810 u76 76),(R Z5256 u124 124),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1763 u106 106),Z5956,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2683,Z6632,Z2683,Z2683⟩⟩,⟨⟨Z269,(R Z4254 u91 91),(R Z7594 u28 28),Z269⟩,⟨Z1023,Z5403,Z1023,Z1023⟩,⟨Z1928,Z6110,Z1928,Z1928⟩,⟨(R u121 Z2958 121),(R Z6808 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4498 u117 117),(R Z7783 u31 31),(R u65 Z421 65)⟩,⟨(R Z1205 u20 20),Z5590,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u43 Z2207 43),Z6292,(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3390,Z6931,Z3390,Z3390⟩⟩,⟨⟨Z637,(R Z4927 u106 106),Z637,Z637⟩,⟨(R Z1497 u94 94),Z5729,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2472,Z6452,Z2472,Z2472⟩,⟨Z3641,(R Z7098 u31 31),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3876,Z7337,(R u1 Z38 1)⟩,⟨Z864,(R Z5288 u117 117),Z864,Z864⟩,⟨Z1819,(R Z5990 u28 28),Z1819,Z1819⟩,⟨(R u126 Z2818 126),Z6672,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z302 7),Z4292,(R Z7659 u31 31),(R u7 Z302 7)⟩,⟨(R Z1075 u117 117),(R Z5451 u91 91),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u7 Z1981 7),(R Z6162 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z3093 u28 28) u59 59) u64 64),(R (R Z6854 u31 31) u116 116),(R (R (R Z3093 u28 28) u59 59) u64 64),(R (R (R Z3093 u28 28) u59 59) u64 64)⟩⟩,⟨⟨(R u12 Z456 12),(R Z4566 u106 106),(R Z7813 u116 116),(R u12 Z456 12)⟩,⟨(R u84 Z1226 84),Z5632,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u12 Z2255 12),(R Z6330 u104 104),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3488,Z6979,Z3488,Z3488⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4975 u117 117),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1637,(R Z5765 u106 106),Z1637,Z1637⟩,⟨(R u57 Z2524 57),(R Z6497 u31 31),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3692,(R Z7150 u116 116),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4064 u91 91),(R (R Z7456 u31 31) u104 104),(R u65 Z70 65)⟩,⟨(R u84 Z904 84),Z5334,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1835,(R Z6024 u116 116),Z1835,Z1835⟩,⟨(R (R Z2875 u117 117) u127 127),Z6719,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4340 u91 91),(R (R Z7733 u28 28) u31 31),(R u71 Z325 71)⟩,⟨Z1118,(R (R Z5499 u91 91) u117 117),Z1118,Z1118⟩,⟨Z2041,(R Z6196 u28 28),Z2041,Z2041⟩,⟨Z3320,(R Z6883 u116 116),Z3320,Z3320⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4642 u124 124),Z7850,(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1282 u91 91),(R Z5664 u106 106),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2313,Z6370,Z2313,Z2313⟩,⟨Z3545,Z7012,Z3545,Z3545⟩⟩,⟨⟨(R u7 Z723 7),Z5029,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1689 65),Z5817,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2608 u116 116),(R (R Z6534 u28 28) u31 31),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3737,Z7198,Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z194,Z4207,(R Z7510 u116 116),Z194⟩,⟨(R Z969 u91 91),(R Z5369 u117 117),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1883,Z6058,Z1883,Z1883⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),Z6753,(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z341 7),Z4412,(R Z7753 u28 28),(R u7 Z341 7)⟩,⟨(R u71 Z1163 71),(R (R Z5549 u106 106) u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2102 57),Z6240,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3352,(R Z6899 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R Z4688 u124 124),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R (R (R Z1364 u28 28) u31 31) u59 59),(R Z5694 u117 117),(R (R (R Z1364 u28 28) u31 31) u59 59),(R (R (R Z1364 u28 28) u31 31) u59 59)⟩,⟨(R u63 (R u43 Z2407 43) 63),(R Z6414 u31 31),(R u63 (R u43 Z2407 43) 63),(R u63 (R u43 Z2407 43) 63)⟩,⟨Z3589,Z7054,Z3589,Z3589⟩⟩,⟨⟨Z774,Z5200,Z774,Z774⟩,⟨Z1730,(R Z5841 u124 124),Z1730,Z1730⟩,⟨Z2659,(R Z6576 u31 31),Z2659,Z2659⟩,⟨Z3799,(R Z7254 u28 28),Z3799,Z3799⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34959 ok34959)
