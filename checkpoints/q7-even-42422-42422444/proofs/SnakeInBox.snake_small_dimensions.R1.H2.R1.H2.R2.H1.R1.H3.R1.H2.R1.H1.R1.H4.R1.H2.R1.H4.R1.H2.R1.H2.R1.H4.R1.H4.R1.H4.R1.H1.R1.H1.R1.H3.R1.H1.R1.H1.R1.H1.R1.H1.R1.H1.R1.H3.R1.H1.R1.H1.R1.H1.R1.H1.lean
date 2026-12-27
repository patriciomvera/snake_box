import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s16088 : Store4 := (node (node (node (node (node (lf 155653) (lf 99517816152213) (lf 16712130791) (lf 1130500273559961622)) (node (lf 1187981) (lf 117111747289221) (lf 3293511) (lf 134703328297002)) (node (lf 4228112411) (lf 14698569875) (lf 116559775957036) (lf 5903588682303826657288)) (node (lf 101166882275492) (lf 1108012517094375590) (lf 9150666049822886068324) (lf 882806691967041556))) (node (node (lf 2483101701) (lf 34638576050203) (lf 901182) (lf 138001997414426)) (node (lf 14161191059) (lf 7047012421) (lf 98967589650476) (lf 1130525564072607792)) (node (lf 106113677910173) (lf 52232909840411) (lf 8265096207105371308084) (lf 747672311913824264)) (node (lf 129754184654988) (lf 15906676941) (lf 1130507969201946632) (lf 101165808025632))) (node (node (lf 145136608681988) (lf 35738289045536) (lf 3211535) (lf 1130534359092019232)) (node (lf 954862087049461892) (lf 13691871426) (lf 136351925076026) (lf 1130514569895690302)) (node (lf 11208532131) (lf 123709958062240) (lf 9150449853951027707962) (lf 972852293282758664)) (node (lf 16040468655) (lf 16108085478) (lf 137998104739852) (lf 972881985465417790))) (node (node (lf 647215) (lf 14161584323) (lf 3162407) (lf 138001058676774)) (node (lf 1286173) (lf 7449731147) (lf 136354475212896) (lf 1103500669249847366)) (node (lf 8412526040113556504708) (lf 1099008066820260036) (lf 131955623329876) (lf 666609717644263436)) (node (lf 16174686381) (lf 2007267) (lf 137998641610772) (lf 7969876249829001691198)))) (node (node (node (lf 548899) (lf 1098977826827436180) (lf 991320) (lf 1130514567211335702)) (node (lf 11879587985) (lf 954875284410613892) (lf 3318163) (lf 138002265882666)) (node (lf 10805829783) (lf 1098995421161226388) (lf 123156845821996) (lf 666607513386516488)) (node (lf 101166882259080) (lf 7584161895) (lf 1130485978969063432) (lf 972859988789903382))) (node (node (lf 4630814725) (lf 16778748082) (lf 3195139) (lf 16845176858)) (node (lf 1220629) (lf 7047012361) (lf 119858310889516) (lf 134703329247300)) (node (lf 123705863938193) (lf 1126021967331868874) (lf 125356405981236) (lf 972878683709308936)) (node (lf 3288719403) (lf 1957999) (lf 1130512367248523272) (lf 7969786164642314584102))) (node (node (lf 9887652997286160605188) (lf 106115691389089) (lf 3326223) (lf 138001058660388)) (node (lf 152834129715218) (lf 1679437) (lf 136353133035596) (lf 1130534361105285182)) (node (lf 15235080355) (lf 15504023779) (lf 119859250413626) (lf 666609712409772044)) (node (lf 1450033) (lf 16040902830) (lf 137998104870924) (lf 999906881764573252))) (node (node (lf 1433759) (lf 15235342531) (lf 3309863) (lf 1103490771497566246)) (node (lf 18143888187405) (lf 16175079629) (lf 8855211860285916020764) (lf 1103512763877933126)) (node (lf 15503581351) (lf 1099008066820014244) (lf 136354072559706) (lf 7010483400919983849484)) (node (lf 16174686353) (lf 2023603) (lf 1103478675661520916) (lf 891817186803892286)))) (node (node (node (lf 1597573) (lf 4161159206) (lf 136905573990584) (lf 137999715434522)) (node (lf 1543675923) (lf 1630279) (lf 3219847) (lf 16845176874)) (node (lf 14966579351) (lf 8120967257) (lf 8412697176895033917484) (lf 720650709317664776)) (node (lf 26941055131685) (lf 8121098345) (lf 1130493675550572552) (lf 101165136936982))) (node (node (lf 13221568645) (lf 516155) (lf 3285391) (lf 1130500274231050272)) (node (lf 117110136283283) (lf 7047159817) (lf 136350985551916) (lf 134704671424600)) (node (lf 1008894837821505680) (lf 15034212570) (lf 9150566944242804670516) (lf 7969849198544423469064)) (node (lf 3154468903) (lf 7584210991) (lf 1130522262853320712) (lf 8781505954281794551846))) (node (node (lf 112711552966797) (lf 106115624272032) (lf 3195163) (lf 1103490771363348516)) (node (lf 1294487) (lf 13758980237) (lf 131955623329876) (lf 1130514570298343492)) (node (lf 12148056227) (lf 15504007331) (lf 8855473085556978401338) (lf 666609713483513868)) (node (lf 11215908654132681342992) (lf 7584153648) (lf 1103490769752735756) (lf 999907981276201030))) (node (node (lf 2214731789) (lf 1613893) (lf 3260715) (lf 1130525563401519142)) (node (lf 10537304204) (lf 16107962572) (lf 8043618171436002656284) (lf 1130534361910591562)) (node (lf 11208532105) (lf 57731273252903) (lf 131956697071716) (lf 7305703363693911605260)) (node (lf 483379) (lf 1859795) (lf 1130514567077117972) (lf 1071961172301643838)))) (node (node (node (lf 106663500726404) (lf 16711622837) (lf 2007277) (lf 16845832218)) (node (lf 3422773267) (lf 15436669122) (lf 125354795368476) (lf 1130511270421233712)) (node (lf 10625612834976808796176) (lf 16644776148) (lf 9150611975841031946284) (lf 74773770223624)) (node (lf 97318390243469) (lf 7382777898) (lf 137997836435464) (lf 108863999754266))) (node (node (lf 11074183301) (lf 105565935485086) (lf 3260681) (lf 1130512368859136032)) (node (lf 117110136283269) (lf 6107553867) (lf 126455917625396) (lf 16845832296)) (node (lf 2617548835) (lf 1843297) (lf 8043645209526441345082) (lf 882780300735184904)) (node (lf 7449468967) (lf 909391) (lf 1103512759717183496) (lf 972881979022753834))) (node (node (lf 918828892453732493) (lf 5033730115) (lf 3211553) (lf 137999715991588)) (node (lf 10404224882845128286226) (lf 15906480269) (lf 1867876) (lf 138001863475268)) (node (lf 15369347237) (lf 57181383442468) (lf 8486511192379956658252) (lf 7231790286609372577804)) (node (lf 11216124835161333661712) (lf 132507124990128) (lf 134699570495500) (lf 999917876880851032))) (node (node (lf 3288604689) (lf 117111747289283) (lf 3260721) (lf 1130534359494672422)) (node (lf 2214846487) (lf 6107603027) (lf 7084387488397454164012) (lf 134706147213416)) (node (lf 12416589989) (lf 131407143297191) (lf 136355548954736) (lf 891794094777647124)) (node (lf 837768498751226002) (lf 2040053) (lf 1130491477466808342) (lf 972886378143219782))))) (node (node (node (node (lf 286725) (lf 101716973625493) (lf 16645021926) (lf 1130507970141470742)) (node (lf 10805715081) (lf 125907840311429) (lf 3342663) (lf 138001863180330)) (node (lf 6375596059) (lf 119311307415701) (lf 8265096202707324796972) (lf 6051162634893771505672)) (node (lf 96768164659336) (lf 1108016365720617126) (lf 9150666050922397696102) (lf 891813891221798932))) (node (node (lf 4630585349) (lf 34088820293674) (lf 770110) (lf 138002265882650)) (node (lf 12013723795) (lf 4765294601) (lf 102266124582956) (lf 138000521297968)) (node (lf 123705863954589) (lf 50033349713947) (lf 9150539922645040398388) (lf 8781397851398063046664)) (node (lf 129753983254668) (lf 15906676909) (lf 1103489669972656136) (lf 7969885240535582031904))) (node (node (lf 9664798852) (lf 4362584112) (lf 3244303) (lf 1130494776941264932)) (node (lf 7822230220957683957892) (lf 14631403723) (lf 1572928) (lf 1130522266477199422)) (node (lf 12013838499) (lf 6913040483) (lf 8043699252721969889338) (lf 8781623031379431981064)) (node (lf 12819226791) (lf 131957436235950) (lf 1130491476795719692) (lf 1071961177267748926))) (node (node (lf 1216014783430770704) (lf 15235326147) (lf 3211559) (lf 1130507971215212582)) (node (lf 18143888236565) (lf 6375989319) (lf 131956697071716) (lf 1130525565549002822)) (node (lf 1368103) (lf 1099008066820260004) (lf 136353669906516) (lf 8781316788803793485836)) (node (lf 132504104607917) (lf 2056439) (lf 1130491477332590612) (lf 8191237178713918963774)))) (node (node (node (lf 1161964990027153412) (lf 1098979476296204436) (lf 136905708437720) (lf 1130525562327777302)) (node (lf 1319057) (lf 1026932878448541828) (lf 3285391) (lf 138003205521450)) (node (lf 12819112095) (lf 1777753) (lf 131952938975276) (lf 5903624711100845686792)) (node (lf 3959791659) (lf 8121032807) (lf 137997836304392) (lf 82470351618070))) (node (node (lf 9463472261) (lf 1564735) (lf 3219847) (lf 138004682096666)) (node (lf 46732801187861) (lf 7047159877) (lf 123156845821996) (lf 134703463465030)) (node (lf 123708011454621) (lf 6510338139) (lf 136351522422836) (lf 999900281473581064)) (node (lf 3288719399) (lf 7584211047) (lf 1103492968507588616) (lf 972878685722574886))) (node (node (lf 9887797112474236461060) (lf 106115691323553) (lf 3162391) (lf 1130507971080994852)) (node (lf 10604437650) (lf 5167939596) (lf 1736788) (lf 1103490773510832196)) (node (lf 1351717) (lf 15369789635) (lf 131953878499386) (lf 5903624713299868942348)) (node (lf 62126769446957) (lf 1974385) (lf 1130500272888872972) (lf 1071964475802632260))) (node (node (lf 11678236816) (lf 14161633475) (lf 3162411) (lf 1130512369261789222)) (node (lf 87971467526284) (lf 15101173905) (lf 98966515908636) (lf 1130534361642156102)) (node (lf 126455515504802) (lf 1892455) (lf 125359358771296) (lf 7305631306099873546252)) (node (lf 1466419) (lf 2056419) (lf 1130507970007253012) (lf 8781541996272953114686)))) (node (node (node (lf 1335443) (lf 4161159190) (lf 2056411) (lf 137999849668634)) (node (lf 1812111379) (lf 6912860231) (lf 94568469331996) (lf 138004682096682)) (node (lf 14966841503) (lf 136904298930389) (lf 8486484153190006341676) (lf 101164196773896)) (node (lf 26941055131661) (lf 7449894987) (lf 1103473177297993736) (lf 855771894291628058))) (node (node (lf 10000375941) (lf 105565935583406) (lf 3318163) (lf 138001058627616)) (node (lf 99516339626117) (lf 1663051) (lf 1474612) (lf 138003206307928)) (node (lf 1008911880453079196) (lf 123160269373598) (lf 9150593965840568942644) (lf 8191210127429340741640)) (node (lf 4228243499) (lf 7584211047) (lf 1130525561388253192) (lf 891809487940616234))) (node (node (lf 774704907479523460) (lf 106115624206496) (lf 3244315) (lf 1130512369127571492)) (node (lf 32437539397651) (lf 112713566560397) (lf 136353669906516) (lf 1103500669115629636)) (node (lf 15369281699) (lf 1876069) (lf 9150666026733141884986) (lf 6493920523659648335884)) (node (lf 11216124826914795126800) (lf 16175194349) (lf 1130512367516958732) (lf 1071965575314260038))) (node (node (lf 3288473613) (lf 5704884293) (lf 3309867) (lf 134701315325990)) (node (lf 87971467526284) (lf 15034056848) (lf 8043645193033766928412) (lf 134704670769240)) (node (lf 12416589991) (lf 56631493189671) (lf 136354743648356) (lf 101164465848332)) (node (lf 12550840499) (lf 1859763) (lf 134700107366420) (lf 7969885260326791331908)))) (node (node (node (lf 1089541) (lf 16711688377) (lf 16779215084) (lf 138001460477978)) (node (lf 5570256915) (lf 1884359) (lf 126454307012636) (lf 1103490772168654896)) (node (lf 10625756950164884652048) (lf 16644833497) (lf 8855473077860397006892) (lf 738665108498317320)) (node (lf 130304007577741) (lf 16175177957) (lf 1130500272620437512) (lf 118759604551706))) (node (node (lf 13221666949) (lf 105015844126878) (lf 3178765) (lf 1130514567882424352)) (node (lf 810733704834072708) (lf 6107521091) (lf 131953475846196) (lf 138004682702958)) (node (lf 2885984291) (lf 15101321433) (lf 8412580091001303466042) (lf 7969885227341442498568)) (node (lf 7449600047) (lf 7449927759) (lf 1130534357481406472) (lf 972878686393663536))) (node (node (lf 918828892453707908) (lf 5033746499) (lf 3244321) (lf 1130534359360454692)) (node (lf 10404368998033204142098) (lf 1062962225558880396) (lf 1884262) (lf 1103512763743715396)) (node (lf 12148056197) (lf 55531914428452) (lf 9150611993433217990732) (lf 7305577262904345001996)) (node (lf 132503030849709) (lf 6577340466) (lf 137998105378828) (lf 118759604682840))) (node (node (lf 9731940489) (lf 125907840311491) (lf 3309873) (lf 138000520839210)) (node (lf 4228128799) (lf 14698586323) (lf 8043618180232095678508) (lf 138004682096744)) (node (lf 11879620745) (lf 1108016365720846534) (lf 8855473103149164445786) (lf 81370839990292)) (node (lf 3557179428) (lf 2007269) (lf 1130493676490096662) (lf 3557179428))))) (node (node (node (node (lf 286739) (lf 1098979476296319140) (lf 2039929) (lf 1130511268676403222)) (node (lf 11879456905) (lf 125908377182341) (lf 3195211) (lf 134703462531114)) (node (lf 4228112407) (lf 1098997070630109380) (lf 8412670155297269645356) (lf 630578717441228808)) (node (lf 101166211170440) (lf 9076870067985174806694) (lf 1103458883646619656) (lf 101165002719252))) (node (node (lf 1409392645) (lf 137451705688242) (lf 3162371) (lf 138003608223770)) (node (lf 14161207443) (lf 7047159879) (lf 116559775957036) (lf 1130534360165761072)) (node (lf 123708011454623) (lf 137453853434066) (lf 119858847760436) (lf 792708304429465608)) (node (lf 1062946280693858444) (lf 15906480301) (lf 1130511267736879112) (lf 891802890870800420))) (node (node (lf 1155085) (lf 4362584096) (lf 3260687) (lf 137999715483684)) (node (lf 954862087519248516) (lf 119860459299010) (lf 1671244) (lf 1130525565012131902)) (node (lf 15235063971) (lf 827491) (lf 8265096210403906191418) (lf 1071931485487693832)) (node (lf 16040452263) (lf 16108085422) (lf 1130493675819008012) (lf 909834889216999492))) (node (node (lf 1302673) (lf 13624729795) (lf 3227943) (lf 1103489671985922086)) (node (lf 18143888236557) (lf 7449731143) (lf 131956831289446) (lf 134703462809670)) (node (lf 1324114368627269666) (lf 1099004218327990436) (lf 9150611997831264501844) (lf 855760899175301132)) (node (lf 12953460881) (lf 2023651) (lf 1103472078591655956) (lf 7969885257028256448574)))) (node (node (node (lf 1204357) (lf 4228276247) (lf 136905708437688) (lf 1130534358420930582)) (node (lf 1450129) (lf 1026937276495052932) (lf 3252619) (lf 138003608223786)) (node (lf 14966595743) (lf 6510288981) (lf 136350985551916) (lf 828743704423596040)) (node (lf 10994520702001000833058) (lf 7584161893) (lf 1130491476527284232) (lf 7969786155846221561878))) (node (node (lf 10000343173) (lf 4362592315) (lf 3227907) (lf 1130494776672829472)) (node (lf 99516339626131) (lf 5973254153) (lf 126455380754476) (lf 138001998348358)) (node (lf 123708011454609) (lf 6376087631) (lf 8265123228703135580212) (lf 101164197412872)) (node (lf 4228259887) (lf 925807) (lf 1130514566271811592) (lf 7305766428382346068006))) (node (node (lf 9887797121270329483268) (lf 106115288670369) (lf 3227927) (lf 1103489671851704356)) (node (lf 10604437650) (lf 13758980293) (lf 125358553464916) (lf 1130512371275055172)) (node (lf 55528894341157) (lf 15369789603) (lf 8486484160886587736122) (lf 6051198665889813790732)) (node (lf 62125695672337) (lf 62129856913457) (lf 138001058463756) (lf 909835988728627270))) (node (node (lf 1187857) (lf 15235375299) (lf 3195179) (lf 1130514568285077542)) (node (lf 10738704532) (lf 16174915729) (lf 7084387479601361141788) (lf 1130525565817438282)) (node (lf 11879637157) (lf 61029942616135) (lf 136354475212896) (lf 7305649320498383061004)) (node (lf 434227) (lf 2056403) (lf 1103489670777962516) (lf 972881980096708670)))) (node (node (node (lf 1597587) (lf 12953526453) (lf 2056379) (lf 16844668954)) (node (lf 5570207763) (lf 1468229558850871362) (lf 105563585773596) (lf 138001058758704)) (node (lf 999903581619609750) (lf 15034163412) (lf 8486511174787770613804) (lf 891787497707880456)) (node (lf 24741897609229) (lf 7449698347) (lf 1130494775062216712) (lf 891800691847462938))) (node (node (lf 11074117765) (lf 105565935583390) (lf 3178761) (lf 1130507970812559392)) (node (lf 117108525670533) (lf 5302231115) (lf 123157382692916) (lf 138003608961118)) (node (lf 1008911880453079184) (lf 15034212510) (lf 7527136375461634375738) (lf 7305793433487435923464)) (node (lf 7449468971) (lf 62129856897103) (lf 134699302060040) (lf 118759604551722))) (node (node (lf 918820095555379332) (lf 106115221553312) (lf 3277083) (lf 1130514568150859812)) (node (lf 50029725442067) (lf 15906480325) (lf 1785946) (lf 1130525565414785092)) (node (lf 125906229436579) (lf 57731139018789) (lf 9150539935839179931724) (lf 828743704692031500)) (node (lf 91882494649641645491191824) (lf 16175194289) (lf 1130514566540247052) (lf 972888582535184458))) (node (node (lf 2214731785) (lf 6778626117) (lf 3178801) (lf 137999850209318)) (node (lf 1302559) (lf 16107798672) (lf 125354795368476) (lf 138003608305758)) (node (lf 11879637129) (lf 61029808136231) (lf 131956831289446) (lf 7969885229540465754124)) (node (lf 12148170915) (lf 1728691) (lf 137998642249748) (lf 891820485338775620)))) (node (node (node (lf 872488965) (lf 136352328261812) (lf 7449862207) (lf 134703328296986)) (node (lf 10134659219) (lf 15436669122) (lf 131951865233436) (lf 1130512369932877872)) (node (lf 87046201075363972919820304) (lf 136354476007636) (lf 9150666019036560490540) (lf 6493992579054663139336)) (node (lf 96768634421388) (lf 16175177933) (lf 134702523547656) (lf 972886377069330458))) (node (node (lf 13221798021) (lf 1581121) (lf 3260685) (lf 1130525562998865952)) (node (lf 954848892909928580) (lf 12175256455500821782594) (lf 136351522422836) (lf 1130511271360757822)) (node (lf 2886000675) (lf 15101321377) (lf 8486367067296275890234) (lf 891787499989942280)) (node (lf 11879702695) (lf 7449927727) (lf 1130484879725854732) (lf 7969849220534656024624))) (node (node (lf 647185) (lf 13356277955) (lf 3277089) (lf 137999849701414)) (node (lf 10404369013426501156891) (lf 5302214727) (lf 1966192) (lf 1130534361507938372)) (node (lf 15369412773) (lf 125909316706469) (lf 123159530176596) (lf 7453151215494289850380)) (node (lf 16174686383) (lf 2023669) (lf 1130534357749841932) (lf 1071975470918910040))) (node (node (lf 10805715085) (lf 125908377182403) (lf 3350935) (lf 16845832234)) (node (lf 6375612447) (lf 14295916739) (lf 8043645201829859950636) (lf 5460866824533992112136)) (node (lf 12416491657) (lf 1108016365720846502) (lf 8855473108646722584676) (lf 7010483405318030360596)) (node (lf 3557179412) (lf 2007253) (lf 1130494776001740822) (lf 3557179412))))) (node (node (node (node (lf 548883) (lf 1098979476296319124) (lf 991336) (lf 1130512368188047382)) (node (lf 1187977) (lf 1026937276964839618) (lf 3277151) (lf 138001997414442)) (node (lf 6375858207) (lf 1098997070630109332) (lf 119858310889516) (lf 6493884492663606050824)) (node (lf 101166882275464) (lf 7047274597) (lf 1130480481410842632) (lf 972858890352525332))) (node (node (lf 2483134469) (lf 16778772667) (lf 3187075) (lf 16442523674)) (node (lf 945853788350218387) (lf 5973270537) (lf 1409068) (lf 138001461477438)) (node (lf 106113677893777) (lf 137453652033738) (lf 123157382692916) (lf 909828288926007304)) (node (lf 1433647) (lf 1080994217999302828) (lf 1103490769484300296) (lf 7305703376888051138596))) (node (node (lf 42334217805837) (lf 106115691389105) (lf 3293455) (lf 1130500274499485732)) (node (lf 1237015) (lf 14631395522) (lf 126457528238156) (lf 138001460822078)) (node (lf 12013854883) (lf 843875) (lf 8412670162993851039802) (lf 5534689831825006821388)) (node (lf 16040583343) (lf 131957436235950) (lf 1130494775330652172) (lf 972885284000301124))) (node (node (lf 1433745) (lf 14161600707) (lf 3260711) (lf 1130511269750145062)) (node (lf 15944730714125) (lf 7449862223) (lf 94568469331996) (lf 138001997692998)) (node (lf 15503515811) (lf 9003074083391570215076) (lf 125358956118106) (lf 891789696731136012)) (node (lf 16174817457) (lf 2023635) (lf 1130494775867523092) (lf 8191246185913173721150)))) (node (node (node (lf 1335429) (lf 4228177943) (lf 1121531563521802424) (lf 137999446966298)) (node (lf 1204243) (lf 1026937276964839556) (lf 3187075) (lf 16442523690)) (node (lf 12819095703) (lf 8120901717) (lf 8265123224305089069100) (lf 675614712641273864)) (node (lf 1417261) (lf 8121032805) (lf 1103472077786349576) (lf 972878684648833046))) (node (node (lf 11074084997) (lf 532543) (lf 3252619) (lf 137999447048224)) (node (lf 117108525670547) (lf 7046995977) (lf 131952938975276) (lf 138002266783818)) (node (lf 864779649745649808) (lf 12913153249393756454942) (lf 8486484157588052852788) (lf 1071957875511640072)) (node (lf 7449485359) (lf 7584211023) (lf 1103500665089097736) (lf 855775195645329446))) (node (node (lf 95118293082253) (lf 106115624272048) (lf 3277079) (lf 1130511269615927332)) (node (lf 1237138) (lf 15906480331) (lf 126458065109076) (lf 1103492972534120516)) (node (lf 10773348923200854310916) (lf 15504007363) (lf 8855419042361449857082) (lf 6124985642184786214924)) (node (lf 62126769446929) (lf 7584202800) (lf 1130507969470382092) (lf 972886383511928902))) (node (node (lf 1140957193) (lf 8338874188302428700867) (lf 3244331) (lf 1130522264866586662)) (node (lf 10738704524) (lf 16175079569) (lf 7527109337371195686940) (lf 138002266128458)) (node (lf 12416508069) (lf 61029942616103) (lf 126459138850916) (lf 891789696731267084)) (node (lf 3959857203) (lf 2056371) (lf 1130512368053829652) (lf 8781623061066245931070)))) (node (node (node (lf 1597603) (lf 136902151184565) (lf 2056429) (lf 138000520839194)) (node (lf 1812127763) (lf 1630402) (lf 1277980) (lf 1130507971886301232)) (node (lf 1318945) (lf 136354476007636) (lf 8486529189186280128556) (lf 972852292208508936)) (node (lf 26941055082509) (lf 7382777930) (lf 134699301552136) (lf 107764488110106))) (node (node (lf 13221601413) (lf 864796144299262110) (lf 3227913) (lf 1130511269347491872)) (node (lf 117110136348821) (lf 6107537483) (lf 125356405981236) (lf 16443179112)) (node (lf 1008911880453062800) (lf 14967062686) (lf 105565599039546) (lf 7969876220142187741192)) (node (lf 4228243495) (lf 909415) (lf 137997836943368) (lf 12348882986))) (node (node (lf 918828891648401540) (lf 1597507) (lf 3178785) (lf 134701181108260)) (node (lf 50031738724379) (lf 13758931085) (lf 1835104) (lf 134703328591940)) (node (lf 12148121765) (lf 57181383442500) (lf 136353133035596) (lf 7010429357724455305228)) (node (lf 11216124835161333678096) (lf 16175177905) (lf 1130525561656688652) (lf 111063023288394))) (node (node (lf 3288473609) (lf 6778691653) (lf 3244337) (lf 1103512761730449446)) (node (lf 2214846491) (lf 16107962512) (lf 8486511165991677591580) (lf 1130534363252768862)) (node (lf 12416508041) (lf 135805726941351) (lf 136354877866086) (lf 855765297221812244)) (node (lf 12148170899) (lf 9224480056518695862450) (lf 1130534358286712852) (lf 972885278631592004)))) (node (node (node (lf 1409359877) (lf 1531963) (lf 901214) (lf 138001863180314)) (node (lf 12013707411) (lf 5973270597) (lf 136349911810076) (lf 1130514568956166192)) (node (lf 10625756967207516225552) (lf 1794139) (lf 7084387492795500675124) (lf 7305658325498614562824)) (node (lf 129754184655012) (lf 16175177901) (lf 138001058430984) (lf 118754235842586))) (node (node (lf 1122313) (lf 35738356162593) (lf 3162383) (lf 137999447556128)) (node (lf 954862087519248530) (lf 119860459299010) (lf 105565599039546) (lf 1130512370872401982)) (node (lf 3422871587) (lf 15101272225) (lf 8855301948771138011194) (lf 8781541966586139164680)) (node (lf 12819243183) (lf 132507192058031) (lf 1130485979237498892) (lf 909831590682116158))) (node (node (lf 647199) (lf 13624713411) (lf 3195173) (lf 1130500274633703462)) (node (lf 10404369013426501148690) (lf 6375989323) (lf 2031736) (lf 1130514570432561222)) (node (lf 15369281669) (lf 130307497435301) (lf 125358553464916) (lf 8191020978444014092300)) (node (lf 12953460909) (lf 2056437) (lf 1130485979774369812) (lf 130854232637544))) (node (node (lf 11879456909) (lf 125908377247941) (lf 3227975) (lf 138001460477994)) (node (lf 2080595991) (lf 14295916691) (lf 8412580083304722071596) (lf 630578716367486984)) (node (lf 12416589961) (lf 1071983720075411622) (lf 9150621013826612281444) (lf 7305631310497920057364)) (node (lf 29140413874196) (lf 2007221) (lf 137998775959574) (lf 29140413874196))))))
set_option maxRecDepth 524288 in
private def p16088 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xcfc09a42d18826201c16182d10ba5109e03c80770b1904be0698395110a220443d80d305c221440d78887025e18bc07c8063088610bc23284270b3205f4348864506de04e40b2442781f2018c221842f08ca10fc21384350082000c348836f02c904be069885110aa0b844408885110e21340d7810b107a0924033812f01c2104c41f861500c61104215845101b60c8419b868c910f01b403b80730b3221ac2e4488581a62154441c3950bfd220606983950cf917160c885c490ff00b4400487d81fe184a43dc0d304b221e61ca865c90ef1054425481d903a074a43ac8530b8d21ce1ba836f0dcd21c6403862090df0204436c03500a521ae015804290d304ac12a4859882a2162433c66d0b5a215c03b880490cb0eb4235486381ee0394031804b087e123c21d48618056014a42fc04310bb00ac01680f090b70b8417286de904718f441186b490af04f40b24855821e0342429c4131065214642888530b3601d442a863090a7034c429885100da1a54015867b082e05f40cf885700ad21660c5855090af0b441ca869e84b7096c14a485181a6214412c865f0372215c07a8063088610bc23286a306de059409e867a90af096432f80d30cf604f40dc88590c2e21440dc8465085e110c0318103104a1a8242ac41510aa08ca429c0d310a2096432f81b90b9619ec42b885b10a6018c209861702060cdc350485b827a06e4221842f08ca21660b2836f0d45215e20a82330b9601c4318885584921a52429c0f50216018c038863090a3104c17082e50d3e201c34e482588260cda12cc4150386096428dc0f5047511ae1db851a84b3034c412825903861054235884b821608ea235c415109606d40e1841502de05dc119823b047a044c23588511086170c2e2864f0b0d214631886470c9e166a421c19300e6210a235c41305c20b9c172846b109f201c37148258386034c20a88250475213604b861488671884403862283ab0754031425984b205bc20a84330216212e12a82328867070c41741d5888e0754219847a908706bc40f42598386105412c823a907f185407f85fe8c9f008403a84318082018c218843484b3034c0e18259104a042c08980f5082a104c1f583e3046605ac11e837b100e193a412c10b022603d433d868d0c5e06bc173807900c610fc2138475035e1054119823d03ae0f343484259802e003c20b81c3033e034c20a84130466204411d823d00a603d4089810f02160384163864f04b120861ca86088c9f0e54235425984b217fa273c64f0b220a8c329446b836a1a7c32a863b0dda064403c82e7103d0966317867b0c2a1a343448079035e025c1738321108500a609d82d705a21b74378802904b2002a199c36b0529068e20a883e81a7034c352841509ce08ca069c0d30666105c0e4819e81a7034c07a81a306661a4c0cc86a50352044c37b88150216190403c8063087e109c23a818f03a2109620a8293847a08ca069c41501a6070c11d40d383460ccc0cc86a5104216ec03b86930cf204f414980e10c5600d440880550352063c20a8233047a074423a842705ae0b44212846b0dba1bc40c6802304b2034c0054293904a0a4c41085ba8527068c1998693105e070c33c813d03321a940d48415046608f4149482182fa1aea0d1c5dd0666211c41d864100e2105c34981a31096044c08786f70c1a18ac40a8821106a018c0d8816d0cf1212e1998847037e10542738236909312442284847882e0682422c45109221102421c0db08a210ac420c44100c520ee0858415037e092c11b433386661aea41ac09710690cce20a8333107a20ec352883f848e08ca41ec4150216092411b483b8d260ccc3208079104206a44178113021e1bdc306862b102a20e604b883780c620d62218831885e1134064433386661a4c20a8067034e070c0df86790d4a04f40c881930cb6177401a805301c208cc11e82490c820a4c0be85ba852701e4410811908ae116c213842f087e118421b806302ca01041b5829300461bac3fe86dc86670ccc2098506904f0b2415e44e7848e1aea199c829047a139c413841310621bdc4178067034e06fc19986a4906320a411e84e7104e105411d88150826069c0df86a50c56207c190807310621bc2419c2d1058520c616182d10bb90cce199833d0c8120be20a823a905b10cc23444e788260194089810b0dee18ac320832110321bc416184e705a203ba415c46900c610cc2234829882a08ca413c821104b190435d8823882a0924119482181ee18aa40fc1d1103b018c40dc4750863123c21f4333882601e40e8847508f2109c218843f08ba018c40a86f706660ce408e862b1033038407180e50bee177440bc03300a5205620982e305be204e37588070de1204620a806500ce08ea11ac3eb07c60df2119c23500d208ca0a4c1c70791051e0a3814907ed10361fc821b0819203e1fc840c8287050c00c440b87f2102a113c415044d20361f583e10835202e1f283e10626102a108c22f0421202600680150511201e13282c6900b074c114c461091e11d20a2c4150451050e0a1814507ed200e10180ba9003020c0214137863e0cf43ff4133826e0194099441187f210423ffc5ad064216ca15fc25f057d1ff612e8298867b043419e83328ff7021c02142bf859a0afa1e8c2fd05fe00621d8c3af0762018a0e5c1cb07a1) (q (ReplayFast.packedGroup 6 0x11dc246846510ae18ba1d4c3a9025d090600f83b50482113e08681130c690906034801f076a10ac11e8091105210f42f5844f02ca11a4244848109ca1b0416f824089cb104c40382c70d7e095c1718294889f01a41b583c90d92112e1b786c6848303d4223806300ee090221ec1b10cfd10ae36288770c790ed61078090841b063c0c64091803e01a431688770cc608bc048865c8407104c20a82310a71024600f862d00d221dc3318613082a088429b8069003e18b443b86630366024433c83c507960434338846b0242080c32f824d0cc1080e07a806500ee07540c781930322171c43686428123007c316810d0ce201a443b841d0cc5007e36182030122007c0d18660803f080c3618091085601d407a806907d60f8c09783c90cea0e0421e8041055e0ac400d801d003e199c33785c70bce0b5c12e83030511024603a809108b6123421b844d008203d400080c88123083403a80f502320384048844b089e123c245843508ea111423380410036000c00e802309ca03d40328069035607440eb806302ca063c1e583b500a60f142ee44e580ca172c4628698812303d403a811901c2147c20a8233022e083412a84e50c22032404780910bc200e4401451f841a01d445e8435086e123c246844b08ee139430b81ab111e0742272c0f5012e0322106c11300ea03d40d186190d6a025c1068649117a10f621a848f08960322106c61900ea03d42e6867d023220d40d8845d00c6122c16f82e3087a21543574203822e031c08a86c300ea105441886130cc6083446085c7117e038407185e70bc61974110820309ca12fa101c6130cc6197411085e70cc2105c20a8253033e080c0fe851e918f19ac23b48bf8c2601d407a88be9183184c03a80f501ca22fe42882210cb9139607a8069113e197432181b3044204ec42880e30bce178c0c781e3031a0f142368679092213944204851812e116406c483180ea03d4107861b012e2144070883102312146107811a8d87105411e8233117e083c460811a8bd704f433f411b822e031c08a841302361af415686c306760cc208dc61b012e01d407a80650192112c247843b08ae17ac08d833905e60b2416b88510b9d17ae03280e301ca17ac2e78033118b0b5c02a48c1882a08cc107861b012e01d407a80e11182046c418c83108b5230608b84150466031c08a841311811166209845109221164461c11b11830ce419848bf847a1054119822f0cc522f601080409177214c34448b9836606a434b48b780d20b7417086e30dee22d61bc83c891670e54376446b882611aa458c1bb0d2522be20b83cb07b20de4343869d0c721afc0d9807709cf08fc0eb403f807e104c32a8807058e097c273433380d2104c3608807058e1afc00b8257066605aa322c64f0c891aee32d816f0d7522b61738814915718ec40386389153226430648a788260b7c1718609100e181a452c697041e1802239c447031a122423948758c5608843494483813a21d223ec47d090521161108063108a0362451c67b04421a5a2e6c0e101ca227c2e6481190220462450c22101b1227e03f819910d92276151861e9137182c20e860c91330f541e24897888e018a44ac6c9079a1b1a449c16f0d4d22461178242911f064430a488d8256094a445c1d707960f02444c6a702de05cc32581910d2d221e16886c0910b1b0417086c89103071c43dc1bf025d219e16b8056907b18541ca86228fff0be41ed41c98ffe162a0b1c1630391205e1c083c883b306a40d5865c8393072409781c7082a20a4425825482c7072420a8163025e071c41e882f01ea044c1e483c50796205c0bb8379084e08cc11e81d908ee123421b842710f606a440e88670dc616cc43ec2a90de921ee2cc88738d220aa4343486785c60b7c2d488670dbd205e20983eb07c619743168671070206a403c8807103a0b7c336446b85c60b7c23545e380ca205a2dec5e310e616f407185c090e703a407285e08bc7178c30780e70b85146e03c85c282c721cc28d883f038e20f4417816300ca01cc03c886b0b8521ce28d883f038e20f42138163838e06ac0b183eb07c620bc08983c9078a0f2c1c0829110e6207442c82df0d1921d608780ca90e7071c0d583c9078a0dac1e5880510ad146e41f81c7082a146a41fc1c9025d07be0f781fa8b8b20fc2e285c890cf0b44432c01d008121662098689100e1a1a42ac41305860b441648851803a012a426c48d08c920fe0cb81930c89204622d866b891a10da32cc3950cd9139620982e105ca11ae33688070cd510ae04b8612825f10ac12c812f0cda034c42888550826201c33582e50bfa1054119823d10fa19744218874885721540698851082a104c2158233102211ac40382c70022097c27286070c0a0a8c021858889cb104c403823d0cfa1ab430c82e501fe210c42985cc88d710ac09786ae885704bc0698851035e096420b83eb07c610ac0be83d906fa11ac37783cd06de1a2442c886688d7104c4038873075a1392215c12f10a20964069841707d60f8c1ec837d085619641e6836f033e191442c886488570fac1ef841706c6060c41f842b033e11ac1e6869103222192235c46b0322065c34385c90d220dd403d802b0afa015c1aa82d30d0510ae20b842b033e219241fc413100e1bbc21583cd08d6211c217c07b10d510ae0c88688826b) (ReplayFast.packedGroup 6 0x1b7a227c2e310f9012e0348333003e0f241bc804b089d10d6199801f00d20f241bc804b086a113e31f82a90c7110d6199801f00d20f241bc810b0bcd024617080908667007c12c8425009603d42098333086a18ac32088750212043430686f7012e205403184410922114406f83210de2201c16386eb04be112e15186dc886b007c0258259084a0ccc22783950826107421a810d0c76201c163863904be112a21ac4130a3d0246209809105ce10d2227c62f021a10de20e868c886b0b9408685e0875f201c3764333889e1b2433f86c5072a03d421e80630886123423f83328097007c034804b078a096421a83af047e22521d7c04b003e01a41e28259022e094c21a8437084a03d42098417082a13a41d7862b0d2621d423585390342207c15c88530de10ebe07a83ae89d303d436483af875e207a21bc069078a007c1d6869303221aea21ac117003e01a402583c504b2094c20a8435086e14fc0c582310cfd10de11f88890cfd10d600f806900960f1412c8425022e094c07a8417086e08fc21a861b008a039407781a109d110de20a81d50a7e0ee443a86c8886b08fc364843505c20b94443443581ea2072025c41700960f62090c85b0dd60b74378404b8242007c07a806907920de427c818f0bd606a40c9804b02261bd42eb85fd10a610d4376848f116e10fc031404b89f217ac0c9818f003e01a41e48379079603d421b85fd0dce012c2ed82dd10a61bba21bc4f90bd6064c0d4801f00d20f241e5811701ea10d421b848f091a10fc23b8063115e139c16e85cf0ccf214c36045fd80ca0abc02082a90d9a006c43385d28bd7007c03483c906f221ca27cc417003e01a41e4837902420f2c07a84f90342214c2f5868d0d0e1a2408982dd084a20722f5c417003e13e40d0885300d20f241bc8121079603d40d48667022617ac2fe823f0c42188c16e81d48ccf007c03483c906f203d437186ed05ba20722fec1a9082e007c27c81a110a601a41e483790796045c07a8413082a094c2f5823f0442075429c82b90dde0aa436f44f9822e10540b182530bd608fc11884f88bd7007c03483c906f2179e36382a90d7d11ae11f822109f1048600f80690826048417382df05c620541e483790dbe1b9c15fc2bf055e1b32090c3cb082e0f6400f80f50242109403183b1087e123c23a84e71125109645c81ad0cfd0ec6031881d087e123c23a84e70cfe06443254121803e01a41e4837901ea20a411e8873035217ac031404b8d2206a4031843f091e11d427381d7084a1b1a00fc0f500d2048400f810f0212012c1e283cb0762179c31686630ce211ac03a8063087e123c23a85fd09ce197a2fec0691132012a2f3c04b003e042409085e70bfa18f403a80c70d4208fc114813d0d19198630a8605827a0ea2219c41305be0b8c21945fd876201a402583c906d60f1400f810901ea104c2fe86050c6e0ea416f82e3115518de03b83d50c61181609e862e8bfb179c1d8806900960f241b583c501ea104c1f583e300ea0e0414888070bfa000c09e885905be10c22fec3cb0752059416f8461091e0f5423a84e70d3d17e6031823f0bd7206c0eb45e7876201a402583c906d6007c084810f024203d431a85eb0d8a01d41d4843d88260b7c17186c1100e1afa1d8c01f021e0ec40db843c8763007c087866303661972025c01f021e012c0ddc3b1037206ec33143b18cf206dc364404b8762007c084810f0242012c33c86410d921bdc349862b01ea20540318441092211b422880650826088409e818d031e206406c80dd00020c8437882c30592218c2e6c8530bb9012e090804b0b99178642786ec8b9b1a3420983950a3f1bb427ec807058e1b8c12f82a30da91206190869e8097104c025883d100e0b1c310842b84be2272025c04b003e043c20e867e8567104c15982c704be1a0c151885880970b9c1d880f500c6110c2468465087e123c21d801f0212043c209842b100e0b0c16382c904be214c240804b09ca174c07288548097199c2e3802301ca012a272c37510ad120631c844b854618da215c41d076b0e5436043b1803e042403a806f0c82170c429862f04830e5431d401f803e09042ff43a990560592120c01f0242182c45385fd048203d403481b1075218341e483c506d605942348489088e018c03b83d50c010ea600f88210826201c163860704be0a8c3024121803e04440898603045e007c08885fd0482044c30181b700d2104c090816506d60f2430683750c0e201c4418608848304f42ff4121803e044408986030bfa04342fc8075036e03d4034846908c21224247844708ea048445281d707960ec41e2860c8243044400f810d0bf201d42fe81130c0606dc07a84690912111c0318069077222a2048c41305c20b94455401f8122083c00f40c780d2226200fc3a90c36007c31a80910bd6031c034844f085609043538121076a1b2422588a500ee08a2225c069078a0f2420983eb07c610541c088070d820c8429c81e109fa062c33f43b58bd606e4225816508d2122424084e5049b1b041ca867e824317ac07a8065024209344528077035608a436482e7103e063c33f88430322173c436864a845306ac03483c9078a0dac1e581650452075a1d4c069003e0904048887710520ea40d8862e875301a431982470c6201dc1d4864107920f141b583cb03ae))) (q (ReplayFast.packedGroup 6 0x8341df86ef05521b7c3fe82af0da1083609e83c106d60cb41d4411b8642040c00f8415041a0f141e483cb07aa0dac08d86c10d121a7c11b8077035208f40eb847708f612342448465088e215c031866d05c622d436f420d8642007c1e2811b003e0f141ea820d00d509061548690841b1a7c344822b082e105404580810c76094c2ea81a10347064c235411b8826046a090c23b0d89046e02582c281af08ec36040d58322058a025c2ed00d500a61b583a8803f01a400f807700de00a430b85c110a62264227402980520434085801f00de104c20a804b01ae0afc06a81158d92173c42983b481af012c014810d0216007c037810f0236035c08a411b8b9a107408cc8530bad045609d86f081af007c0378029021a035c0258321072a1bda087c6c50b9e0c8433340d78d1a172419088ba809700a4085801f00ee01a42098415078a012c1ea88a30a91035611085488097007c03b8069078a00a4086806f007f0f542e586a110a61202014c01f00ea01bc2e188530c7618bc01483950c8100a600f807500d218dc1e2401f803e01a420984e90052188440388b5089d00a6274804b003e03d4034803f00520424085810d041a18fc03184410922114406a88b50826035440382bf018e208404b80df04420ed2063c60d018e1b2206ac6070d0e1afc063c0970442037a014c03f09d2007c07a80690826068c0898111041a031c01480d5100e035c0878451092211040318241110a088442883b90c81043e06d80dd012e088430140d780d2007c2748113041a03d408780d700c500a606381a30222044c01f84e9003e03d4209841501c2045408c811b100e090444280970442037c1dc84530c8217f424680e5056a10b42ee854300521aea08dc63902420394168411981c204540638069003e13a40d18113041a044401f804b01ea0194209806308821244228846d066604644038821012e037c110811b0c69046635f8221023104560638069003e13a40d18113041a043c08a41a3803e10d4063806909d2083406981b50096068c33e4435818e007c02584e90c7e00fc07a8063086a068c069844d0cfa104c40383950d5d113627486ac886b1104248846d08a203d4209843501ba0afc11084498d7e1124364443581ea019420982bf066610d435f8449900e0ed221ac41304420464403822c8667190436488190442063c06f800503190afe33f80c98d1a107434940918892018a01fc4e90096007c209803f021604342fd85eb018e024440380c9045b0e5409dc41d0dd9032637b83210bf902460b986ac807f13a400f80f500d2104c01f811302220324106813b045a035440388b5110a088412088510121090630682e10c110356088811309d203d431c845901a908b634388b5021d083610681b3036a1afc45a86c8841b19fc34388b5066504ee064803f0222044c274801f01ea01a420980630882124422880d5100e22d406b813b01b2025c410860c827700fc06480d7087e123c22b811301ea104c11088c30c69035e21f848f08ae044c33f822d0c5d035630386870d7e025c45040c98192031c06a80918122190206ac4e9021e018406a80d701c2012c07180e5041a0b8416885f10baa1b7c44f85e30caa063c010813b031a11bc246842d0016095c14b420d857217f2087c85905c21a4a064c03f0226043c0648333057d032601f8113021e035c07084e9009603d420980630882110c248848d08da113408a8119100e032412086408193035406b80e10222012c07a80e301ca03242ef85bf113e13e208cc0e10c72038c07285ef0ba6227c2f1820d0ca5045607a8063087e123c22b804b0cfe18bc3498435113e1912087c0e109d2012c00f80f500d222d431c86870d7e03940d985d3113e193c329403f89d2012c00f80f5082a17ac31f810f022a1a0c06981b500c610fc2478457007e19bc08c863c8cdf007c27485eb021e045434180d3036a012c31f80f508260c84337880710721822337c4e901ea20e4303403f89d217ac08781150d06034c209803f0cde1b8a01fc0d701c2007c02584e90c7e03d42f5810f022a1a0c06981b500c6110c246844d08821244236841306421a64403863b01c603942f885d5113e00fc2f1469981aa03d406486068d07012c00f8115034613a403488b50d5918fe0348413113222b437188b7075d043e27485eb021e104c063863f0dc619d637b866f900e22ca31fc5fb064210742fec413102517ee20986bf0d8a201c19086c08bd72164190868c857f19fc0da86c885270b1c12f82be82330a4c08c45e18bc2037c04b889a8bc321d429fc221086d00fe0c7818d0276196c1ca803e885710ac163451f85920b0a27cc5ff0b7e17ec2f1820d82760832274c01f00960aa40b986b888ff1074378444f907a18aa116c61501ea08b221ac62f0c2a03d42e480e5083a1a34116c1110bfe21441168118866706cc45842bf85461a0a063c0c70095096e0d186b48097007c025867b00d2104c12d869d100e1a7c45a82bb872a1a92003c221000e0aec06f425b80960aa4351404b803e03d4034841306660f241e2836b06f20f2c21a81ad0096042408682bf00c6110c246847f089e0aa412d86ef052a095c163444f835a03d403184410922114431086e30d0e181c110809701be2074190819305a21b7a15fc413089e1b8c37382df057e) (q (ReplayFast.packedGroup 6 0x45404c8005000e01d420980c90522201c026841d072a076c19e863a809b104c00f800500da10540268099044201dc03581dd079e153a064c4150826013404c8221000e0fac1f183850a9a0edc33c82b50dd5026633f800500ea096c064800788ae001403b801f00da01ac0e2865f01a22292002c007000a04bc1068004803b08fc29c4005800a007c209801d087a026200ec01d0442105402684130a91031e0c984fa812f08bc1014029847e080a00ec005003a216416f80d70d1900761598118800b001c002812f041a001606380050206025c003842500c610fc247843b082600a406983950d82214c00e85ce818f19fc014c0050206025c003842500c611042488451009a007c209822f0406094c19e80d10bc100160818097000e00a42128063088212442368451018e00140db85e6800b0714026801f0442037c002818d032601ac04085db036e0aa42e940c7836e21ca014c103012e104c01481bb00c611042218491091a1144236846501ba0484224804d0376040c11080df000a06340c982d1018e196433c40c78206013411080df011e007c42b83b7018d048606e802902421afc09ac2350535048606e80290d26035c20e81da81bb040c01481bb00c6110c2468465088212442368451012e0a4409a80dd0442198c27280d281bb0f8c1f58385009a104c20a80df01ba1534002809301c20edc0c685f70242063c0c9803b0bba08b60408052826b19fc01481030376018c21f848f08ea025c11683e307d60a441c2804d026a0eb4126413585521bea014c103000e090409a88b9057a1afc331813d00521ff435e82af0d8d0af60318441092211b42288097009a088406f80dd000a03840c6818f0326064416481d780c610fc2478475005208bc44541358cfe040c1208097003e06b4031843f091e11d442c865d057a0f2c0eb84e70d2208f431782b1011604d434542bd80c611042488485009a0f141e0806700520bd400488268207040407b84350205090612080071172025c026806308821244228846d057a198c11080df01ba0014070818d031e064c0c882c98b8e21bc32142bd88861234232843f091e11d442b836b06e20f041e581d7045e1b1a04bc007012e04bc1068097800e1a5c08080970cf508b61e5822f03ad025e00388b900c611042488451009a007c45180df011e025c116424d88260edc2bd42378d2e1074352422d819a1802003c2d3000d076e20986e30cea1a32081c10102061b1204dc01f037e105411b8247107618ca003c007003e06fc4174099866e1b12003c007011a013400f841308ae034c04c86bf100e093204cc0d30cc6104c1f583e3082a0a441ba83850a9a01ac1d6857b0cfe076c0c58512800f007c2098007066e104c22b88ad0dee0b9417083af0895001e06b8457000e19c420e8678800f040422b81bb00c6104c04c8291100e001c1168436800f04040318441092212142368451009a1a4c2fe808d044204f400382bd01ba0634164804701c2063c02c85dc8133013420983eb07c610541c2844b089a110424884510202013420984150d26088406f854d013602641b983da88af070444c444d86ea14fc2a640c7819a031a044c0890261112e371841d0dd508360e3820c886b104c19e8634885b104c19e43b588260b1a162c415075a1542149c413067a18c212dc413067a18ba0dac3eb07c606d20dbc1c5116906d60e08816809b035c026411b8d0e046616e8688821f06b40db865e81af104c00f8336809b104c08d804d01ae201c371825b02320a4c362810f01ee208a087c6f7021e06d4172813d06ea0ea2149c11902020a4a08cc06f02310a4e37b81b50826201c37182e500c610fc247843b05261a84429801d0bad0a4e169801f0ce2083c068860a84b701343464259837a01aa06bc04d01ae1bb2087c67104b6096206bc11b009a1bdc1ca868c809b046c00f80d7009a0b1414983b500de043c0e1833304b10ed6026811b01ae0b1414980d3036a22b4081841300c610fc247843b076a096434b801d021d0ed616282d3803e06f4199429382060ed40de8293076a06f416943b5876a007c1dcc06d00d50ed61da82d3883a22b40d98063087e123c21d86a50826173400ec1930a3e0072162c11b01ae0b141698413058e097c43d85fb05461af2169c413058e097c403841d02410b1606b801f058a0ccc14942c5809a046c162841301ae201c1da82d3115a040c06981b500c6110c246846509ca04bc33142d3825e1afa162c11b01ae01340818221083a0b1403785cc858b19e409e81b30826201c456806308821244236818d076a1a94090819304be177416982c4876b007c199c08d00d50ad61b886fa81a7034c364429390a60ad2090c44b0dd5013606b8413052617aa00ec01d0099035e19080d702420c8408d847e81af046c19086f1003e105420e80d682432204360411b8826046c27e811b0dda04840d381c1038a071c35086710d8a1a3403b813d02020ccc37182b907520dac3fe86d5055e1bd2199c2dd07520dc437a412182361bb400f8415078a0f5435086f50d1a04840d4807707920dac15486e3116a19c409e82b9075104860808120841b007c417411b82360c840818413041a0afe40382c3059a0afc36682af0dcd0afe15482a30db10ad603b806f0b9508360e281c1034e1a2434f866d00ee) (ReplayFast.packedGroup 6 0xa60028136804f0004002859902ee19f200ec01d0002001400fc5a102ee1a9a00ec00704a6007434f863b0d1208fc04c401d800e094c0008417082a007400f802702e2067c06483950c82196c0c8846a804f040404d867b0d2618bc170807902e21a441e683b0803f00040038253003a040404d8417038a06dc1e283cb003e00a4110803f02e2025c0cf82b90092009c026863100e6170a026c07900e2172a024c0870826015c1748330804f018c21f848f0876013431886470b9603940138195009101362e2881c807f104c20b8415005a00ac42e80310b7a0b6c27882b709dd00a633d862f023601e42fc401f838a0f141e580870202094c04d8107008a01ac04b8321007e18f445b823f00f207540c7885f10c100760028413082a16642cd858d01960884026823f036e14e42d482b70a6a16dc16b82a10b49001e0008005000e115c00081750099001e0ba85ac8003104c014833d0052000400f861b0c4a001c20e862a800f186c06d86190c26185c3128433000e00142c58083021e0f7c1f5841702fa034c308862906c6187c1aa801d01ba01cc06b40dd911e207200ec617082e0f2c00e81cf039a067c27f40db8c2e1894219861b000e00142c58083021e08f4127817d0c22036c06bc86b0b8100a60008623003e186c087861704a6183c06b844f0c36037415c802881bb037403c80fb0bf1035e00f80010c36184c08786170c1e01e407d86250866018c21f848f08ea139c1e5801d0c560f34314401d87820dac3304001803e0004360801d085a1b1419086a7000a16841ef83eb082e05f406986bd06ce192c34b8413082e19fc0cf81910a220d5436340d380621fea00ec001003e1b0431a801d110a034c34b807901ee198c0d586c701ae0dbc19183a9072604fc1ed40d781a61a5c1f583e3082e0f641be86c7079a093200ec6a70d2e18d403c8663035600142d0801d02fa192c09c80d70796209403483c906d60594230848f08ea074c0c8867e81af104c06b40dd88260f2c06bc3c500d20cda00ec63501ee1b1416f80050b421a5c03c81ab00c6110c24684650cfe00740be83b0803b06ac1e583c106d6215a000c413003a0cf400f801d0002035c06e841d0ce1037606b83eb07c6105c1ec837d083a1bd41b782310589036e0cb8073103d035e33c820f0c1a042406840c7832213ea00ec001018e0074336847f0dda044408c401d818e000400e81110205031e00f813501ad02661108098809b00142dd83950b31000600f8001009a19b406381090231031e344813d0d3e18ec11f80790451013600080650242042408680c710d60132063c01f01ba031c06d41218002019400e8111024221ac0028595041e1622090c01f04a6000403483c9003a044404b836b021e040420b8415034203741108121027618b40d185c68277215c09e846908ca1224246844708de063415c81930a36018a090c8a50cbd032e20b81a1000a1664090859a8003007c0878101000219b4344813d0442035c09d8005019616b209dc6890d3e104c20b8415034217540c9807309f6063423684910882018c196833d0dd9035e34482210d3e094c31d823f0133105429b4001803e104c09a833d0116000406d80c710d60262065c02b100102660458413067a007c08780050b2a01340e4813d0132025c1108101000a0f7c1f584170196004c006808f01be11542458471031a063c0c880570b220b5c10a836102c1031e110801f021e04042098417082a068406380d7032601cc27d8321057219c4031813d08e5031e0028413082a0724063858681b708840458413067a001420b84150b361a84190809902fa067c32384fb032a21ac2e540018116104c19e810f020200142cc867b0d1a0b7c190809910d600142cc8413067a1a3404585c900e6018c21f8441088a123c248848b08761144243800102620ce4197400180e6038406d817d00021714024413588260cdc00e4121800a10542c681a30b0d007600f8253003a10bc083c417082a068407781070442048409a83210c7a068c2eb41358826105429c84fb047e064c2e141218826105431885cb0d42039419084f0820f104c33d85c90c5e1a34072823f064213ca00ec005082610542cc859b0b1a0724110801c81af105c0d08413082a172c2eb832109f617140be8099849e025a00fc01f08ae113a00fc457026a007c0028098803f035c00f866d023206d437881110275007e0da801f0207040c0838878820719e4107860c803f035c0da81090222040c0bf8251003e025a081c0050b7610742d940d7800a034422b81030132035c3368119841e182206bc0d7072a083c33c40998132168208ac22f09d9041e10780d68207034433f80dd8cba083c2ff409982fe1a9a026c0050b2a162410785a0803f0c8435a4005800a220420a801f04760016002861b009a104c15f404d8132013206bc8830c19032634f82bb0cf5026600280c9013206dc31040998132043c002801f0826184c19b80050c2a04f430b8077000e189421981d6819300141548628813722e4212867a81330014209809b10e2026204dc005082610ac04cc457009b00142274007820e1892002c01f000a01b4003804d025e01be0e3806a809b001c00280750135001e002807700ea001c0268293046e1a82026c01f000a01340368258809b0264002806f000e)))) (q (q (ReplayFast.packedGroup 6 0x7ac1fa81fe8a2705140f9852488e30d3c238416786a2059a284c2790235107e0a8815b003107ee28481fb06b614320fdc41f064605140f583f503f60d6c1a285130ffe14c2292c35b0a551426214835b0ae5107e2b1835b883e0d6c214856a883f0d6c284835b064610cc293435b8852107c23d835b0acd107e20f850788f60d6c2198506883f1544191847b0a4a0d6c20f84770a5d1546261847b087a153e19584d48a9b019417b447b88f6144e0c6851306690e661a2839883f705340fd4549870e0d6209ac15d0269150e1bf880f007a0d24144825d02de0e0229fc3e9101d059e0b3838080fb0e6c09b405781da03c403e80568a67057c09b45238a7e14cc18685228a7f0c44187852089c3138418684d28a7314e418683110ac514e62ae830f0ad9147e14b80e6885310a428f45258656149229bc2b709890b1e16382da87630fec1d8453582de203a28fc2f109170e6c245451b852e0e02289c113044d0d6e195835b084510a61fd83a1085114461a4813489ff09fc27ec3a102750b0612f82c0877f0efc07381bd07b107fe0a681fe89f7010c0c444ef873a10a21adc22b044d07fe0ff84ef06b50c9617d8121064a097c01d828a89f30d340a981b489e70e6c1cb44f181b6039a277c2710152046a136c39b04d913361cd84cc89db0e7411b44e9868a0f6a273c03d0519107e1db841e89cb0f741f0837a899b09b416344b783ce093a219c14d064d09ae1358432872f09b41604347868e0edc1cb449183c205640cf448f815e0062244c3fd085109b61368488891b022c17b448b882a06ca244c25f0275121e209841a890b09dc1b14481871a0d5a0d9c3fb0835040608081b288a3021c0e9438388a20e0a0e7c079039d11fe04581c88417044c10542d3842a0b4a106c081041911ee1fa814488ef1004206410783e6041a23ac7d70fbe0e543db407b871a0e241c8857e805701ec015447385f60632238c351003111be0a0816a87b707b41ed41b986ea06e2236c27f05e511ae231816488d303e403c883688cb0abc365402981f200a2005c13d001511861f381a0851f09fc147811a88bf0e6c2124421845e108222ec2a505561cd222cc2a9054e1e1a1c1c3830fe60ac43fa4383855a0e0a22ac4510dc20ab4365445185460aa415387f6889f06c442b444d8e7a0a7c39c444b873e106a224c73b0e6e0a843a040d581aa026a223c3fb007d0e0e15787f886ff0d240da40e787060f941bf40e381c61e54073876a81c703a40718766886f04e421b4445888a1c2c37e80e50e111116222870101ce1c42222c0e901c61bfa221c39b027511060f18254887f0e8c20d443d845e108a21dc349070110de0d583a8837306e40b2443580ce0f22219c26d07ed10b613682c0885712dc24c80ab099910a620a841a86af09dc1a28356806703bc076803300ad10961a4813a883b0e1c1a18356881f1f2c39782a30fa50f7e0ab819c87af055c08843cf8476093a1e6c401101d0ec61cd841a83fb07b40fe43af825603ba1b9c2fb027d0da61b983690efa039c3b4437386e61e4a1c9c17b04a90e161ff841a86e71ddc074876486d3038c072875686cf00dc02b4365876e1082111c18b044500963b980250f0900be017804286c70d141ad42cb808e0b2a0cdc19b00ff01fc02b426384c609521acc34306b10d860ef8254867b086c20840c582ae043a05fc0c5001a02fa147c3f102750a1e1438011051d0cbe1f5841a865b020402b432988160f940da432783da07ea192c2fb03410c8e0f9814486130bec08d430780a203c2182c1e707b10b4e0ae8110842707b4117821284c30fc40da813b007a098414442d182560942164c1e704a904a61a6834b0031048e094812300d5068e05b81a2858b057408742bf83be093a15ec2ef00d50aee01b8054805700ac02a42b983820f541e142b5874a0b6a159c06707890a4e1ee841a84d30ff420d426784d2099c1fb41b383662112148c1db051108360cd820c84cb0f5c20d4221873a106a06cc22102020362131c1bf02260cca037c11300dd096e05e80c5013e043a126c015052d090612e8296846f0fe420d423583560dbc1e6880502c908a60e383c6844b004c0b0420d85b2015a105c1c704710826406813a840f0204433420584ba0a32101c0330459076e131826107ed075e04582f283a700b402141cf835a139a0e4c10b00dd001600281c8839b122c22e400b8922002a0ddc49108bd002e214800a805301d401441b7910220ba0dac3fb06c5068e1ff820883430ff4183418d88260c9209fc413064d04ee1fd8360826f0fec1b4413587f60d92090c3fd0609046e1fe830882330ffc103411187fe082a087c3ff040904361fc840e820f1054112410388260ca206ec4010815036e132829681af00c440040cf800a16ca065c0050b61032600285ac818f00142d2409d800a166a04dc0050b3102660028590812f00142c64073800a161a031c0050b15013600285a0809300142db403f8742106a014c8110081009e04e80ce803f0b6420d401d81160bd2003c0050b3d00060028001000e162c0bb8618800f0004002801f003a00042098417000e009c014817702e2067c357833d0442104c20a86950d6a0c8427d81910c9100a60138221000e00740008005005200fc0b7859e807f00142cd8413082e10542c8819f018d) (q (ReplayFast.packedGroup 6 0x53e15984ef0df9019603281d10e9e06ac3b082b30dfa034c021802f08d6004400d874d02720a640b28463037614b40a7429986d60dc414c875a8a4f0aa43ad447986d60a6a06bc2af08f101de03c80770e96035c37e41d183a20ace3b082af0eb20aa4120875a847f0b94170875b01b61d720e8c44f0df906b6293875280eb1bf43ab823f035a01d4159874d03a214b60c887508a4f05cc3aa447984821d6206bc0d7089f05dc3aa40d78ec2020c3a780d708f21d6c400802f0ea2004400d874d08d604f4227447981ae1d641508760889f0a741b5844f08c606ec3aa814f02fe11e2292c2af053a09743ac45238e9e148610787568a3f147c04386fc8a3f0de4283c75b05521d820d8c1b10ea113ee3a984ef82fe1d52274c0db0eb50b0616682c089c305f43aa442d841e1d1a066c0cd0e8d0ace0b78754823b0b943b1806f085a0bb415940f581ea034207dc23f01f60472252c22f046214ea198c22f0661128623781888927129424980ab0941133637c86e506ea19ca25ac4b506de0dc437444b58cee0db43344403806e100a247c1e70311122e10c83cc863b0dc439f40e381c60c72233c46709161c0c0c887068917064c0ca871c89070d2420083810a6a0dfa23cc1910ea511ae3a683550eb1119e382871b032e1c9222dc083005d114e1fc83fd06311126095834085770ab436b408181020b5c15d443988320f62211c3f907fa14e2201c3fb07fa08121d4c215096d06d60ac83a303690dde13f812083a3074445e436787fa121a1aec50304be0002091c3a302450d361d08136866308c429e432b8626102a18ec75b0efe03943bc4301838e0f1208ec11d039a11e2129c0130175045e13e83a680e301c408b804501de125a038c25300e2090407280e90601094e03880d301ca03a438441d1918e0742038c30300e2034c0728253047a0ce4241832b01f2047c22d866b0482219418e871486571e2438782b10f150c063bc82a90ef5094e08b83fd01a60394031830104a50c7618e82a7054a1c6218ec71705521e7a180c41b05aa0a4215ac21708210a46132808d05e907e603282f4801b00340fc400b8362002a0fcc0150515076e00b801503f2076a144c0090751002e005846a850b08640ae82838a7e043a10ec083026107be018804283bb0e7c0f183d88303014415a4041873614ca001c46708720104001816482e307840ab8188824705641bf410187fa0c6435840e18656108a06cc037007603aa060c0690789028e1fd839b0146057414240a381820ba40608283073613e4051827f04da04ec1f8848f0235028e18e80c105220e6c051845f02760d2c14e8539043a1f1c3ed82a10f9d02961c18448814703041488283073613e4051834906ba0874052806703ba13ea052c21d02d6048c0f481808147028c060839b09f20a0c13d801906020b3409f40a3873606d40a5828903de0a241cd84f9036a0304141829104f60064047831d01c2028c1b58331043a08cc3cd87b50fb21f0406c8453109a113c3d5816d02e213343dd87290faa01dc08040a3873613e40608283052209ec00c831d07f6028c060828905220c741cd84f9043a08cc3c787c1041e1eac0b584cd038a13a2051c0a501460d320f7c52309c207bc283434d843a100c35983f682030b7c080432f87ce0fa4053428387360a0c299429187360fec182880d083604ec16b82cd01de11fc000428981820fec27740c187360fec0608159050b0cbc0da426d869609f409d415382560b22060c39b02a6030422f827d04c213e420f815308be0304181826100ad054e0a9839b07f612d420d826d076909861cd82850a65054e060839b02a6117c1bf827d02da0f5428f4209907600020a9c15302f605e400383b082a707740f481e701820e6c09b81b5050a0d340b58123843a010c0c240c1873608240a9839b0246081c1ec848b09e6202413083fb0182034c0af8233043a00040c38189028207141ae81f907920ddc1fb415f825603ca091c1e906ce07740a988090182048c075415382a6057c0a585390a49057e1fd839b02be06d41f583f307ca0a44018821d0311057e1798127010203ba0a9c80909160fec290815f02a605ec0b68179051207e4003825d03b6100c1ea80e68a43079c0ee839b07f60dfc0da83eb07e60f941a6829102d600c4290452588120c9c2954521843a0612060c03b0181144e03382f281ab0b0c000409b813a026c0394099813a000406a80988a1f01941794163886a0f6204dc1630326026a15bc2b70ad1143612f80188a0f0c4418785448a070ed4000450180ca0cda23dc22f08f513a63ee87b5072a1f52265c31109ad02b6056801883ef07d40fb8018840f00dc10344b588360f640a4800088f708c42a04429816e044220fc3d1003202bc0d0430d8a9e135a050c30d0995027e04f80a107ed107602780ee86c70c3c265435b861e140216cc2d901dd08e6033806504710d160c3802f03010be61c38582856f0adc2ab42eb825607fe10a82c883f7107c08741f384ee10720f5c2eb00d5053621484d903fe05141fa81eb03f60c2c090827103e6053425541f3828a07fc0f984b483f710240fd41eb83d607fc23d84330a06143c17c84e883d70d140ff814503e607ac290847b0ffe14b20a6c14d06c507fe283814503e612ca0fdc35b0a1a144c0fd8345028a) (ReplayFast.packedGroup 6 0x9e4058805f80be07ea0f1c27f05e1062e1d08268820f085c208810708ee0f0423b82170536203c1f4810f0232056c181826d10020e4a083c477050a06ec2ba85710a160edc1cc8365031608ac083854a82d70fcc1a78351026b05ac08c402b80560c2c15a813c8057085401581f30632093409a81e304c70e342b941e38ac60d5c2b9402b83e60c6410a802b064614740f1855283e7098c0f9426d875a103a131c21708ee0a141e0826304da0e341c4856e84db1f7c24083ab0add098e1e0855f071a0eb43ef425b8a8e062c28241f38ac211dc142857503e615c212cc165091a0952126c0a10499087e10f81108253024c00540b580be0462057c0b5015e04a2055c0ab09a109361e087dc80bf0fd402f40ff882a03fa0d4c34b035108fe17e8508826b08541a4815d026a0b4c10fc03b04b500ae0ef821502ae087c0c4802b07bd05a625b81e702d1017e0fa816b00be07da11ac21507ea0bfc118c2fd03f508b60918406843f0e9410f4229842a03d201ac03500ff066403f421f82ae067e0ef819e83f3079c0c4818708de070c12740ad83f2056c0a880ac83f3043c08880b303ed02b605681f70231048e1c58391024607e42ba411d84fe04720fcc21f080a028c0fc421f843e053c0fc421f8246087c174840907160aac24d84c7059612b210fc1f907360e2c10f812304c213e41e8822908120aac18884f70a2a0b2c2ac4229843e101418d8376829f0e7c0a7421f82460e2c204830f099d048e091839109b9082e13e81f502d5048e105812303f1082e10581f908be09c41a484ff080a028c25384c50596125a105c36308110246048804282d308ec0338169068906a613d84fc806b00d401c80f2823b0e840d4834d015e04720eec1df10d1047613683fb02760fc41f583e5023901760ee847f00b905ae05c816a823b047408d41f9871e13620f1c18b0f6905ae0588018825b04b403a40e1846203820a6c305073a075a07ac12b01ea1122006c00d02d503fe07f814c8307034c0c141d1865a03ba0e7c12b01d9073609580b701d9072e1928372838f042c16c81f8838b0e741c241bb842a077c0ab81ba838301441d741bb87ae062443f8254815b02cc05641b1836204620dcc39d04d1068e05b81a303630fd40d041af86560c4c23041ad8fe21ec41b887ea835702dc08d83f50231049e093841c83530e8414741a787fa14e437940e98ee603a43d04047808e000a0b5c3d10235029e1f880a68157127405584ba82cb023417b41598996137a0a7c15903c201f404081a4822b08c408a414389a6127c05584bc814f029c238413d86c6137a09cc3a30921047e2508186823b00e40a14105816a02bc23840ff873e09a207dc1e5024e095207cc40106fe05bc21d40f584c60b42073c38d0395037e200834906fe14d428d40d787f610fa066c313067901de03c807681430eb41db85828123004414b408f8142135a045c1c302d5002e09e800a80f70c4c208407781f6073a03ac1e504a901b624d84cf015612e2035c39f06cd019629f811880c301ec030838f071615f2030c07b0b020d4c03d82f880bf0a0408d405d83c6093a00dc22d05b500261178231097d000e00181d10e9d000e0d8805d01160024001875d003613a2001c1ad0e8e017c17082df0005006e0d6874700ba017c17282e30116000e3b180030ebd002603580610e9e0174036805f0dfa10c400d8023004200243ac4061835a1d1c02e806500c101ae02e81ad0e8e019607c81a880c3053c06b875280131d340a0805f0dfa002400c825d0a0d017604780910eb6018403a874f0356017c37e80770ec21d4402e860506d6149202ec0cd00ca01ac0e3805d0ead0336066875d0ec60e543a840d7835601dc06b86050ea1035e04884790eb5033604884e8811f06b43a38065047e1d8c047806a8123017c0d3407580ea1d440e2876300be1bf43b083950eba0b04157875880eb019403540618ea61d8414c806100ea039c02f80d70df901d6032825880c3017c37e852700be149437e405f89f6138402f87630e9a0a243b08077027214b411a405f810e01940358009038a071c3a78757041e033202ec10501ea1d1a001c06503821d2c37e875300061d3c03a874b0dfa000c3a78065011e0cd437e806506760af4114837908b21d6a001c08f00ba017c0308065041e1d5c105823d066a0ce415e811f045207341b58002811f07140e3852280131d24126875b035a1d1c0b280ff05661d3c0048753052a01dc1b5808f0ebe0b8c048847d035d023e0dd8757052a0acc0d6832f049a1d6c04782dd0eba04741c0408f83761d5c00487530372019403b806b035a1d1c07f8165011e2104424823b043e037c18f8500801300243b1829980ca07060e08332852b01940048763037210d403541bb85661d3c0d6842c837300243b182b30e9e06b43a381c70a410026159874f035a1d1c07f824d0eb605941ba82e50012083c14c8756801306ec126875b05ca0acc3a78375035a1d1c07f8165112e0244416847d0372002414a43b9837a05aa159c24d0eb61d540bb81a7834e1d8214cc1bf0ea61d4403b86048513113c3a741bb80ca0ee20d7c289052906b603280d08353022c3a541a785521bf20b2c165034e1d8c0d781ac834f05940d3806500d61d440d487530a3e07a41e1416583621d3a032c0650ea6))) (q (q (ReplayFast.packedGroup 6 0x14dc26a40b98bea17cc20d409787821f7a03ac075012d02de06a841a816b08b40a140b382f21042007c00f04a5017610d805c81631c9c39583210e2502be06b83eb036902b6119800080b302ac1d9806c808f12c426480bf02860164023849e814f06543d940a581b6090416d406980d20f22050c17306f9026e440823a81170f8c14940858fd20dd43d740398072089405d407387f2069a033c3f1015e046a019c12b006501960ef812e80c70fcc0534013811a0bca006c0130019015e07182a90889013610182c6805f08b42b9401f845a007c10c84de805b0bbc017401f8646019c00f82e90056019c016806302ba055c0ad804d010a1042026c233045a11ec02680b700ad018e016801f00560ffc1168233021e0fbc11083b107d2203c23d8429089601361438319027a01ca00fc323005a02b4031806500c60a140158233003e114404580c50012013411b83a7101e0f9c1f282d503f5022e29f8063803e0f04015822d0466018a042c33f03a1007e191802b091600b400f8119016e0b1409e83190109007e01680ad003e122c016802b016e04f418c823300121f02042c233001200f43f6401f805a0f5c00883ef07fe03c400f805680cf00b4033805280e30dbc1b687ac80cf01c4208405f80ce0f1a02dc05b00be159203fc18907720612039c7e10f72016c12d805f84e609dc2ad405b84ea09dc2aa402d814a00b201ec05b049900b6191805f007a04641f4810d00be00b4015823300e500f602f802d005608cc01e828502ba087c03e8511045a0f0423d80a1027a1fba01ec02d017a0a3401680bd00be00f2039c009027a1f0201ec2970079017e02f848b050a00b426c807302960a0a039c549090a133a031c47b01421f0a02fc02d0631016e1c8838f09c500b601681b1005a00ac05880b900be048402d80630516072c12f8411045a08cc23d82b70f7d018e10582c480bf0fd4118405b84f2017a016c02d0626014e11684de805b014c0ab802d02e20212029c32300a6016c015822d082214e4119847b0f81016e18a80538646014c208802b045a13040f8805a80a7014c045811880b708b400484b104461302029c0b302b601fc031805b05da014a031c303016605440ad813507a201fc015813308a2018c18d84ed101e100428783e5053609bc04d82c280c708cc0268063012e01cc07281148167043c045c3e9101e0c6a03fc323014a02d40a8815b026a01fc0a8815b07a20564090407f816a05440ad8135002a0f440ae802b011608fc02d807f0612143409f408b816a05740a8815b026a0f441ff830301160f8c1f280b3083607ec1d340b388020c6a045c303016a0804015815d02a2056c09a83d1029608cc1ff808b01660134133826b06e6153419a830d0e661f8c15187e68167129419880b306b1022e1ff816b011502d6052808582ca0622016c02d085e02140ce40b386620e1c25240a5810e00b203fc009046604cc03f8369092a1274073849881370cd40c6408b800e0fda03fc4a309560384254402d805e010c016811080eb03dc03140558f7a1e3410787a8807b02941c1845d04c500d61ad84b0805700ac10a803504e20442015c215006a00ac059887f00ea010a01ac02b0136022c10b803500aa0c5409580ed005600f404d808b006a085c02a8315016601fc10082d110d206fc0a2880f07c608ec0e3823680ff085c434812b021e0fbc11b820d01dd015605a81aa806b00ac045821700aa01fc434812b022200d40af407f805602cc0458055042e21a409580c100fe03ba060c21710d204ac08783ef046e066c0774071862a01c40d5408b8116026e015822900ab00f410a8258807b0154015803d0116026c10b8070807b0ad402a802b0146030405b81a3007a0682060c02b0146015409e82870196071202ac0550056022c10b81ab01370bac18a408b80560c640e6831a80ab00ac15a8215035604f4065838507fe03d413283d3029a0952015c215005500f61f682fd007a06e4145402b8056015411581e50106095202ec05d088101c6407841107d20c0c08c4055805606ec02a810f02220fbc0fa80b9070a04d403882790416123c1d3407180aa0614015810700aa043c1fa812106260fbc1c281bb03ea0ffc19f825504a209940de808b0a2209b411683a701820b3c13d4055820e01540f3818703fe04941d4815101160c8c0b44055805608d401e8155037600ac0838235007a045c0a8812d03e604d402a83a704be0e14039800100e2026c1258096822f0c0c08c83ef03ee02d408b8384846b00ac13e8235024109f60158107062606ec19f825502da057413e8061057201241c283a7059e11d213ec25504a206fc11683c509e209ee126847482b309e417841078056041c13d831b02b2032c0dc81d703fd09ee144810683f70a6c167826e820f00ac08381fa82ab055413e8134820f0c6c083802a826b07dc09a427182f6116c12a41c384e21c7c1b68722805700ac13d81c303fe085443f8110851b00ec146427b8056070c0be845b0591070e10a827b00560ea40f38323030e070c4254289879a07e213dc1ff005509c61b7831c805700ac202813d0632048c10a87da817b005400880bc8263019c034813084db106c0f583a684c70e0c226424d84c615e2115c02f008602e408840b5860609e405a41fb85e207ce11a81210342) (ReplayFast.packedGroup 6 0x21a40e381bf03d500160028417033d0016002817b02fa095412780fb03920192002c00708260014000883303be211a002c413031e08f412480ef048e05bc03a804f00a202740ec883f084e01bc067830107960b0c0ea82df0191000e05781270092077c446812b0382004c026800300d60b0c0db84d502260012026c1c105e901260ee812b043607041168287018a016c063800301de013c17a40478f921f1419087968007000c22540458006076a021c003013d00fe0018146807b000c13240358006106a011c10901d5008600482f0802b022c2064011888e0f8c206400b807e01e2001c00300220fec1fc83fd002a008c0058031040a13940bb822d004215da005c015000600441fd83e107ba0fe4005803500c1002e00a80110016000c1f083dd0dae0a7c372829b006b05dc1be40158016005435582a50d6d005600580150d520aac35b400b8006002c20c83d907f20ff418c800300220fec1f083dd07f21bcc030837d02ee1ac2011c0230007010c116803d0022002c1fc83fd07fe05f421780c5028600d40bb81830005010e116803d00220fe41fe83ff010605f443f8043085e00c4001885d0285000e20c800b034a0fec1fc80b90bca17a42f6800306aa065c28c403d87f20ff401e831708461ac201ec011007a034c354403d87f200f41fd86b700c20044043800b05421aac1bc8344807b0fec1fc83fd05d21adc14386a90246016a011c00b0871004600883fb07f20ff401e84530046115414382e90a721b8415480728047114c01e8241012a008a01ec3f907fa02cc1fc83fd027900561fe83fb050e106400a403587fa0ffc05f401588060292008c011002a114c2da86570de600f400583fb07f20ff420c82ad054e1b2c34d828705ae06942e88197006900f61208094804312d4266401582960ffc024401187f60fe401e400b87f20ff400580850042004412080bb0b45004600a802100220fec1f083dd07f20e041ea8060802b002c00a4021801601c2008c00b002200560ba81730b390046008829b002201341fd83f9002a018425a81e10aee0e3c28b401580ce005400581230b690056008800b07f215dc14d804680230f841ee837d09ca002c0ba85b90016036c2d583950b2d002e1f083dd00d20a6c00880a100160ab403e401180160abc034841901b6023c0528403052e00540228181033200841fe801107fe030c12b829b06d60de433980b90c4e04a4347400b80d2106406d808f014a100c14b8015008a06040cc802107fa00441ff80c304ae0a6c1b580910d0217b430e83790126002c332404580d2106404780a5008a028a048c0690832023c052840301b61b3c36d83950d01023e1fd83fd050e024203ec3f9020101a61fc83fd00d21b94153807c80d30ff41fc82b105520c64370404d87f60f841ee83fd07fe063c02680c102f6139c0b6851b053a01a2026c18f009a021404782410146168c1fc83fd0b6a02ee15580b3863216ba051c08f0482024204ac2b1057502461fc83fd027a0c64011c6d3055e1bca010c02300421932047c085011e081c034c069012211942d3409185420aa42d1408f8bb217441548584810b05d40bf808f07ba0f841c083fb07f2021435b408f811a024203ec3190de501c62da806782fe1ada026c04507f60f841ee83f907fa10640268287014a019c03882a900fa05d41c0808580c2048c2bb83d5096901f62cb81950b1d01360228419009a01f40528067054201c203ec3fb07f20ff402d812300e3195c0ca868e80cf19440ca8684809b19340ca8680808f164c2d383750b7100fe1a183db084207f41178213048a224404a83bd077611a2009c42f03a603ca004c009005a0cd4004811300fa0fec00981a90a0600fa009c02d07360bcc00981628083070c06f401b80e206b2004c00903d20e6c00d804102f2203c1f2802d062a13fc1794041805a0e6c09b846d0629006e059832880130024120845f0145002600d84f30012006c01682cd062a0e6c27c813904c20f44026811a80370e6c2418047008204ec00483d9027200b418a843500ce006c179404787360f6401680470a260f22023c009005a09fc18a400987360f6401680dd08160f9c21a800905e60ddc047400987360f6406e833d08220ca40a4817d08160f9422187fd008e089c0044047808e1fb203cc421087a0b9c11781ed04860914193821100f202ea038c0710109038e116852a81c3064c0cb87a481bf1c8439e83750e89013613f83a1023a06a4239804c81af08b42bb40ad882a02b206ac2d505e102f643f811a817703f421b40b7867e1232051c29d0ffa0d2c221407d8802203c1cd845f01f2097406f40698b6a1b9415186d680930c9c25940478e620aa43f2402d873600b41fd8486805b0ba4016804701760d1c26d404785d20e6c06e8313017900b61748047056e00b41cd82e9072e03240d94047816e011c1a08319073600b4091804904d100b601680d300f9011e19d839b066e011c0518411065203740bc80d4808f0ba41618337008e0e6c17483fb022601a4000829107b1011e28082e9029e0e6c19d801f05860374116833702260004134804681ab01a41ec40b787360ba41cb839b07f6106c05b847f04120f6205bc3fb0736121c17480b68197042c098821d023d031621780ee8183005c0088160817b10042a184248177)) (q (ReplayFast.packedGroup 5 0xc0c066823d001212342a680d10016009439687a10f2203a4014400980a611dc017400780a6086c006825500a610341f381e500b6014c20683e70236014c206800707c6086c23b800500560334007807f0072062c004400d80a60014066800d0112079c2a6400d80a600140668131081a0f9c23b821b017a047a003c05308ee086c00280cd03be0d8406582be800b014c10d8053000a033400384ed007a03fc289850f079d001e02983cd0536003440783e70236114404580cd05e2153416783350092001c0234005801a0fb408d80fb00090036029801500a6086c02980cd079a03ec0f781f901a9001e05882a3000d00260108052800f1f443cc83210f9900160e980068007000c00f800503fa038a001c0cd08ee086c00f80050006002c05f80fb002200ca001c009043600340958003018a001c01a8013074d003606684770436007c00280bf00171e1400587810ffa1e0c15480d30e19002e150829b0f05002606684770436007c002802d02a602fc1748785050e0a6c3c082a10f0500160028009003e002c016805d085612cc21984928017002400f8005016a11dc036821b00b202ac1c48096801302a40e74005819a014a000c01b00a6100419580010012078a000c24100a6002c00e801b08020cac0008471020a003416b8005004e123407940058046018a000c05300160074018801b0802034c195837b0702005c00f8001101e001420583d502de0a2c181830705ae129c23382a900a100060ac854d0002006420f8043016e003416b80ea802f005c01f8141076a115c04c40318036014c20083d10482059a005c05300361004206800a804f0b541df804a8017014c00d84010656102c06982410266007c181808100150076029801b08020cac140803b0482007c01b803108ee075c06c800b80ae13ac261800b09e9000620a82c101360002002c3d30582122402280ad06ba11fc002820701dd006e029801b0012009c26c401b8036078c00e84db070e15c2017c21b03f100761c484da803700bc0d780a9003e007400d4027870e136a00ec02d09b60e1c0fe85288037136c01780cd00f606bc189880b07120e1c013801d0035009e13f857080370e1c1c4845105ea017c271801b054a0db41548742803706d41038389004e114419c87fd05ea023402f823900360d7c02884ae80370e24194816f0082006c158879d0f461dd402a80e500ed00be06b802f071200b4027402f81ae0e1c0174049809a0122019c0030065017602e805280a30144030876f03221dc2030c0e1014d016e0e9811a80a31e943b681930f4d013e1168578809b0bec26a404982061352009c39d05a2) (ReplayFast.packedGroup 1 0x1003e12cc117836500f10006261805300020cf400183148003014c10d800700020014040400180020f34029400180a6001c19e80d30002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16088 : (runProg 6 (evenMask 217) (s16088,get4 s16088 0) p16088).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z4013 := (m.poolC true [11, 42] [2] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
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
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  intro h12 h28 h30 h43 h46 h54 h58 h61 h64 h76 h77 h84 h85 h91 h94 h100 h103 h104 h107 h110 h116 h117 h127 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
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
  have u40 := (R u104 Z2030 104)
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
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u3 := (R (R (R (R Z4013 u12 12) u43 43) u76 76) u107 107)
  have u67 := (R (R (R (R Z4014 u12 12) u43 43) u76 76) u107 107)
  have u5 := (R (R (R (R Z4015 u12 12) u43 43) u76 76) u107 107)
  have u69 := (R (R (R (R Z4016 u12 12) u43 43) u76 76) u107 107)
  have u27 := (R (R (R (R (R Z4804 u12 12) u43 43) u76 76) u91 91) u107 107)
  have u36 := (R (R (R (R (R Z4840 u12 12) u43 43) u76 76) u100 100) u107 107)
  have u53 := (R (R (R (R (R Z4872 u12 12) u43 43) u76 76) u107 107) u117 117)
  have u63 := (R (R (R (R (R Z4875 u12 12) u43 43) u76 76) u107 107) u127 127)
  have u59 := (R u63 (R u57 (R u27 Z3031 27) 57) 63)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s16088 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1322,(R u121 Z3046 121),Z6192⟩,⟨(R u104 (R u71 Z364 71) 104),Z1756,Z3649,(R Z6462 u85 85)⟩,⟨(R u7 Z719 7),(R u121 Z2128 121),(R (R Z5268 u43 43) u107 107),Z6716⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z2663 u116 116),Z5860,(R Z7129 u28 28)⟩⟩,⟨⟨(R u1 Z38 1),Z1461,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R Z6268 u77 77)⟩,⟨(R u65 Z422 65),(R u36 Z1821 36),(R (R Z4768 u12 12) u76 76),Z6524⟩,⟨Z787,Z2310,Z5375,(R Z6816 u116 116)⟩,⟨(R (R Z1126 u85 85) u94 94),(R u126 Z2815 126),Z5996,(R (R Z7451 u28 28) u116 116)⟩⟩,⟨⟨(R (R (R Z162 u3 3) u12 12) u20 20),(R (R (R Z1627 u28 28) u30 30) u160 160),Z3384,Z6348⟩,⟨(R Z490 u76 76),(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R Z4824 u12 12) u76 76),Z6580⟩,⟨(R u65 Z840 65),(R (R Z2503 u110 110) u128 128),Z5519,(R Z6879 u116 116)⟩,⟨(R u71 Z1165 71),(R (R (R Z2872 u103 103) u117 117) u127 127),(R Z6040 u77 77),(R Z7737 u28 28)⟩⟩,⟨⟨(R u7 Z316 7),(R u65 Z1694 65),Z3498,(R Z6412 u28 28)⟩,⟨Z652,(R u7 Z1993 7),(R (R Z4887 u12 12) u76 76),Z6638⟩,⟨Z915,(R Z2607 u116 116),(R (R Z5758 u43 43) u107 107),(R Z6899 u116 116)⟩,⟨(R u84 Z1221 84),(R u121 Z2951 121),(R Z6108 u77 77),Z7772⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),(R Z1339 u94 94),(R (R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64) u188 188),Z6212⟩,⟨(R u71 Z368 71),(R Z1760 u100 100),Z3756,(R Z6472 u85 85)⟩,⟨(R u71 Z736 71),(R Z2187 u110 110),(R (R Z5278 u43 43) u107 107),(R Z6732 u77 77)⟩,⟨(R (R u84 Z1022 84) u116 116),(R u36 Z2672 36),Z5964,(R Z7184 u77 77)⟩⟩,⟨⟨(R u1 Z45 1),(R (R (R Z1498 u77 77) u85 85) u94 94),Z3319,(R (R Z6288 u77 77) u116 116)⟩,⟨Z440,(R u36 Z1828 36),(R (R Z4776 u12 12) u76 76),(R Z6538 u28 28)⟩,⟨Z799,(R Z2347 u77 77),(R (R Z5384 u43 43) u107 107),(R Z6844 u28 28)⟩,⟨(R u7 Z1132 7),Z2825,Z6004,Z7584⟩⟩,⟨⟨(R Z268 u5 5),Z1638,Z3390,(R Z6364 u28 28)⟩,⟨(R (R (R Z515 u3 3) u12 12) u43 43),Z1924,(R (R Z4857 u12 12) u76 76),Z6600⟩,⟨(R u65 Z853 65),(R u121 Z2535 121),(R (R Z5551 u43 43) u107 107),(R Z6885 u77 77)⟩,⟨Z1182,(R (R (R Z2877 u103 103) u117 117) u127 127),(R Z6056 u85 85),(R Z7745 u28 28)⟩⟩,⟨⟨(R u71 Z330 71),(R u65 Z1701 65),Z3505,Z6422⟩,⟨Z663,(R u104 Z2070 104),Z4934,Z6650⟩,⟨(R u84 Z950 84),(R Z2612 u116 116),(R (R Z5794 u43 43) u107 107),Z6937⟩,⟨(R u84 Z1227 84),(R u121 Z2957 121),Z6126,(R Z7780 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R (R Z3123 u116 116) u128 128),(R Z6240 u77 77)⟩,⟨(R u1 Z389 1),Z1765,Z3868,(R (R Z6488 u85 85) u116 116)⟩,⟨(R u71 Z749 71),(R u36 Z2259 36),Z5286,(R Z6764 u77 77)⟩,⟨Z1077,(R u36 Z2683 36),Z5976,(R (R Z7255 u28 28) u116 116)⟩⟩,⟨⟨(R u65 Z65 65),(R u63 (R u27 Z1566 27) 63),Z3324,Z6308⟩,⟨Z476,(R u36 Z1838 36),(R (R Z4782 u12 12) u76 76),(R Z6554 u28 28)⟩,⟨(R Z806 u76 76),(R (R (R Z2448 u103 103) u107 107) u127 127),Z5395,Z6852⟩,⟨(R u7 Z1141 7),(R u53 Z2829 53),Z6016,Z7604⟩⟩,⟨⟨Z293,(R (R Z1655 u94 94) u128 128),Z3443,Z6374⟩,⟨(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107),(R u104 Z1954 104),(R (R Z4865 u12 12) u76 76),Z6608⟩,⟨(R u84 Z892 84),(R u121 Z2548 121),Z5578,(R Z6889 u85 85)⟩,⟨(R Z1203 u20 20),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),Z6074,(R Z7751 u28 28)⟩⟩,⟨⟨(R u7 Z336 7),Z1712,Z3522,Z6440⟩,⟨(R (R (R Z703 u77 77) u94 94) u110 110),(R u104 (R (R Z2077 u100 100) u103 103) 104),Z4971,Z6672⟩,⟨(R u84 Z999 84),Z2623,(R (R Z5804 u43 43) u107 107),Z6985⟩,⟨(R u57 (R u27 Z1248 27) 57),(R u121 Z2961 121),Z6148,(R Z7796 u116 116)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R u84 Z1435 84),(R u126 Z3204 126),(R (R Z6256 u28 28) u77 77)⟩,⟨(R u1 Z404 1),(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R Z4745 u12 12) u76 76),Z6504⟩,⟨(R Z779 u12 12),(R (R (R Z2292 u76 76) u100 100) u107 107),Z5301,(R (R Z6777 u77 77) u116 116)⟩,⟨Z1114,(R (R (R (R u53 Z2741 53) u54 54) u61 61) u181 181),(R Z5984 u85 85),(R (R Z7355 u28 28) u77 77)⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1604 u91 91) u127 127),Z3355,Z6324⟩,⟨Z486,(R u53 Z1885 53),(R (R Z4794 u12 12) u76 76),(R (R Z6564 u28 28) u116 116)⟩,⟨(R u1 Z814 1),Z2454,Z5513,(R Z6861 u116 116)⟩,⟨(R u7 Z1148 7),(R u63 (R u53 Z2839 53) 63),Z6026,(R Z7656 u85 85)⟩⟩,⟨⟨(R Z297 u69 69),(R u1 Z1666 1),Z3470,(R Z6396 u116 116)⟩,⟨(R Z620 u5 5),(R u104 Z1966 104),(R (R (R (R Z4870 u12 12) u43 43) u76 76) u107 107),(R Z6624 u116 116)⟩,⟨(R u84 Z903 84),(R (R (R Z2582 u54 54) u58 58) u178 178),Z5733,Z6893⟩,⟨(R Z1208 u20 20),(R (R Z2926 u116 116) u128 128),(R Z6094 u116 116),(R Z7763 u28 28)⟩⟩,⟨⟨(R u7 Z342 7),Z1743,Z3548,Z6448⟩,⟨(R u7 Z710 7),(R u57 Z2089 57),Z5222,(R Z6710 u116 116)⟩,⟨(R u84 Z1007 84),Z2658,(R (R Z5814 u43 43) u107 107),(R Z7061 u77 77)⟩,⟨(R Z1282 u91 91),(R u126 (R u121 Z2992 121) 126),Z6176,(R Z7828 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1328,(R (R (R Z3069 u91 91) u107 107) u127 127),Z6200⟩,⟨(R u71 Z365 71),Z1757,Z3651,(R Z6464 u85 85)⟩,⟨(R u7 Z720 7),Z2177,Z5270,Z6717⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z2664 u116 116),Z5866,(R Z7130 u28 28)⟩⟩,⟨⟨(R u1 Z39 1),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R Z6272 u77 77)⟩,⟨(R u65 Z427 65),(R u36 Z1822 36),(R (R Z4770 u12 12) u76 76),(R Z6528 u116 116)⟩,⟨Z788,Z2313,Z5380,Z6817⟩,⟨(R (R Z1127 u85 85) u94 94),(R u126 Z2816 126),Z5998,Z7470⟩⟩,⟨⟨(R (R (R Z189 u67 67) u76 76) u100 100),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z3385,Z6352⟩,⟨Z491,(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R (R Z4829 u12 12) u43 43) u76 76) u107 107),Z6588⟩,⟨(R u65 Z845 65),(R u57 Z2509 57),Z5534,Z6880⟩,⟨(R u71 Z1172 71),(R (R Z2874 u103 103) u117 117),Z6044,(R Z7740 u28 28)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u65 Z1695 65),Z3500,Z6416⟩,⟨Z653,(R u7 Z1995 7),(R (R Z4891 u12 12) u76 76),Z6644⟩,⟨Z917,(R Z2608 u116 116),(R (R Z5759 u43 43) u107 107),Z6900⟩,⟨Z1223,(R u121 Z2954 121),Z6112,Z7773⟩⟩⟩,⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z1340 u94 94),(R (R Z3118 u116 116) u128 128),Z6224⟩,⟨(R u104 (R u71 Z369 71) 104),(R Z1761 u100 100),Z3823,(R Z6480 u85 85)⟩,⟨(R u71 Z739 71),Z2242,(R (R Z5282 u43 43) u107 107),Z6733⟩,⟨(R u53 Z1032 53),(R u36 Z2674 36),(R Z5968 u77 77),(R (R Z7186 u77 77) u116 116)⟩⟩,⟨⟨(R u65 Z62 65),Z1553,Z3320,(R Z6292 u77 77)⟩,⟨Z459,(R u36 Z1832 36),(R (R Z4777 u12 12) u76 76),(R Z6542 u28 28)⟩,⟨Z800,(R u63 Z2404 63),(R (R Z5388 u43 43) u107 107),(R Z6845 u28 28)⟩,⟨(R u7 Z1135 7),(R u53 Z2826 53),Z6006,(R Z7593 u28 28)⟩⟩,⟨⟨(R Z269 u5 5),Z1640,Z3422,Z6368⟩,⟨(R (R (R Z540 u67 67) u76 76) u91 91),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z4859 u12 12) u43 43) u76 76) u107 107),Z6602⟩,⟨Z864,(R u121 Z2541 121),(R (R Z5556 u43 43) u107 107),Z6886⟩,⟨Z1197,Z2878,Z6060,(R Z7747 u28 28)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u65 Z1703 65),Z3517,Z6424⟩,⟨(R (R Z700 u77 77) u110 110),(R u104 Z2071 104),(R (R Z4943 u43 43) u107 107),Z6652⟩,⟨(R (R Z969 u67 67) u91 91),Z2613,(R (R Z5796 u43 43) u107 107),Z6939⟩,⟨Z1235,(R u121 Z2958 121),Z6136,Z7781⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R u126 (R u121 Z3156 121) 126),(R Z6244 u77 77)⟩,⟨(R u1 Z392 1),(R u36 Z1771 36),(R (R Z4734 u12 12) u76 76),(R Z6492 u85 85)⟩,⟨(R u71 Z751 71),Z2280,Z5287,(R (R Z6769 u28 28) u77 77)⟩,⟨Z1079,(R u53 Z2731 53),Z5978,(R Z7298 u77 77)⟩⟩,⟨⟨(R u65 Z66 65),(R (R Z1601 u91 91) u127 127),Z3326,(R Z6312 u28 28)⟩,⟨Z483,Z1871,(R (R (R (R Z4790 u12 12) u43 43) u76 76) u107 107),(R Z6556 u28 28)⟩,⟨(R Z807 u76 76),(R (R Z2451 u103 103) u127 127),Z5401,Z6853⟩,⟨(R u7 Z1143 7),(R u63 Z2830 63),Z6020,(R Z7636 u85 85)⟩⟩,⟨⟨(R Z294 u69 69),(R (R Z1656 u94 94) u128 128),Z3445,Z6376⟩,⟨Z605,Z1957,(R (R Z4866 u12 12) u76 76),Z6614⟩,⟨(R u84 Z894 84),Z2560,Z5584,Z6890⟩,⟨(R Z1205 u20 20),(R u104 Z2907 104),Z6076,(R Z7753 u28 28)⟩⟩,⟨⟨(R u7 Z337 7),(R u36 Z1723 36),Z3524,(R Z6442 u116 116)⟩,⟨(R (R Z704 u94 94) u110 110),(R u104 (R (R Z2078 u100 100) u103 103) 104),Z4983,(R Z6694 u116 116)⟩,⟨(R u84 Z1001 84),Z2629,(R (R Z5805 u43 43) u107 107),(R (R Z6999 u28 28) u116 116)⟩,⟨(R u121 Z1268 121),(R u121 Z2962 121),(R Z6162 u116 116),Z7799⟩⟩⟩,⟨⟨⟨Z35,(R u84 Z1438 84),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R Z6260 u77 77)⟩,⟨(R u1 Z405 1),(R (R (R (R Z1816 u67 67) u100 100) u103 103) u107 107),(R (R Z4746 u12 12) u76 76),Z6506⟩,⟨(R Z780 u12 12),(R (R (R Z2293 u76 76) u100 100) u107 107),Z5304,(R Z6794 u85 85)⟩,⟨Z1118,(R u126 Z2809 126),Z5988,(R (R Z7358 u28 28) u77 77)⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1605 u91 91) u127 127),Z3372,Z6328⟩,⟨(R Z487 u76 76),(R u53 Z1888 53),(R (R Z4796 u12 12) u76 76),(R Z6568 u28 28)⟩,⟨(R u1 Z817 1),(R u104 Z2485 104),Z5515,Z6865⟩,⟨(R u7 Z1149 7),(R u63 Z2842 63),Z6028,(R Z7693 u28 28)⟩⟩,⟨⟨(R Z298 u69 69),(R u1 Z1672 1),Z3471,Z6400⟩,⟨(R Z621 u5 5),(R Z1975 u110 110),(R (R (R (R Z4871 u12 12) u43 43) u76 76) u107 107),Z6626⟩,⟨(R u84 Z904 84),(R (R (R Z2585 u54 54) u58 58) u178 178),Z5741,Z6894⟩,⟨Z1212,(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),(R Z6096 u116 116),(R (R Z7764 u28 28) u116 116)⟩⟩,⟨⟨(R u71 Z361 71),Z1744,Z3550,(R Z6452 u85 85)⟩,⟨(R u7 Z713 7),(R u121 Z2115 121),Z5227,(R Z6712 u116 116)⟩,⟨(R u84 Z1008 84),(R Z2660 u116 116),Z5829,(R (R Z7066 u77 77) u116 116)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u126 (R u121 Z2996 121) 126),Z6180,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z1336 u94 94),Z3071,Z6204⟩,⟨(R u71 Z366 71),Z1758,Z3663,(R Z6466 u85 85)⟩,⟨(R u7 Z722 7),(R Z2183 u110 110),Z5271,(R Z6719 u85 85)⟩,⟨(R (R u84 Z1020 84) u116 116),Z2665,Z5954,(R (R Z7135 u28 28) u116 116)⟩⟩,⟨⟨(R u1 Z40 1),(R (R Z1495 u85 85) u94 94),Z3317,(R Z6284 u77 77)⟩,⟨(R u65 Z428 65),(R u36 Z1826 36),(R (R Z4774 u12 12) u76 76),Z6532⟩,⟨Z794,(R (R Z2344 u77 77) u110 110),(R (R Z5382 u43 43) u107 107),(R Z6818 u85 85)⟩,⟨(R Z1128 u94 94),(R u126 Z2818 126),Z6000,(R Z7505 u85 85)⟩⟩,⟨⟨Z247,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z3386,(R Z6356 u85 85)⟩,⟨(R Z492 u76 76),(R (R Z1922 u69 69) u117 117),(R (R (R (R Z4850 u12 12) u43 43) u76 76) u107 107),Z6592⟩,⟨(R u65 Z847 65),(R u57 (R u53 Z2512 53) 57),Z5544,(R Z6883 u116 116)⟩,⟨(R u71 Z1174 71),(R (R (R Z2875 u103 103) u117 117) u127 127),Z6048,(R Z7742 u28 28)⟩⟩,⟨⟨(R u71 Z320 71),(R u65 Z1698 65),Z3501,Z6418⟩,⟨Z654,(R u7 Z1996 7),(R (R Z4895 u12 12) u76 76),(R Z6646 u116 116)⟩,⟨(R (R Z940 u3 3) u20 20),(R Z2610 u116 116),Z5777,(R Z6923 u77 77)⟩,⟨(R u84 Z1225 84),(R u121 Z2955 121),Z6114,Z7778⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u27 Z1353 27),(R (R Z3119 u116 116) u128 128),Z6232⟩,⟨(R u104 (R u71 Z370 71) 104),(R Z1762 u100 100),Z3854,(R Z6484 u85 85)⟩,⟨(R u71 Z740 71),(R u36 Z2253 36),(R (R Z5283 u43 43) u107 107),(R Z6738 u28 28)⟩,⟨(R Z1044 u5 5),(R u36 Z2678 36),Z5972,Z7244⟩⟩,⟨⟨(R u65 Z63 65),(R u27 Z1554 27),Z3321,Z6300⟩,⟨Z472,(R u36 Z1833 36),(R (R Z4779 u12 12) u76 76),(R Z6544 u28 28)⟩,⟨Z804,(R u63 Z2415 63),Z5390,(R (R Z6846 u28 28) u116 116)⟩,⟨(R u7 Z1137 7),(R u63 (R u53 Z2827 53) 63),Z6008,Z7598⟩⟩,⟨⟨(R Z270 u5 5),Z1649,Z3425,Z6370⟩,⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R u104 Z1951 104),(R (R Z4862 u12 12) u76 76),Z6604⟩,⟨Z882,(R u121 Z2542 121),Z5561,Z6887⟩,⟨Z1198,Z2885,(R Z6064 u28 28),(R Z7748 u28 28)⟩⟩,⟨⟨Z334,(R u65 Z1704 65),Z3519,Z6428⟩,⟨(R (R (R Z701 u77 77) u94 94) u110 110),(R u104 Z2072 104),Z4966,Z6664⟩,⟨(R u84 Z997 84),Z2619,(R (R Z5800 u43 43) u107 107),Z6952⟩,⟨(R u57 (R u27 Z1239 27) 57),(R u121 Z2959 121),Z6138,(R Z7792 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u84 Z1431 84),(R u126 (R u121 Z3157 121) 126),(R (R Z6248 u77 77) u85 85)⟩,⟨(R u1 Z396 1),(R (R Z1791 u3 3) u43 43),(R (R Z4738 u12 12) u76 76),(R Z6496 u28 28)⟩,⟨(R Z754 u77 77),(R (R (R Z2290 u76 76) u100 100) u107 107),Z5293,(R Z6772 u77 77)⟩,⟨Z1082,(R u53 Z2735 53),Z5980,(R Z7300 u77 77)⟩⟩,⟨⟨(R u65 Z67 65),(R (R Z1602 u91 91) u127 127),Z3351,Z6316⟩,⟨Z484,(R u53 Z1874 53),(R (R Z4792 u12 12) u76 76),(R Z6560 u28 28)⟩,⟨(R Z809 u76 76),(R (R (R Z2452 u103 103) u107 107) u127 127),Z5510,Z6856⟩,⟨(R u7 Z1145 7),Z2831,(R Z6022 u116 116),(R (R Z7648 u28 28) u85 85)⟩⟩,⟨⟨(R Z295 u69 69),(R (R Z1658 u94 94) u128 128),Z3446,Z6380⟩,⟨Z606,(R u104 Z1962 104),(R (R (R (R Z4868 u12 12) u43 43) u76 76) u107 107),Z6620⟩,⟨Z899,Z2576,Z5715,(R Z6891 u28 28)⟩,⟨Z1206,(R u104 Z2914 104),Z6080,(R Z7755 u28 28)⟩⟩,⟨⟨(R u7 Z339 7),(R u36 Z1724 36),Z3545,(R Z6444 u116 116)⟩,⟨Z705,(R u104 (R (R Z2079 u100 100) u103 103) 104),(R (R Z5023 u43 43) u107 107),(R Z6704 u116 116)⟩,⟨(R u84 Z1002 84),Z2632,(R (R Z5808 u43 43) u107 107),Z7018⟩,⟨(R u121 Z1270 121),(R u121 Z2963 121),(R Z6164 u116 116),(R Z7801 u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z1443 u76 76) u91 91),(R u63 Z3231 63),(R Z6262 u77 77)⟩,⟨(R u65 Z415 65),(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R Z4748 u12 12) u76 76),Z6508⟩,⟨Z782,(R (R Z2294 u76 76) u100 100),Z5310,Z6795⟩,⟨(R (R Z1123 u85 85) u94 94),(R u126 Z2812 126),(R Z5990 u28 28),(R Z7379 u77 77)⟩⟩,⟨⟨(R u65 Z71 65),Z1606,Z3376,Z6340⟩,⟨(R Z488 u76 76),(R Z1893 u5 5),(R (R Z4797 u12 12) u76 76),Z6572⟩,⟨(R u1 Z823 1),(R u104 Z2489 104),Z5516,(R Z6867 u116 116)⟩,⟨(R u71 Z1161 71),(R u63 Z2843 63),Z6032,Z7701⟩⟩,⟨⟨(R u7 Z306 7),(R u65 Z1689 65),Z3472,(R Z6404 u85 85)⟩,⟨(R Z623 u5 5),(R u7 Z1990 7),(R (R (R (R Z4873 u12 12) u43 43) u76 76) u107 107),Z6628⟩,⟨(R u84 Z905 84),Z2596,(R (R Z5754 u43 43) u107 107),Z6895⟩,⟨(R u84 Z1215 84),(R u121 Z2949 121),Z6100,(R Z7765 u28 28)⟩⟩,⟨⟨(R u71 Z362 71),Z1746,Z3613,(R (R Z6456 u28 28) u85 85)⟩,⟨(R u7 Z714 7),(R u121 Z2117 121),Z5239,Z6713⟩,⟨(R u84 Z1010 84),(R Z2661 u116 116),Z5854,Z7073⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u126 (R u121 Z2997 121) 126),Z6184,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z1337 u94 94),(R (R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64) u188 188),Z6208⟩,⟨(R u104 (R u71 Z367 71) 104),(R Z1759 u100 100),Z3754,(R Z6468 u85 85)⟩,⟨(R u7 Z725 7),(R Z2185 u110 110),(R (R Z5277 u43 43) u107 107),Z6720⟩,⟨(R (R u84 Z1021 84) u116 116),(R u36 Z2669 36),Z5956,(R Z7168 u116 116)⟩⟩,⟨⟨(R u1 Z41 1),(R (R (R Z1497 u77 77) u85 85) u94 94),Z3318,(R (R Z6286 u77 77) u116 116)⟩,⟨(R Z436 u77 77),(R u36 Z1827 36),(R (R (R (R Z4775 u12 12) u43 43) u76 76) u107 107),(R Z6536 u28 28)⟩,⟨Z798,(R (R Z2346 u77 77) u110 110),(R (R Z5383 u43 43) u107 107),(R Z6842 u28 28)⟩,⟨Z1129,(R Z2821 u117 117),Z6002,Z7515⟩⟩,⟨⟨Z267,Z1637,Z3388,Z6360⟩,⟨Z493,(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R Z4854 u12 12) u76 76),(R Z6596 u116 116)⟩,⟨(R u65 Z851 65),(R u57 (R u53 Z2518 53) 57),Z5545,Z6884⟩,⟨(R u71 Z1175 71),(R (R Z2876 u103 103) u127 127),Z6052,(R Z7744 u28 28)⟩⟩,⟨⟨(R u71 Z321 71),(R u65 Z1700 65),Z3503,Z6420⟩,⟨Z657,(R u7 Z1997 7),(R (R Z4928 u43 43) u107 107),(R Z6648 u116 116)⟩,⟨(R u84 Z947 84),Z2611,(R (R Z5790 u43 43) u107 107),(R Z6925 u77 77)⟩,⟨(R u84 Z1226 84),(R u121 Z2956 121),Z6120,Z7779⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u27 Z1358 27),(R Z3120 u128 128),(R Z6236 u77 77)⟩,⟨Z387,(R Z1764 u100 100),Z3866,(R (R Z6486 u85 85) u116 116)⟩,⟨(R u71 Z748 71),(R u36 Z2256 36),Z5285,(R Z6748 u77 77)⟩,⟨Z1076,(R u36 Z2680 36),Z5974,(R Z7253 u28 28)⟩⟩,⟨⟨(R u65 Z64 65),(R u63 (R u27 Z1560 27) 63),Z3322,(R Z6304 u85 85)⟩,⟨Z473,(R u36 Z1834 36),(R (R Z4781 u12 12) u76 76),(R Z6548 u28 28)⟩,⟨(R Z805 u76 76),(R Z2423 u43 43),Z5392,(R Z6847 u28 28)⟩,⟨(R u7 Z1139 7),(R u53 Z2828 53),Z6014,(R Z7603 u116 116)⟩⟩,⟨⟨Z287,(R (R Z1654 u94 94) u128 128),Z3427,Z6372⟩,⟨(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107),(R u104 Z1953 104),(R (R Z4863 u12 12) u76 76),Z6606⟩,⟨(R Z887 u20 20),(R u121 Z2547 121),Z5563,Z6888⟩,⟨Z1202,(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),Z6068,(R Z7750 u28 28)⟩⟩,⟨⟨(R u7 Z335 7),Z1706,Z3521,Z6436⟩,⟨(R (R (R Z702 u77 77) u94 94) u110 110),(R u104 Z2076 104),Z4968,(R Z6668 u116 116)⟩,⟨(R u84 Z998 84),Z2620,(R (R Z5802 u43 43) u107 107),(R Z6975 u85 85)⟩,⟨(R u57 Z1242 57),(R u121 Z2960 121),Z6144,Z7793⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1433,(R u126 Z3197 126),(R Z6252 u77 77)⟩,⟨(R u1 Z398 1),(R (R (R (R Z1813 u67 67) u100 100) u103 103) u107 107),(R (R (R (R Z4742 u12 12) u43 43) u76 76) u107 107),Z6500⟩,⟨Z758,(R (R Z2291 u76 76) u107 107),Z5298,(R Z6775 u77 77)⟩,⟨Z1088,(R (R (R (R u53 Z2740 53) u54 54) u61 61) u181 181),(R Z5982 u85 85),(R (R Z7354 u28 28) u77 77)⟩⟩,⟨⟨(R u65 Z68 65),(R Z1603 u127 127),Z3353,Z6320⟩,⟨Z485,(R u53 Z1879 53),(R (R Z4793 u12 12) u76 76),(R (R Z6562 u28 28) u116 116)⟩,⟨(R Z810 u76 76),(R (R (R Z2453 u103 103) u107 107) u127 127),(R (R Z5512 u43 43) u107 107),Z6859⟩,⟨(R u7 Z1146 7),(R u63 (R u53 Z2836 53) 63),(R Z6024 u116 116),(R (R (R Z7650 u28 28) u85 85) u116 116)⟩⟩,⟨⟨(R Z296 u69 69),Z1659,Z3469,(R Z6394 u116 116)⟩,⟨Z609,(R u104 Z1963 104),(R (R (R (R Z4869 u12 12) u43 43) u76 76) u107 107),(R Z6622 u116 116)⟩,⟨(R u84 Z901 84),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R Z5723 u43 43) u107 107),Z6892⟩,⟨(R Z1207 u20 20),(R u104 Z2920 104),Z6092,(R (R Z7757 u28 28) u116 116)⟩⟩,⟨⟨(R u7 Z340 7),(R u36 Z1726 36),Z3547,Z6446⟩,⟨(R u7 Z707 7),(R u104 (R (R Z2081 u100 100) u103 103) 104),Z5037,Z6708⟩,⟨(R u84 Z1004 84),Z2657,(R (R Z5809 u43 43) u107 107),(R Z7059 u77 77)⟩,⟨(R u121 Z1271 121),(R u121 Z2964 121),Z6168,(R Z7813 u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1447,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R Z6264 u77 77)⟩,⟨(R u65 Z421 65),(R u36 Z1820 36),(R (R Z4749 u12 12) u76 76),Z6512⟩,⟨(R Z783 u12 12),Z2295,Z5327,Z6811⟩,⟨(R (R Z1124 u85 85) u94 94),(R u126 Z2813 126),(R Z5992 u28 28),(R (R Z7393 u77 77) u116 116)⟩⟩,⟨⟨Z141,Z1614,Z3382,(R Z6344 u116 116)⟩,⟨(R Z489 u76 76),(R (R Z1919 u69 69) u103 103),(R (R Z4813 u12 12) u76 76),Z6576⟩,⟨(R u1 Z825 1),(R u104 Z2498 104),Z5518,Z6868⟩,⟨(R u71 Z1163 71),Z2858,Z6036,(R Z7735 u28 28)⟩⟩,⟨⟨(R u7 Z315 7),(R u65 Z1692 65),Z3489,Z6408⟩,⟨(R Z625 u5 5),(R u7 Z1992 7),(R (R (R (R Z4874 u12 12) u43 43) u76 76) u107 107),Z6632⟩,⟨(R u84 Z906 84),Z2605,(R (R Z5755 u43 43) u107 107),Z6898⟩,⟨(R u84 Z1219 84),(R u121 Z2950 121),Z6104,(R (R Z7768 u28 28) u116 116)⟩⟩,⟨⟨(R u71 Z363 71),Z1755,Z3645,(R Z6460 u85 85)⟩,⟨(R u7 Z716 7),(R u121 Z2119 121),Z5241,(R Z6715 u77 77)⟩,⟨(R u84 Z1013 84),(R Z2662 u116 116),Z5855,Z7075⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R u126 (R u121 Z2998 121) 126),(R Z6188 u85 85),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16088 ok16088)
