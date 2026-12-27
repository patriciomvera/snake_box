import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s31360 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 864785690750451723) (lf 90117) (lf 90117)) (node (lf 1026915284114751620) (lf 1008900880974118956) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8781650092566125297862) (lf 138000521674774) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2105565) (lf 792723703766220812) (lf 2105565) (lf 2105565))) (node (node (lf 42334217805837) (lf 1026926277485690944) (lf 42334217805837) (lf 42334217805837)) (node (lf 3557187619) (lf 8486421110491804434490) (lf 3557187619) (lf 3557187619)) (node (lf 1008928926708908190) (lf 134702523793446) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3440925) (lf 972865490508840982) (lf 3440925) (lf 3440925))) (node (node (lf 83418980732527781374738436) (lf 1008892084880637976) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 21475368992) (lf 136347495612500) (lf 21475368992) (lf 21475368992)) (node (lf 131407277777063) (lf 999907976779907142) (lf 131407277777063) (lf 131407277777063)) (node (lf 3375445) (lf 8781532972581023940640) (lf 3375445) (lf 3375445))) (node (node (lf 10805829783) (lf 1117019159478976536) (lf 10805829783) (lf 10805829783)) (node (lf 127557846040774) (lf 137999715434504) (lf 127557846040774) (lf 127557846040774)) (node (lf 974965) (lf 891802890870751240) (lf 974965) (lf 974965)) (node (lf 3441023) (lf 130856380661870) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1335431) (lf 105562444922932) (lf 1335431) (lf 1335431)) (node (lf 58827831861283) (lf 102260353220660) (lf 58827831861283) (lf 58827831861283)) (node (lf 5839151123) (lf 138000118136858) (lf 5839151123) (lf 5839151123)) (node (lf 210014103650366) (lf 909828289194442764) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 385041) (lf 5772050443) (lf 385041) (lf 385041)) (node (lf 12819259559) (lf 9150566947541339553850) (lf 12819259559) (lf 12819259559)) (node (lf 123709890961569) (lf 1130517867088445482) (lf 123709890961569) (lf 123709890961569)) (node (lf 3309867) (lf 1044936278686892054) (lf 3309867) (lf 3309867))) (node (node (lf 86871553228934) (lf 5771788312) (lf 86871553228934) (lf 86871553228934)) (node (lf 4765294659) (lf 1026940568519524438) (lf 4765294659) (lf 4765294659)) (node (lf 1908841) (lf 1071978764957499486) (lf 1908841) (lf 1908841)) (node (lf 3318163) (lf 1071953479344177188) (lf 3318163) (lf 3318163))) (node (node (lf 87045020344130017658339344) (lf 85769020932124) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 927853687049044106) (lf 138004682096648) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2023651) (lf 127555160834056) (lf 2023651) (lf 2023651)) (node (lf 105562444922904) (lf 1071971072872398928) (lf 105562444922904) (lf 105562444922904)))) (node (node (node (lf 4630618117) (lf 136347495333899) (lf 4630618117) (lf 4630618117)) (node (lf 164929764360204) (lf 1008918473160097844) (lf 164929764360204) (lf 164929764360204)) (node (lf 1794139) (lf 1130496975696117792) (lf 1794139) (lf 1794139)) (node (lf 3482023) (lf 1071938082556821524) (lf 3482023) (lf 3482023))) (node (node (lf 1140957193) (lf 136348502523990) (lf 1140957193) (lf 1140957193)) (node (lf 1414164371814629402) (lf 1116998268757901376) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15369789635) (lf 122057602801758) (lf 15369789635) (lf 15369789635)) (node (lf 3522875) (lf 882796790993436698) (lf 3522875) (lf 3522875))) (node (node (lf 1286173) (lf 1008911876090232856) (lf 1286173) (lf 1286173)) (node (lf 11953868503918561476612) (lf 9150612001129799385178) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1630363545429098570) (lf 747678904554258440) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3457387) (lf 891813892429758502) (lf 3457387) (lf 3457387))) (node (node (lf 1008911880453062800) (lf 1008892084881096732) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 121509793849485) (lf 1130517865075179532) (lf 121509793849485) (lf 121509793849485)) (node (lf 2023543) (lf 122060286967816) (lf 2023543) (lf 2023543)) (lf 136347495104523))) (node (node (node (lf 1368199) (lf 102261695397899) (lf 1368199) (lf 1368199)) (node (lf 8707709974640019669132) (lf 1008926169741606964) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14832853149) (lf 1130494776941264932) (lf 14832853149) (lf 14832853149)) (node (lf 3293455) (lf 7305658332095684329492) (lf 3293455) (lf 3293455))) (node (node (lf 1812127763) (lf 1117015862219309152) (lf 1812127763) (lf 1812127763)) (node (lf 1564735) (lf 1116998268758081600) (lf 1564735) (lf 1564735)) (node (lf 9003074085041039229124) (lf 1130511271360757822) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3211591) (lf 828752502127362080) (lf 3211591) (lf 3211591))) (node (node (lf 990879889489035404) (lf 119852807929880) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 98531217821735768159698950) (lf 137999716098084) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 909359) (lf 1044917583901540360) (lf 909359) (lf 909359)) (node (lf 3424633) (lf 107764488994884) (lf 3424633) (lf 3424633))) (node (node (lf 15235113123) (lf 864785690750517292) (lf 15235113123) (lf 15235113123)) (node (lf 5302214727) (lf 1103489670777962516) (lf 5302214727) (lf 5302214727)) (node (lf 141303956185273) (lf 8191020978444014092300) (lf 141303956185273) (lf 141303956185273)) (lf 85771235786780)))) (node (node (node (node (lf 548875) (lf 1008900883859898412) (lf 548875) (lf 548875)) (node (lf 10847144907794593103878) (lf 1026915279752052780) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5436448785) (lf 1130511268676403222) (lf 5436448785) (lf 5436448785)) (node (lf 2007229) (lf 792724803277864972) (lf 2007229) (lf 2007229))) (node (node (lf 95118293082253) (lf 1116998269764829248) (lf 95118293082253) (lf 95118293082253)) (node (lf 1466515) (lf 1008908577555513402) (lf 1466515) (lf 1466515)) (node (lf 53332689952801) (lf 1130512369261789222) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178785) (lf 828752501456273430) (lf 3178785) (lf 3178785))) (node (node (lf 10470203538) (lf 1116978477548142616) (lf 10470203538) (lf 10470203538)) (node (lf 106115691323553) (lf 1117012562409111636) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407143526567) (lf 936859781019861066) (lf 131407143526567) (lf 131407143526567)) (node (lf 3490133) (lf 792724804888477732) (lf 3490133) (lf 3490133))) (node (node (lf 14966579351) (lf 774704903452196892) (lf 14966579351) (lf 14966579351)) (node (lf 58829174317131) (lf 16845766664) (lf 58829174317131) (lf 58829174317131)) (node (lf 974931) (lf 101166210138120) (lf 974931) (lf 974931)) (node (lf 123154362793995) (lf 1044939579503476798) (lf 123154362793995) (lf 123154362793995)))) (node (node (node (lf 1597579) (lf 9060401204) (lf 1597579) (lf 1597579)) (node (lf 90068884532267569981440010) (lf 102261695397940) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14698569875) (lf 138001997414426) (lf 14698569875) (lf 14698569875)) (node (lf 141303889002688) (lf 6124994653782087483412) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 81605370723245044590002182) (lf 125351037141003) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16577257623) (lf 9150620990736868098106) (lf 16577257623) (lf 16577257623)) (node (lf 141302345441441) (lf 16845832368) (lf 141302345441441) (lf 141302345441441)) (node (lf 3522861) (lf 999917874599149590) (lf 3522861) (lf 3522861))) (node (node (lf 18143619751945) (lf 126450682724376) (lf 18143619751945) (lf 18143619751945)) (node (lf 6644392003) (lf 1035951066443415638) (lf 6644392003) (lf 6644392003)) (node (lf 860263) (lf 666609712007053320) (lf 860263) (lf 860263)) (node (lf 3490145) (lf 999900283352629284) (lf 3490145) (lf 3490145))) (node (node (lf 106113677910173) (lf 9150422815860589019164) (lf 106113677910173) (lf 106113677910173)) (node (lf 1679437) (lf 137998104739852) (lf 1679437) (lf 1679437)) (node (lf 2056403) (lf 111063023042568) (lf 2056403) (lf 2056403)) (node (lf 5637341195) (lf 1071978769453793374) (lf 5637341195) (lf 5637341195)))) (node (node (node (lf 11074117765) (lf 918836583665713163) (lf 11074117765) (lf 11074117765)) (node (lf 95119232770189) (lf 119852807913524) (lf 95119232770189) (lf 95119232770189)) (node (lf 1558297154224275482) (lf 1130507970812559392) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227913) (lf 792721505279803412) (lf 3227913) (lf 3227913))) (node (node (lf 5435957257) (lf 1035947770123173978) (lf 5435957257) (lf 5435957257)) (node (lf 105015911276715) (lf 105560230510656) (lf 105015911276715) (lf 105015911276715)) (node (lf 1035953273856082082) (lf 134706147754094) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3375425) (lf 1071947978161569818) (lf 3375425) (lf 3375425))) (node (node (lf 18143888187405) (lf 1116998268757737496) (lf 18143888187405) (lf 18143888187405)) (node (lf 15369543875) (lf 1026943867457142880) (lf 15369543875) (lf 15369543875)) (node (lf 13355938164155175485482) (lf 118757188075528) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3375473) (lf 999900283486847014) (lf 3375473) (lf 3375473))) (node (node (lf 3422871587) (lf 1116978477548601372) (lf 3422871587) (lf 3422871587)) (node (lf 130305886822541) (lf 1130485979774369812) (lf 130305886822541) (lf 130305886822541)) (node (lf 974951) (lf 5903624713299868942348) (lf 974951) (lf 974951)) (lf 774704907143184412))) (node (node (node (lf 9739988966106397196292) (lf 1116994970222805003) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7449468971) (lf 1026943867054456884) (lf 7449468971) (lf 7449468971)) (node (lf 1826911) (lf 134702523777060) (lf 1826911) (lf 1826911)) (node (lf 3326229) (lf 882806691967041556) (lf 3326229) (lf 3326229))) (node (node (lf 12013707411) (lf 1117018061242564708) (lf 12013707411) (lf 12013707411)) (node (lf 4362592303) (lf 981896874993303628) (lf 4362592303) (lf 4362592303)) (node (lf 9003074085041038983332) (lf 138003206357054) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3342663) (lf 7674593220167616217120) (lf 3342663) (lf 3342663))) (node (node (lf 8117414157133615890572) (lf 136347495612440) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 14027382981) (lf 138001997799494) (lf 14027382981) (lf 14027382981)) (node (lf 7449927727) (lf 12348243976) (lf 7449927727) (lf 7449927727)) (node (lf 3187075) (lf 14497022128) (lf 3187075) (lf 3187075))) (node (node (lf 6778298403) (lf 1008900880973856812) (lf 6778298403) (lf 6778298403)) (node (lf 7449731143) (lf 1130525562193559572) (lf 7449731143) (lf 7449731143)) (node (lf 9445854497302812229816) (lf 747674506507796492) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 981870486713761803)))) (node (node (node (node (lf 77978150488493595035746308) (lf 94567328989228) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046750245) (lf 8486484153190006341676) (lf 7046750245) (lf 7046750245)) (node (lf 15101206733) (lf 1130517865746268182) (lf 15101206733) (lf 15101206733)) (node (lf 9445858999802391134396) (lf 7453232280287582666764) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 112711552835717) (lf 981896874993221643) (lf 112711552835717) (lf 112711552835717)) (node (lf 1387172460461703188) (lf 1008908577555529786) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 193520556703776) (lf 1130534359494672422) (lf 193520556703776) (lf 193520556703776)) (node (lf 3326241) (lf 101166882144278) (lf 3326241) (lf 3326241))) (node (node (lf 1237015) (lf 981879282806915096) (lf 1237015) (lf 1237015)) (node (lf 106115288670369) (lf 1117015860944044116) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407143297191) (lf 1130525565817438282) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490135) (lf 972868789983297572) (lf 3490135) (lf 3490135))) (node (node (lf 53328528793629) (lf 9150359765465805717532) (lf 53328528793629) (lf 53328528793629)) (node (lf 58829979607107) (lf 138001863180296) (lf 58829979607107) (lf 58829979607107)) (node (lf 679987) (lf 96768432095240) (lf 679987) (lf 679987)) (node (lf 94567060045848) (lf 1044942878038360132) (lf 94567060045848) (lf 94567060045848)))) (node (node (node (lf 7158066364012550996100) (lf 123154362794036) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 837764100167843978) (lf 981890277923356724) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 12544308434414017740820) (lf 138002668584986) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3219847) (lf 972859992816402452) (lf 3219847) (lf 3219847))) (node (node (lf 1695889) (lf 136347495596043) (lf 1695889) (lf 1695889)) (node (lf 1107986675349635222) (lf 8412634137495366893632) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 9445746397716005126304) (lf 138001864065092) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3473717) (lf 765699900402040858) (lf 3473717) (lf 3473717))) (node (node (lf 50029725442067) (lf 981886979388424216) (lf 50029725442067) (lf 50029725442067)) (node (lf 15235326147) (lf 1117019159478976598) (lf 15235326147) (lf 15235326147)) (node (lf 991337) (lf 747674506507681800) (lf 991337) (lf 991337)) (node (lf 3424613) (lf 828755801064947750) (lf 3424613) (lf 3424613))) (node (node (lf 123705863938193) (lf 8412580074508629049372) (lf 123705863938193) (lf 123705863938193)) (node (lf 44535388872717) (lf 1130494775330652172) (lf 44535388872717) (lf 44535388872717)) (node (lf 1728691) (lf 127555697704968) (lf 1728691) (lf 1728691)) (node (lf 119852807421963) (lf 1071975471858434118) (lf 119852807421963) (lf 119852807421963)))) (node (node (node (lf 13221798021) (lf 102263910203450) (lf 13221798021) (lf 13221798021)) (node (lf 130304007577765) (lf 7114227764) (lf 130304007577765) (lf 130304007577765)) (node (lf 122610245066955) (lf 936836691275677728) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195149) (lf 8191075026037589147668) (lf 3195149) (lf 3195149))) (node (node (lf 14026940557) (lf 1117012562409111563) (lf 14026940557) (lf 14026940557)) (node (lf 1126003273486450858) (lf 8486484164185122619456) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 13134604255219359170628) (lf 138002266783818) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3506497) (lf 114361021104154) (lf 3506497) (lf 3506497))) (node (node (lf 1279038238836817932) (lf 1117004865827602456) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 15369543813) (lf 1117015860944126048) (lf 15369543813) (lf 15369543813)) (node (lf 130307430383788) (lf 747680004065902600) (lf 130307430383788) (lf 130307430383788)) (node (lf 3482023) (lf 1071975469710950438) (lf 3482023) (lf 3482023))) (node (node (lf 11208532131) (lf 9150566931048665137180) (lf 11208532131) (lf 11208532131)) (node (lf 8707854109071898132620) (lf 1103472078591655956) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2040055) (lf 792714907673067532) (lf 2040055) (lf 2040055)) (lf 837755301658050588))) (node (node (node (lf 352267) (lf 105562445086784) (lf 352267) (lf 352267)) (node (lf 106114751766673) (lf 1035953265466703924) (lf 106114751766673) (lf 106114751766673)) (node (lf 6376087639) (lf 1130512369127571492) (lf 6376087639) (lf 6376087639)) (node (lf 3277079) (lf 999900282278887444) (lf 3277079) (lf 3277079))) (node (node (lf 945853788350218387) (lf 136347495776267) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 12953575611) (lf 8486529206778466173004) (lf 12953575611) (lf 12953575611)) (node (lf 57731273252903) (lf 1130534361105285182) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342667) (lf 118759068270624) (lf 3342667) (lf 3342667))) (node (node (lf 4228128799) (lf 119853881704472) (lf 4228128799) (lf 4228128799)) (node (lf 15638077639) (lf 137998104625160) (lf 15638077639) (lf 15638077639)) (node (lf 1958094) (lf 101165807435784) (lf 1958094) (lf 1958094)) (node (lf 3416479) (lf 891820490170613828) (lf 3416479) (lf 3416479))) (node (node (lf 6778429477) (lf 864785692227010604) (lf 6778429477) (lf 6778429477)) (node (lf 14966989007) (lf 137998775828502) (lf 14966989007) (lf 14966989007)) (node (lf 2056379) (lf 909804095509053452) (lf 2056379) (lf 2056379)) (lf 1026906483658555403)))) (node (node (node (node (lf 1335429) (lf 102263641554996) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 9150611975841031946284) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 1130534358420930582) (lf 1728595) (lf 1728595)) (node (lf 7449862207) (lf 101166882062348) (lf 7449862207) (lf 7449862207))) (node (node (lf 7527046280383705464964) (lf 1117004865827602439) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819308711) (lf 8265123232001670463546) (lf 12819308711) (lf 12819308711)) (node (lf 141302345490641) (lf 1130507971483648042) (lf 141302345490641) (lf 141302345490641)) (node (lf 3457321) (lf 882806692101259286) (lf 3457321) (lf 3457321))) (node (node (lf 84023517438318590189256710) (lf 102258474123288) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9445602264933595545760) (lf 126450951569492) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 8781695141208057757862) (lf 1071971068376105040) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3473755) (lf 891809494249029668) (lf 3473755) (lf 3473755))) (node (node (lf 53328528777233) (lf 981870486713958428) (lf 53328528777233) (lf 53328528777233)) (node (lf 99740291233317385788735498) (lf 16443441160) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2007267) (lf 104465416306696) (lf 2007267) (lf 2007267)) (node (lf 102263641554968) (lf 936859785516154954) (lf 102263641554968) (lf 102263641554968)))) (node (node (node (lf 2483101701) (lf 126452897726516) (lf 2483101701) (lf 2483101701)) (node (lf 1351104630041640972) (lf 105560230330420) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 12618104422856248672326) (lf 138004682096666) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3293443) (lf 738671705165348884) (lf 3293443) (lf 3293443))) (node (node (lf 1695879) (lf 123154362794070) (lf 1695879) (lf 1695879)) (node (lf 16644571321) (lf 1008911876090396736) (lf 16644571321) (lf 16644571321)) (node (lf 7181475939) (lf 138002266718282) (lf 7181475939) (lf 7181475939)) (node (lf 3391803) (lf 747687700647411738) (lf 3391803) (lf 3391803))) (node (node (lf 85231410240267290920763402) (lf 918839882200645656) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14161633475) (lf 1008926170412744794) (lf 14161633475) (lf 14161633475)) (node (lf 16712016101) (lf 675621309442588680) (lf 16712016101) (lf 16712016101)) (node (lf 3359079) (lf 1044931881714122790) (lf 3359079) (lf 3359079))) (node (node (lf 1008894837821505680) (lf 8043699236229295472668) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 114912724082885) (lf 138001058463756) (lf 114912724082885) (lf 114912724082885)) (node (lf 958549) (lf 999907975236206600) (lf 958549) (lf 958549)) (lf 9060565016))) (node (node (node (lf 188423) (lf 1008908580441292858) (lf 188423) (lf 188423)) (node (lf 6936768500368374268044) (lf 125351037157428) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1126020867820241098) (lf 1130525562998865952) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3162383) (lf 828752501322055700) (lf 3162383) (lf 3162383))) (node (node (lf 936845490254913676) (lf 123154362876000) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 12685107357) (lf 8486511185782886891584) (lf 12685107357) (lf 12685107357)) (node (lf 125909316706469) (lf 134705745166440) (lf 125909316706469) (lf 125909316706469)) (node (lf 3195205) (lf 127555697704986) (lf 3195205) (lf 3195205))) (node (node (lf 121506840682637) (lf 125351037141016) (lf 121506840682637) (lf 121506840682637)) (node (lf 56630687883331) (lf 1117019159479009382) (lf 56630687883331) (lf 56630687883331)) (node (lf 909415) (lf 909809593067159560) (lf 909415) (lf 909415)) (node (lf 3424627) (lf 909823893161197610) (lf 3424627) (lf 3424627))) (node (node (lf 11476983971) (lf 1035913683316555804) (lf 11476983971) (lf 11476983971)) (node (lf 5436465227) (lf 134702523645972) (lf 5436465227) (lf 5436465227)) (node (lf 1693419988264583272) (lf 7305577262904345001996) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 864776899690758172))) (node (node (node (lf 1663115) (lf 105562445103168) (lf 1663115) (lf 1663115)) (node (lf 105564995944592) (lf 136347495776308) (lf 105564995944592) (lf 105564995944592)) (node (lf 123710025195679) (lf 1130496976098770982) (lf 123710025195679) (lf 123710025195679)) (node (lf 3195163) (lf 747680004065935382) (lf 3195163) (lf 3195163))) (node (node (lf 46731190542357) (lf 864776894657298456) (lf 46731190542357) (lf 46731190542357)) (node (lf 105565935583390) (lf 119852807929940) (lf 105565935583390) (lf 105565935583390)) (node (lf 108203214782563847118798918) (lf 1130514570432561222) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3178833) (lf 936849888300892192) (lf 3178833) (lf 3178833))) (node (node (lf 6375596059) (lf 1117015860944044056) (lf 6375596059) (lf 6375596059)) (node (lf 15638143173) (lf 16844537864) (lf 15638143173) (lf 15638143173)) (node (lf 202317522337872) (lf 765702099425329160) (lf 202317522337872) (lf 202317522337872)) (node (lf 3539325) (lf 1044943977013116998) (lf 3539325) (lf 3539325))) (node (node (lf 94569074278532) (lf 9150449846254446313516) (lf 94569074278532) (lf 94569074278532)) (node (lf 16040714443) (lf 1130493676490096662) (lf 16040714443) (lf 16040714443)) (node (lf 2056413) (lf 6272613637970259607564) (lf 2056413) (lf 2056413)) (lf 94561490010123))))) (node (node (node (node (node (lf 155653) (lf 864785695783780396) (lf 155653) (lf 155653)) (node (lf 125355869642884) (lf 1026915279752036396) (lf 125355869642884) (lf 125355869642884)) (node (lf 1712209) (lf 134702523662358) (lf 1712209) (lf 1712209)) (node (lf 2105533) (lf 828752500785184780) (lf 2105533) (lf 2105533))) (node (node (lf 80999653353768227677749252) (lf 1035933476472012864) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3557187603) (lf 918836585679126586) (lf 3557187603) (lf 3557187603)) (node (lf 123160269275294) (lf 138001058676774) (lf 123160269275294) (lf 123160269275294)) (node (lf 3473693) (lf 8191075027137100775446) (lf 3473693) (lf 3473693))) (node (node (lf 83418980840614172431630340) (lf 1026906483658555416) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 106115691421857) (lf 1008926169741606996) (lf 106115691421857) (lf 106115691421857)) (node (lf 135805324288167) (lf 1130525565549002822) (lf 135805324288167) (lf 135805324288167)) (node (lf 3391829) (lf 8191246169420499304480) (lf 3391829) (lf 3391829))) (node (node (lf 12819112095) (lf 136347495776280) (lf 12819112095) (lf 12819112095)) (node (lf 127557846040772) (lf 137999849668616) (lf 127557846040772) (lf 127557846040772)) (node (lf 958563) (lf 118758261948424) (lf 958563) (lf 958563)) (node (lf 3473791) (lf 1044957171152650334) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1597575) (lf 9060384820) (lf 1597575) (lf 1597575)) (node (lf 90067113590792198824411146) (lf 981886979388424244) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6107586627) (lf 16845766682) (lf 6107586627) (lf 6107586627)) (node (lf 17249018081) (lf 936849886958714892) (lf 17249018081) (lf 17249018081))) (node (node (lf 647185) (lf 119852807913483) (lf 647185) (lf 647185)) (node (lf 12819259543) (lf 1026922976736215098) (lf 12819259543) (lf 12819259543)) (node (lf 123709890896033) (lf 1130525563669954602) (lf 123709890896033) (lf 123709890896033)) (node (lf 3375405) (lf 8781532967083465801750) (lf 3375405) (lf 3375405))) (node (node (lf 18143619768341) (lf 119852807651352) (lf 18143619768341) (lf 18143619768341)) (node (lf 5033730115) (lf 119853881704534) (lf 5033730115) (lf 5033730115)) (node (lf 7047274597) (lf 1130534363252768862) (lf 7047274597) (lf 7047274597)) (node (lf 3375457) (lf 882806693040783396) (lf 3375457) (lf 3375457))) (node (node (lf 87046200935750735069642768) (lf 1116978477548339228) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 981897982156300426) (lf 1103463281961631756) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2023635) (lf 130853695766536) (lf 2023635) (lf 2023635)) (node (lf 112159246352408) (lf 122060287705182) (lf 112159246352408) (lf 112159246352408)))) (node (node (node (lf 4630683653) (lf 136348770959412) (lf 4630683653) (lf 4630683653)) (node (lf 97318390292645) (lf 1035940071326974004) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232909840411) (lf 138000521756704) (lf 52232909840411) (lf 52232909840411)) (node (lf 3383707) (lf 6051252713483388846100) (lf 3383707) (lf 3383707))) (node (node (lf 2214731789) (lf 136348770959446) (lf 2214731789) (lf 2214731789)) (node (lf 1414164371814563866) (lf 981890277923536960) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15369789603) (lf 138003608895582) (lf 15369789603) (lf 15369789603)) (node (lf 3277119) (lf 891803990382395418) (lf 3277119) (lf 3277119))) (node (node (lf 18143888236565) (lf 1026926274868150296) (lf 18143888236565) (lf 18143888236565)) (node (lf 11953940561512599404548) (lf 1035947768177016922) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1630363545429098538) (lf 96766955520008) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3506539) (lf 909828290939273254) (lf 3506539) (lf 3506539))) (node (node (lf 1335331) (lf 1026906483659014172) (lf 1335331) (lf 1335331)) (node (lf 130305886871693) (lf 1130525561656688652) (lf 130305886871693) (lf 130305886871693)) (node (lf 991351) (lf 1071978764487606280) (lf 991351) (lf 991351)) (lf 136348770959384))) (node (node (node (lf 1630343) (lf 102263910383674) (lf 1630343) (lf 1630343)) (node (lf 8707709976289488437388) (lf 1026940568519524404) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15101305037) (lf 1130496975964553252) (lf 15101305037) (lf 15101305037)) (node (lf 3326223) (lf 7453232284685629177876) (lf 3326223) (lf 3326223))) (node (node (lf 3422773267) (lf 1035953267949748324) (lf 3422773267) (lf 3422773267)) (node (lf 35738356244527) (lf 1008918473160163404) (lf 35738356244527) (lf 35738356244527)) (node (lf 9003074085041039229092) (lf 1130512370872401982) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3227975) (lf 972867690203217952) (lf 3227975) (lf 3227975))) (node (node (lf 990895282853224596) (lf 123151745466392) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 15503777987) (lf 137999850315814) (lf 15503777987) (lf 15503777987)) (node (lf 7449960551) (lf 87963077918728) (lf 7449960551) (lf 7449960551)) (node (lf 3449251) (lf 108864000622662) (lf 3449251) (lf 3449251))) (node (node (lf 8338730055520019054755) (lf 94563637559340) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6375989323) (lf 1130512368053829652) (lf 6375989323) (lf 6375989323)) (node (lf 136904835801273) (lf 8559955859918876213260) (lf 136904835801273) (lf 136904835801273)) (lf 85770967367708)))) (node (node (node (node (lf 286739) (lf 1026915282369413164) (lf 286739) (lf 286739)) (node (lf 15503515811) (lf 1035922479141011500) (lf 15503515811) (lf 15503515811)) (node (lf 12396644407632502292496) (lf 1130512368188047382) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1941725) (lf 828753600296828940) (lf 1941725) (lf 1941725))) (node (node (lf 112710479126669) (lf 1116998268757737483) (lf 112710479126669) (lf 112710479126669)) (node (lf 12550824099) (lf 1035930175722389562) (lf 12550824099) (lf 12550824099)) (node (lf 193520556818512) (lf 1130514568285077542) (lf 193520556818512) (lf 193520556818512)) (node (lf 3211553) (lf 972867689532129302) (lf 3211553) (lf 3211553))) (node (node (lf 10000416900) (lf 94561490010136) (lf 10000416900) (lf 10000416900)) (node (lf 141300197744801) (lf 1026943867054456916) (lf 141300197744801) (lf 141300197744801)) (node (lf 127008828350631) (lf 1130517869235929162) (lf 127008828350631) (lf 127008828350631)) (node (lf 3539285) (lf 828753601907441700) (lf 3539285) (lf 3539285))) (node (node (lf 14966841503) (lf 8043555121041219354652) (lf 14966841503) (lf 14966841503)) (node (lf 50032947060803) (lf 16443179016) (lf 50032947060803) (lf 50032947060803)) (node (lf 974899) (lf 855775192826560520) (lf 974899) (lf 974899)) (node (lf 85770966892568) (lf 909834889216999492) (lf 85770966892568) (lf 85770966892568)))) (node (node (node (lf 1335443) (lf 5771788299) (lf 1335443) (lf 1335443)) (node (lf 102815948431523) (lf 1116994970222805044) (lf 102815948431523) (lf 102815948431523)) (node (lf 119860928987282) (lf 111058526748698) (lf 119860928987282) (lf 119860928987282)) (node (lf 3162371) (lf 6272568606372032331796) (lf 3162371) (lf 3162371))) (node (node (lf 1187979) (lf 126450682986507) (lf 1187979) (lf 1187979)) (node (lf 855785096216887446) (lf 1116994970223198266) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 141302345375905) (lf 134702926528574) (lf 141302345375905) (lf 141302345375905)) (node (lf 3375413) (lf 1071975468637208598) (lf 3375413) (lf 3375413))) (node (node (lf 1261025489527685140) (lf 7113965592) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 13356277955) (lf 1117015860944044118) (lf 13356277955) (lf 13356277955)) (node (lf 8121032805) (lf 675616911396012040) (lf 8121032805) (lf 8121032805)) (node (lf 3514795) (lf 1044936279626416164) (lf 3514795) (lf 3514795))) (node (node (lf 123705863954589) (lf 864776895999770652) (lf 123705863954589) (lf 123705863954589)) (node (lf 44535388921925) (lf 1130491476795719692) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056371) (lf 114361557975048) (lf 2056371) (lf 2056371)) (node (lf 9328820248) (lf 1071984267011932264) (lf 9328820248) (lf 9328820248)))) (node (node (node (lf 13221601413) (lf 918836587893719098) (lf 13221601413) (lf 13221601413)) (node (lf 130303739125901) (lf 123151745450036) (lf 130303739125901) (lf 130303739125901)) (node (lf 1558297154224209946) (lf 1130511269347491872) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3260681) (lf 828750302298767380) (lf 3260681) (lf 3260681))) (node (node (lf 5436088337) (lf 1035947770391609434) (lf 5436088337) (lf 5436088337)) (node (lf 9224227824150620029098) (lf 1116998268757917760) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876069) (lf 138004682637422) (lf 1876069) (lf 1876069)) (node (lf 3408193) (lf 936842186350477338) (lf 3408193) (lf 3408193))) (node (node (lf 10477894764999764770828) (lf 112155823800344) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 125907840311491) (lf 9150612004428334268512) (lf 125907840311491) (lf 125907840311491)) (node (lf 15906676941) (lf 999880487445102600) (lf 15906676941) (lf 15906676941)) (node (lf 3408241) (lf 1044936279760633894) (lf 3408241) (lf 3408241))) (node (node (lf 6644097059) (lf 1116978477548617756) (lf 6644097059) (lf 6644097059)) (node (lf 8707854109071898132676) (lf 134700106727444) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 974935) (lf 6051198665889813790732) (lf 974935) (lf 974935)) (lf 85770967089180))) (node (node (node (lf 1138699) (lf 1116994971498381370) (lf 1138699) (lf 1138699)) (node (lf 4228243495) (lf 1035951066443415604) (lf 4228243495) (lf 4228243495)) (node (lf 53332690034775) (lf 138001058660388) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162391) (lf 891813891221798932) (lf 3162391) (lf 3162391))) (node (node (lf 14161191059) (lf 126450951569419) (lf 14161191059) (lf 14161191059)) (node (lf 4228341807) (lf 1117004865827684428) (lf 4228341807) (lf 4228341807)) (node (lf 1892455) (lf 1130525565012131902) (lf 1892455) (lf 1892455)) (node (lf 3162443) (lf 972868789714862112) (lf 3162443) (lf 3162443))) (node (node (lf 1302559) (lf 1008926169741606936) (lf 1302559) (lf 1302559)) (node (lf 14564253893) (lf 138002668888144) (lf 14564253893) (lf 14564253893)) (node (lf 16040902862) (lf 130849265893384) (lf 16040902862) (lf 16040902862)) (node (lf 3219847) (lf 122058140155998) (lf 3219847) (lf 3219847))) (node (node (lf 55528894275619) (lf 1116987273641361452) (lf 55528894275619) (lf 55528894275619)) (node (lf 7449862223) (lf 1103509461987557396) (lf 7449862223) (lf 7449862223)) (node (lf 9187586568371679461560) (lf 765688905285713932) (lf 9187586568371679461560) (lf 9187586568371679461560)) (lf 981870490002604060)))) (node (node (node (node (lf 1106053) (lf 1116987273641295879) (lf 1106053) (lf 1106053)) (node (lf 7046750217) (lf 9150566939844758159404) (lf 7046750217) (lf 7046750217)) (node (lf 14027432081) (lf 134704671146006) (lf 14027432081) (lf 14027432081)) (node (lf 7986864223) (lf 792727002301153292) (lf 7986864223) (lf 7986864223))) (node (node (lf 112711552966797) (lf 1008918473160097803) (lf 112711552966797) (lf 112711552966797)) (node (lf 11363716796102272647188) (lf 1035930175722405946) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 123710025212113) (lf 134701986955306) (lf 123710025212113) (lf 123710025212113)) (node (lf 3227943) (lf 891809493309505558) (lf 3227943) (lf 3227943))) (node (node (lf 17044108140563) (lf 1008900880973791256) (lf 17044108140563) (lf 17044108140563)) (node (lf 141300197695665) (lf 1035953265466703956) (lf 141300197695665) (lf 141300197695665)) (node (lf 135805189808295) (lf 1130534361910591562) (lf 135805189808295) (lf 135805189808295)) (node (lf 3359067) (lf 792727003911766052) (lf 3359067) (lf 3359067))) (node (node (lf 35736342732825) (lf 864776894657495068) (lf 35736342732825) (lf 35736342732825)) (node (lf 99739700883462732043010058) (lf 138001997414408) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13651122103079349665842) (lf 891806189405683720) (lf 13651122103079349665842) (lf 13651122103079349665842)) (node (lf 94560952975371) (lf 999907981276201030) (lf 94560952975371) (lf 94560952975371)))) (node (node (node (lf 1089541) (lf 123154631229492) (lf 1089541) (lf 1089541)) (node (lf 102266058326154) (lf 1008911876090232884) (lf 102266058326154) (lf 102266058326154)) (node (lf 52232641470535) (lf 16846094362) (lf 52232641470535) (lf 52232641470535)) (node (lf 3227907) (lf 8191029990041315360788) (lf 3227907) (lf 3227907))) (node (node (lf 1302667) (lf 136348770959444) (lf 1302667) (lf 1302667)) (node (lf 1107989974287171734) (lf 9150503900445091135552) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 9445746396616225063072) (lf 134703463399494) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3506485) (lf 96767760924698) (lf 3506485) (lf 3506485))) (node (node (lf 50031738724379) (lf 1008908577555300376) (lf 50031738724379) (lf 50031738724379)) (node (lf 13624729795) (lf 136347495776342) (lf 13624729795) (lf 13624729795)) (node (lf 136904835916005) (lf 96766418583560) (lf 136904835916005) (lf 136904835916005)) (node (lf 3457381) (lf 101166882275366) (lf 3457381) (lf 3457381))) (node (node (lf 123708011454621) (lf 8486367050803601473564) (lf 123708011454621) (lf 123708011454621)) (node (lf 1495239061920104516) (lf 1130496974353940492) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 9224480056518695862450) (lf 130854232637448) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 123154362794008) (lf 8781650092559614853200) (lf 123154362794008) (lf 123154362794008)))) (node (node (node (lf 882795696851353733) (lf 102263910219834) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 130304007577741) (lf 136347495596084) (lf 130304007577741) (lf 130304007577741)) (node (lf 9224371956933029675210) (lf 1130517866417356832) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3244301) (lf 8560009907512451268628) (lf 3244301) (lf 3244301))) (node (node (lf 11879587985) (lf 1117012563684425818) (lf 11879587985) (lf 11879587985)) (node (lf 1126004372998078634) (lf 981890278997311552) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 13134604255219359170596) (lf 138002669437008) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3522881) (lf 130853695766554) (lf 3522881) (lf 3522881))) (node (node (lf 88521223348365) (lf 5772050456) (lf 88521223348365) (lf 88521223348365)) (node (lf 125907840311429) (lf 1035953265735155812) (lf 125907840311429) (lf 125907840311429)) (node (lf 1957999) (lf 96767089754120) (lf 1957999) (lf 1957999)) (node (lf 3539313) (lf 101166882308138) (lf 3539313) (lf 3539313))) (node (node (lf 11476967587) (lf 8412724189696705167388) (lf 11476967587) (lf 11476967587)) (node (lf 8707854107422429315212) (lf 1103473178103300116) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023655) (lf 828743704692031500) (lf 2023655) (lf 2023655)) (lf 837755296490422283))) (node (node (node (lf 614411) (lf 105558888153095) (lf 614411) (lf 614411)) (node (lf 105564995944592) (lf 1117018059967332404) (lf 105564995944592) (lf 105564995944592)) (node (lf 6376054863) (lf 1130514568150859812) (lf 6376054863) (lf 6376054863)) (node (lf 3326231) (lf 1044936278552674324) (lf 3326231) (lf 3326231))) (node (node (lf 1220629) (lf 136348770959466) (lf 1220629) (lf 1220629)) (node (lf 106115691405471) (lf 9150611993433217990732) (lf 106115691405471) (lf 106115691405471)) (node (lf 56631493189671) (lf 1130512371275055172) (lf 56631493189671) (lf 56631493189671)) (node (lf 3375437) (lf 1044931881311469600) (lf 3375437) (lf 3375437))) (node (node (lf 6375612447) (lf 1117012562409111576) (lf 6375612447) (lf 6375612447)) (node (lf 15638143175) (lf 134700106678280) (lf 15638143175) (lf 15638143175)) (node (lf 16040902862) (lf 118757993480200) (lf 16040902862) (lf 16040902862)) (node (lf 3441021) (lf 936857585956028486) (lf 3441021) (lf 3441021))) (node (node (lf 55528894341157) (lf 8043645201829859950636) (lf 55528894341157) (lf 55528894341157)) (node (lf 16040730831) (lf 1103469879702585366) (lf 16040730831) (lf 16040730831)) (node (lf 3113076) (lf 999876089398640652) (lf 3113076) (lf 3113076)) (lf 85769020735499)))) (node (node (node (node (lf 1597573) (lf 102258474123275) (lf 1597573) (lf 1597573)) (node (lf 58826892337187) (lf 9150620983040286703660) (lf 58826892337187) (lf 58826892337187)) (node (lf 5839167571) (lf 137999446966298) (lf 5839167571) (lf 5839167571)) (node (lf 210014640652382) (lf 1044931879969292300) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 7527046286980976582794) (lf 1117004865827602443) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12819308695) (lf 8412697184591615311930) (lf 12819308695) (lf 12819308695)) (node (lf 123710025113761) (lf 1130511270018580522) (lf 123710025113761) (lf 123710025113761)) (node (lf 3195179) (lf 936849887629803542) (lf 3195179) (lf 3195179))) (node (node (lf 10256777031044749778950) (lf 105557411659800) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 9445602264933595480224) (lf 1117019159478976596) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 9076843046387410583718) (lf 1130534362313244752) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3490139) (lf 909823892758544420) (lf 3490139) (lf 3490139))) (node (node (lf 53330676293661) (lf 1008892084880834588) (lf 53330676293661) (lf 53330676293661)) (node (lf 120410416455883) (lf 138003608223752) (lf 120410416455883) (lf 120410416455883)) (node (lf 2007251) (lf 108863462883336) (lf 2007251) (lf 2007251)) (node (lf 102258473893899) (lf 1044946176573243466) (lf 102258473893899) (lf 102258473893899)))) (node (node (node (lf 4630585349) (lf 126453166161972) (lf 4630585349) (lf 4630585349)) (node (lf 164929764409380) (lf 1116998268757737524) (lf 164929764409380) (lf 164929764409380)) (node (lf 12618104422856248672278) (lf 1103472079396962336) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3318163) (lf 747678904554307604) (lf 3318163) (lf 3318163))) (node (node (lf 1695903) (lf 123151745466379) (lf 1695903) (lf 1695903)) (node (lf 1531963) (lf 1026926274868314176) (lf 1531963) (lf 1531963)) (node (lf 7181492323) (lf 134704134488144) (lf 7181492323) (lf 7181492323)) (node (lf 3440955) (lf 96768029392922) (lf 3440955) (lf 3440955))) (node (node (lf 85232590831888008332066826) (lf 105558753935384) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15235375299) (lf 9150593986731289870426) (lf 15235375299) (lf 15235375299)) (node (lf 136355080093924) (lf 81365605449736) (lf 136355080093924) (lf 136355080093924)) (node (lf 3359083) (lf 1071953479478394918) (lf 3359083) (lf 3359083))) (node (node (lf 1008911880453079196) (lf 9150503880653881835548) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 121510062301387) (lf 1130507969470382092) (lf 121510062301387) (lf 121510062301387)) (node (lf 958517) (lf 1071965570347876360) (lf 958517) (lf 958517)) (lf 7113736203))) (node (node (node (lf 319495) (lf 1026922978950807610) (lf 319495) (lf 319495)) (node (lf 8707709976289488486564) (lf 126450683002932) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1126021967331868874) (lf 1044923082332766240) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3211535) (lf 6272640663966070390804) (lf 3211535) (lf 3211535))) (node (node (lf 1204243) (lf 123152416636939) (lf 1204243) (lf 1204243)) (node (lf 12953559213) (lf 8486529200181396406336) (lf 12953559213) (lf 12953559213)) (node (lf 130307766132901) (lf 138004280049768) (lf 130307766132901) (lf 130307766132901)) (node (lf 3227973) (lf 936853181466918938) (lf 3227973) (lf 3227973))) (node (node (lf 103914386137229) (lf 126450682986520) (lf 103914386137229) (lf 103914386137229)) (node (lf 12027664488512300269574) (lf 137998105485324) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7449927759) (lf 936831191234035720) (lf 7449927759) (lf 7449927759)) (node (lf 3252619) (lf 1044931881982558250) (lf 3252619) (lf 3252619))) (node (node (lf 12013854883) (lf 9150620974244193681436) (lf 12013854883) (lf 12013854883)) (node (lf 5436465223) (lf 138001058529300) (lf 5436465223) (lf 5436465223)) (node (lf 206716307161204) (lf 7453151215494289850380) (lf 206716307161204) (lf 206716307161204)) (lf 918820090991050763))) (node (node (node (lf 1155085) (lf 981890277923356683) (lf 1155085) (lf 1155085)) (node (lf 12886352016) (lf 864793388808405050) (lf 12886352016) (lf 12886352016)) (node (lf 123160269373646) (lf 134701986922534) (lf 123160269373646) (lf 123160269373646)) (node (lf 3244315) (lf 6125039690877872898070) (lf 3244315) (lf 3244315))) (node (node (lf 46732801155093) (lf 85767544340504) (lf 46732801155093) (lf 46732801155093)) (node (lf 1581121) (lf 123151745466452) (lf 1581121) (lf 1581121)) (node (lf 131407277777123) (lf 936857581996605510) (lf 131407277777123) (lf 131407277777123)) (node (lf 3211601) (lf 999900283084193824) (lf 3211601) (lf 3211601))) (node (node (lf 4228112407) (lf 1035953265466703896) (lf 4228112407) (lf 4228112407)) (node (lf 15638143185) (lf 134700912082952) (lf 15638143185) (lf 15638143185)) (node (lf 24696963176) (lf 96768029392904) (lf 24696963176) (lf 24696963176)) (node (lf 3359103) (lf 1071965574777389126) (lf 3359103) (lf 3359103))) (node (node (lf 125355869642914) (lf 9150503889449974857772) (lf 125355869642914) (lf 125355869642914)) (node (lf 14966972615) (lf 1130494776001740822) (lf 14966972615) (lf 14966972615)) (node (lf 2056381) (lf 792721504742932492) (lf 2056381) (lf 2056381)) (lf 94567328546860))))) (node (node (node (node (node (lf 548869) (lf 94563637493771) (lf 548869) (lf 548869)) (node (lf 1368103) (lf 1116987273641623596) (lf 1368103) (lf 1368103)) (node (lf 5436465229) (lf 138001058545686) (lf 5436465229) (lf 5436465229)) (node (lf 2007277) (lf 7231862344203410636812) (lf 2007277) (lf 2007277))) (node (node (lf 81000833945388945089052676) (lf 1035933476740448320) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1532083) (lf 9150503897146556252218) (lf 1532083) (lf 1532083)) (node (lf 122610177917086) (lf 1130507971215212582) (lf 122610177917086) (lf 122610177917086)) (node (lf 3490077) (lf 8560009908611962896406) (lf 3490077) (lf 3490077))) (node (node (lf 85771907383428) (lf 1035913683047514136) (lf 85771907383428) (lf 85771907383428)) (node (lf 106115691389105) (lf 1026940568519524436) (lf 106115691389105) (lf 106115691389105)) (node (lf 128108608413863) (lf 1130531063107223622) (lf 128108608413863) (lf 128108608413863)) (node (lf 3424597) (lf 8560226086891635212320) (lf 3424597) (lf 3424597))) (node (node (lf 14966595743) (lf 774704901304713244) (lf 14966595743) (lf 14966595743)) (node (lf 1663051) (lf 138000118136840) (lf 1663051) (lf 1663051)) (node (lf 958547) (lf 765703198936973320) (lf 958547) (lf 958547)) (node (lf 3506559) (lf 1071984266475061352) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1204363) (lf 5637570571) (lf 1204363) (lf 1204363)) (node (lf 90068884478223274941366282) (lf 1008908577555300404) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6107586579) (lf 16845832218) (lf 6107586579) (lf 6107586579)) (node (lf 17249018049) (lf 1044936278015803404) (lf 17249018049) (lf 17249018049))) (node (node (lf 385055) (lf 123154362794068) (lf 385055) (lf 385055)) (node (lf 12013854871) (lf 9150611983537613340730) (lf 12013854871) (lf 12013854871)) (node (lf 141302345441489) (lf 1130534359763107882) (lf 141302345441489) (lf 141302345441489)) (node (lf 3391789) (lf 8191246163922941165590) (lf 3391789) (lf 3391789))) (node (node (lf 13745439023113) (lf 123151745187864) (lf 13745439023113) (lf 13745439023113)) (node (lf 5033746499) (lf 1117012562409111638) (lf 5033746499) (lf 5033746499)) (node (lf 7047274597) (lf 1103512766159634536) (lf 7047274597) (lf 7047274597)) (node (lf 3408225) (lf 891813892295540772) (lf 3408225) (lf 3408225))) (node (node (lf 87046201075363972919820304) (lf 8043618171436002656284) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 981896882577490058) (lf 1130484879725854732) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2023603) (lf 107764488110088) (lf 2023603) (lf 2023603)) (node (lf 112155286503435) (lf 130856380727406) (lf 112155286503435) (lf 112155286503435)))) (node (node (node (lf 4630814725) (lf 864793387331960843) (lf 4630814725) (lf 4630814725)) (node (lf 97318390292621) (lf 1117004865827602484) (lf 97318390292621) (lf 97318390292621)) (node (lf 50033349713947) (lf 134702523744288) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178761) (lf 6125039689778361270292) (lf 3178761) (lf 3178761))) (node (node (lf 5435957261) (lf 1008926169741606923) (lf 5435957261) (lf 5435957261)) (node (lf 1414162721943142426) (lf 1026926274868330560) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15504007363) (lf 134705745100904) (lf 15504007363) (lf 15504007363)) (node (lf 3309887) (lf 909818389160312858) (lf 3309887) (lf 3309887))) (node (node (lf 18143888236557) (lf 1035933474257109016) (lf 18143888236557) (lf 18143888236557)) (node (lf 11953940565910645915652) (lf 1117012562409242714) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1630363545428901930) (lf 101165002031112) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3539307) (lf 936849888703545382) (lf 3539307) (lf 3539307))) (node (node (lf 2885984291) (lf 1035913683047972892) (lf 2885984291) (lf 2885984291)) (node (lf 114912724033677) (lf 1130534357749841932) (lf 114912724033677) (lf 114912724033677)) (node (lf 8121147495) (lf 5534689831825006821388) (lf 8121147495) (lf 8121147495)) (lf 774704906874748956))) (node (node (node (lf 1677795333) (lf 1116994970222804999) (lf 1677795333) (lf 1677795333)) (node (lf 3154468903) (lf 1035947767908483124) (lf 3154468903) (lf 3154468903)) (node (lf 15101304989) (lf 134701986906148) (lf 15101304989) (lf 15101304989)) (node (lf 3178773) (lf 8781415872393642328084) (lf 3178773) (lf 3178773))) (node (node (lf 5570256915) (lf 125351439925259) (lf 5570256915) (lf 5570256915)) (node (lf 35738356244511) (lf 1026932871938080844) (lf 35738356244511) (lf 35738356244511)) (node (lf 9003056068993060733092) (lf 1130514569895690302) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3260743) (lf 792724804620042272) (lf 3260743) (lf 3260743))) (node (node (lf 990895282853224588) (lf 125351037157400) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 15503843527) (lf 16845766773) (lf 15503843527) (lf 15503843527)) (node (lf 7449960527) (lf 90162369609736) (lf 7449960527) (lf 7449960527)) (node (lf 3473785) (lf 111063023878218) (lf 3473785) (lf 3473785))) (node (node (lf 1351717) (lf 94563771777068) (lf 1351717) (lf 1351717)) (node (lf 7449731147) (lf 1130514567077117972) (lf 7449731147) (lf 7449731147)) (node (lf 9445854497302812360920) (lf 8781316788803793485836) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 85767678558219)))) (node (node (node (node (lf 548883) (lf 1035922481624170540) (lf 548883) (lf 548883)) (node (lf 126455045701766) (lf 1116987273641639980) (lf 126455045701766) (lf 126455045701766)) (node (lf 14027448525) (lf 1130514567211335702) (lf 14027448525) (lf 14027448525)) (node (lf 1941693) (lf 7010510422517748121612) (lf 1941693) (lf 1941693))) (node (node (lf 95118293049477) (lf 1116998270033264704) (lf 95118293049477) (lf 95118293049477)) (node (lf 12550824083) (lf 1116994970223018042) (lf 12550824083) (lf 12550824083)) (node (lf 193520556818464) (lf 1130517866820010022) (lf 193520556818464) (lf 193520556818464)) (node (lf 3244321) (lf 828753600967917590) (lf 3244321) (lf 3244321))) (node (node (lf 85771907383428) (lf 864785690750451736) (lf 85771907383428) (lf 85771907383428)) (node (lf 106115557171377) (lf 1035951066443415636) (lf 106115557171377) (lf 106115557171377)) (node (lf 135805726941383) (lf 138003206455370) (lf 135805726941383) (lf 135805726941383)) (node (lf 3359063) (lf 7305658340891777351716) (lf 3359063) (lf 3359063))) (node (node (lf 999903581619609750) (lf 8264916049926136627228) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 58829979623499) (lf 16845832200) (lf 58829979623499) (lf 58829979623499)) (node (lf 811091) (lf 118758396182536) (lf 811091) (lf 811091)) (node (lf 85763786211339) (lf 936856486981271620) (lf 85763786211339) (lf 85763786211339)))) (node (node (node (lf 1597587) (lf 9328836660) (lf 1597587) (lf 1597587)) (node (lf 94569476931722) (lf 105558753935412) (lf 94569476931722) (lf 94569476931722)) (node (lf 1531287650685304900) (lf 138002265882650) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3187075) (lf 792716007721582612) (lf 3187075) (lf 3187075))) (node (node (lf 1187975) (lf 7114227723) (lf 1187975) (lf 1187975)) (node (lf 1107989974287270054) (lf 918839882737614912) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 9445746397716005191888) (lf 138001461411902) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3391797) (lf 738678302235164698) (lf 3391797) (lf 3391797))) (node (node (lf 32437673631771) (lf 136347495333912) (lf 32437673631771) (lf 32437673631771)) (node (lf 13624713411) (lf 1035953265466703958) (lf 13624713411) (lf 13624713411)) (node (lf 860261) (lf 76967558873096) (lf 860261) (lf 860261)) (node (lf 3375461) (lf 1071957877390688292) (lf 3375461) (lf 3375461))) (node (node (lf 123708011454623) (lf 864776896133988380) (lf 123708011454623) (lf 123708011454623)) (node (lf 44535388921869) (lf 1130493675819008012) (lf 44535388921869) (lf 44535388921869)) (node (lf 1859795) (lf 14497021960) (lf 1859795) (lf 1859795)) (node (lf 9060401176) (lf 972891881875308612) (lf 9060401176) (lf 9060401176)))) (node (node (node (lf 11074183301) (lf 102263641767994) (lf 11074183301) (lf 11074183301)) (node (lf 103915728511141) (lf 125351037141044) (lf 103915728511141) (lf 103915728511141)) (node (lf 1558295504352788506) (lf 1130512368859136032) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326217) (lf 7453205263087864905748) (lf 3326217) (lf 3326217))) (node (node (lf 10805715085) (lf 119853881704459) (lf 10805715085) (lf 10805715085)) (node (lf 1126004373065261234) (lf 8265123235300205346880) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 55531981545509) (lf 138001461477438) (lf 55531981545509) (lf 55531981545509)) (node (lf 3440961) (lf 1071950177184858138) (lf 3440961) (lf 3440961))) (node (node (lf 1279039888305635348) (lf 112155958018072) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 15369609413) (lf 1035951066711900256) (lf 15369609413) (lf 15369609413)) (node (lf 15906676909) (lf 82465117093896) (lf 15906676909) (lf 15906676909)) (node (lf 3441009) (lf 1071957877524906022) (lf 3441009) (lf 3441009))) (node (node (lf 3422904355) (lf 8412697168098940895260) (lf 3422904355) (lf 3422904355)) (node (lf 8117504253868195217548) (lf 137998641610772) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7986798679) (lf 6124985642184786214924) (lf 7986798679) (lf 7986798679)) (lf 85765396856843))) (node (node (node (lf 106507) (lf 918839882200645643) (lf 106507) (lf 106507)) (node (lf 7449468967) (lf 123152416636980) (lf 7449468967) (lf 7449468967)) (node (lf 6510338139) (lf 1103486373316771876) (lf 6510338139) (lf 6510338139)) (node (lf 3211543) (lf 936849887495585812) (lf 3211543) (lf 3211543))) (node (node (lf 12013723795) (lf 1117019160485757030) (lf 12013723795) (lf 12013723795)) (node (lf 4228341791) (lf 9150566957436944203852) (lf 4228341791) (lf 4228341791)) (node (lf 61029942616135) (lf 1130531062570352702) (lf 61029942616135) (lf 61029942616135)) (node (lf 3195211) (lf 101166882226208) (lf 3195211) (lf 3195211))) (node (node (lf 2214846491) (lf 1026940568519524376) (lf 2214846491) (lf 2214846491)) (node (lf 15637995717) (lf 138003608412254) (lf 15637995717) (lf 15637995717)) (node (lf 1958118) (lf 738678302235164680) (lf 1958118) (lf 1958118)) (node (lf 3375485) (lf 127555698294888) (lf 3375485) (lf 3375485))) (node (node (lf 3557138469) (lf 8412553061706957799468) (lf 3557138469) (lf 3557138469)) (node (lf 14027448523) (lf 1130531059751780372) (lf 14027448523) (lf 14027448523)) (node (lf 9445854496202495295672) (lf 101164465209356) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 1008892084880637963)))) (node (node (node (node (lf 1138821) (lf 1116987273641295883) (lf 1138821) (lf 1138821)) (node (lf 7046733833) (lf 8412724198492798189612) (lf 7046733833) (lf 7046733833)) (node (lf 15101206673) (lf 1130525562327777302) (lf 15101206673) (lf 15101206673)) (node (lf 7986864191) (lf 7453250294686092181516) (lf 7986864191) (lf 7986864191))) (node (node (lf 6346382602072256233604) (lf 1035940073810214988) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1387172460461588500) (lf 102261695627322) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 123710025179345) (lf 138000521838634) (lf 123710025179345) (lf 123710025179345)) (node (lf 3260711) (lf 118759068188694) (lf 3260711) (lf 3260711))) (node (node (lf 47830836387863) (lf 1026915279751708696) (lf 47830836387863) (lf 47830836387863)) (node (lf 141300197630113) (lf 125351439925332) (lf 141300197630113) (lf 141300197630113)) (node (lf 9076870068535266394310) (lf 999913474338046032) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3391835) (lf 101166882258980) (lf 3391835) (lf 3391835))) (node (node (lf 53328528777241) (lf 85767544537116) (lf 53328528777241) (lf 53328528777241)) (node (lf 99740291179273090748661770) (lf 138002265882632) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023669) (lf 999892582073188360) (lf 2023669) (lf 2023669)) (node (lf 9060122648) (lf 1044943977549987910) (lf 9060122648) (lf 9060122648)))) (node (node (node (lf 872488965) (lf 125351036878859) (lf 872488965) (lf 872488965)) (node (lf 1417261) (lf 1026926274868150324) (lf 1417261) (lf 1417261)) (node (lf 47834326425623) (lf 138003608223770) (lf 47834326425623) (lf 47834326425623)) (node (lf 3252619) (lf 8559964871516177481748) (lf 3252619) (lf 3252619))) (node (node (lf 1695883) (lf 119855827861590) (lf 1695883) (lf 1695883)) (node (lf 1107989973884518550) (lf 105558888316992) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1859683) (lf 138001998282822) (lf 1859683) (lf 1859683)) (node (lf 3522869) (lf 101165807435802) (lf 3522869) (lf 3522869))) (node (node (lf 50031738740763) (lf 102261695397912) (lf 50031738740763) (lf 50031738740763)) (node (lf 14161600707) (lf 8412724223781565628506) (lf 14161600707) (lf 14161600707)) (node (lf 15638257893) (lf 101164465094664) (lf 15638257893) (lf 15638257893)) (node (lf 3506533) (lf 891809494383247398) (lf 3506533) (lf 3506533))) (node (node (lf 123708011454609) (lf 9150449837458353291292) (lf 123708011454609) (lf 123708011454609)) (node (lf 1495239061920104460) (lf 134701986709516) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 991349) (lf 1071964470836232200) (lf 991349) (lf 991349)) (lf 125353386082328))) (node (node (node (lf 1105927) (lf 981886979388424203) (lf 1105927) (lf 1105927)) (node (lf 103915460010125) (lf 119852807929908) (lf 103915460010125) (lf 103915460010125)) (node (lf 1126021967399051474) (lf 134704671227936) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3293453) (lf 8781370836397368541204) (lf 3293453) (lf 3293453))) (node (node (lf 14027071633) (lf 1035951068658057312) (lf 14027071633) (lf 14027071633)) (node (lf 12953559227) (lf 9150566950839874437184) (lf 12953559227) (lf 12953559227)) (node (lf 13134604253569890156580) (lf 16443441336) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3547567) (lf 107764488110106) (lf 3547567) (lf 3547567))) (node (node (lf 121506840682645) (lf 119852807913496) (lf 121506840682645) (lf 121506840682645)) (node (lf 1026932878448541828) (lf 9150621013826612281444) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7449960551) (lf 101165136265224) (lf 7449960551) (lf 7449960551)) (node (lf 3359091) (lf 855780697632653354) (lf 3359091) (lf 3359091))) (node (node (lf 12013838499) (lf 8486511165991677591580) (lf 12013838499) (lf 12013838499)) (node (lf 8707854109071898083468) (lf 1130494775867523092) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2039929) (lf 7010429357724455305228) (lf 2039929) (lf 2039929)) (lf 837755301926486044))) (node (node (node (lf 1155211) (lf 105562176667712) (lf 1155211) (lf 1155211)) (node (lf 12886352044) (lf 126450951569460) (lf 12886352044) (lf 12886352044)) (node (lf 105784551419033653416149022) (lf 1130525563267301412) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3522841) (lf 1071957876316946452) (lf 3522841) (lf 3522841))) (node (node (lf 29139004465171) (lf 774704900767711256) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953575583) (lf 9150621000632472748108) (lf 12953575583) (lf 12953575583)) (node (lf 65428391780423) (lf 1130517868833275972) (lf 65428391780423) (lf 65428391780423)) (node (lf 3457357) (lf 882806692772347936) (lf 3457357) (lf 3457357))) (node (node (lf 2080595991) (lf 1026943867054456856) (lf 2080595991) (lf 2080595991)) (node (lf 14564335813) (lf 134700240912392) (lf 14564335813) (lf 14564335813)) (node (lf 16040902862) (lf 999887084514967560) (lf 16040902862) (lf 16040902862)) (node (lf 3473789) (lf 118760544796742) (lf 3473789) (lf 3473789))) (node (node (lf 125905692565667) (lf 8265006130714777223212) (lf 125905692565667) (lf 125905692565667)) (node (lf 13893198023) (lf 1130491477466808342) (lf 13893198023) (lf 13893198023)) (node (lf 2105595) (lf 1071933684510310412) (lf 2105595) (lf 2105595)) (lf 1116978478555529244)))) (node (node (node (node (lf 1138823) (lf 102263909990452) (lf 1138823) (lf 1138823)) (node (lf 58827831877675) (lf 1116987273641803820) (lf 58827831877675) (lf 58827831877675)) (node (lf 6107603027) (lf 137999715434522) (lf 6107603027) (lf 6107603027)) (node (lf 210014640652350) (lf 1071953477733564428) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 7527046286980775231620) (lf 1117004867103031372) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12416508055) (lf 8486484160886587736122) (lf 12416508055) (lf 12416508055)) (node (lf 141302345490593) (lf 1130512369530224682) (lf 141302345490593) (lf 141302345490593)) (node (lf 3244331) (lf 118759605059606) (lf 3244331) (lf 3244331))) (node (node (lf 10256777031044682629126) (lf 112155286732824) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9445602263833815416992) (lf 136347495776340) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 9076870068535266164902) (lf 138003609223262) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3539291) (lf 118759068303396) (lf 3539291) (lf 3539291))) (node (node (lf 53328528744465) (lf 1026906483658752028) (lf 53328528744465) (lf 53328528744465)) (node (lf 120410282221763) (lf 134705744510984) (lf 120410282221763) (lf 120410282221763)) (node (lf 2007219) (lf 114361021104136) (lf 2007219) (lf 2007219)) (node (lf 102263909990424) (lf 999913478834339920) (lf 102263909990424) (lf 102263909990424)))) (node (node (node (lf 1409392645) (lf 7113965579) (lf 1409392645) (lf 1409392645)) (node (lf 164929764409356) (lf 112155823800372) (lf 164929764409356) (lf 164929764409356)) (node (lf 16711950553) (lf 1130493677161185312) (lf 16711950553) (lf 16711950553)) (node (lf 3350935) (lf 765693303332225044) (lf 3350935) (lf 3350935))) (node (node (lf 927828394321723526) (lf 125353654517846) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 34638576050203) (lf 1035933474257272896) (lf 34638576050203) (lf 34638576050203)) (node (lf 6913024035) (lf 138002669371472) (lf 6913024035) (lf 6913024035)) (node (lf 3473723) (lf 765703198936973338) (lf 3473723) (lf 3473723))) (node (node (lf 85232590957989897477251082) (lf 105558888153112) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1613893) (lf 8486529214475047567450) (lf 1613893) (lf 1613893)) (node (lf 61030076604459) (lf 720657306387382280) (lf 61030076604459) (lf 61030076604459)) (node (lf 3391851) (lf 855785095410728998) (lf 3391851) (lf 3391851))) (node (node (lf 8265006124671624773776) (lf 85767679016988) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 114912724082829) (lf 1130512367516958732) (lf 114912724082829) (lf 114912724082829)) (node (lf 2040053) (lf 999910174259494920) (lf 2040053) (lf 2040053)) (lf 136347495104519))) (node (node (node (lf 581639) (lf 1035930178205564986) (lf 581639) (lf 581639)) (node (lf 8707655931444491223180) (lf 7114244148) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15101305051) (lf 1103509462792863776) (lf 15101305051) (lf 15101305051)) (node (lf 3244303) (lf 792724803814735892) (lf 3244303) (lf 3244303))) (node (node (lf 1543675923) (lf 1117015861950873696) (lf 1543675923) (lf 1543675923)) (node (lf 12953559197) (lf 1035933474525855808) (lf 12953559197) (lf 12953559197)) (node (lf 128108474179749) (lf 130854232694894) (lf 128108474179749) (lf 128108474179749)) (node (lf 3342661) (lf 936859778536783898) (lf 3342661) (lf 3342661))) (node (node (lf 121506572181645) (lf 7114227736) (lf 121506572181645) (lf 121506572181645)) (node (lf 12027736546106338197510) (lf 137998776573974) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7449927727) (lf 118757322309640) (lf 7449927727) (lf 7449927727)) (node (lf 3375481) (lf 936849888971980842) (lf 3375481) (lf 3375481))) (node (node (lf 15235080355) (lf 1116978477548781596) (lf 15235080355) (lf 15235080355)) (node (lf 6376005711) (lf 1103486372243030036) (lf 6376005711) (lf 6376005711)) (node (lf 136905775456473) (lf 7674512144379207122956) (lf 136905775456473) (lf 136905775456473)) (lf 85770967351324))) (node (node (node (lf 42333143965709) (lf 1008911876090232843) (lf 42333143965709) (lf 42333143965709)) (node (lf 1466419) (lf 8043645209526441345082) (lf 1466419) (lf 1466419)) (node (lf 1008928926708908190) (lf 138000521805862) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3277083) (lf 792721505414021142) (lf 3277083) (lf 3277083))) (node (node (lf 46732801187861) (lf 85767678558232) (lf 46732801187861) (lf 46732801187861)) (node (lf 21475369022) (lf 125351037157460) (lf 21475369022) (lf 21475369022)) (node (lf 135805726957799) (lf 1130517868967493702) (lf 135805726957799) (lf 135805726957799)) (node (lf 3244369) (lf 1044936279357980704) (lf 3244369) (lf 3244369))) (node (node (lf 6375596055) (lf 1117018059967332376) (lf 6375596055) (lf 6375596055)) (node (lf 118761216065732) (lf 137999446966280) (lf 118761216065732) (lf 118761216065732)) (node (lf 24696963152) (lf 101166075904008) (lf 24696963152) (lf 24696963152)) (node (lf 3383707) (lf 118761215885392) (lf 3383707) (lf 3383707))) (node (node (lf 1026915284114751620) (lf 94563772039212) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16040714439) (lf 1130496975025029142) (lf 16040714439) (lf 16040714439)) (node (lf 2105589) (lf 828750301761896460) (lf 2105589) (lf 2105589)) (lf 837764092583575563))))) (node (node (node (node (node (lf 155659) (lf 94567328809004) (lf 155659) (lf 155659)) (node (lf 6912598055) (lf 981879282807259180) (lf 6912598055) (lf 6912598055)) (node (lf 6510223437) (lf 1130507970141470742) (lf 6510223437) (lf 6510223437)) (node (lf 2007261) (lf 6272640659568023879692) (lf 2007261) (lf 2007261))) (node (node (lf 81000834017446539126980612) (lf 105560230330379) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1466531) (lf 102260353433658) (lf 1466531) (lf 1466531)) (node (lf 1843297) (lf 1130511269750145062) (lf 1843297) (lf 1843297)) (node (lf 3522845) (lf 792723704437309462) (lf 3522845) (lf 3522845))) (node (node (lf 85771907383428) (lf 85769020735512) (lf 85771907383428) (lf 85771907383428)) (node (lf 106115691389089) (lf 1035947767908483156) (lf 106115691389089) (lf 106115691389089)) (node (lf 131407143526599) (lf 1130534361642156102) (lf 131407143526599) (lf 131407143526599)) (node (lf 3473749) (lf 6272640672762163413028) (lf 3473749) (lf 3473749))) (node (node (lf 12819095703) (lf 7084324429206577840156) (lf 12819095703) (lf 12819095703)) (node (lf 50033081294923) (lf 16443113480) (lf 50033081294923) (lf 50033081294923)) (node (lf 974947) (lf 96768163627016) (lf 974947) (lf 974947)) (node (lf 3539327) (lf 936853188446388286) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1335435) (lf 9328820276) (lf 1335435) (lf 1335435)) (node (lf 90068884532267570048622602) (lf 1026922976333217844) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14698569923) (lf 138001460477978) (lf 14698569923) (lf 14698569923)) (node (lf 17248821441) (lf 6051207677487115059220) (lf 17248821441) (lf 17248821441))) (node (node (lf 647215) (lf 123154631229524) (lf 647215) (lf 647215)) (node (lf 12819161239) (lf 1035930175990972474) (lf 12819161239) (lf 12819161239)) (node (lf 123709622460577) (lf 16443179184) (lf 123709622460577) (lf 123709622460577)) (node (lf 3457325) (lf 8560226081394077073430) (lf 3457325) (lf 3457325))) (node (node (lf 18143619768329) (lf 125351036878872) (lf 18143619768329) (lf 18143619768329)) (node (lf 5570650179) (lf 1026943867054456918) (lf 5570650179) (lf 5570650179)) (node (lf 8121032807) (lf 1130534363923857512) (lf 8121032807) (lf 8121032807)) (node (lf 3440993) (lf 936849888569327652) (lf 3440993) (lf 3440993))) (node (node (lf 87046201075363972919787536) (lf 8486340029205837201436) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 981897982089117834) (lf 1130485979237498892) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2056419) (lf 108863999754248) (lf 2056419) (lf 2056419)) (node (lf 9060384792) (lf 1044957171689521246) (lf 9060384792) (lf 9060384792)))) (node (node (node (lf 10000375941) (lf 864793392365174842) (lf 10000375941) (lf 10000375941)) (node (lf 130304007577771) (lf 5772050484) (lf 130304007577771) (lf 130304007577771)) (node (lf 1558297154224275530) (lf 138001058627616) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211529) (lf 6272613642368306118676) (lf 3211529) (lf 3211529))) (node (node (lf 2214731785) (lf 1026940568519524363) (lf 2214731785) (lf 2214731785)) (node (lf 105016045559979) (lf 1035933474257289280) (lf 105016045559979) (lf 105016045559979)) (node (lf 15504007331) (lf 138004279984232) (lf 15504007331) (lf 15504007331)) (node (lf 3350935) (lf 936839987327189018) (lf 3350935) (lf 3350935))) (node (node (lf 15944730714125) (lf 105560230330392) (lf 15944730714125) (lf 15944730714125)) (node (lf 13758931139) (lf 8486529217773582450784) (lf 13758931139) (lf 13758931139)) (node (lf 1630361895557480490) (lf 891794094777597960) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3285391) (lf 118759605190694) (lf 3285391) (lf 3285391))) (node (node (lf 2886000675) (lf 85769021194268) (lf 2886000675) (lf 2886000675)) (node (lf 130306155323533) (lf 1103464382010146836) (lf 130306155323533) (lf 130306155323533)) (node (lf 8121147479) (lf 666609712409772044) (lf 8121147479) (lf 8121147479)) (lf 774704900767711243))) (node (node (node (lf 1677860873) (lf 1116994971229945914) (lf 1677860873) (lf 1677860873)) (node (lf 4228243499) (lf 1117012562409111604) (lf 4228243499) (lf 4228243499)) (node (lf 14832738461) (lf 138000521789476) (lf 14832738461) (lf 14832738461)) (node (lf 3195157) (lf 101166882127892) (lf 3195157) (lf 3195157))) (node (node (lf 10134659219) (lf 125353654567012) (lf 10134659219) (lf 10134659219)) (node (lf 4362592315) (lf 1117004865827668044) (lf 4362592315) (lf 4362592315)) (node (lf 9003074083391570215076) (lf 1130517868430622782) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3293511) (lf 828753601639006240) (lf 3293511) (lf 3293511))) (node (node (lf 990895282651824268) (lf 126450683002904) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1035941177349128326) (lf 138001460928574) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7449960495) (lf 93461307146248) (lf 7449960495) (lf 7449960495)) (node (lf 3539321) (lf 114361558761552) (lf 3539321) (lf 3539321))) (node (node (lf 3557072931) (lf 981879282806980652) (lf 3557072931) (lf 3557072931)) (node (lf 6375989319) (lf 134704671129620) (lf 6375989319) (lf 6375989319)) (node (lf 9445854497302812360888) (lf 738667307118837772) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 85771235803164)))) (node (node (node (node (lf 548899) (lf 94565113888779) (lf 548899) (lf 548899)) (node (lf 2617548809) (lf 8265123224305089069100) (lf 2617548809) (lf 2617548809)) (node (lf 15101206735) (lf 936831193717538838) (lf 15101206735) (lf 15101206735)) (node (lf 1810621) (lf 7305658327697637818380) (lf 1810621) (lf 1810621))) (node (node (lf 112710479093893) (lf 112155958018059) (lf 112710479093893) (lf 112710479093893)) (node (lf 1387172460461703204) (lf 981886979388653626) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1585320401457250336) (lf 1130525563401519142) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3277089) (lf 972868789043773462) (lf 3277089) (lf 3277089))) (node (node (lf 10470203524) (lf 94563637493784) (lf 10470203524) (lf 10470203524)) (node (lf 106115557105825) (lf 123152416637012) (lf 106115557105825) (lf 106115557105825)) (node (lf 135805726941351) (lf 999910175803162698) (lf 135805726941351) (lf 135805726941351)) (node (lf 3424599) (lf 7453232293481722200100) (lf 3424599) (lf 3424599))) (node (node (lf 1318945) (lf 8412490002516081475612) (lf 1318945) (lf 1318945)) (node (lf 58829979639883) (lf 138001460477960) (lf 58829979639883) (lf 58829979639883)) (node (lf 811059) (lf 1071947978161569800) (lf 811059) (lf 811059)) (node (lf 85771235328024) (lf 999906881764573252) (lf 85771235328024) (lf 85771235328024)))) (node (node (node (lf 1597603) (lf 119852807651339) (lf 1597603) (lf 1597603)) (node (lf 102266125508746) (lf 105558888153140) (lf 102266125508746) (lf 102266125508746)) (node (lf 1531287650685304852) (lf 114357061681178) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3195139) (lf 828744804740546580) (lf 3195139) (lf 3195139))) (node (node (lf 1302673) (lf 136348502523988) (lf 1302673) (lf 1302673)) (node (lf 1107989974287270038) (lf 918839882871832640) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 9445746397716005191840) (lf 134703329181764) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3424565) (lf 747685501624123418) (lf 3424565) (lf 3424565))) (node (node (lf 32437539397651) (lf 102260353220632) (lf 32437539397651) (lf 32437539397651)) (node (lf 14161584323) (lf 1117018059967332438) (lf 14161584323) (lf 14161584323)) (node (lf 8121032805) (lf 720652908340805640) (lf 8121032805) (lf 8121032805)) (node (lf 3391845) (lf 792727004045983782) (lf 3391845) (lf 3391845))) (node (node (lf 106113677893777) (lf 8043645193033766928412) (lf 106113677893777) (lf 106113677893777)) (node (lf 42336231399437) (lf 747674511809495052) (lf 42336231399437) (lf 42336231399437)) (node (lf 1859763) (lf 122058139484168) (lf 1859763) (lf 1859763)) (node (lf 9328836632) (lf 999917877820375110) (lf 9328836632) (lf 9328836632)))) (node (node (node (lf 13221666949) (lf 102260219002891) (lf 13221666949) (lf 13221666949)) (node (lf 97318390243469) (lf 126450682986548) (lf 97318390243469) (lf 97318390243469)) (node (lf 12765570287405265141786) (lf 1130514567882424352) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3178765) (lf 972865490374623252) (lf 3178765) (lf 3178765))) (node (node (lf 11879456909) (lf 119856096428122) (lf 11879456909) (lf 11879456909)) (node (lf 1126004373065261226) (lf 8412697187890150195264) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 57731139018789) (lf 138001998348358) (lf 57731139018789) (lf 57731139018789)) (node (lf 3473729) (lf 12349472794) (lf 3473729) (lf 3473729))) (node (node (lf 1279039888305635340) (lf 1035940071326973976) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 13758931077) (lf 9150621011627589025888) (lf 13758931077) (lf 13758931077)) (node (lf 15906480301) (lf 738672804676943880) (lf 15906480301) (lf 15906480301)) (node (lf 3457393) (lf 999917875672891430) (lf 3457393) (lf 3457393))) (node (node (lf 6644129827) (lf 8486484144393913319452) (lf 6644129827) (lf 6644129827)) (node (lf 8707800064226900869260) (lf 1103469879568367636) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16712130791) (lf 6272559594774731063308) (lf 16712130791) (lf 16712130791)) (lf 85771235524636))) (node (node (node (lf 221195) (lf 105558753935371) (lf 221195) (lf 221195)) (node (lf 7449600047) (lf 1117015860944044084) (lf 7449600047) (lf 7449600047)) (node (lf 6510338135) (lf 1130507971080994852) (lf 6510338135) (lf 6510338135)) (node (lf 3227927) (lf 118759605043220) (lf 3227927) (lf 3227927))) (node (node (lf 14161207443) (lf 1117019160754192486) (lf 14161207443) (lf 14161207443)) (node (lf 11732417495893935505438) (lf 9150593979034708475980) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 61029942616103) (lf 1071961172771455038) (lf 61029942616103) (lf 61029942616103)) (node (lf 3244363) (lf 891809493980594208) (lf 3244363) (lf 3244363))) (node (node (lf 2214846487) (lf 1035947767908483096) (lf 2214846487) (lf 2214846487)) (node (lf 14564335815) (lf 138004682154094) (lf 14564335815) (lf 14564335815)) (node (lf 16040902862) (lf 96767760924680) (lf 16040902862) (lf 16040902862)) (node (lf 3391869) (lf 130854233178222) (lf 3391869) (lf 3391869))) (node (node (lf 6778363941) (lf 9150422824656682041388) (lf 6778363941) (lf 6778363941)) (node (lf 14027448519) (lf 1130534358286712852) (lf 14027448519) (lf 14027448519)) (node (lf 2056411) (lf 855760899175301132) (lf 2056411) (lf 2056411)) (lf 1026906486007955484)))) (node (node (node (node (lf 1204357) (lf 1116987274916986924) (lf 1204357) (lf 1204357)) (node (lf 162734700544036) (lf 9150593961442522431532) (lf 162734700544036) (lf 162734700544036)) (node (lf 1008921229322190992) (lf 1103509462121775126) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 7986733119) (lf 8781415867995595816972) (lf 7986733119) (lf 7986733119))) (node (node (lf 7526974222789667537028) (lf 112157300195339) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12416606375) (lf 1116994970223034426) (lf 12416606375) (lf 12416606375)) (node (lf 123710025179297) (lf 138001058709546) (lf 123710025179297) (lf 123710025179297)) (node (lf 3309863) (lf 1071953478404653078) (lf 3309863) (lf 3309863))) (node (node (lf 10256524826167014998022) (lf 1116987273641295896) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 9445602264933595545776) (lf 1117018059967332436) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9076870068535266394278) (lf 1130525566220091472) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3440987) (lf 855780697230000164) (lf 3440987) (lf 3440987))) (node (node (lf 35736342732817) (lf 85767678754844) (lf 35736342732817) (lf 35736342732817)) (node (lf 99740291233317385855918090) (lf 138002668584968) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2056437) (lf 12349472776) (lf 2056437) (lf 2056437)) (node (lf 9328558104) (lf 1071965575314260038) (lf 9328558104) (lf 9328558104)))) (node (node (node (lf 1409359877) (lf 125353654517812) (lf 1409359877) (lf 1409359877)) (node (lf 24741897609229) (lf 1035933474257109044) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232641372183) (lf 138004279394330) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260675) (lf 720657306387431444) (lf 3260675) (lf 3260675))) (node (node (lf 1302663) (lf 119852807929867) (lf 1302663) (lf 1302663)) (node (lf 16711688377) (lf 981890277923520576) (lf 16711688377) (lf 16711688377)) (node (lf 6913040483) (lf 134703731834954) (lf 6913040483) (lf 6913040483)) (node (lf 3359035) (lf 909815090625380378) (lf 3359035) (lf 3359035))) (node (node (lf 50031738707987) (lf 1116994970222805016) (lf 50031738707987) (lf 50031738707987)) (node (lf 15235342531) (lf 8486511200076538052698) (lf 15235342531) (lf 15235342531)) (node (lf 16712016103) (lf 891789696731021320) (lf 16712016103) (lf 16712016103)) (node (lf 3539301) (lf 118759068319782) (lf 3539301) (lf 3539301))) (node (node (lf 864779649745649808) (lf 918820091662532636) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1495237412451287052) (lf 138000521592844) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 958565) (lf 909835981346619400) (lf 958565) (lf 958565)) (lf 126452897726488))) (node (node (node (lf 73735) (lf 981886982677020730) (lf 73735) (lf 73735)) (node (lf 130303739076749) (lf 123151745466420) (lf 130303739076749) (lf 130303739076749)) (node (lf 1126021967399051466) (lf 999887086058979360) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3326221) (lf 792723704303091732) (lf 3326221) (lf 3326221))) (node (node (lf 14027202705) (lf 1035951068926492768) (lf 14027202705) (lf 14027202705)) (node (lf 12685107373) (lf 8412724209487914467392) (lf 12685107373) (lf 12685107373)) (node (lf 13134604255219358924836) (lf 138003608961118) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3178821) (lf 114361557975066) (lf 3178821) (lf 3178821))) (node (node (lf 103914654638221) (lf 123151745450008) (lf 103914654638221) (lf 103914654638221)) (node (lf 1630279) (lf 1117018059967381604) (lf 1630279) (lf 1630279)) (node (lf 909419) (lf 891795194289242120) (lf 909419) (lf 909419)) (node (lf 3391859) (lf 891809494651682858) (lf 3391859) (lf 3391859))) (node (node (lf 15235063971) (lf 9150611967044938924060) (lf 15235063971) (lf 15235063971)) (node (lf 1695823) (lf 1130496974890811412) (lf 1695823) (lf 1695823)) (node (lf 1693419988264583272) (lf 7231790286609372577804) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 864776894657298443))) (node (node (node (lf 1400971) (lf 105558888153099) (lf 1400971) (lf 1400971)) (node (lf 11879678096) (lf 1117019159478976564) (lf 11879678096) (lf 11879678096)) (node (lf 123710025195727) (lf 1130534359360454692) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162395) (lf 999917874464931860) (lf 3162395) (lf 3162395))) (node (node (lf 29139004497941) (lf 85765396856856) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819325087) (lf 1117004865827848268) (lf 12819325087) (lf 12819325087)) (node (lf 61029808136231) (lf 1130534361507938372) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490125) (lf 891813892027105312) (lf 3490125) (lf 3490125))) (node (node (lf 4228112411) (lf 1035951066443415576) (lf 4228112411) (lf 4228112411)) (node (lf 15638077637) (lf 137998775795720) (lf 15638077637) (lf 15638077637)) (node (lf 7449944145) (lf 747687700647411720) (lf 7449944145) (lf 7449944145)) (node (lf 3506557) (lf 999907980739330118) (lf 3506557) (lf 3506557))) (node (node (lf 125905692565637) (lf 8412580083304722071596) (lf 125905692565637) (lf 125905692565637)) (node (lf 14966972619) (lf 1103472078725873686) (lf 14966972619) (lf 14966972619)) (node (lf 2056429) (lf 6051252709085342334988) (lf 2056429) (lf 2056429)) (lf 1116978478823964700)))) (node (node (node (node (lf 1204359) (lf 105557411659787) (lf 1204359) (lf 1204359)) (node (lf 58827831894059) (lf 102260219002932) (lf 58827831894059) (lf 58827831894059)) (node (lf 6107619411) (lf 137999849668634) (lf 6107619411) (lf 6107619411)) (node (lf 210014640521278) (lf 882806691430170636) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 253969) (lf 9060401236) (lf 253969) (lf 253969)) (node (lf 16577405095) (lf 981886980462428218) (lf 16577405095) (lf 16577405095)) (node (lf 123709890961617) (lf 1130514568553513002) (lf 123709890961617) (lf 123709890961617)) (node (lf 3260715) (lf 999900282413105174) (lf 3260715) (lf 3260715))) (node (node (lf 10671546515) (lf 5637570584) (lf 10671546515) (lf 10671546515)) (node (lf 1597507) (lf 1008926169741606998) (lf 1597507) (lf 1597507)) (node (lf 9076870067985174806694) (lf 138004682965102) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3277151) (lf 1044931881579905060) (lf 3277151) (lf 3277151))) (node (node (lf 53330676293657) (lf 1035913683047710748) (lf 53330676293657) (lf 53330676293657)) (node (lf 8043708269824413548682) (lf 138004279394312) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2056439) (lf 14496956424) (lf 2056439) (lf 2056439)) (node (lf 105562176487448) (lf 1044949475108126800) (lf 105562176487448) (lf 105562176487448)))) (node (node (node (lf 2483134469) (lf 136348502523956) (lf 2483134469) (lf 2483134469)) (node (lf 1351104630041640972) (lf 112155958018100) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 16644833497) (lf 1130494776672829472) (lf 16644833497) (lf 16644833497)) (node (lf 3449251) (lf 101165002080276) (lf 3449251) (lf 3449251))) (node (node (lf 1187857) (lf 7114244107) (lf 1187857) (lf 1187857)) (node (lf 32439015923739) (lf 105560230494272) (lf 32439015923739) (lf 32439015923739)) (node (lf 15504023779) (lf 16443441328) (lf 15504023779) (lf 15504023779)) (node (lf 3506491) (lf 101166210138138) (lf 3506491) (lf 3506491))) (node (node (lf 85232590957989897410068490) (lf 981890277923356696) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 55531042086981) (lf 1026940568922259546) (lf 55531042086981) (lf 55531042086981)) (node (lf 58830516477995) (lf 738671705165299720) (lf 58830516477995) (lf 58830516477995)) (node (lf 3441003) (lf 882806693175001126) (lf 3441003) (lf 3441003))) (node (node (lf 1008911880453079184) (lf 981870486714220572) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 112713566560397) (lf 1130514566540247052) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007269) (lf 1044949469739221000) (lf 2007269) (lf 2007269)) (lf 136348502523928))) (node (node (node (lf 1237127) (lf 102261695397895) (lf 1237127) (lf 1237127)) (node (lf 8707709976289488486540) (lf 136347495612468) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14832853197) (lf 1130534359092019232) (lf 14832853197) (lf 14832853197)) (node (lf 3260687) (lf 828753600833699860) (lf 3260687) (lf 3260687))) (node (node (lf 1812111379) (lf 1117015860944044043) (lf 1812111379) (lf 1812111379)) (node (lf 12684992669) (lf 9150620994035402981440) (lf 12684992669) (lf 12684992669)) (node (lf 130307497435301) (lf 138004682702958) (lf 130307497435301) (lf 130307497435301)) (node (lf 3162439) (lf 792723705108398112) (lf 3162439) (lf 3162439))) (node (node (lf 846764701413179532) (lf 136347495596056) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12027736550504854511622) (lf 16845283354) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 909391) (lf 999881586956746760) (lf 909391) (lf 909391)) (node (lf 3408249) (lf 1044936280029069354) (lf 3408249) (lf 3408249))) (node (node (lf 12013887651) (lf 837764092583641132) (lf 12013887651) (lf 12013887651)) (node (lf 7449747535) (lf 1130507970007253012) (lf 7449747535) (lf 7449747535)) (node (lf 136905775325369) (lf 972858892767887372) (lf 136905775325369) (lf 136905775325369)) (lf 85767544340491))) (node (node (node (lf 42333143932933) (lf 1026926274868150283) (lf 42333143932933) (lf 42333143932933)) (node (lf 3959857203) (lf 9150449853951027707962) (lf 3959857203) (lf 3959857203)) (node (lf 123160269373598) (lf 101166210785318) (lf 123160269373598) (lf 123160269373598)) (node (lf 3375389) (lf 828750302432985110) (lf 3375389) (lf 3375389))) (node (node (lf 83417800140907063963435012) (lf 981870486713761816) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 175926223028256) (lf 126450683002964) (lf 175926223028256) (lf 175926223028256)) (node (lf 131407277777095) (lf 138003206422598) (lf 131407277777095) (lf 131407277777095)) (node (lf 3342673) (lf 1071957877122252832) (lf 3342673) (lf 3342673))) (node (node (lf 6375858207) (lf 126450951569432) (lf 6375858207) (lf 6375858207)) (node (lf 127557309087940) (lf 134701180551176) (lf 127557309087940) (lf 127557309087940)) (node (lf 24696914000) (lf 855774093314916360) (lf 24696914000) (lf 24696914000)) (node (lf 3408255) (lf 127557845778536) (lf 3408255) (lf 3408255))) (node (node (lf 125355399856260) (lf 981879282807242796) (lf 125355399856260) (lf 125355399856260)) (node (lf 16040845519) (lf 134701986791446) (lf 16040845519) (lf 16040845519)) (node (lf 2105581) (lf 7453205258689818394636) (lf 2105581) (lf 2105581)) (lf 837764098019508268))))))
set_option maxRecDepth 524288 in
private def p31360 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x294407c89a0920f241c07b80fb138d241e4ae80fd120d444e243847aa2231a8400887210c71443e60a86191831443612782768bb31764885c5f30ebe1dc43b746998ea21a62820c0a9208201a2884c5711831441e2e185d8a20b1dfc38ac7710e29440e2a98516a2030a6c5f847618ec61d82330c661015143fe388872b0f091c0e3b88702a1fb16ec13f8290a1f70e9c67250f98b56167c15a501d860a309235bc2fd203a1ada87bc5cb08de187a87ac27f051d43ce67283e519e141d60669074a1e30fcc2b846678cce1dac32350ef984214f46164fd99fb22de2876c3ff0ae143ae0709080a1170fcc05e507180b2328c64e908b02fa41c2866c3e707c64332874c1d103f140f605780b3207943262dd827f219143068608bf102da2fd2873cc4102da3082872c11701c203745e650e383161212870c5ef193e3ff464e50df8bde0e8c86183a9006a021286ec1c709ee082286dc75b0d25436634690d78eb6192286ac5ef172a3ff45c950d380de307a868c059022d433e2f783e507d243366458ffd1911420602c80a921020472865c0e1183d432614781dd0581431e3be86b6a18b035425381bea18717bc03c8ffd07462ef41de8cfca18305bc0ba8c1aa17f16ac2cf9055056142f664584f719f142ee3b58650a17317bc60f8c2d09ee3ff46144fcd8b2617cc7e68754a16f190c30f50278b6a190c81350b599fa42b468b50b380920252858c76b0d3542be0d9831ca15b0fec84b50ab82da05140548085215319643b4864ea14f17c42ab8aa69fd30fb47f450a587ca0fa467c463d8dd202a431e86628c6b18d4851c65d01514286054835d0cba427e3ad86e2a13b016c02e8c88a137070c11950998536335a7f4c0750bde3fa21b0c325086e0d8284bc5ef0909425627b835ca12717bc1f283e919723ff465a50918a7a0c942218398a11f3ff4681508d8cde045a845c0e1184142260709087a0fe02a2842c75b0cdd420e21b8c04a10319bc3ad865ca0ff197c7f88116a0fb05d40bc8c14a0f714f4606507980de01c46105077809207e283ac07502a640f2839c7690cd5414e02c9052a08341043225071886e0472836c299192d19f63a3867c99530a6465450578be20764119502da05a18b2825c1c500e20f141de8cf71a2601141918010a08707c4593462d8c5a31dc648820f174118b63169057049e332a318c175022d18b65e2905720da417462f80c300da412c0c581871a46306461c81450c5a049c5d0462d81c2016482181170cd619b431686310d1219e40d1846d0275412e82b906d0be2412c17c506f8ed619e2836c5fb0bee17c412f826320d301dc834506b84c641a60e98232a0cf0ea42f78ffd077e0ef46838cf71a360c848318d2320cb0fdc24246df8ed21b7a831c3db00ba05e405486590cba18b431a86f90dc6102c235835aa0c319e482fc76b0cb541760c185f106120be282bd05719bd416e34481a2a07f40fc0a28075178941662d5859f00be018415850578be2332c18282f9015e09ca82ac5f103060c1c17c505381c202a432c865b0cba18b431886350d1219e433781a3027611ac08c50518ce21d1c34a504f8cd61da4322504d8ed6199a825c30519bd412603b822e9fd30ef41d1469780f23fa231dc63b0d2d411e3bf873d8ee21cf2822c0cf04ed080e34b80a90c7619820fdc1fb0032080a821c16d187141063b48658a07f05040a1814517de2f1481ec047012940ee2f783e707c640e66838ffd1a2540de03081d1041940d63c1874f8af61906320874ea067175c31fc7610c7e1d342bd50319f7a175a3bdc61d0c871dec321876d8eda17ca817c3fb090940b614c8cdea02b02ec17c41dda02a1ada0edc1db03ba16ca802c2dd08ce4012815c195091940a6099814ca04f170c30f50258ee21ab2811c5b9083610ba810c18b05f1407e2e885bd0c4a0adc2f441d783ae00c280ec6430d911c9e24685b908361c9c382842ea037074c02481fca033067c17f50178e061dc439250158efa1aaa7f6c2910d5f17cc7f686ae8bb716d42ed47058ec61c12809c0d50639404638087138efa1c4a3acc5930e2e1d8c3ac470d8efa1c32807c5f1059a0b3c145822ca01b1a04805c7630d5d4026015802d0991401e233808b03620592802c1af011605927e9c5a70b323f4a801c2dd0c2140062dc841b085907560ea81d31ff53ffe7fd807703a608b2251c33309453ff603c83f506660e9a168c5f105ae0b427fdc5f105a13fe605780b108f93fde16d86109feb02c405d81b89fe71b947f8c7470ce13fbe2f987311fdb1d8c3b941d783aa075c2d94feb80f22e6c7f4c3f7074d3f9e03185e50b9e0d9a7f2c3ff01793f8e2e785ea9fc3039c08341c188c60f520ddc1c1015e06ea2f6c43d0bd93f7e2de85ec9fbb034c255c31104f5128e03c83f5073d126625584a30c21124e24c84930c213f665ca8443173511fe03c832d1fb111ee23f80bb08f53f6e0c2849b07e212027ecc3b907da0e7a7ebc5f305fa1dbc3b886ca9fab119c16f86109fa70b747e8c4670c213f3e1c684470be61c4c7e6c77d0ed93f2e1c685448e5f1dc43974fc984763f1e2f986a70ea21dd27e2c4630c213f0e1c6844c9f8303ac0b14fbf8b6a170c28d851f0a42154c2ec861d1f7b1d747ddc77d0ef53ee62da85c70bb53ede2358fb5883e111a2ebc5b50bad) (ReplayFast.packedGroup 6 0x44bc1d183a90cb21da437c861919ce1224205512f80de0fac2f785f10c322d9c67284430a7a2a7c1cc9109857e42fe309912e96bb17bc2f88b5d1891302629e8a9e97e319ac0c0818722a217bc2f880c70182032460d8c4918b2317c6218bab18a644cc7f48c4116bb313c15e853d08862a7a335c66b016617c45fd8b5d17fa08cc0e9820f17f12d7633580bb221219ac5fd826522a230548a58bf100de2d740b580570bde17c46048c0d088614f454f86130c320afc60390bf17ea031c054865b0ed61bb41cc912f864e0ca47e64c09a25e2fc4037816b017602cc02b85ef1ffa0e9c605802d00360c7c19684f7181200ec1ae86e10dc61dac3ad862f0cba004405480df018e03045e48bf5174e054c08351518b56167c0c58189056944be05985f10386071c1198bfca1f317bc1f283e922a1434e64b912318d519ae33590f8a19b14f464c466b822219ac85f80af188e44d462150cb830a062c62447578ee21d5c2c94cf5838e0af434ac235044519ae67a866b21f21a540c58c8f219a432c8698c1f024e031c0b580bb00ae44343568671028a1d1c5d8865f226602a463c8269225d33d687c866b0d2a31f2612c04d02091a5634a8c23184a0c148b5469582d6049c063805700de038488686ad0ce205040a2874722d6197c34a820f19ea0c145dc87bb18d543e608890f8a2930af41775137817615c2867c0e100de04e4345c5ef0cf21dac3458c63a226068a335c2fb024e031c0b580af00ae318c8b58c1f00de443433586710ed21d1c327865f219e02a48b88c61007231f46418273226e08d48a48bb0a2e3307c03782fb018e02bc63e87bb04e62ec411a916f806a45228b5c0af22d609ec611516b82d6049c063805700de443433887470cbe1a54176820f19e9457e2758574a293051404150b3994a448c63b4cf582d602ec63381c704ca02a4104909309d6326e2ba8cca98c70bec0c785fb0bf205948af8cf500de17ec2fc818f02ca015c093816b19ea4434107866f0eb619ec0708141193604ec09c844318c6319c6618219031644a2631d133145231d4631818b229231ba67ac20f19e9326e0a08127018e05ac02b85ef19361d1c338868f221a046c0d18c2d090e3ff423d8c29086e30d264dc127018e192c64d916c99eb42cc6114c9b8cbe17ec2fc818f02ca031c0b580bb0166015c2f785f1007645ac7fe83a31fd20efc0498cf319ea08bc1ed8c9b04ca02a28b5c03922d545b602b8068a2d731cc5148cb8a2bf17ec2fc818f02ca050409380c7022205ac05d80b300ae17bc60f806f01c24434335866f0ed21d6c322867b027645ac64583a3077e457c643516b8b56167c2218c8f03160ad28b4c2671959459e05d83e107ca340c69191658a2215d28b1c53d1a21458602b915f807601a2866c5ef219945761378ca4a2b702ec05980570bde31cc7fe83a718e20c7c21b835a9a0b14448aa8c71042a34128acc4eb0419455e17d827aa2ab02ec2808574a2a70fac81d5151989e3ff4626514f9882448c61e514d85f608d4139514b8bde0f8c1f38c0d1ffa302a8a4c0e102ea01c415e8139221a451e842867aa0bf0044054905f0c5d1a8639086a0a0d316ac2cf8129024e2f6c60280e700be04840c382ac98cf17c46339069192945160739142a283450461c512383a6448a8a1c05f031204828a0c2bd194944fe1d38cb8a277017c073913a8db71d6c36d513d80be44ee0c08120a2731b1c3745137819e44cc63c8267190a44d6182827aa26701d42f88245045d44c6073810aa19f0f5c867912f8ae23242854d0a9015144b6024824903a607e2895c65b0151418615e80a920c204e2333c03700ae031c0a180690cce03fa894cc95057a32b2893c07720ad44960a081450f762ee2891c5f100ee090c1185121860a0ad2874c04d21d1447e15e8138a23b015c060808300d2446686b8652a21b038408b5107857a088a872c41f08d6112261bc57119951a660388222842f085c34c8764979b16d48834b5f85ce0bf23b7c7710ede17ca356c057018e05bc0d08117210a1a32176c0af04f5079e6118b790d5a407435681e716be16ac2cf85f1179a2fc415782b70622306c0938935130624ac13f82910d6a1b543b382ec979b1ab40f38bcd01ce17ec2fc85ab0b3e44641568c1f0622083c60e804d020a0594619c0cf22191ab661990e50d5a44642d5859f055a307c1098c372237178c15c5119853a3092356d0e50d5a2fc409389c71835445e37f91158d8e195a872c0570bde17c482e8c1b05f24394063816b030e062c5f88c35024e01a432287690cd61bac08d8117086e001c0068c291ffa30b41f1847107311ab661385f10d594406026810a8cab1a843908654a1cb00d401c8ba921673074514c0cf049e09ca4e3c0d304f51eee03a80cf049e42ca0f3cc2503ce2de235cc7610d99079e35c81e70be228a451c892b05ce04948808c268d7330945bc86b903ce0ae43dd812517e230cc14e85e3183e084c61b47bb8be224d44a382e721911ae60f385f1184a2de41078c1f05320a746138bf1024a1ab649a82e7128d079e5bc8c25056e03cc5af85f1138e24d43dd892b1306079c3b8875f05db14c488341e784fe015c5af86ad0d720a3c16082c503ce07b410782eb05da089460f869d053a1d6c5f8866f21c9271e0948c1b0622308a483c9071256)) (q (ReplayFast.packedGroup 6 0x31be8498bf12122455c0b58c6f21f6062c86590cf180d43ee8499091230244dc335912720f205ac02b818d205a43ec0548269234e03845fe50fba1264692637d0932122460489b813118de062c8d390faa12742448ab91370cd6449c2f7818f030645f464c8cf12346301c21b8ce50a7a110c5914bf197e242448ab9181226e19ac893907902d6015c8b99093015246ac2f7818d234240b2849d09122ae19ac893907902d6196c3b58679027603848498c06a2e72fc48489157230244dc335912720f205ac02b813722e602a48d391ab831646a664c826919e1469e335912702d602ec05980570bde0634816826918822ff465184370886461464f8671074e1d1c18f86e506b545ce8ab816b0bde19643b48689234a11a40c590cb18c745cc0938c62a34b19743ad866f212219ac0b58057031a0a6462391752122460433580bb016e02cc2f78c150886460c6065091a2ae460489b866b224e41e40b580570222061c8b98c9919e209a4054865b0ed61bb48d1909119c9468e335912720f246040b5805722ae44dc6788c9904d202a405d80b7016617bc8c14bf1a2ae44dc335912720f217bc099812f2346063c0c0818322fa301c64c8cf1086e09a4591853d17e1468e637818b226e31bc81681870cd6449c2f790fb234309a45fe8ca3086e159c59150fb98de061c33582992302449c83c816b00ae02a432e875b0cde311c6029185086e335a637c14122ae460489b8b650cd6449c83c816b00ae32646788c4904d2050c0a280a917be2eec32d87bb207a1dac63782350c5e1a6c87d510fa0f2468409f80e1221d46868a082bd230d456e335912720f2088c11381c518ee31d429e915aa33f460489b866b017602dc05985ef232a460e8c183a697af31040a18bd6a31f0ea4205518997fa2e9c5fc903d0d2b071434a518580ae049c08c51578cd6449c83c918102d6015c89b915d015219743ad866f22ae32948c4918ea2af44dc8c29195057a19ac8939079230205ac02b915d0152197c3a386c316ca02bc893915d22ae0bba8cec0af04ed466e02b80a90cbe1d1c361865d0eb61b8c32d876b0d360c841ae84eb041a070c8a6c223229a0bba8ccc0190419465e21b8c0ca32b19ac893919383ce43bc61c51918a7a0e628c6c66b224e30840b580572319463e3359127188230840b580570c32328c8c6c189231745d45fe5189830a461e30c8ca2a2bb099c8ae5185a30244dc335912720f205ac05d80b70166015c2f783a7230e32941379184a30f4604335912720f205ac05b805704ce461605491838cba1d6c371831f005e015c8ac835ca30344dc1ab866b224e05ac1f483e707b6429461c8ca5205a348c68d8fe919e206140c48bc5057a317c60c8145219f049c867517f874e327a8bed0cb19d6060c62c50938532301264dd0d70df92d963358b65186f32a46564b6581762d948498c3696cb19ac8938c9504ce308c15e8b6520f205ac05d80570bde17c4054865b0ed61a6c64d8cb51ffa32e48b28ccb0a7a2a7c1148615088a44fe0e781cd1f990e4613382bd001a003c09f83910451326e335912720f23254133816b00ae02a432e875b0dc602ec05985ef22fa331c64d835d063e0c9489f4c9b817613ac2768c9aa2fb19743ad866f184619ac0b5805722aa332c8be8c430c32330c0c49175180145f60c2917b8c32330a87cc3e50bde43e41f583e9030a423a8bccffd1a212fc60b58bf10bde33947fe8ce3086e420287dc66b224e326483c80bb0166015c2f78039038a0044112831f0a7a43ea846c12701c21d6c8465177824e1ab28bac127221942968528d0707c2344a8b9cceb0312301a8b8c659015145467f48ce4a12b0a74666466b817615c43355063998e13fc65a503b857a2a625f8c5ef07c60f9c6728ffd19c519ae335818717e2321e643826d04de3212643cc9104d633c25f8cbf10cd606040c39151016617c46438c9118be33c4691903b194a08cc0e9820f18ed40ee61c806f02d6015c81d80a90cb61dac34d8679017602bc05985ef057a071c1118235207e04e409e800d0006110c6898ffd0746341c1d490ab178a3fa48318d1a990f2fc4335818722a217bc6438c8f19d630d48b88ca3057a42541f283e9211f423c6885095a2e2328c0e38c3500de05ac05d80b300ae17bc054865b0cba1dac3ad869b0dc608a429e8d111ffa0e9c681831f212945c605985f1046642e60e9820f18e9321e85c8c8722df31f4897c20f18cd321e85c8c87184542e61f58bf102d602ec05980570bde44bc0f38c1f183a41e461090ef015214f47fe83a70cba42e4614831f0eb645ae371835c983b448c1078c1ca25f19ac0c08c87225e30fc107914ea297083c5d6512f97e2321c3358187225e1864642512f87d605ac02b806f015219643b4864f016617c486f822f2266448c11a820f22de2eb286fc6191931321e1f58bf102d6015c03780a90cba1d6c371865b0ed61bb432c87690c9e19ac0c08187017602cc2f7912f1ffa0e8c1d383a9063e452c19684031fd245ac6439171177a051486f4c8780de321c5d8803b028a02128b8c057212945ae02b916aa29702cc05d85ef0cd6061c0c083eb02d6015c03780a90cb61dac376912f074e0c7c7fe865d0eb61b8c8a5916b987e4254626514b8cd602cc2f780bb030e0fac0b5805700de02a432d876b0dda) (ReplayFast.packedGroup 6 0x19266518bb31942110c7f48c9e872f029c063866b072e0a646234397814e031c0608bab0192314c7f48c4f0cd6449c620913718be14f42f785f118920e5c15e8323153e312c1c583c515050e5e05380c701822eac0648c531fd2313c3359127188244dc62f853d1886028483c8c4916ba0af462c818917ea03841c78c3d03a2093c83b438f80ae00e40e291110451029e33580bb0bde2fc40538c291ffa45948ca40a797e219ac893907902d602ec02b80a7071e06040c181851792459c054865b0ed619e434d86ed0c9245942f786491ffa318c1cb904b01c204fc15e82bf16ce33ac67290bf2321184e3098fcc872f30641cb8cf08c93302c64e8ce3072f038415e813e871f029c5f8866b224e41e40b580bb00ae17bc2f88397031606245e491370d2a0e3c7fe864916ca19e43b5865b01521a2c87982bd153e433c2b28c5e96cb04ec09e80e1057a301a324c0bb0cd62fc40c58bc9224e41e40b5805717d219240544695a26e0e5c0c4818b014e2fc4335912720f205ac05d80570bde17c4682869516ca3ff434590f301c20af454f813f0aca19ec8468c5e96cb341c62690a507be051486146959a0a44dc05d866b17e20e5c0c58bc90312029c5b2912720f205ac05780570bde02a432c865b0ed21dac32286790d361bb481e86951ffa412c070813f057a3124672812720f64642825cc07181a0e448c8469599c60af434a4d05a26e02ec3358bf1072e062c5e48189224e2fa468243978cd6449c1cb913701762fc45e4902d04d241b21cbd1370cd62d945f89167014e449c83c816b00ae02a41cb8299030e40b4829904b188e17bc7fe866b224e41e40b580570152196c3b586ed0cb21da432280a7180a049c848919119a1424602b907b800a01a2829cbf1199d412e3358bdfa24e325a1cbc65b0ed61bb434d867920f205ac2f78397027a04ec0068c63057a338c6788ffd232233921cbc16b015e02cc2f7814118c640f48258ce318923ff40a1814519ca2f7c5dd853d008e0e5c1d48096a09717bc2f882bd0d2a2a7c7fe903f8c32458a81ecc5f19e240fc15e8235027e002c1114c639932328c331c61919490e1e33180a8814f2fc4335912720f205ac05d80570bde029c0c1818521222f2463791670152196c3b5869b226e06347fe838716da2f9630c8d1096db0af429e8443088a08a45b68615227d1a7660a844318190e1e69184432071063668386191a05029e5f8866b02d602ec2f7818d031606240538bc90d3a2f941c78ffd22ca43cc15e868b219e0e1a345cc1907ca30321c7c18903162fc4335912720f205ac6268c0b071e049c3454be5a24e32748b28be897932f24133826919c645946784bc9a24e326464e916522b91a76053818d0312062c5f8866b224e41e40b580bb00ae17bc054865b0ed619e434d838f1ffa4594324869d0272002c070822920f6306234ec18d014e192432c87690d12062c234816b0bde0af46318c488c9319743ad866f0cd6449c8c68c40871f302c64e8ce301c2447a053c18d03122f2489b80a7070f43e462f40a78cd6449c5f88be9014e04cc0a08b6520f202ec0578057028605141c383df07ca430c6068be5177e049c3dd903d18e608d401c81c504461a743ad864900d10e1e0a280a7026204cc2f89039207e2f141ec838f070e08d41278d1b1506089c63b904b0d3a1d6c3194be9a1c20f946524bc9831a062c335912717d22f245f1d15d23512f260c6818917d204cc0a08bf116ca19ac893907902d602bc05980570bde02a432d865d0ed61d6c33c869b0dda19bc68286951ffa2f2462f90cb189e0e4429e8395044e0ea4040823501362eaa5e4c133028206245b2866b224e41e40b58057028605148ba8bc9174e1eec8c44695828231340a1814517c62ef43dd903d0d2a31c2682c66b224e41e40b58057015219743ad866f231631025f4c14117e22d9433580bb0aea45946268145177a1eec682418d97e219ac893907902d6015c6379167212606348ab902d04d202a432e875b0cde2fa460a917518b12fa65f4866b224e2fc46379093031a455c816826922ce41e40b585ef0886456c7fe8c4f20a630328adcbf10cd6449c83c816b189a302c829c12720a52fa6335912720f22fc48b3816b00ae31bc849818d22ae40b413480a90cb61dac34d85ef028204cc8ad8be91a05456e09981410cd6449c83c8b6517e2459c0b5805718de424c0c69157205a09a4054865d0eb619bc371865b0ed61a6c2f7844322e63ff46278c0d028605145f28bbf0f7640f411a915aa2e704c40b58c4d181611c48c251578cd6063414c8bf10176459466750938cd62fc48b3912718de41e40b580570bde061c84882bd04ce02a48ab865b0ed619e434d91370272002c11490931a06348c7fe9162a1272fc48495167817617bc2b891531a06459c8bc5157828219ac8938bf118de061c8488267057a41e40b580570bde02a432d876b0d3644dc8ab8d031a462fa662c8ffd028605146888be9178614f481e8235044d455e84890938886186481cc5ef207142462f78ce319d63ff42218ce498df43842218ca297e319ac893907902d6015c89b918117e230e4610919f04d202a25f8d157226e19ac89385ef0be2424c5f88c6f153e42440c58c9919e2468c87dc53d19c942462f7909317e217c46378a9f212244dc0c685572059))) (q (q (ReplayFast.packedGroup 6 0x1a6c324912716da328a324c66b0c6a348c1f2806f02ee015c13780a90cb61dac34d8c8f0c92328c29e82bd038e08a2324c6350cd6348c1f2806f02ee015c13780a9198601dc32d876b0c5e19643b4864f0c6a01bc02b85f1226608bc1198bc3046a070c01a838ba07a020c1c581318262004231ac66b014233a431a86490d16412c06380c101921a545b28ca8a09718d43358ce90c921a2c61b866b22a601bc0bc863519d219243458cf104d2015c054865d0eb61b8c32c87690df2028454a907b19ce0a646694c75a31e0e92637c4f718f9192667480a118de192406380c101921a548258b65952a417462946498c6a19ac6378cf104d217bc6748ffd22a605e403780570152196432e87690eb61be48298cb50d261b8c03c85ef0c9231d41f683a7063e15645b250538cd6454c03781790c6a31bc678826900ae02a432e875b0d261b8c32c87690df217bc6748ffd01422a54829907b8bde3ff405085f10c92419e67182f9060a333a829cc7519f9347605085f118ef321468e82f8952b01e42f78a9498eb09a402b90dd191931be3358ce90c6a1a2e0bc806f0c3231bc06080c90d1531be133915300ae02a432c865d0ed21d6c37c86e3199617bc7fe8d0700f2454c05086491a362a561f680d713b331d41d3464980ae01e42f7847108da0d6c205831f07520e9231acce90cd6454c0bc806f014217c463b8cf10c6a449c6378c9905f232a432482a705f641745fe8c4101c210dc8bb90810266159c54a46358c6a19ac63b8cf119d202842f8864913b2321c13682f918fa34761828c8293b317bc03c85f1046600bc1d283a903a608bc11a859f1ffa169c28f915302f201bc02b80a90cb21da4327903d1a3a024c2ab8559214e04cc4ec4cf1a05a33c231acc770bde33a47fe866b22a605e40378057194a31e464c826d0c9218d4337907117fa0a6c64b504b976e3fa465e4c7799d219ac3248c770cc7449c331464980f202842f880bf018203243248233004202f41f68cbd22662f0263bc66b05c2321c674915302f201bc02b80a90cb21da4327861918ed40f601a80869a3b452c5d84c7780f201bc05085ef0be232941178233046a00bc0e983a518ee0ea48338039010e2f12686c0b104f5341630c8d1299d3110c3358d13014217c430c8ce518960be2631c29919a1312e6688305197119ae5f890f10cd615c261ec3d900ae0c941ae467180ae0d72335c66b1a22345c05a83fd1a06312c6758be9194619c484c907c8ce319ac688832507b2015c3388c3c8d3b0c1466b46719a220f64064806f00ae1b8c372875b0e8e197433880a904ca330c647905d054e31648ba869c989719ac1fe8d03064a02d41ec80c900de015c0bb8be91946099c054865d0eb61b8c61ec35d17eb13ac2b64be98be230f25dbc0c1176d2d9602b916a8cd743c42b88b650cd6110c2fc85f50be20ff41fc8cf919ca2fa434e843708da2a4463184b08cd743c45f8866b04ce312c221817916ca01bc02b869d1a16038406483dd0152196432d865d0ed21dac3ad86f90cf21a6c37181390ae2342c1ee80c9016a02e405883fd19f230545fa82228cd7110c2f783970cd601e41fc8023074d312e878805f16ca19ac1338bf10ae201bc2218d0b019205e402b83dd015219743ad86e30cb61dac34d86790cb21da437c805f014202d405883fd19f230541118bf50272036c0904c1580ae070c00781c706ba45646454bf5828217e42fb823517ea025404d804b07952fd668583dd177e0204236840a96cb04cc09b8bf516ca305405085f1189633ac17c82fb22ee316482a8cd698eb008c05e4b6597e22d942218bf5026e04cc05085f10d3a339417c82fb22ee313c631d05519a12d9622185ef0be20af45b28021003a008c05c823322fd2fd65fa8c4b213233aa625c5f1057a328c03b8c3da0ae08cc85c8c8e97eb017c5b2844317d22fc61fc857097d3339414d8cd0975317c403b8233005e17bc1fc83a696cb0af45b24ba780f202f25b2d0f10cd7110c05085f90bde17dc1cb807907f20e8c1d3802f065a0f542f880bd0466033c64a43978be2327c03b90570466322c0e980a7841e31ca050c0bb014e030406480a1175230c47f485712329028605380c9018202ec2f785f1072e060c0c280a121862d942b8866b174e33ac6888d23057a30225d3c66b16ca029c06080c9017602848618397030617bc2f88ba7153e2fa430c90fa97d32d942f885ef174e02ec05380c90ae20e5c68d8a8f08de347c2538a98974f19ac1cb8183057a33a41cb8183014e0324050866b057a339c1b78ce28cd702ec3358571072e06140c1912718c52d9605380c1019202ec05090c316ca343405080bb014e030406490c316ca342c1b78cf896cb02841cb81850886340c68e80a7019206141b78d1681430e5c0c281830302029c06480c10cd6449c2f785f1226e02846318ba7057a2a7c5478be90a7a2d941c74be99a4610dc60c4ba78bde33ac6038cf119ce2eec21b8fe921f62c8a050d137072e06140c180a70192030434a8b65071e110c0508cc296cb1a2c30c8b5d97863fa468b468b978a3fa468d438f97ca344a050c66b224e029c06080c9072e061432481830d2a0af40c0868b01c244dc0509079064a110c6918bc30a7a0e3c63a87bb035228a234acceb19ce2eec22191508d171a745d38fe91821) (ReplayFast.packedGroup 6 0x314c18283f103852eb62b88cf0826318d42f780a1026212125d5c5ef19ce3f6c6244b6382da43041538c48950717bc7ed905d19cd2a062f7822780f20e9a0e1d059017904c631a83fb026232d405085f1014618d41fd9067026318d41f88131197a02842f880a30c6a0fc40988ce705f20c1466941318146070c61b863507fe070c0518cf1026209a41fb83fb07ae01bc02b85a70b3e147c65c8227015204d4328c559214d089e32e875b0dc631bc61e41c3814618d41fb81c3044e318c67242278ca2028c31a83ff19e204c413480b100de17c429e82270ab22a9a113c4eb187a1b8413b876b046a1a6c1134651838618d41fb80a3014217c409981370ca2339417c905d054e0bec6279177181919461eb806f014618d41ff8cf1026209a402b8135015219743ad86e31759070e051863502620fdc05085f10386194467282f9060a3342328c63507fe167c1fd85a70a3e028c67880a10be214f455384f718ed070e051863507fe33c4098826907ae01bc02b8135015219743ad869321ba3472098c0a30262070c8938ca91931070e31a83ff0262028c67883f707f60f5c2d3859f0a3e32540e1813518de429a0e1c1c3071709b463e4131814604c4893906d193104c6051863507fe33c41fb83fb07e20f5c03780570b4e167c28f838b16c619440989133193231e482e826d20f6439c31e413181462eec098905d02da2eaa328c5f90bee01ec1d683d10be22a0c2b18a808717028c31a83d700de02842f88135026619441c581312266326417c8305192d04c6051863507fe33c41fb83d7176604c45d84651814618d41ff8cf107ee0f5c64f8c8b026309b4098438b806a0eb404286510ed61bec81740a38c6a02842f7838b018e0324051908d1fb642b4626508d88d242d230ac3f107f633f2051c6350716031c06080c9178201d48319053057a02fc05085ef06ae028c24090650c2a3fa41d18c53077e125c1be506580c202f2051c63507ee028a5e0c5ef17823f6c5d5461586ae17bc2d3859f0be215c428f86151fb6313c62f8c3f0a7a1a7230acd0b1a3614f430a50638bde310c7ed8cbca0a717bc60a8fdb188244cc5d54c15978244cc6504bd5994a44cc5e240a38716032406080a30c6a015c1f8904b1a1632f45e08325226632840e6876b0dc22d962ac835c839b19e434d86ed039918561ab85a70b3e17c45b28c8c871717bc31a80a120ca0e2a27ac0790bde0e9c1968023074617dc54a80bd019e07021c5c635014217bc1c583d709090e2e1c5826702ee18d403780a100ae17bc054865b0ed619e434d86ed09ea18540e68bd48c2b13d431a80a10bde18542424b618426418a5adc17700de43aa30ac3fb07fe341a27ac635014217bc242838b04ce01bc0bb80570152196c3b586790d361bb482981cd09ea018432e875b0dc60af460a8223046a32e40e7c0b104ed073615e826702ee01bc2f88445072214f41ca822910c6089c1d4800b038a073c0e682350c2a04e40a080811f9a2d6c5b08049013913d6829855306ae0e2c133806f02ee015c054865b0ed61a6c15e85a70b3e147c27a8b63a17a429a27ac5530b3e0d5c2d3851f057a099c03785f1088a14f41148aa7038e073c0e684f516c63f32829c635211a4264030838b04ce01bc0bb8057015219743ad86e30cb61dac34d86590ed21be415e8635014217bc2f89053187a40bc27583a9071a0eb48cc8863044e121411a80b107fe02645e2508d8c6a423484cd0ed1a2542361c5826700de05dc02b80a90cb61dac34d86590ed21be415e863520a602842f7902f071a08a424281c707fe3242829c0a10bde1214825c3f107fe346a817c5ef2226102a1c5c635071617bc0509064871718d4050864920a6412c13781770c6a01bc05080570bde02a432e875b0dc60e2c8938c9f211a31866308c738142425a630d12707e232845d6c55918790e2e825826f02ee18d4849813107162eb25ead02f19f12eb631a80a10bde40bc65a438b84de05dc0e1ccb900de015c0548325071601dc32d876b0c5e01bc02b85f10466006401581c303a6318401c801101be042c5ea438b80ae02a432e875b0dc602842f784f7187a12141f88cbc826301dc0378057015218d405085f1224644cc1178233046a070c09890ad19f2196c3b5862f0cb21da4327806f00ae31c45de8039071504c603780570152196c3b5862f0cb21da43278bad0072083c6458bb1064a04c25d6c65b0ed618bc32c87690c9e01bc02b8c73175a0c9401a81318262020a849c26f00de05dc02b80a90cba1d6c37180a10bde327c63c907b211b40bc64e507b814217bc27b8c3d19420fc4242504b8c6a19248255053a15a4292825cccb19d3329403b90571922083c8594b6d96da33e41ec90f119f92db61f083db21e2342a335c26b18f919262f780a107fe121231ac66b0c6a19245b68b5d0d2a33aa5aecb5d00de05dc15e8ce896bb03040648b5c99d317bc7fe8d231a060fa41348057015219743ad86e30d2633a4030865b0ed61a6c825867109d608340e185630451412e134800f0aae08a2674cd2304d2340c02b90dd191d2db631a8649194601e45f446498c6a19240638c5919863f7466b4b658a3e1a7627b8aa68c9318d4688864919d618d434accc30d1702842f8869d05f1192633586351a460f94037805702ee09bc054865b0ed6)) (q (ReplayFast.packedGroup 6 0x13ce30c8d1719460e4606b838e844705dc03780570152196c3b586ed0d3619e405185ef0be2346c674903901ae0af40e383910726215c09e8223075202040a0823501362f12072c0a30bde169c2cf851f031a2f5c32d876b0cf205dc051806f0bde17c46918b6f19d20af409f8a9d0c2e039407184f31f99029e03480a7190e18d40c683ef1a2e186468d46358b4e167c1ab851f18c605dc0378057015219743ad8693016a028c2f785f10c6a13dc54e82bd0c32328c84d82088c6b05dc03780570152196c3b58679014617bc2f88d2316de346c67483ed1a0a0af454f813f0a7e185c1d3c0e501c63f32053c17700d2028c03780a100ae16ac2cf83f907e60ff46858d17191a33f413580a90cb619743b5875b0cf21b8c5fa836118222eac7ee82ac80d301a405383d718e5029e0538c8500d202842f78485014601bc1fd83ff07ee338c6788ce509ee0c9461e8c7107471b841cbc76b0dd9029e05383d707b60f7c1ec85712071029e03480a10bde029c242438f80ee02f2193c0790745029e0bb8069014601bc02b83fb07fe0fdc64380a90cb2196c3b4876b0df21bb40538c89191632441928c37205d029e037817700ae02a432d876b0dda1a6c33c859f07fe169c1fd851f07ee02e405180a719f20e9c1cb8392814f01bc0bb80570152196c3b58679014602842f785f1014e0af409f8a9d01b6038427b81211831029e037817700ae02a432e875b0dc633a484984f7224630f40534069814601bc02b85ef071e0c9c309806919d6321467181791ffa33942b88c8719e202a432d876b0dda2fa463846138bde0f741ec908e80d30c9c1c78571190e0634631806f02ee015c05485ef1ffa196c3b586ed0cf205dc051806f00d218d415e813d02822f940508c3f0c26337a31ac5ef1ffa196c3b586ed014601bc5e18ce880d3196c3b586790cb21da43228177014601bc0508057000a0034034813f0276083c15e814121a633a45de861381a6317a194c0d303710c9e1c780a300de015c2f780b507ae18d46758b6719c605e47fe83fd19ca321c67880a90cb2196c3b4876b0c9e19e43768c71000a00341938329027e31d464c82bf0c2531d62f89133045e2eec11a83ad010d31c68c8839319320eb48998bba97d317bc7fe8ce506463384109836d19d92f968c88be4978718646888ca3072644cc1d68bc28c6b0e3c02b80a30c6a0f5c0378177190e02a40c68be918c531be32d876b0d3619e40bb806f207233a41c88c6e98c7323c30c8c9097d317bc7fe865b0ed61bb46318c6f0c320f5c05a80a300de2fa2637c65b0ed61bb433c817707ae02c405a80a300de40e46748393057a0ea41d583ad027a33dc5e281410096025a5f4cbe91a2246446514c638cb61dac33c86590ed219140bb80b1014601bc0508057000a0034034813f0276083c15e814121a633a45de8c5f862206da5dec4030bf217bc2fa84b1229e06544ecc557167118d60bb83d7016a01bc2f883f907fa33e4644826b0152196432d87690ed6193c33c869b0dda0e9c1c9800507223274899822f177a08d404343a784d602c405a806f07520eac1d68cf3177a44cc0258c9d19ea02621cbc17700de0e4464e820f224631c21c7c0a30bde169c2cf8357072e15c428f838f190a2f5c678438f872e15c464383db00de028402b85ef02ee02a41d380d3071e01e44ec438f8cba1d6c371865b0ed61bb41ab83db014601bc1c786710c6a42f427b8393186f46441d68bb198f244cc5d846358cba1d6c37183db01460e3c338865b0ed61bb40378d1319220e4c2788d1f0756349c1bc8cf6871f0c941c743a780ae0f6c1ab85710cba1d6c37186350cb61dac37686790cb21da432281770b3e169c28f85ef187e30dc03c83a7063e15643384c37880617d42fc84b107b60d5c051806f186e19c485e8555073130fe20185f50bf212c405185ef0be2348c62f8ce9091240ea61bc0a300de015c2f78005001a0c941ac80690276313c0ca8b368c6b0d5c1ad835f063e0c9454090bd1a250e5e1ab80a30bde169c2cf839719d632140bc863517f733c45fcc51f17af13dc5e0c557168518d61ed80a300de015c1fc8ce5064a18d4374cbf5187918d637086e30ed61d6c376865d072602a41d6826508032eec8998c98872f0f6c1ab840300de028402b8177072e321c20080a90cb2196c3b4876b0df219e45e08bd70c6a02e405a85ef02421ba4016848718e918d605c80a3014218d25ebc06f02ee015c054865b0ed619e405a80a3221e2fa4891843717f2083c5fd4bc18cba1d6c371865b0ed619e432c87690df219140bb80b1016a0f6c051806f0142015c2f7835b06be0c7c002800d074a01a409f813b07520af40a0840b19d2121c0ca84f7037230fa1cbc177017202d41ed806f0142015c2f88397178202a4133826b191e31e421b823317f600ac09046e9816216ac2cf81bf06220ab21cbc3f902ee02d41ed806f00ae17c45eb80a904ce09ac1cb8c79064a44cc117835b176208d437483ad222a40f25ebc0570cb619743b5875b0cf21b8c098835a97830fe41ed865b0cba1dac3ad86790dc604c45fa8670975702e431ac12102ee02d403785f10056036c0738233027e04ec15e8bd6826305dc051806f001a0c9409f82bd072d028e05085f10c6a028c09880bf018e03040648bab20c62f0482e82f900ea) (ReplayFast.packedGroup 6 0x1bb432c8bb900d2002c072857100c2028c05085ef0be20bac345c2bd10ae186405e80d71a3503960058069224e01bc02b80e5074e2f8c054868b19ce0fc4675468b8cb61dac376800b074e01a489380a300de1a2c5ae83f107ee412c5b48d0a874f0ffc1f98d1681cb002c0349127014601bc050805701ca2f8c054865b0ed61bb41d386599932339c6788a9516d23392175c61919d1039603785ef0be20fe41f98d0b19ce2dac1758ca0801701a405085ef001603940bb8b6320ba121409840e581ca01a4153829920ba0b8400591270cb22eb2072c00b00d2028437480e50ae2232c67590ad19c5232e89380a3014217bc24286178bde17c46818ca31a463ff415e8c091a2103960378057001601a43748bc90152196c3b586ed224e028c2f785f101ca185c5b38c9919e2338c7fe88cb19c91ba60058069224e028c03780a100ae17bc374857117c602a432d876b0dda2ee464c8cf119d62da424084f519c92ee632d876b0dda01a489380a10bde12145aec0a300de348c6518b5d16d23442374c00b00d2449c03080a300de015c2f780e517c602a432d876b0dda185c64c8cf116d2339403c91828c2f002c034912700c2028c05085ef0be2185c06980bd10ae18648a0461788d2186461f40e58ae2002e034912700160b8482e829916c60a9c07286170cb240b2344cc0b22ea313232cc06f00ae325c13480a90cba1d6c3378c05221a049c623461787fa333a072c00b00d202842f882a705f20bec170905d16c60a6489380a300de015c2f786e9205a039434a83f70c2e09a405486590cb61da43b586890dda11ec2438b69189e303409381a696d30c948c84b3986b60034192811d1819185e034829917bd0396051806f00ae11a40728269015219743ad86e3210617bc30b46e9801601a414c83ff19ae002c03482a707fe100c82e85f50bf212c41708b63224e028c03780570bde039437480a913b2087c59c846f164527662f785f1153211bc54746e987f2002c03482a705c241745b180570cba1d6c3378663189e303409380e1086e0462331c65d0eb61b8c37440e5880617d42fc84b10bde31045fe8489086e2c7a005c00b01ca05dc09883fb19c503960058069224e03945f180a300de015c2f785f10152196c3b586ed0cc62d9c64c8ce319e23ff41fd8ce519d6232e29e8c7122122a7a331c069224e03945f1806f00ae02a400580a30bde17c463786190cc60af434dc557153d198e65183fb1939002e034800b02ee05d484a8c06801701a489380e517c6028c03780570152198c32d876b0dda002c6758cf107ee33941928c70801701a489380e517c601bc02b80a90cbe1d1c361865b0ed61a6c33c86630162028c34582bd027e002c8a6468ba24e328c1fb865d0eb61b8c8938ce918c2327a331c0e500d2028c0378057015219743ad86e3074e33c484a85ef180e10dc30bcb230ac60d7a1d3c06f00ae02a432d876b0cf202c4034806101460e9c15e919b027a04fc30c8cf70282036c06f8bef0a7f013c08343a78cc601a2072c069224e028c03780570bde17c41ff83f907fa04c40728ce316d232746818cf905d70af41338a9f015214fc30b865b0ed619e41d3813e826305dc0bc8cea81cb01bc02b813101520394175826719990bae034912701ca325a098c3f9014d03961fc83ff016201a4893806f00ae039405380a9095631241338c4081cb100c0349127014601bc02b85f90bea063c25880a7015203942448ceb04ce328a072c5ef0be22a6459c821f05d63262053cbf50cba1d6c371865b0ed619e461e867102623392034c0a100d2029c1eb80e50ae240b48a983e907ca42d454a90a5215a3442072c3d707b6425c30940a780d217c405082f9060a416405185ef014e03943458c8d01ae2a542b880bd191640b403b88cf0a7a31e2345c0690146029c0728571205a17c405082f9060a41642f7868b199e334c7fe80d719a202f403b88cf0a7a325a345c0e5014e01a42f880a105f20c1482c80a30bde169c2cf83570ae240b428f84f719a6232c06b80bc81cb029c03480a1212e0b845d68635080641742fc85f5096203943454635814217c417c830520ba311a072c0a30bde12244ec40a780d202842f882f9060a4174053816d188d029e0538069205a17c405082f9060a320c05080690be20be418282fb20ba01bc02b826d015219641078769188e31ac3449069224a0682053c0a100d217c417c830507e6334c034905d07fe03941fe85f101420be418280a7199d03960bc816d18b1029e03485f101420be41828c8300d20fe42f880a105f20c1403780a704ca2fd46688325187a17c405082f9060a028c03786e10ed61bb41c983ad192e44cc5dc40a780ae02a432e875b0dc61a4c5fa8671001e0822034c069014e339c06b80a3014217bc072857119e218d467180631ffa2dbe67280bd0bde01dc86688ce8c6b33c464285ef0b4e167c1ab8bf881cb01a40538ce7190a028c2f785a70b3e0fbc1f98bfb19c5029e05085ef014e0f5c24280e4844717bc1eb80a1090233f424a8cfe81cb17bc07291531a460fa41f29179031903961eb8570814f029c0348c73014617bc2d3859f07e20fec1ff904b0c2a2fe464640a7814e15c4631817700de015c03480a70ae2321c05480a30bde17c407283571ffa088c31a82bd207e2a7a31ac0630142)))) (q (q (q (ReplayFast.packedGroup 6 0x88c6188c1b019601a42b842238ae243c405380a107fe01a4111836d05d6316406583a686db342c0658c4e85d70af42fa85f90962110c4ec422399ce032c62441e780162df40658b96814f002c5c240a18142099c1328c8481430db464c406987fa42741ff83d720f202a432e865f0eb61d1c34986c300d2343417d83fd213a029c8a480a1183d029e1fe909d190a02860e38bf5041101a632d876b0cf2326464f8c211946110c5d5400b814e01a400580a10be2407417c418d80ae02a402b907e80d301a4053c00b184501a60058c27014e02842f7848500d20632053c0690016079c61c8223224e029a111c00b1872079c60f8223014f43bc1fb80a68447002c60e418d801630e4053c619186901a60058c270ae243c400580a700d230c2053c3fd031901a61fc80a705d6449c00583ff01460f5c87882231842099c03442eb87f20bac053436d84d631e2175c00b07fe028c1eb90f10446307c13580688447002c0648c3083871b7c322418d801630a2053c00b1859028e0bf8c3480d32fd4033c05700e618f461e400b8142028c00580bf018e03240338069176e310c65e807506da0fcc82a81c280d3019c00580c70c69019e00580c9018e029c11180a300160634053806919e2032405080c105d62a54672853d0bde019c4b840698142028c00580c10192029c1758069152a063405f85ef0be20af454f885720ca0fc481f80a10146002c06080c9014e0bac05f80690be217bc42b906507e2348c051840f13b101a60c680a10146002c06080c9014e0bac0348bbb19e232147f48ce50a7a100405380a10146002c06080c905d6084c1b88cec8803321467885ef0b4e167c28f8ce309ee2d0a1c5c7530daa1b4c180406980d2063600580c9014e031c0c68223a0c6088a0c6c00b0182032405380c717aa414c200818d224e461a0c6c00b01822ec406380c920a6029c5ea80a101460e2c27a818d00c613ca27ac5ef0b4e167c1ab84f70a3e2324279438b8142028c00580c10192029c17585a70b3e0fbc28f818d09ee17bc5e042eb8bde17c465e8ce71a36305415e8619153e345c29e8d0b07ee0baa053d0f1014d039683786e0814f002c06480c1197a339c60a8069857a002c05185ef0be2019c498400b80d2002c0518cbd01ca029c1b6cca918fa0db465a821306e2331a1b6cca918fa332c2fd85ef0b4e167c2fb85f106ae13dc28f8b43153a083c63382190a7a087465c8a111fd2097a072c00b01ca029e005806921e232f2034c06907b60f7c1ec86130c9240e2034c0690016029c27a8ca90c5a32d41c5806f0142015c63e836d015205e48568cc286db196c3b586ed225e17bc7fe8cb9014601bc8c88323042632c41b68cc689eb002c05380e581460394005807720ae31f410c912e814f01a40058cb507fa459463e8b610ad501a600580a30bde169c2cf8357014e01a4654862d0a3e2f5c63e40698016029c03480a10bde1214111ccad22f6332a053c57100d3002c0518069224e029c65480e58bde17c4894869b1995029e03483ff014e04c4153907c814f0fe41ff8069224e002c05180570bde17c40538299054e039411184f51646087c547422380de015c054865d0eb61b8c3378b3919ae088c8cb44f5998610dc60040e586ae328c64f8bfd064a41c421b867322720d6a053c3f9001601bc02b80a700d2449c0058c9480d30d5c00580a30bde169c2cf80690a3e03940bb817919e231f4661916f09ee0fdc5a1853d197103960058069071601bc02b80a901ca19743ad869309ea18b486e8c7c89eb002c03480e50432028c1ab859f0b4e147c2f785f118fa44a466584f715390e2e643838b0c5901a600583ff00d205e4661406980160394034826518f901a605085f100d20be41fc8c4b044701bc02b866301510396005916e80d30fe40058cad001601bc02b866b00d1029e8b48069814e02a2005c0a3014217bc0348061224e002c1eb80e509ea15c48a9822319e20f9417580d7017a15944674223a2a6028c0508617215a088a27ac0e507ae0d5c1f083e705d62a542b890a485d717bc68b8d0b09ea1202072c3d70bde0f6c1ef83d90c2640e4240916509ea33e2005c069001603940bb8b6320ba2a0c09840e5801601a48938061014601bc05080570bf617e42f785f101ca0bac82e82f905f60a9c2b38571205a196413480a90cba1d6c337861501ae2a5405e8075119e059429e87eb189e05145df4659814232846208bfd01ae049c07080bd0d5a01d40a28bb28acf01bc02b85670cb209a4054865d0eb619bc30a83ef0d11185602b8c5322ea3042175c0e5001601a489380610146028417585710d2a232c34586148d2b339c67880d7152a2dba345c5ef0be21a2a30ad0df19490bae30a82eb0cb21a5430c86168d2b339c1f78ce28cb30bac68d83ef1a0d159e65083ef19390bae1f983fd19f9039605180a10bde03941758571205a1ba42b384850d290bae0728069054e41740059127014601bc02b82eb205a1ba42b3869507e20fdc6508d0b04d21962374c0e500d20284153800b224e028c037805718222ff454a8269181a19660548b69072e196a2b3c06f0bde038421b8b230ace4202175c06f0bf217bc2fa83ff07e60e9c2588ca11822276407084371646087c84040e5801601a489380a300de028402b80e50ae22f8c054865b0ed6) (ReplayFast.packedGroup 6 0xe9e0c280d5074d047602c843706c23fcc08e4b938b7e07fa5c8c46502d12e3e01d835d0387070c8b64b8d87e615ba5c4c54f07a52e1606280410762021a5c1c04702152e060c08309037d2df606b82768a1b110423e450787e2120a19bc5070a1a16ca19ac337066a16ca5bcc07104ce41825bbc315061e184212ec25304b92dc606b827a96df0f7437549d9809a27643a0430d861a18425b6c035076245b45b5d11901092da6839905a96cf0be45b1c2d916c5073602f81cc96cb0c244e34b63850a3fea5b0c18b1fc92d76190835a96b70ffc2b94b39830e215a591d0d903452a9e015810a95470ec404244ff89fe0d9a12bd0510411095612b82550c212a7e21b811c95331bac82d432b86560d9a54ac02103f12a3e190835c84bb0f1c04c425984ba183412c4a839fde1352508c34d0a963f4c27049d980560432318d0730c6125c62f989318da60bfa198c331065e16ca467c04904ae0f2404c48cb8c86186a464c77310bf1ca4245485781ce048226dc61109b6095c0fd47eb824e18c2159c04722610aae15585a50565028e03680a28efb030c855406787c2019a3bcc071220d1dde064840a8eeb01cc5b4477184d62d6a3b5c05d21b90d861f183608ccf037c333476980da44723b1c5bd1fcd045e0b7811689e7018c279475b82de4612338c3db0ce11d46036903c8e8f002c7ec4741809a07e2398c5ef1fd517b62de85ec89ab16dc26a413980de04e2043c06d010d08960388224827701bc09d413f80de04fa1aec05d06b9020e0368082872b01cc1ca435b80ba0d6a1afc05d06bd04f6037813c8413016c104411d80b2047208cc0590231046e02c811a872701cc1c9408580da0212149c5bb05250a462dd8290852b16ec14a44318b7210c2217c5b9085d0a3e2dd828e845301c4114439980e60e62216c5b90859135e2db84d689a316dc26844d38b6e134a387c7630e1d1cae3b187308d4b1dc435246338eb618ca375c76922e118ae3b4862a8dab1da437546d38daa1b4a360c6d50d811ad636a86b48d531b5435446878daa1a1a33ac6d50ce91ca639587288e371cac38d47118e561c42384c72b0e111bde39586f68d0b1cac342473b8ea21d0237ac7510de91cce3a887328b271df42c947398efa1cea37fc77d0e711b1e36386fe8dbb1b1c36e471f8e8e1c7a347c7470d1d18be3b5862e8db31dac36c45f38ef217ca3b9c7770be51d563ba85f28c731dcc2f945938eaa164a008c639002118de31b80108c6718cc008462f8c5e0042315c62b002118c607080590c611a260b686888ea716ec87a47218b7a3f8a1cfc079073d027603a809c813301d404c44e38b7e138a1d0c07907410e9603c83a4841b0184106423380ee08ca116c077045908c603b8230859b17c416645e58b7a179222ac5ef08a9115e2f7845688b317bc22c44538bde114a04bc075012d025603a8094813701d404d412180be0482270c5bf09c113a62df84e889cb16fc27244e78b7e139a2f3c5bd0bcd17ae2de85ea8bd316f42f442d38be20b4a167c5f1059d0b2e2f882ca88b717bc22d456b80ee15aa378c00b21a91bb60058ba08dd3002c5cd46e380162e5a362c00b17251b0e0058b908d5b002c5c146a780162e0234ec00b16f91a6e0058b768d2b002c5b8469380162e7a345c54b0c211a2603780df028604e233cc6b102c31d44353415f82c2183c0af46778a9e096a337c66f028a050c6ed466f9bfe051c726466b82a6011c0874663830a125c0dc436780c60d9a32fc4970cbb0614241465b9fea120a32cc7210d89194636386f08c93159c03485f1060a18d617682f88c5b193c30bc7690ced045e06e8123022d18561308613819e09ea2cbc02d06a915ae2f882328acf002c5c640698262088c03482eb81a602a413d41cd830202f2054c00b06222e32034c069044502860e881fe80d3002c5c7800b172a0284034912720f205dc8938be3001617bc2f88ba1170a2df41f2853d057a2a7c42f81cd0ed6196c37080a9017e030c5b882eb1726002c8938b85057a14f43288505173e17c42cb85a70bee09dc296824f09c62a8a175c3e5064a17c442f8b64814343b40058b8f05d601a489390f1014115961fe91648143002c5c282bd014111162228fcc845f01dc2fd85f70be241ac11744f58cbe02a2034c0690447002c5c440a18bea17e4258800b0bde17c47ec8b9b172e2df42448a9880d302842cf85ab056a01a405d857103120baa034c0690263002c5bc406980d202860058b8e80d301bc05085f100d201dc1198021045e08d4899912302ee088c279800b02622e52279c0d707de02f2098c00b17420f945c1805b0261088e0bb806f04450db620f8fce84470284852909d0be201a403b8233004208bc11a913322460db4111840181ae0e9e1f880bc86db0284175c00b174218645cd40a180162de42b883fd00162e3c03780a121e201a403b85f1045e08d48999123213a2db4111c00b172a04c60058b83172e2e045b8826b007e0eb406280a3a152021a034c5a70b3e17c403480a1232605dc0988ce5190a326467890ad0a7a147c671840109ee04d455340a18142309c87680a2814343b409840698b56167c15a80a700d2464c00585ef0b4e167c2f88b83171e2e545d082bd0a7a2a7c7ec90ad0a3e1a745c9406980d2034c2d5859f09560ab2034d0f10142)) (q (ReplayFast.packedGroup 6 0x3bae056827b1efd3b8e056806104f63cda747c0ad1d1709ec6cf4d8380be3a2c6c181271dc53636030805f1b1a3a3c0938eea9e231e540308013004207fc3da81f11e2143761078f1ca1ab0adc2ef8fa321a702e405b8482a19b432c8668d4500be433e0918d54a19b017c6b890cba196049c0948e2ea197392c7d9c1251cfd3a0e00f8013021538ce15b81be9a97049c77d4c59837e0b740dc45df816e02e42418c59217e02dc05c84830bbe02b402f801f0026352c6af82b7037e3a0c094810b1c65352e05b80b90906177c7d982b7016e02e424180ad003e004c0df8d750246042c6a54fb3816e02b400f8013024a049c15b81bf0216394262cc5e306f63e722efc0b9016e177c62c84eb06f615cc24185591f6531662ef85370f6d1c8e62c8722a18715c428e50c180c63e4a2efc5df217f02dc030805f055617441588fe7050a0be2364c5590c35177e2ef86c890bf217c3c250bd85fa1e7e36987868d931b2415b879e8d93018402f86c905c20b9c15a82850f311b26031806105fa1b247dd861f0c4217242a9851d0f6d31ae16f8c6aa17311840b150b5815a09ea859c2131dc942b616a831aa0d31f7483450ab88c21842729c0611ca639141098d3ca15303ec84b90a799ea43f2852c20f1e2942762a684e8a13712fc28d5099802600840ff509781f6408a676c60919d9424632586e521220d6a84ac233045a424e142907f85ae0b32316c0c502f2051c2218aa30c5a41fa847c0bb016206fa846c3bf21070cb41cf507f81be051c09d4fd185b23f4283ec443027d41ee19d85b2a0f309941045071809e0d52836c7550e761502835c73b0e3131be16a8c6e938741ac836890301f6270a836c0f701fa2562835c927133a03e452650698f161e9c07e87948fbb419c3e580fb0fb9419e07c80f71045418e030820d004e02f2830c5c50bad3fde3138ff6a0b712e42684cf98b12162c67c505988ca12c282bc183071d413e236904f0b1a162482ac54120a7411c30d50518ada40b2827c46d18f240fa825c74b0afd3f4e25f8fd2a07f11b4223503d8aaa12ec2a0503b85be153c049825ea0730d241a880308b2f005c2cb502f8b76346a80ec5551e991d36395874c9fd714a44774fe38b763f8a7f4c5cf1fcf18942f34fe38c72402c147470d8e021c3421d4fd981f2408a7e9c53509c13f3603c8ec188c2115a758cc8f091938fe384842c9c7b042c0b343d188ce0f426ffce4b1c7e05146e94df98ebe409487e476181e61d82693c07500ee097c12c854d19c5348e39986b09a170b7403a8d0a9a3f03cc0b34d1d9c8605146e54c37986e17ca68dc6af0ea5345e3af90250ea520de0f681ef106d344e2da8bba9a2312e42694ce580ee33946888145028e391a688cce500ea01dc6e781431bf1342e23281b302c91d862da87730c721c243b04d058a5a134a681c38d088d33fe20e842e99fb33f467f879701fa1eaa67fc0f901ee209a67ec78f0f9e03ec3f04cf9885e33de1488cf58d6a1c2a679c4fb0b6533c63aa86410af133b65c9826099d71cec35e4ce98e9e1d52673c7550e661342672c07500ee37ac75881491c79338e00a802703fd33865e2854299bf1d54320857c99af09fc7f64cd1806a45b488c8750999f02ac13b4bef97de18e2666cc1d085917662da85d8999707641064cc7a2c2413c8684cc3809602620efc1df03c216ca65ec5b303c23fea65cc483196b02bc20b43a387460e62658c0d7082d32b676283af1d8132a6135817f2145329602380cf048a0262651c5c90c39328606981830179327e0698c9d830a02f264cc2430463074c11844d58972135264bc6410ec9070e0e1835a889344142244c95806a0eb40424c9188860e4a09cc17501c204e2647c7290ee511fe23f8dda991b03740708dc6991701440184699838a08dc34c4c898ba616ca643c4e70a96153404e4c858a8631f61708219059531e638d87850e321cec2ab854118ef161c30d4c7584a631ce06780988d9b402c3664c71863205543084c6f85e20b3a635c467012605a2633c5310a5a29ca631c55918c314a42bd4c5f8e0231667dd861a97670b845d94c53896e134a37fc6ff0e59312620d8c48989f11bc626d0f7091a312e3948784989343dc21787050f01043e31286108213043c00b8108988f155c30e4c438ba21792475c73b181522ae039807111d6302c39d88ab188316e43aa4c3f81a2105a61bc68702a130d62dd875498631d54320857e984f1d14354823a9847034404c4c1d8e121dca60dc46d09193066381872f09a21634216444f88e2113a60ac41b0e0610b2161c2e7058530463b687390a8930066008c0a981b1d5439d85468d771aec80590fc9817155c2a24c0985c20b32603c46108a93016342877298031ce43794bfd898600c25fdc5770c352fe6236844a97eb01bc0398bad083a1c5c5f7c705085d2fa62e185da8ec31d8421785890bb52f960cf849097c7130c260803097bf01b4038823c97af0b5c30846b98d720bfa5eac1b1035602f25e4c0fd02a12f1639d8754858b1db413f90c705892f0e13f82c4978301cc0368bb8977f01cc0388bb0977b16dc3aa4bbba216176a5dcc40707692ede037806d0336053a5d9c18f06312ec625c8546975b10742264bab8dea1a0a5d0c01703f12e7e22f84589737012c04b4b97809a07fa5cad0bb0dc1) (ReplayFast.packedGroup 6 0x45ae016801b021545a61a687508827104c05e51678b7a188c30851658676089a66bc5bb19ad458e3848734a2230fe48ac506ba222160c2c2854720d61132888c76d181a1c4c888515d86760cb4270515b83c2074c2715159846600bc11350618a4e41828abc34d1fa5454e2ed91518ebe40943818ef2a29f16442174cf599ea10ba3eec7dd1799453625b852319cd41f683e842e9aa314cc6a846c98b921b228a5c4b91a092b762ac8adc9633156458c5149a0160a52776cf671dda12247b54af988da11bc57c51478a3a1d7a808c41d175a4044216514181fa03ec47c513f8d9a0c02899c0210465043e2de810e83bb2f0c0ee87528a9312ec2b18548989b11bc173819b189944be07e9022a253104421e84aca24f3eec88c51259816155c891c73b0f06187288fc35303ee139a88ec5b50b72294a88cc559194542ce07d80fd12013c462788f109a27170c6895091832a250a83eccf505293abe2db8eae91ef067c47b41d983b208ca827c3711f67147c29d4ef3885e16441484eaf8972303261bc5b901fa30da676c5c3177532e62e38bba861b008c1864b7982ee2de25b4c0c716d132a63028cec98a703248484c39a1663bca616c05b195130a61f88cb8823b05f408e40678192019a5c0c0d3170130860948fb2983f155c8274bc182f241f2551c0c51545113e20f844e96db03145b6477984ce1de23bac3e10ee91dae134876a86c301741b046678252199a5d4c0350ed107f602881fc90630f64757469b807a1a6a3a8c467106109762918c5281a3034412e411780b2045a398c0c10ea1002e00587308bdb188c2f646c580de17bc0398c2d1ffa30a40388c21224e307c5d48c390b4e167c5e04023816e018c36285ef0172008c24286e8a22b0f0c1258bc5978a0264889c019045944462c6844ca21f11542d88ffaa1d701bc0388bc2978b02c4116802f07412f0627b851f1155203e407883c91cb054407e88ac901f2f1487585bb00e601b440788e50eaa1bd41db833f1159203e5e285bb220e203a5d5cbc117562eda886c073117e3edc46648e58a9a239282cc1b320b12f160398071181616ec5e251098b76441e036807121f543ae2dd807300e243ac2a58897220b2f1460550fb9f8e08f2875d0eb0b76239487ccbc521e701cc0388c0aa1d743e4879854f21d6225a87cc07100da07cc11f86a921eb16ec2f950f3901e43ae5df84b90e7e1cac68250e7850a0ab2682c1f11a0920f641e855721ce43ac3fc50ef8e8a1aa411e50eb80e601b4038823d0d461ce460550e78a9a20d441e8bbf0a5a438639e90df8e9615ea86ec52503de314a86ac02b002e07fa869c5b1056141e60e39078a19b3e6c7d5853d1ebd42e619f84d486db11c41b650318ba612fc28a501d9ff6090c7ff4fe781fa31223a6c74d0af507f612184dd03a607f27dec0c507be028a788c5c32062186a757c32307560e4a742c1d904592da60ba812716d21faa4c7ce85130a07c44c74e8583da07bc4ce4e3580f2017c15482a503b616cc19d80309c53451c09f4df983723fdc0db4c8f883a10b2252c61b1f7a176a248cc8f0921127e24f84a50c21360e21585b29aeb1ca43684d6382fa10dc08c4d6185c20aaa54ac24d00262a5234dc14901860212316c0430c59008e23480b900be008c2f7869b150210dc3a388b49aa312fc2704313841e395a186d0b506260c326a7c6b5052922e621b88b883970a1416641c9839607242c94d3b8ba6147a69cc4bf09c51df6037877c8a3b409414a45198a3a168428c4d2f816e02b40df4d2d82de3aba691ce99024e3bd2514c5c30c3520c62a7809307a9208e19283928fbb1d7c812828e8f7337e45e647b3828a34ea3d3c7a71a5e051c6b147a78292050c69645df816e02b40df88a489af177c6c184d70bba178c290806100be0ac413e85390a6e1e543da8d230f6d177e6c1882309af1e9c26b85df024a049c05b87b9015a06fc00f80130216394a3d3c5df016e1ee405684d7037e018402f87a71d0a084c73d47a780c2017c00f80130252042c71a82131c51177e05b87b9015a135c0df80b900c2017c00f80130bbe35846af8d5108fa042c69c82110fba354c6a7846104e6093451481688bbf02dc3dc80ad037e02e42ef84831ae9177e3dc80ad09ae007c0098123021609ec6a144d78f72177c20180630f660dfc3d687a7067a106c21687070e66135a3d1c2d92171135e031840306fe0cf405680610f460d343da827b0a5a3ce46d0820f09ad1ee615b87b88f47101c3d147b9906218943dc85e70b9e434c3db90c100c23c447a44f7f807645b41a186d90c8d1ee67bf88310172018429c85370f6e3f9c3dc856f20393f9e05c80b700260084107848303fe3ca27bfc0b9016e120c6d748a580be4332418cd831dd6208e2f180b9016e120c418801f0026042c452818f1045229602f90cb1b5d20c600f80130216229441880fb1ce1208e7bf88230b723ac27bfc5bb1d613df65ca80849e2313c47d34eeb8ba20adc7f34ee383fe36362a686109b07407c77185df0806018c1c080ad002600846c1853904f607fc86e8f109b0702dc05681bf002600846c6820f1b0614e40ff4ee3a1a63702745c6cb06012e3e1908b8e9a4707c46298d23051d177e86a85df015a3a2c0568ee3041e084c7758f7f04f63df27bfc01300422dc429c81ff1e39))) (q (q (ReplayFast.packedGroup 6 0x1114170827d05991246203849098ef11b42dc876f238a1dfc63b514f81f618e47f68705229d4716236876f0eda1dfc39c91c50c41494e296857aa1730e142db85f30d52090403d823b0eaa1ccc26a853d067a42e466f525180f60cf41c290b8a49f172c2ab87238e461232908d21105b216f4927423f83e608fa927c2850ba210aa926c5b70edd492e236846f12c1448e2ab9123249312e42a15247897249162ab8542997b17c465e91d2a4234844904518d88c2463422b520988c20b64603845923ce48221c5c38b0afd490e91f82fca173100c1e64aa781f624f2209c019154d1036206841287670e341d9442b8be2474c7fd802b08550cd619a8366885700bc21581de9fdf16e47f790b8a42f00640159216a483058c5c181648e1b106c3864be5880e2f9291fc6410d9d48f61ff847ca477048c24652318af61d2c9188748a473067c8ed523787ee0c9a91ac3ed064d48ce2ab863ea4631cf47dd8c84a45f067c758521782160262647c7170e0a323a8d3c46f0d9111ae23591ab234d484623082d9242147c602581669863101c61851a7a34e0b642358461242e0a148f891caa45740e427051a7a34e11aa912d20908b1485619e8ccc89cb0d442724cf781f633da908c5b123e310a48e980192429471617091c4a34f0b6414285d123a600bc8f851138ede1d2c887c5570af52d4619e91b28ec315b47b7446ba42211ac5a8911d0ec229145378407221d1d8688982d908d62d4488e8461234e11a491287611d61489e0588482a44b489c528511396a244749124761831e1d840b14b518b76444c9158b50a21f1dbc392846105b21244245818f08d205948878bc508ad48ae908846b234e0b642348285059a0b84915922d880e2322915caf70aae1dbc3bf862096a3444c2dd876f0efe11ac5a882d9234e11a42ab91d90c4148a61fb83a0a22711ac90891a708d2118416c902705c20b3c166827d22263fb40798098a34f11848d38456a38b0b3c10c854288d7471488e846b14ce32e452a446ba38a48a45299211148a29bc88e841d14f211ac7e75229a38a447467652278aae1db47dd8a28a44b32e452b522381f633fa8e2d211232a47145768b3b168a16ec3aa8641080e155c2be5219943a0a1416682e10c3e162c8f451c5a38a16ec3b98709083a10bc07991b3067a0a1490c51c58b761dcc38d8b11163a2b9c1c691c4a4430794272521f897e139290cc2d9243148761d6857ca437067c18047078dea1c1a90cd2171ffe474c27380190c1602660b18167019a0262644c5bf097e3222047c4670a96006c047835322e9485e2d784c323a548560859204a3cf02cc8f3401d803a48028f8c02b085647c2909c021017948468c7862923c9483e01391d2a41b0484155520b897615542a1446b88d6297a904c3f70905481e237846d14a9111e1c68446a40b0b648fc82cd2407060c0b15045a08a0c6a900c2cd059e01dc145c28b051a00c28ffc07502cd47f626181e2a3f706fc0b24fed8b763fb28fcc16302ce03340df5175a2ea0f4a8fbc76d0e263f0a8fac32d074147ce1c6903ea3e316fc2f8828b098616ca8f7c38d183d422602c9088a3db11bc2e585570c35321625d8563190a328a8f5d0bd0c3947261788285239147a60f6828e8c7f18fc5e651e78316403a8abc54b22ad47962df854b1fa1478e17091dea3c314842bd503f8eda1c4c3aa873b08da40fc2c685890a8e42dc8e7c219239d111e20f847118f2111a8efc28505b20b326a7c5570a82161c30e4d1f8a5646da149c0fd1a9d08fe2dd86390eaa402c0b082931a3e08fa8eec1610d9e0bf268fc07b1a3d1f763ee85d8a3b71dbc74551d985c2072a8d3c461232646342a591a6a05711bc81551d7865a0e925ddc5c7177545ce2369172a3ab174c26385b2965711c42368b2aa3a316b42d191d0a3a708b47fd51d18416147a8e7c2e1059d1f762c587dca39b158c81e90471945472e2de85f1050a17442d951c982420ad28e3c5bb0edd47167db8b00a3870a1416951b5883e2c0271fd03d208e46d239ad05b1c7e1cd28e0c41d237f106c59251bd8b721dba8ddcfef20b546e607d842ea36f170c2ec4fd18be23f428dac5630b92186a8d9c41d199946c62388b269cab03ec72a517d83e645f28d7c0cd012946b62ca85990a2946ae1428c6f05e2174415b8e85055946a6237861a99eb106c67a4bfd89d2138c1a98bfca34f0b6422f91870736464c22a85ad0b623ffc16684e7077e0d4c11681650116008482b51a5850a468e2e982b0a34307942714ccd8b7233328cdc5b923361dca8cfca6f21ee297a045c08b1c79466e384909699ef33dc84b519998fa18728cbc19b032624928cac5c31775464e23082d9221d41ee19c907a9a9f353c2f951918eaa1cec81e518da31a444c5e282d91c79463e16a828505e20b328c6c02b0459462e07e8e54a313012404b5153833625c272accf922a51abe3b986af05221c242c884309c83390472a81451bc9461e2148454a30b0fb41d04bbb8b762eea393c46f0e4d460e2378eb0a3030ccc1fa83a0926324c43c3517f8b9642da8bec4b91fde134a836c4b920d92f5e2f88bd6a2f7066c0c98974a28f451c2ed51798b9611c485b5175844e0fb41ea5091a12226c28b9c46f1641043e16d810ea2e316d42db8a72a2df00ac1195159817645626bacd750601) (ReplayFast.packedGroup 6 0xac2103c27f0b25015605c857100aa081c46e855b11aa14a42ad88d50ab240d488c82e100c2017c15b82aa8ab7018c03085370a31081e298820680ab015403080630a3214dc46e8521040f18fc2ab88d880ab02b413d878911aa081c2ad88dd0b8a176c3b2864100a9156e031805f09ae15647bd88b91d2d081e46a80ad04f6018479d855511b101562948f7900c6017c02a820724fe3dd46cd8e931ef60dec69783790ab63dcc7778f71019205bc093803b208149fe27b857a9ef3018c0308f851ef213dc79c509583be42528b8c511041944a6231912898a70f6c62950ef812643ba82cc62720b1447e2a7911ea10f11848c344c38a9a130a816c5bb22e1341e2f78d07205a3ff40344c718b6e3ac23adc059210d0f3e16e8c70879b0f3c30583cc8387049c6298ff10eb6003400181c2a27f44fc87e502984e202f2806c0fd21f93a768148e6fa01a43f26d6ce6f1b5a049474e527d846609828fdc07523f50f4e03a807907a549ee2d185a501e1007616c807701662d9c00e4d538252048c6a9505da0ba01a2837d06f0c8d49e628785b297230b740d98b908863107421852778ba6146a93ac2f903060592261c4c303ea138a939c0eb02cd456e8ad8232919311bc4645271843a08ea867cf2b1c4a08dc7af50cba19635c48678d44a4df09fc934526d8306483c0df526b80ee3fea8fdc0ab016647ea718c0791c6149a617382c0a4cf141c22b5265815609ca740c48308ad2a8e0208aa2974300ac5d04e31865a00c26aec3a509820cb42734d499aba393c6a481271c6135ce06e81189abb35cc6ae81291d0135ce09181251ae5482690489ea844b14f4112525d86720e7a88ec5bb2239496e17382fea37f11848df52559f4618647d251bf8852301c914845896972d2c8df8b08a4a3174c8ff85b283bb07b40ee524b83da1d4a90ccac105ce2a3290bc2b1242703bc2d9520f815e0be2904ca2b043a29e28ffc28723fd3fbe0308feea3ff0a2401851c58c3618842e48aa905ce2b7a252c5c30949449e89391f895f32be48e251f3830e0be28f3c09307a147762d882ac858b16ec16251c595f611c458151b5a49625ac2388962a14b3ccc8528d96a357013c085517f8ba245fa8cfc46522cd463607480eb0b651c9e07d8726a2ff0a24156517d83060be28bccf330426365a893c18502c543be2338b889a2f345c5e650b9a24e1aaa822c5e31f1940fe17391189fdf017c05b82f905553b0604481648a3b14743a54d1f85724832666c427074132e614292550116189c0d982d918de0bc411690450032042c5c841ab9a3e06aa613c5d30a2d13562e385d883570a140d5446b802a042c8ff442b83de496a0d5c1ab05b2474c0458465242d06ae21581aa888b0b648f341ab835640fc2db82d924c62ccc2228b4483c3172c11f861a835716dc16c81e116662b842228b45143a022c23282d9059a3fec1708219197206ac0b2807b23ba08f20f0c08b08ca0b642358fef09aa2d2c2ab8c270b960782613cccd14191356045846505b2284c59285cb0aae299c0f984d50c3a0b841658219184e4922666d0b9199a133c92e446b811611945808a050b963b04584847103de11aa760c08b08ca0b647fd8219197211e40d58ec102ca0e1403d90ef1761440e3cf861ca1ff0e5c37d50478b9e411a7f7c2d9059a0bdc65c442b9fde174421550478c4610f429b85e483c311c430d877f03c23fea215c4410b7a0b6421544498b9611c420f84490c353fbe8d58feea07f0b6416682f319713fbe8ef82e105ee32e4928926315a532e616c920f0116474c8038021017a0e6c23b8ec098ef2c24592919b12e52d2e20e91b48117344c0454af58b6a32e22b1cc7d05f911ae2ab84d50c3511166049178847f43fc21d41e184321cf4924408b850a022c908846b16962c5c2dc876f0efe0b6416682e121ee2cba045c2852422022c50b8a6f0b6e0b642f986a90ac5022e90885b705b2022c0f08a1d142612e481f84451419078614292110b6e17cc35a876f0efe022c16c81e114f22d14236921883c316dc90891030eda1ce43b7877f01160b646428fef047e2bb45228af518ee3fec8be85d30aa63a14290851703c2474a11fd211011608fa7f7c5b723e63fbc0f98a66847f16dc16c8ffb04321dbc3bf82cd05c243dc2338b2508da42dc2c5823f233d158e7fd82192389022e90885b705b2158c166808b05c21dbc3bf90f71419158e2d89208811748442db85f30d520b647fd82190116471453c408b85b23fec8e98019059a0b8490885b7220618e438284610116463404c846901e63124575833f216e1624218408ba4220b649079255059a3fec10c91d30032008417084610b6e022c17b921307362e7c760846916c20fec82391d10ac645fc59846a58d4a1b2a931c55724c314b492e5103a422294c16c8a05163a16dc3b7876d22fa1dfc39c8521050a3fec8e98c8504323a140f08b1b2492174c8815117a22e102a92fc6d50c9d49762db8ce88e3f16ec8f18fd688eb13d438f8474a17316dc85c906ca4b714b43a68d10a4b3172c20f84710892187a92bc1230875495616c802b23a549462db8fd689ab12e43bf87830e5e1a9439e864109aa09042a092510af90976395825ca42346ac9085005a00a09da823d249208e18828e2c1f3047511163b687130ede1dfc2e590f721ca)) (q (ReplayFast.packedGroup 6 0xa14168820118de02ac471883b101a07cc1398d7a86ab2164946835509d6366c03c926511ce35646de84370a5a22f26accd590a7a370c6b28d6a9ab301dc6ca8d6691cf14b4473485990b20b8403c85211ab2356c22b845b1f9a18042d185ad0a360a642f388c311c222cc3fb8fe71085356e6bc8d5980f2148422e84590b4616b4932851486ab02d405980790a420d54946848308ba11642d185ad1a9b43b428a4d2b828a068a1aac35510b202d429085d3054e430a1aac4eb1b3601e42908d4d1abe356422183e7064a0d541c986ef213e0d721aacd5f00f235646a6844300ea34ac1d68d5b1b320d544694d99816a02ac1d49047082d216642c8db69af302d405984829acb038408e485980ee470c2908eeb016602ac00a802703fe35e46b2885b0f3a207442381f1208e21640df819f1ad9359600a802703fe01dc1738881104207c46b24d79815609ec6cc4d659aca0af46bc529180ee4a3e16a82ce81cb0d840728bc09b2b038408e8d949b6f14b4474435580f2115c05a80ab0052005422e845f082e0d541bf4d9b9b3636dc479528d816a02cc2424db780ee364c03c8db70a7a36ec932c0b50ae1366e03a80ab002a01dc01385211dd607fc6cd827b04b1366e9328d9aa51700a400a835497fb152c5fe52898a961382881c2d724010a0e173910324b503d614180f5052149fe2df927ea50f294c19f8a44a50b03245c75283a37a3a2a940ca6903de27a250ac1f103da285293fc24f03f5485e2c7828ea3bb06cc25751478dbe1b5a872c3bf06a9436625b8ce6a18303248b050bd925a07cc4be5083939203ec4d1506f8ba60ad2822c1f11a2d41068ae83a0a04f07bc688500f867211441134f798a563de27d7c2ad0562061c90b81209f5b41147d64f7b84560b427bcc1f10fb93dde2a684e29e730ffc64f4da19b423ce41078f1e9aaf015c6ab428185020a426abc05900ba355a0d2c48903493dd6305860d02c92e5e0e88b96847f172c11f861e93db106c2e590f708de08fa307c60b0c1e097a4efc9ed03e2277a7b8c41f1a053ad62dc85bb123d37b67b88eb51bd93dce2a584e898470ef40238c229ee305246f64f4f8b464772788c17101960e1a781cf030e7615046a785830c853c0e3c187550b021872722cdcd1c7738ec0a28e449bdb37f40a18dec9d6b051c75a4b558a622d52777c1ed03de29ca2c9c5930afd2d56296852916a93a5601c916c9b3f367c0938e948233038408c4ea981c204ea752c2dd02c93a7e22083f721053a5e0b7812711b93a4e19283e106b939de01a916c9ca7020448b4d5389ae354c6a14e3380e201bc6f549d58a9a13824d9c9d5120a067c4d94e2d8c4612ca6e0c4bf0a66138a6dcd1f90302058a6a5c3f506660d9a697d0bd223124f649e819f033623f249ec93d032a26b268fcd0d0ae533d61f583df0915325e2e885e6987f16b422a8459067648a25fdc3f7073d2a7e23984f491db014471848d5877a30fa45ac7250efe2fec24548a58c4610f42f247e385b20b342ce82cf00ee3f442a7900e8c6f0c8c02286368f3f00dc06f8143018e1e2609d906f22d90cd614b829f066917561f0832506b5170e06f816d02750c0e18583030c2117060be8a9e89af04a40938e2c894b33d487e41c9839212942ea843e894b3a0c25287ad094a20a469784a51182135c45a81c9017202dc24185c100aa02dc05685c30bc60adc43a81bf033e394a2e1c0b7015a018402f88a5056206e42d88c06894b015425288ed107d129646a88ed00a9095e1ed875a839302e405b848300aa3a0c0e48256886b1e2426b425780be36b43c48fa283933a0c05c80b709060154031806100be1e7c2da85c317d21d747dd84a508de43dc6e08faf1e9e3aa473b826b086a325c06e817b024a43440e48256894b1e7c5f4875f0e063a0c05c80b7090602b402f8829094a22d444f87ad1a9203ec0dc842f028210646a544a580c6018402f8faf1e9e3aa46e08e77094a409c64b83e906be03740bd81250dca3fc408c479f9d0602e405b848300be1e7c46087ad1a9202dc0568e328f3f015402f846f09ae37047548e77024a1efa2edc79f24b517062ed84d70b82235441f45db8ba217042ed80548b83170445a8d1f0b8201546dc84610fc6462c237889e8fc711bc3f14db98b8211a42d184549a97301c3f14d1f8b820154237882891733a7c6a58dae8b8302dc2e085d500c2007c81382e11a3d170605c80b70906170445c85d30baa018c030805f003e004c085843f1e9e3aa46e08faf1cee049464b87b6907304cc87242c184fe0b022e0cdb9116a11a441c88b90b82168c60387e300aa02dc0568061003e004c3c48105037203dc0ca8d3d228e083c7224db988de0152697c0fb113d20e602a8829017202dc031805f090611bc41c8ea51b721e5486081271e060c447bb483980aa20a423788b90baa20e402a882908de018405c80b7090610fc7a74839992e174c41c4c9789ee3c4245cc055117220fc41488ed88de135a46ec0c70342236686c916c91ab01542ed80b9016e120c457801f00261efc085843f01f639da45cc0550ba2176c05c80b7090622bc460806300c222e47a78faf11aa1dfc38190970f7d23562e0861b09ee174c47648b98ba210fa45ac05508de11b445a478988de1eb22edc46f1181164e64b85d68ab7018402f85af0b42) (q (ReplayFast.packedGroup 6 0x3ec4cf447da2f23db2235cc391add06f624081bd017904be6d0846b025e35ea235cda1042a08446c34357833e35d424642bf809e44c213cc2e71fad04b607e8fec810f14c405980ab004a04b404388e104f2234c21f8357057e06e423082dd08d50afe3e188b300ea11f40af82bf032a1fda23ec025002a042a1abc7c311c222cc05980ab004a005444681bf033e042c15fc07502be393c07c87f684f3021c13c82bf10d6210c2dd835708fa205c3aa816103da49c223ec5bb010e14847f5852d11d2346c25f854d23410d5e04388f2857f1fdc16c88bc84f3021c3e1812d11c2065405980ab028206e413c81410f86009400a8843020a03dc71b42798f8623840ca80b3015605040dc8279088202d401280150886210c08280f708fa394213cc14100f201d401280151d6e041433741bd816a02cc03c8e80810f021c05a8029037a0d9a126c6010c0647ea0dec5211dd606f40968279016602ac0df8015004a042c03a815f19fa09341ab827f10661f3c0cd8ce5057e38da1abc81d10a621448cd879c84f3208443c87a110e242a4423424d816602ac0df8075002a0094085815f19fa3fb441688270403408c2dc8c1c837b04b4100926510ba02cc055807900ea009400a87fb100620249088811037a04343e48807033603f46728e4d0a7a3902100c235025a021c05980ab0a4248440de8279117a08d405a80b30052009400a80270c1a180c3b1836b021a048467e8fd3040220dc40584d7046e395a096c087016a00a4096904706cd04b62b7881711e6093416d8d0b0fee01dc637886b0c4e021c1ab80b500ea005401385710aae341c096826117261844231845d1166227446985b9238204cc8fb456f80ee0934637886b11e6342c3fb80b500ea009400a8077043a155c2b88ecd1c2e051c0838e64849b02d405980ab00ea01dc44688f3049a0b842b882f916ce155c42e87f7108609e42dd8e1d1da605144b844d98b6e41b2126c88d00ee470c126886a86ab153c7ea424d91e602d42b8855705ce33bc3218c470b96230a10dc5a50b5e1452043c3550156021c172821b049a09ec69344d780ee33947238e2b024e1e3a126c2e5015609cc10a805700f201d4035801500ee009c0fc84d91e2a3c6c75d8f191c023c4c106829d05320f8419280c109d63a1c78b835d02ea099c31e421b842a174417280ab002a01dc01385210c06179c10d824d04e607e426c8ebb1e260a6415e8f16849b174429086030bce084c05980ab00ea009400a82df020a06dc2b7824d09ae183c3cb87cf032639246fd81471d65183e10a87530d661c243198015004a0414307819301ee392226bc0b3015606dc00a8025020a01d441087d90f4203dc7228e49053a135a2b7c0b3015606dc00a8025020a085403a856f10421f643d080f70f57347471c456f802a0094082821500ea15bc3cb87cf03261e9e6fb8ead028e390a2b7c2150ea61acc384856f0c671e3c3f390970fc115be00a8025020a15bc307c7af19fa408c3d5456f832603dc721421b842a02cc0558025002a086c42e82df108e20743ce8105036e1f540c980f71c920934721421b842a015c055807900ea01ac00a8077004e09cc0fc84d91d763c647008f131e360a7414c83e1064a030401a8e8723863c5c431817501c21ffc133821b20bd13660558015004e09cc0fc812e85cb1484775412f842608547844087810e04bc16e82e5117a21aa172c355042a40bc421412f911a021c47983550426015c055807900ea01ac03b802709b2470c435812f04e6205c10e8f2f1eb23d5c7098f55041a0f8419280c105ca0b8c27590a0825f02ac13d82df025d136604380b300ee2d9a097c07500ee097c096c54d1b6d021e1aa8215042602ac00a8077004e021c435918f2386217413981f91e120a6478a408791e60d5410a8213004e1484043820d107636da089c19b23b5021e3fb8113025a021c03a802500ee3af47038f07028e309472d412d80f201d40128f0f1c223b140a38c251cc5044e03a80251c1e3b0c7868147184a3982043c3550ade01d429080871c1237a45d782bd1c1a0c147eb888c810f0c941f0853d0442087410f8057016601ac01280c1006a04b47648eb9025e028c043865321ae18cc73b8113024239e2097c07907520eb46568ec72516136493b8b8c825b04b4097905e8adf015c03c807500d601dc7a18e0b1d7e3d0479880c1006a04b409783e1064a087c110905e86ab216442d83550a423fac2e888a50a423bac05a856f004e083405980ab00ea009400a807711020f4c3078467037a07e408688370f4e20321e9c54b07a52206013820d016a02ac20b888111ae22542038d9c910322144408d8e87a70d341e948bd850a49aa442c4ef09da3cd2440c4f11b75216e42c885a90bb01dc14282d090b702ac290827b1dd63faa42cc3550a4220ee93290308f4f01d403b883b10b213c46c98d810f4e351a42cc07500ee36146bb8d410f4f08dc3d387c88f671ecc69e483b9a6e13c4698483780ea01dc6c88d33046e35ea405c0751ba10d561aa80b30a42202c41b88ef10ba3bac17c888505ce0054013820d03fe362c1088d7e906f202c1aa8d9b0a4213c429280b3004e23a442d8eeb05f22204173820d1b15202e1aa8d9b002a01dc013828505a2080441d84f10a4a202c41b820d1aed20ee00a802700ee) (ReplayFast.packedGroup 6 0x37846ed800d1b8a10dc2e08ff30ba900361638ba5174603bc15482a71baa4254006486b823a3712072c2c7005603941198dcf04ce21e2072c025003e0b1c016801700562e945d1828b01ca083442ec50924f1039601682bb058e036c08d80ef085237141138dc71bb615d427585111bb203942428de085a741fc74282d2858f00b400b801f004a373413582651baa37446e78d2910ba0a2c163901d041e372a42ecdcd04ca45bc6e7439184da379408d83f30721211e0bf829b1ba920ee2149250805f00bc33787d59bca1fec42846718a762d546f14565850e47448ea44f387be0fa41f28ddd1bb2376c03c84f2801b099c6e7400582f601643b88127000a211c32290d70dbe41cc8688007001a20ec6f285651bb20f6c338882109d61f52423c77122d900160bd80590ee200040028003007243446e58673210a40dc89c84eb0ce237642888de510770f7c13790a289f737540bb8dc686cf046c090405380f20fdc27d8de5107637246ec8dd70806046c5d28ba31a520dfc42384eb09ee373481b90651b96014c665820d1b9e00ac1b3900f1c6a3712423c32107b601743b88b8f06ba049c89c8dd31b8a21ac6e6829b1b8e09b46ea806f1e2120ee201811b01a60df424b87ff037d13ee6ec8dd708060dfc27d88119006372227dcd2907b61dc45d28ba316b613ac5c781271b8a017c8a18017005a03bc27d92508fd71fac0bf81731baa372440389c68fd71dc41f4805d04d201c427a83871fe244e440887eb09ee373442e8dc5086e183c2e047eb80e209a41f4881100ba1dc4330863b070e44e43f58dc510ba1dac6e6481180ba1dc41c3913902362e9427587eb1b8a048414480ef1022322486a8dca844b09a4112463d89d620ec6e6827b04ee0b6c31e854d0a760adc6e9483b89d613dc423447f8c7641e208dc11b1a510d7e0378dc68237046c6e6847f06be20366ec87fb86e6377a3b8c0c91a5111fe1098de286bf0d7c6ee811b1b9a016c0b580bb07b61dc46e28187030237546e38dc904d601bc06590a3213e34a46ef847f1bca457c1ae82130642378c1bc8dd688ff0d7c6ee8d290236373402d87711b8a06046e480cb07b6371c037816b030e375413590a321ae427c23f84f722da00141ae477186be37741ed811b1b9a05ac3b88dc901961fec21b8de1031637546e38c8d04d601bc3ad81271a511fee1af8ddd0ee2372406583db038634a23b8c35f1bba0f6c08d8dcd030a060c6948dc71bc2375406484370ee10d7e694835f0fef378c281c37b1bbd077e0ef823286bf046c19ac2131b990636282820c82372024694811b08fe049c6f28dc90fee06140e89037191a37848b884eb1bb2170421b83e70ce644e41af411b82d634a408d90371996372c3fb8dcf1022379403882691ba237143fd8b711bba20ec0648c8d0eb5046e0c68de31a5213ac28085050a0637946ec83e9023637140c08dc9018e2e3c6eb80b701662e945d1820b10220a9408f880b1b95046e0c68de30a0237942828dd907d2046c6f0818b030a0cd23fdcdd31ba20c441828335866a372208dcdd9086e13ac0b5811b0ce644e43f544ab84de21e20c6c0af1ba6374414e8dc5031a12ac6e447f79b9608548aa8de288ff377c23f81271b8a374c40688850fee378c0938dc506e63764063816b00ae061c6ea826f1b8e01bc851909f111a0de43fd835c911b13dc1b98dd88fef1fdc6e94885911a377a3fbc2131b9a22143fb488d87d20f7c6ec836f1bb92216093847f9b9211fc6e947eb886e0d7a23fc0af0956374219ac18d1bc634a40638dd501762e945d18dd322aa379423f8dd90a0a0cd223fc16b04de0fa46e38c8d00de1d6a0c6cd29018e05ac05b80b3174a2e8c0c68de5042a372c6e981d1206e221414f829709d614246ec85b31b8e32343f58cc70ce63fc46eb91390c96202c8b68429000a19c41ae8ddd07c211fa0c6cd29018e06346e348858a2240da440c24304ed06364408d29110a37641f4818c910b03844408d29031a0f7c6ee816b1a52331c1b48dd6831b0384037816b03192206694826904de373c6ea8dd1110208546e5488185ee326243cc7d91ba921c61fb8de090d703241ed805d1b8e01bc42e84eb0a020d746f2909f054e375413781772145217681b88111b95216e06981cc90b30f64191839490a703b490948518aee378a1b3c0d71bba20ec694820f1b9a21446ec8367041921460698dc91a52049c0b7807100ae035c6ee80bf038610dc74a8de10c8a1bac134884796b637921b3c02f01620d9a41dc3d907b6376c6a58dd8906f0a6c6e9482d9bba0dbc6ef4827848609d2410c07104ce428a1c8c2651ba20e446e7481d87e612542414811841e374c406c29d1b99202e1988c8a90131fdc6e94807860a374a401c9c70fff0c446e947fb8642375a3fbc29d1b891f9e14e8dd28fc30fdc80747d98532374a3eacccb1b9d0b0635d82c089fb13f467947cf9bda37fa3e4cac1136a03f451d47c38f861f244c480fb13091f2607b80f913c51f0e48788f501fa242a3d7cd231b4902862df80a08f4303743ad479d887e33523cbc0c119a10436023810c8f1f012c2df832d21c91d8e2de82b917b119be1fe83668c7b332c81b82608c6716f415c8b8a8c1f00341ad456f89ae3cac7a5820f1b61135e26b8213042235f226bcf0b042a3622240c905138a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x49c017411b801a02fc8b68d28801f003c6e68005800a014e154800c800b00146e8400f840637146ea817b001a02fc6948057001e083c1098dcb1bc6374401786eb0eb61914001916c805f00341018dc5017e34a403880071b9e43440fe8ff11bae192c8b0400f840637140068d29024e37240698dd0801b34a46e8813f1bc600340298ddd001e3734282802e801f014c6ee8dd1001a018c08d81c7001e0f645d38dda801f082408e8dcf04ca01c469480531bba1dc46e8829700ae003a104cdd31ba244d427d41c7823a373c0e382651a52374c0298ddd0ee23744006805707ae0fec1fa83fd1bc2376c6f28209108e05f46e2420980e219843508224823b34a4107836680a7374409f8de306e2003609f8de30a0600346ec8297023637740298ddb0412373c03b838f20ca373408e805f1b8a34a412b806704d608a212bc16f02f60a7a104cdd9052e34a46ee80531bb630f4373863b041241e46e6420984f608646ec82971a5237740298ddb187a1b841cb800d027e378c08d820920ca31bc6f282690a7a1dd46e38067026a218a029cddd00a609ea08ec11b216a0e3a029c00d023601e48328dcd1bb2014c2b88de480a70f6c694877100ae083c6e58dd306220c146e48dd502e222046e7882121b61daa006cdd904f609dc1eb8297027e34a412b8dcd0ffe3724063800d1bba04746f283ff07f2014c6f08ddb213e01cc6168229900e375208ecd2904da083c6e58dd304860c146e784fb0fd6019c114400d9a521ffc6e480c707ae02e405a8057001a046c20083ed072237846ed817300e6428c84f83610239014e69487f707f2014c6ee4257827e0a5c1eb8de3000a37744088d29018e095c5c783771bad00166948803000a372214fc3bb1ba90a5e09f8de3101a0a5c6e684eb09ee15b46f2429789d604fc6f1903719960a5c6ee8b7104ee0b6c130854d0ce20dec80f429789d604fc6f18ccb1b9e046c2b68de520c60a5c6ec8d290fd618f46f0413f827e13ac1f242979a5200bc279413f9a5204fc0308334827f021c694800d02362e945d182a5042608546e68dcb1ba641940e8829f05320f5c14b813f1016375c2428dd9171e095c7ee8dc8890b37546f283fb0a25076e0ed820c854b021c08d80bd054a0f966948213042a373481b8dca854b046c04380f11bba34a41fc8ddb07fa376461e91390c9a0ffc6f087710d2e373428782a50fce45b46e28dd31fba12aa152cd29001a2e945d18003007600e46eb8dcb03a2202c152886a87770c246e443679ba222046e5435f8ba61452112c277046a0892114c8711bb506361ed8a8e805f08a41fe8de510a200bc0c642298452046c831430d82360fec6e8822920c5095e09388088453034c6e480d71bba00166e9829d053237140028dd4841314048314203801a0d9a09fc0c71b9237443b88ddd023608a46e9411d82423712078c0d72115039669480e51ba2018c6ec83e11bb601846e68dd3015a0f5c5d28ba3041e372c13b8a9504a20c3424983bb082d0396072811b0a15039603c80871bb6378c1f083711bb100360068dc6801f080c83c400d9ba2003c6f2813f1b8a05d4037835f1bb2003406d801f004a046c1f280e5017a034c06b8d291b923774093825681cb003c6f2813f1b8a05d4037835f1bb2016400683d707f20ffc1c38ddb1bc244e4192843706b5014e61e8dda801f0d7c6ec83e900a6373427b813f1b8a05d40378059001a039433083870c7644e4104800f06b903961af8dd9027e371406d801f004a046c05f8771017a37741f883ed1bc204746ed405381ca1f6409f927b00a61dc46ee8dd116e20a241578d290622031c6e4405389d603c46f1850106be37646f283e9027e37140ba806f00b2003406d801f004a046c1c39081227210dc6f08ddf1ba210046ee8d29187a376c1bc805281e30d7c6ec801f004a046c07883d707b60aa405e40f1827e0d7c29080f107ca14246e2817500de376402c800d01b600b400b801f004a046c5d28ba309ea3fc42e08de107fe20ec24240f1a4f6086c28a85ad01e113ce1f78ddc8957049c6e4435f86be0fbc1fe87d51bb90d7e2798dcd1ba200ac08d84ab06bd13ce69482130ff6378a1afc13f1b8a003406d801f004a046c05e80bf01a634a46e4812702de0d7c3ad44ab89e645c46f24229862243146ef413f827e20dc6ea413f9b8e03b406d802b05c204fc255867d09fa0ffc1fc82291bc113f609f87e71b9a03bc0768ba5174615d427e8de30d2f084c69445758aea04fa114cddb17820af411444ab827e0f946e381770fce373402d806f01de03b40068ba5174613d425583db07b237646ed83371a9512ae09f8dc702ee01bc00687e71b9a016c1f284f5004a007c08d84ab1bc23774285c4011ba112ae1ee83e7105a37621f2c01f004a046c05f8771017a0fcc6ee413f803e009408d8de5027e02fc3b880bd1bba0fc428942298956373a09fcde51b8e05dc17087e71b9a016c03780ed001a036c016802b0956373c0e382bd07ca08a429e8ddb0a1613d433e813f08821a5c289c6191bc1142e016801f004a046c1eb83df074210346ee43e580de003406d869f216219f4895813f07d20f942208dd91ffa376a255c23320fe08b2163c50b0a2616ca154cddd01ae3742072c02b04190036163800d09563792006c0db01ca0ff41ff83f91bb2) (ReplayFast.packedGroup 6 0x15488d86b91d1e42d413946b98042004c0ff80550bbe14e415c427380c23c741078f3680ab0084009805500c202b413981f9025d11ae237835680ab0184056827b00aa177c02f86b905721d742358e831aa51d7601180b7015a06fc3ae81b68d730184056827b213204ba21acf3b041e368a02ac88900aa10d445285df1112178c29b90b50d721eda21ac5d11111015621a8054913f11041cf48898572177a414c5d1114920263979025242e34123d6c2df0126153c131475d85be15348cf409f813e45b235cc0b90ab215cc7c045df8bbe20243ae87bf0f5a3ee43b386d305fa018402f8d608bbf20243ae806300be007c00986b9021636b486585df092e20a441f88c101f638bc73584371ce120a672a805f0026007c08590cb031e018441446b98eba018402f801f0026222408590cb031e1ae444f482990521ae61558fb905c21ae2444c8af1013018402f88090ab6472c7f74875887a07223aec875015a018400980210eba222485f853904f6220e0ff90a48ebb2e8c441887500c2017c830875d1f760aac170911897472e8c43a80ad00c209ec23e4ba3815a004c010853504f607fc43a8b9580c2429243ac1c9057202e4031806100be411c21e88830ae6156443a8fb11d563d4421b84f10fb1134625b852309a12dbe0d78ec095eb013c8f84a958b6e453250ac34d25111cc61d687308f57285494047a78f4e1eaa547c60302c51e9e3d381490286379a491d2071246298253cc6a924e129d61d88041064206348a3834294db01b40398df094bb01bc844445188a20fdc92e4a518aae3c0a51cc2d7059519b633686d9068528a619089e380ba0fa485049b78bde16cc4d5c429084e00c24d0c9bb15ea26da29fcc250a7e139a4c4c04903fd26164c2816d02ea39ea4c2cd2d1cf10a4e2dd829292b70fe41d0493190d62e545c2492b80ee3f92491c47114ad243e13a8f6691df24c488c461f8b96187a474c52d0af1239e2db91ba91c714d469c4209897e0822470c4c324550a96152895501fa248a0a6c13301ee39bc0a648d7a14e33fa46ac8d5210603e407b8a5291ab257c48480fd1259234e173876d216e431c2c5926891873a8474484cf1d3122ce0cd925a912b03dc15485911fd922362dc85bb145922162d7863c90f316bc144922a84d709ac1338f3083bf16942ce85ab0b62077a061c16d018513f60b684fc903b062c40e48718b9646a2297c52f2089208e1f0882290b30eac42c47d58c4e1f52435c3db16b9218e124901a90a306048624847818239da2e1c3ed11a900a60a185c2803b00a400e483b8c4644a241bc06d1c6520b651491c4904f0b64900481185b649f200ec015003920362da85bb14cd075e02681d68187030c695411982ea0462330c05902f61982404c5a321a5201e231854b08220d341e548038ab2469c69086428fff022c1ddc54f1fa10e2e52e85cb071629b423783ba8ff7132c29d47f78ab233c206cc08901b10cae1c1832b07011fae29b8fe88fcf3c142f18ef88cb7061432d43bb94a224ac20d838b077629b23cfc4bf1a99078e10581e28717344c53c904714ea1e7c1c584690fb11e7e6898a790f3e344c53c852111491f662ac90350d911dae079816287170e2c311876a87171f641c591b714f11f661c587d88ee30b7c0498164855316e4154438b887a0e2c51c8771203e29e23b8c771236d1f662988a788fab11948ee479f8b9e14a453a438b87161dc62908531188629e21c5c79f0ee20e2a3cfc92b031e064c257846513411dc63b88a508eeb153c5eb47719256100c2dc8771095a11944d080f9183a408c52e4771887a1dae6898a788eb716fc6c6474d8a663baa391c5570ab22d6234fc0811f8e090234bc4c7046519c606981be8c7b076c158463b9dce3a340938d8889ff156427f45c18b722fba2bcc1f10a2716ec3aa85f30e661ad4289457583e61cbc8128513a42e134a287c5bb229d142e2ab90528a070b9c87b44ffa06a18820e1c3db038513f6094879e89f703dc07d89aa89ef0d347b94481818a00d47be8c3c819b120406680f901fa24a2066c95b01ee293a04dc0cd01350f8e1f18c9089eb02ec65a44f3809a01240b344e5808e025a255c46d0e45124e23c8c06890b3b7c6b7820f1dc9100629685590e9a43721f2c4070af10cee19d83a4877716e431c8bef1d621c3c92b43918b763f5a1b8ca6313ce43745324367867e13421b0c4bf0a6a139219ac2df02c50c6e921857a861b48fc2bd42a981f22fba152c2a5137e03dc52442a581f203ec4cc429f87da0ef4193429780f20fdc64e400f801e386a132c5ff0c1a0c5a12bc411038108a62d185b1055d08961c68c79089508262a684e68407106c19f842c83fb062c24141c78a9e022a09fc54f23cd04762d785a10559046e1ee817f0dd5039608490ca80a70efc8eb402f85ba0c6a007cf5b046e3c7a006c0cb16dd00161df8cc28007000c69480051b9a09ac132820f1ba237546e78dcb1ba60c1441340038006003c6ec800d016200bc6e6805307be0f646f28ddb06661a5c27f8de2805f0034154800f1bb234a41ee83df1bc23794288830c801f0f6c1f38ddd01ca3782001c0031b9a1f6400740038406371400680bf1a52015c34b820f1ba2378c6e580d31b92049c0b7802f0dd6191408d80030eb500be1018dc5001a034c6e4816f1a52)) (q (ReplayFast.packedGroup 6 0x414264ed22508a913c630083151d4913be6d88efd024e3a821c3c081048102e605c838689db13b427784f11f2d13b67a084ed1e9908de7858e0b046e3cc264cc037006a000a648cb2f08e22d02646c5331fd1072689b81c881ab035420b42a988de1f620fcc5b903de18e40fc82a8991717bc230875a8f4f1eb481d8751027e074c028832d0f4e1d748b74c73882245a25f7c27d17dd0df66a5837c98a7022c54449f5832a27d2621c37306f2365c7b192851ec130f64e387ac987330b49204ad79386392a27dd14109f624ea4f0c1f103de278247bd19711ed26c64d8917b21222b5a103c5bb040d018e7e6806296df0b6c5b741a5819606920e1c0c7038519565d2865480ab131c02a412f88c204ba616c02d237d2e962608ba494db01bc536415582aa04222b5c5fb0bee15ac1304c278a5a40d23ecc52d0fb112061d68480801b05cc00641a582e6069231bc0730c6d26c64d88903033e274a47bc8f71335309600d8091009e45d260ac1b308ca3a925fec60b0bee463404c4bef84320b4212dc5ff0c06096a5f1c24f18e52f5682c83750fa9017e77d8ef91bfa3bd477b805f1cfd23068b988c0883b10746814bd39a960dfa383c707076d177e16f875d02ce0b440b1808909520c2c84785de975f0e3410e80811c292e9e0848002974b0d2c9444ba381de0aba321c64310e12e56232862720052e461428c8496d315347fb442d851e1644216479fa43e1e7c1ba8a7896c303ac8d54a799a72182c2ff921f096629e4258479f9a72182c2ff921f096612bc1b4879e8f6f15343db4a7986d61e7a4dbccb12026105a4d5ca2505ce28ca3c8c0870a4219443c884e0925726cc0c9819b12ed23b61c6919091c303f42e048c1a3622cd245ac0af244d22be60a877e911341c41bf488385ee02f243cc4270742115a43ace9b024e36aa169c28505a6439a11fc471083e0ab415882e1022208fa366c7530d9a2d7a433c20b24ed213623790230e0622d22dac46f0b6a2132429c2e1043228e2426c76f116920fe17a80bc904f0b7c40cc09308ce0592017c627036600ba405c5570e9d1fd62db8ce68fdf064c8ed47d18fa21fbc1d683ab1c3d1fbe7c583b11c411f467118f99075e3e323e5c21d0aaa438490546158c2a096a3e2c41b0551004e009892a8f7f004c4db47b9802626aa0ebc01303ad1ede00988e08f6b004c43c429780260a5a3d9c01310151e9e00988ec81e3004c07847998026440a3cac01324a11e460098be2837b004c0de478b802640a23bcc0131e711d7600988268e6f004c71846b9802647fa206c01308190a2e009828a8cab004c5fe4651802640e22efc01320ad156e0098c9e871f004c1c743a7802632821ccc01317a90d9e00983a6865f004c5b040bd802602f2018c01300610c4e0c98300861b0e3426c4307884e4612087c54f021d080e0f98512826f04dc68841f98e561634269413794f21cda09ac135026e417a0e4c3ff090504be16c816682170d9c8b18202820b0c3418040b98ca20e62056c22b08ce024c056832f06722e22056c01305b249cc01840638026464c603822b1355018601f8237038a020c32a877880bf10dc49840558416309a011c8530241004e0118013203e0152011c8750025008631382dd215d007e7f88c528027072402a8627090e02b4030805f002600841898063004609dc0fc801f0f221e543c581ed036600bc7438d7b090a0b841788b6921921e6200fc31300c6008c00f906901e6015416e80b78366058a00fc021002607e40568277003e02dc085806100aa06cc2ef8484816f008400981f9003e1f1408287cb03da395a031c05508ca463c3fa87cb0fa241a429887b88047015405c86270046018c030805f0ab602dc7fb859d0b2a16642df8e83056a0b841838305090a04bc29d85df1f7e1efa2efc05f1aa50966093812316e502de02a8313003e004c2a680b704a609640858b9084b31fd43f78f790f9502de02a86270ab60b6c00f80b70366490205bc54d00c204bc29d85d30a9e015405b80ad003e004c04b8259239244ca2adc05505b6008c009802117263b8a05cc0550c4e008c03080130042156c2ef82db0d7218442a680b911051ae62ef831308ca1e2c3d386b88bbf02b40308013004209dc0fc90a48ab7018402f859d0b2a0ac205cc55b0172018c03082510ae215bc69d853a86271d7418987b70bbe1ecc3da87bf1ef21e523d9c3130eba01543db8013003e0504082805f20ce1ecc72b8e271a7e0c440938e428f67004c02a801f0282041401180ad00c220643d980970a9e3fdc5b9820f17a51ece0098055003e0504082800300c200848c782330f66096240cc05505b6050405680610026182c231809704c6000c3d9c3110f65177e009801f0282041402a82db004602b403085bf0a9a3fdc8348463012e098c00183110bbd1ece722820f0f651ede02a81e5231e1edc433884d231620623dbd02f1a2620fa3aec05500c2017c3ae81e505560bc43db87bf0f3214c468b87948f6f1d7418981410f4f00840098b9300aa008c02f801f020a07fc8658dad0a9a12847fb475d82821ae65ca80610ade148402a805f003e004c155830905e2041486587bf0f321e5483487b88bbf1ecc71d820f0f4d0c4e0a09069028202b413b8061003e004c01081f9020a39741898d4284e710f480f40558bbe) (ReplayFast.packedGroup 6 0xfa631d8129228a397a1e9cd891dce0ee642383678c7604a442b8e5e86b31a6c72f435592ae066c47d434b97da2fac30842eb8a4615d2130c5bf0d1504de0f7852d026d097e3128539142104fe14b8367027d09762b68faa845f1dfc0c78d3a844f145c28d83fd0ae107663878ca080b70b9c1ac403f89760972005c5a70a9a002c1a684e08017089c00582430445002e2f8822703b217ec2f785ab0b4e167c2d483a90a9a08d46ec834b02621a9c356805b045e098c34a8649007e0ee4888800b0dc61bb40bc8d10845f091411142278b4e447c2fd85ef011e15341138261190e19dc0298648844f023c11387bb0445089e26e85fb0bf20ea42a6825f17120f5487883850dda1a5437886c30262029c02e83e9008209a43be82eb0d39023e16f881918e608bc847898108ce024c16f85bf044e18a41aa8c8b1502023c0168e3c844f260429c8ba508ce0f4c2b5822f211e138c113456b845e370c61e44e3845e423c32e9086845f1a4c11784e309ba43bc3a883ed104e06bc0d480bc89c7119c04987ad104e0b7c2a685bf16ee16a42cf85a70b5615ac6ec802b2356059a117c6930126119c16f854d09862e9432a822f002e2044271875d0616209a349c079130108be16f881908ce16fc2a681a9045e40ec5bb831506221e2c69b859f0b4e1a4c376905d0bce0fd428a8dd2845f024c5d281f708ce1534121822e93030d34877422f8b7e08bc8ad83030eb9214e53b8adf1aca276c58d85b914362604554876f025a2d64391877f04fa162c6ed88530c3937a617090929437286c56f89db163629dc0f6829295bf2b7c53b4b31845606aa56fc9811552478c598839115bd379e1c68a509bcb0b7c2dd876b92e217cc0c7876a9bc7063c1804981930229da6f0c2e707211abe2dc86ae8ed71ad43b54c1b832a306a67bc5bb0c712cc653b918f1552260613f8b1b130233dc5984ddf83da40ba6eec1ed0475376e2dd8ce10b1e3fb26ecc5bf09ce17dc2d94dd7a1aa49026ead1572081217e237885f10e10f8e19183af07c6497c0424d6b8b6e35aa6e9c5310e453746220847a9b9f03c41ff84b09b9b35844f54a1994323bbc0f889ea94333bbc50c4dcb83160e3a6c2c5cf1b091c9e0cf87268523409438182908bb7176c2814291852216448dc45758aea437a6e4cfd718fa3f226e3c531246537160f68679a4e219e49254dc383ee07d40184da98ba20ae264ccc9922d9240686587cf8f9e240447e88af11f535a609390c093ef0ec43fdc6530db6427c190818d068613ac3fd49e18a5a26c24d9c7ab033e24ae4f08a3503da27da387c9b31256065456c466d80a2012c93e44399b5236bc2218d6886b316ec2ab8a510ede1db43bf90c70c42110c9374117883617242378871115e07843bf87810f0a1c0c3878729204610e42468043022e0d643364dbd88de106c43881e10efe1e1438187292476408a6ddc6271b3316fc6cc4db78c1e43fc4184da58ada3bfa307c3d907561dda1f3d0730dbe10dc1f3860f1ac5368e01d916d2182031c77444f384aa13ca6d0c93d12c5094612882749b3b41ec8c24d9b8ab204126ccc54b1f8917a62e885e89b2b015c02e8da69b2735f42678da49b2304a477d4c9d88c232726c7d0bd122d351e2d18d469b1b3d041f38f489b17156406648f380ee43344794d878a762d543494d858a66179a6c1d0f106fd078e11581e29b030b7c0b24655898600c40fb8654989714e47754c1b9836405c67f4ba3974616ca5e9d02b1896469a403d1570822201c1a68bd29aff455c5274d79897633826bbc46920a935d6294855919d1122e2458c4b0d9135be51a819f124d1a2e233868a9a47189469183189ad716e42dd8a4c9acf277407e8b1c9acb2c6c07e89da9ac3281407e89909abf408c80b902a976711bc2e59183176642da4f3c1f103de279a691cd231a9535760f781f11215356e42b8db89ab3008c80481209aa741ec1d24d4d8bfe183418e4d4ba2fe48326a3c5ad0b623eba673c5b719cd350e2e58471119522be45788709a8317342ac846f119534fe2ab838a9a7b01dc03a825e9a7740943b5451f8a3e0dcc28b4d37a26e03c45f8813e9a670de41bd87509a63039c920476b8ed643f22fac5b70c71078e26381e280d317d42fc85ef08f612cc208923500d2103c87145b58b9616d209ac06f026924ae17d892a815b01dc0564a5d82ea2972152c14105491ed614387b49873118461c4a438ab2290a696c2dd1969322e16f8c8a9a570ae47b64d29854a23fa442c5ad0b4e2212693c069060a159a29fd18d0a7d348e0c082aa83c70a1c0f144e38b7e138c2d386109a3b3574034437786f20dda3cfc5350f3d346e3b58cfe99f303f467c91510bad345e29a921e9a2309b47de4d07999618525abc7d506f641625a0c45d08a92bce5978b4116ae3dc45794d0392e60e344a846a5887e0e0211cc6a5047113ce2798098969f14a45a74cf38a5a2c5a5f1c04917c533be2968aa499cf0cfc86c425d8aaa338204ac25d0c71006600c8094950716dc5414ce58aee1502473c33f11cd33466a98e491ade049473e43318662360a4c6d02108a90f2e0cf898c86fb0df41e5498d8326263237fc55713050dde1bb84b289f312dc27c86ff09a5330e847865e9633155c58c4cb58bde42aa656c45d230d17a631185e8994324ac4a24c9f8e46))) (q (q (ReplayFast.packedGroup 6 0xd442386450c8e185c85d8085192a0ea47a191ab057e036c746817507ce04ec74f8f48827b362408480250282054c5b68e0a823300940068d890076237417d827b1e65035e00680d681db009423d91b51e91035e1f6841680c30fc420b404b82323afa012cf470096382c6c480c100ae01b40128f4500c23b9c00684a701ae06e4331816b030606047a48f3d1d1a0dec1b783751e963d046c68f3f086e0c841ad909f214609ac799888109ad035e0128f4506ea3cfc1b78f4106420dec7a58f331d7e021c7a0804b1c163624060806d004a3d140308ee7138e2d940d48f3d01e205dc7a684ed04de278a025cd89004a3d1406b83c700c23b9c02581531cbe05646408c83024a3a347a3885116ee3cca06bcf47004a3d141bd80d717c615ba06bc0251e8a3d1c1bd847c809700947a280611dce003402581b9094e3d1a025c0d71b1100966c480ed00960184773800d004a06e42508f46804b009406bc0611dce060406b8e8c81db003402580611dce03b409e81b681db01840768ee6827b04f4025802500c23b9c0d68d8902aa41d48d78e5f002e04940908e8c82ab320c640800d00c23b9c012804b027a06b431382551bf2094c852413d80c23b9c006804b037203b60c08e8d004a362406bc12501d9012e06b8f4107b6017401280611dce00346408c830282054c0ac81571cbe3afc06f8d89024a3a347a38181027a06fc02581551a4610fa0aac15902ae100c5c0830b06fe136c852404b9b1203246408c8300960c0c5bb8f3d16f23cc423e90a509ba218a025c04b001a055209ec02500c23b9c7a3815702b200346408c830952184409e8f3f0096055646783c918ea429209ec0611dce3afc6c48f47092e3d242548487027a3d0c2218db6827b320c0308ee7004a056464081570c22362406481531cbe3afc06f814101ae3d041ed805d078644542798f31214a2de45b28f3c821b0fe42ae8f4c81af00940308ee701ae03b63358e5e81af36240308ee7024a3a347a3913d005a0dcc7a580d70cde020a06bc0611dce36240928e8d1e8e03b41b98f4b1902320c6a38337010500960128f3300c23b9c5b282aa804b00946c440838aee3d32012c10d1e820184773913b1cbe382c75f81471e660604090802501063cfc0068f4706f23d2c298813d1e86035c276851910a617b45c08d4a827b14a4240410d8106146a06bc3f90399020e70583b1067a100c0308ee71e66020c5b280d7138d020e0308ee70106362402b83b1018a01b46408c8316ca3cf40868235170a195c85d86c70eee121c4e38315061e04f4194816b030244ac746826b024a091c72f81550c2104f60308ee7062a08d45c2864f1e7a020c6408c8303521e2c09e826b04de091c7a683cf0ef20fe472f8f491e8618b475f413d9e7a031403686eb02ee3afa086c00d04ed035e79e807700f24a4475f8f31079a0af442540bfa27a3a32041c3df07ba3d343bc8f4880c33624030818f1e8e0d640948e5f0c76020c0848187028202ec75f8f4901ce031c0c791ab1e7e00ec7a782ad180e17448b58b83087e382c7ba825707c60e7c7a14083831e0d9a030c18f06b23d240948e5f0c76039c06385b10b4a035c705803505460a141438f3d23563cfc0308f411b1a3afc7a48173018e051479e8f4900ae020c1198f3104d602fa030c0e71902320c09080b31d7e05141f18f430666075c785823300c23cc2041c3b9006a00345ae86e12176020c11a82771e65035e0c781291cbe0acc31d40bf88e20af4037813d0cfa2a7a006c5a9001a3d242b58ee701ae3d1424483dd017e043420586fb217605f404280351b1105f62b583e8821b035c7a283b109c63cfa076c0ed2279008e1d891171545003606b8f45034205f479f8d890046368c32390bb001a2a8c2d4400d87fa382c0d08ee71d7e050c72f800d01d20f6408643fd83420fa61fe8ee687b305040be8f3f01ae3d146c4802316da16a20becf4703423b9c1b58f410aea05f2011c1a1001a16bc2d280af1902320c011863a834302c4055855b1e6502961ec8f42801b3d1c2ba80a51e820034058817d0cbe3b9a0bece0b1b12063c0be83590cf61a3442386450342030c75f41a180da035c7a283db00ba02fc63f84871ff2110475f814502da068409e86eb05c63f5a1accee707d23622052c5a901620dcc7a5836b1e7e035c7a283b11e66034c6c480a50aee3d342b98f3f01ae3d141d8800d017e320464183370fc23d0c1ec840b090e22d2052cee70dfa1bec86b90bb0b560d62006c0d71e8a3d2400684890bf500367a480a51e8215d4705800d0bf73b9c2b5c0d31e650f4e89d8e8c801b362400680d71e8a0f7405f817d0dfa102c1d483ad07623d0c79f832d12b505f60c780af02f90ee68d58f3e801b3d3479980d300ba1584006417da1ae0ee2006cee700da035c7a280af001a19141e940a58b523d240be8d89014a02fc79980d31dce15ac72f812902922c8c423456b81ae3d141ee80bf0b561934363856a8b5702bc42388570c7505f60be85a99c1615d60678f3282fb035c7a28f4907ba02fc03685a91d1a01640be86eb0ae916a605880ab0b523b9c42d8f328b5301b406b8f451e920f742d4800d00ae36222d4c0d71e8a02fc2bac6f90ad7102c1d8851b9e7e0dac7a344e381ae3d1405883a9075a47d47a140d781ae3cca1fec1451d7d) (ReplayFast.packedGroup 6 0x4c02380131e7e00647a18025090e12547a280a51b11004e00c8f4300863d0419283e100ba007c72f8025001a0dd41bc8f451b123d2c065803722da021c01a86450dbe41cc1ae84ed065e3cf40b888211e62004c0c48ebf1d1a037c868404780323d0c0218f4107c201cc00f8e5f001a3cfc02383f106f636247a58087017a062475f8e8d02860162023cf3f00323d0c0128f451b12430432286d51ba220c2021c0191e8600941b58f3f06460dbc7a280cb07560dcc6c48f4b005314b47bf401b88b211ea00cc0191c16015c773801f1cbe0524014804b1e7e010c7a38025012e0ea4083401980323d0402b8ee7003e397c75f8d8909fa11047fe401980ae3b9c00d83bd1e8a0ea400f8e5f00963cfc0128c7f1d7e01bc06f816d028602540618047013201e400680bd03163cf41358f33048a006411640c3803e397c02b8ee71d7e050c0b680df00de011c04c801b077a3d141e083a900963cfc03c8025001a31fc3a8816305b2025405e818b1e7a4124135409587b60c8402e80cb00861bac851905f0cca1b5c84f80ff068606340f58094808f006c1de8f4500ae3b9c065801f1cbe0094023409980360ef47a280571dce032c00f8e5f004a0fdc023cf49008e05cc24480c28037015c773804b1e7e009404c8f450196006c1eb83f507f23d047a68d890ab22e3a00dc0571dce007c72f801b1e82128c2208ebf018313f46c4401b9b1202647a283db00963cfc190805d003611a402b8ee70196007c72f8043070a009463f90c1171e191436f861710d6173475f806f01be05b40a1866702761a243158fb5083e09fc25e87588037015c77380991e8a032c012800d1e9205cc24480470346050400d404780963cfc01280468133015c77380971e8d015e7a3800d0132382c02b83ed077a035a02bc04b1e7e01e4012800d1e8a362406480bf00ae3d041fa81cd1d1a02f40b58cc680af00940258f3f1b12430432286df21ae032402b8f47031a030474681811d7e01bc06881791e920fdc32f40d187b601e400690a3021a02f2060c0bf004a012c79f8d8921821914839800d1ac60a5c7a440bf803e397c06d80dd017d026600f804b1cbe3afc0a38d891e7e010c01280c1075203aa041cd63086e19cc89c8b5c8097007c72f804b1c16013c01481471d7d012e0258f4706f20dd47a28f4b07f2020a025c3bf23e900f624d84168053007c72f802901be3afa014cf471e8a007c72f803d004a36240148f43075a0302014cd8902323d14062801f1cbe00f403d802506d63d0464c80c11752191432383a9046a41cc30b904d020200a4773840700963d246b18e8d227a03bc04c8b4123ad012e00f8025018a01ec1b58f411932193436383db065a01e4068804a8053007c72f8119067a46cc0148ebe82333d1479f802516da3622068c4411d7e007c72f814701be191430b80d1027503ae00f8e5f1d7e051c6c48025001a3cfc5b68f451e8e0fb406bc4a7082d03460bc81771e923cf41fb83a71e6502660c0801f001a048462c81b9002e026423080ec812f36241f6801f1cbe003406380d10c961a3c06b81410292382c00dc09700360e8206bc3ed001a105c0128487092a068c0b98f4881a3031c00f8e5f006e00948b640c39d7e050c0d140a5a182326c307404b87ee2fec84683a91c160314205401f803e0422023c68d21ae43046c4401f808e3cfc0258e0b02a63b9c75f816d003e050424380251b1200ec06388d90345011e0258e0b02b6011c00f80a51902320c7998f4701a2127a052c04b1c16054c7738ebf02da050400f8487004a3d1406581a30d1a1a4486b86c71b123a540528f0b17c63cca052c3a9077e0294205404b9d7e035c7738d89003e121c012804b0185035e75f83d3010a36240128645108d0216012863080971a34020d0d7108d007e012801f010a3cfc02580eb0282035c1d483bd1c160104083cd890183211c0608b6a81af007c06b804a81d7012c00f800d01d60ef427240eb9b12382c00f804b07da03ac012801f00960fb4006841707521e5c11a89d881d7382c012800d082e0ea43cb8235046e3ccc8ce838e8097007c02580e71e8e0dec0758107009a15ba075c0851e7e362401d8f43004a05040758e0b108e03041d78b6a81d73d1c7a1801f06de3d041f0837b1e9636240428f3f004a054c77380c70a522e3a025c01f00960dec7a3404b9d1a3d0c7a3801f004a0dbc7a080eb0baa1b947f8804a81d7007c1b78f4107c236247a58073010a3cfc21b8f4907e203ac0a080590cba3b9a02cc03b1e82016401280c702de3a5c8b08b8f0c8a13b430b86eb103a3cf417181391d7d03ae00f836f1e823d2c07586450dbe3a4c2758b8d09d903ae6c48025108e11f42b787bb1c15021600f804f86ea3d1a00fc01f1e8d00d66c4802521ae00d200fcf45003e04240278f3f1dce050475f816d0231013e773804f010a0afc746408586d63d046c48379004a070c21b8f49010a11ec220816f028219f47548ebe809f0dac7a08d8906f2013c773800d020e036c07580e71d7e261474681c3086e3d2423d8441027a19f409d81451c162e6c1df8b9e827b362401280858c9600d64238e0b08fa30cc2b7401f9e8a0094006813d1e7e013c1b58d891e8200d433181071fc23d2406d8e8d086e007c6b140359e8a36240648f41004a05040a98e0b1d7e)) (q (ReplayFast.packedGroup 6 0x5b621e86230a7217946d48fde82b324d475a8159222505ae47480c282b3056407685211052056a0acc1591269056e49a8dc7126d056606185bb0aae190c4974157856e159a0aac1f10185054e0cf85da829303e460d40c5818a325208cc5a1023104f62638866827718345fe41398b96213208cc5991109043607e82930d5e079419e8f7280ff16ec31c86af20160cf49108294807f16ec31c81ed2291008e1c5802314d214b42ab874f00462ef45344023804600fc3a6813d14dd00fe0118a6b0aaa14a401f8a6f056e15b466e9112807f29ac29485c50bb1008e0118a69071601fc086402380fe0e2c08c803f14d6008c41984bf1b8e29bc29987b7185a0e2c03f8a4114c20e3452b892318f23dc2086c52d027504162c091ea80ff01fc01f8a6b0a5a455c534407f8716155c0118a330af60c6c3a582e113561cf416b82850596086409c9244807f14a45198023008216e403f903f223203b41708285071600fc51c407f8f061904887838a804704f4537802314660b9469f810c804734fc4f4838b004629ac29487cb020a03b404588f680470e2c4f48d3f085629a48ab8a41008216e466f84050c721c14620816114ae01fc08c90010046022c11e821d01d904f6298813c828b0d247e9413d827a176209dc13b1481050e26c8cf107561fd209ec5c714ad04ee4738040827312e425d8a6922ae29aa08cc0411336295c3e28924821b15ec3a591bd008101fe06187c5008101f61c681331d3a0b0487e81710d621aac359873b0e26431c3428fc308962f0c0a8858d0846109410f822100fe01f42a083eb20bd041e2dd8772820307cc33c40ff974a1952076ca25008224cc8cd8a9081bf106c83e4023818a008a06ec4fb1325035e2ab885e8187037c49380dd125a247c061891d067e03b482389290b9215642688c2708021cb430e890b0e7209cc06b891a81bf037c29c882901d9030e49085cb01fe24b406185d71d6a442a07fc0ed08c6411c208883b087a24a423487d9124e152c1a6837c81db248475a892501d71dbc3bf91ed0715038e231877481bf24b406ec53109aa248206bc2e707162464068c2d71721030e293852b1252455c49340c181fa1aba05fc0fd11f902966818982813f16e4465409992a2394c484409785e642b2023cd5d008d0256237924e810b1c3484b40838b9611bc20d85b9230608044648773119642dc0b880cb0e220f7c13787a10875018646a8ba680b316fc5b4404f88ce0b7c04981668097118c8b34041949616ec02b8ab91fae0104544805705ce2ae2021c74f186901060218b0d00ae2ae402082e11a5d01060218b0d0082280416b82850b76012c16540438082280416b828500ae23a4585854d008637040f2804f04860b4202bc8e91616312c021404f9572010c02785cf0b7a010450088a700ae14842968b0b0a9a07d40fb87b5097e455c52587bf15f62b8c2dd8b0306da2c3a02bc04f1496010c2e785bd0082280445386cd11d22a2458582850a6607d40fb84bf0f7e11ec57c8f82809f013c58680430ab2189455c85290082280469785d105c20b9c54482851472332c2b690e70bc23e12027c04f14962ae458686cd1a5e4764544404f961a010c8c782b715120c5c1708a4b21721d4a025cb0f007f086401f40439a262c42020cb0f00862ae48c780411511010e5878041046a314c4e0895703260c04365876f0b76292a020cdc5149500a617385570b9647aa012c0250052010c0f8804a805309d402780290082010c2e3859320660f7c2eb875f205a09d415c8f6d0a760de41b984eb1b2e3d847b18d9500721334190835d0dc207c40f781e90ff218bc210875701c63b3a027c2b91ed1012e0f789e4808f24540f689268087010413a80430a7634aa021c02900822f343b386d3004a24ac180827509d60ae47b68f6906f20dcc1bd8f611ec63d9c6cb8a7507b638646218129024e399c1598e90804b07ec01240418a6200a201ec52d13ad00a60fd8a19004b09d415c8f14803f3a246be81271dc100660bb8820801f021c03a8077199e003c40b401384ee3532006cf471b12003400c8f43004a0dbc1b9836b1e8a3d2c79f80c907560c8c014400d9e8e01040098ee7007a00647a1801f1cbe0094006913d01de198c75f8f4908b6110c694404180263b9c01e818100323d0c00f8e5f004a05046c480371e8e44f405f80ef1d7e010424b84a71e923d140bc844301921e22020cc9d01d900f67468f4100323d0c00f8e5f004a362401b803d0096175201ec04f1b1200f47468f41086e3d247a380131dce125c0c2801f1cbe00dc00c8f431e820c941f0802500823d14064916d0c8a1b7c36a8e931046011c1ca40419e82004c77380191e8600947ed804308820f144118e0b00821bba027c01f1cbe362474680dd00323d0c7a083e100263b9c0128f3f01063d240c28f47092e013c2838f44809f004c773818500323d0c1f08025218203243228b8f0daa216441880478aaa110491e8f4c8087004c7738497001a018201ec01f1cbe3a3406e80191e863d041f080131dce009400683a900863d140238f3f01063d241f8803c80971b9489c8ff10c9a027c6b940479d1a010c0278f4480873afc02180c91b11010e00f8e5f004a362401b916d010a1912009c0191e86004c00f8e5f1d7e110c06040358dba19a2009cf471e92) (ReplayFast.packedGroup 6 0x11dc23c80bc845b02b4468822d048e1c620eec0ad03ba21a211bc5b90ed908b6056806f00e6090a110c0ad00e601c447882210d961cf46054221815a077443491df05c2087444588df20321f020eec0ad046e2102056c21d044202b2097c0fb008102b609780ad011504be097806f00e2077416182e70d6d089636582fc83bb02b407687fd00da01c40ac881b033e07b411c8300825f02b4400884500de01c409741c78a8e160c2f9412f83ba207a056c22514da089441b80ad025e444411682f9038e0894037806d1be637d430c8dee845b02b40979158838f04bc23d40ad844a04bc11682df14da119c0e3806f00da01c46f5882702ce309405691cb211e4592116c12f045a0cec1d28339239508b61128a6c825f089416f8461045a0594847806b14da0a8c035812f14da203c8b59229052d0a8e23082df02ca071c1cd865d052f118416f8165025e421c22a91010b62098c1d3907e845b08b40478d6b21f201bc0388861058a0e2a116c461044a0b7c037806d05660a5c93a8def045a0b8a135c84521d6207a112c2a3012609ac462822508e222ea135c07304d6224460f88968547024c23082a305821184046809300de01cc15682b305960b9476e8edb05f2263405d8ccc85cb01bc038840710920b0c36087870a06223a165c0930596101c171c2e710910b2e03780711d96091476842c18b8613d493342b380de01c442282c5103d0ab6230806b185a30fc0f5842723950a8e230808d01260a8c1568063187e11448e542ad90fa0a5e037807300e20a5a151c87d00d601bc0398c2b08b2115c214842708d207ac46980ec852f236c0768c0b19d60b0a112c06f1126236c11288c484d701cc0368bb9043e1bcc389910c845b01bc039806d00e22ee437990c7043e218416188868443088436282df0545088636282210ff2095c412422185460b6411682d9044108b611687f904af16e4883422d80e601b4038822d01f6095c3fe823d0d461ce46058860845b01b403887930f3643ac35e8161047908860378071100a0774427421d845a088410e88250f520ab43ef80f704ae0a5a10ec5bd04d6087441e87cd0d8a2e5210ec26b043a0ab43c6421d84d603ec12b821d055b0b7436282a3901e467a135c26b0d02402c38282a301fa3bca151c0c31fb220aa135c06f00da2f240a8825581f2030a123c73b00e201cc60588f084872eb4458422d845a090c12387c1048608b412388d1108222c407d8bf4848f09541358825048e1c7436090eb052f463c427426b901e01bc0398071175a404438c833d0e7609ac1c58bbf106a15246a888aa84d701cc0378bad0e3a1b0438c86f50e2e1c145fa86250b7a01b491180fd21d61e6c3c687ff17721e9212ac255116d095e35d90ea84ab1ec441788a32152463c42a424780de01cc5d68fb71141090e11688c51176107c0378073089a008c38e86c121d6463c076422d8442463c31285bd045a213c40d806f00da30dc4078d2d0fa508b631285bd046e08b4011423780de01c4162422d907a20ac696801b0f9908860398071108223c48c7886921d623ac35e421f80e601b40388c01177108768c787d283e7399c74881251b2d07be06190fd02b107ae018828b1ef507a677a8efd099e3b820ebc2a716ca432a0a6c14d1375074601180c311ee06544c941cd8be63fb435a827f052a07b44f741c98212021c67e8e72837f2f645ed8610837327dc5c241b783a226220d6c5290a5a25ea0d1c1ed03e2277c2528a02830b07c40c241a1a1aa44020ccc51d0af50646794820f1b5d045e23785590916101c1548116829b25445228aed029a2a120c2c1ed141105f67518db5024e3c020bcc17911ea24340cd891282f30f2c4fa898682ef0d5449d40b98be62a0c35a9216813f03ec357401b88de006c916801b0752101c42f85610abe121c2e5846f013e05dc23d8c29088205e40ca8199032202e42418189185e297460740b987ee0fec6848cfb00e6017419280b882f3121c0bb801b075230a420381410cb631420bbc01b0752101c42f85610abe156424385cb08de027c68a817718ae123c06a872507de0fb438a8d011a1e20e419283a31d2505de2438199032205dc1f783ed1a02343c192807313c505de6588cc0813f155c465809f1852072468c409f9a4243c468a401b803616dc23785cb1196155c474838a8037006c04f8b15083623841c5409f88de172c2ab8d6b1195006e0bb84cb22ae05e429c856d142a16b404f817d0ab2469c3c287292056045c4ae855908be11bc2438e3f003635020bec45f0a72285425a85ad22ae15b423785cb090e05f4438877f0f0a1ca4815897f20aa1dbc00dc385003634820bed1570aae31340c2409f82f205dc8ab846f0b9605f404f813324b211241738557030b312c56e409f96862c1c2ab809e82fb121c23d817722ae15b4237880282f305dc8ab84cb02fa214c2ac811722ae05f442991a70f0a1ca4815895e812b02541c5417782ee06840bc818508de06b40ca8c7103462bc20d6c94f034714dc7754185830a140c558924d0e4a40ac49c41858efe1e1c92686d311662ac20bbc1a102ee06148de872520561e920bbc1a321ee1e14394817683470b9c6258aac834305f444d8ae7030b46f4392902b010505f62da84d482f3156415491a70f0a1ca408b8177a056252a0b9c5571699)))) (q (q (q (ReplayFast.packedGroup 6 0xeac8668d8515ed031625f853519b616fc390838306a223cc3ca8651010303bc8c68dad00c1006629a8db106ea137c7cf80191f360fe46ea401981920f6c29a805d09d63a4c19286e10dca427c1cb90bb1fe2020414281df05423d7c7c480191db1020629a8cdb097e16fc2e98c89047a19441988075088238941c987310102031211eccdb01b603bc8c68ea11db239cc0ba812521a108e62db87ee846f174c2b88514845f367c778406b880e01aa005c54d00163472116c1ed070d08866c285ff1b81087e59d811315a908765338b2515422c24854806083bb2cf48238b34838f0b648cf416381f60a420add241021105462988cf2829f344c030414b91d2270a09cc0fb027104367b785771ecd04064748aba814b029455b81010082255457c8356814b312c05241018ba2229429c80a5814a2922056c19f008102964748b04812f0b74179809702c605943f18ca5251d026e2ab89dc8133101c06b40618dfe01844bc80c30b76190c4b4406ba38e1d2c2be4061800201844b980ad12a20244484898300d6252406187bd11aa01f48c7815a80c311742f780c3130601ac4a486270b7618e4395806105b61d6c8a5897c80c302b40488099014a026c03040a59306155c22e80ad018601ac4a486270b7625a42e588cb08d22d0422b830709610246056806b129211940d98091185a01ac4a482dd2481024608080ad0122260c035894912e602944af810d0296345c429414b8366119416e903d0e7e1c1468d410d92e6257c056806b129225444c1833d17aa11a4647841c820301ac4a481b308ca040403d8ea482030404056916b20e225f44a8895f067e03cc04880c3021a30b45c181f11c0904364a88973014a1c1c218410180d6252405bc2dd08ca02da056c06b1292260c06181010206245c086897d035602b2086c06b1292024408082dd0c4e16fc130854b196a169c4b984e716a2257a081c09318290406231809100d6252431380c311aa040c0ad85f105aa36ec4be810d0eea0424080410d8206056c2f8806b12920b546dd80c31212363c149895e8207235466b80c2820307c45e840ad82020562048c0ad20160242056c1e5018601cc035918f1291024667b80c280e71d4c0ac406b80d605ac4be406f825a1644470404f81e6013a035c06f00d6056c38f80c280df01ac0ad806f05ae030c038c5bb0be61b4c8ec82fc80df242406185bb122e01bc4a881ed0d3d01be037874b018624244af810d0a421bfc2bd406fa37a257a036c22f050501ae6f080c280c716e42f940358a5248c2004d0fb18823044320921c800f0e2c52289a314ce28ac5d789ea8003344c0008007043a000400486810e0a207c437912f10ed000600080350ff200d4004800100de01b43c9819301ee08840a54035801201b4038823d02c21b3c18081932212030a004c00100c61f1c12b87de800f018c10e806f00da1f5c004881e800300d40008091000e0104462806f00e601b45d6871d0d0e2f240114001800e01bc0398071015a1d0c38d8103000241ac003807300e23abc4634001800e02440358623015a1d0c38d81030dee1d1436086870e761b1410e806f00e2053c43d82c30002215444882d71b31053e05687430e361ce40378073089a16143b640ad800e01cc03880ad1816040e0378073119a113c45f40ad8e2643cc11b88ac8123018c039807101221c6439d8c0b0fe5024600380630fd201bc039844f0fc900d603180910fe6018c00380350fd10246003806f00e602445db867f0d0e1c4c5fc90f5105d0246003821d00de01cc036881f10f62fe438e8687001100d60398c1e80132f244374007800e0024039807118161d14360806300de024416180350fa5024610e826a806b01cc0388c0b0e8a1b04343806f00da0b0c40d815903260772004c21d000e018c037806d00e21fcc430888705861afc34288e50715001e03580630d8a0b5c04880ad038e001c46d845d101e459a003c2d700d6018c362807300e2302c2ab87450e861cec39e86870dee1d2c10f80010fda188c22e875b24a61fc2000c009000e0004037807300da01c41db8c41186a3abc0a8814f03260d1401a8102843f0b5c03580630d8a01bc03687db112611748b387a5032620f40eec0f70295071e0ee821f038e1f6a0eec7f31756225a0e3c07300e22edc34186870e76071a056c09105ae0874443886d043a01ac362807300da01c46058557043e1d0c43e86f70c4611741da875b10ee100c21e887f0b9612b425c8d768123087403980710122221c605873b186a207a048c06b08be018c36282d70a9e459c04885ad084e08b4039807118161ce45288eaf0eda0b842dc8799223e22a2048c2d70122161c2c0806b08be1b142a7916700e601c460680ac81230244234806b08be1b1416b854f22ce018c0398071045a142c605409180d6117c03186c505ae153c8b3845303ba0244116c7f311b6066c5db82218d0a1b4418041dd88be1b1416b806b0a9e459c03885810b0e02b42ab8ce0815b018c3f988db180a2eda048c39d08be01cc0388c0b224a155c39e873905c21d2c3cc854f012202b41ea83531ad61db2056c4030af901ae478807300e244142dd884080c7018c0b080ad188222c2031c0ad00c62f7c40a4063815a01bc03688f100c629b45f885571be9018e0ee822d044201ac046808900c6) (ReplayFast.packedGroup 6 0x324457941259a6631ac62a8b99023e049c60940f18b7a053a069c5bf0b7a034c03080c318d207c45dd8964818f181c304927f02c900e601c81090b7a2dcc05dcd1311a900e608480970a4216fc2de80bb040a031c0618039138607c410b4039818616f403082050c0e16fc30485fd0c0a2f3c0df8763053a0bec10b8bc703e200e474b8cf912b1031e08486070c1217f430280c7179e06fc093829d178d031e09281290442311205dc109012e148430386090bfa16f430280bb00c203c4243837702662f3c0df8be1018e00ec8b682b90c960bec182868f034e05c45ee41338c0e16642ca85fd17d21d94320863f0afe154c6c584030a3e12ca078c5bd00c2030c08485bf0c1210fc66a8be713860ae4182852f0396056205dc1090b7a03c405d843f18aa04a45f340f18b2a16742de90cb22420ae205dc0970c0e17f408480f109660dcc25885bf0b7a06248a180bb0056005c5c982b902660ffc3c58d1311aa08c2099c5bf0b3216542de8fb281e3025c30385bf0b3216542fe85bd06f612bc6a4818901e2413a08fc6070c1234c2069cb8b188a181c30485fd0c0a08f409481bf01ce056a05dcc450c0e18242fe8605171608f40948857037d02be0d9879c812f344c2ca859d015e02ec176809706220c2442d82ae816330ec3038609025209245e8811f02b5025e05780b105da16f403086090bfa025c18c81870479025e2df85bd19e601846338b5505da181c2ce85fd060a034c83781330212094404b821d042a2dea10ec265043a08545ba421d8b7a018407d859b024e235c5cc843f09260872099c5bf0b7a33cc0308c6701f62f3c12c8bc681a716f42df8cf300c2319c07d86070c12166c0c4811f0396490422a8cef021200f45e58133043902c62de80610c0e18242fe860518ba091c60b811f2482042446a834a815f16f405785bf017a09ec05882430c0e17f42de8365235a0fcc6e786a4816316f403086070b7e16542ce86090bfa1814188830919b2319c67980fb037e44ec15740af8b7a16fc05780b101a609ac13882571a26018450c8c3b16fe0a5e124812910ae2f42135c0d3015e16f415c8cd904d60a46298806084d716f415c8c450c6604a411e88570ec509962df85bd154a07c4515403d8b7e16f401e42618aae2aaa121cb550485095e2df8ce30f1607ea128c5bf04a22dd45bd8b7f172e0962128c5bf04922fcc61d8125172e2f3a124c5bf0252049c5e381a117ed08f611e8c02842f018410b8be8848f049c5ce42438b7a15b43918d24847b2e2c0938c44846f155c5a9423194322f42110c29d17e5080e07c8d5e82c7067c0b18e8a838f17c40e3808a80db15642e4806c83c7064c061406d80da40fa0a1c4b90285077e39f87812332491a062c3f70cb9027e0f884d280af015c85480ec80631304261854d1b8600c433684e880e301c4429919514b501c6062809f03ca296c0d78ac7205e2a4c16b8070813f2bfc52d80c503be2cb42a681e309d20cf404f896683c7077c29c8b2c83bf23a452d40c594b603145968a0b040603142968b2c818b282c06281af158e259c0eb8b2915fe16e491c41d78ba206d629c88a4818b031442941af835e296c4b38aff01f63fb20d7ca5b04fe463c549414d9a26214a062c0c514b504f61c285448203053406bc13d157a28b406b91570201035e556813d157a411c0208407157e035c55a414d9a262b0209ec88d1ae9046e7f685910b8103560fa81e2818b14c40f687dc810716fc29f40018002020a04ec001153102060008a2880fb000433040558002046a00cc00108e9004600086ea801f00040084007800e12fc29a801913aa015411884e10bfe361430585f7001e14c4043915700fa082c04e83652302144483b8081018a0a8415382f5191202f4874813b035e035209dd0cb00c103560c781b50cba035443c87d10299031630685ff04ca0c648ce80d320c9027629a8d83206102061288f611ea63d947b78e19075e14f457b407d8a6a12fc2e9909b03be145a02ac4bf0a6a0064270800713aa18341428ffe8033001c00780870a6a455c25f85bf0ba60cf41a4835109be1ae42b38c89003204f481887910aa603bc5d1918d00aa3bac45285e70c02180c5d0807d05a2481412481bb120101f690782f922fa480c86591890f9d01561a4800f010e0d4435c85d30b7e12fc29a8019027a14c4003856724ee322426f879101de2e8c8c6806103ae07ca00cc365001e021c29a85d30b7e12fc298836b0e42159c1a483510d72322404086510ae20152003c00f0a62021c29a84bf0b7e174c1108d1711c60d841a485f70f2a001c1b580810ca2082c11340078002003c0438d1711c617dc1a485bf097e0d8435c860d0a6a3ddc110853122ae174c09e92770ca21efc742918d0276354c8e9809d000e006440989fb143a26446e68a1300fa27ba00cc8d503da3962007c53522ae12fc2df85d319b6344c11e813d24ee00641108d1711c60d847bb83490c1a3a1400786510d721e548c6813b0852474c739809d1aa6001c8678d60803314d411e80c500320fcc25f8236803312fc29a823d24ee3e5409e80c5070200641bf423d818a077e1b28570818b344c29a84bf0ba640c402a80c506d227545be8f6c818b14d47cf8363097e145c8ab918103be0dac06241df8a6a3e6c8ab84bf13aa13847c88e850bfe)) (q (ReplayFast.packedGroup 6 0xdfc2cb9240834f06cc03480d9005e342c41f408580d200bc6859059082a103c41f406984e6040c042859f0b4e361c034819d20b22d5c1b790f10a2906762f792371a4d01a60d980690fa9021623281b305ba02141298164831b344c0c481f1250d0626597806114e6466c58b417f8f4600da0bdc54d05ae0a140fa822b23fa31bc683407f9f1e3e2c2218ed4803328bc00c88e9158900660c4817b155e040451785bb159221cc620873b0c82006403884bf0a662a9c03f417b945e05fc0bd89ac82ff152c5648189011e071c4f88dc514f500663b7877f0aae482c476903d0a521fdc65186c904ce0e241f2840902fe00620bdc10101fa05ea027c04f21f906266898aca82f723a456286af19ae0cf453d8c35052600fc7f691bd0e7607944f8827d0efe082416b8071190a2b2200ac015174505b600a8d9c82b700546ac4157802a076a099c01520f5049600a8b94823f00543ff4115802a18f2085c015077503c600a82c681af00542b240d3802a1eca063c01510b902c600a918c814b005465e4097802a2f5a042c0151fed01f600a849880eb00543084067802a16ca01dc03b008a35b202bc45f006d01462338157021d00de03380371896019c04b8ac301ae014456680571b7a24fa02bc0970aae2b4a028c06703ae00de0338051087a407c04b8ac30162019c21e901f012e28c48238ad1096e172c01b81f10a4a15643ec84011a0a13e44f9872d0e5610cc16f820700e90146058805700a2030a02bc05711d2248a02bc09700ce015c56182b70fd61f640d74057812e019c02b8acd1462035c2e58dbd212e021407d90a90e060454624872504de123467a82ef033a196403e405780ce463c15b87eb014a031c6de80570045031e06390a90ab22992063c559153902c604b8acf164225b45828a632152463c54d4097812e034c0638a6300ce17445248557036a030c058802281c716e413c40d3812e0e2a064c43d0bd1031e93080971a7d02c66de8a54815f14b401e904a812f23a403385d1012e06d4590896d23362c1204bc097015e02c4063896b0082466c58f40c78192031c4aa40c980ce00dc04785bb033e0294393849115d102c6507891113fe1c9c50340af966a16ec3b68fbb167e47b45904097812e02bc01b81ed0d9a2a6c16c8285010102be05780b1097e019c052807f01f625ac063c00112c102c62dd85f30da635d459b921b12dd02be29c8066812f025c0eb8066812f019c11a82fb04ea10f40fd81ed1e3902060f685bb1b9101d65678ad314fa155c14281de80cf344c63b8a6680730b640d48164806f00dc47f8955054a08044b040379a2600dc04080970072019c5184039815e132c04b8193007201d404090470ba222944f3852106021b2c397902509a6485c1b840af812e064c0408075090e20a429085391b36077204bc0390102262c03a9047139e26642ac82eb03ae273201cc0750102411c01b816d012e27344d789cf0b6e17242ac8039134a0b9c3bd40398102025c01b8075208e273c0b689cd0a46188c01c89b919ce26fa04bc03700ea411c04b8a3114ca064c2e4855911de0a0c17090931445025e01b8075015e05b407b85bb00ce064c89f8097153502be03a85d1114a14842bc4097832637a44b84081806e2b544e88193101a476a03ac075133223fc28789be80eb344c01b8075004628c408985b9149101d601b85bb043e16ec033811300de0102033c03700de035a01cc01501c500de01c880d19da00da01ec1f1101100e61398109007a3bac15b853908f6014401c8e7111d22302028c8e912d900f6139918f1332288c011801b14a900e607b80fb137d00de5338037154209fc4e8812d161100de01c82f1168a299c4e88285147208642ab80371bb500e6509880d0c72402c533924b231e2a8201bc0fd1611009e02090b3004500560288015004e00e401b8cbb192631ec03a8cc500ce00f4657406789d600540338cb3031a11fc3734067802a0202028c027006e00542df85bd00ce07ec0e9912d046a2e4c0198051197631ec5da8caf00ea2e141d88cc50ff632cc040c373197d019e0138015170e31941078c7a807300542df85bd0071009e00a85bf0b7a009c01cc53b16aa3312013c02709d600dc00a8cc519762e1c2828501019232cc6648039176a329c14c829d19562ffc137817b0102019c04b8cae807300546628cbb007231942df86090b7a181403d82630143344c50c403d86f232fa01cc0150b7e16f401c80a1036e07ec6578033176a08d40dc4027802a00dc65d85210aee33242888381007a009a04bc78f196d00f62de85bf18ce005404b82b9087e14c414c802f19e6225401e40978b7a0a4201cc051014100de01b90f106de00e429085bf0b3216542de851516a900e601b837b007101de2ab8b1c80eb00541098b86807300546624037802a32fa013cca7002b00dc00a8077004e01d46548cce806f025c29086070c1217f42de8605006e00e408489c7062206fc46a9233120d00e601b89c70b7a0c4405740378072025c06381410a4216542ce85bd01a60ae417d830501e230ec5bf8c6d02e202c410b88dd040a00dc15a811f17a102c661d80b1052d03c604b80390b7a16fc6898a1901e2049404b80390b7a04cc29081f114a6297c522810b09720e2a099c5bf0c1216f45978b1714e6425c38087131872) (ReplayFast.packedGroup 6 0x1602c807d03ba00e416c85b103f23fec7ff91d307422cc480383990312059400284e680fb17c416c81dd007209a401b82b30b620e141fa83f9059a01848e982e101ae47340a64059811600e68498089007211942f8805903120b64046854f0126209c03e816703820f44079833d23560e1407f821900c22ec439f872b0e0a416c2188150811b0b8401c800b00b206242db808d031e025c04f89710201027e01c8059001606242db833f03b5025e01c800b011a053c0c7805905c202240c4828505a2086403084b9248a1cfc3a287050da6027c2188096813f00d407d809785fe0402046c03908ca0cd407982e1011201640c4828505a2018410c924722461cfc2e5870519fe08ba044c03908ca17c402c818905b2025c01a808902ce02341598091006e0e148d585a30b6205b416880612302086425c8bb10e7e0dfc3958521013d023601c800b003a0b64232808902ca02340d880c4811b119416c82cd0b620e641348036811300e4005801d08ca0234044810b04d208c405e410b812200dc0fc81ea818b09a44414097821600e616c8039012e153c049811f0c5213c469e813e812f463c01c81dd05b218a404b8133059e0b3412585b102ca09c40628036826700e40ee82d90be20b845b1824b059205940c181330566423c241413380c20e148e6814d0ba604cc84783a080730b64103854f0126047c31484f11a7a00e2103c059031201842ab8251061a081a128c06100b2062425c85b723de085420f85cb04a21dfc39e875717de491201cc467012600e408f882709e20c2c20687a6827f119c0498039104e2dbc09f80bd04d60aca02cc2c3231e018404782d90aae00d42a68059071a16ec31c876d20161ce42a08fcb0b1e086414781e50c290b1616c82cf03162d9a161d18f003a0b642f881dd05821d6c314823104d212740b2808901790a7614e8f988583077416c82b3012200dc03c85ad06720b0209ed2490312150c25d814d0a8a0e1425a82d903ba04f413885b103f207dc93582b5058315340f58dc315ea139a15ac2d90b6249ac2d1808b1ffe09a41cc879e827b04f4159c1dd04fd0ab6482897722a62512085c10b0be2024c16f84670a9e059c413849d00fa00dc5b08750854b00dc9148270854714b40c44059843e016410a40b7816e09cc05d40b781e602da14fc5290299094e0ef81ed03a5004e18e8075019e094c009429d9f3a110c76b40b98b6e02e2050c18903e200d4050429b85b23fea14bc5d314f1096669f825883c704c40f191da852308648e1403788aa00da13fc457006d09c622c803684df116c01b426b873600da134c477006d08c623c803683f3109c01b41f7885200da0eec461006d05ee22e803681ab03540bd40ff85b2077200bc0170bbd017629681f880b316e46a140158512005201acd3f006a40b43aa8c670e9d00d611880ff042e016401a806100d2035402e80370f7207dc1b0405d888e088a01ac14d00b20b5c0308559050a00d202cc05d0bde079c88e826b08ba0164134426b81fe085c88e8023080e2324111405d83be447407f8217006e079c62087730e761c6c02e426984f207d202ec0611a7e379c02e82bd1f9503fe69f826701fe00dc88e8d43044503fe118911d0ede1d2c11185cb119611a465691e101fd01a625f85d300d1099e0ef802300c246f43bf91ed0445096612c806103ce44740ef81370012062410b854b1f9233a46bc81e50a4234e40a64265a48a31f46234251a3da01820eec28d1ff5076e4b8821281b3091c3b0406183b601841c582510235018603080d907161c7c0ee402f9a2600ba03bcd1300ed0626689818884c3344c13042639a263bba09dcd130275026e689809a839b344c0e642599a26482212bcd131ac109466898d668493344c5a742479a261c8a122cd130f91090e6899218847b344c59542379a262272118cd13108508be6898b008457344c54b42239a26297a110cd1314fd087e6898ae6843b344c4fd42179a26291210acd1315d5084e6898ab2840f344c57742059a2622620facd131475079e6898a2a83bf344c52941dd9a262b820edcd131639074e6898a04838b344c50b41bf9a2627e20dccd13150906be68989ee8353344c54641a79a2621920cecd131369063668989a882fb344c50641359a2627aa098cd131345040e68989ca81b7344c4e440d9a31e0182027c6392016013a030cd13163a2aac030838b015303ec66b40a79a2606ac8f281888123421c01b40858ab208da034c5f1050a019a02ec557071a3f0c2c6854080a7114c01b402184460b7401080a900d10086010800b0126091405380a9033a1a9c34e86e9038a17bc01b85f102621d1c2218327053e014c5f883a50de20f5c37181e70d861bb418f805d09120114134813501d901a62fc81648043159c11185f905ba0c4412781648017189c0108c8b08ca01642a6827300d2238c6898c9f001501a6010846500b206cc6c0824f044500be5468cd714a50086689808500d206cc139802f00420a6c048822f092a069c0d98069010a00bc2328021053609cc048822f092a03640d48cd1031243b4234810305c2342c313814105f614841bb8299107e121423b8b4b1d4a05f45c1818d01b635ec8bb8e86835306cc23282dd1bad05f60be807718321cd43bf861f1665069e04281b30206119416e81a707f6))) (q (q (ReplayFast.packedGroup 6 0x1202dc005132a0adc0028a47018609cc01187eb17a6293a02cc0050fce21d42f18dbf024e3a9a02ac12f004500a60148977245a253a027c46d0f5500e601c8cd701d900e616c82850b721d543b68fed0e763eec2c7858b04ca2d2201ac529006200e4038803508d628da01cc0050a4214b42e780070bce180c01c8a351ade2964627815305c2072c51340398a5a00d400c816315f900d62358139020100c6011850f008100be13c8158805325dc2378070803b11c400e4025820202b40bb401d88da258a007ce7110ae22e2005cdd11f3900262e58c5f20450016004822303be001400580b70401002e13380098016007400480a7001d00768c780048017002405d8cd68013001400e8009001600bc81780a1011e00a4012402f803a002401c81a9005303ec0a74025808201dc035821e803b002401c800f823600ba004c075001201842dd8005016e1dbc3a5855711d2062400e8d750afa05348ab800e803b16ec00280b70ede1dfc6e281c523da05f2007c0ed080e06e2004d11d0399001600e8009000a06740fa82450b7217cc35a803f201a06fc034822080130014004801d004a003c2dc800503c5003e2dc80610ede1dfc01485570b7217cc35a80fd052a1d5439d868700620b9c17481a7025a030407a82811bb6163c0228541064618dc007867d0d421a642c58bc91782232a018c5b90ef6162c096402980c2063404d89a105ce016c528862100ae013a012c0610aae00742dc80050ede1dfc3a580090af614840128029020626844389157100e0922014c01d0b721dbc3a5877f004a15f42bd85210d9600240148205042a21c417e830105d2065c02a402580d20092014c005100e13dc0f28293012d00760048061000a040406d821f0aae498c0c4911d19d2044c29088070081002603080090aae007403481d3000a036c88e82530d3d007608081a90486041413c4009803a0024002818d04561f140a74009805216e47eb802900c2155c00285b903c60b8400280690012095c05a91c280130b842dc8291001100a600e80050442067403481bf00c61aa411681f4803b00142dc8639201609e40ce900d03e90016030911d0062001403c8029014a007410b81b9043a0b7c173876a803b00740c48557223a0a8c0a1401d8062001403c80a5003a077c0d481d30486379200ec557223a00c400280790052029400e8217037208dc10e805b05ce00d4290831a806b153405e82a522ba09c200ec557014a1db47dd8739006a00741738d4f1bce1884027c385016500760438c410c821bd403186b50da6155c03c814103ce069c0d7801d03ca0a3c14a858f01f60c0417e85410afa05c41748389080e102404e403590163102018c00500f2040411081f50152053a00ec54d0aae0b7c2908f7709d234e425a8031067a20b406880d2800b001408085b9003a00642e580d4803b00140fa8ddf0441001600285bb003a023402c82d9009e018200ec0050b7600a42f986d30602063c354839105ce08d405282430372007401a833d039a07b46ba80f30482053403d80c51fa500d60f681070e1216ec2f986b5085900760c482630039001611a800500521544030860d006a016488e804f850a155c2f9876f0eaa33a466f86d301261dfc39d852108060c040f28c85031e0a5c0a64035846a0962002c00503ce038c0ef4029a23a035c014804f006900a603080d7011203640df802902f903660308dc504b1035e04481a901ae03648ab802480ab172c30d847300aa1be420540d9811209842dc829f19d1035e0478189011223a40f340898112001206ac0610aae001404482d90426006462084470ef61cec8e7813c812f008c88e81310336025a069c469012103461c68ce5076503163068168817b16b40fb87b6817311c4038406980d206242fa872b00c212e4682803481071b1c2054069806a00e42dd80610ede1db43a5877f0e72020c04d80d1029a4784034408381720a4c06081e5067a082484e82470a42010a034c4bf0be2153401c85d3010601a405c80d505ae22f41428d3913aa034c19e80ef21260b8411382990276063c2dd80c112e2067205cc0390b76036c080876f0d960c4c0a740b58432376a059c46904fd02ae7118ed7028e39b2053c18d01fa06a2052c1dd223a1db438980a7015602cc055911d014e182c00281dd0352040417380a48167107403040aba23a17cc369860b000a119c0dc8b5f0425029685b85890149029e232823d03b902967e78060813f077401b407580ea023401c82750572001c06c400585b20a147fd8219059a0b848c780050b7201e47eb875502c237740fa40938da61aa404940978046460c11140938ac608ea046c03903560622044c5ff0072029a03ed1d91a5d01e6142803900ea06fc09a82d918120e4203ac0391971007619f80b8800b001400e814d0ab231843a48fbb0d9211c4117401d8be2016409281010072074c00e82d9004a05147e98351051602040ef401d8be20074092808a800b17c40ee800500f202ac05980b5003a0acc09281bc800b00e416c80050b5a16bc2d080a4800b016403e85f105b2077403a8039000a0acc138849d0b6205941668ffb1ffe372c06790ed00723a142f88125004a00e415a8247086a3c82002c05900fa17c409282d903ba01d401c8005006e111424e8165058a0b645e29007071d) (ReplayFast.packedGroup 6 0x3b60018d0c81d7000c17640e3800635ba070c0031ab5036e001867081b3000c6dc40d7800613ea06ac0031361034e001917c81a3000c42840cf80060932064c0031279031671680048183229400240bf8006483a05ed17f000902ee0019126816f411c00240b580064812059c00323f102b68b380048157000c56e40a980064312053c00316e10296001902081431c84002409d80062b6204dc0030201025e00182f88127000c13d408d800606ea044c0031271021600189428107000c47c407b8006250203cc003128d01de0018a3680eb000c51a406980062b6a033c53700090196001827480c714e4002405b8006243202cc00313c101362368b268093000c4e34043887a001201bc1d7000900ce8ef8158805b000c66140198006006200dc0131329005e2e880048017001402d80c30036002c021823505ae005c29c802d03e23c9c0ea81ff006601240268dab1c4602ac3b4402d8006016c4bd8f670ab2347c7d04017802e002c0168f9f00360b5c1688ccb001a08447b3901d1e4d00b67cf808700b616bc02187b70359002e00d8285000a173c29b85e70c02411c76b800b00b6010c00d82bb20fe00ac2d68227054e3a6c07081751c52434200bc00500360a3400b85cf208e14dc2f380430016180483f81f7005700dc13883f703f9005e002801b051a00b40158cd30ba2017c005804303ee045403384c90ada039c29c8fa11cda325c2f58d8b0c02005a00dced700b6056400d80591ecd01860028003051200ac2e8820d056247cc8bf4059800600142e8828919a60bb417c8f87055e00548bf82bd01de3d7434b81568037017c005800300be016c021815900b23be402e8da100360b9c7b386351f0d006e00188f90036250202fc0c90009017616f81dd2481002e02d801d0015016e0018dab00b23be409488751cda215c1768f6680b3000c4e38f6680af17a400240438006243a009c04300ae004c0204057800a010c02b88e903ae256202bc003008604040c98051800616ec8ed81008087000c002810101860c4c02186cf0da228f4320872900a2411c6318a4e80a3000c0808be50081010e0018101008608e45264043808614a46bf4043800a000c08083130d96064c0eb85390376316c3b74013800616ec08981008007001415b80050006312c0214003800a000c009805100ae016420d805b04e610bc85487010e163eec33a805d0256463c0768195234e269a02ec0050026042402e8e6b00b609cc0018111086e39c432d80e480bb001480f83731dd5016e0018059083610bc38586b5231e07ba02cc00504e6016400988fb000601048c7801b02b101660028eeb000a004c08482730006015c290853900b20b6c16a81fb0346396202cc0050082000c009810900a218942378e710cb6392c18c819505c213fc4e24003800a014402b800300b601c402e82db231e2a1c87e86ab1f7609cc02c405d80060144038805b00ae27f40f685590a52066202dc0030026015c4a980f71379000e0098057000603ec05f4003800a014403880130212015c001852911d239cc29c89648007001402880710026042400185390a5239ca001c00500ae09cc00981090b76407c02d82351dd614841bd837306f239b46a28e6b1cd20194435893106421b8400186d900ba39640f8904318620d0a02ec01302121eec733405b8026042402b81fb030a396202cc0050026042402886250ab2446473a82e106323fd42b940518fd60012021c0130296015a009d18f0025002602a8559001100862e485cb00e1004e00282dd00ae16ec312804300b200840098bb3150d004e0028013031e010c02c80211dd60b7402b85bb0c4a1244028800500b6312c572405b91d2015a02cc04302b2004c0c780570b76124402c800505ba015c2dd86251766253202cc0051dd60b7402b85bb0c4a01460288bb3205e14e40c24043802606cc07680051dd6148400981b300ae0164021855912ee323447489748087010c02b405980ae02a402040218a1e015a009c00500260b743f5827300b6189418c831d0282407c8ce81cf04ee26dc0678ea502be07748b584131672143444f8741041a10e414e800d0042083c00f4021801a15bc10783791c062db47914013800a0b74312802100b2004c7524059800a077416e8625063a3bac29c901f0bba00843f582730632015c02c815f049e0174865818702b501762b68dd1003a3ca47d481f101090166002827303ba374480f82dd0c4a3bac1bd837906e614e411a87eb063205042098b3902ba083402f800d00b2068402e4059800a09cc6e8901f06f214e417d805911721ebc24480cb034a0f7402091b10d220cfc041400f801e36446d7405d9ba200740c8404f83f6007c02788b880b7001416e8625063a0144802405780c2001402b805d147a016c0618273004636f43f58a4280b314841bd805880bb00141c5805b04e60264011405b800a291c02b8a3f00b60cfc6258a5880b70014139802300ae28fc203901f1dd600141bc837b1f59015e00282730046016c02b825f1ad603aa02dc00500ae1894139811f04be01441c58a59144204dc4f2405180a2001202bc00500ae312c00280c304e6008c52c8a4d0406267202bc00501860424139802300b6018403180f917b601743e289e5021e052402b4063800a1fac1398023132e0aa44cf4061856e)) (q (ReplayFast.packedGroup 6 0x4a006c1fb131e395a005c193250500260018109046a01940468e49007e03f2003c0c3000600fa002c0030136001406181ed01be0062002c09b0006042400281ed052a1acc38490970031001611a8005016e00dc03b840100e9001604680fd00ca3922001c0a1021e00144838003018607b46e28159050a02dc7f187550ede02042c887330d9618341808025000e270c02c9026800f48547e94003800a043c05b8002800b03340878d74800748e402a400180be0014000808d000e019c084800901ba000c6d881291df90026061800511d20022002c00b0002019c00280150092003c008800c802b180c3008017248200c414482ae8023019c02b801706de086c15780d10021003e8788001001e180c0338004801f002c00780bd0556000489e801180ce00c4002400f8002159c00580170a02082c2888509000a0dfc00a860115ea46ac920913d0e6e02ec024822904de07cc00e400b8ace000403380050c02180c008800f01c2025c14291a50416002c01a80b480170004033801100160124006c10d1ed9002e0008067000a180c300800f01c2025c8d28011000e159c015924122d63f04005800d1111003e0008067000a180c30080070306061c0c5920305ee49040b2841321aa0244077823304b6003a008c00100ce00143018601000e004407f80bf01e6029420b8097030e480c0b28827184609fc077800e8023015c1ba800100ce001406786030c02001c14282f7081a02a407085072346029c00885ad098a461404580531b0206dc03f801f003b00747b5401f8002019c00384ef1172007c23884cf00990046000805706de019c878835e801f013c023400d88ce1dc4045400b854203c2004c109011a047a000c0010996003c010800921aa4404865816a8013003c08c80210052005c02b8001004e0dec1b985670016002477a8d711dc23bdc01d81550642308407290cb028202c45c18dfd07622a8c329909f0db621ac10083408013000400780210012355474481552196104c106820f0019002602b80010052003c010802706f6002c06583731aae05bc00480c303e23c947918d7d07b6070c6b48b8f086e1914794801116b615a4796400982de015c00b802706f6002c06583731aae159c29081190b6e049c86587af003e369c20980b1008a00241ed8b83046a083469a800d0762028c1368ce8804f230c0f4802d024e009a016c4cb018607c40d68f2a804f364c6d84021802e003c069808d041a332c14382af053603ca007c027005a003c6e89143228a05fc030400f80ae009c0168031000a0dec01080010996003c05c8091024201740758eed01d9003e02b8027005a00c4002837b00160084038811100523e3c007809e806318043018d310055003e77d8057019615dc1ef8fa71ed60dcc0758daf1f26003c5c7402d8042009c02b802d227a060404880db01723daa010c0170002132c01080310302159c0ad40318ada00042ac8eff1b6604a40b5402b8c022a3a010c0210056392c209885701ce03ac880820d090900ae89d818101b6399a010c0010a4616dc2ac80210046030c0cf80191b7a026a010c0210056046c020402b8ab21fdc24488ca804f042404680271c96009408d80fc804f0424015808d1b1636940138025022e0322014c05700020cf41bc80050c02180c01482bf01b22a54015c08d019a0402014c05706f200143018601067a00040148b6104520b840159203016500ae2db808d01ca2a54085402980560cf4000808d01ca00a402b801706f207242b3834f068e1ae408a402b806200ac02b8379000a180c30080b2805316dc01440318ace005c8d580e9022900ae02b8379005500a654a80288057159c00b80eb02ae11f2004c4cb020e3572000c00900620084000802b022611bc917402b813636f42ab80aa8003044c23780011632232a004c0310012010403180050bfe180404e825d010e1ed401c84e909c240dc2d68017023a08fc0154039804616ec19e8c1d200100c600480390062258a01cc02100e2006403180050c02180c01c80c300d20324036807d02b101a62ac801711de0a0c17082d302b100e6031802100e2006400b819f0072143c2ac88ef05060b841698a86807300142ff802100e2006402b855909560a0c510856d1dfe023401682c102050026004896515fa143c52c40098072015c0348469005a2d6c00491a70ab21dfc77f870301c601bc08b895880df425c0494039824a11bc011804112ea0154037803913a50026020800912e9049603485590249027e0f08419083e027a092c56d1f5101a60388a71168e01a44bd87271625047e06a8ad6822715b42dc8b1919b904060808e4a81db01940fd87ab1e29011e0fd80471e2903760468e7300b2392a050c0d701ba095404d409d8ab205ca049c19f0135015e02b809300ce0282049c09d1f4622d40498f68813b044c2b68f6901da0274053800a813b01c4201809d00c60caa04ec46908de008c04e8b47007a495411241138ada15647d240d385620aac14280d2821f16e42dd801a818f004c4e2403580ce45c40638b6106fd000e0018034804b000c01240dd80060372085c0030559001664b8004820f000c4d94105836a0012081c1c70009040600181d881ff000c80a40fd8006074207bc00302f1012e025800481eb000c6d440f3800649b2077c0030c25) (q (ReplayFast.packedGroup 4 0x429085b71a7e33a2002c0670001000e0318001800600dc003800b00ca00140008eb5011600ba003c00b00023ad43b786cb04f20bf46f48158800300040058003000e0b5c2f8854d018601e4004807b0032155c04d841b115e217c4708099067a100c041875101110026056804b003200240bd40078186056400b80c1000e022404780d719ad001e03d806b0aae01e2000c00b00b63ad406187550be6058435a81ed1bba47a40008007043209f414d4009888e0222001c00b0186000c04281550a5a144a001c00b00063ad4061839104f20b8401940038016030c0048eb511d2021400180d523b5002600580090185002e00b80c10016003407d809b00aa067c028400d80160034011800f003603f407c8095132d003e009800d00460b84007809b23be0042007c013001a008c00782e100320b9c8ef8a208027002c00680230026026c00c89ed0246313a009c19f189e3f5c2dc8a468023287c0a98a46801f34fc6de400b8016005c060800f0136080400c400f8046067c941846b148d002e005811b0135002e08d800b0082003600b80c0801716ec91c400991d2240a003c073018500160468109000203dc3e18e488007004c00580c3237a0a4c3a58155016e318c4bd40018002042407a823500060014003800900ca0414006800b8016) (ReplayFast.packedGroup 2 0x5000600040058007001a0022003c0030086026c0638b1308ca001c057803d08061b2c6f180c4801b143c003400b8002002c038800d2336001a006c09b018e01040cf8153189e478c545400b8002000c004c97b11d2001e00380010006001453840018002018c6b58d74800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31360 : (runProg 6 (evenMask 217) (s31360,get4 s31360 0) p31360).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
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
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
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
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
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
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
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
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h20 h24 h28 h30 h44 h46 h54 h56 h63 h64 h68 h76 h77 h84 h87 h90 h91 h100 h106 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s31360 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4203,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z915 u90 90),(R Z5270 u106 106),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2024,(R Z6192 u24 24),Z2024,Z2024⟩,⟨(R u126 Z3202 126),(R Z6948 u24 24),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z267,Z4448,Z267,Z267⟩,⟨(R u57 Z1244 57),Z5537,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2451 u127 127),(R Z6410 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3454,(R Z7198 u44 44),Z3454,Z3454⟩⟩,⟨⟨Z462,(R Z4744 u76 76),Z462,Z462⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R Z5759 u106 106) u107 107),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2646,Z6641,Z2646,Z2646⟩,⟨Z3707,Z7467,Z3707,Z3707⟩⟩,⟨⟨(R u71 Z736 71),(R Z4896 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 (R Z1869 u68 68) 100),(R Z5976 u68 68),(R u100 (R Z1869 u68 68) 100),(R u100 (R Z1869 u68 68) 100)⟩,⟨(R u57 Z2933 57),(R Z6799 u68 68),(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨Z3883,(R (R Z7729 u24 24) u44 44),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4264 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1041,(R (R Z5331 u90 90) u107 107),Z1041,Z1041⟩,⟨(R u57 Z2099 57),(R Z6248 u77 77),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z6995 u28 28),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4555 u106 106) u107 107),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u91 Z1378 91),Z5564,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2493,Z6476,Z2493,Z2493⟩,⟨Z3524,(R Z7255 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R (R Z4790 u76 76) u90 90) u107 107),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u1 Z1663 1),(R Z5790 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2666,Z6705,Z2666,Z2666⟩,⟨Z3756,(R Z7521 u24 24),Z3756,Z3756⟩⟩,⟨⟨Z779,(R (R Z4948 u90 90) u117 117),Z779,Z779⟩,⟨(R Z1920 u117 117),(R Z6028 u68 68),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2955 121),(R (R Z6837 u24 24) u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4000 u76 76),(R Z7762 u28 28),(R Z4000 u76 76),(R Z4000 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4307 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z1102 u24 24) u30 30) u54 54),(R Z5366 u90 90),(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩,⟨Z2295,Z6304,Z2295,Z2295⟩,⟨Z3335,(R Z7067 u77 77),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z335 7),(R Z4614 u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5615 u106 106),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z2541 121),(R Z6521 u24 24),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3596,(R Z7324 u77 77),Z3596,Z3596⟩⟩,⟨⟨Z652,(R Z4831 u76 76),Z652,Z652⟩,⟨(R Z1734 u36 36),Z5826,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6735 u68 68),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3806,(R Z7590 u28 28),Z3806,Z3806⟩⟩,⟨⟨(R Z810 u76 76),(R Z5014 u106 106),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1959,Z6084,Z1959,Z1959⟩,⟨Z3018,(R (R Z6878 u44 44) u68 68),Z3018,Z3018⟩,(R Z4043 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4407 u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1127,(R Z5390 u90 90),Z1127,Z1127⟩,⟨(R u126 Z2384 126),Z6352,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3388,Z7100,Z3388,Z3388⟩⟩,⟨⟨(R u1 Z398 1),Z4668,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1553,(R Z5648 u117 117),Z1553,Z1553⟩,⟨Z2607,Z6572,Z2607,Z2607⟩,⟨Z3644,(R Z7401 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R Z700 u77 77),(R (R Z4868 u76 76) u107 107),(R Z700 u77 77),(R Z700 u77 77)⟩,⟨Z1791,Z5898,Z1791,Z1791⟩,⟨(R u63 (R u56 Z2834 56) 63),(R Z6762 u68 68),(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩,⟨Z3860,(R (R Z7689 u24 24) u28 28),Z3860,Z3860⟩⟩,⟨⟨(R u65 Z856 65),(R Z5195 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1990 7),Z6138,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3115,Z6898,Z3115,Z3115⟩,(R Z4084 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4228,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z943 u27 27),(R Z5279 u107 107),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u56 Z2046 56),Z6204,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u126 Z3206 126),(R Z6960 u24 24),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z287,Z4462,Z287,Z287⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5544 u106 106),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2463,Z6424,Z2463,Z2463⟩,⟨Z3469,(R Z7205 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R Z4749 u76 76),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨Z1640,(R Z5766 u106 106),Z1640,Z1640⟩,⟨Z2652,Z6653,Z2652,Z2652⟩,⟨Z3713,(R Z7490 u24 24),Z3713,Z3713⟩⟩,⟨⟨(R u71 Z749 71),(R Z4927 u106 106),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1874,(R (R Z5988 u24 24) u68 68),Z1874,Z1874⟩,⟨(R u57 Z2940 57),(R (R Z6808 u28 28) u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3947,(R Z7739 u28 28),Z3947,Z3947⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4278 u90 90) u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1049,(R (R Z5336 u90 90) u117 117),Z1049,Z1049⟩,⟨(R u121 Z2128 121),(R Z6268 u77 77),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7040,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4567 u106 106),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u91 Z1387 91),Z5579,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2499,(R (R Z6496 u24 24) u28 28),Z2499,Z2499⟩,⟨Z3534,(R Z7287 u44 44),Z3534,Z3534⟩⟩,⟨⟨Z557,(R (R Z4794 u76 76) u90 90),Z557,Z557⟩,⟨(R u1 Z1678 1),(R Z5797 u107 107),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u56 (R u20 Z2673 20) 56),(R Z6713 u68 68),(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,⟨Z3762,(R Z7528 u28 28),Z3762,Z3762⟩⟩,⟨⟨Z787,Z4977,Z787,Z787⟩,⟨Z1924,(R Z6040 u77 77),Z1924,Z1924⟩,⟨(R u121 Z2959 121),(R (R Z6842 u28 28) u68 68),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R (R Z4011 u76 76) u106 106),(R Z7767 u28 28),(R (R Z4011 u76 76) u106 106),(R (R Z4011 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4379,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1108,(R (R Z5374 u90 90) u106 106),Z1108,Z1108⟩,⟨(R (R Z2318 u46 46) u61 61),Z6316,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3353,(R Z7071 u24 24),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z341 7),Z4630,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1484,(R (R Z5621 u107 107) u117 117),Z1484,Z1484⟩,⟨(R Z2556 u117 117),(R Z6530 u24 24),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3614,(R Z7331 u77 77),Z3614,Z3614⟩⟩,⟨⟨Z663,(R Z4836 u76 76),Z663,Z663⟩,⟨(R u100 Z1741 100),(R Z5839 u117 117),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R Z2745 u61 61),(R (R Z6744 u44 44) u68 68),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3826,(R Z7594 u28 28),Z3826,Z3826⟩⟩,⟨⟨(R u1 Z825 1),(R Z5019 u106 106),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1969,Z6104,Z1969,Z1969⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6886,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,Z4056⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4415,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u7 Z1145 7),(R Z5397 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2401,(R Z6362 u28 28),Z2401,Z2401⟩,⟨Z3420,(R Z7129 u28 28),Z3420,Z3420⟩⟩,⟨⟨(R u65 Z421 65),Z4688,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u63 Z1562 63),(R Z5717 u107 107),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2612,(R Z6588 u44 44),Z2612,Z2612⟩,⟨Z3651,Z7418,Z3651,Z3651⟩⟩,⟨⟨Z704,(R (R Z4874 u76 76) u107 107),Z704,Z704⟩,⟨(R u100 Z1845 100),Z5926,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u63 Z2843 63),(R (R (R Z6769 u28 28) u68 68) u77 77),(R u63 Z2843 63),(R u63 Z2843 63)⟩,⟨Z3866,(R (R (R Z7693 u24 24) u28 28) u44 44),Z3866,Z3866⟩⟩,⟨⟨(R u20 Z868 20),(R Z5201 u90 90),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨(R u7 Z1996 7),Z6160,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3120,(R Z6919 u77 77),Z3120,Z3120⟩,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4240 u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z974 20),Z5287,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u100 Z2067 100),Z6216,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u126 Z3210 126),Z6965,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z292,Z4523,Z292,Z292⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5552 u107 107),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6448,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3475,(R (R Z7238 u24 24) u28 28),Z3475,Z3475⟩⟩,⟨⟨Z493,(R Z4776 u76 76),Z493,Z493⟩,⟨Z1649,(R Z5772 u106 106),Z1649,Z1649⟩,⟨Z2658,Z6664,Z2658,Z2658⟩,⟨Z3722,(R Z7497 u44 44),Z3722,Z3722⟩⟩,⟨⟨Z762,Z4935,Z762,Z762⟩,⟨Z1888,(R Z6000 u68 68),Z1888,Z1888⟩,⟨(R u57 Z2947 57),(R (R Z6818 u24 24) u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z3982 u76 76),(R Z7746 u28 28),(R Z3982 u76 76),(R Z3982 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4286 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1074 u117 117),(R Z5344 u90 90),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z2161 u46 46),(R Z6276 u77 77),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3320,(R Z7049 u44 44),Z3320,Z3320⟩⟩,⟨⟨(R u71 Z322 71),(R Z4583 u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u91 Z1391 91),Z5602,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2504,(R Z6504 u24 24),Z2504,Z2504⟩,⟨Z3568,(R Z7295 u77 77),Z3568,Z3568⟩⟩,⟨⟨Z606,(R Z4818 u76 76),Z606,Z606⟩,⟨(R u65 Z1695 65),(R Z5809 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u56 (R u20 Z2684 20) 56),(R Z6718 u68 68),(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,⟨Z3778,(R Z7568 u28 28),Z3778,Z3778⟩⟩,⟨⟨Z799,Z4985,Z799,Z799⟩,⟨Z1937,Z6052,Z1937,Z1937⟩,⟨(R u121 Z2963 121),(R (R Z6846 u28 28) u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4019 u76 76),(R Z7829 u44 44),(R Z4019 u76 76),(R Z4019 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4384 u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1115,(R (R (R Z5378 u90 90) u106 106) u117 117),Z1115,Z1115⟩,⟨Z2332,Z6329,Z2332,Z2332⟩,⟨Z3373,Z7079,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z364 71),Z4643,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1498 u77 77),Z5627,(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨(R Z2581 u54 54),(R Z6548 u28 28),(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3618,(R (R Z7348 u24 24) u77 77),Z3618,Z3618⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4857 u76 76),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u100 Z1754 100),(R Z5848 u117 117),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6751 u68 68),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3830,(R Z7629 u44 44),Z3830,Z3830⟩⟩,⟨⟨(R u65 Z840 65),Z5034,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1974,Z6114,Z1974,Z1974⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z6890 u24 24),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩,Z4066⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4432 u106 106),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1222,(R Z5403 u90 90),Z1222,Z1222⟩,⟨(R u63 Z2413 63),Z6376,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3427,(R Z7134 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R Z436 u77 77),(R Z4715 u117 117),(R Z436 u77 77),(R Z436 u77 77)⟩,⟨(R u91 Z1580 91),Z5738,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2623,Z6600,Z2623,Z2623⟩,⟨Z3670,(R (R Z7440 u24 24) u44 44),Z3670,Z3670⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4879 u76 76) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1850 100),(R Z5956 u68 68),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R Z6783 u28 28) u68 68),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩,⟨Z3875,(R Z7705 u24 24),Z3875,Z3875⟩⟩,⟨⟨(R u20 Z879 20),(R Z5238 u107 107),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u71 Z2012 71),(R Z6172 u77 77),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6926 u77 77),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4258 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,Z5301,Z1023,Z1023⟩,⟨Z2083,Z6232,Z2083,Z2083⟩,⟨(R u63 Z3231 63),(R (R Z6982 u24 24) u28 28),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z296,Z4545,Z296,Z296⟩,⟨(R u91 Z1372 91),Z5559,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2488,Z6460,Z2488,Z2488⟩,⟨Z3512,(R Z7249 u28 28),Z3512,Z3512⟩⟩,⟨⟨Z515,(R (R Z4785 u76 76) u90 90),Z515,Z515⟩,⟨Z1655,(R (R Z5779 u106 106) u117 117),Z1655,Z1655⟩,⟨Z2662,Z6685,Z2662,Z2662⟩,⟨Z3738,(R Z7515 u24 24),Z3738,Z3738⟩⟩,⟨⟨Z773,(R Z4944 u90 90),Z773,Z773⟩,⟨Z1897,(R (R Z6014 u44 44) u68 68),Z1897,Z1897⟩,⟨(R u121 Z2951 121),(R (R Z6830 u24 24) u68 68),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z3994 u76 76),(R Z7754 u28 28),(R Z3994 u76 76),(R Z3994 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4294 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1097 u24 24) u30 30),(R (R Z5348 u90 90) u117 117),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨(R Z2210 u44 44),(R Z6292 u77 77),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3325,(R Z7054 u77 77),Z3325,Z3325⟩⟩,⟨⟨(R u71 Z329 71),(R Z4594 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5610 u106 106),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u57 Z2512 57),(R Z6512 u24 24),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3591,(R Z7307 u77 77),Z3591,Z3591⟩⟩,⟨⟨Z620,(R Z4827 u76 76),Z620,Z620⟩,⟨(R u65 Z1703 65),(R Z5819 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u100 Z2706 100),(R Z6731 u68 68),(R u100 Z2706 100),(R u100 Z2706 100)⟩,⟨Z3784,(R Z7586 u24 24),Z3784,Z3784⟩⟩,⟨⟨(R Z806 u76 76),Z5004,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1951,(R Z6064 u28 28),Z1951,Z1951⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6866 u68 68),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R Z4034 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4396,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1123,(R (R Z5384 u90 90) u107 107),Z1123,Z1123⟩,⟨(R Z2346 u77 77),Z6340,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3382,(R Z7085 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R Z386 u68 68),(R Z4658 u117 117),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u126 Z1536 126),Z5633,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2596,(R Z6562 u28 28),Z2596,Z2596⟩,⟨Z3633,(R (R Z7360 u28 28) u77 77),Z3633,Z3633⟩⟩,⟨⟨Z693,(R (R Z4862 u76 76) u106 106),Z693,Z693⟩,⟨Z1779,(R Z5864 u117 117),Z1779,Z1779⟩,⟨(R u63 (R u56 Z2830 56) 63),(R Z6758 u68 68),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,⟨Z3837,(R Z7637 u24 24),Z3837,Z3837⟩⟩,⟨⟨(R u65 Z849 65),(R Z5047 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1981 7),(R Z6130 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6894,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,Z4072⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4436 u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1232 u87 87) u120 120),(R (R Z5413 u90 90) u117 117),(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨Z2431,Z6404,Z2431,Z2431⟩,⟨Z3443,(R Z7175 u77 77),Z3443,Z3443⟩⟩,⟨⟨Z453,(R Z4738 u76 76),Z453,Z453⟩,⟨(R (R Z1603 u87 87) u127 127),(R (R Z5753 u106 106) u107 107),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨Z2634,Z6632,Z2634,Z2634⟩,⟨Z3689,(R Z7448 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R u7 Z720 7),(R Z4887 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1858 100),(R (R Z5968 u68 68) u77 77),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R (R u56 (R Z2899 u54 54) 56) u64 64),(R Z6794 u68 68),(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R u56 (R Z2899 u54 54) 56) u64 64)⟩,⟨Z3879,(R Z7716 u24 24),Z3879,Z3879⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5245,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2019 71),Z6180,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3198 126),Z6934,(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R Z4191 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4204,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5271 u106 106),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2030,(R Z6194 u28 28),Z2030,Z2030⟩,⟨(R u126 Z3203 126),(R Z6949 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z268,Z4450,Z268,Z268⟩,⟨(R u57 Z1245 57),(R Z5538 u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6412 u28 28),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3455,Z7199,Z3455,Z3455⟩⟩,⟨⟨Z464,(R Z4745 u76 76),Z464,Z464⟩,⟨Z1635,(R Z5761 u106 106),Z1635,Z1635⟩,⟨Z2648,Z6644,Z2648,Z2648⟩,⟨Z3708,Z7471,Z3708,Z3708⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4899 u76 76) u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 (R Z1870 u68 68) 100),(R Z5980 u68 68),(R u100 (R Z1870 u68 68) 100),(R u100 (R Z1870 u68 68) 100)⟩,⟨(R u57 Z2935 57),(R (R Z6802 u44 44) u68 68),(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z3884,(R Z7730 u24 24),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4274 u90 90) u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1044,(R Z5332 u90 90),Z1044,Z1044⟩,⟨(R u57 Z2100 57),(R (R Z6252 u24 24) u77 77),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3302 126),(R Z6996 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4559 u106 106),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u91 Z1379 91),(R Z5573 u117 117),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2495,Z6484,Z2495,Z2495⟩,⟨Z3527,Z7271,Z3527,Z3527⟩⟩,⟨⟨Z547,(R (R Z4791 u76 76) u90 90),Z547,Z547⟩,⟨(R u1 Z1666 1),(R (R Z5792 u107 107) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u56 Z2667 56),Z6708,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3758,(R Z7523 u28 28),Z3758,Z3758⟩⟩,⟨⟨Z780,(R Z4950 u90 90),Z780,Z780⟩,⟨(R Z1921 u117 117),Z6030,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2956 121),(R (R Z6838 u24 24) u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4006 u76 76),(R (R Z7763 u28 28) u44 44),(R Z4006 u76 76),(R Z4006 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4308 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1103,(R Z5368 u90 90),Z1103,Z1103⟩,⟨Z2310,(R Z6308 u24 24),Z2310,Z2310⟩,⟨Z3341,Z7068,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z336 7),(R Z4616 u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5617 u107 107),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u121 Z2542 121),(R Z6524 u24 24),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3610,(R Z7325 u77 77),Z3610,Z3610⟩⟩,⟨⟨Z653,(R Z4832 u76 76),Z653,Z653⟩,⟨(R Z1735 u36 36),(R Z5828 u117 117),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z6737 u24 24) u68 68),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3808,(R Z7591 u28 28),Z3808,Z3808⟩⟩,⟨⟨Z811,(R Z5015 u106 106),Z811,Z811⟩,⟨Z1960,Z6092,Z1960,Z1960⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6882 u68 68),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R Z4044 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4408 u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1128,(R Z5391 u90 90),Z1128,Z1128⟩,⟨(R u126 Z2388 126),Z6356,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3390,Z7101,Z3390,Z3390⟩⟩,⟨⟨(R u1 Z404 1),Z4676,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1555,(R Z5710 u106 106),Z1555,Z1555⟩,⟨Z2608,Z6576,Z2608,Z2608⟩,⟨Z3645,(R Z7407 u44 44),Z3645,Z3645⟩⟩,⟨⟨(R Z701 u77 77),(R (R Z4869 u76 76) u107 107),(R Z701 u77 77),(R Z701 u77 77)⟩,⟨(R u100 Z1794 100),Z5902,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u63 Z2836 63),(R (R Z6764 u68 68) u77 77),(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3861,(R (R Z7690 u24 24) u28 28),Z3861,Z3861⟩⟩,⟨⟨Z859,(R (R Z5198 u90 90) u106 106),Z859,Z859⟩,⟨(R u7 Z1992 7),Z6144,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3117,Z6899,Z3117,Z3117⟩,(R Z4086 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4232,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z958 91),(R Z5280 u107 107),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z2052 u36 36),Z6208,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u126 Z3207 126),(R Z6961 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z288,Z4463,Z288,Z288⟩,⟨(R u121 Z1279 121),(R Z5546 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6428,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3470,(R Z7211 u44 44),Z3470,Z3470⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R (R Z4768 u76 76) u90 90),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨Z1642,(R Z5768 u106 106),Z1642,Z1642⟩,⟨Z2655,Z6656,Z2655,Z2655⟩,⟨Z3715,(R Z7491 u28 28),Z3715,Z3715⟩⟩,⟨⟨(R u71 Z751 71),Z4929,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1876,(R (R Z5990 u28 28) u68 68),Z1876,Z1876⟩,⟨(R u57 Z2941 57),(R Z6809 u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z3974 u76 76),(R Z7742 u28 28),(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4279 u90 90) u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1054,(R Z5338 u90 90),Z1054,Z1054⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z6269 u77 77),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3317,Z7041,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z318 71),(R Z4571 u106 106),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u91 Z1388 91),(R Z5582 u117 117),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2500,(R Z6498 u24 24),Z2500,Z2500⟩,⟨Z3563,(R Z7289 u44 44),Z3563,Z3563⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R (R Z4795 u76 76) u90 90) u117 117),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u65 Z1689 65),(R Z5800 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u56 Z2677 56),(R Z6714 u68 68),(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3763,(R Z7529 u28 28),Z3763,Z3763⟩⟩,⟨⟨Z788,(R Z4981 u106 106),Z788,Z788⟩,⟨Z1925,Z6044,Z1925,Z1925⟩,⟨(R u121 Z2960 121),(R (R Z6843 u28 28) u68 68),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R (R Z4012 u76 76) u106 106),(R Z7768 u28 28),(R (R Z4012 u76 76) u106 106),(R (R Z4012 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4380,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1112,(R (R Z5375 u90 90) u106 106),Z1112,Z1112⟩,⟨(R (R Z2319 u46 46) u61 61),Z6320,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3355,(R Z7072 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z343 7),Z4632,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1495,(R Z5623 u107 107),Z1495,Z1495⟩,⟨Z2560,(R Z6532 u24 24),Z2560,Z2560⟩,⟨Z3615,(R Z7338 u77 77),Z3615,Z3615⟩⟩,⟨⟨(R Z673 u30 30),(R (R Z4849 u76 76) u106 106),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1744,Z5841,Z1744,Z1744⟩,⟨(R u126 Z2815 126),(R Z6745 u68 68),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3827,(R Z7595 u28 28),Z3827,Z3827⟩⟩,⟨⟨(R u1 Z827 1),(R Z5027 u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1971,(R Z6106 u77 77),Z1971,Z1971⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6887,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,(R Z4058 u90 90)⟩⟩,⟨⟨⟨Z194,Z4416,Z194,Z194⟩,⟨(R u7 Z1146 7),(R Z5398 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2402,(R Z6364 u28 28),Z2402,Z2402⟩,⟨Z3422,(R Z7130 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z422 65),(R Z4695 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u63 Z1568 63),(R Z5723 u107 107),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2613,Z6592,Z2613,Z2613⟩,⟨Z3661,(R Z7419 u44 44),Z3661,Z3661⟩⟩,⟨⟨Z705,(R Z4876 u76 76),Z705,Z705⟩,⟨(R u100 Z1846 100),Z5934,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R Z6778 u68 68) u77 77),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨Z3868,(R (R Z7694 u24 24) u28 28),Z3868,Z3868⟩⟩,⟨⟨Z873,(R Z5206 u90 90),Z873,Z873⟩,⟨(R u7 Z1997 7),Z6162,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3121,(R Z6920 u77 77),Z3121,Z3121⟩,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4245,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z980 20),Z5290,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u100 Z2069 100),(R Z6218 u44 44),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u63 Z3228 63),(R Z6971 u24 24),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z293,Z4527,Z293,Z293⟩,⟨(R Z1312 u28 28),(R Z5554 u107 107),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2482,(R Z6450 u24 24),Z2482,Z2482⟩,⟨Z3501,(R Z7241 u24 24),Z3501,Z3501⟩⟩,⟨⟨Z494,(R Z4777 u76 76),Z494,Z494⟩,⟨Z1650,(R Z5774 u106 106),Z1650,Z1650⟩,⟨Z2659,Z6672,Z2659,Z2659⟩,⟨Z3733,(R Z7501 u24 24),Z3733,Z3733⟩⟩,⟨⟨Z770,(R Z4939 u90 90),Z770,Z770⟩,⟨Z1893,(R Z6004 u68 68),Z1893,Z1893⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6822 u68 68),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,⟨(R Z3983 u76 76),(R Z7751 u28 28),(R Z3983 u76 76),(R Z3983 u76 76)⟩⟩⟩,⟨⟨⟨Z35,(R Z4288 u90 90),Z35,Z35⟩,⟨(R (R Z1075 u87 87) u117 117),(R Z5345 u90 90),(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨Z2200,(R (R Z6280 u44 44) u77 77),Z2200,Z2200⟩,⟨Z3321,Z7050,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z324 71),(R Z4584 u106 106),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u91 Z1392 91),Z5606,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2506,(R Z6506 u24 24),Z2506,Z2506⟩,⟨Z3569,(R (R Z7296 u24 24) u77 77),Z3569,Z3569⟩⟩,⟨⟨Z609,(R Z4819 u76 76),Z609,Z609⟩,⟨(R u65 Z1698 65),(R (R Z5812 u107 107) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2694,(R (R Z6720 u24 24) u68 68),Z2694,Z2694⟩,⟨Z3780,(R (R Z7578 u24 24) u28 28),Z3780,Z3780⟩⟩,⟨⟨Z800,Z4986,Z800,Z800⟩,⟨(R (R Z1945 u46 46) u54 54),Z6056,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2964 121),(R (R Z6847 u28 28) u68 68),(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R Z4022 u76 76),Z7847,(R Z4022 u76 76),(R Z4022 u76 76)⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4388 u107 107),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1118,(R (R Z5380 u90 90) u106 106),Z1118,Z1118⟩,⟨Z2342,Z6332,Z2342,Z2342⟩,⟨Z3375,Z7080,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z368 71),Z4644,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1499 u77 77),(R Z5628 u117 117),(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨(R Z2582 u54 54),(R Z6552 u28 28),(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3619,(R (R Z7352 u24 24) u77 77),Z3619,Z3619⟩⟩,⟨⟨Z689,(R (R (R Z4859 u76 76) u106 106) u107 107),Z689,Z689⟩,⟨Z1757,(R Z5853 u117 117),Z1757,Z1757⟩,⟨Z2825,(R (R Z6753 u24 24) u68 68),Z2825,Z2825⟩,⟨Z3832,(R (R Z7633 u24 24) u28 28),Z3832,Z3832⟩⟩,⟨⟨(R u65 Z843 65),Z5036,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1975,Z6118,Z1975,Z1975⟩,⟨(R u121 (R u91 Z3059 91) 121),(R Z6891 u28 28),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩,Z4067⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4433 u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5406 u90 90),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u63 Z2418 63),Z6380,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3430,(R Z7135 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z440,(R Z4716 u117 117),Z440,Z440⟩,⟨Z1582,Z5741,Z1582,Z1582⟩,⟨Z2629,Z6604,Z2629,Z2629⟩,⟨Z3671,(R Z7442 u24 24),Z3671,Z3671⟩⟩,⟨⟨(R u7 Z714 7),(R Z4881 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1852 100),(R Z5958 u68 68),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R Z6789 u44 44) u68 68),(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩,⟨Z3876,(R Z7713 u24 24),Z3876,Z3876⟩⟩,⟨⟨Z882,Z5239,Z882,Z882⟩,⟨(R u71 Z2013 71),Z6174,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R Z6929 u77 77),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩,(R Z4107 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4259 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1030,Z5305,Z1030,Z1030⟩,⟨(R u57 Z2086 57),(R Z6236 u77 77),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6990 u24 24),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z297,Z4547,Z297,Z297⟩,⟨(R u91 Z1373 91),Z5560,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2489,Z6464,Z2489,Z2489⟩,⟨Z3519,(R Z7252 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R Z518 u27 27),(R (R Z4786 u76 76) u90 90),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1656,(R Z5781 u106 106),Z1656,Z1656⟩,⟨Z2663,Z6688,Z2663,Z2663⟩,⟨Z3739,(R Z7516 u24 24),Z3739,Z3739⟩⟩,⟨⟨Z774,(R Z4945 u90 90),Z774,Z774⟩,⟨Z1899,(R Z6020 u68 68),Z1899,Z1899⟩,⟨(R u121 Z2952 121),(R (R Z6832 u24 24) u68 68),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z3995 u76 76),(R Z7757 u28 28),(R Z3995 u76 76),(R Z3995 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4296 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z1098 u24 24) u30 30) u54 54),(R Z5350 u90 90),(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,⟨(R Z2212 u44 44),Z6294,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3326,(R Z7055 u77 77),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z331 71),(R Z4595 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1447,(R Z5611 u106 106),Z1447,Z1447⟩,⟨(R u57 Z2518 57),(R Z6514 u24 24),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3593,(R (R Z7309 u24 24) u77 77),Z3593,Z3593⟩⟩,⟨⟨Z621,(R (R Z4828 u76 76) u106 106),Z621,Z621⟩,⟨(R u65 Z1704 65),Z5821,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2714 u84 84) u120 120),(R (R Z6732 u68 68) u77 77),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3801,(R Z7587 u24 24),Z3801,Z3801⟩⟩,⟨⟨(R Z807 u76 76),Z5010,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1952,Z6068,Z1952,Z1952⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6868 u68 68),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R (R Z4035 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4400,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1124,(R (R Z5385 u90 90) u107 107),Z1124,Z1124⟩,⟨(R Z2347 u77 77),Z6341,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3384,Z7095,Z3384,Z3384⟩⟩,⟨⟨Z387,(R Z4659 u117 117),Z387,Z387⟩,⟨(R u126 Z1541 126),Z5638,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2599,(R Z6564 u28 28),Z2599,Z2599⟩,⟨Z3635,(R Z7365 u77 77),Z3635,Z3635⟩⟩,⟨⟨Z695,(R (R Z4863 u76 76) u106 106),Z695,Z695⟩,⟨(R Z1787 u36 36),Z5878,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u56 Z2831 56),(R Z6759 u68 68),(R u56 Z2831 56),(R u56 Z2831 56)⟩,⟨Z3854,(R Z7641 u24 24),Z3854,Z3854⟩⟩,⟨⟨(R u65 Z851 65),Z5049,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1984 7),(R Z6132 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6895,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,Z4079⟩⟩,⟨⟨⟨Z247,Z4439,Z247,Z247⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R Z5512 u107 107),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z6406 u24 24),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3445,Z7189,Z3445,Z3445⟩⟩,⟨⟨Z456,(R (R Z4741 u76 76) u106 106),Z456,Z456⟩,⟨Z1606,(R (R Z5754 u106 106) u107 107),Z1606,Z1606⟩,⟨Z2640,Z6633,Z2640,Z2640⟩,⟨Z3690,(R Z7450 u28 28),Z3690,Z3690⟩⟩,⟨⟨(R u7 Z722 7),(R Z4889 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1861 100),(R Z5970 u68 68),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R (R u56 (R (R Z2900 u24 24) u54 54) 56) u64 64),(R (R Z6795 u24 24) u68 68),(R (R u56 (R (R Z2900 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u24 24) u54 54) 56) u64 64)⟩,⟨Z3880,(R Z7717 u24 24),Z3880,Z3880⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5266,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u71 Z2021 71),Z6184,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3199 126),(R Z6935 u24 24),(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R Z4192 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4215 u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z917,(R Z5275 u106 106),Z917,Z917⟩,⟨(R u56 Z2033 56),(R Z6196 u28 28),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u126 Z3204 126),Z6951,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z269,Z4452,Z269,Z269⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5540,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6416,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3456,Z7200,Z3456,Z3456⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4746 u76 76),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1637,(R Z5762 u106 106),Z1637,Z1637⟩,⟨Z2649,Z6648,Z2649,Z2649⟩,⟨Z3710,Z7481,Z3710,Z3710⟩⟩,⟨⟨(R u71 Z740 71),(R Z4921 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1871,(R Z5984 u68 68),Z1871,Z1871⟩,⟨(R u57 Z2936 57),(R Z6806 u68 68),(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z3885,(R Z7732 u24 24),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4275 u90 90) u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1046,(R Z5333 u90 90),Z1046,Z1046⟩,⟨(R u57 Z2102 57),(R (R Z6256 u28 28) u77 77),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3303 126),(R Z6999 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4562 u106 106),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u91 Z1381 91),Z5575,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2497,Z6492,Z2497,Z2497⟩,⟨Z3528,Z7275,Z3528,Z3528⟩⟩,⟨⟨Z548,(R (R Z4792 u76 76) u90 90),Z548,Z548⟩,⟨(R u1 Z1672 1),(R Z5794 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u20 Z2670 20),Z6710,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3759,(R Z7524 u28 28),Z3759,Z3759⟩⟩,⟨⟨Z782,Z4971,Z782,Z782⟩,⟨(R Z1922 u117 117),Z6032,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2957 121),(R (R Z6840 u28 28) u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4007 u76 76),(R (R Z7765 u28 28) u44 44),(R Z4007 u76 76),(R Z4007 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4371,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1105,(R Z5371 u90 90),Z1105,Z1105⟩,⟨Z2313,(R Z6310 u28 28),Z2313,Z2313⟩,⟨Z3351,Z7069,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z338 7),Z4623,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5619 u107 107),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2547 121),(R Z6526 u24 24),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3611,(R Z7326 u77 77),Z3611,Z3611⟩⟩,⟨⟨Z654,(R Z4833 u76 76),Z654,Z654⟩,⟨(R Z1736 u36 36),(R Z5833 u117 117),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z6738 u28 28) u68 68),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3809,(R Z7592 u28 28),Z3809,Z3809⟩⟩,⟨⟨(R u1 Z817 1),(R Z5016 u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1963,Z6100,Z1963,Z1963⟩,⟨(R u57 Z3020 57),Z6884,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4054⟩⟩,⟨⟨⟨(R u20 Z155 20),Z4413,(R u20 Z155 20),(R u20 Z155 20)⟩,⟨(R u7 Z1141 7),(R Z5392 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u126 Z2390 126),(R Z6358 u24 24),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3412,Z7117,Z3412,Z3412⟩⟩,⟨⟨(R u1 Z405 1),(R Z4679 u117 117),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1556,(R Z5711 u106 106),Z1556,Z1556⟩,⟨Z2610,Z6580,Z2610,Z2610⟩,⟨Z3647,(R Z7412 u24 24),Z3647,Z3647⟩⟩,⟨⟨(R Z702 u77 77),(R (R Z4870 u76 76) u107 107),(R Z702 u77 77),(R Z702 u77 77)⟩,⟨(R u100 Z1797 100),(R Z5910 u24 24),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u63 Z2839 63),(R (R Z6765 u68 68) u77 77),(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z3862,(R (R Z7691 u24 24) u28 28),Z3862,Z3862⟩⟩,⟨⟨Z864,(R (R Z5199 u90 90) u107 107),Z864,Z864⟩,⟨(R u7 Z1993 7),Z6148,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3118,Z6900,Z3118,Z3118⟩,(R Z4087 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4236,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z5283 u107 107),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u100 Z2057 100),Z6212,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u126 Z3208 126),Z6962,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z290,Z4464,Z290,Z290⟩,⟨(R u121 Z1280 121),(R Z5549 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6432,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3471,(R Z7217 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4771 u76 76),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1643,(R Z5769 u106 106),Z1643,Z1643⟩,⟨Z2656,(R Z6660 u44 44),Z2656,Z2656⟩,⟨Z3716,Z7494,Z3716,Z3716⟩⟩,⟨⟨(R Z754 u77 77),Z4930,(R Z754 u77 77),(R Z754 u77 77)⟩,⟨Z1879,(R (R Z5992 u28 28) u68 68),Z1879,Z1879⟩,⟨(R u57 Z2945 57),(R (R Z6814 u44 44) u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z3975 u76 76),(R Z7743 u28 28),(R Z3975 u76 76),(R Z3975 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4280 u90 90) u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1072 u87 87) u117 117),(R (R Z5342 u90 90) u106 106),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z6272 u77 77),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3318,(R Z7042 u24 24),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4575 u106 106) u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u91 Z1389 91),(R Z5598 u106 106),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2501,(R Z6500 u24 24),Z2501,Z2501⟩,⟨Z3564,(R Z7293 u77 77),Z3564,Z3564⟩⟩,⟨⟨Z602,(R (R Z4797 u76 76) u90 90),Z602,Z602⟩,⟨(R u65 Z1692 65),(R Z5802 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u56 (R u20 Z2679 20) 56),(R (R Z6715 u68 68) u77 77),(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩,⟨Z3775,(R Z7530 u28 28),Z3775,Z3775⟩⟩,⟨⟨Z794,(R Z4982 u107 107),Z794,Z794⟩,⟨Z1928,Z6048,Z1928,Z1928⟩,⟨(R u121 Z2961 121),(R (R (R Z6844 u28 28) u44 44) u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R (R Z4014 u76 76) u107 107),(R Z7808 u44 44),(R (R Z4014 u76 76) u107 107),(R (R Z4014 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4382 u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1113,(R (R Z5376 u90 90) u106 106),Z1113,Z1113⟩,⟨(R (R Z2320 u46 46) u61 61),Z6324,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3359,Z7076,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z362 71),(R Z4635 u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1496 u77 77),Z5625,(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨Z2570,(R Z6536 u28 28),Z2570,Z2570⟩,⟨Z3616,(R Z7342 u77 77),Z3616,Z3616⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4850 u76 76) u107 107),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u100 Z1750 100),(R Z5843 u117 117),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u126 Z2816 126),(R (R Z6748 u68 68) u77 77),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3828,(R Z7596 u28 28),Z3828,Z3828⟩⟩,⟨⟨(R u1 Z828 1),Z5030,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1972,(R Z6108 u77 77),Z1972,Z1972⟩,⟨(R u57 Z3032 57),Z6888,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4059 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4427,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z5399 u90 90) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u63 Z2404 63),Z6366,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3424,(R Z7132 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z427 65),Z4702,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u63 Z1569 63),Z5730,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2619,Z6596,Z2619,Z2619⟩,⟨Z3663,(R (R Z7434 u24 24) u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u7 Z707 7),(R Z4877 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1847 100),Z5942,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R Z6779 u68 68),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩,⟨Z3873,(R (R Z7695 u24 24) u28 28),Z3873,Z3873⟩⟩,⟨⟨(R u20 Z875 20),Z5229,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u71 Z2007 71),Z6164,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3123,(R (R Z6922 u28 28) u77 77),Z3123,Z3123⟩,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4247,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z986 20),Z5292,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u100 Z2074 100),Z6224,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u63 Z3229 63),Z6976,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z294,Z4536,Z294,Z294⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5555 u107 107) u117 117),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2485,(R Z6452 u24 24),Z2485,Z2485⟩,⟨Z3503,(R (R Z7244 u24 24) u44 44),Z3503,Z3503⟩⟩,⟨⟨Z500,(R Z4778 u76 76),Z500,Z500⟩,⟨Z1652,(R (R Z5775 u106 106) u117 117),Z1652,Z1652⟩,⟨Z2660,Z6677,Z2660,Z2660⟩,⟨Z3735,(R (R Z7512 u24 24) u28 28),Z3735,Z3735⟩⟩,⟨⟨Z771,(R (R Z4942 u90 90) u106 106),Z771,Z771⟩,⟨Z1894,(R Z6008 u68 68),Z1894,Z1894⟩,⟨(R u121 Z2949 121),(R Z6826 u68 68),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R (R Z3986 u76 76) u90 90),(R Z7752 u28 28),(R (R Z3986 u76 76) u90 90),(R (R Z3986 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4291 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1076,(R Z5346 u90 90),Z1076,Z1076⟩,⟨Z2204,(R Z6284 u77 77),Z2204,Z2204⟩,⟨Z3322,Z7051,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z326 71),(R Z4590 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u91 Z1393 91),(R (R Z5608 u106 106) u107 107),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2507,(R Z6508 u24 24),Z2507,Z2507⟩,⟨Z3570,(R (R Z7297 u28 28) u77 77),Z3570,Z3570⟩⟩,⟨⟨Z615,(R (R Z4822 u76 76) u117 117),Z615,Z615⟩,⟨(R u65 Z1700 65),Z5817,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u100 Z2695 100),(R (R Z6721 u28 28) u68 68),(R u100 Z2695 100),(R u100 Z2695 100)⟩,⟨Z3782,(R Z7581 u24 24),Z3782,Z3782⟩⟩,⟨⟨Z804,Z4989,Z804,Z804⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6058 u24 24),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6862 u68 68),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4026 u76 76)⟩⟩,⟨⟨⟨Z88,Z4391,Z88,Z88⟩,⟨Z1119,(R (R Z5382 u90 90) u107 107),Z1119,Z1119⟩,⟨(R Z2344 u77 77),(R Z6334 u44 44),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3378,Z7081,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z369 71),Z4654,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u126 Z1530 126),Z5630,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2585 u54 54),(R (R Z6554 u28 28) u44 44),(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3620,(R (R Z7354 u28 28) u77 77),Z3620,Z3620⟩⟩,⟨⟨Z691,(R (R Z4860 u76 76) u106 106),Z691,Z691⟩,⟨(R Z1763 u106 106),Z5855,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u56 Z2826 56),(R (R Z6754 u28 28) u68 68),(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3833,(R Z7634 u24 24),Z3833,Z3833⟩⟩,⟨⟨(R u65 Z845 65),Z5037,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1976,Z6120,Z1976,Z1976⟩,⟨Z3071,Z6892,Z3071,Z3071⟩,Z4068⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4434 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R Z5408 u90 90) u117 117),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨Z2423,Z6392,Z2423,Z2423⟩,⟨Z3439,(R Z7136 u28 28),Z3439,Z3439⟩⟩,⟨⟨Z446,(R Z4734 u76 76),Z446,Z446⟩,⟨(R u91 Z1585 91),Z5745,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2630,Z6612,Z2630,Z2630⟩,⟨Z3675,(R Z7445 u28 28),Z3675,Z3675⟩⟩,⟨⟨(R u7 Z716 7),(R Z4883 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1855 100),(R Z5962 u68 68),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R Z6790 u68 68),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,⟨Z3877,(R (R Z7714 u24 24) u44 44),Z3877,Z3877⟩⟩,⟨⟨Z897,Z5240,Z897,Z897⟩,⟨(R u71 Z2016 71),Z6176,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3195 126),(R Z6931 u77 77),(R u126 Z3195 126),(R u126 Z3195 126)⟩,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4260 u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1032,(R Z5308 u117 117),Z1032,Z1032⟩,⟨(R u57 Z2089 57),(R Z6240 u77 77),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z6991 u24 24),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z298,Z4548,Z298,Z298⟩,⟨(R u91 Z1375 91),Z5561,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2490,Z6468,Z2490,Z2490⟩,⟨Z3521,(R (R Z7253 u28 28) u44 44),Z3521,Z3521⟩⟩,⟨⟨(R Z519 u27 27),(R (R Z4788 u76 76) u90 90),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1658,(R (R Z5784 u106 106) u117 117),Z1658,Z1658⟩,⟨Z2664,(R Z6692 u44 44),Z2664,Z2664⟩,⟨Z3741,(R (R Z7518 u24 24) u44 44),Z3741,Z3741⟩⟩,⟨⟨Z776,(R Z4946 u90 90),Z776,Z776⟩,⟨Z1902,(R Z6022 u68 68),Z1902,Z1902⟩,⟨(R u121 Z2953 121),(R (R Z6834 u24 24) u68 68),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z3996 u76 76),(R Z7760 u28 28),(R Z3996 u76 76),(R Z3996 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4299 u90 90) u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R Z5363 u90 90) u106 106),(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R (R Z1100 u24 24) u30 30) u54 54)⟩,⟨(R u100 Z2285 100),Z6296,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3328,(R Z7056 u77 77),Z3328,Z3328⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z4600 u107 107),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1461,(R Z5612 u106 106),Z1461,Z1461⟩,⟨(R u57 Z2522 57),(R Z6516 u24 24),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3594,(R Z7320 u77 77),Z3594,Z3594⟩⟩,⟨⟨Z623,(R (R Z4829 u76 76) u107 107),Z623,Z623⟩,⟨Z1712,Z5823,Z1712,Z1712⟩,⟨Z2735,(R Z6733 u68 68),Z2735,Z2735⟩,⟨Z3803,(R Z7588 u28 28),Z3803,Z3803⟩⟩,⟨⟨Z808,(R (R Z5012 u106 106) u107 107),Z808,Z808⟩,⟨Z1954,Z6076,Z1954,Z1954⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6871 u68 68),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4041 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4404,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1125,(R (R (R Z5386 u90 90) u107 107) u117 117),Z1125,Z1125⟩,⟨(R u126 Z2377 126),Z6342,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3385,(R Z7096 u24 24),Z3385,Z3385⟩⟩,⟨⟨(R u1 Z389 1),Z4666,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u126 Z1542 126),(R Z5643 u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2602,(R Z6565 u28 28),Z2602,Z2602⟩,⟨Z3641,(R Z7383 u77 77),Z3641,Z3641⟩⟩,⟨⟨Z696,(R (R (R Z4864 u76 76) u106 106) u117 117),Z696,Z696⟩,⟨(R Z1788 u36 36),Z5886,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u56 Z2832 56),(R (R Z6760 u44 44) u68 68),(R u56 Z2832 56),(R u56 Z2832 56)⟩,⟨Z3858,(R Z7647 u28 28),Z3858,Z3858⟩⟩,⟨⟨(R u65 Z853 65),(R Z5052 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1986 7),Z6134,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3105,Z6896,Z3105,Z3105⟩,(R Z4082 u106 106)⟩⟩,⟨⟨⟨Z262,Z4443,Z262,Z262⟩,⟨Z1235,Z5513,Z1235,Z1235⟩,⟨(R Z2449 u107 107),(R Z6408 u24 24),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3446,(R Z7191 u24 24),Z3446,Z3446⟩⟩,⟨⟨Z459,(R (R Z4742 u76 76) u107 107),Z459,Z459⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R Z5755 u106 106) u107 107),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2644,Z6636,Z2644,Z2644⟩,⟨Z3691,(R Z7451 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R u7 Z723 7),(R Z4892 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 (R Z1866 u68 68) 100),(R Z5972 u68 68),(R u100 (R Z1866 u68 68) 100),(R u100 (R Z1866 u68 68) 100)⟩,⟨(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64),(R (R Z6796 u28 28) u68 68),(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64)⟩,⟨Z3881,(R (R Z7723 u24 24) u44 44),Z3881,Z3881⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5268 u106 106) u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2022 71),Z6188,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3200 126),(R Z6936 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩,Z4199⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4216 u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z924 20),(R Z5277 u107 107),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u56 Z2044 56),Z6200,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u126 Z3205 126),Z6959,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z270,(R Z4455 u117 117),Z270,Z270⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5542 u106 106) u107 107),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2454,Z6420,Z2454,Z2454⟩,⟨Z3458,(R Z7204 u24 24),Z3458,Z3458⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R (R Z4747 u76 76) u117 117),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨Z1638,(R Z5763 u106 106),Z1638,Z1638⟩,⟨Z2651,Z6652,Z2651,Z2651⟩,⟨Z3712,Z7489,Z3712,Z3712⟩⟩,⟨⟨(R u71 Z748 71),Z4924,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1873,(R (R Z5986 u24 24) u68 68),Z1873,Z1873⟩,⟨(R u57 Z2939 57),(R (R Z6807 u24 24) u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3886,(R Z7736 u28 28),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4276 u90 90) u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1047,(R Z5334 u90 90),Z1047,Z1047⟩,⟨(R u121 Z2126 121),(R Z6260 u77 77),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3306 126),Z7039,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4564 u106 106),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u91 Z1384 91),(R Z5577 u117 117),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2498,(R (R Z6494 u24 24) u28 28),Z2498,Z2498⟩,⟨Z3531,Z7285,Z3531,Z3531⟩⟩,⟨⟨Z551,(R (R Z4793 u76 76) u90 90),Z551,Z551⟩,⟨(R u1 Z1677 1),(R Z5796 u107 107),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u56 Z2671 56),Z6712,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3760,(R Z7526 u28 28),Z3760,Z3760⟩⟩,⟨⟨Z783,Z4974,Z783,Z783⟩,⟨(R Z1923 u117 117),Z6036,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2958 121),(R (R Z6841 u28 28) u68 68),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R (R Z4010 u76 76) u106 106),(R Z7766 u28 28),(R (R Z4010 u76 76) u106 106),(R (R Z4010 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4372,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1106,(R (R (R Z5373 u90 90) u106 106) u107 107),Z1106,Z1106⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6312 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3352,Z7070,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z339 7),Z4627,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1475,(R Z5620 u107 107),Z1475,Z1475⟩,⟨(R u121 Z2548 121),(R Z6528 u24 24),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3613,(R Z7327 u77 77),Z3613,Z3613⟩⟩,⟨⟨Z657,(R (R Z4834 u76 76) u117 117),Z657,Z657⟩,⟨(R u100 Z1739 100),Z5838,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6741 u68 68),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3823,(R (R Z7593 u28 28) u44 44),Z3823,Z3823⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5017 u106 106) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1966,Z6102,Z1966,Z1966⟩,⟨(R u57 Z3021 57),(R Z6885 u77 77),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4055⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4414,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u7 Z1143 7),(R Z5395 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u126 Z2394 126),(R Z6360 u24 24),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3413,(R (R Z7118 u24 24) u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z415 65),(R Z4680 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u63 Z1557 63),(R Z5715 u106 106),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2611,Z6584,Z2611,Z2611⟩,⟨Z3649,(R Z7413 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R Z703 u77 77),(R (R Z4871 u76 76) u107 107),(R Z703 u77 77),(R Z703 u77 77)⟩,⟨(R Z1817 u107 107),Z5918,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u63 Z2840 63),(R (R Z6767 u68 68) u77 77),(R u63 Z2840 63),(R u63 Z2840 63)⟩,⟨Z3864,(R (R Z7692 u24 24) u28 28),Z3864,Z3864⟩⟩,⟨⟨(R u20 Z866 20),(R Z5200 u90 90),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R u7 Z1995 7),(R Z6154 u44 44),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3119,(R Z6918 u77 77),Z3119,Z3119⟩,(R Z4088 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4239 u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u20 Z973 20),Z5285,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u100 Z2061 100),Z6213,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u126 Z3209 126),Z6964,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z291,(R Z4519 u107 107),Z291,Z291⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5551 u107 107),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6440,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3472,(R Z7223 u44 44),Z3472,Z3472⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R (R Z4774 u76 76) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨Z1646,(R (R Z5770 u106 106) u117 117),Z1646,Z1646⟩,⟨Z2657,Z6661,Z2657,Z2657⟩,⟨Z3719,Z7495,Z3719,Z3719⟩⟩,⟨⟨Z758,Z4931,Z758,Z758⟩,⟨Z1885,(R Z5996 u68 68),Z1885,Z1885⟩,⟨(R u57 Z2946 57),(R Z6817 u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z3976 u76 76),(R Z7745 u28 28),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4283 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1073 u87 87) u117 117),(R (R Z5343 u90 90) u107 107),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z6273 u77 77),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3319,(R Z7043 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z320 71),(R Z4582 u106 106),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u91 Z1390 91),(R Z5599 u107 107),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2503,(R Z6502 u24 24),Z2503,Z2503⟩,⟨Z3566,(R Z7294 u77 77),Z3566,Z3566⟩⟩,⟨⟨Z605,(R (R Z4817 u76 76) u107 107),Z605,Z605⟩,⟨(R u65 Z1694 65),(R Z5805 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u20 Z2681 20),(R Z6716 u68 68),(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3776,(R Z7567 u24 24),Z3776,Z3776⟩⟩,⟨⟨Z798,Z4983,Z798,Z798⟩,⟨Z1931,Z6049,Z1931,Z1931⟩,⟨(R u121 Z2962 121),(R (R Z6845 u28 28) u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R (R Z4016 u76 76) u107 107),(R Z7827 u44 44),(R (R Z4016 u76 76) u107 107),(R (R Z4016 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4383 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1114,(R (R Z5377 u90 90) u106 106),Z1114,Z1114⟩,⟨(R Z2321 u61 61),Z6328,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3372,(R Z7078 u44 44),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z363 71),(R Z4636 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1497 u77 77),Z5626,(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨Z2576,(R Z6544 u28 28),Z2576,Z2576⟩,⟨Z3617,(R (R (R Z7343 u24 24) u28 28) u77 77),Z3617,Z3617⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4854 u76 76),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u100 Z1751 100),Z5845,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u126 Z2818 126),(R Z6750 u68 68),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3829,(R Z7627 u44 44),Z3829,Z3829⟩⟩,⟨⟨(R u1 Z830 1),Z5031,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1973,Z6110,Z1973,Z1973⟩,⟨(R u121 Z3046 121),Z6889,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4060 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4431 u106 106),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5401 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u63 Z2407 63),Z6368,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3425,(R (R Z7133 u28 28) u44 44),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z428 65),Z4704,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1574 u27 27),Z5736,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2620,Z6597,Z2620,Z2620⟩,⟨Z3665,(R Z7437 u24 24),Z3665,Z3665⟩⟩,⟨⟨(R u7 Z710 7),(R Z4878 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1849 100),Z5950,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R Z6782 u24 24) u68 68),(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩,⟨Z3874,(R (R Z7696 u24 24) u28 28),Z3874,Z3874⟩⟩,⟨⟨(R u20 Z877 20),Z5233,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u71 Z2010 71),Z6168,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6923 u77 77),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4248,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R u20 Z992 20) u24 24) u28 28),Z5296,(R (R (R u20 Z992 20) u24 24) u28 28),(R (R (R u20 Z992 20) u24 24) u28 28)⟩,⟨(R Z2080 u120 120),Z6226,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u63 Z3230 63),Z6981,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z295,(R Z4539 u117 117),Z295,Z295⟩,⟨(R u91 Z1369 91),(R Z5557 u107 107),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2487,(R Z6456 u28 28),Z2487,Z2487⟩,⟨Z3505,(R Z7247 u24 24),Z3505,Z3505⟩⟩,⟨⟨(R Z514 u27 27),(R Z4782 u76 76),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1654,(R Z5777 u106 106),Z1654,Z1654⟩,⟨Z2661,Z6680,Z2661,Z2661⟩,⟨Z3737,(R Z7513 u24 24),Z3737,Z3737⟩⟩,⟨⟨Z772,(R (R Z4943 u90 90) u107 107),Z772,Z772⟩,⟨Z1895,(R Z6012 u68 68),Z1895,Z1895⟩,⟨(R u121 Z2950 121),(R (R (R Z6829 u24 24) u28 28) u68 68),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R (R Z3988 u76 76) u90 90),(R Z7753 u28 28),(R (R Z3988 u76 76) u90 90),(R (R Z3988 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4292 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1082,(R Z5347 u90 90),Z1082,Z1082⟩,⟨Z2207,(R Z6288 u77 77),Z2207,Z2207⟩,⟨Z3323,(R Z7053 u77 77),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z327 71),(R Z4591 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u91 Z1427 91),(R Z5609 u106 106),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u57 Z2509 57),(R Z6510 u24 24),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3589,(R Z7301 u77 77),Z3589,Z3589⟩⟩,⟨⟨Z618,(R Z4824 u76 76),Z618,Z618⟩,⟨(R u65 Z1701 65),Z5818,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u100 Z2700 100),(R Z6724 u68 68),(R u100 Z2700 100),(R u100 Z2700 100)⟩,⟨Z3783,(R (R Z7584 u24 24) u44 44),Z3783,Z3783⟩⟩,⟨⟨(R Z805 u76 76),(R Z5003 u107 107),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6060 u24 24),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6863 u68 68),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4030 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4392,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1121,(R (R Z5383 u90 90) u107 107),Z1121,Z1121⟩,⟨(R Z2345 u77 77),Z6337,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3380,(R Z7084 u24 24),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z370 71),Z4656,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u126 Z1535 126),Z5632,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2586 u54 54),(R Z6560 u28 28),(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3632,(R (R Z7357 u28 28) u77 77),Z3632,Z3632⟩⟩,⟨⟨Z692,(R (R Z4861 u76 76) u106 106),Z692,Z692⟩,⟨Z1765,(R Z5858 u117 117),Z1765,Z1765⟩,⟨(R u63 (R u56 Z2827 56) 63),(R Z6757 u68 68),(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,⟨Z3835,(R Z7636 u24 24),Z3835,Z3835⟩⟩,⟨⟨(R u65 Z847 65),Z5045,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1977,Z6124,Z1977,Z1977⟩,⟨(R (R Z3092 u44 44) u64 64),Z6893,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩,Z4071⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4435 u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R Z5410 u90 90),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨Z2429,Z6400,Z2429,Z2429⟩,⟨Z3441,(R Z7167 u44 44),Z3441,Z3441⟩⟩,⟨⟨Z452,(R (R Z4735 u76 76) u90 90),Z452,Z452⟩,⟨(R u91 Z1591 91),(R Z5748 u117 117),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2632,Z6628,Z2632,Z2632⟩,⟨Z3677,(R Z7446 u28 28),Z3677,Z3677⟩⟩,⟨⟨(R u7 Z719 7),(R Z4884 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1856 100),(R Z5964 u68 68),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u56 Z2884 56),(R Z6793 u68 68),(R u56 Z2884 56),(R u56 Z2884 56)⟩,⟨Z3878,(R Z7715 u24 24),Z3878,Z3878⟩⟩,⟨⟨Z909,Z5241,Z909,Z909⟩,⟨(R u71 Z2018 71),Z6178,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3197 126),Z6932,(R u126 Z3197 126),(R u126 Z3197 126)⟩,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4263 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1038,(R (R Z5330 u90 90) u106 106),Z1038,Z1038⟩,⟨(R u57 Z2095 57),(R Z6244 u77 77),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z6993 u28 28),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4554 u106 106) u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u91 Z1376 91),(R Z5562 u117 117),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2491,Z6472,Z2491,Z2491⟩,⟨Z3522,(R Z7254 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u91 Z531 91),(R (R (R Z4789 u76 76) u90 90) u106 106),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1659,(R Z5789 u107 107),Z1659,Z1659⟩,⟨Z2665,(R Z6700 u44 44),Z2665,Z2665⟩,⟨Z3754,(R Z7520 u24 24),Z3754,Z3754⟩⟩,⟨⟨Z777,(R Z4947 u90 90),Z777,Z777⟩,⟨Z1919,(R Z6024 u68 68),Z1919,Z1919⟩,⟨(R u121 Z2954 121),(R (R (R Z6835 u24 24) u44 44) u68 68),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z3998 u76 76),(R Z7761 u28 28),(R Z3998 u76 76),(R Z3998 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4306 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5364 u90 90) u107 107),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),Z6300,(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨Z3333,(R (R Z7058 u28 28) u77 77),Z3333,Z3333⟩⟩,⟨⟨Z334,(R (R Z4607 u107 107) u117 117),Z334,Z334⟩,⟨Z1464,(R (R Z5613 u106 106) u117 117),Z1464,Z1464⟩,⟨(R u121 Z2535 121),(R (R Z6518 u24 24) u44 44),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3595,(R (R Z7322 u28 28) u77 77),Z3595,Z3595⟩⟩,⟨⟨Z625,(R Z4830 u76 76),Z625,Z625⟩,⟨Z1729,(R Z5824 u117 117),Z1729,Z1729⟩,⟨Z2738,(R Z6734 u68 68),Z2738,Z2738⟩,⟨Z3805,(R Z7589 u28 28),Z3805,Z3805⟩⟩,⟨⟨(R Z809 u76 76),(R Z5013 u106 106),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1957,Z6080,Z1957,Z1957⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6876 u68 68),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4042 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4405 u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1126,(R (R Z5388 u90 90) u107 107),Z1126,Z1126⟩,⟨(R u126 Z2382 126),Z6348,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3386,(R Z7097 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u1 Z392 1),Z4667,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u126 Z1546 126),Z5645,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2605,(R Z6568 u28 28),Z2605,Z2605⟩,⟨Z3642,(R Z7400 u24 24),Z3642,Z3642⟩⟩,⟨⟨(R Z699 u77 77),(R (R Z4866 u76 76) u106 106),(R Z699 u77 77),(R Z699 u77 77)⟩,⟨(R Z1790 u36 36),(R Z5890 u77 77),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u63 (R u56 Z2833 56) 63),(R Z6761 u68 68),(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩,⟨Z3859,(R Z7650 u28 28),Z3859,Z3859⟩⟩,⟨⟨(R u65 Z854 65),(R Z5194 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1987 7),Z6136,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3107,(R Z6897 u44 44),Z3107,Z3107⟩,(R Z4083 u106 106)⟩⟩,⟨⟨⟨Z265,Z4447,Z265,Z265⟩,⟨(R u57 Z1242 57),Z5519,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z6409 u28 28),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3451,(R Z7192 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z461,(R Z4743 u76 76),Z461,Z461⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5756 u106 106) u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2645,(R Z6640 u44 44),Z2645,Z2645⟩,⟨Z3696,(R Z7452 u28 28),Z3696,Z3696⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4894 u76 76) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 (R Z1867 u68 68) 100),(R Z5974 u68 68),(R u100 (R Z1867 u68 68) 100),(R u100 (R Z1867 u68 68) 100)⟩,⟨(R (R u56 (R (R Z2904 u24 24) u54 54) 56) u64 64),(R Z6797 u68 68),(R (R u56 (R (R Z2904 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u24 24) u54 54) 56) u64 64)⟩,⟨Z3882,(R (R Z7728 u24 24) u44 44),Z3882,Z3882⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5269 u106 106),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u71 Z2023 71),(R Z6190 u24 24),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3201 126),Z6940,(R u126 Z3201 126),(R u126 Z3201 126)⟩,Z4200⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31360 ok31360)
