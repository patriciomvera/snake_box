import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s37976 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359067) (lf 7674737351848366751806) (lf 90117)) (node (lf 160532187619362) (lf 864776895194464284) (lf 160532187619362) (lf 160532187619362)) (node (lf 99739700883462732043010058) (lf 1080969471201902650) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1908841) (lf 1130507971215212582) (lf 1908841) (lf 1908841))) (node (node (lf 112711552966797) (lf 864774695634010123) (lf 112711552966797) (lf 112711552966797)) (node (lf 1062946280693907596) (lf 11543707706) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6107603027) (lf 1008911876761583680) (lf 6107603027) (lf 6107603027)) (node (lf 13577312605488510795824) (lf 6272523563778688778248) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 7822230220957683957892) (lf 702645109585575960) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076653868811560468630) (lf 1035926877187293236) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526963769429) (lf 1035944469642133588) (lf 66526963769429) (lf 66526963769429)) (node (lf 7986733119) (lf 8560289124092278980616) (lf 7986733119) (lf 7986733119))) (node (node (lf 18143888236565) (lf 918817894920978456) (lf 18143888236565) (lf 18143888236565)) (node (lf 13624713411) (lf 100062672142390) (lf 13624713411) (lf 13624713411)) (node (lf 53332689952801) (lf 1130496974353940492) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227943) (lf 7969930269934786052116) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597587) (lf 3457383) (lf 8781623064364780814404) (lf 1597587)) (node (lf 12148121765) (lf 954848890963263516) (lf 12148121765) (lf 12148121765)) (node (lf 12249124497688531386380) (lf 981902372551442490) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 58830516477995) (lf 1130534359763107882) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 3288473613) (lf 131952938975243) (lf 3288473613) (lf 3288473613)) (node (lf 1369129474381430800) (lf 126455380754504) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 12544308436063486623764) (lf 1008922871206674504) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 974947) (lf 7674521149379438624776) (lf 974947) (lf 974947))) (node (node (lf 14429642899) (lf 7084360455804573614104) (lf 14429642899) (lf 14429642899)) (node (lf 34638710399003) (lf 963869282075738164) (lf 34638710399003) (lf 34638710399003)) (node (lf 119311374647448) (lf 1080981566367072342) (lf 119311374647448) (lf 119311374647448)) (node (lf 3449251) (lf 8781316788803793485836) (lf 3449251) (lf 3449251))) (node (node (lf 990879889489035404) (lf 8855473066865280729112) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 14295802051) (lf 981884780365283382) (lf 14295802051) (lf 14295802051)) (node (lf 1013431976714698912) (lf 1130493676490096662) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3178809) (lf 7674755344256643710998) (lf 3178809) (lf 3178809)))) (node (node (node (lf 13221568645) (lf 3482023) (lf 8560289163674697580624) (lf 13221568645)) (node (lf 11208532105) (lf 98967589699636) (lf 11208532105) (lf 11208532105)) (node (lf 8707854107422429315212) (lf 918839882200711232) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1957999) (lf 1130534361105285182) (lf 1957999) (lf 1957999))) (node (node (lf 12013723795) (lf 8053538827) (lf 12013723795) (lf 12013723795)) (node (lf 12148170915) (lf 117659287765078) (lf 12148170915) (lf 12148170915)) (node (lf 52232775720983) (lf 1035951066443415624) (lf 52232775720983) (lf 52232775720983)) (node (lf 1126035161941164210) (lf 7969732104954111623176) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1677893641) (lf 7896026202248525037592) (lf 1677893641) (lf 1677893641)) (node (lf 35738356244527) (lf 954862084163272756) (lf 35738356244527) (lf 35738356244527)) (node (lf 9224371956933029675162) (lf 1080990362460094566) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211535) (lf 7231844329804901122060) (lf 3211535) (lf 3211535))) (node (node (lf 53328528744465) (lf 1080958479038808092) (lf 53328528744465) (lf 53328528744465)) (node (lf 14362927298) (lf 8265096208204882935862) (lf 14362927298) (lf 14362927298)) (node (lf 15906709669) (lf 1130496975293464602) (lf 15906709669) (lf 15906709669)) (node (lf 3547567) (lf 8781541979780278698016) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9740205138888510980100) (lf 3219847) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10994520702000933650442) (lf 954863188104085558) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 53331750395977) (lf 8265096213702441074752) (lf 53331750395977) (lf 53331750395977)) (node (lf 16108085478) (lf 1130522267685158992) (lf 16108085478) (lf 16108085478))) (node (node (lf 117108525670547) (lf 117655797940235) (lf 117108525670547) (lf 117108525670547)) (node (lf 99517749035156) (lf 7084369478396991160372) (lf 99517749035156) (lf 99517749035156)) (node (lf 9076798002144061571222) (lf 1008918474770874444) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577781943) (lf 7453367386077380771848) (lf 16577781943) (lf 16577781943))) (node (node (lf 7969714099905612644488) (lf 8486367048604578218008) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4362575921) (lf 8855446060660679245876) (lf 4362575921) (lf 4362575921)) (node (lf 53332690034775) (lf 1130500272620437512) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293467) (lf 5903633724897170210836) (lf 3293467) (lf 3293467))) (node (node (lf 1008911880453062808) (lf 819740898920677404) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 57729796874309) (lf 8855446061760190873654) (lf 57729796874309) (lf 57729796874309)) (node (lf 131407277777095) (lf 1130512368859136032) (lf 131407277777095) (lf 131407277777095)) (node (lf 3457357) (lf 7305793449980110340134) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 286727) (lf 3490139) (lf 8191327250706466537534) (lf 286727)) (node (lf 11611185315) (lf 8265006121918684200988) (lf 11611185315) (lf 11611185315)) (node (lf 13691871426) (lf 126450682888250) (lf 13691871426) (lf 13691871426)) (node (lf 66528037642313) (lf 1130517866820010022) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 112161730035853) (lf 83570936971275) (lf 112161730035853) (lf 112161730035853)) (node (lf 3288719399) (lf 963875884916981824) (lf 3288719399) (lf 3288719399)) (node (lf 14430150867) (lf 8855473088855513284672) (lf 14430150867) (lf 14430150867)) (node (lf 132507192074417) (lf 7674476113383164837896) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10256777027746147745798) (lf 819749700382408728) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 4362526745) (lf 864790089333997620) (lf 4362526745) (lf 4362526745)) (node (lf 66526426865689) (lf 116556286476372) (lf 66526426865689) (lf 66526426865689)) (node (lf 210014640521278) (lf 6051198665889813790732) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 33537319477269) (lf 8855392002071987912728) (lf 33537319477269) (lf 33537319477269)) (node (lf 14161600707) (lf 7527136373262611120182) (lf 14161600707) (lf 14161600707)) (node (lf 1585320401457250336) (lf 1130525561656688652) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3162411) (lf 8781695095570539806740) (lf 3162411) (lf 3162411)))) (node (node (node (lf 872488965) (lf 3359083) (lf 8781587036667273412678) (lf 872488965)) (node (lf 56628540203047) (lf 8265123215508996046876) (lf 56628540203047) (lf 56628540203047)) (node (lf 130306155323595) (lf 1035947767908483130) (lf 130306155323595) (lf 130306155323595)) (node (lf 13355929156955920744490) (lf 1130517867491098672) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 5435957257) (lf 1035926877187244043) (lf 5435957257) (lf 5435957257)) (node (lf 11216124835161333678096) (lf 954875282731991116) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 117112149942421) (lf 116556286296136) (lf 117112149942421) (lf 117112149942421)) (node (lf 679987) (lf 6125039683181291503624) (lf 679987) (lf 679987))) (node (node (lf 1253401) (lf 7896017195049270280216) (lf 1253401) (lf 1253401)) (node (lf 11584834534455804051498) (lf 98963160629300) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 52232909905995) (lf 8855473103149164445786) (lf 52232909905995) (lf 52232909905995)) (node (lf 3178761) (lf 7453160222693544607756) (lf 3178761) (lf 3178761))) (node (node (lf 1826977) (lf 810742501396086812) (lf 1826977) (lf 1826977)) (node (lf 14295801989) (lf 1080963973643829302) (lf 14295801989) (lf 14295801989)) (node (lf 7181492323) (lf 1130507970141470742) (lf 7181492323) (lf 7181492323)) (node (lf 3309881) (lf 6125039693076896153626) (lf 3309881) (lf 3309881)))) (node (node (node (lf 11074183301) (lf 3424627) (lf 8781695132953935151192) (lf 11074183301)) (node (lf 15637733513) (lf 954862088592457780) (lf 15637733513) (lf 15637733513)) (node (lf 6376005711) (lf 1035933474257174592) (lf 6376005711) (lf 6376005711)) (node (lf 62129856929839) (lf 1130534361507938372) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1220629) (lf 105560230330375) (lf 1220629) (lf 1220629)) (node (lf 819754100241744018) (lf 1080983768879988826) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 103367511432038939215151126) (lf 126450951569480) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023543) (lf 7305658325498614562824) (lf 2023543) (lf 2023543))) (node (node (lf 5972959257) (lf 819738702179123224) (lf 5972959257) (lf 5972959257)) (node (lf 4362592303) (lf 8265105214304626065460) (lf 4362592303) (lf 4362592303)) (node (lf 15101305051) (lf 137999447662624) (lf 15101305051) (lf 15101305051)) (node (lf 3326223) (lf 7969714092754625363980) (lf 3326223) (lf 3326223))) (node (node (lf 10625756950164750401552) (lf 7084360458003596869660) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 126458200121538) (lf 954863184614424630) (lf 126458200121538) (lf 126458200121538)) (node (lf 127558517031076) (lf 1130512368456482842) (lf 127558517031076) (lf 127558517031076)) (node (lf 3211591) (lf 7305658340891777351716) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10201669764) (lf 3441021) (lf 10201669764) (lf 10201669764)) (node (lf 11544125602) (lf 100067101720630) (lf 11544125602) (lf 11544125602)) (node (lf 53331750363153) (lf 954868682172563520) (lf 53331750363153) (lf 53331750363153)) (node (lf 16108085478) (lf 1130534362313244752) (lf 16108085478) (lf 16108085478))) (node (node (lf 117108525703317) (lf 1035951066443415563) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228309015) (lf 7896026217641687826484) (lf 4228309015) (lf 4228309015)) (node (lf 1777753) (lf 112158239965260) (lf 1777753) (lf 1777753)) (node (lf 8121147481) (lf 7674737322161552801800) (lf 8121147481) (lf 8121147481))) (node (node (lf 972865490711117960) (lf 918817891968155672) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 11806208975238779502624) (lf 1035926878395613236) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 6376087639) (lf 1130514566271811592) (lf 6376087639) (lf 6376087639)) (node (lf 3490077) (lf 7231817312605183361044) (lf 3490077) (lf 3490077))) (node (node (lf 2886000675) (lf 8264961085922410414108) (lf 2886000675) (lf 2886000675)) (node (lf 57729259970569) (lf 1035927977907241014) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407143526567) (lf 1130525562998865952) (lf 131407143526567) (lf 131407143526567)) (node (lf 3342673) (lf 8781587019075087368230) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 286739) (lf 3375457) (lf 7674737355146901635140) (lf 286739)) (node (lf 12148056227) (lf 864776898415689756) (lf 12148056227) (lf 12148056227)) (node (lf 1679437) (lf 954875276826345530) (lf 1679437) (lf 1679437)) (node (lf 16175145191) (lf 1130500274902138922) (lf 16175145191) (lf 16175145191))) (node (node (lf 385041) (lf 98967589650443) (lf 385041) (lf 385041)) (node (lf 4228243499) (lf 105564659859520) (lf 4228243499) (lf 4228243499)) (node (lf 14698602707) (lf 1080969471739166784) (lf 14698602707) (lf 14698602707)) (node (lf 132506789224625) (lf 5903624711100845686792) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10256777044238822162438) (lf 963864888458526744) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 8120705077) (lf 8043645206227906461748) (lf 8120705077) (lf 8120705077)) (node (lf 66526426767385) (lf 981902374564741206) (lf 66526426767385) (lf 66526426767385)) (node (lf 3195139) (lf 7010429357724455305228) (lf 3195139) (lf 3195139))) (node (node (lf 86322065875085) (lf 963853890255241240) (lf 86322065875085) (lf 86322065875085)) (node (lf 8338874188302428700867) (lf 8265006136212335362102) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025179345) (lf 1130493676355878932) (lf 123710025179345) (lf 123710025179345)) (node (lf 3178801) (lf 7453223278585886048278) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1409392645) (lf 3506539) (lf 8560289158177139441734) (lf 1409392645)) (node (lf 10847144912193109417990) (lf 1008892085552283676) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 114912724033677) (lf 1080987063388209210) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315742797) (lf 1130511271360757822) (lf 7315742797) (lf 7315742797))) (node (node (lf 1204243) (lf 864791188308672519) (lf 1204243) (lf 1204243)) (node (lf 132504104607917) (lf 112161729740876) (lf 132504104607917) (lf 132504104607917)) (node (lf 121510330671253) (lf 117654858416200) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023635) (lf 7453205256490795139080) (lf 2023635) (lf 2023635))) (node (node (lf 18143619768329) (lf 810731502924365848) (lf 18143619768329) (lf 18143619768329)) (node (lf 11584834533905444192282) (lf 8486421107193269551156) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1558297154224275482) (lf 1080983765390327898) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3293449) (lf 7010456379322219577356) (lf 3293449) (lf 3293449))) (node (node (lf 1564823) (lf 94568469561372) (lf 1564823) (lf 1564823)) (node (lf 56630687899719) (lf 8043699250522946633782) (lf 56630687899719) (lf 56630687899719)) (node (lf 1859779) (lf 1130517865746268182) (lf 1859779) (lf 1859779)) (node (lf 3506491) (lf 7305631313796454940698) (lf 3506491) (lf 3506491)))) (node (node (node (lf 188423) (lf 3375481) (lf 188423) (lf 188423)) (node (lf 15637815433) (lf 1035926881885274164) (lf 15637815433) (lf 15637815433)) (node (lf 7449731147) (lf 7822338327135587500096) (lf 7449731147) (lf 7449731147)) (node (lf 7584211023) (lf 1130531063107223622) (lf 7584211023) (lf 7584211023))) (node (node (lf 46732801155093) (lf 117653516124171) (lf 46732801155093) (lf 46732801155093)) (node (lf 3557187605) (lf 1080987067414872160) (lf 3557187605) (lf 3557187605)) (node (lf 119311441649815) (lf 8053932104) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147447) (lf 7305676339897124077576) (lf 8121147447) (lf 8121147447))) (node (node (lf 119307280507029) (lf 83567716024344) (lf 119307280507029) (lf 119307280507029)) (node (lf 12953575607) (lf 963869284357554228) (lf 12953575607) (lf 12953575607)) (node (lf 15101305045) (lf 1130480481410842632) (lf 15101305045) (lf 15101305045)) (node (lf 3227927) (lf 7453250294686092181516) (lf 3227927) (lf 3227927))) (node (node (lf 15100813469) (lf 8043591149838238384156) (lf 15100813469) (lf 15100813469)) (node (lf 40136939708425) (lf 963870383869182006) (lf 40136939708425) (lf 40136939708425)) (node (lf 61029942616135) (lf 1130531060154433562) (lf 61029942616135) (lf 61029942616135)) (node (lf 3342663) (lf 7969885242734605287460) (lf 3342663) (lf 3342663)))) (node (node (node (lf 614411) (lf 3359103) (lf 614411) (lf 614411)) (node (lf 1400994) (lf 11543314490) (lf 1400994) (lf 1400994)) (node (lf 101553901350691461298454544) (lf 963875880487796800) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 62129856946257) (lf 1071978764957499486) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 99516339626117) (lf 126451891093515) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015642742935) (lf 819754095341912116) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106603545) (lf 963886875604074580) (lf 48934106603545) (lf 48934106603545)) (node (lf 892989) (lf 7674755336560062316552) (lf 892989) (lf 892989))) (node (node (lf 10404368996933625331722) (lf 1008889885857742872) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 12953567392) (lf 864791188308705334) (lf 12953567392) (lf 12953567392)) (node (lf 123710025195735) (lf 1130531058946473992) (lf 123710025195735) (lf 123710025195735)) (node (lf 3244321) (lf 6493974571253223391252) (lf 3244321) (lf 3244321))) (node (node (lf 15235063971) (lf 819740902141902876) (lf 15235063971) (lf 15235063971)) (node (lf 57730333745161) (lf 105557948629050) (lf 57730333745161) (lf 57730333745161)) (node (lf 131407143297191) (lf 1130496975964553252) (lf 131407143297191) (lf 131407143297191)) (node (lf 3473749) (lf 8560262121186212380714) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 7969930296323065118788) (lf 1204357)) (node (lf 12148056197) (lf 85769960620060) (lf 12148056197) (lf 12148056197)) (node (lf 59928820162629) (lf 112158239719482) (lf 59928820162629) (lf 59928820162629)) (node (lf 61030211084363) (lf 1130517867088445482) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 647215) (lf 11543314443) (lf 647215) (lf 647215)) (node (lf 7449600047) (lf 116559775957064) (lf 7449600047) (lf 7449600047)) (node (lf 14698569875) (lf 1080976068271767624) (lf 14698569875) (lf 14698569875)) (node (lf 1085498367919390896) (lf 7010438362724686807048) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 12282175639) (lf 1080958478770372632) (lf 12282175639) (lf 12282175639)) (node (lf 1405189058732671028) (lf 8855301945472603127860) (lf 1405189058732671028) (lf 1405189058732671028)) (node (lf 123709622509721) (lf 1035945569153761366) (lf 123709622509721) (lf 123709622509721)) (node (lf 3285391) (lf 7674512144379207122956) (lf 3285391) (lf 3285391))) (node (node (lf 720662262378037388) (lf 981868289704280088) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11953832472922519257092) (lf 864791192066850870) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 123709890896033) (lf 1130507970007253012) (lf 123709890896033) (lf 123709890896033)) (node (lf 3309873) (lf 7305793441184017317910) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4630814725) (lf 3375473) (lf 8560262138778398425162) (lf 4630814725)) (node (lf 15503646887) (lf 1080949679992946716) (lf 15503646887) (lf 15503646887)) (node (lf 8707854109071898132676) (lf 126451891093562) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175177901) (lf 1130522266477199422) (lf 16175177901) (lf 16175177901))) (node (node (lf 10134659219) (lf 100063611633675) (lf 10134659219) (lf 10134659219)) (node (lf 3691421747) (lf 1080980470345105492) (lf 3691421747) (lf 3691421747)) (node (lf 990909030104334484) (lf 1035947767908483144) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2056371) (lf 7231862342004387381256) (lf 2056371) (lf 2056371))) (node (node (lf 48929945346057) (lf 7084369463003828371480) (lf 48929945346057) (lf 48929945346057)) (node (lf 4362575925) (lf 7896161325630509187124) (lf 4362575925) (lf 4362575925)) (node (lf 122610245066955) (lf 123153356243040) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244301) (lf 6051252709085342334988) (lf 3244301) (lf 3244301))) (node (node (lf 1318945) (lf 981879287236476956) (lf 1318945) (lf 1318945)) (node (lf 98531217785703672605851654) (lf 8855355989767643299894) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638225093) (lf 1130534358420930582) (lf 15638225093) (lf 15638225093)) (node (lf 3277119) (lf 7969786161343779700768) (lf 3277119) (lf 3277119)))) (node (node (node (lf 13745036271621) (lf 3473785) (lf 13745036271621) (lf 13745036271621)) (node (lf 127555161342088) (lf 100067101327414) (lf 127555161342088) (lf 127555161342088)) (node (lf 1712209) (lf 918839884214009920) (lf 1712209) (lf 1712209)) (node (lf 7449960527) (lf 1130522267282505802) (lf 7449960527) (lf 7449960527))) (node (node (lf 86321931657363) (lf 116556286296075) (lf 86321931657363) (lf 86321931657363)) (node (lf 93091568025196665124454420) (lf 126455380901990) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122609976533143) (lf 8265123241897275113548) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986798679) (lf 7674701293364533772296) (lf 7986798679) (lf 7986798679))) (node (node (lf 119307817394325) (lf 7527136356769936703512) (lf 119307817394325) (lf 119307817394325)) (node (lf 35738356260897) (lf 8855419039062914973748) (lf 35738356260897) (lf 35738356260897)) (node (lf 14832803997) (lf 1130491476527284232) (lf 14832803997) (lf 14832803997)) (node (lf 3162395) (lf 7969876222341210996748) (lf 3162395) (lf 3162395))) (node (node (lf 106113677893785) (lf 8855247889082935050268) (lf 106113677893785) (lf 106113677893785)) (node (lf 57730333745223) (lf 8855419040162426601526) (lf 57730333745223) (lf 57730333745223)) (node (lf 108203214782563847118798918) (lf 1130496975696117792) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3195211) (lf 8781587017975575740452) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9887797105876965343236) (lf 3473791) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 97318390243469) (lf 123156845822010) (lf 97318390243469) (lf 97318390243469)) (node (lf 16107839692) (lf 981890278997311552) (lf 16107839692) (lf 16107839692)) (node (lf 62129722695761) (lf 5534653800828964536328) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 6641530511650192507012) (lf 774704908015468568) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1107989974220161190) (lf 98960878813236) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 66526426882121) (lf 981901275053113428) (lf 66526426882121) (lf 66526426882121)) (node (lf 1941725) (lf 8781587002582412951560) (lf 1941725) (lf 1941725))) (node (node (lf 120407060603027) (lf 83570937364504) (lf 120407060603027) (lf 120407060603027)) (node (lf 4765294659) (lf 963870381587251254) (lf 4765294659) (lf 4765294659)) (node (lf 123160269373654) (lf 1130488178260787212) (lf 123160269373654) (lf 123160269373654)) (node (lf 3309861) (lf 7969714097152671875092) (lf 3309861) (lf 3309861))) (node (node (lf 12013887651) (lf 954848888547131420) (lf 12013887651) (lf 12013887651)) (node (lf 1663051) (lf 981890277923356730) (lf 1663051) (lf 1663051)) (node (lf 8781695141208057757862) (lf 1130531060825522212) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3408215) (lf 8781623053369664536624) (lf 3408215) (lf 3408215)))))) (node (node (node (node (node (lf 155653) (lf 3391835) (lf 7969885257028256448574) (lf 155653)) (node (lf 160531180961796) (lf 7527136358968959959068) (lf 160531180961796) (lf 160531180961796)) (node (lf 99740291233317385788735498) (lf 105561169854522) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66528037642343) (lf 1130511269750145062) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 94568470126724) (lf 83567715745799) (lf 94568470126724) (lf 94568470126724)) (node (lf 1062944631225090188) (lf 105564659580992) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5704933395) (lf 8855446067257749012544) (lf 5704933395) (lf 5704933395)) (node (lf 13577312605488242360368) (lf 7231754255613330292744) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 7822230220957885309060) (lf 8264843990133075312664) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4362526773) (lf 98963160514612) (lf 4362526773) (lf 4362526773)) (node (lf 53332287332377) (lf 8855473099850629562452) (lf 53332287332377) (lf 53332287332377)) (node (lf 7449862207) (lf 5534689831825006821388) (lf 7449862207) (lf 7449862207))) (node (node (lf 18143888236557) (lf 7896161310237346398232) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161584323) (lf 1080963973643714614) (lf 14161584323) (lf 14161584323)) (node (lf 53332287299617) (lf 1130500272888872972) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260711) (lf 8191291198819703324692) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597603) (lf 3178857) (lf 7969930297422576746566) (lf 1597603)) (node (lf 11611185285) (lf 8265105201110486532124) (lf 11611185285) (lf 11611185285)) (node (lf 12249124496039062568972) (lf 1008923970718318650) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 13355938164705535475786) (lf 1130507971886301232) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 5435957261) (lf 11543707659) (lf 5435957261) (lf 5435957261)) (node (lf 1369155863667154990) (lf 11543593032) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 12544308434414017740820) (lf 1035944469373550664) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 974931) (lf 7969669054559328321544) (lf 974931) (lf 974931))) (node (node (lf 118209782145171) (lf 810731500642664472) (lf 118209782145171) (lf 118209782145171)) (node (lf 34638576115755) (lf 981883680853655604) (lf 34638576115755) (lf 34638576115755)) (node (lf 123159866687640) (lf 8855446081551400173658) (lf 123159866687640) (lf 123159866687640)) (node (lf 3482023) (lf 5903633720499123699724) (lf 3482023) (lf 3482023))) (node (node (lf 1319067) (lf 1035911485232824344) (lf 1319067) (lf 1319067)) (node (lf 14295867589) (lf 1008906378532159542) (lf 14295867589) (lf 14295867589)) (node (lf 1013431976446263456) (lf 1130494776001740822) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3211577) (lf 7969930271034297679894) (lf 3211577) (lf 3211577)))) (node (node (node (lf 10000375941) (lf 3506545) (lf 8781695128555888640080) (lf 10000375941)) (node (lf 15637733541) (lf 864790096044884020) (lf 15637733541) (lf 15637733541)) (node (lf 8707854109071898083468) (lf 954868679756546112) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129856929895) (lf 1130512371275055172) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14161207443) (lf 954868679756480519) (lf 14161207443) (lf 14161207443)) (node (lf 12148170899) (lf 1080981569856733270) (lf 12148170899) (lf 12148170899)) (node (lf 48934106488855) (lf 123152416637000) (lf 48934106488855) (lf 48934106488855)) (node (lf 991349) (lf 8781388844198808289288) (lf 991349) (lf 991349))) (node (node (lf 5972893717) (lf 8043600154838469885976) (lf 5972893717) (lf 5972893717)) (node (lf 4362592315) (lf 8855392017465150701620) (lf 4362592315) (lf 4362592315)) (node (lf 9224371956933029609626) (lf 131949449314410) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244303) (lf 7305631306099873546252) (lf 3244303) (lf 3244303))) (node (node (lf 53330676293657) (lf 94568469954588) (lf 53330676293657) (lf 53330676293657)) (node (lf 15436669122) (lf 8486457137089800208438) (lf 15436669122) (lf 15436669122)) (node (lf 15637979301) (lf 1130500273828397082) (lf 15637979301) (lf 15637979301)) (node (lf 3195205) (lf 7969930276531855818784) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9740205143286557491204) (lf 3375485) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 10994736874783047434250) (lf 963870387358842934) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 62127843418185) (lf 8486457142587358347328) (lf 62127843418185) (lf 62127843418185)) (node (lf 16108085478) (lf 1130525566220091472) (lf 16108085478) (lf 16108085478))) (node (node (lf 117110136283283) (lf 1035947767908483083) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148048020) (lf 819754093060210740) (lf 12148048020) (lf 12148048020)) (node (lf 9076770979996205891734) (lf 1035940071595622476) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577650871) (lf 7674728314962298044424) (lf 16577650871) (lf 16577650871))) (node (node (lf 972865490711134356) (lf 864774698452910104) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 4362575905) (lf 1008905280631341108) (lf 4362575905) (lf 4362575905)) (node (lf 6510338139) (lf 1130507969201946632) (lf 6510338139) (lf 6510338139)) (node (lf 3375389) (lf 7969669061156398088212) (lf 3375389) (lf 3375389))) (node (node (lf 1335331) (lf 7527091322972686172188) (lf 1335331) (lf 1335331)) (node (lf 44535120437257) (lf 1008906380142968886) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407277777063) (lf 1130514567882424352) (lf 131407277777063) (lf 131407277777063)) (node (lf 3490125) (lf 7674728331454972461094) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 155659) (lf 3539291) (lf 8560262132181328658494) (lf 155659)) (node (lf 12148056227) (lf 8486367050803601473564) (lf 12148056227) (lf 12148056227)) (node (lf 14631403723) (lf 7114129466) (lf 14631403723) (lf 14631403723)) (node (lf 1621357445551800392) (lf 1130525563401519142) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 918828892453707908) (lf 1035913683047514123) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 4228259887) (lf 981890283426496576) (lf 4228259887) (lf 4228259887)) (node (lf 14698586323) (lf 1035933475465379904) (lf 14698586323) (lf 14698586323)) (node (lf 132507191877809) (lf 8781280757807751200776) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10256777044238889312274) (lf 864785696656195608) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 8120705079) (lf 7527136372163099492404) (lf 8120705079) (lf 8120705079)) (node (lf 66526963769417) (lf 1080980466855444564) (lf 66526963769417) (lf 66526963769417)) (node (lf 210014103650366) (lf 6124985642184786214924) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 10477894764999764770828) (lf 954846691940007960) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 15235342531) (lf 7822284278442500816950) (lf 15235342531) (lf 15235342531)) (node (lf 1585320401054597152) (lf 1130534357749841932) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3195179) (lf 7010483406417541988374) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1409359877) (lf 3391851) (lf 8191327255104513048646) (lf 1409359877)) (node (lf 10846928735012479320070) (lf 8486484144393913319452) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 114912724082829) (lf 119853881704506) (lf 114912724082829) (lf 114912724082829)) (node (lf 13355938164155175485482) (lf 1130525564072607792) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 3288604689) (lf 98963160465415) (lf 3288604689) (lf 3288604689)) (node (lf 1369155863667154960) (lf 1008918478260535372) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 121510599237829) (lf 981902372551442504) (lf 121510599237829) (lf 121510599237829)) (node (lf 13651122103079349665842) (lf 7010483398720960593928) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 18143619768341) (lf 8043591147639215128600) (lf 18143619768341) (lf 18143619768341)) (node (lf 11584834534455804051482) (lf 1080962874132201524) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 52232909840411) (lf 1035947769116541018) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211529) (lf 7674521151578461880332) (lf 3211529) (lf 3211529))) (node (node (lf 1269911) (lf 819749700650844188) (lf 1269911) (lf 1269911)) (node (lf 954875284410613892) (lf 100063611781174) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 6913024067) (lf 1130511268676403222) (lf 6913024067) (lf 6913024067)) (node (lf 3359035) (lf 6493974574551758274586) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221666949) (lf 3473779) (lf 8781695136252470034526) (lf 13221666949)) (node (lf 11879620745) (lf 963869287847215156) (lf 11879620745) (lf 11879620745)) (node (lf 7449747535) (lf 105560230395968) (lf 7449747535) (lf 7449747535)) (node (lf 7584211047) (lf 1130514570432561222) (lf 7584211047) (lf 7584211047))) (node (node (lf 46732801122323) (lf 105561169854471) (lf 46732801122323) (lf 46732801122323)) (node (lf 1482805) (lf 119858311135322) (lf 1482805) (lf 1482805)) (node (lf 103367511405016791359471638) (lf 1080990361923141704) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 991351) (lf 7453232278088559411208) (lf 991351) (lf 991351))) (node (node (lf 5972893705) (lf 8855256894083166552088) (lf 5972893705) (lf 5972893705)) (node (lf 4228341815) (lf 8486466143189543338036) (lf 4228341815) (lf 4228341815)) (node (lf 14832853205) (lf 138000118751274) (lf 14832853205) (lf 14832853205)) (node (lf 3227925) (lf 6125057699778824273932) (lf 3227925) (lf 3227925))) (node (node (lf 10625756967207516176400) (lf 810733699665920028) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 44535120453701) (lf 8043744286519220420662) (lf 44535120453701) (lf 44535120453701)) (node (lf 129757540286628) (lf 1130514567479771162) (lf 129757540286628) (lf 129757540286628)) (node (lf 3227975) (lf 7674593222366639472676) (lf 3227975) (lf 3227975)))) (node (node (node (lf 106507) (lf 3473789) (lf 106507) (lf 106507)) (node (lf 11544125602) (lf 1080963977670688822) (lf 11544125602) (lf 11544125602)) (node (lf 62127843385361) (lf 8043744292016778559552) (lf 62127843385361) (lf 62127843385361)) (node (lf 1958118) (lf 1130525566756962392) (lf 1958118) (lf 1958118))) (node (node (lf 99516071190661) (lf 123153356161035) (lf 99516071190661) (lf 99516071190661)) (node (lf 3691307031) (lf 8043600170231632674868) (lf 3691307031) (lf 3691307031)) (node (lf 53332287348821) (lf 1080976068808933452) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121032793) (lf 7969885227341442498568) (lf 8121032793) (lf 8121032793))) (node (node (lf 1269787) (lf 954846689523990552) (lf 1269787) (lf 1269787)) (node (lf 106115691323553) (lf 1080962874132480052) (lf 106115691323553) (lf 106115691323553)) (node (lf 6376087631) (lf 1130517864806744072) (lf 6376087631) (lf 6376087631)) (node (lf 3522845) (lf 7305604288900155785236) (lf 3522845) (lf 3522845))) (node (node (lf 11208532131) (lf 8486322014807327686684) (lf 11208532131) (lf 11208532131)) (node (lf 57730333810761) (lf 1080963973644107830) (lf 57730333810761) (lf 57730333810761)) (node (lf 127008828350631) (lf 1130531060557086752) (lf 127008828350631) (lf 127008828350631)) (node (lf 3375445) (lf 8191327237512327004198) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 548883) (lf 3408225) (lf 7969885260326791331908) (lf 548883)) (node (lf 12148121765) (lf 1008892084880998428) (lf 12148121765) (lf 12148121765)) (node (lf 44535388921925) (lf 963882476215304250) (lf 44535388921925) (lf 44535388921925)) (node (lf 1908967) (lf 1130507971483648042) (lf 1908967) (lf 1908967))) (node (node (lf 647185) (lf 100067101294603) (lf 647185) (lf 647185)) (node (lf 7449468971) (lf 1080969475228827712) (lf 7449468971) (lf 7449468971)) (node (lf 14430134467) (lf 963882476215304264) (lf 14430134467) (lf 14430134467)) (node (lf 1085498367919587536) (lf 7969660047360073564168) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10268893331) (lf 981879286968041496) (lf 10268893331) (lf 10268893331)) (node (lf 8120606745) (lf 8265006135112823734324) (lf 8120606745) (lf 8120606745)) (node (lf 103972048137830297584074776) (lf 1008923971389489238) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3219847) (lf 7231790286609372577804) (lf 3219847) (lf 3219847))) (node (node (lf 121506572230797) (lf 8855401009271242670104) (lf 121506572230797) (lf 121506572230797)) (node (lf 1613893) (lf 8486367065097252634678) (lf 1613893) (lf 1613893)) (node (lf 123710025179297) (lf 1130494775867523092) (lf 123710025179297) (lf 123710025179297)) (node (lf 3211569) (lf 8781388851895389683734) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2483134469) (lf 3211631) (lf 8781650087062056714310) (lf 2483134469)) (node (lf 88859811120685952352403462) (lf 8855446047466539712540) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 121510062301325) (lf 123153356161082) (lf 121510062301325) (lf 121510062301325)) (node (lf 7584194637) (lf 1130512370872401982) (lf 7584194637) (lf 7584194637))) (node (node (lf 1543675923) (lf 864791188308672523) (lf 1543675923) (lf 1543675923)) (node (lf 16174817457) (lf 1008922876307046484) (lf 16174817457) (lf 16174817457)) (node (lf 990910679573217476) (lf 1080981565829988424) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 2023603) (lf 7674566185375712411656) (lf 2023603) (lf 2023603))) (node (node (lf 2214797335) (lf 8855247886883911794712) (lf 2214797335) (lf 2214797335)) (node (lf 4362575931) (lf 918833287144243252) (lf 4362575931) (lf 4362575931)) (node (lf 1558297154224209946) (lf 1035951066711900256) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3326217) (lf 7231817308207136849932) (lf 3326217) (lf 3326217))) (node (node (lf 1826967) (lf 918828892453175324) (lf 1826967) (lf 1826967)) (node (lf 56630687883331) (lf 8265060179407863906358) (lf 56630687883331) (lf 56630687883331)) (node (lf 1859747) (lf 1130522263792844822) (lf 1859747) (lf 1859747)) (node (lf 3522875) (lf 7969714100451206758426) (lf 3522875) (lf 3522875)))) (node (node (node (lf 319495) (lf 3408249) (lf 319495) (lf 319495)) (node (lf 96768164659336) (lf 98967590092852) (lf 96768164659336) (lf 96768164659336)) (node (lf 6375989319) (lf 7896125303430559924288) (lf 6375989319) (lf 6375989319)) (node (lf 7449960551) (lf 1071965570817966150) (lf 7449960551) (lf 7449960551))) (node (node (lf 46732801187861) (lf 126450682888203) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094074917) (lf 123156846018656) (lf 4094074917) (lf 4094074917)) (node (lf 122609976631495) (lf 131949449314376) (lf 122609976631495) (lf 122609976631495)) (node (lf 974951) (lf 8781415865796572561416) (lf 974951) (lf 974951))) (node (node (lf 88520954929289) (lf 83569997725720) (lf 88520954929289) (lf 88520954929289)) (node (lf 12886466742) (lf 8265123228703135580212) (lf 12886466742) (lf 12886466742)) (node (lf 15101305037) (lf 1130484879457419272) (lf 15101305037) (lf 15101305037)) (node (lf 3277079) (lf 7674611223571009454092) (lf 3277079) (lf 3277079))) (node (node (lf 12953329817) (lf 8264952078723155656732) (lf 12953329817) (lf 12953329817)) (node (lf 48933703852103) (lf 8265123229802647207990) (lf 48933703852103) (lf 48933703852103)) (node (lf 61029942616103) (lf 1130534358689366042) (lf 61029942616103) (lf 61029942616103)) (node (lf 3408201) (lf 8781541981979301953572) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1155085) (lf 3383707) (lf 1155085) (lf 1155085)) (node (lf 97318390292645) (lf 112161729380410) (lf 97318390292645) (lf 97318390292645)) (node (lf 132506252353741) (lf 8855401031261475225664) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856913489) (lf 1130534363252768862) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 117108525670533) (lf 8053932043) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802505322663) (lf 8855256909476329340980) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332287348809) (lf 8855401042256591503444) (lf 53332287348809) (lf 53332287348809)) (node (lf 208914994790460) (lf 7969930263337716285448) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 10404369013426299748362) (lf 1035911484024619032) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 106115624206496) (lf 100060390441014) (lf 106115624206496) (lf 106115624206496)) (node (lf 15101321435) (lf 1130534357481406472) (lf 15101321435) (lf 15101321435)) (node (lf 3277089) (lf 7010483405318030360596) (lf 3277089) (lf 3277089))) (node (node (lf 11476983971) (lf 864776894657544220) (lf 11476983971) (lf 11476983971)) (node (lf 99135754527527676485877828) (lf 918839882200645690) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 135805189808295) (lf 1130500274499485732) (lf 135805189808295) (lf 135805189808295)) (node (lf 3490133) (lf 7969849220534656024624) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1335429) (lf 3539297) (lf 8560226106682844512324) (lf 1335429)) (node (lf 1482917) (lf 8265060165114212745244) (lf 1482917) (lf 1482917)) (node (lf 44535388872717) (lf 1035944469373550650) (lf 44535388872717) (lf 44535388872717)) (node (lf 59930564976683) (lf 1130522265135022122) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 9961593105863934033926) (lf 112161729380363) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 1450033) (lf 117659287601224) (lf 1450033) (lf 1450033)) (node (lf 8043744303020015894674) (lf 112158239719496) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1085497268139327664) (lf 7231799291609604079624) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 14429659287) (lf 94568201519128) (lf 14429659287) (lf 14429659287)) (node (lf 1405189058732671000) (lf 864790092555223092) (lf 1405189058732671000) (lf 1405189058732671000)) (node (lf 123709622493337) (lf 8855473100950141190230) (lf 123709622493337) (lf 123709622493337)) (node (lf 3293443) (lf 7969660049559096819724) (lf 3293443) (lf 3293443))) (node (node (lf 990879889489084564) (lf 1008889886529028120) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 11953868503918561476612) (lf 918834384642572342) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 123709622460577) (lf 1130534358286712852) (lf 123709622460577) (lf 123709622460577)) (node (lf 3391797) (lf 7453367393773962166294) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9463472261) (lf 3408241) (lf 8191327260602071187536) (lf 9463472261)) (node (lf 127005875298467) (lf 85769960898588) (lf 127005875298467) (lf 127005875298467)) (node (lf 8117504253868195217548) (lf 131948912394298) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941709) (lf 1130525565012131902) (lf 1941709) (lf 1941709))) (node (node (lf 10403094675) (lf 105557411708939) (lf 10403094675) (lf 10403094675)) (node (lf 3959857203) (lf 116559776251988) (lf 3959857203) (lf 3959857203)) (node (lf 990910679573102740) (lf 119853881704520) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 1859795) (lf 7305649318299359805448) (lf 1859795) (lf 1859795))) (node (node (lf 5972893719) (lf 819738699897421848) (lf 5972893719) (lf 5972893719)) (node (lf 4362575901) (lf 8043735278220454035508) (lf 4362575901) (lf 4362575901)) (node (lf 122610245001371) (lf 1080987063925211232) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260685) (lf 6125039685380314759180) (lf 3260685) (lf 3260685))) (node (node (lf 35736342732825) (lf 1008900885000749084) (lf 35736342732825) (lf 35736342732825)) (node (lf 98531217821735768226848774) (lf 918834387595395126) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15638225061) (lf 1130491477735243802) (lf 15638225061) (lf 15638225061)) (node (lf 3309887) (lf 7674701306558673305632) (lf 3309887) (lf 3309887)))) (node (node (node (lf 40133852274697) (lf 3506553) (lf 40133852274697) (lf 40133852274697)) (node (lf 127555161325704) (lf 864791195556511798) (lf 127555161325704) (lf 127555161325704)) (node (lf 53331750412361) (lf 8855355995265201438784) (lf 53331750412361) (lf 53331750412361)) (node (lf 7449927759) (lf 1130525565817438282) (lf 7449927759) (lf 7449927759))) (node (node (lf 99516071190675) (lf 1008923970718318603) (lf 99516071190675) (lf 99516071190675)) (node (lf 99517816152213) (lf 131952938975338) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804116066455) (lf 981896876067078220) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986798647) (lf 7969849198544423469064) (lf 7986798647) (lf 7986798647))) (node (node (lf 119307280490633) (lf 7822284261949826400280) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362592305) (lf 981883682867068980) (lf 4362592305) (lf 4362592305)) (node (lf 14832738461) (lf 1130493675550572552) (lf 14832738461) (lf 14832738461)) (node (lf 3195163) (lf 7674737324360576057356) (lf 3195163) (lf 3195163))) (node (node (lf 123705863938201) (lf 810733702887145500) (lf 123705863938201) (lf 123705863938201)) (node (lf 48933166964745) (lf 981884782378696758) (lf 48933166964745) (lf 48933166964745)) (node (lf 108203214782563847118798886) (lf 1130500274231050272) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260747) (lf 8781623046772594769956) (lf 3260747) (lf 3260747)))) (node (node (node (lf 95118293049477) (lf 3506559) (lf 95118293049477) (lf 95118293049477)) (node (lf 130304007577741) (lf 126455380754490) (lf 130304007577741) (lf 130304007577741)) (node (lf 16107962577) (lf 8855419045659984740416) (lf 16107962577) (lf 16107962577)) (node (lf 62129454063665) (lf 5682227753418909384712) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7822122132367603810436) (lf 6641530511643681980440) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1107989974220161174) (lf 954862082686664756) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 48934106505241) (lf 1008922871877861460) (lf 48934106505241) (lf 48934106505241)) (node (lf 16779149532) (lf 8191327221019652587528) (lf 16779149532) (lf 16779149532))) (node (node (lf 14698111123) (lf 7896125281440327368728) (lf 14698111123) (lf 14698111123)) (node (lf 5033730115) (lf 981884780365168694) (lf 5033730115) (lf 5033730115)) (node (lf 1843297) (lf 1130491476795719692) (lf 1843297) (lf 1843297)) (node (lf 3326245) (lf 7453367392674450538516) (lf 3326245) (lf 3326245))) (node (node (lf 15235113123) (lf 981870486714007580) (lf 15235113123) (lf 15235113123)) (node (lf 58829979623499) (lf 1008911876090232890) (lf 58829979623499) (lf 58829979623499)) (node (lf 9076843046387410583718) (lf 1130534359360454692) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3424599) (lf 7305793463174249873470) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 286725) (lf 3440987) (lf 7969930293024530235454) (lf 286725)) (node (lf 1315079680977813508) (lf 7822284264148849655836) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 120410282221763) (lf 117653516124218) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129454243913) (lf 1130512369261789222) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 112160656171140) (lf 83567715745803) (lf 112160656171140) (lf 112160656171140)) (node (lf 1062946280693858444) (lf 918839888643194944) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6107619411) (lf 1008911877701107776) (lf 6107619411) (lf 6107619411)) (node (lf 13577312604388730732592) (lf 7305541231908302716936) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1237015) (lf 702645112806801432) (lf 1237015) (lf 1237015)) (node (lf 3691421721) (lf 1080962874132086836) (lf 3691421721) (lf 3691421721)) (node (lf 66526426865737) (lf 1035944470581657684) (lf 66526426865737) (lf 66526426865737)) (node (lf 210014640652382) (lf 5682263784414951669772) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 15944730714125) (lf 8265096191712208519192) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235326147) (lf 100063611666486) (lf 15235326147) (lf 15235326147)) (node (lf 1585320401457315920) (lf 1130507969470382092) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3309863) (lf 8781587009179482718228) (lf 3309863) (lf 3309863)))) (node (node (node (lf 106663500726404) (lf 3309929) (lf 8191291226307494019142) (lf 106663500726404)) (node (lf 12148056197) (lf 8855401011470265925660) (lf 12148056197) (lf 12148056197)) (node (lf 12249124497688531337228) (lf 117655797940282) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 13355938164705535475754) (lf 1130512369932877872) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 2214731785) (lf 819754091852234763) (lf 2214731785) (lf 2214731785)) (node (lf 1369155862660497424) (lf 131952938975304) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 12544308436063486509076) (lf 116555346772040) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 974899) (lf 8781325793804024987656) (lf 974899) (lf 974899))) (node (node (lf 14429905047) (lf 7527082313574408159256) (lf 14429905047) (lf 14429905047)) (node (lf 34638576115739) (lf 1008905279020531764) (lf 34638576115739) (lf 34638576115739)) (node (lf 123159866671256) (lf 1008926171352268890) (lf 123159866671256) (lf 123159866671256)) (node (lf 3514795) (lf 6051207673089068548108) (lf 3514795) (lf 3514795))) (node (node (lf 1319063) (lf 83570937643032) (lf 1319063) (lf 1319063)) (node (lf 117111747289221) (lf 1035927976699035702) (lf 117111747289221) (lf 117111747289221)) (node (lf 1013430876934635680) (lf 1130496975025029142) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3227961) (lf 8560262110191096102934) (lf 3227961) (lf 3227961)))) (node (node (node (lf 11074117765) (lf 3359091) (lf 8560289168072744091736) (lf 11074117765)) (node (lf 11879637129) (lf 98967589814324) (lf 11879637129) (lf 11879637129)) (node (lf 5436465227) (lf 963875879145504832) (lf 5436465227) (lf 5436465227)) (node (lf 7584211051) (lf 1130514570298343492) (lf 7584211051) (lf 7584211051))) (node (node (lf 12013756563) (lf 954868679756480523) (lf 12013756563) (lf 12013756563)) (node (lf 12282388643) (lf 117659287879766) (lf 12282388643) (lf 12282388643)) (node (lf 52232641372183) (lf 1080987063388209224) (lf 52232641372183) (lf 52232641372183)) (node (lf 958549) (lf 6272640657369000624136) (lf 958549) (lf 958549))) (node (node (lf 2214797321) (lf 8264961083723387158552) (lf 2214797321) (lf 2214797321)) (node (lf 35738356211759) (lf 954862085102796852) (lf 35738356211759) (lf 35738356211759)) (node (lf 9224362949183415074970) (lf 137997837049864) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260687) (lf 7453205258689818394636) (lf 3260687) (lf 3260687))) (node (node (lf 53330676293649) (lf 6715425576528734748700) (lf 53330676293649) (lf 53330676293649)) (node (lf 126458200121538) (lf 954863183674900534) (lf 126458200121538) (lf 126458200121538)) (node (lf 129757943185604) (lf 1130507970409906202) (lf 129757943185604) (lf 129757943185604)) (node (lf 3342661) (lf 8560262115688654241824) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9740205143287027277830) (lf 3391869) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 10994736881380318601226) (lf 981884785868357686) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 62128917192781) (lf 954868681233039424) (lf 62128917192781) (lf 62128917192781)) (node (lf 16108085478) (lf 1130531063778312272) (lf 16108085478) (lf 16108085478))) (node (node (lf 86321931657349) (lf 119854821228555) (lf 86321931657349) (lf 86321931657349)) (node (lf 1499191) (lf 7527091336166825705524) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061472918) (lf 8855473095452583051340) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 135805122822326) (lf 7969876220142187741192) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 972861642219094152) (lf 8855301930079440338968) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 35738221944865) (lf 1035926877456089140) (lf 35738221944865) (lf 35738221944865)) (node (lf 6510338135) (lf 1130511267736879112) (lf 6510338135) (lf 6510338135)) (node (lf 3391773) (lf 6125012668180596998164) (lf 3391773) (lf 3391773))) (node (node (lf 2617548835) (lf 7822239228152575868956) (lf 2617548835) (lf 2617548835)) (node (lf 57730333745221) (lf 1035927976967716918) (lf 57730333745221) (lf 57730333745221)) (node (lf 128108608413863) (lf 1130517866417356832) (lf 128108608413863) (lf 128108608413863)) (node (lf 3178833) (lf 7674737338654227218470) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 286731) (lf 3318163) (lf 8781623061066245931070) (lf 286731)) (node (lf 1351843) (lf 864776897476165660) (lf 1351843) (lf 1351843)) (node (lf 119860459299010) (lf 131948912115770) (lf 119860459299010) (lf 119860459299010)) (node (lf 1621361843598311496) (lf 1130531060959739942) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 139275) (lf 85769960259595) (lf 139275) (lf 139275)) (node (lf 7449485359) (lf 1008911881190768704) (lf 7449485359) (lf 7449485359)) (node (lf 14295916739) (lf 1080969471202246720) (lf 14295916739) (lf 14295916739)) (node (lf 132507057856689) (lf 5534689829625983565832) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 84023517546404981246148614) (lf 94568201125912) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8120623129) (lf 7822284277342989189172) (lf 8120623129) (lf 8120623129)) (node (lf 53332287234073) (lf 981902373625217110) (lf 53332287234073) (lf 53332287234073)) (node (lf 3162371) (lf 6272559594774731063308) (lf 3162371) (lf 3162371))) (node (node (lf 10478020867438799962132) (lf 8043744270026546003992) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 14161633475) (lf 7896071254737473241142) (lf 14161633475) (lf 14161633475)) (node (lf 123710025212121) (lf 1130485979774369812) (lf 123710025212121) (lf 123710025212121)) (node (lf 3244331) (lf 7969714098252183502870) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2483101701) (lf 3441003) (lf 8560262136579375169606) (lf 2483101701)) (node (lf 10847144907794593103878) (lf 981870488727535644) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 112713566560397) (lf 1080983764853276730) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941613) (lf 1130531061630828592) (lf 1941613) (lf 1941613))) (node (node (lf 5436088337) (lf 98963160465419) (lf 5436088337) (lf 5436088337)) (node (lf 12953460909) (lf 112161729626188) (lf 12953460909) (lf 12953460909)) (node (lf 121510599237781) (lf 1008923970718318664) (lf 121510599237781) (lf 121510599237781)) (node (lf 2056439) (lf 7231844327605877866504) (lf 2056439) (lf 2056439))) (node (node (lf 13745439023113) (lf 8264952076524132401176) (lf 13745439023113) (lf 13745439023113)) (node (lf 11584834534455803985946) (lf 98964100153396) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 50033349713947) (lf 1080983764853407834) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227913) (lf 6051225687487578062860) (lf 3227913) (lf 3227913))) (node (node (lf 1564827) (lf 94568469446684) (lf 1564827) (lf 1564827)) (node (lf 1630279) (lf 7822338321638029361206) (lf 1630279) (lf 1630279)) (node (lf 6913024035) (lf 1130512368188047382) (lf 6913024035) (lf 6913024035)) (node (lf 3391803) (lf 7010483408616565243930) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221798021) (lf 3506547) (lf 13221798021) (lf 13221798021)) (node (lf 15637815461) (lf 981883686356729908) (lf 15637815461) (lf 15637815461)) (node (lf 5302214727) (lf 1080969471201968192) (lf 5302214727) (lf 5302214727)) (node (lf 62129856897103) (lf 1130517868967493702) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 29139004497941) (lf 105561169854475) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094074931) (lf 1035951071141085280) (lf 4094074931) (lf 4094074931)) (node (lf 122610110881991) (lf 126451891093576) (lf 122610110881991) (lf 122610110881991)) (node (lf 8121147495) (lf 7674593206973476683784) (lf 8121147495) (lf 8121147495))) (node (node (lf 88520954929301) (lf 819738703118647320) (lf 88520954929301) (lf 88520954929301)) (node (lf 4228341807) (lf 963869283418030132) (lf 4228341807) (lf 4228341807)) (node (lf 14832853197) (lf 138000521404464) (lf 14832853197) (lf 14832853197)) (node (lf 3162391) (lf 6272631652368769122316) (lf 3162391) (lf 3162391))) (node (node (lf 10805813401) (lf 7527082315773431414812) (lf 10805813401) (lf 10805813401)) (node (lf 48933166964805) (lf 8265105215404137693238) (lf 48933166964805) (lf 48933166964805)) (node (lf 129757942939812) (lf 1130517866014703642) (lf 129757942939812) (lf 129757942939812)) (node (lf 3260743) (lf 7674701308757696561188) (lf 3260743) (lf 3260743)))) (node (node (node (lf 221195) (lf 3506557) (lf 221195) (lf 221195)) (node (lf 1409195) (lf 100067101835318) (lf 1409195) (lf 1409195)) (node (lf 101553310987325458780586000) (lf 8265105220901695832128) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1974385) (lf 1130534362850115672) (lf 1974385) (lf 1974385))) (node (node (lf 117108257235077) (lf 126450951569419) (lf 117108257235077) (lf 117108257235077)) (node (lf 34638307581975) (lf 8264961099116549947444) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106603593) (lf 8043744303011894837332) (lf 48934106603593) (lf 48934106603593)) (node (lf 13872496543863466164312) (lf 8191246156226359771144) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 50031738724379) (lf 963853888912949272) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115624206496) (lf 98964100431924) (lf 106115624206496) (lf 106115624206496)) (node (lf 6376054863) (lf 1130522262853320712) (lf 6376054863) (lf 6376054863)) (node (lf 3178785) (lf 7969687075554907602964) (lf 3178785) (lf 3178785))) (node (node (lf 11476967587) (lf 819740901202378780) (lf 11476967587) (lf 11476967587)) (node (lf 48933703852041) (lf 100063612059702) (lf 48933703852041) (lf 48933703852041)) (node (lf 135805726941383) (lf 1130534359092019232) (lf 135805726941383) (lf 135805726941383)) (node (lf 3391829) (lf 8560262118987189125158) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 548899) (lf 3440993) (lf 8560181070686570725444) (lf 548899)) (node (lf 11611185285) (lf 1035913683047874588) (lf 11611185285) (lf 11611185285)) (node (lf 44535388921869) (lf 981896874993221690) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175145191) (lf 1130512369530224682) (lf 16175145191) (lf 16175145191))) (node (node (lf 385035) (lf 11543199751) (lf 385035) (lf 385035)) (node (lf 4228243495) (lf 105564659974208) (lf 4228243495) (lf 4228243495)) (node (lf 14430134419) (lf 981896874993221704) (lf 14430134419) (lf 14430134419)) (node (lf 1085498367919587504) (lf 5903633718300100444168) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 100615582834835) (lf 1008900884732313624) (lf 100615582834835) (lf 100615582834835)) (node (lf 8120705049) (lf 8486367063997741006900) (lf 8120705049) (lf 8120705049)) (node (lf 123709622509781) (lf 8855446079352376918102) (lf 123709622509781) (lf 123709622509781)) (node (lf 3227907) (lf 7305577262904345001996) (lf 3227907) (lf 3227907))) (node (node (lf 88521223348365) (lf 963853891194765336) (lf 88521223348365) (lf 88521223348365)) (node (lf 46734412161093) (lf 864791191127326774) (lf 46734412161093) (lf 46734412161093)) (node (lf 123710025113761) (lf 1130496974890811412) (lf 123710025113761) (lf 123710025113761)) (node (lf 3244337) (lf 7674701301061115166742) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630618117) (lf 3285391) (lf 7969930299621600002122) (lf 4630618117)) (node (lf 12282290339) (lf 1008892086491807772) (lf 12282290339) (lf 12282290339)) (node (lf 130306155323533) (lf 126450951569466) (lf 130306155323533) (lf 130306155323533)) (node (lf 1974509) (lf 1130514569895690302) (lf 1974509) (lf 1974509))) (node (node (lf 1812111379) (lf 1035927976698888203) (lf 1812111379) (lf 1812111379)) (node (lf 131954281685164) (lf 1035944474071318612) (lf 131954281685164) (lf 131954281685164)) (node (lf 990910679573217428) (lf 117655797940296) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 2056419) (lf 7969714090555602108424) (lf 2056419) (lf 2056419))) (node (node (lf 48930482233367) (lf 810731503863889944) (lf 48930482233367) (lf 48930482233367)) (node (lf 4094124085) (lf 8855355988668131672116) (lf 4094124085) (lf 4094124085)) (node (lf 1558295504352788506) (lf 8855473106447699329120) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3178765) (lf 7305604284502109274124) (lf 3178765) (lf 3178765))) (node (node (lf 1827007) (lf 954857689472204828) (lf 1827007) (lf 1827007)) (node (lf 56630687948871) (lf 8486421108292781178934) (lf 56630687948871) (lf 56630687948871)) (node (lf 15504007363) (lf 1130525562327777302) (lf 15504007363) (lf 15504007363)) (node (lf 3162431) (lf 7969876230037792391194) (lf 3162431) (lf 3162431)))) (node (node (node (lf 581639) (lf 3424633) (lf 581639) (lf 581639)) (node (lf 127555161342116) (lf 1080962878159061044) (lf 127555161342116) (lf 127555161342116)) (node (lf 7449731143) (lf 8043699256020504772672) (lf 7449731143) (lf 7449731143)) (node (lf 61030076833871) (lf 1130534361642156102) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 46732801122309) (lf 1035940071326973963) (lf 46732801122309) (lf 46732801122309)) (node (lf 4094074901) (lf 126455380787302) (lf 4094074901) (lf 4094074901)) (node (lf 118211661586583) (lf 8855401037858544992332) (lf 118211661586583) (lf 118211661586583)) (node (lf 974935) (lf 7231979435594699227144) (lf 974935) (lf 974935))) (node (node (lf 119307280507017) (lf 83570937249816) (lf 119307280507017) (lf 119307280507017)) (node (lf 1581121) (lf 8486484157588052852788) (lf 1581121) (lf 1581121)) (node (lf 15101304989) (lf 1130485978969063432) (lf 15101304989) (lf 15101304989)) (node (lf 3293463) (lf 7674701295563557027852) (lf 3293463) (lf 3293463))) (node (node (lf 15100813465) (lf 8486313007608072929308) (lf 15100813465) (lf 15100813465)) (node (lf 57729796874311) (lf 8486484158687564480566) (lf 57729796874311) (lf 57729796874311)) (node (lf 57731273252903) (lf 1130493677161185312) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457353) (lf 7969930278730879074340) (lf 3457353) (lf 3457353)))) (node (node (node (lf 9887580933094851559428) (lf 3408255) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 97318390292621) (lf 116559775957050) (lf 97318390292621) (lf 97318390292621)) (node (lf 131956429430988) (lf 963875881427320896) (lf 131956429430988) (lf 131956429430988)) (node (lf 62129856913457) (lf 1130534363923857512) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 117110136348821) (lf 131949449314311) (lf 117110136348821) (lf 117110136348821)) (node (lf 135801968320663) (lf 819754096281436212) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526963769431) (lf 963886876543598676) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056429) (lf 8191291192222633558024) (lf 2056429) (lf 2056429))) (node (node (lf 10537361555) (lf 83569997840408) (lf 10537361555) (lf 10537361555)) (node (lf 12953452704) (lf 918834384642457654) (lf 12953452704) (lf 12953452704)) (node (lf 15101321431) (lf 1130484879725854732) (lf 15101321431) (lf 15101321431)) (node (lf 3195173) (lf 7231844334202947633172) (lf 3195173) (lf 3195173))) (node (node (lf 12013854883) (lf 85766739279900) (lf 12013854883) (lf 12013854883)) (node (lf 99135754527523827993837576) (lf 954868679756480570) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 9076870068535266394310) (lf 1130507971080994852) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3539285) (lf 8781541988576371720240) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1597573) (lf 3359079) (lf 8191327254005001420868) (lf 1597573)) (node (lf 1351813) (lf 918820093944234012) (lf 1351813) (lf 1351813)) (node (lf 12249124497688531386436) (lf 1080980466318344250) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 61030076801099) (lf 1130525563669954602) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1140957193) (lf 126455380754443) (lf 1140957193) (lf 1140957193)) (node (lf 62126769446959) (lf 119858310889544) (lf 62126769446959) (lf 62126769446959)) (node (lf 1744981) (lf 963886874261880904) (lf 1744981) (lf 1744981)) (node (lf 974965) (lf 7305586267904576503816) (lf 974965) (lf 974965))) (node (node (lf 118209782161559) (lf 6715425574329711493144) (lf 118209782161559) (lf 118209782161559)) (node (lf 1405189058732654616) (lf 918833285130944564) (lf 1405189058732654616) (lf 1405189058732654616)) (node (lf 123159866687700) (lf 1035945570093285462) (lf 123159866687700) (lf 123159866687700)) (node (lf 3318163) (lf 8191020978444014092300) (lf 3318163) (lf 3318163))) (node (node (lf 990879889489084556) (lf 8855446045267516456984) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 117111747289283) (lf 954863182198407222) (lf 117111747289283) (lf 117111747289283)) (node (lf 1013431976714764496) (lf 1130488178931875862) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3424565) (lf 7674728322658879438870) (lf 3424565) (lf 3424565)))) (node (node (node (lf 10000343173) (lf 3441009) (lf 8560262142076933308496) (lf 10000343173)) (node (lf 126456052375714) (lf 1080949680529866780) (lf 126456052375714) (lf 126456052375714)) (node (lf 8707800064226900869260) (lf 8053932090) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941677) (lf 1130531062570352702) (lf 1941677) (lf 1941677))) (node (node (lf 12013707411) (lf 126450682773515) (lf 12013707411) (lf 12013707411)) (node (lf 3959873587) (lf 1008923975818674262) (lf 3959873587) (lf 3959873587)) (node (lf 1761367) (lf 1080983764853276744) (lf 1761367) (lf 1761367)) (node (lf 1859763) (lf 7453223270889304653832) (lf 1859763) (lf 1859763))) (node (node (lf 18143619751945) (lf 7527091320773662916632) (lf 18143619751945) (lf 18143619751945)) (node (lf 4094074909) (lf 8265096207105371308084) (lf 4094074909) (lf 4094074909)) (node (lf 120410684874907) (lf 1080990361923174502) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293453) (lf 6493974566855176880140) (lf 3293453) (lf 3293453))) (node (node (lf 53328528777241) (lf 1035922482765021212) (lf 53328528777241) (lf 53328528777241)) (node (lf 98531217821735768159698950) (lf 7896161326730020814902) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15235326117) (lf 1130493676758532122) (lf 15235326117) (lf 15235326117)) (node (lf 3350935) (lf 7969849211738563002400) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9739988966106397196292) (lf 3539321) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1400875) (lf 100067101442102) (lf 1400875) (lf 1400875)) (node (lf 62127843434569) (lf 918839885153534016) (lf 62127843434569) (lf 62127843434569)) (node (lf 7449927727) (lf 1130531063375659082) (lf 7449927727) (lf 7449927727))) (node (node (lf 117108257235091) (lf 1035945568885194759) (lf 117108257235091) (lf 117108257235091)) (node (lf 12148162724) (lf 11543707754) (lf 12148162724) (lf 12148162724)) (node (lf 9076798002144061571270) (lf 8855419052257054507084) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986667575) (lf 8781505937789120135176) (lf 7986667575) (lf 7986667575))) (node (node (lf 119307817394313) (lf 7896071238244798824472) (lf 119307817394313) (lf 119307817394313)) (node (lf 4362592289) (lf 8486511179185817124916) (lf 4362592289) (lf 4362592289)) (node (lf 8265136760400524181660) (lf 1130494775062216712) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3244315) (lf 8191327223218675843084) (lf 3244315) (lf 3244315))) (node (node (lf 123708011454621) (lf 819740897981153308) (lf 123708011454621) (lf 123708011454621)) (node (lf 57729259986953) (lf 8486511180285328752694) (lf 57729259986953) (lf 57729259986953)) (node (lf 108203214782563847118569510) (lf 1130507970812559392) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3375437) (lf 8781695104366632828964) (lf 3375437) (lf 3375437)))) (node (node (node (lf 112710479093893) (lf 3539327) (lf 112710479093893) (lf 112710479093893)) (node (lf 792728653582860428) (lf 11543593018) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1728595) (lf 981890279936835648) (lf 1728595) (lf 1728595)) (node (lf 13577312605488510992464) (lf 5903588682303826657288) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7822230220957885309074) (lf 6715317487938654404632) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1107986125593821334) (lf 981883680853540916) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 66526426882073) (lf 8855446078252865290324) (lf 66526426882073) (lf 66526426882073)) (node (lf 7986864223) (lf 8560262102494514708488) (lf 7986864223) (lf 7986864223))) (node (node (lf 119857237680274) (lf 8265060162915189489688) (lf 119857237680274) (lf 119857237680274)) (node (lf 5033746499) (lf 1008906378532044854) (lf 5033746499) (lf 5033746499)) (node (lf 53332690018385) (lf 1130493675819008012) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162407) (lf 7674728321559367811092) (lf 3162407) (lf 3162407))) (node (node (lf 8338730055520019054755) (lf 85769020981276) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829979639883) (lf 1035933474257109050) (lf 58829979639883) (lf 58829979639883)) (node (lf 9076870068535266164902) (lf 1130496976098770982) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490135) (lf 7674728344649111994430) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 548869) (lf 3473755) (lf 8781587032269226901566) (lf 548869)) (node (lf 160532187619332) (lf 8043645193033766928412) (lf 160532187619332) (lf 160532187619332)) (node (lf 119860459299010) (lf 119852807815226) (lf 119860459299010) (lf 119860459299010)) (node (lf 66527500755017) (lf 1130514568285077542) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 112161729912964) (lf 1035911484024225803) (lf 112161729912964) (lf 112161729912964)) (node (lf 3288719403) (lf 954868685662224448) (lf 3288719403) (lf 3288719403)) (node (lf 5839151123) (lf 1035933474525855808) (lf 5839151123) (lf 5839151123)) (node (lf 132507192074449) (lf 7453115184498247565320) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10256632912558071889926) (lf 810742501127651352) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 8120623157) (lf 98964100038708) (lf 8120623157) (lf 8120623157)) (node (lf 48933972287513) (lf 1080980466318524500) (lf 48933972287513) (lf 48933972287513)) (node (lf 210014640652350) (lf 5903624713299868942348) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 18143888187405) (lf 954846691000483864) (lf 18143888187405) (lf 18143888187405)) (node (lf 13624729795) (lf 864791188845625398) (lf 13624729795) (lf 13624729795)) (node (lf 1585320401457315872) (lf 1130512367516958732) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3326247) (lf 8781623037976501747732) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1089541) (lf 3342697) (lf 8560226107782356140102) (lf 1089541)) (node (lf 1368103) (lf 963856090218020892) (lf 1368103) (lf 1368103)) (node (lf 114912724082885) (lf 1008926169741606970) (lf 114912724082885) (lf 114912724082885)) (node (lf 13355938164705535279146) (lf 1130514568956166192) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 3288473609) (lf 864790088797028363) (lf 3288473609) (lf 3288473609)) (node (lf 11216124835161333678096) (lf 11543707720) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 119311307530389) (lf 1080980466318344264) (lf 119311307530389) (lf 119311307530389)) (node (lf 811091) (lf 5903651732698609958920) (lf 811091) (lf 811091))) (node (node (lf 963870386017198226) (lf 7822230218754297856024) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 34638576050203) (lf 1035926877187407924) (lf 34638576050203) (lf 34638576050203)) (node (lf 1794139) (lf 1035947768177016922) (lf 1794139) (lf 1794139)) (node (lf 3383707) (lf 7231799293808627335180) (lf 3383707) (lf 3383707))) (node (node (lf 1564833) (lf 1080947481506611224) (lf 1564833) (lf 1564833)) (node (lf 13758931077) (lf 100062672257078) (lf 13758931077) (lf 13758931077)) (node (lf 1859683) (lf 1130500273559961622) (lf 1859683) (lf 1859683)) (node (lf 3277113) (lf 8781623039076013375510) (lf 3277113) (lf 3277113)))) (node (node (node (lf 13221601413) (lf 3391859) (lf 8781650096957661364312) (lf 13221601413)) (node (lf 15637815463) (lf 918833291573428276) (lf 15637815463) (lf 15637815463)) (node (lf 5436465223) (lf 1008911876090298432) (lf 5436465223) (lf 5436465223)) (node (lf 62129856929871) (lf 1130525565414785092) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 7748434236364146507923) (lf 1035933474257109003) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388627) (lf 119858311020634) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215151174) (lf 123153356161096) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 958517) (lf 7231871349203642138632) (lf 958517) (lf 958517))) (node (node (lf 48930482233353) (lf 8486322012608304431128) (lf 48930482233353) (lf 48930482233353)) (node (lf 4362592311) (lf 8043744285419708792884) (lf 4362592311) (lf 4362592311)) (node (lf 9224371956382669815962) (lf 137999045009434) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293455) (lf 7674566187574735667212) (lf 3293455) (lf 3293455))) (node (node (lf 10625612834976674545680) (lf 810733698726395932) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 15436792007) (lf 8855392018564662329398) (lf 15436792007) (lf 15436792007)) (node (lf 129757943185572) (lf 1130511268944838682) (lf 129757943185572) (lf 129757943185572)) (node (lf 3162439) (lf 8781623044573571514400) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10268778629) (lf 3416479) (lf 10268778629) (lf 10268778629)) (node (lf 90068884532267569981440010) (lf 1035927981396901942) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 62128917192777) (lf 8855392024062220468288) (lf 62128917192777) (lf 62128917192777)) (node (lf 1966319) (lf 1071971068376105040) (lf 1966319) (lf 1966319))) (node (node (lf 99516339658901) (lf 1035951066443415559) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228309031) (lf 7822239241346715402292) (lf 4228309031) (lf 4228309031)) (node (lf 9076798001593970114710) (lf 1035940072535146572) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147497) (lf 8560172030501967134728) (lf 8121147497) (lf 8121147497))) (node (node (lf 972865490711134344) (lf 864774699392434200) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4362477601) (lf 8855473082258443518004) (lf 4362477601) (lf 4362477601)) (node (lf 6510338127) (lf 1130512367248523272) (lf 6510338127) (lf 6510338127)) (node (lf 3440925) (lf 7010456383720266088468) (lf 3440925) (lf 3440925))) (node (node (lf 2885984291) (lf 8043600157037493141532) (lf 2885984291) (lf 2885984291)) (node (lf 48933166948361) (lf 8855473083357955145782) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407143526599) (lf 1130522264463933472) (lf 131407143526599) (lf 131407143526599)) (node (lf 3211601) (lf 8560226090190170095654) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 548875) (lf 3342687) (lf 7453376426261984362564) (lf 548875)) (node (lf 11611185315) (lf 8855301932278463594524) (lf 11611185315) (lf 11611185315)) (node (lf 14631395522) (lf 8053653562) (lf 14631395522) (lf 14631395522)) (node (lf 13282196226605860044872) (lf 1130534359494672422) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 139271) (lf 98967589650439) (lf 139271) (lf 139271)) (node (lf 3154468903) (lf 1035933478955040832) (lf 3154468903) (lf 3154468903)) (node (lf 14295916691) (lf 105561170198592) (lf 14295916691) (lf 14295916691)) (node (lf 132507057660081) (lf 5682263782215928414216) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10256777044238889312262) (lf 954857689203769368) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 4362510361) (lf 7896071253637961613364) (lf 4362510361) (lf 4362510361)) (node (lf 66526963769369) (lf 8855419057754612645974) (lf 66526963769369) (lf 66526963769369)) (node (lf 3187075) (lf 6493920523659648335884) (lf 3187075) (lf 3187075))) (node (node (lf 10478020865789331144716) (lf 8265105198911463276568) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 15235375299) (lf 8043645207327418089526) (lf 15235375299) (lf 15235375299)) (node (lf 123710025212113) (lf 1130491477332590612) (lf 123710025212113) (lf 123710025212113)) (node (lf 3309867) (lf 6272631657866327261206) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630585349) (lf 3457387) (lf 8781623065464292442182) (lf 4630585349)) (node (lf 10847144912192639614982) (lf 8486511165991677591580) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 130306155323589) (lf 119854821228602) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584194667) (lf 1130534360165761072) (lf 7584194667) (lf 7584194667))) (node (node (lf 5436219409) (lf 98964099989515) (lf 5436219409) (lf 5436219409)) (node (lf 16174686381) (lf 1080976072298594380) (lf 16174686381) (lf 16174686381)) (node (lf 119311307415701) (lf 1035945568885194824) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023651) (lf 7305631303900850290696) (lf 2023651) (lf 2023651))) (node (node (lf 1677910037) (lf 8486313005409049673752) (lf 1677910037) (lf 1677910037)) (node (lf 11584825526706189451290) (lf 8265060178308352278580) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1558297154224275530) (lf 119854821359706) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3260681) (lf 6125012663782550487052) (lf 3260681) (lf 3260681))) (node (node (lf 1826971) (lf 864785696924631068) (lf 1826971) (lf 1826971)) (node (lf 56629748359235) (lf 7896125297933001785398) (lf 56629748359235) (lf 56629748359235)) (node (lf 1892579) (lf 1130514567211335702) (lf 1892579) (lf 1892579)) (node (lf 3473723) (lf 7231844337501482516506) (lf 3473723) (lf 3473723)))) (node (node (node (lf 73735) (lf 3252619) (lf 73735) (lf 73735)) (node (lf 15637717129) (lf 1008905284121002036) (lf 15637717129) (lf 15637717129)) (node (lf 6375989323) (lf 105561169920064) (lf 6375989323) (lf 6375989323)) (node (lf 62129856897071) (lf 1130525565549002822) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 46731190542357) (lf 117653516124167) (lf 46731190542357) (lf 46731190542357)) (node (lf 3557187621) (lf 123156845903968) (lf 3557187621) (lf 3557187621)) (node (lf 122610110881943) (lf 131948912394312) (lf 122610110881943) (lf 122610110881943)) (node (lf 8121147479) (lf 8781397851398063046664) (lf 8121147479) (lf 8121147479))) (node (node (lf 84122774184073) (lf 864774695634288664) (lf 84122774184073) (lf 84122774184073)) (node (lf 11732417495893935570990) (lf 8855401024664405458996) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 14832853149) (lf 138003608412254) (lf 14832853149) (lf 14832853149)) (node (lf 3211543) (lf 7231889365801174908940) (lf 3211543) (lf 3211543))) (node (node (lf 12953329821) (lf 7822230220953321111580) (lf 12953329821) (lf 12953329821)) (node (lf 57729259987013) (lf 8486466144289054965814) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892455) (lf 1130525562596212762) (lf 1892455) (lf 1892455)) (node (lf 3293511) (lf 8781505953182282924068) (lf 3293511) (lf 3293511)))) (node (node (node (lf 352267) (lf 3539325) (lf 352267) (lf 352267)) (node (lf 11544125602) (lf 105564659515450) (lf 11544125602) (lf 11544125602)) (node (lf 101553901283135817486237712) (lf 8486466149786613104704) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129856946281) (lf 1130531064717836382) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 117110136316053) (lf 1080990361923141643) (lf 117110136316053) (lf 117110136316053)) (node (lf 100617327796375) (lf 8486322028001467220020) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426882133) (lf 8265105231896812109908) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056411) (lf 8560181037701221892104) (lf 2056411) (lf 2056411))) (node (node (lf 10404224881745549475850) (lf 981868287690866712) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 12953567408) (lf 1080962874669400116) (lf 12953567408) (lf 12953567408)) (node (lf 12913153249393756520526) (lf 1130525561388253192) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3211553) (lf 6125039689778361270292) (lf 3211553) (lf 3211553))) (node (node (lf 12013838499) (lf 8855256896282189807644) (lf 12013838499) (lf 12013838499)) (node (lf 57729796874249) (lf 1080963974181027894) (lf 57729796874249) (lf 57729796874249)) (node (lf 135805726941351) (lf 1130494776941264932) (lf 135805726941351) (lf 135805726941351)) (node (lf 3424597) (lf 8191327239711350259754) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490145) (lf 7969903274725300846660) (lf 77978150488493595035746308)) (node (lf 1417381) (lf 1080949679992668188) (lf 1417381) (lf 1417381)) (node (lf 42336231399437) (lf 1008918473160097850) (lf 42336231399437) (lf 42336231399437)) (node (lf 1974505) (lf 1130514568553513002) (lf 1974505) (lf 1974505))) (node (node (lf 647179) (lf 105564659515399) (lf 647179) (lf 647179)) (node (lf 7449468967) (lf 112161729380424) (lf 7449468967) (lf 7449468967)) (node (lf 14698569923) (lf 1035940071326974024) (lf 14698569923) (lf 14698569923)) (node (lf 8892402629997261095088) (lf 6272568599774962565128) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 118207768879251) (lf 94568201404440) (lf 118207768879251) (lf 118207768879251)) (node (lf 1405158271735988248) (lf 864790091615698996) (lf 1405158271735988248) (lf 1405158271735988248)) (node (lf 119311441764505) (lf 1008923972329013334) (lf 119311441764505) (lf 119311441764505)) (node (lf 3252619) (lf 7453151215494289850380) (lf 3252619) (lf 3252619))) (node (node (lf 121506840682645) (lf 8265123213309972791320) (lf 121506840682645) (lf 121506840682645)) (node (lf 46734143692805) (lf 8855301946572114755638) (lf 46734143692805) (lf 46734143692805)) (node (lf 123709890961617) (lf 1130500273425743892) (lf 123709890961617) (lf 123709890961617)) (node (lf 3260721) (lf 8781505945485701529622) (lf 3260721) (lf 3260721)))) (node (node (node (lf 2483200005) (lf 3342703) (lf 8191327257303536304202) (lf 2483200005)) (node (lf 15503515811) (lf 1035913684256079900) (lf 15503515811) (lf 15503515811)) (node (lf 121509793800333) (lf 1080990361923141690) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175177933) (lf 1130517868430622782) (lf 16175177933) (lf 16175177933))) (node (node (lf 1812127763) (lf 100063611633671) (lf 1812127763) (lf 1812127763)) (node (lf 1466419) (lf 116559776137300) (lf 1466419) (lf 1466419)) (node (lf 972894631594852500) (lf 1008926169741606984) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2056403) (lf 6272631650169745866760) (lf 2056403) (lf 2056403))) (node (node (lf 1677910025) (lf 819738698957897752) (lf 1677910025) (lf 1677910025)) (node (lf 4094124061) (lf 918833288083767348) (lf 4094124061) (lf 4094124061)) (node (lf 12765570287405265141786) (lf 1035951067651424352) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3195149) (lf 7969687071156861091852) (lf 3195149) (lf 3195149))) (node (node (lf 999903581619568790) (lf 963864888726962204) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 98530627489893313900199942) (lf 918834386655871030) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15504007331) (lf 1130531059885998102) (lf 15504007331) (lf 15504007331)) (node (lf 3244351) (lf 8191327230915257237530) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1122313) (lf 3449251) (lf 1122313) (lf 1122313)) (node (lf 127554490237064) (lf 98967590207540) (lf 127554490237064) (lf 127554490237064)) (node (lf 7449862223) (lf 8486421113790339317824) (lf 7449862223) (lf 7449862223)) (node (lf 61030076833839) (lf 1130517869235929162) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 83417800140907063963435012) (lf 1035944469373550603) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3557072917) (lf 1080990365949755494) (lf 3557072917) (lf 3557072917)) (node (lf 135804653068487) (lf 963882478497087564) (lf 135804653068487) (lf 135804653068487)) (node (lf 974903) (lf 7305766411889671651336) (lf 974903) (lf 974903))) (node (node (lf 88520954912905) (lf 864774696171208728) (lf 88520954912905) (lf 88520954912905)) (node (lf 4362592317) (lf 981883681927544884) (lf 4362592317) (lf 4362592317)) (node (lf 14832804045) (lf 1130488177992351752) (lf 14832804045) (lf 14832804045)) (node (lf 3326231) (lf 7674728317161321299980) (lf 3326231) (lf 3326231))) (node (node (lf 15101075617) (lf 810733701947621404) (lf 15101075617) (lf 15101075617)) (node (lf 44535120453641) (lf 981884781439172662) (lf 44535120453641) (lf 44535120453641)) (node (lf 61029808136231) (lf 1130494776672829472) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490121) (lf 8191291207615796346916) (lf 3490121) (lf 3490121)))) (node (node (node (lf 81000833945388945089052676) (lf 3441023) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 95119232770189) (lf 119858310889530) (lf 95119232770189) (lf 95119232770189)) (node (lf 15034097868) (lf 8486484164185122619456) (lf 15034097868) (lf 15034097868)) (node (lf 62129856716849) (lf 5460866824533992112136) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 117110136283269) (lf 131949449314315) (lf 117110136283269) (lf 117110136283269)) (node (lf 855784546461073558) (lf 864790088797077556) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 53332287348761) (lf 8265123246295321624660) (lf 53332287348761) (lf 53332287348761)) (node (lf 2056413) (lf 8560226073697495678984) (lf 2056413) (lf 2056413))) (node (node (lf 14698127515) (lf 1080947480969412632) (lf 14698127515) (lf 14698127515)) (node (lf 1597507) (lf 954863182198292534) (lf 1597507) (lf 1597507)) (node (lf 14967070935) (lf 1130485979237498892) (lf 14967070935) (lf 14967070935)) (node (lf 3260709) (lf 7305631310497920057364) (lf 3260709) (lf 3260709))) (node (node (lf 15235080355) (lf 918820090991296540) (lf 15235080355) (lf 15235080355)) (node (lf 99135754527527676485861384) (lf 963875879145439290) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 9076870068535266394278) (lf 1130525563267301412) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3359063) (lf 8191327243009885143088) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1335443) (lf 3424615) (lf 8560262135479863541828) (lf 1335443)) (node (lf 99517413499013) (lf 8265096193911231774748) (lf 99517413499013) (lf 99517413499013)) (node (lf 12248998395249496195084) (lf 116556286296122) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 61030076604459) (lf 1130531061228175402) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 2214731789) (lf 11543592971) (lf 2214731789) (lf 2214731789)) (node (lf 62126769446929) (lf 123156845822024) (lf 62126769446929) (lf 62126769446929)) (node (lf 12544308436063486623812) (lf 981901273039798344) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 958563) (lf 7453160220494521352200) (lf 958563) (lf 958563))) (node (node (lf 12282159251) (lf 810731499703140376) (lf 12282159251) (lf 12282159251)) (node (lf 34638710399019) (lf 954862082686779444) (lf 34638710399019) (lf 34638710399019)) (node (lf 1008925627905638552) (lf 117655798104150) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3350935) (lf 8559955859918876213260) (lf 3350935) (lf 3350935))) (node (node (lf 990878240020267148) (lf 1008889887468552216) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 13758931139) (lf 963870381587365942) (lf 13758931139) (lf 13758931139)) (node (lf 1013431976714764448) (lf 1130491477466808342) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3522869) (lf 7674737329858134196246) (lf 3522869) (lf 3522869)))) (node (node (node (lf 11074084997) (lf 3457393) (lf 8781623070961850581072) (lf 11074084997)) (node (lf 11879637157) (lf 819754099771097140) (lf 11879637157) (lf 11879637157)) (node (lf 8707854109071898132620) (lf 131949449314362) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906480301) (lf 1071961172771455038) (lf 15906480301) (lf 15906480301))) (node (node (lf 14161191059) (lf 7114014727) (lf 14161191059) (lf 14161191059)) (node (lf 12282405043) (lf 1035945573582946390) (lf 12282405043) (lf 12282405043)) (node (lf 52232775721031) (lf 119854821228616) (lf 52232775721031) (lf 52232775721031)) (node (lf 1728691) (lf 7674584199774221926408) (lf 1728691) (lf 1728691))) (node (node (lf 2214797333) (lf 7822239225953552613400) (lf 2214797333) (lf 2214797333)) (node (lf 1564735) (lf 8486457135990288580660) (lf 1564735) (lf 1564735)) (node (lf 9224371956933029675210) (lf 126451891126374) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3162383) (lf 7010483400919983849484) (lf 3162383) (lf 3162383))) (node (node (lf 53330676293661) (lf 94568469839900) (lf 53330676293661) (lf 53330676293661)) (node (lf 127008023044291) (lf 8043735279319965663286) (lf 127008023044291) (lf 127008023044291)) (node (lf 15906709701) (lf 1130494776270176282) (lf 15906709701) (lf 15906709701)) (node (lf 3522881) (lf 8781505950983259668512) (lf 3522881) (lf 3522881)))) (node (node (node (lf 79791760533807327459983364) (lf 3187075) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 58827831894059) (lf 918834391085056054) (lf 58827831894059) (lf 58827831894059)) (node (lf 62128917192783) (lf 7896161332227578953792) (lf 62128917192783) (lf 62128917192783)) (node (lf 110620845065368920025317422) (lf 1130534361910591562) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 99516339626131) (lf 1035945568885194763) (lf 99516339626131) (lf 99516339626131)) (node (lf 12148162708) (lf 131952939040880) (lf 12148162708) (lf 12148162708)) (node (lf 8191327264458147414166) (lf 981896877006602316) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577781975) (lf 7305793433487435923464) (lf 16577781975) (lf 16577781975))) (node (node (lf 720660063086346376) (lf 8265006119719660945432) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 35738356162593) (lf 1008905279691817012) (lf 35738356162593) (lf 35738356162593)) (node (lf 1826911) (lf 1130496974085505032) (lf 1826911) (lf 1826911)) (node (lf 3277083) (lf 8781623033578455236620) (lf 3277083) (lf 3277083))) (node (node (lf 123708011454617) (lf 7084369465202851627036) (lf 123708011454617) (lf 123708011454617)) (node (lf 48933703852101) (lf 1008906379203444790) (lf 48933703852101) (lf 48933703852101)) (node (lf 128108608643271) (lf 1130511269347491872) (lf 128108608643271) (lf 128108608643271)) (node (lf 3391821) (lf 7969759143044550311974) (lf 3391821) (lf 3391821)))) (node (node (node (lf 112711552835717) (lf 864774695634010119) (lf 112711552835717) (lf 112711552835717)) (node (lf 1062946280693907620) (lf 131952938975290) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5839167571) (lf 8486511185782886891584) (lf 5839167571) (lf 5839167571)) (node (lf 13577312605488510992432) (lf 6124949611188743929864) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 7822230218758660702340) (lf 7084252369413516525592) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1107989974220062870) (lf 1008905279020417076) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 53332287332425) (lf 1008922872817385556) (lf 53332287332425) (lf 53332287332425)) (node (lf 7986864191) (lf 8781623031379431981064) (lf 7986864191) (lf 7986864191))) (node (node (lf 1286173) (lf 8855355973274968883224) (lf 1286173) (lf 1286173)) (node (lf 13356277955) (lf 1035927976698921014) (lf 13356277955) (lf 13356277955)) (node (lf 53332690018337) (lf 1130494775330652172) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211559) (lf 7674755343157132083220) (lf 3211559) (lf 3211559))) (node (node (lf 1351717) (lf 85769960505372) (lf 1351717) (lf 1351717)) (node (lf 58829979607107) (lf 105560230330426) (lf 58829979607107) (lf 58829979607107)) (node (lf 9076870067985174806694) (lf 1130500274633703462) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3342681) (lf 8781532989073698357310) (lf 3342681) (lf 3342681)))))))
set_option maxRecDepth 524288 in
private def p37976 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c3c39f878904c60d9c44b86590135449e149911ca23f069c0d681b1036a38446e08da51c3a3764146806d016e014422b80ab01361d0c38b875106ea447c1a9475f906a1d7a389c29300de1bbc228861f158e098c3c587130e82026c0558dbb0a5637a2892c4310b9543c61a98759834e0dd2200c6f508021d6487190f104fe44860f98270a1e3100489090e3034e37b43ac8dfb05ca0bc46dc8051026643c4083874d0e1e1ca41228d73005a029402e51238b9e0ef2878c0b7035a374a871c40121e238bc0d890e322430ab41a950f18eb237ec70781e5035a374c036912121e202ac0d38deca24343940da8e72a1e30a24029809b1c921d0c1aa871706a61e04172822a8eb31d6420082771c4201bc13c8e2f050e06d473990e5036236e402881a71bda02ac04d873f0e1e1e4487882a0a23f0b940998106a1e3069c6f68759080209e487850ef9c924394877511d86ce0a82885c85f0ef91d666c584012236069c6f6809f00d61bd43ac8e21050606d40d881ad1ce636e46e98183221604c488e510b80a24394885809b051e08fc707511d849635ca3accd8b0802446c0d38ded013e01ac377827304e237ec0118033035a374c0c180750e6a1c3c3ac81b50362103c7398db91cbe02dc2958170a2371bd41409119850a445e0f68270a22b217c3e3510b816e01448855113838e026c888c7210ed9443e387872900b9443605b809b22171cfc3a087430e1e1c4c38b876d0eb61d440e481710ac20422884c22b220f1d4c882c8350f05440e083805d22031d3442f8728a1ff10ac20550fd8eaa07a411590fb8e3a1e1287cd0a309cd43de43a882b90ce20aa87ac78521e7026c38e8746a1e30d9c71750ef835239ca876c1e90455392615087db81361e44390c85f0e7d1c6637780af05421e44387873f013611142238a9c88031c841a986f50dde1ad40da81b1035a069c1368e731b72374c7108051016e100472f840f070217142e5824d06e910066e98ded21da439403686f70dde14ac5638a7704be26e40b8819d03361d6c3af8043010e1c4c38c84110e821f6c200809b06f602b472484311cd143b60bf81810306366c6c590eb8086020a872c6ef08a6113c54ece552146397a41fc67f0e471c8c41f4721953a43b456e90e5067e2a9c87587211ae51c9e2af85a08e43180430b861315be2b6431785a90da61c1c43888770e4e1c8441c881f0cfa0f5c2ec50eba1d6094471790911bda0dd41b38a94a1db180487284e9067e42da875c6f50d6a00fc02085caa16f1b2c3839061a0c21bb254ed0e509d21bd437786b5067e171c2e290ed21d642dc552869308b241fc54e8aa31cbe1b2c1fd8707152e21c42398727153e20442b18584a16f39d435a86ad0c062a8485b85f6a1d739d430386090dea43bc6b9824b21d61a5456b50ef9cea0f7472a90eb210143b635a86f50b8e171455390eb15b239d437a860515be1a54840824b1caa0f746b950eb8d6a1ab487650e58dea1ad43568e6d21ca43ac2e28e75154e0f6472a908121db08e42fb50eba1ca2b7487290eb0c2e2b7a875c6ef21ca2b2c300833f0d6e1ab431790eb0cfa20e439388710e16157c2b48ac503621382875caa71cda0f4c1ef8e551c92184c84050e583624392874c4590871439e10d82dca1cb438c1788e6d0dd639d437a86b5047209241218d730b9642046dc8e6d0d6e1ab42718e5509860f6c54d50e38d721ab417e50e18a16119c30490b083ef155c25941f583ea07dc36047258e4a216a869c2b321a5437e0de8586a1bb047417e50db8d9a181c376418d82da063286cc6cb0e11435e31686faa1ab214c3cdc8670f35434e0dc8374a1a31b641d884c6a18f0afc16f45898de616248638864a19343242c350cf83de0092866c6d70e11432e2c290c98fda431e4338812a18b122428b90c38ab203a425a50c18a9a1bea424c8490d551fbe42b87eea17f1fac400c873100142f60ee85a4a177131c3f587f790e61fda3cec8570f3942e635a9072a16f180c11c8aa0a16b155c31d83a3087142ce382867d10e221cc41c50b18dda42be2c290ad90aa215c40a50ab8df212ca854c6c509da11fc24f50a7803200841d550a583da09aa851c387081d05360a680b901f142868508ef307aa3baa850d09d1dee0f64774509f8efa217c3c847b590be1ed284ec3eb07a63bba84dc3c30dbe0f0284cc15700d1425e3e681f1906a1d4a0f7c1ef03e21b0226fc6df0786137a84ac553087d424e0108383070a040416d86c0a1230574034508f8352421a846c1590a49422e2a98442a113217c3f244e589ca1ac426f45998b321bea843cd690a5635ba842c21b0b99420e27084df0dbe420283fc38120fd42061bf83c2a0ff109c203507d8926125435f907b85ba41e611290778422009283ac63f0d6e41ce2ad86faa0e30fec318906f8a5e1bcc400906d90e6218a134c1f304d141ae31883fb0c4d41a62a986faa0cf1afc358823905f914de2b5853708a21c12832c3fb0a69418e2f89058a0c3214482fc87310e1417682e8cfd09de345282ec4f50a0233ca324c48d091e0092323c6470c92026a82dc333065141660f9823ca0af1584242852ea0ab18cc20e5053a0a613d427c8c46a0a731142858c6c979b41445cf850b1799414627a84f91745413e63a8c8509e6313a376c6c30dd94136231846719c1) (ReplayFast.packedGroup 6 0x29f41a1836f1521474e8eb8bfea3a3438c8d6822706de438c6e191ad1b8a47448d68dc50d721ab417c91d6a387014c876822b228a37028d6d0e3035a43c46e150e3a38606b48e181a70dde36ec8d68353055a0acc0d881b5158e09b456d8d9d1b9e370409985690ac6438c48b8ac1159e091428c8166a35b470c8d682ad056609b456d8dc121c6091c11c8dd115aa180c56e50e39b7e0a3c8bc85cf0c96198c87151ada3861ae435681b105fa06d46e781b11b3a069c6dd823f048a46b48908dbd1aae10046e0912b08ae0a4c89451c3a3a61ae435a86ad0dea470c6e291dd055a476c8eb51dda38637148e986b90d6a1ab437a834b14d2476e8e482f8a3af0d2c1a18b94a38706ac8e186b90d5a0bec8e986b50dea475c5ca834b1b520bac8e48e00a3af474c1a186b90d5a0bec6d491d714d2085c35c82dd15e20c445f651d78d720bac181830b1c0208fc16e8b6ca3a71ae43568a7d055e0ab45ff91d723a606ac17d8b81068e36a417583031c022c0c11f82dca3b3199c2fb51d3a3a637128ebcc3b06a606b40d886670802475c32582391869475e6ce86b90d5a36fc17e82eb170147561a38b80a3a71ae4356834717020be411f82dd16060c4461e51d186b62ffa8e7d13d06ea46b28e6c6d50aca1c228e5c6b50dea472611f91c4a38f38d42288e40a38b091c2e351c383460dc28dfc6ef237d47063778029005636146cc91bf817606440be51bd857a0d2c19551bb8862021a431c8630de521c6439887121b146e66e0861f1b95421e8438d56a35f2b2c2b48ac4a1e30a6c87891af236f1ae435691b583620bf28d9c6b50d5a19ac33386150bf546c614382891bf946be14d913d0eb246b61a991ab847219aa8d4c051235a0a1c3ed91a91c9e35bc8d58e6ea35b01446af8e1f1c2a46ae09883dd00c946a6229844f1ace46a4725519788a6113c8cb51a98dde428c2158dad0052469e098805ca34b1bbc70b90a31c29468e377840b085610448d0c02900ed467e4278780a33b1dc48cdc84f0e59463e036918ea3331bbc2288455232f381c8518e04a32b014404d91370221464e05b918e8f5721cc3d551918ba6175c728518f835a36fa8c6c2eb17c910ae37790a30816361c2158e4ca31702ac0538d58a283321c3259140a313130468651879c0e175c725518590c21cda3edc7db0549460e3778dbf1b96175c8518dc8a30302ac0d48dd6a0db1aac379906d108945fe384917d8de641b4438486990d21bca8bdc045010545e6037805303d2450c131877f10c21e2a89ad1350f0145de0ee8374a2eb014c8a151738c2e1a52047c645011d45c60c1809b00ee45be39f885f0e6945b637a916b842e09fa8b4c03b0105459e3228c34a2cb1bdc8b2806902a6053c0cd51658dee00ec01e819ea2c7114422a8e4a8e3f1f4438ec09b0e3e1d22387c77d0f0a1c3c38e87290f9e1e228b0c74301351c5e04d873f0e861c3c38b87290f961e263c48060a2bf026c1dc874322bb213c3e54e1b9c3e1bac70d51558f0a20343e7514980a60154702514583c609c28a1c1e9045944f60d8913ca1ff1bbc87f513d8012069c89dc6b90d5a0bf41ba8352a2730df426283bca237175c1dc50998dde114422a8e2721463892047cad70ca62b6a004c4012286023c0d380088e2700f484c4009a23609b41ba835305ca0bc40da81ad001245146c140098dee0674149806f22aa028489d913d08ae0144004809b0e7e1d0c38787170f221d4415287130cea0d9c89c82492291002603780a10011456e8518e4ea287023c88d826d080236040d39142a2b31d4408351439c220284035828d06ea37641a982f1036a06b46d28e1d2286370289dcde91b9e44ec0c189ae8e2701443778107021e004405b84c50e26455e6e490a31b9545566bd8d771b1235e405580510266115c05b9132a2a701740018106a2a344c404d514f80ea0a8439b914b90c21e4a8a2c29300de0dd46ed8353013e0bc40da81ad1b4e38ac6e191438266115c0c1910c811f023c89084010dea06d40d881ad034e0dd41a982e50482090c11c8695228a367c6d38db706ce450a8a2d14508ae44ac028914b1bb6370c7088d61026602dc14980a52265453689b809aa2970144895828d227e45260288dbb1ab202dc0538137226744cc04d5147909e1d428a2c3751c5639bc89d91438cea45066468653191144fe05583671c9144f66cf8db501560d9c22b8008a2770d9c6f451399b6e04cc6f551378ea244d64278742a2671d140f88106a2631d1c897c2a7225b1c743cc4789800e0ee2004c28d0dde0a8472487910012014402a870f1b4a36b43c490a304c6187c6d7512b80da01bc6e05125832a43aa88fc85f0e99023e37a912104fe10040da81b1035a069c88f806f0526023c6f98da11b7a37546fb80ab08ae3644099910c9b2305fc0c0808300863642047c4012242447c149806f034e06b40d881b50dea09fc35a808f1bb6370c6d38e2b08ae44a46b0803b010e020c0bf8133221a02b48928e28a21b0144886512980a200b40528131224f0174390c09b0e421ca2047c4012242447c0f381a7035a06c40da86f504fe023c1ba835305ca449a047c6ef011e02ac05787131bca43fc6f15127852601bc37791271b76367c6f480b700a2115c389809b1bc61d0c85187171bc21d442628110a24f0a4c03791270f22)) (q (ReplayFast.packedGroup 6 0x46fc6c951a7809e00bc1f4805ea32f1bbc8cb47c78f12068c37787c7012e113c22b844908a6439433585f1027a392c7288de11c9a102c207842b0262109c01080291c8605f41f4817f24251f1e3c481a3035a013c8f687c710be1ca48d4802d248a377405291a6a4970a64710524585d21e22902c61f23ca37b28d4c789035a46a41748df4a35306b43c49121240a47b43e3885f0e520b940b5916d034606bc0d580570dea07ac11e823f0486491492380710c3e48dc33385f10cda1a6c22c82e91bba388c05291a8a4930d7c15452458dde1ad435690a30bea4914333524785d238d2922c6f50d361bbc35a840b084e17128f6c2e50f1206b402791ed05d2448e3778e352146103c719802306ee1314891823ca3db44843c4816b22da06b48f6861f240b0ba470951ed85ca1e240d6804f23da48142e79139246e17c41748e32a46f0ba47205205847a19ac0f58dfaa3db01c48908789034606b4902866b00e2448402785cf227217c47198de123da3852902ce411bda38848f6c291225136de1e883b88f1306ac0d78db5246606b46d4812d1b4644846d282910346367c052804f00de026c3a1884f0f961cfc42f872923da013c33585f1027a173c6d68db707ba1e228f7c58108e104f62f1866a825b068c0d781ad0356013c09e812d1b3e36a46da80a5052a48cc8f7923701361d0c4278781228b43b411591451b4947be0d581ad025a36a414a81a31b3e029409e86b90d5a089c180804f06e6369c1af88b31b1904b60d18057025a47bc8fec0a52316376a8f7c13d034606bc0d5804f0dde47bc14a923d23fa04c46c78de9237e02ec6bd817d00d605fc9218785101a4812921d0ed045645146ec523d809e454c4068785045600440029102825b04f40d181af009e47bc14a812d247a37a40989153101a1e14876822b2483451470e5153809e1cc43aa9152825b47bc14a813d0346013c052809d1af646fc13a8d8f1bb204b405990ed247f441c083523da3de0a5409e804f247a20d43a28783045608c400685cf013619ac22b90e4a47b47bc09e923d245a48fa89ad135046148fe09e81ab035a1ae435682270602068c0d786f70e06158c6f686670d1648e46f285a107de2e8a91ec7730ea647bc09e81ab035a1ae435682270602068c37792310e062e3c88882b30cce37b28f7c13d035a068c0d7804f0dde47046ee8e3b014a04c402e87290e5a217c427874d0ee2041c08780b10aca47ba91ccdeb0d1237b2918c6ef06862dea917cde321463782916c7730ea6013c3778131020e043c058856123df05f40bf81c8a223013c3778131020e071c058922e827b48b409e48bb813644440e5413d834606b40d5804f1b3e36a40528295027a0dcc915835f1b1a0d2c45d4d8d8356068c6cf81ad1b520d7c0d78db52466026c39f885f0f220aa433691ee827b06ac0d78db5246606b46d482950346367c052804f0dde48dc04d873f10be1cd409e8d77005248e48fe8d8d017648c291dcdb123ca36e291cc1ab027a35dc01481af1b6a48cc0d68da9052a068c6cf80a5009e48dc893510fa21e1cfa09ec1ab035e36d491981ad1b520a540d18d9f014a013c91b809b0e7e217c39491bf1b1a00ac09e805ca46f01bc0358da5246b09d46bb52338dde113c2298daf214636b2916c1a3035a013c37782ed23823774052813100ba1ca4395885f10c21cfc3a68737245a0254144828f1c46384c13a82711b0a007c918c075245f05fc0be522d835a068c6ee8131014a06bc71d804f0dde48b46cc80b30212131471990a31c6a01c4227809aa45b06b40d18ddd014a06bc71d804f0dde46fc05d8d8502fa01ac0bf809b089e112422991a31c6948ae71182ed1b4d48a68ea8bfea44f1d1c130878f901a1e3a912c6890cc5445e6f991171c21488e9118dd284e707b41395223864e3882910c40f1c4d487e3a483bb0fa31ef43e8427584ea09b290ed1991c1e486e3448666a2df45bc04d5089813611c4844873ea43302940d18dd6816b02d40598dbf0356368a90bce11064e388a139c27304dd47f609691fc9bcf46740e34db39bce36ca8ecc6b50d5a4762909c04f013a484a90ac0a5013a376c6ea91f71af5484e03a805f2423466c39c520f816e041a906c32704c1482e0378260a4130ccc581520783460682902c7470e7a026c224844f08a6468c6f1520390ea1eb643387aca403013c05281c7020e47fe8a38770a3fb04f46cf51fb8d721ab417c51f98f1e203439e51f784f245ea3f4c1df0b491c7638e87e8a3eb06e41b851f38f1e005c8f8c80d0e3547be0d581af0cce36d48f6c7031b7147ae379885310ce21928f4c019007606840be4de79bce367c0a38d549bcf04e409a8d589b6736cc6f381311ad9479e19f8370a3cb1a2c33347258e4a1fca8f1d0ad0b0d478643a880390ce200a42ac85710a9477e3a3809aa3b737140d58da88fdb219c3f651ad81ce0b7a8b6c6ef21c646b48b681ab23b6388c6d48051034637740d78e3b23be384c13891210046380420782891c6a01c4227913ea3bf02ac037828723be3904333866b0cda173c3ed917908a638042f88e32a3bf115c143806f227d47761388e12a3b706ac8ee91db0d721ab417d51dd8d721ab48ebc2fb23ab0d548eb91d4a3b70dbc8e951d194fa0d0c548516da35a438c8b691d11b7d45b66e2912122da) (q (ReplayFast.packedGroup 6 0x2dc907870d24021d446bf817f0302213c6c987b721d609dc6fe829122230c9c1a7425f85d6097a13bc04f04ea09dc6ff8def051600b4150805d0e43466c3ca470d816a36fc036812d026202940c181c70ee620d439d802900e90dee05b806d235205ba096c131014a041405a804f06aa04b4172835322220bb46e2806d238246848ee837b1c6e1c340138029005a00bc6c28df51c6202148fb842d245638d414484450e420192386c0b51b8a02dc0368131014a013c377805f0e52217c386874d002e04241bb84bd081e38d41be83c11c650dee8d080b51b8a02dc03681b9020a06dc09880a5009e1bbc8f6805f0e52217c386874d002e04241bb84bd081e15e471a857b06f547b60138029005e36149028e3086f702d46e2806d014a013c02f87290e5a217c427870d0ee2005c0e4837b243a38c28eec1e303d247728d0c1b9020a02d40db86ef23da38dc8d08e3107a20f9c7198e39099a16442bc51ed87ae0fb490c8e33099a38e28d0c0b51b8a02dc03681b9020a06dc09880a5009e47b4084874d10be1cd43b6921d039215ec23b8411086246846c2521d8302060c6cc8d85008648162188084a3db1bbc25e85790b2238e426191fd1c65470605a82e506a60bb46e280b7037204140db8131014a013c377817f23da07243b8884f0e5a1d448e08109097a15e490c8e370b2238e426183e7240948661eb83e3240b38cc71891fd86fe0f028f6c6f7037202d40ce82e506a60bb46e280b7020a06dc098804f0dde15ec2bc84bd02121d3442f8729238247b471c84cd1c660f441eb8e311c6e10c423b51ed8af6160c71b83e708ee10c471851c1826202948d8c04f00c946a6377875d0eb6213c43087510ede04240e49159897a15ec2bc511186aa04b4172835304bf0ba4700412d8262029408280b5009e04b412f8dbf00da483c3a6875310be20d439487452222026c8ac8def233300b402e5159814a013c02e8027005235fc8fb80831bfe09dc8d851038052440a888c6ef0d721ad43569199232e383c705866b036a0c04700923106be47541fe8dff1c0e487485185fa84bf04c405280b51846097c46dcdc311b636f413987891b81236e09880a5016a013c0f2923d22a60a5c4068dd30f0a444212fcc2304be04c4052804f241e1d3442f872911b6360c014805c984704c405282892479236e0278131241e1d4c41a87830e9a217c39480a511b648f402e8297000a00b46119111845e443e2e7866aa207060c03a4c239c4209cc6fd48db826202943c4c28f24791cde88b81e9051e026c11990990b9e0d163358e2e825b04b437b81b9016a067412fc04f0262097c907874d10be1ca43a988350f060d0609880a5009e48f402e8289051e0a5c002802d222e08bc13a85cf0cd6388212fc131014a02d491e8289051e370c13a8dc0825b1bdc0dc80b5033a05fc09880a5020a013c3778dbf00da02dc907874d0ea61d4442f8835109e1ca43a2875d02de05c40968e072146102c87f842d1c0a382470183d7005e017a096c06d0d721ab42958e0b036a0c0470091d506820ff404d40b58dde1ae435681ab035a06bc0d1812d0f120d1412f8301243238047058dd7235247b46fe8271003e008c0be840f02fe381c03880b506be48c46ff922d04ea20d46bf873b00e902d609891a92432071c9008773016a20d46c9873b237e01d46bf425f8f12068c0d781ad03561bbc37a912122221cdc12f844f08ae112422990e50cd6199c09e85f11ca237847198e4d1c961a2c20590ff084e0dcc1408e251c860d7c1f48a828e6f1bdc37786ad0d6e01bc03580711bb2360470b91a5214643fc26284e70b4238642c088da84bf444489083450f12068c0d781ad0356013c12f8e131bb202940988c2301361d0c39b884f00064562611d1211bb21bdc35686b705320a2c7108e110cd6199c34585f10b4238642738e150b0213141a68c228e6f1e240d191211bb204c4052804f221d097e3c481370e6e0d143c481ad009e097c00191c1020e0a448a6425f8e6e0d143c4804f0dde097c0be80b122051cde0d18057014a462c04e92051bb5097e0d1805704be47f40d6825f249a05fc888804f01361cdc928524d85220a1c711425f82fe44443c4816b22da068c0d781ad0356013c37b86ad0d6e4934902925101360a44149825f1bba390433586670d1617c42d08e3709ce38cc2c084c5184549461a287890346013c39f874310be213c3b68751020e043c059924f0aca0722927cd7b237e363a902c16b22da068c05280a91bca35ec87f92051bc549360bf8737813a44441a28789035a013c03a87390e6e213c43087510e82043c04d84bd098a0a441498e331c8249162f883c6a22344841a28789034606bc0d6804f1c7637a470e80a500de0a44922809b0e7e1d0c42f884f0eda1d441ae9110a48b44840d78e1d00de1e240d18de902621bbc9228e5b2146103c72780210702111c0be8e471cc605fc01783d121fe484c6c443458f1206bc0d6834505d238ea922c44d08a2393c73987c78be219aa1a2c789025a068c0d6804f0dde1f1c90c8e011bae04c48cb91a923da37f4138801f004605f4207817f1c0e01c41a288610e6e01d46bf82751bfe0d7c1458e48868b1d043b7809b068a071a8f6c12d2352465c3c481a31bae04c40d68e012432013c0378291224d46a6014802b1afe) (ReplayFast.packedGroup 6 0x367c052809b0e8221843c5826284ef05c402786ef2146103c6d683770702175c6d583d107721f3c40687850459016602b81b3036a36a40d48d9f06ba0162096c4450135016602b81b31b4605c405a8d9d00da06d46d482950352367c05286b90d5a0c0402786ef00b208b42e782770cd6369c6dc85d71b5a428c6d7845101361cfc3a0885f10c21cd43c5812d1b4a0c9c30f826684ef05c405a8d9d00da367c0528da9009e0a6c1b991d3220a36e432a910c82e3078c0f482711b4901660278057036606d46d480b51b3a368c0d48d9f014a016403682950d721ab418087850efa203442f87470f2205c491583730552474c33686470cce36e20b8c1b300ae06a46cf80a5016a36740368da3036a36a414a804f0f0a20343a3809b0f02213c3c6873d0dde1ad4356812d1b4a07a419382670cb236e433586670d121a2c2fd8db1214611146d7412d816a06cc6ce806d0352367c0528275220635da02cc06d052a1bbc8a287850efa1e04406885f109e1d1c3c887b701360d3c1938da504e2008c20782a11b5e369c22884452475015e02786b90d5a04140968277108e016419f829505da0c043c4805721de02740b881a91846490c6bd878104ea213c6ec87b7222105c61768295067e041405a804f036e05c47158d89026e09d490790fd1c3905c605b82ed052a013c0b88327228208c411585cf03c619ac138918f8e0638828a0c6ef0f0a20343aa81110aca15a439b81d717a543be1768295026e48f26d9c6ef08a211549174057825a09dc423805905da041435c86ad067e0c043c48295009e0a6c053909f00ae308c6d98e7298470bb43c4833f03520dcc39b8c23172936ce03682950dde43bc70e832716f636cc5c050ef8dde09c4011840f1c92114472d4057809e0a5417680a7213e1e2403680570e0643ba84fc66b0cce173c336909f04611e2614a80b516e6470c3c2877d101a217c3a387310f221c0c6e986670cda1e246e180a705511e2633380b5009e1a2c3448dcd1ba202a422483ef0136000403041718dde1e245bd4059816a05c46e2812d1bba09dc08286b90d5a0c0487c80591b25443614b804f014e026c39f874310be213c3c88781055208b433686430b9e4502882c2890cd6199c2e7866d045a427e84f82a882e304b487c8d9304ee02d40d38dbb02e24414144828f052e376c6ec8ded04da0ac43335105816a36ec175805691b709c46ec4847825a02d446d90f9108e37140d38dbaa1f306a40da8ddc908f041409688db1b260d5413b86b90d5a05c41808ddd00b30bac02c475390ce211c3554059a3ba02dc036804f0dde01641158785101a1d1c3aa920f022204e42628e391c66428c71a844f0a56026c05485651c6e166c5e9405985120a3c14b8e231c260164720417184ee04b40d3835305ca015c144828f052e376c6ec8ded00b309b4157866680af013c05b87531bc614ac227806d00ae490c3c2880d0e8e1c6c3aa87610136483c08881712316016425e84c502fe378490a81e507820ddc00b47538dde428c2078de10046131413881111bb21d4c147910521d9364e71d81a71bd1236e13b812d020a02d435c86ad067e0bb4180923123aa236c5b98c231b2536ce3778db304621e14406874701360ff432c8e5b1ce6428c8d94d9385da0a540278d93101a1e141188db38b9e194c3358e729b27013c3aa8137241d308e1768295020a013c02b81a9184636cc87c920e984706a405b806d009e1bbc6c98de1184637942c88579097a044487cc753106a1e0c9214c238352013c05484471845364e0d4806d009e1bbc85184cd1bc615e41fe85911bca02a4611c09b0e86213c3c0924296e7373c0d48dba91b70bb49188295067e041405a86ad0d6e157c0db88db0e060d0c2b185691ba62df45bc866b09c2139c2f0859b1ba22dcc1f78dcc91b70cfc08280b50abe06dc91883430f1302dc036856b0ac615a48ca8b7d03aa24dc02d8b7284ef04b408280b50dde1ae435686b71b7e375c0d381a90602380470582770e1a14ac70390a3081e38142738023098a09c46fe8327068e2de2386c347246109de0968dd70352382c8cb8105034e380435c86ad060202d46df806d009e1bbc13b8e0f0cce19b43868dfd04e209b4011840f1c0e14ac39b82b11bfe029c14591508e6f1bbc5c7834b17f11c360968dd70352382c08281a71c0202d46df86ef0d5a1adc193870d17f214ac2b48e0721f22fda386c0b51b7e04140968dd7034e380419386b90d5a0c040e982e9026e24da13bc12d1bae06a470581a704bf1c0c700412d816a0294098812d04be06d413b8dbf231e382c386873705ca0d4c3a68e0f055a465c1368dfd052644340bf81810306364c8758d7e8e9b0acc33347378e1a04b412f8277036a382c8cb9193231e02d46df8131014a013c90792010e9a1d4c0c1885f106a35fc3b6874504ea072c04d8dfd0b020a4c70491e51c1d1c3612f81b9020a44ea13bc2eb0262029405a8c2311b6308c09880a5009e01b405b920f24021d343a9818310be20d439487450f060d0413b87368683013c8cc4277826202941a08d7d04e61e246c0425f825a04c405280b5009e097c13b8c230e1a371471180b7241e48043a6817f0306217c8d08d850e52017c8fb802d1be91c3612f82770262029414a923c84ef097c05a812d026202940278dbf1c02)))) (q (q (ReplayFast.packedGroup 6 0x38d2032c6f500ae04f434d866b0be2016433680b5224244ac027871d050243fc0328e1d1c2a385c0da844d04be1f6a032c6f500ae04f434d91210e3a0a0487f866b0be2016433680b52256013c1438793036a0194153835f1b92372c22691508f27015c33585f1016a4484895804f1c9e396c22687da854f0a1c37a8057027a1a6c890871d050243fc33585f100b219b40dc80b52256013c377837300ca0d7c1939151054e2fe45ff87950f260ff442788611cba392c396878b07ba098400280608e3b015c33580590cda06e489090f106e6097c032835f14de0d2c11c8a5a80cb015c33585f1027a013c71d8e3d1c6606cc1ee8da9054a04c43cc8065101a1cc20b8c35f064e29ba02cc1b900ae448405a86f70dde1bd402c844908ae113c22988db21ca19ac09e85f10d36392c72890ff20fe10ac0ce82811c86060c1f489b080b319b405a8057224244ac027817100b2097e926828b1c2505c602b81b9239d016604d873f10be1e441b382a880af02d4027805902e206c40d2825f0cce19b442380571b7e375c7008e0b232e01b4052809b0e7e217c3c8871d249237fa38ec171034a015c6eb80a5016a36fc0368847009e0164705919701361cfc42f87e504be199c336921b0d163834704858107de11c202bc84704be19ac2e78171034a016405a804f00ae1c746e78de900da02946db8dc71c560d7c88281e303d236726e3c6670cd61bbc35a86ad24361a2c2fd8e632146111472d4db781361d0c42787810caa450c9204d9d84e2387238ec84704be19ac2e78171034a02d402786ef0e3a36ec05288db1b0e09c401181e3081e19540388dca9b0f44ac6e081e90ca9236e377844f08a6455a38ec84704be19ac2e7866702e2069402786ef00da1c743be88db0caa113c229922e91b7029c0548ddb0d1637923bec1e303d2236a38ec06d00ae211c12f866b0b9e199c02786ef0d6a1ab4052871d0c0217ec1d690a30efa078c00881e904e24694227852b01361d043a18861109e1d6c3c08173069608c23bec66d0caa08b4224844f0efa395c42f868b0f224924713471d814a01b402b884704be19ac2e78667009e1c740f286550892367490d868b1cc91c76052806d00ae211c12f86670cda05c40d28059009e361c6ce871d1b57026c1af91309b3b19ac22784531b3a0d7c88281e303d209c48d24d9d9c5a1784712471d816a097c6db806d02e2069432086671b56211c027871d1b3936de6e1921b1ba136ae91c8dda9b3b097c333866d0cd605c40d280591b0e38b42f086871c4a38a42c083d708e1361e333866b0dee1bbc35a86ad24361a2c2fd8df90b42399485182730b02397470f852b064e309a02bc84704be19ac2e78171034a06c402c8057009e476c6ee91dd1c7601b405286551af71bbc22784531c6a428c719484784be199c0b881b1108e0a54144828f1c2611b4711484784be199c0b881b11c020a441458dfd1bfe11b6157826c84bf05c40d8825f04ef09dc14b82991c0109de70782951c81097e13b8171034a06c402c80b5009e097c7078dd31bda390473990e500da026c39f885f0e5211b4710827103da37ec0a2834088db02d46e9806d009e439404d874110c21e2c19381e904c1097e13b81710362016405a86ef04be382c71d8dcf08da3874193884708a21154611d15b1cb5211e2368e1d03d202d46e7806d009e1bbc04d87410e862184427878b0f96099c30f8e5b2146103c72783770702175c39acdb71c8d11b605a8dcf00da013c37782710046078c2078e5b08a219542e785d70786393a12fc27702e206c4236873504be211c0d8870323b9211e22b804f00da026c39f885f0f2206c432a87031c46192c15247898a56389a39ac171036202d43818dc488db115c13b80b5009e1bbc236916d1b7e1cd48958dc12372026c30f90a3081e1d0c8c18dc906ee0e044278dc70f9636da39ac0b5009e09c413a802303c635e403586550b9e175c1e18dc888db05c40d281b108da1c0c6ee446d88ae09dc027806d013611b439f885f0e6a05c40d8870300da384c13a91031b0911b622b8277009e01b404d8743109e1e043e5874110c21e2c39f885f0e6a05c40d281b10dde1e24851840b081e10441bb846d0702116487f88471af6308c6c38183234535ee0368e031afe00bc0c180769847013c2eb9142908f013c6eb8de11bbe175c6db446d8dde05c40d881a508ae013c036809b0e8221843c58789081e0ddc8518743109e1f2c2368dd71bca37841eb911a88db05c437781b108ae013c036809b0e8221843c5878908161044851873f10be1f943818e371c6616041eb846c8f1301b43818e0123ba38d430f82628e7b187c615427782e206940d88059016a1bbc05280a7013a02a46dd8ddd1bd237b46ed8d7b1bca09d487f8dd91bc60c9c30f852b185505c602c8057016a013c6ce8da31b6a01b40b8923304ee369413880230e7a36e414b87890caa029c04e92351b4d1e262e785d7078636b239ec057016a367402c8db504ee36946d1826d246605c4036804f0cd6199c2e786470caa0a241578da68cab43d4116427780ae01646da92331b4605c405a8d9d00da013c14782771b7219ac33385cf045a1e1440687470136191e05380a91b4e1a2c6d8427780ae368c14780591b6a48cc0b880b51b3a01b402782771b5e187c3818da9034e) (q (ReplayFast.packedGroup 6 0x4f43c48953064e390404e842b1c6a187c6c28e372242485c13386ef0b3632ec23b847b08621a4471883e91c79254e02b8059014e02a409e8789153a06a40d391211b391e2633387c71c4a1a2c726426780b20274054813d08562a740d481a7014e015c42382670e6a35ec09e8a9d0352015c02c80a7013a02a4133873522421f640d38847064e069460286b90d5a14ac30f87891cd604e44a981d323ae2ffa3c4c059015206a4731809d1b12029c715859b181611dc23d84310d22391c1f48e6e84cf199c3e387891c9904f654e81a9034e069402c80a9013a015c89086ef0d5a1adc1d684e7027a099c6ce8d0d064e30ac6108da10c3e36446be4da19ce613146dc4d0d8d6e1ab41d684e70dde38ec6d48e411c6e361426290ff0f2634326cece13054f463c70e4267827a2a740d481a700b202a404e80a7054e36446be852b04ce38aa6c8cd910e06362487f8e629b23362c87f8e689afb397c6bdc7031cb5099e02b912100b202740548a9d0352191c0d382a7064e069460280b7027a024405a912b06fa14ac739861f04ce08fc6fb42a79c7638dc6c2852b054d301646d8d7721fe36c2323ce1d1b02386429590ff1c2d04f635b8a9d03521ab40d283ad09ce069c02c80a9014e015c89086ef0cce191c6bd813d1afa1a2c90b8c051c5535f63778e371cc60c9c602c4c5184104f602b912100b2029c05486671af62a740d481a7013a1e2471b832702791e263458d831c5643fc3c4413d953a069402c86670c8e015c09e86b703521ab41d684e70152398c73284c507ba30126bdce110d16386254ec059014e029402b86b50dea47246ed4267809e00b40f391f304cd05ce6dc8e41016e0c9c0b947498e92026a46dcdb50a5636ba39ace730a56236a38ac84f0e290a96152873480b3015c8e5805891b71bbc54e48478dde38cc71d90a30a5638d23ecd1a50a5638723c9c61f1c691cd670982931c811c7e37b86ef0dea020c044801d008e103c21c471981361cfc42f872900c11c5e02781310211194602b9121016a100e8b691b91ba50d16192832120d90a96148924a84cb16048444065a1f2364a02cc057016a013c02c8dc300ca388c0d381b1036a00246ed8da71c5619ac09e87c7026202dc2e78e2d1c4a0f7422984c50212425c1dd406580ae448402c8e11016a370c37b86f5064e019484c8e2f0cce04f43e3869b1c5a38941ee8453089a38ac71381a921fe376c0ce8d83030627d2032c057224201647088291016a370c193912b009e1bbc04d874110c21e2c0328e252146389c3e38e2f04c7187c1324065816a015c890912b00b23844148804f01361d0c42787cb0dde019471683dd04c60ee41bb837d2441098e2e785d1068901963a1884f0ea202d402c8dc300ae013c09e8e2f00ca376c3818e2b0366369c09880b705d2041a032c1a90e0638aa02cc05700b201943358667027a17c43368263054a06a420180b500ae4484895828b009e1f6a201c6f50d36015c89080b50dde100c6e48e4f1c2a394422783271c9643fc83f82811c860fa453844038dea1a6c02b9121016a114c2268b731c3a39bc72d832707ba100a152c2630516019433386f500ae04f434d866b0be2173c02c80b5224244ac6dd8dd91bd6378419383dd054a11346f18403a1fe0a0453842a5809e1c5a131c06500ae19ac2f885cf027a016405a91212256013c87c82631bb237746f58de11bd20a1c0d883dd08a6367c04d84c5243d098e02c90f900ca015c33585f10b9e04f405a91212256013c0d281a71b52097c71e8e331c760f7426284530e3e0eea032c059016a015c890912b009e002412f806504c6015c890800904be016405a912b009e1944152809b0e321d0c6dd8dd906e6213c1938bff0f96187c20142a588a20a9238cc1a9034a016402b80092242097c1318651016a44ac027809b0e8a20d43dc870316e638746da832705d20d3a328c0b500ae4484895804f1bda488c0d281a91b7239cc872809b0e8a20d43dc9237069d098e02780b500ae0164004912104be0d6c1314403854a013c37787030ca6100c0d48de32146103c6f0837707020ee41e88dde8807013c3778e5b2146103c727837707021cd2152c6ef1b66115c22a81a91845098e890912b00cb43e46ee8dc51c82384c71d81a51af636a404d80b70e8221843c587d900ca187c2958403002a098a032cd7b01361d0c42787cb0dde38d489190a305ca38cc262919480b30d9c02c80570cce00240dc837300ca448412f80b52256013c37786f50ca20a946e98e21244605c45fc8bff0502392438c83fd1cd243fc72f42a5816a015c890912b009e0a92328c0b500ae4484895804f1c820a963288e4880cb015c89080590cce002412f81b906e602d40278367225645446008c8d0cb2488c72040598372015c89086f500b20194004869506e6097c152824304fd1cb68b18e55089a397a152c14505490dee71d81b31b510a9633681b9016a015c890912b009e1bdc1528793108e06cc0398029033a0dec3968dc51b5246840c192128e5b0d7c0b891d122a219646e9437b816a06cc02b9121009e37047098da503060d7c05b837b06964802152c04f005a0174396884f0f2a0a92423c057224202d402787930366211c6d08df51b7a35f46c88df1064e0dea423c24300ad1e4e1218df68e3b1cfc04d42a7a1fe) (ReplayFast.packedGroup 6 0x13441e046518cce11b435c86ad0dfe0c0433585cf0cce47940368e290e2a06a432887d9064e28ac6d18e091bae014405b8445015a026c3a088610eb605bc0bf871f855e1c7a515c1a905ce07a4029866b0b9e486c8f286ef0d6a1bd45c08b7b04660ff43c2880d0e8e026c728824b0b8d1f660d4806d1c3237646fe8da5088a02b43aec05305da3782328c6f70dea10fc0ce875d064e0c943ec82ed1c12375c3288d7e8fb3367c6d886511aed1d7670c8dd91bfa36046d2841503060bb44f147158d721ab437f830123ca01941d680570dee1bd435b81b70e2a1cb439b90870fb2439401d8327064a10e41bf909109c20f02396c66723ca073c158871e8e2b1bdc37a90f9087e1c5419382e906491c563778e191bfa36043ec841505da2ec237fc66708da06cc8f281a500ca0eb40368e2923f61bfc3968e0b03d21c52396c1a50a560dc439b471580a606cc0d2866b0b9e47946e38de92112398a37fc6f70b421bbc70c8dd90fb238742c08bd30696309a328c183082a27da1bdc6f70b42015c37790871ade35ac6ac8581184d0c963778b8116f60fec5ba406580da452454e872d04ee0c9471a8e0102e638cc8ee837d0bae0dec6d480b70ca2187c7098db304e637d401980170e2221843a087c9013644e404f80648ca30dec6d486b90d5a0c047008a9d02e638cc2eb86b50bfe46321bdce01153a05cc71985d70d5a1ad42ff86f70dde04140d2837b1bba14ac70f861f1c2636cc13a8183033a28aa192c6ad153a1ad42ff86b9064a381c72f918718422a74215ce5f036635ea192ca9d04ee1ab435a85ff0e5a452403686f70d720c94180865103521bfc215825d04e609d4138819d03c61d745ea8e051b46375c6da8def06fa02dc0c18033013e005c38a807497ab0bb46d68d9f1aee175c04f86548ebb015c4f5875d1c0a35742e882511c191d764f5875d04a246424f5c6ef16fe2f540b689ea8ebb015c6b38d511ab2175c0c189ea88571ab435a85ff0e72302c128842b1c0a37f470683270c3e1d7237fc6ad0d6a17fc02b86f70dde35cc7078db91caa09441768e750baa2dfc5ea922302da09d40ce89ea8ca31ae4356832506022a74328910d1b3a094437f826c864b1ab454e86b50bfe1ae40d281b3221a094417c83710e6e14ac70582e7064930861808daf05da2dfc5f283270686191470b8b931ba22f9a215c2ed08560c9c6d24c0b9c2a2f2e1938c0a8e73015c6af832718411bfe37f90e50e711bfe35686b50bfe1bbc37f8e0f1c0a382c706852b0ba22f5237fc6b70d5a139c377832517aa2f2c8c88da11ca90c96295852d1ce6353c8c88be516fe187430c8321864a0c8437f906ca21b015c6b991038e0635ba39cc2ad0e6d1c5638a8738a1f31bd437b843f0dde236c6d88d77082a30541a58bb080f345bc03c50f5901a1d540884e2d85ce38b284cd0e50e7a1c0c84c50e58a56236c1768e0a9c5b0ba46d1442b85da36b46dc8e310855308602b8d5d1aaa30846b946518ca237e270ace211a961bbc35a86ad1c2a17fc7168b7f17aa2f946f5c325064214b437f8dea9c831c0418f83231c8137e635c86ad0602015c3778d5d1aaa358c8438df89853060c6c54651864e30a430f87030ca130a635686b50bfe3954739852b04a230a284cc2e71c1d30a637783270e0630a470785d51ce9422605686549cdf395c0568de29ccb38dc0568ddc9ca3015c6ac80ad1ad538a67148291051e3802714ce291c25393e8ec86629c9b013c8934e47889a1f1c7194e319c6236e2721ce271c22187c7174e418a5241b22c9c59309c5097e926825f1c2138c630f8da49c5b38842eb8dfc9c530a546fe4e25a22a1ca270fce0102e61bbc35a86ad0bfe38cc2eb8d269c0747ec1b787378e1a1cda6fdc35f0e6d37e619382ed16f5301637a8c049bef1bbc69686531a5137ae30e861920d91cf63778e4f1c3a39cc85183270e7a396a6f2d1ff0395378689a809a9bbf0a3c8764dd1856209b2611c6ef089211146114db7809e026c39f885f0e52018400286549b6b37f413a8d7e9b67361413a8e129b23026c89b81089a1b026c39f874310be213c39487cb00be001c1db4cbb9c6e164471c4c358a2a0eaa615c66d0c96459c61b4c2185da302e30f8b80953b1ad43568a9c84c71e2c1314c05980a199a603c35f17fd1e26036878884c70c9c148806d04c5301633585e30d352a76333866b0d1217ea4a9c2ed24791e4e14582951bfd1e2605b82ed23291d762e88c348ca3382c73986b50d5a393c2ff842b8bae30d2133c2990fb505ce2008e40827b1c0c72f40b5850205c202dc6ef081d016635a86ad2242199c33586870bf5015e05a8059014e027405480571b8635e46e690ff23ca194202bc0590152027405380570dde2a740d381a9027a10ac133878912a6016c71d8e5b1ce60c9c39e405b92a6099c02c809d015204f42158a9d034e1bbc6028c2b00b61c0c3c9405b84ce1bbc602805700b2029c054813d0f122a740d28db91cd2016c61084c10aca39b42cd8c2680b702d402b91212256099c54e81a5034e254c02c80a7015204f43c481730eba213c3a88db9016e013c37784bd0212016c6034c0592a6015c02c80a7015204f43c48267013a10ac54e81a9034e069437786ad0d6e0c9c6d48e411c6a187c60284e1231238e2602ca9d034e015c02c80a70152))) (q (ReplayFast.packedGroup 6 0x378c029835f015604f472d81b30602474c32c8650821701941b981710d721ab4133855f03660c041a2826d04e20fac0858dd71a92376c6f68d9f05da0d6c190410b8d721ab418087370f2601b4085835f0156474c1fe861d0a5a368c02886518c8a454230ece0f0a5b014c724410b8d721ab418087370a5a37fc6a68e2f24560c841ac91d520e20d0c5ba80810c8a194c5c1810b13d50c8639b852d0642474a1a2c6b90d5a0c041b987930ca20d146eb8dd91bda367c1768bca868b1cdc296806d06be02ac8e983fd1c62014404d8745106a1ee439a861f0c3a18646a58dfd05da1e245b886d506891cd67078e2105da4442328ce43242e48a2133c06504ce1c7a236c6ef17f22ffc295842b8c3e39ca190c61d0c320c845b8426780ca05c4215910d08da194401d86ff00da02ac029879308a2026c39f885f0f221db41d6835f04ce01a409481cb249215ec386c66d08f5099e228805300da398c33b82668dff0eb4739442b86e61bdc0ce842b08db0eb46f4442b8dde0d7c21583ad1a9e36240c18a0713e637ac506442b8dde39cc6c5852b0306281a1f5c6f5223209b2130c0571ae6357c6ac861f064e301a0b8c06502e209c40f6866b0cce185412a410b8b9e078c011801b0f26015c35a86ad1ac237fc6d3922b0c2a014c05b82330bf61e141e0880d00d212f43aa8129021505c603286b90d5a19ac2e781711c0e385c13081a503520c046d786ff1cb5098670b81e900a6389c6f1835f015644120b8c66b00ca1ae435686b702e206940d4830104c20fac1938df900764244270806903a6075439b852b21ca39ac5c2905116f10fae0d481a50b9e1e4c6fe8e1d1b4a014c29580b705da1c348a0823084c3019421583eb0e6905c6333866d0cd6173c032879300da1ae4356837308da06cc180873702e21cf4193878d007601a4094889504c2375c8c08da306be49240288bff0f320ff48794261864e01b413048958f2637fc6d3922b00a6450c883920e8f1b015c6ae8d611ab235541af82ed16e11cf60d9889482e301941b9866b0cce11b40d985cf0f2601b437b86f50502067444a83270e7a09840b88dd684c3014c8a181e90f02213c3c682608e7b1ae435683011bfe376c915873d1b0522563c98e111bfa37646d2805306be02ac176909e8e2b1bd414080571abe1c546b0446d80ca1bd430a869b08da1942423c0af0892026a3ecc60521651ce63778bf900ae35a437b8e5b0ad2158c5fb8bfb04ea167a05ace171c4e1bd405a43eb864e01943c9806d0dde1bd414083eb014229dc44a8a7d0a560ff4705809b03d2489a39ac1a90e3d1c5602b81711ab1191e3a2809a88db014c03283730f2601b438a8647064e1c7c701852b1bd20d7c0558bff07fa026c3a288350f7211b238fc3ad1c55191e03984590c8e380a38ac6f70dea0a040ce8715064e1c7c39a852b02e237a239ac6ef14ed1c7e3778ddb1b0638ac0c1852b13f51c563778e111b02376470e818306be14ac5034651875a382a236c2e7222110ae1d68e1c87d736241d6c52b1c0509d628c806880cb01946e28dcb1b7e01c40298295075a100c6e9827304ea09b42288dbd1af200cc1f58079013e1c0c5b943eb882210546e682af08f10eb66df829500a6372c03891e50cd637342e78445075a09d41388d7903c619421d6cdcb23ca3734222866b0b9e36fc02b8d57075a028c0568d790e3e36ea1d6c29500a6361a032c0570d6a1ab403283eb1ac610ac1d687351c250eb61f5842b02e6380471a80571ac6019435c86b50d5a187c1d683011b5209442fb8e3d0ba646321d6c1731c02015c6b183ad0dde1ad435681b3108e09442fb8e3d0ba6349a215c66708da0fac71a91e51c6e111433585cf1c024774029806d1c5210ac0d48e650ca910ae71483eb085619ac2e791e51c6e380471a80571ac606dc38a8d850e3f00ec38f81cd00d11c7e33391e50e3d1c5622291dd00a601b4328c0a30ca910ae1f58e3523ca38dc22286670cd6173c03681a51cca11b470091dd00a638a432a43eb80ca015c35c86b50d5a0fac13b86511ad2381c21583011b5e0bb438a8e170e6b09c401187348e2b381c0298e5f00da1ad4356832703d22e0438186590c8a194c72d8b8316fe08cc0d485f70f0a1a444068e6f23bd10ae1f5842b0ca30fac13b80650dee1ae435a86ad0e2a0c0432881a90e7209cc13a8271033a008c39a806d00ae1bbc6ae8d551ae635646ad8d5100a60bb422880330306027c4f6917107f6279a39cc6b90d5a1c5418083eb0e721d6e128824b0eb51ede30f92288eb71ad437a85c68e7b060c4ee46518d721ab438a830107d601941d686b50ca209c4011910d0e6b09442fb83c28ca30a9c19390990ca11c561f58065075a06940d9910d22ca1cd400d803b04e21c5239ac6b50d5a01a408d82510bee0f1a38ac6ef054e0c9c38a873d0e0627ec6148dec8e2b14ac39a8de91b12187c0c189fc8ca31bbc5c08b7b0c3e1cd21f5c06500da1ae435691e5243619ac33385cf0cda19447038e5d00a60a541f583011b5e02dc1768715064e07a437f82331cb61e143c081a9101a213c6f187550ec21edc083816f0376444238ac46d1c2d1bfe17680b7052a014c377832703d22dec119856921ea1e121f5ce57075a06940d98de31cde396c611809b0e7e217c3f291ef07c20fac7228e5906fe) (q (ReplayFast.packedGroup 6 0x448402b8d691abe04b430f8d7283db10ac70e4037806e005a096c07122421f1c8f282a5221e07b205ac059034601640d5826102d645b402b80b523b6358c71a8e011bba01c412582511bea38f417581e5025a09741368db3055e027c727827702e6471c2e98654825b01c47008e291c2643b430f878502e620348f287471c6e3994096426784ce1cda05ac0590eb602d2153c6ad064a05ac8b681ab0dee1adc0d7806902b613842cf82a706f6187c6f18e5d068a39621bdcded1cea39b41a2c35d0dd6413a192c03d0dee1bbc8f4432186ba296a133c3fb04ce0ba41908b8884cf368c6cf835d05ce2e22130c05100a6368a05ac1ab00ae35746b48d55052a0bb40328d73035e440a032c07100a6015c8f28d6b1ca2111404d8743109e1e04887823303c607a41388d5e80b3015c37786b90dea0164890806522da351c6e28dcb1aae3704201861b0c421f1c6e4844d016a370c130824103520dbc13f82dd1b9e0d6c09e8a430e0214a453782bb066a41b2130cdc30f8e372402a8dc522423704148912b1b7605c6055810b86be392205ac06500b2015c1228d5680cb016489080570dde1ae437a8065016a358c71a810b04820dbc13f82dd027a14ac0d48e3a827b293456583111515042e02b813c816b019402c91210dea02d4085832702e209041b7827f04ce06a4130426784ce389a130c6b905ba0c9c130826786b629ba130ce2b0a560c920b8c10b064e02d403280570dde35841b7817106b62fe20b8c057211d042e02c9121016a097c032912b00ae1ae437a8d5f1c22385c124824106de09fc6f882dd06b6042c01d91251b2a0b5c58d90911c35042e3778d8101424744545889707fa392205ac05900ca02d412280571ae606a413340b580b2015c085805900ca02d4122832700ae1ae4130823f05ba1cb40b883258dde2fe4617831115f90a962f1922484c3015c8f28d6b0dee1bbc37a8d51087e105460a81718352421a05ac05900ae44841228d5e80cb0164890912b00ca02d471a8e1302e205cc30f81732242388c02b8d630dea092412086951c7a09fc33a8ada82e3388c6ee80ab2242097c3e38e471c660154333866d0fb502d6032837300b2448402b86f502e235a47138de31c2e02d41af832700762ffc39c82611cbe19143298c0117fa185434a42618076448437a87c7180a199c130824104fd0a7e08a80c682e30164032837302e21ad437a82490482171a131c0ab013e360a130c0690dee1bbc35686b722d2021c0cd916508e6056c1314171a242015c3778d5f1ac2356438a832704c20d7c3e38bff17f230143338d6707f61a1c5f98d7108622fc41e78d6480cb016402b813d00b2015c085829f00ca0164890912b048a05c2131c4e30af105c689082a500ae1ad437a8d731abe114430f8327117e098c43087410f9220cc04d8e51036635541928d6702e219b4348865f0b9e42042e2417180ae44846af83270c3e30ec615823906e205c2192c45100ae0df4192866d0d22197c2e88d70864b22fc02b8c3b0c960ef4261847b0b2235b214fc05900ae04f402c80650cd6173c33386890cda1f1c8f2912122561bbc14f8e171cae39bc7258e5d0522015422383d501361cfc3a1885f109e1f943e5847122b20eea14fc0590cd6173c33386890f8e4794890912b048a07b602b8d5f1ca235ac6b38d710522111402a837d07aa457a032c05900ae019409ec2451ac5019602c806500ae042e1228d6880cb0164890806506e2042c6f48e1d064e0d74236410ba31e0c9c381846d06ba37b2032c0592242479412280571abe0c9c1bd4059827a06a409e80591b9601c40328dcf1b8636fc6e286b90d5a1adc085836f05f2380c1ad82e70ad2158c5c68b910b360694270410b9b9e37146df80530f26370c6e688470e86213c3c08dbf0216371209ec0591b7e014c6e5807100ca37143c98dc306e636ec1af80ab027a374c2288e48827b02ac6e2835f1b7e014c8b6813d07fa37ec172909e827b01c409e80ab00a636aa085c2e723850166032810b1c6a0c940d4805900ae358c70086ef0d721ab471d852b068a0be41b7824f0e2637d416e8d9905ae2bac58882eb061236a40a9892a80b306a47118e011c760dbc296829f1c260164138866b0bc207b412a429f8d721ab417c852b089e380402b8d6300da1bbc0f4829f0c3a02846c2803b212238e432886871c7a1bac5ed8c7d05d60c246d48153133119465ec8c7b061634c230ec44f0512014c03687da853f3804144805300ae358c377866d0cc2173c32a80a1053e36145c7803b05d601a40a98da88a5b38ec144805300da38dc4238743109e1e040d28da905d6477411543ad808201a2192c10b1c020194711828900a601b46ee80ab064a05cc8e3809b0e7e217c3b68791075a0d9c154866d0cee38dc23d857b197605240e543ad9bba01b471180ab1c02014c14491c701361cfc42f879102e60dcc71a80571ac61bbc71d852b068a093c6fa81e506ce1954154864318f10d160b98e230d6a1ab437a86950bee38f433a8df6864b388c6ee8e0106ce47740558053220904f633686668217042c0d4813c86430d0c1924171864e1eda09ec1711afa04f40b880650d721ab437f871f075a382c6a782f906b60b9c190426780ae440a09ec06506dd042e0b880650f2601b435c86ad06e6042c7038e271cbe) (ReplayFast.packedGroup 6 0x1b403788bd057a0d2c198873d10fa1c1c32288ec9097120429a484980a61f3c8ae90fb22c2003411648478a9a0c821f5c6f307d51dbe0e3876f00e9211602380849083102c2078381211520de1dc8e2500c120d601780a707d20182419c555034120be712805e813b20bc758809d1e8920be052809f1d0d20a601d8084904f18fc220482585d2041a410c5b10049207e1768106903b12442a48571063d17b626081108bcf179c2f686c09033156437d481787160e24360480f85da026c883822a901b1ee41d54809891212ca3ffc2bf05b91ff62ad817080ef00a41f1841b00be484403b47fb85d6041a1bdc2eb06f51fce29f87768d1f1a3c37d47e5813a00a402e47e38aae1bea3f0c0fb020602f416e47df86f20eda3ebc04d07551dbe8c2876e8fab006403441c9a33a07223dec7bd06f51f2e17583448f8f0dfc3e2c4cd07811f0e1bf83aa8f83131408847bf81be41da3dec7830a7e0c5a3ddc2eb06f6441c1a247b9870a0e0c36047b780ba44041a247b388661bea3d4d17d0e091e9e21587a58e6a16123cfc71508551e662408395093d1e4e01f806885ff04c41a242f785ee1acc17f478d846245541dc478b8dd60c6a3c4c06b229d195602986548f0b012c8494781807a01a2387c0550e1d137e26f84e08efb01bc9064779851649223bac2950f111dce30090a08ed7414c8274769851e45e23b2c3ed21390186027806080bb013c02e4063809e018a02fc04f00bd05be036816e8457014c11543b980aa0ee203ac06b00e90ede02a83b6877701541dd422f80a608ba119c053046508b6029822c8463014c118411180a20442084c05102110436028810c821f0144087407780d601da3adc46520a90b6636382d8894b1b1425244a38d8a128a250c6c50941127e362849e8ea3215c424474d90ae207a3a5c8570ff5100e43384028e8f219c3ef474590ce1d923a1c84f0f491d06427874a8e3b217c38e473f8f821efa39ec7c10f651ce63e0879e8e6f1f043b547359032205a396c81910111c7e40c87fc8e3720643f9471590321f8a388c8190fad1c0640c87688dff210441746f390822082355c8410fc1196642087d4877b21cc1de465190e620a2310c873103918763de88368c371ef441345e38f7a203a2b5c7bd0ffd151e3de87c48a8b20344124543901a1ea22a0c80d0ef114fe41a87a68a5b20d43b9401790c2005a294c8610f8511c6430877488db21bc379442b90da1bca201c8650de50ffe43586f287fb213435543eb90961aaa1dec8450d55005e3888016825b0294027812c86f7014c6ef4345816e041e0288106864b1bbc2a043238dde150a190c6ef0a890c7e377853e86031bbc2a3405987f20162153c38707810a06020909084ef015c6b9426780ae35ba131c0571ad9098602b8d6884bf015c6b041ed80ae358a0b9c03b00d105c631d86fa825b379c02e412b8c7e09fa085c28b01560d7c15040b5a2961e2a04dc05305da483a03cc80d0f750196175923c80b300dc0d68037016a0d4c0328037016a06c41a986ef0d6a1ab402c807917ae042c15982510cce34b42fb809b0801042e02b8d5505d6357203cc05922da00dc0d88261036a0cfc46d852b1b26382c70e8133051e0bac87e920e80b300dc05a81b503620d4c19f805902161d342014059806e069c05a81b100b20d4c35a86ad00f1042e130807107fa14ac6c98e0b1c3a07b414781e923ca19ac73185cf211101e615982510cce01e202cc0571aaa35741758058816b46dc01b409b8c96349a03cc5f7080219146fb4065855a09b202cc0571aba357c147861f00ca35ca01bc059006e01e40d18de280f300dc05a8e2706de1ae4356805903560bec6d792471c6a0d6c459805105161cdc89f856b035e396a01bc059034601c402c816b0d721ab40d582fb22da02d41b7803723b63774711805100f23804890825f1c26187c0b98e47227d01e61b3816b23b60144038916d0dde0bac1448b8f07fa44fa01bc059016a04ac0b586b90d5a06ac17d916d06de1bd439b83fd006e4484120825f04fe01e404d835b05d2296a04dcddb05d20c8203cc0710356367c6d3828106be09da01bc05902d61ae435681ab05f645b405a836f0e6e0ff4095807104c238b43c98267006e07fc12781af00f2026c08581711bae363c92180b3025e48fa085c6ad00b206ac05a836f0dee1bd435b91bf07d611041d6815b054e13848fe91b281371cdc6a68ddb222e38ac1ae861b0c4214a45b8831f06461c0483640798356367c6d380ab1b1900de1b981ab04c21ae4356830100e205ac8b687930e6e0ff41ff83fb050201e46ed8dd71baa0bb43be92430f0a20343a3871b0136028492780b3006d01e63c981ab04c201e48df8171025901e6131810b1b0637cc0198078854b005c8f88784825b09846ff8d971be648ac0f2910902590a060d58d9f02e2369a095c07102d645b40d580570d721ab46b18d611aaa068c145805106e6462c6ac812b06be44841808e4907fa37ea13bd12100aa23246d687c71c6104ae03881ab00ae35848c58d551ab201441af82771aa602cc09581af1ade113c04d873f0e86217c427876d0ea2072c083810905ca158439b427780ae357c6a286ef0dea46fc14091d1151606bc537861b0c4239046b7412d816604ac08340b580b205ac02b80b521c609146b181a3016a))))) (q (q (q (ReplayFast.packedGroup 6 0x107c211c07100de18b43b3441f8c52214c401832f11d222543a3809700e201ac20f8423072611bc37d47dd84420b82237c06d00e21adc37784b910f9107e31888ec865f18a442988030e8e025c19788d7083e11bc46a839511a511be20f839300e218a4429880300da025c3a3832f11ae212c47187dd0a02216c39a854d08de227457e808113d511be44e80710c52214c401806d012e1d1c19788d71096238c2a687dd10b61cd43f687ad0e8a01bc435888b010211bc4fd486b80da01ac0c780d31152201611082e2883f01c43148853100601b404b8747065e235c42588e30dde1f7420f90c111a9107e31488530e8e01c4035886b083d0cbe036807100d60cbc20c88e30a9612e41c983a311a62354230841e8e030e8c25c462991a61b2c38088e90a161bb4300860911de18d431488c70cd62012314c0970c51225e08e88618dc6139a427c6e305f5201615986948fbb01c4037862d0c7618d446a88ef11da213c3ee8626896f122425b47e784360b8a380c70111aa1b2c46987e70dda180430488ef0c6a21842a48551112a238c46b880509020e543f7849e90c32184443c81b0b8d218610b889c90371ad437d43838d76171c2e2804d07060eaa3f3c09709d2141427c88d711be15443d8c48909691c0604b85530e0213a4469850511ae0e8c25d47018d961bb446986010c76025c30488ef08e61a6c15988c70c530c4418588a9218e22d229ec2bf05c10cb61d185ca812f0324036807100d6025c474862911c614f43788701031e222c45e832d0f621cb442587e68f7f1b8c08e82fa8e031d8c3d5853d0de201b4037862911c601c4400846f0a6914f629e8afd151614f631488e301921b0c036807100d6218c21588010e02212c0c7853d11ad18a63df86288fcf236c46b47bf8c7a22723b3c63511de23b4313c6450c4d18a604b88e907331524198c6ef0df50cb6036806f065a0cfc1a188c7032307741b840978192064446b8501012e204c3d687ed09421aa41cc86f106610e660c888d70a02032404b88130fda1284353882b00e201bc3b340978192064446b850100e201bc04b88530f5a1fb441584a10d4e1aa4430833180da01bc1cc40978322235c28080970b0a159446f855f0b1606e406487e716f2238c36586ed0c021efc44388970942129435383930c520cc4075881b11512dfe380842a86630cc406d80bb022e02f4454832506220c1c37c88c7116a17341ba86e3047e0bf2198c6ef004a16cc2e285c90c6a07bc19888ee8c530e4c314831f0df22a762d885c48c5301c4035806f080a23b446a8631084218a43eec6510fb91efe37781bd061a0c4c44588b51152153c37182bf01e20b7418f86c1071e1efa44bc7f50e6e064446b85010d961bb404b858b03720324036806b103622a4073888b153a063a40dc311118e234c304852911dd1f9e5bc88e308fa124425088df0c571fb42b2862a8323025c0c8848b09120cbc47188df1006158c27a862b902616120c8c097019201b4035862b11b6222c0de888701de22a419e818f0e6e206c0c88585060e157c2b288b511be1a5e371811d0a2e1382315c097019201b4035862b0e6e206c0c8858a812f025c0c8c50b11a5025e04b88d70d960644376885310b61d1439a8697112e14f234bc09711ae1d14064806d00d61604315c18b0a7b236c4454191812e235c0358b7f0fce238c34b855f0b0214f42a5848b064a0c7c257819103463d220c8c04b032210b4042453d8c021164036807100d618ac29e84a7064a0c7c05d88d308ce118447788d50c6e110c20285c500862dee2d980248d2f025c46b80c900da01ac46d888b0d2e225c0c58b7b10211a5e3b1873720be206c34b48db81ea03a44548313110d225e064806d00d6063c86f833d112d1f9e03680710ac614cc396880310f6204c34bc7e70b0d14f680b8f591f6a12cc05d81910a7a05f2315c06b095a155c2ac8f590086021220cc5630a650cbe036807108fa122c46d409788b20324365807100de14045bc88e3012e204c40a87ed1056215425084a50dda1a9c1c98601083223542a688ed0c5618a432286410c5a227447785cd0d2e09e42214097865e025a5bfc3e111a52dee82f87e696f301b4038884b16eb12045b9c80514571fbc250432f819222f42c08501065e21d43f3432f80da01c403787ad0fda20ac25086a70d520cbc430c6f10ecd1f9e0dc86cb0e120cfc1ae8371118d1066038806f08321d9e31488ec812f1404064806d00de161c2b188e316e6025c42987ad0fda1284237c6a907330cbc45e40978a02032436586c3011a003c000809700da01ac3768399031e222c2a7846e8a530acc1ba446f8dde28ac43086fa87331d9c39b87ef08da129433c841907c211bc1cc85290fcd2dce5458afd91162a7619b88bc951722f419a889d1152039c443830d116a29de10987fe94571bbc23288d50a9a05c2410c5b31041281e328886293f71404250849f01920e4c4f5c1a1088606e422c858a9257122c18f48db8a6a238a464c6350df522fe069818e912f221c07788a8912b01b403885490aa221f647188739096235a437c32f0f561d8a436d1eb0dd921ae23088d290cf1aac403486585760cba430c63511dd213e038806b109d217e42a882c90af0ab41b7484f88ca1082426c1b906e51b2640991f50b0d0cc637188b50d92) (ReplayFast.packedGroup 6 0xa6c1ba4e7d8e2a210a686cd0d0002003c4174e7585d639aa739c6bd0bf539be09885fc80bf440402f48378d7e0bf2387c8370e1d39ae0f2822a9ccb012408049f993f20ccc19b8a049c570cf452b4d6b9c5635ac7d94e5f8aa212d20a1c1431d1939761eb8e249cb7192c3228cc89cb325e4704c60312e51dce70487729c1b3834584831312ad3836188831512451d967048ef70eca3bf2704ce0d1c11395e06988f09cab441c0874e5183ca0a541154e4f89160c92725c6c10f72391e2db80249c8b1b2c83087049c8717841e14e41828a029402e4e3d83d608f271dc047010538de74981371ec51df62eb877c9c6b156c0d04e338aae12e2718c481093d38be0f28dd89a8f351c2c54e2d8b2e1bea3b7c09f0edd38ae0c381811e6d38a626281089c4f109c83f84230755389671283e307d2409a712d01107de4052711c5590f6138862e28e1f8d7612e270ec5250a46155c24484b89c373ab475983cb1d5d38661e58ea09c0b0f547024e179a9e19f270ac64b0bb1384e32583471ab11c9639286ec8e231c441f94d27814e0a2438e8d270e52000c02e4e119c22404c1f890149c230f9c1f4902c9c1f0f441ee83db203d38361ed83d707ba40f2130c28f22e907ee37181fa80b301641304e0b9de2105c74441c983920d02704ce0907da0fbc8164e09a0460fc48134e07877a2142702c3cf1dc5380e2d785c692a71aec35784e28e231c4442d45fd852a254a2fcc5fd0d5e17e229dc53b1f6206147a1453b830e060479a442d8a7610b40cc47018912155c3804e018d961c126ffc2ed052a30526fec63f0102110a6fdcdfb1d2239dc0c18e8e9bf737ec73e81851d4d37ee0c381811cf520de00a8005106d37e631a85c49bef0f5c1ea8f009beb11fc24f4df382763a526f8c1331d1937be74a812f1d2137b60a28141026e3d82088c233220e04426f5cdeb2062174c8194deb8baa175c8254bd597aa20426f4c7091bcf1e9443d4de38a9e1bea6f0c63d0442377e31482dc9bbb16bc2fd4ddb88fe43442c287f710211f260f287c90f9e11c487d8545040a08bc183860c800f1cbc3e683d7076e001c02f4dd985121952032c13700c91c3e387822c9a970de41e683b68f1f07943bec29704591d8607f80f90ab212ca3afc90511fe0c4447d473b8702101a0b7c35d222501d6193807502de000c0088d4a80eb1d843af878f0e761df400280749baf0d6c1544d4b850e352a6eac0b70221374e02891de8ed30e3c360465f8bae187c3b4461d8c3a197a6e8c3151295373e0e88dc09b9b0c445a748078dfe201a6e4c6cd0dd9371e2448dc58dc61b026e1c11d0dc636fa6e0c5550b4136fe248831f118e139a331c62f0ac636fc35386a30c4643dc38244018cc610026dfc5630c5e302c3cf4dbd8d961bb26ddc6f91b7306740cd8043010d21ae2e385c5009a21aa6dac3ff0d5610926d9c6e309b936c616180e305c11e7e2b1852e8eb71e7c3ad4daf8c8616a43114dad828a052c2c54dab808e022a6d4c29b0cfd369e0ef837082e3155c0b84da588c619f26d1cda31e56104c7934da3882a105c7ce4da188ca1e9a6cfcd470b0d36761598d9983be0dd26cbd05f0e0d0ff61fe871b093d3656250871b07f9364e2ad843e9b2303bc3f34d8f8d7a0b726becd7d08d936362a885150f61362e1fd852e9b13120425047f58e721fd26c3c3ff0e4619f26c2c6ff0f5d360e41f83fe9b030acc1b74d7f940e18926b7d17d0e0d35b66b78d6d1ee6061479f4d6f9ade3eb26bec73d237935ee2b185309af312441904d7783b20dc26b9c725094135c614d8680945728ac43446278c4e127a6b7cf67030e3cc26b6c18103063c426b5c1851e9135a68d39101020d359e023808683f7047424484b32102138a0fcc1f903f61b026b2c8031026161a6b1c0b71a4d35862a681029abf01c4227871c9abb0a548b04d5b81d60b8a6acc6d30e0d21c643888509aaf181c8248fed0bae40b26aac49309ae0e2c3604d53882a104c7894d518cfe353e3918858905f20bc1db41399e3604e47814d4da3c214c26a5c07523f2482a6a4c5f10479351e39a842a9a8b02cc05b8f049a5b3a9430f8e9e9a4f01446c84cbb809a0092615c6e10d8102d614382a1016a482a614c5cb0c7618f40454c2788aa17441dc4c238cee0aa2610c4cd078d30568a6810e98171cb443d88070dfe191431186a10e0909ee13d8086980f065c37d4c058ab602040d04bf786c62bf25facb810aca1fac5ead05f0e092f2e19f91f49763077c2a888b49707077c47449f993f20cec5fa46c991e213ac2b28b81067e1fb43644b8188fe13ac25048f188fe23c25bcc47f09d6159486484a095fb13ac2b291cd1517161c4f5c73510f523c627591cd094223be3f7887691db0764474c2ad06e9238e2a886fa91bf1544259410389220c9207ec103003203f246dc6450e0d235e11082dc91ab1aec2e248d3891612ca463c387078522f631e86fa916b167c454c1b506e1227636283fe912b1b1431384a4911718d434d487d87fe1c8c3424873808e10b4435c381075518a635e85ca8c4f1c6c2154097812e23c2237c5630b0d108e2a5848b0969107e23f87ed093d0cbe3178626812f025c314885310060cbc4748895083e2354237882b08461bea237c06d00e21bbc23788e3074621ca3b3c48b0971107e31488531056)) (q (ReplayFast.packedGroup 6 0x2ab4318862f155d499e6f387048f4b10ac2b284f30f4948e623292389c2f118428585849593385c6de4ac7959218bc563526595ba18bc56f526395ba18c455852618aca1b543d4525f8c5e29aa92ec56509ea379c700525b8d96192c30190b2a3f703a48fd52598dc208e42d786130bed495e1838bd8a4ab159463543739ae20dca929c62f15a149462b48e00a49f192c301867ca49b464c18383111721492e1e085faa4930c1c53552478aca13d472240a3890a15a4051852ea48715a4382524186262512350c6450c461a84383523f8a1618247ac523b89021e7a91cc461199d437e2318cc295b7159486f4aad95b618cc55652378d9a21b291ac56322fd48ce1898962a4630c4c48b522f8a162ca24cccc7d061e2662916c0e90a4548ae5ed834718f948a619c8a94a44f1b842db86c0a327464c64252238ad2158c68b5169a2d231f2910c315125d487e18a8b14a43b0c2c5e6521b86220c1c1898938a43311842c2521781d23882436c6c310d9485628d8bb0a4270c1c5d952118b6608342e3520f8c6a16bc30885c4a41b142c58e520b860629b2902c6df0d8146a61868ae0a0e341c45a0519d8c6a467287bc653235243dc6ac51eb8c6a47aa857d0af1b79480e1578284a40311fc68851a3a34626a28ffc339067a26ba82bd0570dd947ee0ec81a0a3f30c4463f51f5885641b438d82d1094147ce32986d30e0947c6240862694cb0c1c53251ef85a241b28f6c30714b9470e2a991c2a3d7467420651e9898a3c728f2c5650e09478618889f08db7216437985d8877b0ae436d83bca3bb16a4329905496f717342e383a716f5476e2858b1ea3b3185c34d50898e6a1c7c38d86d508fe159484451d78dc20bf28eac24b0ec9474e2488db28c4f1b1431351d181a2240287ed0fd05b1473e371811d09c11a661598698a39311cc2d051c78622296a8e1c4730b3947062398692a37f06fc0dd892ca373077c2cf4769871a1da28dbc3ff0dfe46a28d9c6170d2546a62d486530c4546963188a46a3470cec52151a186722a1a8cec38f0702466630b85c4a32f0eac2e55171808a02128a7d135168a45c46345135a29e44d28c9c30317c54646157916aa31f0c0c5dd518d90c236cc08e8524a31705ac08151898b5e18442e35187860e2eda4f1c30713c5461619f836ea30713bc2828cb0a30315946cf5179870e10228bac6531ab145c61818bc8a2df0c0c4f8516986062f6a8b3c4f90dd9415e429880320ad4596189895ea2c70384012515fa12642da8adc8a110be445a8a2c6d50ad245fa856c587215a1bb27a2d145191d3cde7a28f36a2b3456457c83331611456619c833517e1455e233858a9d633ac458b4c01866a30025fcc33517f1455619c833518054546188831312b5453e188830717154536189831112c9452e1838b8ea2930ab41425145861e26928a1c2170b9545061858b14a273194441c51378dae0d1c3835135961a0c2c57350f9a1f22c4a7b0c30b15d527ee2ad885310b61fb439a89fa9cbb3d8472e51318a0a1bb2895c6df09b9449e35686faa247275419d8b14a23b146426e511b860e2f1a88cc5010a0a330a88bc6031b9144561888c88a22714042828cc4a2231824376510d8a0a2caa884c64b0c0642da882cb5f0ac6412a881c31118c543f635484a0a1f30c2c57650f5867a0ce450850f393b60cec58d50ed867e1c1a872c4671a8d438e415883b0cf9341e369864b0e0934066808d06a193119c59450c7867a0ce45074d018c96340285fc6450ca6332a850c6450ca634d284fc6450ca6340a84ec5630aca33b284cc5631a51424e322865316cd423e27a850b1939422624f84c7079616123b9c4950d811d963b987648f3f1e7c85f849ea10f12540918860a0ff034c06888fea0ef34e42b18d2ea0e30c4463250618a021292432c33510c941561d885d8a09f396c667504ba1c22ca281ec71b0d9e216c37650338c8a42da80fc4ed19a1405e27f84eb19613a961888ea4a02b0c446384fb593b20cec58c4fb3874e088e11185ca9f63480c7b84fad947a034c6854f738d861b145a24f718c9635627b3c33d0672282260ac05118293a7e27a8e9e9ec706fc6a34f61866a0cf44fe4f598806214c6de4f4989fe14046684a07865e18bc5034f45867a0ce450649c7938e2bde57b833713913cfe79f833d0672281279fc9cf06762c3279bc9d706762c5a79ac4f319e13cc60e188fa9e573dc41ad8f729e03034c0df8f789de302ec0804eb389fe14042758cb49d630c2c5784eaf96322bcc1858b6e924324d4490830b123927ce19a833d067227ca437c2bb10de063a752c30717293a7e32585651c893a4e28084eb16a1271e19d8333138d3a4627f850116593976581833713ad3856571830b165901d614580748f1302843c44e118da63852003c0a9000d375e1458dd6984702bc6114d5d80a635725fac6d517e907ee28b81fa9c1f02ac88e480f852a203a702c4591cb9063619b818c9bfb0f747024c0b9c1e3842331c6450cc5028e3178c0a80ef028c03b477981561de26d7c55b1bf922863178dae913f1bbc0be8021081e06b401b489b866a01b403788648843108431e86351141108631e8421113d2266363833507fd1c5614d83728843226c31e862d00e201ac037832f10621c54210846311313a3e0ee8dc0913718f431d889a9d1b) (q (ReplayFast.packedGroup 6 0x37c0124a99953e140454c537f85820b0c012536b87424daa9b8c2c526e146ee02391baa6fb2a9c56984ff15754dee0d98166a6f31b8c08e93778786138a9a0c49126814dd62ba85a0a6e74124805870320894dc61638024a6df19ac34a4ca1a6de25ac2878ca0a6df14242808970a6db2d1c5924d2780a6349a9b5c0f526c54ba60e1908ea13b300c1a58b98a11f11842c54d118aca34424c7d09d131d140e281908f25d233fa9b4c025039a05d40cd5367806e069c9b2c1ad03354d8e6d882e1058200929b0c4611b694d7e3718495058e1b029aec4850ad243429adc5590c92009407084b4a6b33a4418891da99ef33dc6425357839a06829aac11d239e139424983c29a571c2c6ac8d2b0ac634da9a9c0811b254d4649d84f912814d3e08e82f6a693039c17153438d7e0be299ec525112e147294fce9123b60c441818bc9a53e2f228edd1db189e31a427f8c84a3b7476c2828501188d416e0ed85a29f7344dc9a4870699ef4d0c99e4cef86b60d747dc49978686416a4c7ccef0ad233da4c6c98d132e15a44c74d0d80aa34329a6c04b075603fc15f87b8a6970d1c9a4c34317094d1e0bb8320a68b0494430534398fa158c6424bdb97b62eec5e48bab25b62f8a05ec0bd017e1b02989c6cb2625209e2ad8826a683153c18f533f970e2e245c592db171d4cf662e8c7d18d24b6c627533b86863dc2995c46126554ce65898b0916222c2c58693378ac64b6a99ac49906494cce2ba812509cd4cc65888569161d4cbe319886ca6570e5427f9018a65319148595317862229128c1cb4f09f22caa7cec4f916113e6698b8c6695132a24525499193224ca2278cf9d1f32141c2788cb4a12b210484a4987924e144458f4975930e14142848974930f329428889869307141428889829223460c54d85111221460e27c84fd121933c68c18ca509f233c2676cc4309f2317a64fcc9f0a0a13bc6554c9f99da13e464f4991a65626442768974a65b1b7c2fb532b8a0e13c4658532999e2261c27d8ca49f3b33d44c584fb19513e664bc84ed13293a6e7ce8e9b07ae3e62993c4e303661372992c3071735486e2b49240a3530c5458b4921a436248418a91a8a647155437d53218da6347298fc1db0b494c761bf83c4a63709643c982549a1f120423f8d0e9d4b3a94185831115e13a967528b16a6332994526531786222d0a6a8c6451aa236f282ac64320a94c561878b44a5bb4b7443153138daa1b5c5e84e8d9d1a19fa6a6c6d50ad212146a68704a62321d4383530f8902121467a530d8ab212d2403c80720c94c2e1868922a6130c3c4cf4e478dbe1b042da8e46a60f2d2427c8b24a60b0c544965303873a12e2980c6df1c951aa6354853095130c4454452ff861a24ca97ec315120d4bee08282f6a5130a2c0578e48a4e349c4944520ba4162a524ccc99916b545a68b48c5ca5f31b8c86e52f78c6e110a8c9c4930b6a48128c7c8f11969452e8c98b629ec3452c1888f60a297452c5885169a31e2cda3edd16916b519de0578677051a1f6a97acc6106222cf2433cb8b062a24fa20ec8670839365e6cb8838a4db1b5424285691a9a1c2271ad26d149d01f603e8e348ea30ae436e8750a5e705ac0cd4a8b95161c22978c6a30a61351e2328d4697ab2f542c352ef8ac6159468752d18daa4b424c6c5630aca263292ac56324a90dce0dc8372a5db0fec20e4817902e0f22975c46308394ba62868ca8a5cf0fe445052e5a5aa1612874c3f921d14b8e10d85c8a5c3124c36052df86ba45fa96ec8010a6118ae27f862b21514b6e1ca846109fe4b668658e30a5af159468352d58e6a210a310c62110714a0e9418b28a5a7191436b8704a5a319143d452cf880621d438552cd872a42a2965c55f24814b269278d4f222d4b1e1818c74a58b16bc2e452c383b214a2960c63523114afe31a85cc8f3f12041fd84ff072a1e7a95eca5f0c6229a255bcaa90c622ada8d2d1a514a54aee2409064a573191433e52b78036008c1d552b58d46189a615c5af18554ace28291f0a563157c8f94d7b890235ea555cacf0c622aaa957c617043a1732956c39f0b9548a69148a568a07140c84752ab8a0214142848970a5532adc3178ab89c0f1b0c36685a91c0e445a953c6d10d9a2f0a952c5b3041a172a951c6d70e0d140e2818507198d4a7e5f184ff17554a760d29082a3b74a746304e919d222cb45b184ff16893a4694f8e9123b54a7e592850516794a762858c42a5332f042828ba2a52f38345968979061e313a847c99f12f213fc4c54921a4e22482759d2991d66423c94b5299a53e4a7494c52a1833606ac0b1529f99de33fc27c8ca0a53b13bc2828caca5370f042fc5299998e13b468b529799ea13cc65452958a16248a949c46508ce2c72948c51116494a3e3618402a51b13d4590528b8b52190c3125289926a2bd41848b1aa45b12cc91684b8a50f18243028b68a50b199c2fa528396da1b2c8704b478aca158c5a340a387f6028a940c609164d49fe5b58609165149f6592860916c149ee0d5815ea4f3143c27a850b12d949de93b84fd0a2232b293bc97109f2263a93ac5b303f949ce36886cf171949c6938835524360c0c187894ca4e3486c5cc830512cd49be2078440a4db0ce454651998c6a4662935c3a324d30e0420452418c8a3802557c3072481198e1fd8662955b) (ReplayFast.packedGroup 6 0xb0c16f50b9972a0c544a44efd8c6a185c2e34deb8a36397a692c3370805302e301932e95d7146c8dc4871837e161a3b2d119194a142c67d42f385e6350c3198ce885e718bc3188cea83a321c46de41758ac6433203ac6350c2e01d4089c21b1b1d01d631a8aeb00ea020410b920280eb2bac30b807502ea0e8c08941758c6a11cc349920f0cd5044e31a861715d6156c03a847303a24cdc908839f004a044c1798520822718d430b869b03a21a4c06c851902ea044c99c866b231216bc11f924a83a307442d242f383a24dd203acaeb266e156c31a8617242201d41d18bdb0b8a1aec8b184b880eb349457590b9266e156c31a8617242201d42e286bd0d5e16c41798025265a06cc5c781b505f50bce31a8aeb0ab601d490786170b8a16c41e18d250a4a42e499b926f02e60bcc759929718163b949c48efc85e748442e285b1004a0f0c292812112a501d66928aeb21724cdc2ad86350c2e48441cf802500ea1aec2d785bd05e64cb40bc832110e606a499a42f38d5e1aec01285250eca3acc2bc83c5252e0bcc1d6921e8ecb485c11e93ca80eb18d430b921115d64cdc85c8d25073e0094292855b0b8e01d424c81790642109c94b8b8f26e237146f583c50f261d9203ac6350c2e48445759337217234941cf80250a4a2e3c9b88deb26963acc03a4deba33a355e3708239131b048c17e40758c6a185c9088aeb1a4a37ac85c9337073e00945c7817f023e01d2179c98d1a220c4c18a933080eb0e7c2928b8f26960f142bc86350c2e484413792970b8e0e4c03a879304c61d9422c866b243e355c4c682f3017a04ba90fd04520560f7477d40758af22e3c30b863505ee4f441208765086219ac03a9373131a34443038313243d4d2e24a933f8dc6485e0919376a03b4dc49c14deb8c6a185c9088aeb266e0e7c0ba80249a4b2bac2ad86170c6a34941d192169a4b2bac99b86350c2e48446f585c50d761af42d893690c6a185c6f585c50b621af435d920f242209bc57590b9266e009406c934b02ea031c08a8117078a15e428e8353267e43e4692901d1fde3edc804904520560c9c1e793dd27254da601280d902f2044c063534b81b21af435d8eb3022e05d40635347822a0bf299fcd11152a4d2c8044deb95d64cdc31a861724220e7c01280d90ab64da26abc5791d6614746888d57062237aa6abcd251aae4db299cc6b10d66031a99bc635074e4aba85cc55b0c2e18d415990b90df61a6c2e28431084e4f4c9cc4aeb8c6a185c5758217055e171c35a93c8a60316bc8cec6e10472492a692cd2524a93fce04381a095d718d430b8aeb0ab248449eb8bdb233a009407093670df52f6e2d883a10b892bae31a861724220e0c7f9920f231216bc3e1821d10d62bac5ed8353006e4c8a5edc1dd0a512bae1d5837f214e4efc1a982c9006e4c04938851d253e2e3c1a98bdb039a33bc5758a9497b714745c7824b047e021c2fc868b039a1d949ea80c917b549369d58c689fe74f6431a9395249933be6778ff306ce3ef2926c6350c2e4ed48c793d923d64dbc991824b047e016203acf5d1fde3fdc7db9009014201d287cd24d21f1355e6ab8b5c9bd737ac6ab8c6318fe18ac63752718a9e4d1a8c7c5cd0b8e16c41d54bdb95d62f6c8c74b8f924249c2575d135171e0c2c1888aed15d62b8c99b8ae4971f4ce49268307171e4cfa9dac6350c2e4abc02393b527b14f76188834315f14f6e624865318954f6631a861727754f5e31a83a9255d4f5693d8198a7a7069c01b53d185ee08fc2e393cf8d7a1abc17d53cd8b66083411a81fca79701a412b53c9a6464e12990c6cb26414f1e24084a2a76b155485386350df64ed435a80ff10d64d9a9e2c343126d1f0e30b8635231216bc11c93c1043a1f0a903c1a702bd067e903819ea78706bc19053c18dc217ea915c11b02cd2f269158bc8a77f0acc9c2536b87524daa9dec5b3041e171a692c311168d03fe02580fe9a23488c6888d24a77711dc9dcc66b0d254ede68286531a114ed60ed9323033a1bbc0d693b3881600da8cbc5b3232d4ec62498390a5c31b8c97053af81b20a7a9d6c271050508962b287a681bf089406f53ab989e13b463a472788b21c9a9d4c333148133b667684ef0a0a311287bc571020543c61fd90f684bf43c412f53a78742123425c47738dbe1dca8cbc635232d37163778dc4a74b0d0c1954dc5a6e237126f5cdeb188d4cd631a8b7b02f20672996c179266937162488dc4a5374cb494d519da33a102271bc04d0b8905065c3830d12ad04be71b8141025e3a8a8c7ccc7231e32a29d1c1ad06e14e660ce81a1273202ec0d6804b006e4e861c08024a73f10342d883810b954e7619a8a78a32f006c0119196a73718d437d86b905b94e6601181ad00b7016c01b53878d7e0b7a94cc6bb0b9548ae94c850b270d2f6e67b922b068e2f8c2b18bdaa72f06cc0b053958dde4c8a7b9c6c71ee54c8636a9320a7272ff43038bf0a7230694063538f898a358a9c6c4e909ca3aca9c5c40508712e3e5c7856317214e261e78eeaa61f10241905201a61e480467c4de38dde378a0bbc17706494e1e5ce8ba30a022eaa9c2c4770d35037e83c937f01bd49e637093710d8142769a5909c9bd749546248deb1fd549de1bf937ea08349e493b40df81be0b7a818d0311bee41029c1c6e30ee5363e6c785c6a703)))) (q (q (ReplayFast.packedGroup 6 0x515e06680cf1491515648788f901a6241a0bbc54f02ed260619c833514dd25664c08925062225627becd531ef9105ea2a8f7f082e3c62a2ac41b08263c5aa29c131021d51461bc8c26a89f115c38e53c5809604027b1c33b1ec540960ea85a29be307542cf4b73a78a24e2297c48116e614ba6f7c34b1bd135360b68d4c93eb0cec19989f491df23bc7184ded9bda37c46f74ee787ae0f2c7734ef59dea0f74812520589124812a26c1df06d9512e232858a9edb11fc27784a09ad735ac7b640b5815e02d25bfc6310c4d06365bf818ca82b18fc8394fab8d661af42fa4f3d855a5052712c60107ba38920c2cf3d030a3eaa9eac63527a93dae0c28f3a8a7714ec7b54e738d6639ca74bc549064134b66968e969d8b3b1430f8ece96f718ec5bd54498046008416454478c761712416c21326911d4631886c7090a0fec3a8882d0c45387e2ab83a31c3e0cb2a22c6310805510e24b9419108d088e31e83a9044551060428282a87f16cc107832ca87b084c13f543b85d63792a1cc581039550de627943586062eaaa19c1e5045d50c62828509124550be0ee859ea85b09441ba542b963e0c44621542988622112a13c23d04a550965a4831118d9508e01d8168a8430c44590541f944203444ed541d83b205a2a0dc6d706960cdc6b74a318c8628c445044cd899a0a9a29cc38d0a72103aa0cc1af063d505e188895ea82b085c31e8284a827085c31e85c6a823155c1d184b2a03b407401251b38c6a46ca82ac60520a9503e027805100aa3a72a06c6f903391c863908340a8171224a04c6e3023a138a9c4c6ef271142c62b18e008ac31b3c2b090b0807700ec043540780b60e0401b469789121a5aa02cd8d0aa21454a01c04b096542ee6fa847f217550061a582bd0651362e2428d8aa7ff04740b253fd8c7617329fdc0bb017e0c929a1c55909714bc61738fae91ff23fc482830b11f93cbe0c381811e5d45f61738b989f5f0a541184f6f8d624d0a3c6c5d5052a1e323a4c0ad0e911a7e3178f6f0dfe188c350869f22f93dbe43c83ff0d3a1c1a400c23904a91c162b1905f10024bc43824f418d8a100a799cf33030a06047a04f339e66061c7d74f6b9ed63c527b2cf651e153db678d8f6d03063de27b5cf7703063daa7b2cf6503063dba751c133028a052475153f9817a03e20fcc1f904d549a621392688e431c8415053f78d1e11e2426c33f10994fd636886cf173d4b469688cd2a7e70af41954df1827e06e46f68df0a7e30bc41b640b583ce02d29f7c02300420b243dc4de59bca041a9f6c06f050e39223eac7d5024d4fae1c383c89093174c3c787870c36182a3e4c5d50f920ee200ac8490772003c00a86548897115c2258584a2e718d48b953d98b5e4f629f4c17304a54f9e05c812695cb4f9c5c4831115c94f9e185830716154f9614d8684a7c304740b353df8bf64dc497c53dd84364cbe31a8d8ea5134dfc01280db05bd17ee2da83bf0bf53f762828a96870b18d410d9211210a171c17083850096036c0124f898d9a194c3824e118d760c841c784089b031afc35984e0945314a40d38d80880328a42004a338d660b7250dca1b11b528c6209867c945318f44dd4401945210021f5c3eb0bb128be1598a1e9453085c4dd4a098c9212ca200c4011411288e2249288943f074c509c35106d9100651a86cb27aa28cc9ee93df080248442e385cd0b4e1af42d785b121ce28bc33089d30c063f7418382d713d23e24025802501720bf417d8227067e176c6ac89038de621e2200d3df27aa28cc51a86010c2628bc20086bb0d7a16c48738a3113a618bc183831313d2240c50991091aa2286e19f932e9427284c27484f926f2288a200c613145e284c3008a3327ba172c9f28a29143618cc23192c90a0a4f8450f8401006e0e842044a2987261b2c196839f074e287c28291090dda214c42c87ed0de638c470885db14520ec41738a231b8a27a29f2c613145e16a451853e388c6493a9f0c4f90a0a288c50f848907520e84360937126fe27a418389d28e231c4437653dfa7aa28cc9ee8a350d961acc35790e70b8e172c4e986010c260e4c1838313142628bc4f486e3144613e41d891090dda216442886590de61fdc1f983f51c22177423585fd0d4e132a8b9c2b322e54f763228a30a7b3184c2e353d585664b0430b936ea7a7416412a53cb83b20db29e4c0af08923922746c6450d960dc419f88db10f21c8c74650e3a1c6188a9dec81310ea16143398704a76b2fa4645830316d11c660278718a757114c6a5437d889a0df41db4e4f8a96393a3e9c7ed0fa51d6e31b87e2890f18cc3ad40b38166121c26453958452176a9c9c2bb066a0caa80dc3d120354e262a586faa6ef034c25253738d7a1abc17e536d857e439a9b4c47f1ae735cc376533984ba09fa99ac63905621a52998c08505094cbe14d836ea55f18f470f85caa1eb07e413842a583ca0a9472850f3a1ea43ca611c28d1845209e0408826a3ff18d495751a3a3fe468a7d9c63f1f650cb631d832ca1ef152487b532d8a9e4cb2899c63d2779234e2a588d29bff014c6ff443d80a244ca0e4c0a5039110ee21e86f9087520be1738e5080270a2c8ef912d1bad001e3c1872f00ba001411640038262001c1eb81f10e2e004c001882ea42f01b46b151b988e610228c4c2210509458e02583aaa233) (q (ReplayFast.packedGroup 6 0x1722148c06d242e393425e802f23fa3c4a140c2910be20a02148c4bd00460f24140c37d1e2908ce05481452871030e17786c10f72030c324849a84633c7c1238f0e838f3c4c1bc8c26821b003c78380ad026604342e785d70baa3c8478f81b51e3a06b42628f0500da358c14492251e1d04360f2822f04661e0a03cc1e50efa39ac1178f2105121a24787403980723c6402a800f1e0e04cc22380ad045a3c2c174835d046608c43aa914700f2150c3b8829106360c5c0e581c705a61604140806d0c8e0a2c0864281831e1d8c82f87ab10ca0d3c14c8e008467003c783813303e208c60878107098a04446a2422d85d2079414a822b0f06467c0f891610016041a01cc2e9001e3c1c09980391e16079414a822b101e1e0c78281f1021e1314088c1af1e3900e6174800f1e0e0d7419f810500723c4c12282491e1e0db41168111279e296a116c0ab05160ba41ae81ff026609f4085825d0f2a1e443cb91470e861ed42968345062e0d3c0e382d310dd04460ff85c70c6a10bc23c403985d2003c783835d067e041401c93cf049202be1c981ff0b910146122836c8073003c122836d170e09241e78f1e801f014478f8011015e3c541208f0900723c6400781111e36166c9fe847683c70ba47814111801e3c4c0578f15034e3c44a2e82e90221003e00882451e1e090478480af1e2a069c7888281075a3c6c0a98f0305d2130c0074111898608cc3ab87d127564aaa086c2451e1d02be0d292ab1e0602bc3aa85430022069c78880511e3e091478782e906b60a8c78d813b0f1502be0d38f1103463c146a282e90221004678580af002208c478a4011a8ba3c2c0288f1f0baa043478d82811e260f3c1bc81a91e3a114c1dc87cf21f61f340f882eb045e00443e0410d9e16014478f81e31e260f940868f1506f2069c78881a9034a3c74781845305da1e320f1c0511e3e0eb43758f0b02a63c0c175810d1e2a17541ec84c3199a2eac65a8e7325f1043605782311e1502be78580511e3e35d479085d3015e0a040208f1b075a04a40a98f0305d6078c71383d90f063c540f8908123fa0dfc36f929b097a1aec35e810d0162392a0f1c0511e3e02bc1408f1b0dd63c2c79085d303c63c243c787870c3618320f1c0af05023c6c0288f1f1e163c842e9829704963c3c33a81e2815f014478f8f0b1e42174c14b8f13098202bc78d83e503c71bac3078823221605760f1822c815f3c842608f1300a23c7c785815d0a8a02bc1f08f190b36387423b454582ba1e4a260cf1300a23c7c78585d30cda19cc33a8f191e1e092c784878f0f0e186c1d98f1b0b3611ea1d9c3e50dd61832057c8491e1101460578f15034e014478840af8a8a093c7848227034e3c4414a82511e1e0b9c417835b0f06467c0f8853f0f2a13047908e43003a01a484882a102a63c6c05783b31e0513061278f09034e3c44417919f0f2a1e0c29f81f104a23c3c1ad82e7044e308c78c81a51e060a8c78d83b3820a04ec17b831b021e130482885951e39014612480511e1500e601c83b31f19144e4638f1685470a2c1ad82a31cee029c09b9153225a0a82151c29b02ba06a43c980691e3a007438183c31e4217842f882548467130c09d810e8463069c78881a5052a06a40d18f031e3a3c141768d4502221d5489690fb1cd63c241258f0f06b608c42e786690cda0a8a088cdd50bda12f478d9091003a0f02028c24f1e1220bc3c181f105ce068c0d285131caa3c12006c05105da00348b09195233e0044119400d801600340884eb588f63c6272acdd51e0509962248264815f3c64057856a9c4f0a5c17582308d13173c2ea86690d123c7a6a5c28b0e390a46037829122c132ee3dc8cba8f9339ac1278f088e67173c1ddc66d0cd10ede1b381ca86fb06d48f4400f8f923c2c09d83b7001e024404c828d021e3c840f8872f068239dc1be8f1907a6443c1dd43b78e661f32007c7c91e1604ec0078e77014e0d04394911f021d003e09d8d4b088e0f4c05783b7001e30526a5c13b1e320df4229810f1e3a1d540da912d03523c440858f0686fb13a46a58f130082092478f83d906fa0edc78b83771c4d1f2609d828905d63954735473383e2043a305c011045515ae1288f0e8a8b0924785403986f240642238039076e144e0d28f03035247a201cc0390fa21ccc3e7854520321f2473b85131e1e19ec2b5860a8f9302a4030456ba2ba111c02a80af1d6a069c8b0828b1e21144e1d98f1b05023c4c1bc9019088e092c78480390f92091478543b3a0325184a2d945f0766069478181a91e3a15f4a1e87570dd604ec2b58512a8bf4064223945f0775518680c844728b60edca2fc4c328bb0694781545b8f9a07c4a1ec1a9034e069478e8f1103463c0c6a282e90f814aae0d48f1ca0330f5c1e983cb1cee3e3678d82811e253ad60378f0d0baa44847854c278ba23c4c1e78eb5184d3b961258f0883d306b478241e383c607a41388f0c9d6b1f3c2a2860a89b33c841e084d91e3a06c43818f1099431c0c78e45938b26139a4c2c9851dca0f5c80c498587960f4477945038a06328495585110a1626124acc9591d6a0c4c1878c5c9d6b2c2c18a8b369a571c1c3658d2a89af18e4157943c89a7134c26b81f49be737cc75a81371f1937ce0a58df2a8b34dc44275457824a1b8c2705455a8aa515c4da80d11351) (ReplayFast.packedGroup 6 0x7d41a2880f0eaa07c400290fb0e5e0ee42e78fae802b02340278f0b00c23c542ea83dd002a0a547888093076a026688091b080c307d40304093834e06c478381311e0501860308f1700e2013c785808d0126469c1a0805d1e263c2400290810b9e19546ec828f1e1e09cc786409380e2013c78587292336447c6ae8f11036206b478187cb1e0901861c3804f1e1635d446382a72136173c0498f13005e0fa403087292216098478690a3092243d2049c42722f1023604980991e3a114c2278f151e2e0e1c04683e91e26109c23b91b908f1023604980991e3a114c78a808d0e52113c78b83872362018409c8027005e3c4c1538427186a11da04cc04f1e1606cc0da81a91e0602bc788408da21602640278f0b011a173c0ae408da23e024c0278f0b011a3c440318f1d036606a478180af9cde3c1a046c1a7036206b40da8f071e06351478e8717089e12f49f58f1680c7113c289404f809e018c783800f034a06dc73b4063809e023473b81331e06091478782491e3e04a41d68069003a018c7908675038e136478a4063811a39dc1208249009e04a41d68f1302923c6c0998f0303563c1403681b31e3a09140d88f111e1e02ac78480631e2a015422980af002617a41dd408d828a013a031c5f109a20f1a027c2ab223e042c7878247048a3c7c73b808d0522013c0318f111e3a1cbc8cd852d03c63c1c052835d039602dc119857b1e063c640d58f0500da11ec3458f2103e6115c8b041e3834a078c1a2410b821602ac05381099e0e003c73b408d8556447c17a81b1035a0ed47818d451e2a02340848f2105023522085c10b06ce0d6c78381a71e21042e155911f02161e543cb919b0a5a018c73b800f04823c1c78481cb05260a1c78a42938af6003c783829b076a3c441b682a11e3a1604149870d1e310a860d981af1e063514412429380aa003c78384530afe004c78d888100720554781428785ea0a1c2f88f21011a3c0c0d881b305250a1e11e80230785042e14d82f502160ecc78a837904b6179482c8f0d050e0a821bcc1eb0486352478f83791e410ece155911f076a3c4414582a082170aac88f82f5001e09247838f1f06f23c841d98f0d20c63c541da810b1e210ed60d881ad036a3c0c6a28e291e390aae394876d0f22018c73b800f048a3c1c78783670156072c2bd82aa87670a1c70742ab84923c7c1228f0f001e3c1c1b380ab055619b433d8eb486fb0ecc7894379851a0de2031c0631e3e091c1218f0f1e120d3e053834080c70d3c787823f1e1200b41dc8e4100c63c1c1ee81a51e2a3c0c2f8808d1e410d3e17a80a7106a46c41a08f1307e20f747848f1b1e2a38f42f891fd1e4213440468f0285eb08e417a8e77069e08fc1218f0f1e3e029c1be8729106a0ed48d8437d85ea0d3c1218f1f05223c7473b823f1e1e029c02782e5223e0a8c1a28f111e0e284c1ad80b71e06049408c895d110215b46a5434f85ea39dc11c82e51e1200b41be8f0f048e3c7c1dc8729223e0a8c1a743b980c60fa41dac3dd1e26420478a434f9e220bd4784837d1e1e091c78f8e77005a0b9488f83451e0e02941ae80b71c823c0c3978125023214b429f81cb0f1615ec1a74345834a068c78183451e090df617a8e77005a0b94053805d0e52447c151837d1e210a8e0d381b1035a3c1c1518f0286fb029c1ad828b0e410bd617a8f03011a46ac790434f8a463c6a17ac239001e3c1c1228f0f06ce35d40d893f105de0bd409281191e2221fc4ae8817110225841458f15076a44fa17fc56b1e3d0a460d981b503523c0c05b8f06828f06940a48f0682733c6c09c8147034a3c1a118c551097107d60a28f07034a06de09b8f0282233c0c0d281451e0d023604681a7035a06d47838f051e3a07d40368131046239da046cf11053202340078249048a3c1c78f8f0f02660d7c33a80ab05d20aa43ca9147068a3c143818110811b3c4473b81b700da0004005808d1e0a068c783813100ba1ca488f8824836f39dc09b8f11036e3c1c0d48ca0836f39dc7888299020a06e405b8f1f048e090c787815f06da3c241af9129036e196c4b041f5835a06d47828f1d00da07d4118c4570492091478f8f0f051a19d40558367225e374a0fac1b51e3a115c0d68f0500da39dc05281f3271e0a4478a41f3851a07cc11841b79cee02dc8948f1f08aa179478a40b79e220ba405b8f211cee02940db8f09005a1edc02e8f050e5206bc88f8f1d28a612f426292451e2906de05b8f211cee029478881f51e2a0f740db91b11e3a1ca40d7911f05470bfc78240b79cee029405b8f05035e0a4e6508f1083eb0a8c1728e77014a06e40828f110be208fc787836d02be454c1af8961225a150c18d86031bad06de05283dd098a114c686828b047e3c3a05bcf1103e602dc78a8455052502de0dc810502d606dc03681f31cee35d405b802303d6134c78483c90be644a40fa84510a723c5a05bc0b71e2207cc73b829308a23c5c1a78f09005a0ba43db43798cea0aa21a7c3871cee35d415182e51ad23c4c026908127424dc42f5938307810a8e0dc81051e2208fc787836d02be0d7c1748938852702dc03682e9087907ce3008e7701220a4c14c828d1e1a3c4478781f3034e06c40d681b51e0e3c0c7828d451e3a04c411f8f09005a01743db872905ca447c11e87171c5212f478a85eb23fa))) (q (ReplayFast.packedGroup 6 0x112478e81b51e2206cc78182ed03523c1c0d78d45004e160c09a801186ba3792000c0071e32009c00a80111e0e000473b805f1e2206c47818133036a3c742c081ad1a8a3c140278f0b05d61f2c6f2875506ce43ec787824b28663c2202fc0071e32009c00a80011cee002c0088f0700063c540278f0b00a60a54323852d00723c0c0d98f1d0b020d740e5812900be134403c83c080bf051c78d4039809e3c2c0038f19004e002c14a875c8017001c78c802700063c540278f0b00e201b404a8f171e0a0e1c0d581ad1e063c4400684bd078100060088f07000e3c64013804f1e1600e4036800100163c140d581ad1e063c44098805f103d00e60038f19004e00540278f0b1b6e0a5478881b1035a024c7818f0523621ca488f87ca8023001c78c8027009e3c2c00881a5034e39dc78190ef1e21009e05480ad021100562e780151cee000c78a80071e32013c78583c3078e231c00e837f071212f478b843b00d201c46a9812902363c0c6ff8f11035a06d478283011e3a14ac64a40158b9e000c78a80150786231c1bf8f171e2601c40178718802b013c785829504523c4404980990545000e0278f0b00063c0c0d88f11052a001c78c81a51e0e02b400a8e7707ae111c38785d71e42001c78c80031e06069478380ad03563c14036804f1e16014c0d88f11052a06cc78e80151cee0f5c3998264802b013c7858053000e3c640018f03034a3c1c056844703563c1403681b11e220a548b0919f22ba00540aa802700d20b9402087d51e2612f41e587de802b001c78c80031e06069478381b31e3a160478d85a3002a0f4c25f8971023632b200acf1b0006051c7814003800e3c64223804f1e16014c00a8f07015a000c2628f1d036a06bc7888f051a8a0a54176806d22c210f48cf8129026239dc013c04f1e161e4c7288f088007001c78c80151e0e02b422380271e2206b478280030266485a001c04f1e160a2478780271e22001c78c80151e0e111c05680031cee013c785824b1e120bac0864027800e3c6400a8f07088e02b40018e77009e3c2c14a800d0baa3c7c12780391e1100560038f19088e013c7858011034606a40d38e771e0a3c7478880a9098a1dd2003c02700ca3c3c0038e77009e3c2c00a8f0303623c444178ee4802b01840038e77001e009c0328f0f002a3c7c0278f0b020a0bac0b1824b1e120794117808d00f300740344061804e019478780151e3e001c73b804f1e16092c784882f03ca3c440d88f0305d608ac1178079052e173c0468f151e4200741e3868b04ea11ea013c0071cee003c783804f1e1635d43c181f10a7e009c781813300c21f2c1758f1d1e0a041c08781ad016212f42628f1105ee3c541ae83c707820c5c01183890e060b2c16485e71e41009e00a8f1f000e39dc0278f0b03623c440138f1b0136173c2ea808d1e2a00741e3811b00d1009e0278f0b000e39dc0328f0f04963c240f2877f08e2055403480270405026e3c1853f0f0e005478f80071cee003c783804f1e16026c1d6812905ce0d743c5409b8c3600541be8f1e80cb001c73b800f1e0e02ac00a8f1f009e3c2c04d847b0af602bc0948065016e042c788835f03961dc43a182e725e2180c18d410b825215ec0078f070156013c78581b1035a3c0c6a28367287502de094800f1e0e02ac3c1852d076d02be04d8479002a001c73b83ad0f264ff2046c5cf0baa023204dc66d00c902361e18f1480cb013c0038e77002a019414d825480cb003c78380ab009e3c2c144879302520d9c15487950f2e451c8cf852d0396018478e857f1e36055478182eb0c16041a030c1b505423c4200ac0071cee003c783804f1e16094478782890156001c73b824f1e12003c783804f1e1600540998f03036206ac0d980651e223c1478e919f00da018c6ae4015809e3c2c04d8f1d00c60184036800b1e0a06ac0d68f031e220054176808c8137026c0d98f02813706bc78281b51e22013c78582ed01360236883808c80c7114c0318f14811b013c78580070f9239da030c0071cee093c784804f1e16014c32391df03e243ec03280611e0501960278f0b03623c441738e6a80c3001c73b824f1e12013c7858053002a35140d6822d1e21005602787fb1e15001e0278f0b000e3c440d881ad01263c0c782801503e21f2a00ac0151e3e001c78881b51e3a024c0d681a71e0e02940328f1500c63c14036804f1e16014c39783411e120184323406388ae113c79080631e2d01860278f0b05120182032c0071e2206b4782806d034e3c1c05281b51e3a06c47818d450126005478f804f1e16114c2628e291a4e07c4787872f068209347844007802a3c7c0278f0b052a019478181ab036606947828f1d1e0e01b4052808d000e3c3c348835d015e1db40e5857b08f502be0278f0b00a6357c38e8f1708ae114c7908f1500c70e1c7214007811a019478181a51e0e02940d58f0500da06cc78e80151e3e0d7c00381cb0af611ec0278f0b052a014c33686870ef23c84a278790800f02340328f03034a3c1c05281ab1e0a01b40d98f1d009e3c2c14a80530eda14b438e800708a6173c0318f14811b0444032c1f5009e3c2c1768295011a0d1478380a500c902363aa90fb009e3c2c17680151e3e17f472880a71e1201861268f0e802b013c7858015014a3c1c0d281a3034e3c0c7828f1105da) (q (ReplayFast.packedGroup 6 0x4e2133c6b50dde3ecc5ab80690ad2099a266c45516d618cc86b8553166513165b6818b099a2c5c29c89d70ad6115c192893108aa2dac365856f098a435c5b284c1259115be2a8854916822d5c2848481019e35ca2b6c30d0c824964578456b88aa150229cc555285d13361928931062a2db2192c3250a722d3428c859f03be2c5c2b59355099915ae58b8b6d06162bc48e7811d20cd150693f8b6c8a732db429c8eb10daa0c940c5845516d6077c24d859f168213a45948b6d0c124444429885910a21c8c82f86d508aa2dac2a1854503220cfc1ba8709053615a43428b570dde435a29cc325031611545b58b6d0a72214c42c87230a822c5c0ef849b168249fc2a183510322151622b90d71e81150e37893e506e9150636a8b6d0a72214482f84df08aa2dac3838f7116ca190492c45398daa11545b58b2909f24442296d1111651144e46992691255111e2238a52864b0c9458b81df06ea0ab452944d98a0a1e62192c45516d6154c59986330aa22d04362854916ae15544eb833b10c6417c26f91451ee22d345b28325099b2bc41858b6c864b15445a0855316661334132418b88aa2dac19284590316134c26c81df1e6e2c5c22a8b6b0b3a13a428d8b2916da3dcc3048f590ce242dc26fc3431605136622c845516d60c942d044d383b637020c5c4591262062c5a085510b422db426c818b1682154422a8b6b1652118c59984570df618fc529418b88b211545b5818b0b3a0c962a984d31665062e498845908aa2dac27485131666154c2d081b916da2ca4365911110a61d143f684df019e12846c484a514a611f45ab83930c7e0c94221816b00e6062a289c45509a62daa26fc9d709b307748d444d388c62ca2266c4e908aa2dac28c8b2916da2d34304903d259913160278a52876b0ed446f44c38f86483a260c5111651126e2a88aea88af275c377916d160605b45ab44558892294a228c1d70a51113e2a991c888930abc31c8617009e4dba223c04f16c9111603a89d6887b13e44364105820a408a217c63d055a45aa20ec62f1aa110567578415172e0c445f7441586060c1c64843f1860e2f9a1f4c3e91a82194c6a143e98c8a192c69f43e58dbe138a1eec5a90ca6176a1ecc57702ed0f2610b92c10cd50eee6cb867c87730ee427c898287730ee427e850919390ee64b584ef12d90ede24585150ae243dc40e83810356137a1dad29d0b3d0ece15d833505b10e3e31a85c686fb0fec403862286f700ec0af437986962a0215ec2bd0ea50d7e2a68dc2868b15f46834131969a2c5c5818343239904b6098812c81a303340688a0486833ecc6e242ff8a16116c2b390ae85eb124444b88c706e2068c18042eda1b20ac643a87ad10061aa419542ab935e0ccc4d642a9866e2a02151d41902f90a8677184151dc10a5e6d18f9a806b00a401980351d710a5600d801f01f5054e0a982f680a3014417b429389f20ec436d90da8523154407784b50d7e1234247907905c10a3e3128d8506510a2631c9388850f50646bc42819042088403c418d866e063204ac2210df2025413ac62905c109ce9bf805b0d81099636f823921ba4d3c08e86bf036a1382130d0f9229508ce2b18bd4845f158c6b28530845b158c38288110b0d08ae6278bab06062cb2114c5d1098d087e280886c842b119433e4203871e10320fac63720d107ce31c8215240507c6244848d233907ae31c82b10d3507a69bf82e083c7172435e82e0838f0e9471941b78d4628aa0aec5b5077e17d20a5c6c31b05052631f8284828f0e0420741438aa2169209dc4631b0d04e60678a2a826b008400e80f8825f2b7c56984651561044651e80cd16dd043e9778d22821b1ac435f82fa82170ec42ee41099df63bfc3818eda820b26141f18eea816f18c41fd841d1b1502be5b2860316d502b67518df28157185c1c2409b8912504204cc5170f6102561d083a909624d8a049c62f2515023632186050cf901e631e85ca80cb15649164063843e03dc17040618c7e4d4a02fc6bd0d5e0be2027c63d042e4f6201cc12f0276052c0a1402796e60d1c1a5894e802b07ac65d401189ea140462f400fa2160dea006c5410e61002e0d6836c800f1784332400388f2154c23d4001809e3c2c0038f19004e00040068e77001e3c1c0058f1d036606d40d78f031e223c146a2829505da01b4001843d08b60042001c00b1e3a06cc781800d1cee003c78380031e2a04a409a80691e3600743e2400b801a39dc00080071e32009c0018f15009e3c2c224801502521e4c0348f09003a01041e18f130b9e0f840058e2f05fd00560038f19001a39dc0078f070b021124013804f1e16014c00a8f03036206ac7888f05052a01b4323852d06ba072a00ac0071e32112401380031e2a013c7858015035a3c4414a82ed0072173c1e388c7097a3c5c0388c14802b013c785800d1cee00541448f0f04963c240f28f05000e3c640078f070b0211240018f1505d61f2c3aa875721f6178c11785cf078e231c25e8f170a5615ba00acf0500da35140038f190892009c0278f0b05d610f2006c001000e3c6401380031e2a013c78583ed07c60fbc78d8f131e3e42048fe87c70b9e178425e84d11e3a3c84781806303ea0a5c006921703d23c42000c0071e3200042228f1708923c740018f15002a133478d4015809e3c2c0038f190002) (ReplayFast.packedGroup 6 0x19143178d868d230f0c4a942ed82da0bb2297c0d30a5d1a268f089c483cf079c0f28fde8d0f429c9e2467b8912237a33bc7ed1b1119d633a941f019e03345a246759316241406989348ce745bc4ed4669a6122d8a332cc1d0c06306a088c111134d061e7a088130d8a0e5423084ff112a162c0c38db48cb706fc6cf46559ad6193e3af864f13b60c544e4464f8ebe0c4c1878a108c9b318c3298c648c8f11cc34d46298ae2470a312d0cd237a157c8c5461d848e448413e461b95ca45a2307c6b309c518368868b428c170c4464145fd894a1fd41d945fb8fea0b622facb190be70c5449944cf899e06ac08145ed86864e4a2f4caed0a162b8a2f3c6b30d721afc87a45e385460c820bec0c502f917861a591cc8b470d2c8664595a84231121acc3592159160e30487108b03119c2318cd88aff037407680248a27152c28943dd8da60f722bec4ed211115ae31a91d88acf1b548f2454187aa3b9a296c4052885057636f815c89e3155c98144df8a2e502a260c6df0bf511f62a5892a88bf1224a024457a14e4d3222ac6cd18150ff636283fc88a718e49d644478c5e1a821f6c6c31eb10f9e19e88be87bf0ccc9d243db8a9a4e2a1e9c6e326650f3e1dc84f0879b18f48c84369858a489a1b2ccab0aca32da1a0c6c30d8e2d6a14ecf610fb50a6602490ce838b0f3ca2841318d6220da082c105130a0f6c1e983cd1dc50416082813107ce0f7c7744131a0220fb476f4105820a404a057c6af0d7a1ad440b405181de0262015c56b015e2c5c26f805116be02bc58b8b6d053200ac09892091b7a217439f885b0e6a159c45588ad216e0da433b858a82632db4015805116be478c6de40d7a56a087a015c0af162e01445af81bf13ae00ac03a8b6a8057111c0578b1700a22d7c1b280d702620714015413180a22d7c0578b1716da04c45a085010682372442c8723053a193c864868281af01445af80af162e2db40988b410a020d041b280d7166606fc4eb8dc910b61cd442c86f30d9a117c326863b0b0a294c22980810bb21a9c4fd436596da0d040288b5f02622d042808dc910b61cd422a402b915622b48b0874116da0d040288b5f015e2c5c0988b410a02372442d873500562ca423383950b162ccc52981c3037e18ec49889d708ae02045a6847f13f5035e6e488590e461b34319846518160d94342402b96da0d040288b5f015e2c5c0988b410a02372442987ed20c2127c2418b2910b61cd442c865908ce0fdc2c5802b038606fc06b445786822db40288b5f015e2c5c0988b410a023724594846714a6216c39a858b037e275c31e86cd21c2157c428905f0b9e0e4c1ca8b330102209c4fd88c708fa225c7098af0868319b42a041318cda2db493f8b6d00a22d7c9178457126219b402880af16da2d7c58b8dbd10a6214482f8b0302620ccc28b809b0681115e5b680af235107ae31e881882ef15946f440af965228a45b58b6d00a22d7c0578b4d0aca1b5487040af85322db405781eb13ae28a45b5845716ae12440bb44578d96014488243318c760cc21a0cb6b166618cc20186c316d907ae0bf8a2916d607ac3258b650dbe0d04599857d16ae12442a6852d0982040c5b686fd0e0605ac93f86ed10a639743d6817f08ae16bc36082b706562c0a2bec05116be158c260452d815e2db2260ca2916d601449418b5e868305fc72e8a2916d618cc5b686c324fe3d620f5c05116be28a45b584c116da1b0c1a08b330c6607ac91f8b2886831b2c057805116be2dac296885120be42c43838a5316ae12442a6831f080a2c0c1a58af11b8616bc1a044c1945213045b6881510aa2dac365852c898301445af8931037a28a45b58455a192162a1e4c3c922e511160b68d7a85330a6459442ff8c6a4ee214cc05116be142c5b642658c960eea0f5c17f1cb902be2af86cb00a22d7c5b6922f03d62c5c05784df00a22d7c86c887b0e6a21c422241eb84ca02bc0288b5f14a64cd40f5864108b2499a132c0af04ca2db45948b650c0201445af850b21b639140e8885b0c821cd490c8b33215e0a6426f8b168533116431b869884cb1804336805116be22ac45685cf16522db42858dbd10b61cd40e88e45053242bc17f85870c3a1d2210ac633042902be5b68b6b00a2412c5af405180a22db202bc6c514550146028893100ae130405740578366015a057c05112620c34578845504ca02bc2b7c66724b109960288931061a2bc402b855f08aa09945b5405180ae01442ba8b4c8adb06d40c8405180a22d04277845524fe11545b580570abe3914325844680a301440d4805684cb0744722833f0c960bdc11c8b6480a3146c02b937b0a360144578830b17622c5a028c56d029e146c2a880570abe115493f826506a20142132cb29162e15bc27c8b4d0dc612242718265210212ca2b7c1d1067e0d7467782f7048e3f122b6c51b00ae06cc0b145458a36430a298c16d25b913362aa90bc898b12046c48531064b032497942678b5e0cb20c5c35b107d015e22a8b6b031613142748b6d0d9615b4378862d0c66294c599855304ce2d3428a8b2924fe2d04888885310b21fb432c854509d241cc377805716ae0fdc6c48393019236bc2cd8c0484cf11545b5856d0c662ccc529832504ce13322b6cb6d064a24c422a8b6b0316131427492c916ca15ac6de88590e4615b433e41398d8a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16c434840c3802a18d4300815d073e0e9c9b89211004a1efc24a80c282bb047437180150c6a18042e286bb0d7a16c417d80c3878606d499e401580ea18d430086e1241e4b042d7804d002a0574061852320820a7c5ed924b04760904131841e853f057426140c3809a16bc370860101862f6c92593710476107c01286490afe227c14f40c3809a16bc3708601256e0eac28e8eb306fe377412082630f0a030c0b2415d8be2005690792c1009a16bc31a8601002a2ec40ae8bdb091237142039279270a01a411c8058802b483c960804d07460e7c9b88bb10a4a140c26a80148be3483c2d78601073e46720aec3ab0706149426085f102b913563c98262802b16bc30086e118564d7c00a84d505f932864b08313162921c64388c4894ef0cec53b4c9d8c620fec8db4bd58cd62f5264ac33914a1324e463918c99070cf40698056845315941144c5f8d2e137c6aa83c294ef29dc4ea4c3586224882605c311169529de53b89bc94df0d742c342ab8556302c19b8a6e984f1b2c6b74c238912139a1ecc49107b1050e28d81df028530760e783709837122c2a586938bc602ec19044c9892215dc9a24047808e0682263c05904bd107e3249278838b107c43a40b38aca1b0c431842b20be1fdc38d85671eda11fc6fa80b3098e132408390970389163e37c858f0d251b9e07b86e6982b155c1d284b509660e742bf43a58aae1234324857f074a12ea605c33b05552f5631b91c08be317c409283e49797500c25a44d58d7613549e04299853212e25d8c2390dc2180408e93df269e019c12b8b73834e01240af465b8676196a5b6c11905ed2dae18989a08c17182c5b04b659b9a31ca5afc57123a51b9e07180248cf30b1c9a3466f8aca1b0c33742298dce1bac069847f17021fac82f87f704523802337d3bd080619e4337925c9307260c500833d16112d5e5c3833915c5254e4a98a44969b0cec7a04b478926391a176ca15067a2c9a158c645042905d619b834b02ea158c0b682b0845f12040b682ed179608ba5a0c0c910090a4628d82909667157c1da46478c6e191a1dac4890aa20ed2594c3930cf7145433d43b58a2a0ed2176c33705d90d961b285630ad232b258bc0810ab60672581c34b20be1eac866855f27e605ac7274afd855a4fa48a4486f90de2e7257cc16d1af915b62b6853890ff29c443f8af893eb47b452249ad862625da184c6f9050905061848141189d24ae4fa892b17e1104e23c85a0845726b411542a1852e04dc1508e0b0826106c7434a71866a29c2578c0e90ab2076c28d81a10b4a46ec3e44aeb89fa324a545c239098249e24d6c9ad170e0c1c5844a5385360522515c3ad04ad281607a938683e31aec0f849fb835a069c45f8dcf086a50324ebc98523a10a5614a82e0935f0cf452249ad862238524c2c0d3019e248a4c1c3390676272a4b8cc4f06722cb23bac7751899254e19c8a829263217c625492b86660cdc50048bf88f2373a455c8ab115b0c4c183893a91574c2c57148818872020c00e840e90ff0cd452242838c7e0204141487186222c9a437c307163d219610982ad05c6096c389837490bf0c4401545f7989600ac1888cd0897b12f42fb485da5aa0852424c39d03ed20fe0789380906f44443048d4f0f8d0c2641b897906122eaa41bc30b062a24ea150c2a11d0520d61e88fe2905f16a482a40398a4200e2412c47f00ad208e110863d1b1d207e31d90688c1f1afc307476f83b20dd2018c0310edd206636b834b151513162b184c4902f1afc72f47678a961d9a408c5711b7d203e07a87c8829302040a44807868e2bf23fdc0f5270e4d0a3fac1331d591f7e2a8859c8fb718bc321867c8fab278418389ca8fa7270419e8a548fa30cdc4e145418a823bdc80d90268f9f03bc40245419c0a1504777437b83560dea3e6c63b0746155c71045fb867a17ea3e4c55909751f1e3198da4895302f4254829884d30a1413447c58a3240923e1cd110eae0c4492a47c1860e2ea23abcb470eae2d4a3dccd3b222633f23dbc63b1c0517ee9bb80d30bf506160c28d6c85df40ac81d83d52089030e177811d0932030a3dac16d24d91a7e322869e8f2b1b8c27189530d6e1afc3ca47ad80de01ac0388f508f33154425d47978c9212e23cad2e12039126637786c1092f126424b8024852f368c14b8f2908363e8205bc569016d1e4605f8e648f1f39949e285ca8f1b1e3419c833d14051e36585833b13991e2e19b833513b51de63bc8c4c8f0f144427c89928f071dfc2f9c5f312ca0c4c58c45f3862217ca3bfc9a719220c3c5b7477999a61dd61888b2a8edb4164129475f86222d723aed1f916b906161ae833f06b6061479547598eb20dba3abc56916911d5688b885f01251d262828501153d1d160bd857702051d0619a89ac85e30bc411e473f94da295c182891a833306ac0cc44bd897a410466384f712f11cce37c931e8e63154c23984388bef41044ca8cb50a1a345a21fc6b30d7a17da21cc43f1c7610e21f9c4ed21521f4c1f947298c66218a38ed4110d760cb238cc2c7053d1c5e36985630e111c162c28705102119de33b88528e231194342470f8c622252386c4890132145c26f857f06fe12ca381c3c326891bf62d7807885db158c17646db842e0abc95f856b28520a12358c57528ad1aa6317863116691a86317802a8d33) (ReplayFast.packedGroup 6 0x14f46658cbd199e43c464c4779845e004c2b781310c761be470881af1b8508be09887ff0c0208bc2e4453d8c0e1de484c8d34845f1bd431e863b0df2004c2b7853d045e1e4630186091982325c6648663197108be37580130ade1b8c361841f045e20349b886bf06fe46342af877919962cac65e8ccf193229c464e47798c0e34d46818ce525b634a2117cd6700964d5c3bc8cc5194e32f4606822f142d1de63038ad68a7b1be4009856f0aee370a098c779026214f406d80c28ef318042e380130ade04749e7815d09d214643bc85cd0d6a1b8c35e880d067e4be41c987910f86180c3048e5b194632e44778d2a8f87004c2b7841f224210bc3dccad70c0e2a923c8c6010b8e1ad486047798c021734033804b240d107e3bc8607083d1e1610e820d004900e63248038801b0034103475b83be22d232fc1b50b3d195628c811d27c205940ed86868bef18f48c445f18b92173435d90aa898718042e481e3089b16c42d986e6883f44545b342998c02171437a86f905310e162d783a9083d0bfe28587b8818f45442f840398afe37aa009c0390026031c3008635277218d43008bdb05fd047e2b985a0818f004c01c8635070a18045ed93d72422192417f802526e2113408f866b018e1a540d693d0889b180423984090afe1e043358695047e016447143d380b6238a1c2c6010c6a171c35a88e285ff18042d7919d05fb122428a86b0807301d431a86010db6004c17f801300ea130c32f86010c6a0f4c10e808b26de087431a81311452180411f824b070a0bf46fc86870bee1d6c01c844c85fb1af43578821023e0bf21c2c12507090bfe03a84c30c020bfa1e9c6010c6a173400980750986197c8c780410b8e04c43438dab070628a484083d30bee4f3c3ad81a71bda11322fbc1a5023206ac1e785210ca9130e30086e1241e16bc11c84c3073e17dc925475b83aa057a32fc60117a90e16371863508e60e0c1c2859110c20f0c8408a9c8bef4b0430086350bee1a6c8fb920f009a16bc3ab8dc510821cc22fbc6010b5e18d423983830eae0efc1e945f1924e0c545864431842e096a15fc35116d900561a88c1c8023004463684ef18c1004e31a8013002a04c63009211057e086c84285c705c216c43739162802b04c40098431002a38321c2c635070605742718df906fe1d5a00ac131002a004c2188607186a181c65041318c0218d4908813117b64f5c324857f26e2009408a80c7034613a41c24595837e423a0d1c1a302c50e1600a8013086201d41c286010c6a48440988bdb27ae009408a85f723461b2c36185950eb617c22fbc635055e085c13f912104a917c636186010f09165600a86350c0204c45ed93d726e2004c21880752422192401281150afe031c44f8c5f0d960e1436186070b2a0c445988b5d169611840bb8343160116566378a0b162a31fc62b8565067a11842f887a682630e1400a80130c6a18041c187d702623acc2ca4131823a50240ae81308b2b0054009843100ea197c2ca838513061b2c09482e506222c7c58e8b250f222c8405986310bed1e461c287c28b2b1b2c1c286c30c021e445008c43188e3124584811d0452165232fc65f070b180415f83848faf0054009843100ea14743e1c11d0d961804361865f13061e443adc311163a2c9c3ad941314891d6e9e7802b067e194c3ad479193061e16620878528262a0a3c2d3cf27b6312c19f875ba88a4c423abc6351bf21f5c2e3465f8c0e197c1888a77167e2cc44ea8b5d030e18c4015465f9416318c58a8c7f18ae0cf40c385f18c62321a218c6350c024efa13ec48926f1028630085cd0b8e0ea441040138c0218d4908933704d2047c300863500ea004c00a80a104fa109c0f08431043603f422687931bd911362268607125e0c444b0444d92ae0c4449142698c0209a2218c6010c6a363c31a86010b8e4f3c00986bd0d76030c03a80a104fa03f40d680c6884f19ac8b9427d87462354a084269804a20841cf8df8826342046fc40c38c0217341cf8b7a8143004c31a86010a4a0e8c2e286b50eb5004e31a86010186135428e85f1073e0e9c9b89211004a0454134801302ca058c12081a30262031a009c2690c02004c125888b0be20e9c1cf86010c6a4844012811504d2004c12082f700ea13549b883851de21e4406482170186147451781ff002a4c741c98eb3084e211c0da826b0cd609f475980a084fb40ac81b8feb1fde197c82340a18eae263c3e183110bfa2fea009c5f1074e18d426a8601073e030c28e9211004a04540b38013111618d40d393d0802709a410b80c30c6a135428e85f1074e0e7c3009211004a04540b39125002a4c74a07807526e20e147788791145e3acc33684270352211c0d393d104fa109c4238eb30a3a0d947db902b1eba40dc7fb900900da1134050801284fb1804303921f0eae0c4492a8c7e84d317c41d3839f0c0218d49088025022a4dc41c280c309aa147400a85c727aa1abc9e786790f0a091413481a702c509a631a860109aa0324445833f086209a413e8ab50c0e2afe98b8a82956b2b3455a88f1157d1e160d381668be3030c31a84d50a3a18049fe85c50d7a1abc8ff88210cf204541208167034e0bea26ac60117b60e8c3e685c50b6615fa061c0c3053f145c04d40c3802a047431a8601018605746fc839f074e48441e1879482bb)) (q (ReplayFast.packedGroup 6 0x180431a8bdb00260d4c1e9417b88a2030637580b7241e0ea4300863517b64b0443087d70182004c49040c1a582086c3eb817b0fae01d405b80c100261f5c30080b70b5e02cc90783530c6a2f6c0be873b006e4b041e088c9095611dc8ea888a82fb483c93587068183004c1a9920f0c0216bc0598dab258218d45ed86df0912145c935805b0fbe481425481ef059203046c0817d035235ac28948618422211e9bf881b8dce0b7a3efc4890a960a1a3ebc0b70c0216bc0598635277d1c1e245854b27860c7a332c6cb0e0d02de02780b70cca086c30087c3a58a16bc16e82e31466012c93b92848f6f086c3db47918abe116482d4779954a18bc5514757935e26c2332c6650d53004c4fa4665816e191e00986090c57492452a42699c622d6205bc04f258202dc13480130436453a134d2c1043609a22fdc3112349144e34489de89872e341888ae884d3004c05b822b00ea02dc00992c103fe483c1c98505098605ee18580c5860e290a05bd2c1002602dc1e480c5043621ba062c6eb016e4b0410d920f0c020acc445926908b245cc32081ff072601d431a80130cca17ec00984c3060e2c8492e8b24816f0f24907860100264b0431582b3111649a422c91730c82086c31a9211072601d4062817b04d2191c05b8ab70d860c1c4e7941b15f502de5df8bad178a02dc5de426994c20c1c59c925d167905ee96086010c6a4844907804d00ea125c0bd90a70bc609a2062d20f0c02222c9348075258201342d780130dbe144c0628a61060e2cf44e78afb02ea2cea315c3c90a0a4b040ff920f072601d431a80130c02086c159888b24d218ac2fdc647214e0e0c2f184c30bf60c1c8d245e38a92178a315d20f0c020acc44592692582086c28281ff072601d400984c30c5609a630082b32582483c0268635270a05ee3008635242209a424b817b108d19961e486df258207fc907804d072601d431a85af00261804908821b0566222c93480c50a26130c315c307149e29345208175135117ee2fd862b066e0cd44d4462b860e47c452645fb860e2902289c6010dbe4b04907804d0c8e0eac26093ef0482097ca0344c394b228fc4d582bb0bf5031630086ef092212649f782c90eae031442342ed802608aa11dc5af0c022f6c2e2924b04760bb225cc6070c062a92218c39f288d0f5605e80fa870b1aa401543698b5e37741bf924a8533122430085af06d24d7c14c43738f222b5a061c63b01850a6617692c5053208e426042ed87420e12059c3a3288d004e059801326da15bc114c8b50c064a02098c21b098502ce18981310452182430180b30c020bb41d183a1260232bc4b98c9706e60cd460443738c661b0c431905f0c66180c30486c31992396c920926124a2157c6608cb90a36144c3ef42ed826208a43048603059602cc00986c308620bb4430897306e60f5403242ed8ade32bc4b98e5b05da1de493083731982087410685510a362822218c6010c761354a2385af1cb104c611486090c0602cc009856f0c020c4c098897284530c4c114441f867a51121eac48d04fb123c3c2422990c209f400982290026218416580b307aa181c6678cb308620e8c64c841f0c62004c303865301661b0c90a8cc50ace21d42018335181910c600983d50c0e02cc1b9821715490f564308013016634f41ea83a319ca18c42188335186d10c666582cb0d86107c1d18ce5072610c4074855903b248540d08d3500e64d82218c3a30c022b5c79e82ad105210c21eac01310c20f5405940658a8a01921eac373042e2b5a1b9c6010b92173435d85b10b661be42bf84b884fb02cc0098601026208a63eb89a08263145c0fd827d0df22f6a059c0b310c2235400987c301670c4c05982290c12180c4308ca2816708a405983350c12180c1658c09009e21fa059c22910c204c405942cd88ca0dcc6a340b38c061b2c30482e51cb632bc66484ef08fe18bc0598cc10d860c442018c83189221d450a90ed032108a6189801310c208a419a833907aa0b3433243d580260f543038977154a2e0c62643d593422b5c5c18c88859b08a400988610262180482e822f0c7a085ca0985cd0b4e0e4c1668607198a32cc66790bf05aa2fd2166c6cb1a3611fc16683fc8453004c4308131045218ac00988ef0c0e0f542778cb287ab23bc30380130d9632cc667847f0b52206c64c863107a9206e009863b0aa6180440d8aa491df004c68d847f09de004c69e8ccb11de33941ca8b7e91df004c30085530c762b5c40dc81b282508a64308013045218ae6818607194d0f5636191f48453004c098905d10c20f5430380130d960b2c1728cc51966333c05982290c62285c5528c9901023cf420f43d5802604c482e86cb05ca180468d8d350aca02cc3168ad7042e17341c98ccb0c560f5485d4861802615ba098c0130ade04c443088d58c12180c9b68b26916b2d9c3038b2a90c3004c09887c38ade1f0c303936d16551f5e30389768f874db45b347b9855a45da098c313002615bc3dc8609026238223dcc013026215bc5b5860713591e463178ad48ef318bc3198ce28cab0cd453d422f866a29fa098c0130262085c2b787b90c0618245504131823a004c2b786e30c0204c437a863b0ffe08bc28c815d0b924adc32a8067101a4dc429ec37f0f2908be098863b0c5a0474009856f045e4f3c19f87790f22) (q (ReplayFast.packedGroup 6 0x86c03183a9074236c44d44b8d8c622a12507c46308492316317886c9187362456346578da2319c46188c518c61074920865727921f6a4ebcc6118ce318c62189cb88ce1f6a4a7c62f128318c462d4867941e2c52089c6350c2e044c49042ed92160c4c52142bd8c8608520e0c1c11c9104ae09590b914b204ae09580b7057a14844a789210f860fc437688590de6219c1768a6314ba07f418a882f128d0bb605b83f10dda214c3f6861705da0e4c98e902d14ba25046fa8a6292832ef41d88bc290cf0af449087c3129e04ac228894110cd114630b8450930b26144eb89ca96ff18c45dc494183fa0c5446b8941128e0adc23f8e0696f7100c4aec63114bd253e18582bc85db18d484242bda4e604ac05b86ed10a649cc36189210f860af45c58b8d172611fc2d48753056e439a15ec6c305da0c342d4895b12ba11fc15e894e963b185c95f49dd953206ec48449d386760ccc4ee4963867626aa4a4d1bf13a5195e2d48657272904ae0958a05124123fe32187c6897309fc142905927d104ae58e83f1016e1bb442c86f310a623fc0958a5b062a2422095c4b912420504361880501ee25245c98b95171a27f4417944503fa04ac5c44949924205043618315067625044a48947288a20bc49e81fd02570abc09548ff82820fc4185830d05da258c4ae85a90ca60a4a25cc4b911fd2dc65878b15105e2c625b6caad089b0cb42268e1e95332a644ef40639b620a0403c86bd00c5071e35f81c6823f152408f42cd8c2e0b320aec5af02b9107e363841e8ac313d42b04b6b88622dea26ac63b09a91f162ba87c48d3b00b4720452d8a9a14b2303c6f7273110c62d8843089e3123427840d78a02035a152c6e327bd014e02982a48527181c14941b78d3a06da59dc62f21c51c86361923e86fb18c41be408d8c5e0232143c491050d029e0538720877b1b1c1de4b3190de4ed23a4c74926f920be36c882e8387070c8ab4b258c2612a258ec7c312412ace0de8b90953327a40e188fc93a73cc44e9474995321d242858ab2961b184c2d7821b25c62c063f3804b0fc129d64da833714e92bee9f39119024d2bbe53e8337137d2b9e07a8e2295af16bc9024a0581ea28149a1821b26d52b5656a85090a0a255a56ac95b0a22310a566c6132589283618a8936940703d4502930c93fb2dc419b89de9037144440d47b78c261eda30ec61d17e60cdc50149f793ee2ffc19b8a0c93ef0cec19989fc8c3b0cec19989f68087010c01e861d04a504ae109812b2242084c0348252956b102460d4aa38d72235a3e1c61304364b043e14a7b94f621b240dc4f912b916de2db881a953b02dc1f64003a04a000c6f84a978a0a14444c44a7f8d7e13c40e34a7ba43a414a53bc6e720f20b8a538c5490aa6336a0e3c2c10dce071c9bf4a679fe21ef47f64a5986160c344b14a1b8c8a20ec43a8a1b0cfd273e9bf89ce891f1afc2478a33891a41ea50ac217055a096a507c339066a2ff2505cc95151d28268d08a4893eb03a42ac819a845f08bc52a49f393e6300458c49f386660ce458249d593820cdc53f421184220a524e7d289003e41ea4e3cc8d18b631ec64e8c8884f309e404349b183be369c4d6c1b102cd26a69bf907a843308646ad449b893626a24d0caed0a022b9a4c7c0d31ed9260628084ef169125ce19b8af892cb27bc18389d892c3343c24f494b96c214045a148efa2460cf419c8a0a91ab05a405c8166916b0cf450741f380f607ca104c9f3138d006e00d8209266122ae7b28f2f1ed63ea21f8c6cd07e1222e4de833714f521be4378307228121be5c9831115dd218615984e584b638f412c41038922040c18f81ab22f213923efca59066a28fa06fc0df0e0d1f5e35f93268e0f0b7417180f126fd1bae0da81b109c91b6e52d833314b11aa6186890a8c8f26049d48a4289af0c445c6411f83ae047a25cc30d062a277a14ac2c10529126e19b8a408183471c51f40b78c020304411849b097202dc55080c10c02208c304849b0c0e02dc56b449b818218049ee445189ae084c15793d287e31b3c3688bce826304c45da42ed86160c344b042298ae20ed2098c30b18ad030605b82ed018204c411443e1822e0572176c0b70026182430380c107e22d9a060c0c1016e004c30082af042e4f4c1e642cd8c721b6a098c0b7060e004c5d28603175103063548607016e294405b860700260c1c53340b7809e030409880b681830bb405b83e1059a126c05b80c100262bc445542cd818211443bc86c310fe0ffc391886320be191c05b860109520b3224dc0b707c21b0c06084510ef21d5c431905f0dd602dc3238013060e22ac0158b2b2596126a375c0c10c0202dc22884a90d861d5c3bc83ff0e46218c82f8647059b1b4436186eb060e00ac93e8b2b163a191446d833f0599191e060801314b9114605b920f07524b0422882110c0218d45ed884688a30304009822b08a21f5a289ca970c622a8a176c0c105d908de549833914a907f60fe830b061a25920fecdd1172d04c62d7821b02620ea41d0936326fe1b9c11b826d03f912a62d780b28183013c060447784364d22060c0b701820f8609887e707a7439c1e0c3a105821b9a1bdc37b060e4bfa1bdcaf30626252a060c0c10c8d05f62ac80e903b206841bd819a8183013c060417b9c4a37f476f83e11dd1030605b80c102f6) (ReplayFast.packedGroup 6 0x22d64338a430da202dc79f878d1306141437688590e460b344b488b490cf044c4168031148600443688113016e01d44338a830dd9219e28c86f1016e214c3f6882b10ce1e4426ccc67189a316c26c8c7a8f23214482f88590e46191496987910cf9219e40e85710922219c8bc912a90cf20744f992e710cd2a0e8a78a7f8a0a08aa53dc94f0d860c1c2018b0b16122c6452cc83b12d1290e01880110cf618f41d083b7081a288a45ac8b51631288e47189ef86a600da018c30b13de00c4546850b150527be18589ef0062476c3e7811293df00c413089d78a1608aa485c2610a02453a018c30b0da202dc0188b8d12160aac436490b822611dc0188b8d0da202dc0c4c64710d900c608980310f9e275c36880b70d861bb4485885280631b4405b89ef0da202dc376885b0e6a216439188530fda1d1c4eb8011022604a43c689830312288c79f839500621292511c78d13060624230863d0226145c506804f042e0b34477939f08ea023481a83fb18f506267b38b1280631bc4230908f084a06240184a0d8c7a4e224ebc113105a275a4f4cc511c6231524ebc6d1016e1bb442989d713d24a3a4f7c86d13d318c430d49d78da202dc37688530fda004408989d713ba27a47189159072a2c2c19a8bf293d32fe458849dd8c7a378a4ebd0c522692716318886c80230c2c00841f5954607d2216c2210859260631d82dd0d7a0b0c16085cb073e0e9c012442d885a37d24abc9570a0a13e459c4957964213bc58f457399e613e465341f38c6a185c0f9918e81b3260459c84f51679025612e875480231b4400880950ae6255c06c811319da02dc36186ed10a6242c32b8a8705563d024bdd43f182925a632287c692af255c1838b0e92af02dc008857312ae195c8d186d1087b10f411543a58c760e8ca0892a50749255e2b9804f0da20c1c115841510de2c3c32189218b520a4a2b9c113015615ca216cf6d0726032421680788e6318d430b921127ae2f6c01c4573812a00443688113016e0c1c58782cd089e468c5c68f9d10d9113e31a861708621cc420781d50ae6113a0fac639100a084c15781f501d64cc206cc2910225025600886d1022602dc06c809520a61b0c376885312160aac53d80ab0cad242e3f682211bc20b74171839305860b0406480eb004a12941cf89f9288a314204ac0d900221b4408980b701de018c04a82ab14f502ae055821b0d7a3bf224bc393050110b635e87dc82f30e8c3b3409580c623145c64063812a088403187dd274e0ea49bf40d980221b4405b9053060e08ac376885310b21fb43798a431216013c8a78b710c6a185c908885302261b0c57b8bdb288a15fc3e6861a8023044c23b8307022600440ed86d1016e2c3c58484f912ae0c54490863b00ea1054888885310b21fb43798b710b5e184c9ec94470862484410e8785072603647188f6102f2125c996842d1d2d255e1838b0f0da22c2427c8ae5062a24844a3c72525992516218907916d524f6322883692730d2c81943158aaa076c074851b254100463688113016e0c5400883070dda214c42c87ed0de6248423b890b9216290a490c477229d242e1158b0f2152085c0278393163a2dc218ad053016e044c36883150ab203a43768853274e242c1d18e1f04fa0192485c6c3080601d44a748fd89164c3a18ac6d1016e1bb442c86f3060e01d4502822b0c8e013c5b841138226242c85c41138226242c18a88fd127e141449d48fd92160c5449c811309d21b0c4ab809b127a25a447e833b12421f0c49d89470a16251433d83b7193a250a4abc90b062a4d440894315822614444858315170d242e185830d12ae242a4b4c4e9140624824afca9712ed255e185811315aa0c2c4af8921022613a44ab867b08be235c35992770fad255e18681131036255a4afc30d02260c2c4af850b12ad256e4bd84f912d1231653f82de87b718ec1cf83da84cf07fc13348b1a6fe0b723a2c3bf0d531494993445188c22cd2068d07f01a2256a079c0f301c22082095cdaf27420182089c113025642e20e0c04f042e18f425c412b822602dc46284510256497c49087c31162296a095c12b118a07042288745022602dc36189210f86296c354896316f6214a3a2c6350c2e48442a993370e6210c40128745081d22c64b18a2288a3114445841fd97262e5c88b862f0c861d5442c825d0e4636a413f41c386760ce44e241c1918a044c05b81e1038224843e18a5b12c6070c0fe821b089a149452c86171f8907f64b1895d1445070e54c89dd156624e20e0c113118a02dc49087c308a20704354885b0e6a070c19d81fd1445070e47e89e913de070c0a041c184262e5c5c9862f0d9a445c42c885b13ae1c8c39a844d03811aa66e486a8918b01d4458c9210f86044c05b86cb1b7a2164428872320be22c45068333118a2f9c1a19174916322c44598215172d296692f8a2390da0c543668946838324e445888b3172e2e440e08b8888a324843e184508d530c544a3444b867228fa10ac62f0c8a10748199241144619f2089c11314b10706232821528961a14225828d0381044e18581130d51195e3178a9282270c2c08941fd8c5e07f2089cbb1124202dc36881130dda214482f88590e461bcc42987ed1bc21f0c05b83931682195a4ebc6ed10b21c8c42987ed13ae37841c98b41968212925d8c9211353)))) (q (q (ReplayFast.packedGroup 6 0xe4c0f480c9056e21a443187ef0f56070c44a84a30a0a12045d0413183ea03060088031012a02dc09880c124be453c11581618a0a0fb2098c011012a02dc0988281229e29fc1ac413181ae18f401880510226146404a8011016e076c115914f082a141402782170c8a0d6433081fd06c63f1a018c1130156044c02880d700ea146404a80b702c200c408191eb229e186c7b0861707f629fc81c40d785c202540088113016e0c5431483dd033604c443680d7083d0f761708629062a02540288011022602dc3618221018a378417182dd07264adc85380c901d61afc0f493a10bc60f7413a842b10da1c6c64f93c7083f2ef427c8b9c87bb0214229431583ea0b8604a80510022044c05b82e10986453c36784ef062a0a041ac844f076d0c5604a914f0022130c23f84ef0d9e014408982e1016e076c18a80c100ea0ede92f886c862b30140648d7285c3025400880b70986453c30d86cf09de251c11540c18896296a04ac05102260a44089801100a20c5405b86c301820a7c33d83b705c2025441d861b045625a4398841485c318b42b842758c5e2dfa060c0110226014428d83a50182257418a82e1016e130c367843c8183044c0288011062a0b8405b84c301820d620e1cb8b13ca2ddc5df816d07bd035e2778a62818313e411540958386100a046ce1f065a0374076882080a302540088113011a01445e480c10226025404680c500220f7405b813110da035c36687c317b904c6055925e81af18ec06b886d07261a8c02b80c9043609d2060c113012a0234062801100a22982046c011016e04c4485808d06b20302207c5af0c26511a1acc161009e1054437862f246d023613080110c8e0584027841516ae21bc88b84671a9e0232098c0950022044c05b829f0262098426186cf09ea21b4317841502c20302098c3a30aae0b8432380e9104e4e9c3b3840e812b004404a8bc906b2025400880b70d86107c387895d085621b438d86a302622f045d9863f093d04c605b8011012a0d6420f870f12ba21b436686db0c7e1f0c098463f816e21b431f86cd072a00443e18ba48e1f02dc008809506b2107c1108de105c60e4c064872517821c3c5d947259bc20e4c00881130db618bc31880ab17711b6e05b886d01ae18fe3e192a6883f0984572914f0c62035c1ca822a86b30044089835907bb07a441686da86b3025400880b70c8e0f7420f8ae5009e0d64437883d10aa372220fc3dd1342140419c8b8a87bb2e4419c8aec8387070c3c68ae1083e277a04ac113016e02546c883dc8c531f0c1f8442d872636d21eec26115ca18c44eb83ec86b305840278415057a21ba04ac011022602dc17090c501d21b6c5e6807500c618f404a804f042e07f2170c19b0f9e0a060e18ae1067a277a0f4c9d313f9066e4b18a5a812b1b2c19c8ae915da13d42b2835903a1014607788c480230c2c0288011152101460898095018a014204ac30b012a00440898c59033601443e78c6503d231c428c810318f20a0431982cd19190a063e78c651bc2312c1c989f7256507a636880b709de1c94216419b812a004462c86d1022602dc640805104421f3c63285010dda214c3f681e90fba27dc35e82c1251e01e43198c8d108a114a06dc5010b150256089882d00a33a94008c30b002100c631b819a8023004404a81130062014406d828105c2195c54382ab0f860f7224bc5050ea90f7636880b70d8621b42828c4d1cb62804a0d8bf085c3044c0558094850302540fac4770225036e0898031012a031611080c501d6036c140839f11610316110863f05c2031435e92ac83d3032407580db092e1292062c22105c207a435e8fb280a3155c02840b58442260204ac03100221b4408980b7018a025432b80b523460a7c45a40b5818a00443688113016e431405a8519082a453c0fa9131045502d60898011218a031404a86570da202dc3238261043e453a04ac0c50062004408980b70d860a7c04a83dd0a320c1c20a914f13922c2402782170c5e1914282886f0cc23f6ca0d841d0eaa02d496443dd8da2098420a890b009e08ac376886f079b119c42c87230fb50256089801100620a7c06286d1016e025428c8307082a453c58481f522610256089801100620a7c06284151216013c10b886f012a0a0a0fac62f0f2103160b080c4833714642a984730c52220484a4161809e085c15783cd0c2e4f4a018c30b03ea2a1405b8867125607d43688aad00621b0c431905f07fe1c8c379819b0f86271c4b488db05ce0f746244031802200c4433811303ea0584155419b802200c408985190205058628c81db0aaa039c419819b007606ac0b0492b822602ac433c30b03ea24ac8d18867016e29ea495c30b10ce02dc53d8113002200c40fa8867218a2ab428c86d1016e282411b87910dda14144a94867861601d40fa80b710ce2e348d186d1116b2a0c436486782261cc401841f5861607d22b8c67b0e76288a0faca430022044c01885190d8615c44338221020607d44a7840310d221d43f78de120fa0b7417184d922c61acc1bf92cb223907d6018811310ce11dc0fa48678ae2290c36880b7229e2b9411585051389187610b80788ae3290c00881130062146436880b710ce22d408189f91256187428286ed016e214c42c87ed0e4625a426c41038a9215c408148b5916a219c01881f50225) (q (ReplayFast.packedGroup 6 0x8ac28e821104360b7417182c1029e055c432826f06ea091400180a50396350c66886051a7d0846067824f091d070e6788d1f203e3422067c0cf04361ffc16e825705821f0c11e40cf80ba180410d87ff05ba1ae410889910386112c40f8aad019e09d466844538b6a178a225c21b05c608443f0801d160201744c880c90ffe180428f8b0d1bbe0f1431d8475020a32c46528cd108874fd49b4421184360b8c064860100ba08644e7844313622e0c2748aef087e08421f8c3f110d9110e10d8219139e0b8c064860100ba08ac21f844315de0842221c2ad0bed033e13a80cf17d909d657783ec84232ab41f68d1f1a1211fc13a409d8886102a02ec09d00ba05ee3c9817a81f7008400e80fa80bb017404e83cf04221f0c10d87e726da1f840258ddf0c76509c05b82e78d8636f442988590e46112a12ac8530fda21542528a7510d1027602e809d08a60b9c16e87ff05821f0c001823d04a9000e17382e302b6053c09480b706aa0b2c12282ad04da072c75980031b4d0b9e09480b706aa0b2c12582411b323acc28e8fed042618a480582e70a0118a67f690a50362299c1758fa48a0342945334453813a114c247c2e302ae50b2229c24f013b086c16e87ff058202743e1843d847a095a04ec21b05c603ac02e80b70d8602740ef8eb3087a1f0c4e78dbd10a62164391843f06de112e14d82ad155a100c44589d50c8619fa21fc63b073e377a21ec09d04360b7416087ff06d61f0ca13409d80ba086c17180eb05ba1ae4165863f1b32369c4d8881f0362179c27480850f86091c23c833f0af604a41aa8667023e0f1c205843d013a140436d81e51a5a0bac18b87bd0f423b4c768910b0ef910f605b90bf216d027604e8317087a0bac21f802d03ca0814238872b091d10fe7c98f8f0c3e3e4221ec629005a00343f28e411e7502763a1853f0ee21cbc04e844a80bb017410d82dd05c61af421e87e10096172221ec21b05c6032416e82c105861af435f805d01d617246c793a124ee1be431d8693087a056c0ab83710cbe11d4759857908a63444177443d85ba0b043ff8257047a079e3338faa800706d400141cb9f4a3fb41758a66814b199c21f409d8396029404f809d1d16187c740405d8c02086c16e87ff05c60adc02e87e10a420f3c57d803d161a079c33083e91f4e04dc77f41e792f2269c4ca898b13461b6423f83b10d8a16a432183ea80bb086c3ff82dd05820b8c309805d06ea055ca13405d86aa0b2c094831d0f4611c410c82dd05820b8c1288247055a09ac041805d02b2077c75981e680bb0d541658129063a14fc39787430ee21e8c23886c90af6369c0d681b1087a01743f2802d1e5a3d2c7a687bb1e491b26759851d03cf0fa43308fdb1dfe079c01682048c7f14744d683708bef0b8c07580c5010a17da229ccb519521b24663400f801e18fc1c085010db6079418e87a30f4211c488f82050066114a36dcebd1d86187c75b463f8ae2178c01a849f03ca08143f9831c893f3aec75f83cb1d71003e24f831d005200b43d08f251e9a003c7a545e38bc63b32314cfc907ae3f2a170ccc505c2285a2f1cec707963b222dbc1b102bd16d62da83e307ae3f822dac8351fc915c67418e8907963a122a0c47b078e0412280cec51d9505ee171803d0fc1029605281ca812305ec2a0405d863a1e8429f910b0e5e390402e87e501223ce47918e751e75130e09b84c31d3513ee3fa8e9a81530c7429f872f00ba1f940548f5b07a23d5a261c3e307a23e7a24fc31d0a7e1cbc247ce4108971f94225443d863a1e8488f843d08a6027c0e5425f84be0dba22ac04b009a0b8a229ce791cfe1f2c73d444b9e8e0f5c7a1443d9d2a3aa43e58ea688531e4c03480f705c5107e32283ba873b16fc2cd859106ea0dc41268db105ba1afc35e82c1035a29dc72783910852102a0fbc1f70a1a13cc4ca41f7933e13ec68b41c78aae123c0fb84b5073a038c0e3907a87bb123c3f3821b03ea12cc37c8dde821f4bbc08743638d7a16d42db4359920a2534a0d8954862b0e5497642ff88c233aa087cd150ad2043a170cc0d175205d465e4281a5ca1a1213acd9100ae3422115c22b196232942758cc2845708ac80b84ed1a2508ae79a8cfa83fb499406282f283eb170c1e082dc819f28ec68489a5019e1b140f4926515de30f444a8af9072a34bc538833119d1018e6f084af00c507a66f082211601070e15688050426010c3f041b7a2260bfc65340318c5e00c20cdc82126e2371a022ce1f0746155c31d93a724de01143cb943f010504c62d4865323e612fc2ec4113891623f41c0832081831b343678c6e81571b3c4904031836e21b2008c0c10062004408980ab03362eda055c0c1002204c40188b9501ae27b419d8113052202ac3e18bc517d62e9c5f2850508a904c60088031022604c4060819b818a29a2098c01100622e5406b89ed17be044c5db80c1037e04c453441038d9e040a098c0b70f9e2f1428081311b92013c5f2413190b61cd48478ba6820713d443640d78062044c23b8ea4818300c4752409586b619fa028c6450ca62f9a018c0110062044c05b86c3018204c402880c50336497c201809480a304c400880b70d8601440cd8b7b012b214c6de8095002229842828a5c80a30044018827502620304028811301ae146404a86c30442378408182e305ba) (ReplayFast.packedGroup 6 0x1c02586b9235a0b7c07a8525024d012e003800301ce088431e8de120fa0b8c16e870706fe1acc37d81970095039e07381cf000d039e1ba800701be0074010800320fa05ec4a280f101ce4d240af8279033103c60038a05000603c411e417b8fce001c06f85b1000628140738525049a439c21f86b30fae055c2e593a31b7503c636f874480970dc40d881b509cd001e0788006801f06942c94007a6da001c18b82b3001d00d62618034801f086c003800300960b7435986bf05c60dd406781a5001e164a025c007000605ec1b5804b0a3248aa025c00702f60dac0c182e305ba1af435980030096207c2e586f908f24dd20c1c0030a2a071c28a8551005d05ee00381d706e1027637b86ef0dea00dca03809c800f001c078c6b921cd02263e882a913fd003e007804905b6082c07885df0bd60962007c25b0bca094a003c0070112003c10d843f07850226044800721ce000c35f86b30d5208640a8c9cf043610fa044c00704361132007c7b7000f4db4514817b05360ab40f2800f000e086c463800306aa0b8c16e820502ae18046ef8aad0df20a1c044811b03a60dc40b3833f09d2054417081cb0cfe20e482f8d2a82a32ab40a883e91a5621e4391867f19d6342c4ea8a3d030e34ea044c7e1003a0f0a003c21b000612246c881e5001e231c0bd82ad01120a6c514847506aa0b8c16e820518361af40ab8601048e001c10884e909a22db40c182e1039619fc41e884310aa1cd46de81f7198e25e46d68ef88307054415083e904560a541758ece82a31b0c3658dbd10a62164391815113aa21b20a8c68508ce118c2008d25182d003e0f2823d03ea05ec1568089053628a40018601049a091c17182dd20fa032435981f90d522ab40c1855f04c60e4c00781e309d205420f1c25503ee334c1408cc6801f000c16e86b30d520b8c0c18667035e2ab416080eb2512078c23a83550596003c0a8c11b09c5003e09480c909d2054412a800f15b9095636182551b79098e171907d05ba1acc0c182c101d64a2435e82632761060e0c184e684c715dc20541f583ca05ec0fa823d8436081616e8257058208f20fac003049a0b8c16e83dd03ea03dc35986bd095a4dfc9d8840b099e15dc61141e5800607941df820504360b8c8b18acc840b0d8c90282c3058229da0f2ca290c26086c0f382dc83c742340d284e28307054426e417b8fce439c16082db04a608f487382db0c26096a0abc45524ed04b637790a30dee1ab435b859121fe139c0d5819c824f2b9c2818262823f155434785751d1d00be9fb85a4805b00b401783d107c64002016cffd1daa0f5c7fd40018a7637ec1e88f33000200b40c18f6881e31dcc5a38024815b105c7be8f7a805b3dd41e88f76800702b4016800305c6092c1ba81d90f2502b6016800301ce03c40344077836a27ea016c02d000601dc0ee85550322047c29080f526c901de0f2851c805b000c03b802d073e037a016c21b00ee000c50192b7040a00b43ff87c3047a28aa016c077000600b42e1839f0e0d00b600182050ada029403b84550c0205ec23a8a030b7e170c85383ab0ffe0b8c093837f019202b4016897912d6110c4b6402d84c605fc1aa815701523bcc7d1802d025a301c7e140ad80ee000c50182050ffe429c09382e30ada02941318c07015901de03b8003043617240f185b30b6220fa03bc003040a4db4001880f04de133475982630ffa000c06f801d00462bec407826f099a3acc0bd817f04ea086c3098ddf284e09ec33081cb1dfe408481f8fa71ebe04dc03b4275800609bc266817b0c261502137c0030ada000c4078eb304c605ec3fe8474840b039ca0e41f799a6326c2328cc682f701d4001411f83b2039c0bd402f9dae0f2c76c400380063644214802e815302a44ce846312f900be001821b05ba0b8c1e082050006154410d82dd0d721bec14b825704a61a34333820503ee086c3ff800305c603dc16e82c1108e0a5c1298319063a047c15385510d721bec12b868d0c02020c35f88df09d20ddc316826f0d7a1acc6c88afb093a0b2c2ff844d054e0d5401782e704e900be1f4802f181e286465a8d4d197d0c7614b821b00060b7412b82e301ee1afc16088470d7a0e4430983c6854310ec5dd82a112990c6614b821b040a000c2a882dd0d721bec12b86bf11be0e7456683c6852f081410d82dd0d7a0a5c18bc1d706e90a5e12385c8852b08ac09b891a84570a5c55842058006086c16e82e30782086c16e86bd0d7e000c102821189661be42e54205800607966c88522806b386c10884fa805f114c017849f0ae2079401a82050eee1dec29f854706320bac74d8ea108360e6a108c1331c323a72017c453098600ba052c0a5097907de00182210c7a0b7416093ad05ba0b8c07b86bd065a02120e5d0bf209d02a6230846712fd029682081f6813f155c220402f863a14fc397809f01521f9401782eb1e4d000e001821b014a14a438982e2814b029410d82950ffe000c159825b0c2a509a025c04b07a9055e7608fd507ae3f42052c003014a055c12581d306e902960528003265e072c16d90e68397074c0bdc5b706e1055e17181570a51033e16e82c1284d029630b8002813f1ef418b853f0e5e1f947a783e31ea5017604f88ba8007033c0bd80cf00ba02946cc82511706000c56e40a5819e04a402e83550596))) (q (ReplayFast.packedGroup 6 0x142c5ae41fd83fa0c1c5e9850b174107f65a9850b164507e6015830717be142c5d34029955a001c05b802903ef1f4c1f6402980522ab400380b703fa36f40fc8853155a07dc94741fd80220d5400380b71b7a216439181fd08020ac44df41fd90a64a3c0fac85120be2164391833d1122223c0fa41ed867a293a014c0b7000e00a436587d300ab2ab44364029955a00441aa8007016e07b49ec8acd072636f4365885310b221443a386590e46417c94784210eae00a40fb89b2805320dc23184250b061a141fb802900aa0a343c4833d03eb085401541ed802202dc0038355155a36f442c87230de6214c41586cb10da07d40fe81ed165208044db89bd105e26fa100c33d005628c452841fd83ee07e64f189cc83ef0cf452341f5935e1f520f6c6ed10b21c8c32c88530e8e20dc23183f70d0a1094014828d0f120cf401587db14a107a65e6830703cf4c1c285928c83cb1e1c65984fd12ed071e0e3815083c733b41888956839f30446fa8c12839305443198fdc838f12946fa89b701a6292a0ddcd0319e60ec4653419992be2a5c2848ca6832f144c2828ab6832b13dc56d4183944e30940ba8bd082f72464317891682f3208424c415b98ae318c6248c770f3e31fa0acc517096d055e32183fb1675054655c8633155105160b6848506f904ce32181bd026501160bc8044828315449d34137956218cc56f413390ba512a08fc11f14220cdc601412799ea34141d88ca8800f4db4003411f86760ccc4ff40fb847e090c34a40f7836a213a075c57309de141465940e38fb643a48ad40df92263624487408b918e11f41e18d55078d00b64b3802d1421018e64783331879003e30b918e801b13a440480a4800f086c00680630aaa4e6c00680df0046038c330800d0006035c1a980630af642741f48a05043611dc17182dd0d7e1acc003835301ae427448d81411576003c28385212019001e10d8fcf05c611dc0bf863d000e4eb476e81951f7e05140e4400f81ae42741a981410aaa2aec48d8507201a03ac7df800f0e26166c1bf808a81d704cc0a28f971dba05cc0d581a50339038e873800d01be184c35e80e306fe4b8a071c61303cd018e00680df001a01d403140cfa13e3402031c06307160dfc06792e28153240c7b84063819e000c1a9800d01ae018c0548fab21cd033e031800d0c26000c06b8353015342741f48a0508ee1494281900c800b0804002820680c7003406f800d00ea0034054837f0ff60e24067800306a6035c330909d077e49c403140cf870e037a054c00306a6033c01b800d0ffa02a2067c00d08ee003400180a901be035c1c087fb213a199c31b83530a4a140c71c90728153003423b800d00ea000c00680a91406140c23a8141000e000c1a980cf018b004484e40a9801a281429240279dea0fbc6fb8eec801b009c00682190426031431e944111ae0b04138408b9dba3ffc1f1900680c7147475985791a22402201ac8290ed90036006821b0c2e4cba006c02704320544013800d0522000c155835304360b8c16e86b30d7a00440fe909d006a19841f48e3f10c6417c6ac8ad8806b2b34309916306fe4a12006c21b05ba1af477e800d05ba0b0401382e301d600d4001835300c6427456f8aa7011610fc944408b88ea41343a49004801b0b7435e8efd004e0b8c0ac815b05ba0b04075800306a60b2c031909d15be00343db8126801b11d4045800d006741340fb400d9f763f347aa8ed90d3a00cc00640638006004201acd91004d00b60de81bb1909009e00387e7004e00b4001835301f6086c16e8b01163a1afc3598acd078600443309327213a0fa41e7900c804f1f9c01a802d004e148410d907d05ba1f8458086b3003a2b341e1800e806b1f9c016800306a6086c16e87e116021af48ff8acd0b9619843168011213a0fa471f8fbf1dba05141ac402d805a235c10988050152018c016c027005a00d440b82de806b00b4013855101c600d41e984b2819f401476d83d7200500d635f8a32805b1f9c013855100060d4c257802d0b36449404e88c904362b3415a80ce805b009c2a8800306a600b4008909d03da2322016c0270a2a4f9c25784a701ee038c2a8800304361134566882105ba4dfc08f8c1b070e11e4008802d006a25e208fc3c7023d00b60168c210b41009e01381e9004e235c10988050152018c013c027026e001c00180110a06246c1a981e1213a3b6c0a28fbc826f009c2924035806a0502013c7e70436009c05482dc804f086c01382e3095e2c72096cf9502663eea013c21b05c60b7401380a98d7a1afc1e08210804f001c17184ad095e0b7435f82c11b6229dc35e80f7000600441968c29159a11d4330852307d204dc0a08353002207840168387054208ac09680270152401a096c2e9025904de26784d1023d04b6096814502663a62096cf8b026e3aaa016c353005a00d40134127856a509a08fc40b072103d669c85651a3d03c6296802481cf45dc156819103ba155499181ad036a06746dd84350b4101de5628ad314da1b740bb40598da6099201ec46510f9001e3c98069007a0b8a001c0070006439c10d87e720fa1acc35e87130f02056c0a784e302ae50b42e4404b8a4a138a003d36d000e000c02581dd0ada45dc03b86b905ba15d411f8e8f025a016203bc0070006012c0c891772646047c03b404b8006) (q (ReplayFast.packedGroup 6 0x31bc629816527c5017e003800d00be066c0ad81d1818202dc0f181b6838f405401541b7841221b202fc2cd00bd056e02f8007001a00a405b8209059a066c1f69359036e056c28280c6836f017c0068029000e056c706419b870a0c440cd89411919066e319862f18b1065e361840310a64ad4376416598e618cc629415b8c7a09e403c92b70d0e023c41493ac82a7431c7da40e18dc6152413184cf16bd017e02f800d000e468c05b80c712b203840a5c5051c190386365886d234a18c491840d782b6321a060c6cf0d9a302c060405f801a001c8d180b701ae4d64158805f0c6a465c0078617163a010412b82f1000e1a1c31a800f0082481a06bc05f067e003400391a3016e035c55683ed01c21ba455686c31add038606785050395035e00680070052035c0f18b1d000e1a1c02f8635232e0cfc05b800f0c2e010412b82f102ca057c2cd91b30c8242da06bc2791df9017e0068007005202dc02f810d01ae4d640704119a3460fb2086c1e301c31b2c55691a310d9035e08e8519021a1ac202fcb1d001a001c8d18029016e0e4c06b8aad00be0474086829109d20fb206bc0291dfa04649e7408f823a14640b2405f83c61b2c37688530fda468c0e3886c801b0994156808f09d2099402f807501ae00a405b8aad04da052c2ac81d1208200343d883a9074203849b8935b0336208493a86f52389052e0db87650a06076474640d788f2133202fc265055a099404784e90052001c0cb80d703da07f40a5904103ca15bc15086f703ea017c19f81530396142c28890a1133507d624483a1267e066a0f2c2b304c9066e1d483a10335052e047826509d200a415f811903a609140b3405f8be2091c7b7805f0421050e24484df023a0f0c0ae83a10421035e0cb82650536023c2748029000e02dc36185510286084c159856f155a0a8406b81e5029621f423181ca832f099414d808f000e02dc0cb81f504de25d415482b3033109be003808f03ea065c132829b016e09bc3b282a9056606da137c08f032e09942748029000e02dc0ef826f19e20acc74680ea855319140a5426f83be09e40e093e10d0e09442e441d181d20764a1181d084cb00a41a8836e83af075c50941fd9556142c28941d18ab247ea047c1fd055a0aa403a80290ade0aa403a8aad000e02dc1328075155a1b2c1f68191067e077437681d1216e21642af87231d1e11642a1808f04dd0af686a8dbc8287050c1598478855307f41568007052e02dc15482b1955a0fb2154c2b303fb00a414a81fc852f126c19e8740852b184c40041fd805207f431e827f050a44841298a1f02e507f60fe807522ee2ab414b41fd852a001c05b86cb27aa2ab40fe886c854312243d88bcb05410a9e6c6845f09121454150c135267e03e214bc007016e09963618dbd10a62164391840304ca08ba073c0e704a50a5631e827f050a4484414825284b7096c8c780410b990a468409408851b18d430b938483fb07f43e9428784e209fa13cc11d0a320572131c549102107060ef8519023a058a0a9c6c3184d039e0a9836c81af256c2888aea805300a406b80e70c7a00a402782ad0ede12e2005c2ad0382076400589f481cf00a400380b701ce098c14382790fbe4af41f6428781ce098c5e4800704c61f7c95e8a9c84c700a40738007016e0c34183828700ea08ac18386d10d861bb44298263234a08bc2014287800e039c01483070da2035c05b93d514aa3a44131c6ed10b21c8c13142798bd22f3418990c5155e142c49d422b83ce431494a892c81cf00a406b822b01ae1bd40734221844229aa13acc37185a30c432990b084df00ac19a8c3a84d319b4212923921bd09961328335273a195453e82bd14e509960158a4f148e0af452842638056293c1588a4684ab0ab489e424d87262b3211ecb59166a2d0c11e802a81e7156403c80f3255d090e1348b42847b4aec1928d888457077499186b50b96359c303421984322952110c63314bd086e19e89aa83eb1d5c28281f4843318cc523421384261d5a0fec1fd06de0cfc8194029802200a431e9149085e013c102c2ad006907de5a18d8916b100a600893d5005107d6524833d136900a60fa8029000e07dc306911b0a0a1f020fbc1f5155a00a400380b703ee08148f686c30a0a0c1c2018bad14b22f12102c757067a14144da41f783ea2ab40148011000e02dc01586cb03ee1d5c2828a4883ef1b0c2018a1a83eb2ab400380b703ee00445568355000e02dc54e875703fa07d419e89b30d9624f20fac6cb0dda08140fa89cc840b24f40fe402980224f54014420197c2142c5d441f98a162caa014c0070c5600a45568011000e02dc1028201000e00a427480b700222ab410281ed03f2108c46983a1156908162748219043608141109187060e08ac27c8b9a84571b0c201830710ea2ebc599924084431b0c01584030d96286a10dc42311a649ac60d42198eae4854109c5110417241c19e88f8840b1b0c1028207060e100c43a820b1742490490d855f076a2e7a105c4630d8619146c34207860e29a2102c6c30056100c41d887512d22c8c920921b0abe0ed459042018402484c28593248403483459741ed8eae142c0f689ba83fb00ac19e89be83f3001c0fc80070d860ffc35586ff03fa0fec4508201159a0e4c24392eb153d0806100830717ba142c5d24201964e) (ReplayFast.packedGroup 6 0x112e32587d8888721ec3a5881506f9048e00c80210246125418b9458851f0aec1a1828e8883195c548443f8c0a0e1a21dc39f074e4dc221aca9515a62b1420f8aba885328ec0698d08884b34140698a36884738ac4e142819576034c4e140618ac60a0422c8465166e36bc030839307f248ea20fc8f106ba2de21abc4eb06ee0d5c5fb441b8672062a113c33f044d105e1998335163510064e180cd12350ff60b68b5a858f0b1c4c643f7826a13c21f7cad3123606f44e14125824a51621dac00707de363422f83b501f10fbe28a856d054d0f8e41d887506750f863a6882e87bb0d9c872430f96a226541878c7487af268c645830f16d10f563348c8487a73d1401543d19236295c1878a948783262c98a8c68876b0b1c05c8324873b001c28c856d03810afe11c82be873732d49688cd0870313b41c043918f162c1c19e89fe8717295c19a8a80838b07142b341af823a08e430a82a509824d3c0338b73035d0d361a689ca871311fc8f7882483171b4c32583ff031635ba1c3c64b1b0d0e1606990fc870311fc36c83fc86fb159453791cc8677192c19d43778daa159496f918086e32d8c19c8c8486bf350436987170e1234c42af835e86df0ce41b08b630e222cda1b5cc8b06722da21b1cc6906722d121accc9106722dba1a8c7db069b1884417434589fe11fc2b290d0867702547b842ff96c63a4c5a24033806634ec17f8cd2813f020c04f432b96c62c6c59b859513b506461a88190845708ac2879290864b08e48eb42e789d2154c3ad42c5858a0b9a18ec31114a10c66849802a844f089c97d42578d7250520d7d2f9035e095a18bc1b50e050bf634b8517036a06a49a7824127c10b8628c811d20ce1ac207bc12301ee421a0d7c06726e1054e6798cfd0aca4734426858681ff054c17040e58102156c602819d017603fa03ec0e500f9063e19a8402831b06bc45f405d88561cb4236873d0e6e100c43a816d031a0cac29b818f069a0172178c33d13d90bae19b8b0285d3293419e89b885cf08d497c42e38cee36f2170d16516250b7e16f830709ad0b7e587830b15d10b5643a883b068a493a161c55f0f510aa6a18898681c3207446380e08383077c28c81c127c20a64033810085434e7452741138a96044a14cc021269501968628064852b1234424400986a608e433591cb00110a4e36a866e80870124021426f8c663682136c62f1d1909a619b853084cb1b7c14c42438b5e0f820bbc6d502ed08f6367829283fb06b40ce41f391f60cdc48f419b8c961f1a0add4490ed1017e02f804f029700a4006805f01af4b0415a829480bf0034014800700be035c03a814b12b204c42f986cd1c1a065c321815b106d065e0158311032d052e02f80d7029603a41364197a46600aa0a9c3112609052e014805f01ae052c006800700ea02dc706815302b707f417e815a832720bc015415382621b340a981888297035c02f90c5001a001c0a58af104c5052e003800d01ae017c86280c1016e07940c440d783260034003814b0552064c06b805f001a00a400381e3032e4d620c9c0d7001a001c05b86c30326031c4ac8131163a1b340cd86ed10a61fb470683950806129416a802b0bea190c41b41cf8d5e19e4410419381ae017c01481cf00f21aec35e85b30c7a1ad445e93ad04ca064c9d741cf800e003405b81e50c8e0fb20cbc2790a32172c23c873281af003400380d70296035c02f800d0052001c0f182a126b1035e137839300be003400380b701ae031c4ac81311c1a07cc36686ed10a621643f68723094a066c0cb82d5005623fc2fa40d7801a073c02f826f00ea001c0cd863d072602dc4ee83ed1b7a214c11e87470fda20ac14d836104860a1413f89e901ae01cc12e809304d108f642988590fda1c8c121867f0d0a033c0e58e310b01073e95b805f04de18f41c9800d0052001c05b855500ea076c150819b01821bb442987470fda200c9d6807313ba08f40e783ec84df001c00681e50726017c01480b7055209bc323935910da1b340cb82c1a2062cfa137c26f03c6052c150c1db058109be32381e5072609bc0ed82a105834adc28c811d27c2058c020853d22c5052e0a580c6855301d402f42a1818221b2137c0c702a6065a136c5590c7a07ac4ee939f26cd090e121831109b1073e0e78a0f22b1099631e8264808f0394023426580f216cc410807b275908f626c8311047907ee3198a84839f073c19a8333161504c661a8ca080bf0034098805f03fa001c05b86cb03f507f60038e0d0a22142ca0b892c80bf001c00681310052017c0b28e0d02b6030405b81fb836e07ec0cd415b89f2144440d83111251054e4ac82190c664532098c05f001a00a400381fd0262066c00380b70286030413181b6826300340fe80070052017c0b280b704ca04c40cd80c11e6e1e3447781531306118c32985a909f2107c92d8b3b06ae157c1fc83fb08fa31aa098c19b01821b0c1ff88630de61c8c82f8131062200ac8c182a906b6236a098c15b188a312c0988c4884cb00340fe8029000e066c02f81650182084e05b81b683fb017c0068029000e02dc0a18213041207f4131d0530622079a109c05f0aa218d430b888683fb030443681fb859a07962fd81e483eb4a6446f41ed91a61d9c2bf852283cb2e3454841438a2e050a0b2c55103f60a9a0adc4f918e6))))) (q (q (q (ReplayFast.packedGroup 6 0x64c28e902d07621d7c546419382da003c13180131b7a214c02a813d0c16185c71a80ff0d860194555840282db05b409f817b81ee109a0b6c055027a2b42059c18103c9015602a817b02da003c365805502f601d4059800f0a16004c091818103ca06da0c0c6350c2e484499b8431004905ee00780130d960154059813d0be608dc0bc821f02f643147cc417b827a003c0bc86cb0a16084a0bcc44106222952059c055016604fe9ea8617084e045610e81148167003c009850b1b7a214c09f86c3027a02cc11781790a9e0cc2059c00f0026142c6de88530d8604f4059822f02f32ab420140b3801e004c2858dbd10a6200c3f6813f0ade015409e855b045e02cc23e81d907da2b1c26292a8816708bc059413f827a1f4c02a800f0a16004c09f82b10ade14b40c9413f827a1f4c007850b00260fb402a8dbd10b61cd4428905f10a6200c2b7813f08fa2b1c1b992a908de42c432982e31af6060451c413f827a1f4c007850b002602ce1f68dbd10a2417c0bd8ac706e60c4c85886530055015602a800f0a16004c07b86cb0dda214442d905f084e02cc2858a89021f1cd42b3857d06fa1932059c00f00aa185c059807501ee109c8d180130a161b2c37688530d86079420140b380ca148c13e406587de16cc05940558ade04f400780130a16043c02a822f0a161b2c376885b07da4aa42be8ac280ab004c3658065045e0152087c13d001e004c28586cb0dda216c39a88510fee417c42987ed0f3615e40878e17027e05e40d7851d0b0a06ec1e3902a837706ec1e58960835f043c0d7802b1f122d9a0bcc17919c906be31d85570746023495281ff043a1e5c06483b304ea30ea0bcccd526ba337209fc50b0d961bb442d8735021e385c42987ed0a4605e413e90ad035e0c4c09f81f6835f264c2be898882f32cd4189897e82db483c30892c1009a045611c84c126e2355c3c240f78dc2483c30880f6801f003c56940f18b5235fa052c6d523e6240c8ee408b81a62dd4222400f94ae05b404580a5022a01d4119802d035e01d421186c7024603c4931886310d2417c3ce800e805b140c292802c801f048c03a8491001e047431a8617003a087412d831727a1003e31a861724221244371800f02f2208401281ff056e37e41bf82d9112e1094958842881e318d430b9211266e03c2119c61709221bbc9ea9173043a19ac2d78a8a81ef08e41b440a5827a2b7c03a8a29050210d2045c16d0dde122c05281150c2e18d49eb8bdb24224dc40128c2b011603da08ac13d15bd029609e823309d213cc05281151a4108ce0b680650d8e04f456f807508460a341198565158908ce03a926306ee11843d341ed8c2e4efa032c48b0c7609f41d18523254a1d9c03281ed01da0d320b6c16d14ad00b61e081e10c9e19d407e8f01005a3de20d1c2fd2582050a0b6c13d02da48a41e8823309d213fc27982ef0c2e0454759811d054a057414c8efd1bf21e142498290822b18d430b921127ae2f6c01286490afe04540d1871885df342c69082a508f908ce1af82ef1596498c22186350c2e484403a933708624dc40128115064a2aec54a856313862b6456e81bf0a5e1b4c30c8232888718d430b921107de498a013c02720610bbe56586c7080621d440986350c2e484403a85630f4e486422c8377266e10c49b88025022a0c941f782ef28b20cfc8bf870b0e2e1a8c9db8c83146d0bbe2bc851d08a60bba1f7c4310afe1f321bbcc5d0cb628721afc6c71a62158c9328c9108061e9c6cf837710ea00cc1ae8d21054a0d7a116d35d0e3e110a0b6c13d045a05b427f84f3145e15bc685847d1a4105b609e8adf159601d415991730ac6270c540856b0c8205b422c8704845b04f411684e90a1a140c4d3827d051b0acc146422d95be2b2c03a917313860fbc540864102da08b2202c08d00bd064e1e184c8827b04f42028193149d079e00983ec832719b40c9831308d2079c009874905420fb20f3c66d0ade11f448a41938cda15bc22d8b4916ba079c86d88590de6064a22dc66d08b611a69298ace88b7004c3618abd0d9e13e43768853031e29e2202c13d15a50a9630980d70472087415243dd8d8e181420d43bf8c2616bc218919c869b101404f42f599ea342468281bd8c0a0d3209ec1bd027a0bd218ec85f088104f6285801308ce0f7431790af0ac604f4377831d0aca184c2d780d704724f04560935f077e1e1218ec4670a1636f442d87350b16214482f866d063a3dc41ae8440863b0c7454743dd8a16004c23383dd24b2190456443dd8026142c23383ed2592282a1ecc46707ba21f217ac1bd0cda15bc914846705ea116c3638b1b250e2da402c8343160d0bd63369264837b19b42b7846708d24a1c0de8a570a16123a0dec1bd0a16119c9648a50837b4a1c2338b690c960164369867d067e42cc421855f0ac6159439a8b5b16a20bd449a850d0b1606f41ec89da88d3119c23480130a161234247c66d1b7a216c39a858b03720dcc1a2cdbd10b21c8c1a29108891b142c233872125921952234c66d24ca11a223ec2fd028511a61c586c708b72b6421fc467087d0d16325833f0e2a1a0a13ec2950e3a09f4a08416f89fe15942be83451bb621ec3fc874b08d2116c2b391cd0fda205432e8b810b0e034c0b744778ac6113222ac5650899114e057931d0b8911362c289eb1a0d) (ReplayFast.packedGroup 6 0x34845a88d1d0c661b1c1c38059067a0cfc9e58a26814b085c046810d0c02017c02780f71a7635046698d430aca0292086c42f226609c207bc04f26420ab410b808d00be00cc30082f307d246141dd40f38c5e189a075c6d5239a3dc446d8d3281a3156c04082ad03b207f49e540c38c5e0f72021c00f042e013c021805f002a4a5c070830f0f062564302846306a20f4a00dc63d055a10bc00d82708087003c0278217002a4a5c07087830c0a010c1e381490536192c06183cf0a42198481783b1061e10740cb40c3874603ca021c00f002a4a5c02180fd0a420f3c3279297009e03843c186050c96030c3308dbd032e031c0558f8710a618bc5a680d1161d010e3c1800f009e038410b83a304fa387c19693fd09d21af43578043067e3dc48848877061e0f841e940e182620f5a021c2f905f6091c05c804301f1005631e801481bf09c421740d7842e18f42178afd00af08d4138402d81fa07841ea8675005a3de44a48b1a80ab1594233844c802b085c217912115f9003e06b800f00ae005428c805500be0b8414c878509261ac206bc00f002a015c17080cf8a320a6413c817a802b003c067801500ae015430b863501ee01d4908844f0296087401c81e503a1033e00a805501ae033c10c831103f62a4a067c055002a003c02b80cf15e2078c009856f01bd035e00a805501ae005402a800f00ae033c57881e3077e004c06fc0c10311033e00a805700aa004c00780cf00be0874106810d0073154428d80390c920e8425940cf802a015c02a8013001e02cc06780d782f218bc18e40cf83c60462059c51b04f9017636784f9222221443fb88590de6004c1d891090c96132c11385dc802b015c007805d002a0b1415f80e10381017600780571b3a0054007805700aa48540ef801300ba02cc075826d19e102ce14b801305610176007805705ce003c02b856f0aa60154365921503be004c376885310a21fb482f805d25520dcc05989c11586263c52a40b3868a1c9c683405d852e079a02bc05500ae0bb418892fc80af003c09f801500ba0a5c02a800f076a015c02f81ff00261b0c05986e9033207242018a1b12e902ce36586ed10da214c0a8821928aa1e6c3f690fc80bb015402b829700261b2c556891110d9015e00785530662003c0c88057093a0154007829706aa004c361857b01661ba4282850905522614442896f11061de4480895109020172059c49d0d8636f442987ed08065154461405d8576017202bc01500aa003c059805713120c4c5a140b3801e154c14b805500261b0c05983b50ade033c9548d87080611644298dbd09d21ba4161859c8167003c02a80130d96015c1e786ed10a61fb4a2a80df0626292202bc63b0aa60e8c1fb926f21d6011202ac05500ae02cc309811501ad02ce05986170c6a484402b800f00aa01d41e8851900cf09e414c80668167003c02a8057245204e4162851904f2038414c8f7302f604dc1ff87230165023e6a08d3119d632746a1406781c2047428c878f011e019c012879506fe172c12785c4816702cc56f417b858a038428c863b01aa4ffc9f081db0f1d035631d8067004a10c41cf824f0b95032e28a867b091242046d940a98a2a026a02bc05701ee015c0bd800f00aa01d41e8844f158a1b5455d8635154e2b6455884ed07620e5485d8399235d015e2b780a914ad005e1d884ed0db2015c1c4886901aa032c2d685ab0e96005c265874f020d02a60d1817b001e01540548cd3035e076c6698d211a820ec464883c70cc20fa47e08367056a3fd20d7cd211a1613b423f81af147902a656c8ac5154e2aec2768a950376076c1e3864b0762198456e8fc1105e0d7405441bb957611fc4e181afa4ca320a0d1c05502f60c3c3bf83d70c964a5c29083cf07620f1c330902e82f70154007817b0c2e18d49eb921117b600e41e8417b94ae0154007817b0dc208e4309836903e2237c28d83d082f7015400792290272146c13e81370d8e059456c8aa7026e0f7456f4165989e322c648813b18b904e602a83d081c315443864055801e015409f8015071615bc0b2839d1ee605ec09b819301c204e20c9ca19146e28f450e813b8c0a192c09d4139957604e42408aca827304dc48d8aa70a0e04e20bdc0150ade05941ce80fd0cea154c31d83e90cc2366c37d4055801e015409fc2b303ad030e2908675079e03f40614055801e015490a8f730ade0e2c09f813715be077c21588630e36417c0bd91e71ee105ee6668d1d1a0a4b34673413f8aa60fa49328f7326422b7c0ef83ff0f5235bc391855f067e1684a2684591ae10156007856f00aa14841e7856d01fa19d4061c3e90cc23e1a02ac00f24ca064452b800f0d8e01541c5856f15be1b1c1ff872301672a9c5588ad90c0a066a02ac551071615bc1d183f7008a0fa456f93210c761ea42af90eb211649bc22c93fb1b0e1e14061400f80aa003c54f405580aa02cc0bd813f032505ee02a80b302f6064e0078abe827b1b0c09e40b3801e2914059856f00aa003c189819310fe1d24009877907d9064e23e890c8167015400780b282db1bb442c872301c502ce2b78013016504f61f6840305a902ce5528a9b1d3e2a8202acaa7001f0154007816d027a182c0c980ff03464d641528e350026048c05983ec832705b409e800f00aa182c31a86170026098c07b8453284a)) (q (ReplayFast.packedGroup 6 0x65c28583cd21b5017610b863d055a3cf403f80a715fa017412982c510420352030c1b911d100b60078005042e013c058802d02860254061803308ea0bcc7b9863d0cc20fa46f18fd919ee023c1b1837106b225c41b582d306c213fc302806116b5023e1f482f30806023c41d88750d020d6c69540c3809e085c019847521e60bcc0a18f73023a18f433083e902ca064c2018e691fb2204c45e855d0922030c2e585cd0b621a4430084e91b0e3d8c69d40c38d0e3e1414882d709d20cac5964095842e0b1408e863d012a172c2e69373048e0a1a04ac2c5009e10ec1cf83a70f7e009424a839f062d00b60078005016200b431e804f042e1b8c23a877f07aa4a5c07089590066181431980951ee60f042818525265639847ea84571f020b5c58d893507b24ba496a836e812b1dfc1e985a90c862cec1fd9389133100b600780050162013c10b80c10a0614940168299029202545b58247034e069417b40c1865a1ad40b840b1885e035c1628270814f08d406f40a5a7c20944127824904fe179c97c409581ca11ec6d7405d8dc60b1a021c14900bd0016002801f8892003a002c00f042e013c02180051706007c02f808d0aa6078c060805f002618f402e81c716ca18bc20e8a53036d01760098dbd10a61fb4361805d0eea3e646fa8f6d08fe0e4c2e585a70ea60b4418c823d16cd01760098dbd10a2417c42987ed00be1b0c02e82c11bea3db423f83930b96169c3a982d106322c54015866506b6107202ec0131b7a216439186f310a61fb40798df508fe0e4c02e80e31261007e021800f000a2e0c0278217003e2dbc1ac80a51a82350c2d48d211a16334c31e83e90cc213b423f83b10db21b1c1c482f3014e172c9fe80af0c020252053c3b107264c740588380814b2e0c648804f1a8218f410b851b016607d41798d4307520e842d4803926e24f3412e83e9051e30fa050c25d0125025605883ea803f010c002801f001e2e0c31e804f042e04a417280c305e6025465a8b511a3a0f7463a40958cc20fa49908f73014a172c2e685a7015e1804053924d01420252061c043000a007c0078b830c7a013c10b812905ca034465a8d1f16a234740618c7481a319841f493211ee602942e593fd0b4e02bc30080a70386493404a862f0143028420d8b2c814f3dcc08080a11a7e34145b4836b01ed02867b980a1076211fc7e985d907d61bcc3a682cf10f220f458d802b0c5e0cea052c66107d24c847b98393263a02940e1924d012a18bc2d480a708fe13b45968971073641b425f80b1859e3f4a053cb4507ba32a2052c0b1014a34fc682836b01d5029630283b1014211fc6fa83f30fe21fac23586590de6417c3fb83f5105e042c7b884cb247a0d2464740a19ee631a41b18d090c5e062a04acccd09da341200fc043001e001431e804f042e146c0fa9321012a007c3638b50812b003c02782170c7a0014021851b03ea4c7499083e90cc2007c3638e5316d20ec4596401f801e013c1f480b305e62e0c31e8217075200e400f80a1012e100c6b781651076025204bc41722aa2c1a002c00f009e085c02180a51d66001404b8d2119e6346c5a7801300be2d946e480d110a628943f693770726039a04bc10900260014052851d1d66003c0278217008636f442c88510e46417c3308097014e233c4688b21021a32c204bcdbd10a2417c42c87231a32025c46e8b4b021b0c4410a40a7802636f4428905f10b21c8c884864b1a0e41242af80a7038e272ca124109800a029428e8eb31ee6003c65a8b511a2e013c68e82170c96347c330862f1fb60b4c21f4005814a003c002851d042e017c0198eb308ea013c083c3e90cc240fa079d42b105e41c202bc51d1d663dcc36c80570b96169c057810101e633fc5b18d3906e203da080cf73165a32a44b88cd101ef18bc1c440f38db23dcc1d882f5037a3f4423f802b05ae0b3c6ca40579d660e4c058860500ae33fc69c837101d711fc07940b19952334423f862f12e2189a02bc3b105ea119c1f94005814a3acc0218129001e013c002805700264c84376885b0e6a214482f88530fda02c41c980e70c16043c3ba40e78c7a4a9406f40b19bea3e64156815280af342c5b788f511ee34ec6a0816f19a50016007804f2642029428e8eb3042e010c00280130dda214442d905f01d60cfc0588057058221c42be875c80af085c156842f00ae039a058c0130dda214482f80eb0cc2192c96b8d071cda41242af80a725ea505423f81b700ba18bc66140a79fb60cfc0948355055a039c7fc82490516029c0844005801e013c33080a51ee618f410b83e9000a02c46458d3f1a0a34dc317835681633acc28e8fdb0162172c057902f024e0ec45968c4f198e0b5c20f40b18a3a3acc1c9931d205e049c1d881c5198d00160528eb30a3a003c10b8fdb008604a41728355055a3cf4068831b1ff201fc3d187a10a7e11c488f872f000a0d3c16b8eff1f0e053c0808fa70162041a052c0a5001e085c021808d00be013c07b8c7519ae348465a8b511a2e347419c86330d8e10fa07bc0a50086003c10b808d00be18f402780f71a7635046698c9109e608b49c48d3081ef0294007804f2642010c10b808d00be00cc23a82f30cc20fa47348e6703d643cc2018d6f02ca20ec1ad8680814b010c0078217011a043430082ad00be00cc02780a519ae) (q (ReplayFast.packedGroup 6 0x2565b081f9016e1b3c376885b0e6a2954a1f809516b215940ca8585126611641ed857e812b1b3c05b8561012a11641fc90b4823b00141bd4119800a105208ad111000a1b4448e40b18c5e1914564404b816224d48b986410095043e159856a80970014159856b12464f548b981810c2e1164239820d125a4c6c3c9850b01ca35240878929164a17bc24a81210095043e00288610161043651383b11431041e67f800517820c1c0038b3c820b2dbc19a8c3e81bf3f9c82185d7204d03667f485d52051034606c82fe817f03f407c80bf0965029e0028007229d023e218878516d501e628280d080b7001421e40138c7a085c00993fd01021bec21b805a80af003430284148027004c03c80810c7a430402b407f8686023a02bc081103e085c061808d009e015c07f8021059a001c002800d253e041c20a4057802616cc02b8079014e004203cc5b301bd015e040863d0fc6015c28e85211706029202bc04f002616c41e285b900420b34040863d00ae19840528f3d0df6207c2a684331d6615e481f9021205e411c1e5836480af015c15680a480af085c31e8285009e004c01082cd039616c41e285b90d5e1af435d80810c7a01fc41080570f66041202bc173049219e4008885711d206b438993908027085c040863d00f2004c02b40c79f5a2dba02bc6fb086e0a12009c04f042e01e41cf8013055a0cb47d98021059a001c040863d013a11ec02b86fb0a9a049400880c701fe13a420a800d020f098414e846708ed031e0038011082a0034130929f08ce041a02bc63d000a105459880d70022015a04ec081103d004e10b807904a20ab41cf832d00420b340278081078606b40d881a7036a001440f8007271a027428e85251ac2004c0af409d800e031a009c0c9082a00348a78261053a119c009408180421adc35686b50d72013c16682170cc203cca0386b90d5a09541a980092369008631e855b01020084a0a907504ae449c35a8607042e03ca010c1cd0041016e89993ac804302042ad809d000e016c0118021003a0e7c09588270b360e343b0819e80b7027431e810d0b32069c02d410d810218f46c9809d0c7a378c420409d80ea0204a0a81a708f60272085c3fb0d3d03fe07f8005000e2cc2084d3b30df5040631786d70ac64ca207fcc390202350407f82cd15b10406336810901fe28dc19b800517d204043178d3e82131b1c0038b6881ff03fc56c800517d20c1447689a282071b5c1a5923482031b5c1a583e91add03fe0018b6881ef1b54322924281e7172c37a86c081d72b3433040e7800a453a072c5651bce159a06bc00505be2d449638bd081ab06d46bb40938a4e15e2033c28114ad003600280d701ca019c0498307001a085c52e4035809e10bc79e82ad042e002c01a409380ce035c07280e7000a2a9c027842f1e7a0ab410b905904a623b4414406780ce1b2c075800501ca019c1838b9d0126278419e80d701ce03cc00280e500ce0c1c06a862f174d03ce1838005016e087c43682e71745024e00280e500ce0c1c06b80e701aa0764049826d174d024e05b806781ae024c0338aa68127039406a8a19067a2a9c049862f19a1024e06a80e501ae10bc12e804f199a1b1c1ff86ff01263342075c0d700060394073808d09aa0a7c03e8b2504fa085c27487790eae2a9c00283f080fb02341d1855703b201f4074820d0f2d039e00288ad000a2eac182897881cb035c0018b2d01ca017c10b8a4481cb035c0018b2d01aa03945938603000a2b8c368863b01ce155c1d1827d005613a40b640e781ae000c06a8b2d000a2b8c186892301ca2c9c0738e91222e214c4158a45085e0974049802a81cf000c5c18a4481cb035c001804f1489038e1158e9081af001c06b80e1800a0384188943481c300145c38307189d035e58480051c29035600280d717522cac06a80031899035e66980050f81035600383031655010e16682ad042e010a068c007164200145cf83071969033e1bc8a6c81970d2c0bb40c782ce02c2061c007016300145c740a5800a004204ac4f520ad023e36383330c5e191434f818f10c621d43d5870b0a5617b2033c2ad042e052202ec6cf22cd00160038004804f32a467a8cf90ad2009a016cca90002288200fc63d0b66083c2e5401b8d76088c32440138ac6432c6c4400f8206491c27a8671215d001600f8005001e00b400987b90036085c027805d00be17cc09880a90506031c94b819704ba125a00dc00f005a004c3dc800500ba006c3c1405d8c7a146408e81db02ba0294a09401b801e00b400987b9000a006c4ac8633009e038436992970c0a066c23187230896157c0658f73012e0ffa00dc02d001e013c00987b901c2192c10b814905064a5c1e9829b04ba1814317867f2272024a009c02d001e001400d805d0026085c027863d00be019c05485f31c1a04c406381970a0a1b3431781b680bb006c002802d001e013c31e806700ba1e0a033c519058a019a02ec05d001e013c00d8005005a256431980e121e60a9c94b8f7302750176007804f0036001401680a907d2033c3c18f7321e64a5c07083d30c0a18bc2d483ff08060e1c1f18d7f0e46117423588cb27da19fa00dc005001e017400d402d805a003c002821700be01740278013012a023a053c2170c7a013c09193ad00fe20849568024811f03fc2f98e0d0262) (ReplayFast.packedGroup 6 0x22ba035c8a3067a01ac07188d880d701b403583e70ec61eac091c89b1181038e363807100de0a2447b8a0711e500a60718123062604a406180150051048e0028129012a28fa04dc551000a145404d867b04521cec4f788bc801743140618005001504261fe8b0681fb1a8403e40a585e6008493240918802295a041c083026a0f0a041c12301f901e60418079014a48540844079812201e40488127000e2ce2048c4f90122020a093c307000a2ef2041c007000a07a2022c557052a01141d1863b01da234c0414109a0820ee427480bf8212154409380c30032170c00180bf0f31049e002856d002104962ac85890f4e06e427481a10f9201cc216412389124c9a007c337001e19b4091834b000a003423384f3005e2fb2091c66d024605dc233800c824719b4279800c815f119c3d2400f8aca02bc007405589e6015205fc049017d04564aa8005126e0c1c0038024817f02fc25d410d8ac64b3a084c71d00bd03ee1a592a28157099405540f3800a1a22075cb1d01d501f603e8b6e81c70c3409140e1800a0a72057c4f5052502ae370823a815318c4976403d853618cc01e409180020032047c2170042017a026c217009902060068a2901c100262448d8d0a2a002422f8539029a1382021cb6300ba02045b08043149d0206015805d149e2d8c027842f042e2d7402f825d0eaa005427483a51d210176002826080b70d2c936404d8026017a025c007023100fe6198007000a2bfc1838b7c805f19140724027819a28d2012c923004e00fc4998935005e009459280a9125e24a432580ab005500be49a8923007e24cc304892d0a16012a013c027055224d2013c9351246009c492803f1266118c3048040804f249c01f8933126a1b2c49180272222214c015862f005e07cc7a0404b88ce0106058802a807f012c04789348077187c01540258076009402f403b8076248c49286330c1224a402e86c311f6214c692891e8077248c02f803f10b21c8c01d403f8c12017408a89290552038c012c0250cf500ee492860912d200aa01bc645005500be0108906805b09b40154027924613a427c82a9013624a2000c63507320002012c5c30031005e001802a8003185c00040098aa214542cf40018032001431a80010d5e171c00b8009047e03ec2f784e4801300ec28c851b010218d400086af0b8e171401f83ab1b3a004410b9263000e48a4900837f072613a400b802f04b200242fc868b004d0026000803b0a321b92000cd9d0c6a0004040803b0a3621ac00b8025006e002426340258076020431a851b070600042e28007007e0eac36080052891000631a86b52646005c09c802524f60002012cd9d00761ad404086bd0a36010440685af0a3202bc2d985b10b4e029401d80c90a36020428c84e9002e03fc900802505960384048845901ce0b2c25087f10fd61aac1de800508920a7430d8bed12ba0c52012c0f30076005c31a8e2d0121000601d851b010218d4020918f0d6a1af440685af0a3202bc10185b30b62169c1c18017027201340128719002203fc02d80f322e200040168a3b145a287408683fb072a403a079d2891659016ea1b9171000200b450e89f1144e0e5415c8380809b18d42d785b30b620e0c012871910c101068ff85af009a16cc00b805a807700ec017801d0272167c2a880170102010495f916302d1010601d8139002e01240b4403f9c6e171a01dc02f0272167c2aa80810aa218d48c7801711aa05a40038e64802f00bc04081390c6a03cc30b80170b8e4afc35a86bd0d5e010440685510a36167a00bc24b042e020401d80f3000e090409c80751b32042400b81630356001400881b1007e19cc508403f800a22ac6b6818522f9005e01f86350c2e092c00380f3005e04e4084859f0aa23dcc03a82171b32468c040803b0816484413587ad0d2a190412081291cca1a1c90791990b4e090c0e7801101fe480455d9263152a049414e861b01ae049c18188b7002d049e0158145160d005e0708303002d049651d8a2713b628b450e875113e1042631a861704961a6c12080f3010204e42cb81551c5a44ec08440f38c2e1e4c1d692be805f01d4040840b01e6049430b8635010204e40da866b006e1a542c7802e824b020431a861701e6001c2058139241e06d40d9803711c61a1c0b1801881e716340408635036a0422040c07508e6154c31a812707321bec89386b70d6a1ae404080f3028e0492093c4730aa618d41cc86fb212a02048fb81270d3504e630b81d50031009e3138026826f16c42e54131800a2fb2095c0050c35049e23985c322f64bda092c6370871048e0948007000a1cfc09480948243001c01540198032025600a80c28033025400c891a812b030c0018095060e0064002812100be085c4844121812a006400283070026242204ac019012a004c48340958032023e02f8217120d006604780950032030c0b980051e7a1cfa047c0190186025450a8029800a1cfa00cc0c3012a0014189830d0032285451f401980d21e4c00c808f005104760ff824c812b000c061407d94aa2c1403e802b016e001420a811d15e6013c5c1834b1296457a03ec07d00be085c52a407d812a001420a807d0239025609080950746234c28d811c8243025408e8045074618ec2ab851b01da0a544bd8083810649ba04ac04513b202545a7829f0239)))) (q (q (ReplayFast.packedGroup 6 0xe600483c905e5003e0048c3d001e28ec19b80411a86002461e8019000a2fb401c842f009e097407f8fb1280101061e48018801f038c00480190082350c00787b91a7202942a78d090d8a30f46748465016e0764003802b066a218c3d5806300e6017c6da406380120cd40ce816b237a04c2007c009187a00641448d43001e1ee4001800b014a34e40158d1f01ea1b1c19a80e319d21194137812509ee018a071c0210031003e0048019051230f451d8337000a2fb400182eb00561b1c1828863024e003c179401980122b72007c00914760a7c00c851b001d018e0748126802f00240318335002d037e0048d39006228ec0ba8130801f00246a18d39001e347a06dc2b3055a002456f864515b9035e36388690fde1e7444a811d21f900de01b807c817f00240288a56816f002409e40b1a65a00c2047c48b0061021e32283fb20ca1a9c31140798dca056a004c005001101a63b3803080c30c7c018405f872a003202ec1130ecd014e156876f00ba1bd4156828500f601a4029405d80a6092c3ac4053855a097a028c0052415011628b8808808318e46f1403997da0d2c61e402d800e035a011c023007100a609a8140803325ec0224015822e136c86740118a9a00c2004c007001a0024000801109d2142c06f827d004a0172008c0090c2e006400a80650022009631a800103d9005600480b700ea001c00084490022043c9ea845903fe0054183821b1b7a214c3cd87ed14c20e144d540158022010c36586ed10b61cd4869858a801302dc003800d004a00240148041002a00b402880fd07d9014618383ed0c5e497c3658bc7009e023c376805117ce25944298859216e16a4069879b0fda1bcc2ed85d9094a43f425083af072e120c029402d802200ac36583070dda2f145ef8beb10b6119c39a80db00c229a200ac007002200540168025164a1b2c00880150aae0e8c00380290c7602dc02f830700fa05b4528405f804a1b2c0088015000e00a400680b700120eda020c025013a00a40068007016e00240168041060e497c1f6404180fa28fc49c8a40805b081c0154029804a001c00684e90a16141413e8107013a04fc530400980520024274827d01bd00260088041009e023c2178dbd04ba2164428872320be00b4004807d067a2592016c02b060e0bc2004c01106aa1d54058800908ce239a014c011013a1f7c14b830703ba00b403e401582760052012c07900be083410b821d03fe004405b80070052192404381230072038c0128115017e032415d84e9057a0b62091c0070022017c10b8079010e02dc361800d0246142c021830704022f7c5d984630d31048e008805f042e0ac4043c0290fbe0a5c183817d004901e602f8217155a02dc003800d00f2037c1f68041845e0a843ef8467060e010203cc05f0022021c03c86f90b82055400c40878022017c10b821d016e001c00686f7010e048c0a9815583be369c0da841280f3017c10b8aad2646003400380b702a61b2c14b807908f21f120a9c029004a082c183822102c224fa09fc00d0a0a0c1c52440e1800e04aa026c605001900c60708031000a01340038029027e250c96181d917b202dc1368bd6827f001c0148031060e009496181d916b200ac05b826c81c3001c56580e119be04fc3198152827f34bc565813f02a71124698413f9596013c07f8b5b185e0cd41a0807110c621d432880a1267631f209ec06d024d0386018802115950256231800c806300c4026c00701c100c600280311596004c0278217085e081479e4031827e01340a9815f012a04f418389e7177e2e0c06980b7179200c45eb413d800e054c09f866d009a055404e804f00862d5405b80fd0279057e0a9813b0129055610b805e82a7001c98c413f827e34c41e48aca8287061c006413f828604fc0a183c914c9050e0038b5907922932026c00702860cf4174804d16b5050e516800513ce0c1c4e8410d987e191461e403b86660d0c2b1846d20de48d4086873d0d4a00ec194408188ea1b1c7338143008500360a9800d000a0204008800314890036224800c8143013c21780a101fd054e04080071659052630b882281bf14140a44027804e010a06cc0d901bd01e605b807910d90546128836c81b303642e985d11fc9053e28e808d0a4505361d08136829718d42e3800104964e120a4c50b020d0026004821480a70024029414784fa000430b80650a4505165f18bd109e62eaa0a1c00d2526114209fc00524ad04ee10b8404827300041794129947a191451d4127812a246a091c1dd0aaa06340ce40e38032170c118406b8d8a11b2004c00501c601ac0048311000e2292071c009061601aa038c62f080501ae004806b00e201344484071800a0024183804d112501ae001806b0012001418388b280df152445e4009824e038c0048303119901b6003802880d7001c4534009884201ac036807107322394037872d024614d429988d9090a157c2a8800311c2449c004406f80d6000447b88f300e201bc418832e824701ac03680710e5a212c1cc88e481c7001c457406b918201c4036806b11ca048c46c884b10161cf444d80e2824701ac47581291112364445788e500da01c420c880b0e7a048a094c003005101ae377807100de01ac446854f000622bc47988c111361ebc37f832f119223da093c005117101ae03580e38006) (q (ReplayFast.packedGroup 6 0x49c9ec800f021203fc0418111004e04cc06640838016021c6c68701002a00cc23a800502de3dfa02cc00b0ab21c0442240558152121a024c0070df24f6407f800b000a36343808015006615641048054802b185c0058015008b056405b4015802a145c05b40158752002c38080b7008a16f40a580490dbe00540d49396802b002c31a8bdb0f62011437b848909c2005426e40498016363431a8701277501161c7811b02b9002e05b8049008a0e8406e87850016016405b851702ba3bf202cc0c10016012405c80590186145c07780450c1e0e841e1804f017d016605c8059010603bc09580950231020e05c80c280b302e40618005017a002c05c851500b2020c04d82ab01de036205ec00b0172001404184750066030c28b8059017a082406cc0ff00ab065c02a4059800a12241f281ad15ad015608c8055070e016436381be817b03bc09381e106a6031409640b980da049c28b800b0172360405e8713115102f6005806d024e145c05e40b9801601b40938517017202f60e98166817301b409380490e2602e205dc25d01e102e628b80b9006611d402283a10a2e02ec9ec86f515ad02ee07f83c3017619841ba824501b102ee3758150817311e43f44089817610241514083a18a02da005c08301120b741d180490752046c0d280b90356002c07c408981060e8c02483a9074202e441086b30d72069424481b10356046c0cf800b801636e2041c049008a02da024c4890df2156425884ad0092084409b86af0b6616bc2bf86e70105012609780b909621be4024808910421712044c2170dee16ec05e8601000e185c044412f895a12c437b86f902ba172c2e286010376070405e80070113155c2a88559036602245568199025d02f600284890dbe2b5c05e81ef05b60b220e0c4ad02ba12c437c9142837712c48cc40f181fe03c4007417f85960462079c0f3013903860898633020d0026070817f000e18cc0dd811908920022078c19901e106fe0a9834702b506f600380be836b04940db813080bf158c02f92d8825f04c40978d8682df0fec080c16f02da04040bd417980ea0292054c3fb001d008e0548e7d004503360bc80cd02d106b68bc89ee833f09cc9fc40e5801a03920aac08f010e12d20a1c01900550036279800c828313fc00641098a4e1032018c32300610416190803081a30c0401840ab8a9e00c2043c54b00610176248803080531bbc01840238c5e4ae200ec029003a008a02bc19f020901560028056806f13ac0724019802605e401b8019033e066c04b807d0f72010c02780ff00aa3a443dc804308ca015402e844d0abe4d049968f3d00f601be43988210c390176021818501a2115202ac00b030a01540064019806e1bbc037801302f201740a080fd0086021c0a18018810f017401b801302f2021c03a807c810f153c7b9814101fa218c3d5840310ea010c0aa8465035a061400281530696189202eca0d006d014e2a280c2807702ac07f403782aa004c0188037089201f40da804300a6025c01d40538aa205e431e87b90df6006444f800f0212017490a8dcb0052101a01dc01302f2056c1a1810b001d00de018815501fa3dcc0a08481006e0f24000815b0076010a01bc0310c7a01f40da8043006e066c04b8053264500de0a08f73002605e4018815501fa227421586ff0e5a01f407e800f006e042c043832720d506de233800c81fb06dc07e41bb803206ec03e802b0c6600840bc41bb80ea00620dbc449005506d600785630c5e198c0da81791ee605042408021003209a40aa41b58cc605e40068467000a054c080860109524a1a0d9c6c7005500e601c819081e70c0c07941af82be06fc09141ad89d608920d3c2bb057203d20d1c0f5060606020cfc0970792067202ec41107f20fec0188c1b00b904fe2b18818827b1e940064121860603d2007c005001e04f2028c04f01fd003e007813f06060482004c00900a10436004810c830700240c140a180120282013c009004d04e60048138812300240484129801204a2093c009024d05160048144820b0024082410980120422052c0090149019e0048066819f002406740c78012031a07fc00901fd025e0048096833b00241c5419b80120e4208fc009023d00ce004803280ef002403b408980120222088c0090221066600483e8825f0024097419780120bca0cac0091f71064e004926483230024931418f8012488a0c6c0091a41062e0048bd08313002461241878012345a0c2c00916a106060048c0282fb0024648417b80122eea0bcc009166d05ce0048cd682e3002462e416f801233aa0b6c00919c105a60048a1c82cb002451a4161801228f20afc0091385056e0048b1a82ab0024583415380122bd20a0c009168904fe0048c8e827b00245f6413b80122e6209ac009157504c60048ade824b0024569412380122a5208ec0091a7504560048be28227002460c410f80122a02083c009187d03d60048b8481c7002460f40df801229b2057c00917dd02760048a1080e700244ff404180122b12015c00914ad006600489da802f0024685400f80320f240048c3d000600ac363800f0062006400b8a3b008234e403189730261018e04e80388083002400b8c3d001e15ec06f40178012350c001802b0d8e30f400b800d001e00643dc80a51a7241dc23380af0f4e347c7a4800b1a11) (ReplayFast.packedGroup 6 0x3a400d83a1096200440198475000e18f4001800b031e024c73186fa8037000c07680dd104218740034013801a001c31e80030036053400984af003e15fa009c03308ea002400380970c7a000c00984ab004200a437d4021800e0064001800b031e024c7eb82d71f05004e0018007001601a437e80eb264206640cb80128037085c003400d800e000c005943f0036504410b814e800f001c00640178166030a00ac0f7001d003605f80098006009c0038003001628a40028017004a00240c281870316060c3638335020600c4010804080130094001800b002e063c00293131452001c00a86c7066a00ac006811d022a0d2c2d187b510ea05940048402801b003401a80af036e00bc0074035801a05d4081834b027e016c0188177037205ac0db8b1702c100560218153002a00346f7402b800a28a4092800d0006002c06781b500ed0096001800b1452041c01f8189036e04340724017800a28a400b8007000600d40ce80250056069c1d1800303261b1c236873900d2032413382d8804b001c01a819d14522ab401981b3004a0492018c003001600cc01880e1007218cc0c68037015d00e6001800b02e605ec01bc00d019500d60278016804b000c005813d0081005e00b80250069005e0018017006b02dc00380350006155c0cc866100160e8c032808d0c764a941278217043a1e5c13b80e90afe001403c809e806b000c01b81990cc203fc003800b007202040028035033a01240c69261023900de0018027a42a02da00bc00b028d004e001800b031e024c73887a88023021c04780268007000c00380130055000e008801300060062009c011008a043c00b82cb006e066c36380130079011601b804b02be012c3638013002e001400786452836037a01ec3ff0dfe011a01bc017002201143dc8051007e038c010804f1e7a044c01e80ff00f6192c01b81890282017c22680ab00ba157c03080b100dd0146022804b8026226437f8011002e011e050800e808b011c0088045016e366406a84d3001e0a6c06d84590d8e005c009868100e220ea023c2cb0339011602380450269011e00b866d0369011609286c70596067402286130b5e004c036812708561cd438d8011028216142af80d70192011c10e820d000a012c2e283931c6237d401480b100821e1416491928097076437c863b1fe5011e0ec93d9159a1be431d83750342011c13d4045802e004c07f804d070d00f601f84650225005e00b8a290021005e00b800700ad005e00b86c50022004c098842f009e02ea011c0ff03323562008c03d0096003c0288013008a029c3628011013a1914003815b0412008a008c013007a014402280a700c61b14007811f08da1cf4038887500221914362802380e221d402a80d305961b14215871b1ade3dc435180ff09460e4c207812a8023003c039812902d20d0c2f6807f0d3e1c2c0b5801107f2008a022c0a7001e0144362864500b2019c08f807110ea44dc022406783020166007801300a21914362811f00e201ac44e88750e7a1bfc07d805900a2003c08f807110ea19141a188db088e042c38586a50daa0fe42af83df02d6034402e802c80a30014031805101be0c0c0914051818a00f403182cb012e1b1c009805102fa04ec36b8d6f0c8a003a028c03d00ce018c0bf830300a205eca0a802900fe003a028c17f0596025c363872920be4cec02840678346018e003814280b3001409d403d807a11240914055800a031201ec075037a001c0738007003200f40038f730412004c236873d10d21e7400c8639057601541d981ff132e0abc99c4055800e006406980f280270164009819100aa112402540558072004e02a84490025015602a82cb002600040bc806300fa00440078135021e019c3a4808510ea020c07f92c1241e07fc1c985fc810b0aec378879b0fda0b6425281ff07262c72041c6530b9e01748f98d590abe033c649806080fb043c009817900aa000409a81250e92022c0af40138026064a031c06300fa020c0428449017d021603a80050292037c09a8041024a048c0d788068107000c03e83c900c60494020813501fa01d40af8e57000a033a03ec059020e01640318131031a02d402c80a5023a005c0638b810fd6001482f85e1015d018e02c80010262018c02540598c5e003a004c66d004200c43dc800880ab001c07e40278112009a024c033009a361a022c00501e900f6002812080630474319816c804f102408240238abe00c200ac043036e01f2005c00b002a02dc28b809902b21be41d480230b8e090c4104023801602dc0ac83a10a2e1e1408b8163001602dc0ac8517091206a484140158016005404c80b6802b002c00a85c30089005604385590df218040058d8d0e02005423a814d000e0124013803d0046056479e8109012202b201ec00b1b1a1c04043801500660014080800e8047008c3008049004e1be400a803d229204c201ec3930016001c6c68701002a00cc319803d00861b1c19e812510fa0a6c184403d800e021c2ac805500320c24363833d0079015614b81b300a9008e00580870ab21be43008d8d0e020054019816902c201641c98023001d009e04385590df2002c6c68701002a00cc013816902c201641d4808480b3172c9ec85a7001e055c07f402780161c042ac80070df2053404380151b1a016425b815909d2))) (q (ReplayFast.packedGroup 2 0x25c000863d0016100c41d8875001a041c0c48113021a005404a86d5032a00a433e804d007500360048007012e001409c80190d8e100c43a80010c7a0d0c10b93d9004500160038003135202dc0038449000e0064004800d0006002c23a80330026006c0aa818f012640ec3b58303000a051200dc00d0006) (q (ReplayFast.packedGroup 1 0xb40be81710146023c009801d002237ac0614013800600140008009001a05f4005802d001e05c4051808f00a5003600281390006001c00c86c70012) (ReplayFast.packedGroup 0 0x3000e26a400480050006005c007800500020024001800b001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37976 : (runProg 6 (evenMask 217) (s37976,get4 s37976 0) p37976).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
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
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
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
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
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
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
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
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [34, 54] [57] 0 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h22 h28 h46 h63 h64 h79 h84 h93 h94 h100 h114 h117 h124 h127 h128
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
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
  have u92 := (R u28 Z1394 28)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s37976 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3733,Z7777,(R u1 Z4 1)⟩,⟨(R (R (R Z886 u20 20) u22 22) u50 50),(R Z4979 u100 100),(R (R (R Z886 u20 20) u22 22) u50 50),(R (R (R Z886 u20 20) u22 22) u50 50)⟩,⟨Z1893,(R Z5518 u93 93),Z1893,Z1893⟩,⟨Z2666,Z6416,Z2666,Z2666⟩⟩,⟨⟨Z293,Z3999,Z293,Z293⟩,⟨(R Z1126 u94 94),(R (R (R Z5233 u22 22) u93 93) u124 124),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2089 57),(R Z5634 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2902 u64 64),Z6719,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z491,(R Z4739 u100 100),Z491,Z491⟩,⟨Z1393,(R Z5335 u93 93),Z1393,Z1393⟩,⟨Z2254,(R Z5779 u117 117),Z2254,Z2254⟩,⟨(R u63 Z3230 63),Z6881,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z653,(R Z4857 u124 124),Z653,Z653⟩,⟨(R u65 Z1692 65),(R (R Z5427 u93 93) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2463,Z6056,Z2463,Z2463⟩,⟨Z3501,Z7163,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3789,Z7814,(R u65 Z32 65)⟩,⟨(R u114 Z908 114),(R Z5019 u124 124),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R Z1948 u46 46),(R Z5551 u93 93),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2738,Z6492,Z2738,Z2738⟩⟩,⟨⟨(R u7 Z337 7),(R Z4243 u22 22),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1203 u20 20) u22 22),(R (R Z5253 u22 22) u100 100),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R Z2159 u46 46),(R Z5665 u100 100),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2939 57),Z6759,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u79 Z532 79),Z4786,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1450,(R Z5354 u100 100),Z1450,Z1450⟩,⟨(R (R Z2292 u100 100) u124 124),(R Z5814 u124 124),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3333,Z6900,Z3333,Z3333⟩⟩,⟨⟨(R Z704 u94 94),Z4895,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u114 Z1746 114),(R Z5446 u100 100),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R Z2504 u128 128),Z6180,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3581,Z7278,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3830,Z7846,(R u65 Z65 65)⟩,⟨(R u84 Z999 84),(R (R Z5194 u22 22) u93 93),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1975,(R Z5587 u100 100),Z1975,Z1975⟩,⟨Z2825,Z6600,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4415 u93 93) u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1270 121),(R (R Z5281 u22 22) u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2196,(R Z5688 u100 100),Z2196,Z2196⟩,⟨(R (R u121 Z2964 121) u122 122),Z6802,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u28 Z560 28),Z4804,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1555,(R Z5378 u117 117),Z1555,Z1555⟩,⟨Z2344,(R Z5866 u124 124),Z2344,Z2344⟩,⟨Z3384,Z6938,Z3384,Z3384⟩⟩,⟨⟨Z776,(R Z4934 u22 22),Z776,Z776⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),Z5466,(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,⟨(R u114 Z2599 114),Z6248,(R u114 Z2599 114),(R u114 Z2599 114)⟩,⟨Z3620,Z7473,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3868,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1044 u22 22),(R Z5212 u22 22),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2041,Z5610,Z2041,Z2041⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),Z6676,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩⟩,⟨⟨Z473,(R Z4615 u124 124),Z473,Z473⟩,⟨(R (R Z1339 u94 94) u122 122),Z5314,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2238,(R Z5736 u124 124),Z2238,Z2238⟩,⟨(R u121 Z3059 121),Z6857,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z594,Z4833,Z594,Z594⟩,⟨(R u28 Z1617 28),Z5400,(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨Z2402,Z5988,Z2402,Z2402⟩,⟨Z3447,Z7038,Z3447,Z3447⟩⟩,⟨⟨(R Z810 u72 72),(R Z4954 u100 100),(R Z810 u72 72),(R Z810 u72 72)⟩,⟨Z1830,Z5491,Z1830,Z1830⟩,⟨Z2645,Z6324,Z2645,Z2645⟩,⟨Z3675,Z7605,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3739,Z7791,(R u1 Z10 1)⟩,⟨(R u84 Z891 84),Z4984,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R Z5527 u93 93) u100 100),(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨Z2683,Z6432,Z2683,Z2683⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R Z4043 u124 124),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u7 Z1135 7),(R Z5238 u22 22),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2112 121),Z5644,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2911,Z6726,Z2911,Z2911⟩⟩,⟨⟨(R Z515 u15 15),(R Z4769 u22 22),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u28 Z1400 28),(R Z5340 u100 100),(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨Z2258,(R (R Z5784 u117 117) u124 124),Z2258,Z2258⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6887,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z664,Z4865,Z664,Z664⟩,⟨(R u65 Z1700 65),Z5432,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6092,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3517,Z7172,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3801,Z7826,(R u1 Z36 1)⟩,⟨Z935,Z5029,Z935,Z935⟩,⟨Z1953,(R Z5561 u93 93),Z1953,Z1953⟩,⟨(R Z2744 u61 61),Z6516,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u7 Z341 7),Z4295,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1207 u20 20),(R Z5258 u22 22),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2171,(R (R Z5670 u100 100) u124 124),Z2171,Z2171⟩,⟨(R u57 Z2947 57),Z6780,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z546,Z4790,Z546,Z546⟩,⟨(R Z1469 u61 61),(R (R Z5359 u100 100) u117 117),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2306,Z5829,Z2306,Z2306⟩,⟨Z3351,Z6911,Z3351,Z3351⟩⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R Z4921 u22 22),(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R u114 Z1758 114),(R Z5451 u100 100),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R u57 Z2518 57),Z6200,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3586,Z7294,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3837,Z7851,(R u65 Z69 65)⟩,⟨(R u84 Z1006 84),(R Z5198 u22 22),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u7 Z1986 7),(R Z5593 u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2829,Z6628,Z2829,Z2829⟩⟩,⟨⟨Z440,(R Z4453 u117 117),Z440,Z440⟩,⟨(R Z1282 u93 93),(R Z5289 u22 22),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2212,(R (R Z5698 u100 100) u117 117),Z2212,Z2212⟩,⟨Z3018,Z6811,Z3018,Z3018⟩⟩,⟨⟨(R u28 Z565 28),(R Z4809 u117 117),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u63 Z1562 63),Z5383,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u126 Z2377 126),Z5894,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3390,Z6942,Z3390,Z3390⟩⟩,⟨⟨(R Z780 u15 15),Z4939,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R (R Z1817 u67 67) u103 103),(R Z5471 u124 124),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R (R u114 Z2610 114) u122 122),Z6268,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,⟨Z3644,Z7494,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u100 100),Z3876,(R (R (R Z189 u67 67) u72 72) u100 100),(R (R (R Z189 u67 67) u72 72) u100 100)⟩,⟨(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R Z5218 u22 22) u117 117),(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R (R Z1070 u69 69) u87 87) u93 93)⟩,⟨Z2048,(R Z5615 u124 124),Z2048,Z2048⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),Z6688,(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩⟩,⟨⟨Z479,Z4655,Z479,Z479⟩,⟨(R u28 Z1347 28),Z5318,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2242,(R (R Z5748 u117 117) u124 124),Z2242,Z2242⟩,⟨(R u28 Z3081 28),Z6864,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨(R Z598 u92 92),(R Z4838 u100 100),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R Z1630 u64 64),(R Z5410 u124 124),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u63 Z2413 63),Z6008,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3456,Z7060,Z3456,Z3456⟩⟩,⟨⟨(R u1 Z823 1),Z4959,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1834,(R Z5501 u124 124),Z1834,Z1834⟩,⟨Z2652,Z6340,Z2652,Z2652⟩,⟨Z3696,Z7626,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3758,Z7798,(R u1 Z15 1)⟩,⟨(R u114 Z899 114),(R Z4989 u124 124),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1924,(R Z5532 u93 93),Z1924,Z1924⟩,⟨(R u114 Z2693 114),Z6452,(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4191 u22 22),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1143 7),(R (R Z5243 u22 22) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2121 121),(R Z5650 u124 124),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2923,Z6733,Z2923,Z2923⟩⟩,⟨⟨(R Z519 u15 15),(R Z4775 u22 22),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R u28 Z1407 28),Z5344,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2262,(R Z5794 u124 124),Z2262,Z2262⟩,⟨Z3319,Z6892,Z3319,Z3319⟩⟩,⟨⟨Z683,(R Z4872 u117 117),Z683,Z683⟩,⟨Z1706,Z5436,Z1706,Z1706⟩,⟨Z2485,Z6116,Z2485,Z2485⟩,⟨Z3545,Z7209,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3808,Z7830,(R u1 Z40 1)⟩,⟨(R Z942 u20 20),(R Z5038 u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1963,(R Z5569 u93 93),Z1963,Z1963⟩,⟨(R u62 Z2780 62),Z6572,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z387,Z4317,Z387,Z387⟩,⟨Z1223,(R (R Z5266 u22 22) u124 124),Z1223,Z1223⟩,⟨Z2180,(R (R Z5676 u100 100) u117 117),Z2180,Z2180⟩,⟨(R u121 Z2956 121),Z6787,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z551,(R Z4795 u117 117),Z551,Z551⟩,⟨(R Z1473 u61 61),Z5368,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5835 u124 124),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3357,Z6923,Z3357,Z3357⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R (R Z4925 u22 22) u100 100),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1773,Z5456,Z1773,Z1773⟩,⟨(R u121 (R u114 Z2541 114) 121),Z6216,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,⟨Z3595,Z7300,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3858,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1015 84),(R Z5203 u22 22),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u7 Z1993 7),Z5598,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u63 Z2833 63),Z6648,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨Z456,(R Z4479 u100 100),Z456,Z456⟩,⟨(R u28 Z1291 28),(R Z5295 u22 22),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2224,(R (R (R Z5703 u100 100) u117 117) u124 124),Z2224,Z2224⟩,⟨(R u57 Z3022 57),Z6822,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z576,(R (R Z4814 u93 93) u100 100),Z576,Z576⟩,⟨(R u79 Z1585 79),(R Z5388 u124 124),(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨(R u126 Z2386 126),Z5956,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3425,Z6976,Z3425,Z3425⟩⟩,⟨⟨(R u79 Z788 79),Z4944,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1822,(R Z5479 u124 124),Z1822,Z1822⟩,⟨Z2619,Z6288,Z2619,Z2619⟩,⟨Z3651,Z7548,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3880,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R (R Z5223 u22 22) u93 93) u100 100),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117)⟩,⟨Z2055,(R Z5621 u117 117),Z2055,Z2055⟩,⟨Z2881,Z6705,Z2881,Z2881⟩⟩,⟨⟨Z483,(R Z4703 u124 124),Z483,Z483⟩,⟨Z1384,(R Z5323 u117 117),Z1384,Z1384⟩,⟨Z2246,(R Z5757 u117 117),Z2246,Z2246⟩,⟨(R u62 Z3192 62),Z6869,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R Z621 u15 15),(R Z4842 u100 100),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R Z5418 u93 93),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨Z2428,Z6024,Z2428,Z2428⟩,⟨Z3471,Z7071,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z847 65),(R Z4964 u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1838,(R (R Z5509 u93 93) u100 100),Z1838,Z1838⟩,⟨Z2658,Z6356,Z2658,Z2658⟩,⟨Z3712,Z7683,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,Z7808,(R u65 Z21 65)⟩,⟨(R u84 Z904 84),(R (R Z5000 u100 100) u124 124),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1936,(R (R Z5540 u93 93) u124 124),Z1936,Z1936⟩,⟨Z2722,Z6476,Z2722,Z2722⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4207 u22 22) u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1149 7),(R (R Z5248 u22 22) u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2128 121),(R Z5660 u100 100),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2928 u128 128),Z6755,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u79 Z525 79),(R Z4781 u22 22),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R u28 (R Z1416 u20 20) 28),Z5349,(R u28 (R Z1416 u20 20) 28),(R u28 (R Z1416 u20 20) 28)⟩,⟨Z2275,(R Z5807 u117 117),Z2275,Z2275⟩,⟨Z3324,Z6896,Z3324,Z3324⟩⟩,⟨⟨(R Z699 u94 94),(R Z4881 u124 124),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1735 u50 50),(R Z5441 u124 124),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2495,Z6136,Z2495,Z2495⟩,⟨Z3550,Z7265,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3826,Z7838,(R u1 Z45 1)⟩,⟨(R u84 Z952 84),(R Z5051 u117 117),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1971,(R (R Z5579 u93 93) u124 124),Z1971,Z1971⟩,⟨(R u126 Z2813 126),Z6588,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4363 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1239 57),(R Z5274 u22 22),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2187 u122 122),(R Z5682 u100 100),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u121 Z2960 121),Z6798,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z555,Z4800,Z555,Z555⟩,⟨(R u62 Z1513 62),Z5373,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨Z2332,(R (R Z5848 u117 117) u124 124),Z2332,Z2332⟩,⟨Z3375,Z6932,Z3375,Z3375⟩⟩,⟨⟨Z758,(R Z4929 u22 22),Z758,Z758⟩,⟨Z1788,Z5461,Z1788,Z1788⟩,⟨(R u114 Z2589 114),Z6232,(R u114 Z2589 114),(R u114 Z2589 114)⟩,⟨Z3610,Z7440,Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z152,Z3862,Z152,Z152⟩,⟨(R (R u84 Z1021 84) u92 92),(R (R Z5208 u22 22) u93 93),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨Z2030,(R Z5604 u117 117),Z2030,Z2030⟩,⟨(R u63 Z2839 63),Z6660,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z467,(R Z4583 u124 124),Z467,Z467⟩,⟨Z1313,(R (R Z5305 u22 22) u124 124),Z1313,Z1313⟩,⟨Z2233,Z5725,Z2233,Z2233⟩,⟨(R u57 Z3032 57),Z6851,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z585,Z4827,Z585,Z585⟩,⟨Z1609,Z5394,Z1609,Z1609⟩,⟨(R u126 Z2393 126),Z5972,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3441,Z7012,Z3441,Z3441⟩⟩,⟨⟨Z796,Z4949,Z796,Z796⟩,⟨Z1826,Z5485,Z1826,Z1826⟩,⟨Z2634,Z6304,Z2634,Z2634⟩,⟨Z3663,Z7560,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R Z270 u22 22),Z3884,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1114,(R (R Z5228 u22 22) u93 93),Z1114,Z1114⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),(R Z5628 u117 117),(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,⟨Z2890,Z6714,Z2890,Z2890⟩⟩,⟨⟨Z487,(R Z4734 u22 22),Z487,Z487⟩,⟨(R Z1389 u92 92),(R (R Z5328 u93 93) u100 100),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2250,(R Z5766 u124 124),Z2250,Z2250⟩,⟨(R u126 Z3207 126),Z6877,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z632,(R (R Z4847 u100 100) u124 124),Z632,Z632⟩,⟨(R u1 Z1663 1),(R Z5422 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2448 u103 103) u127 127),Z6040,(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,⟨Z3495,Z7078,Z3495,Z3495⟩⟩,⟨⟨(R u65 Z854 65),(R Z4969 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1871,(R Z5513 u93 93),Z1871,Z1871⟩,⟨Z2662,Z6396,Z2662,Z2662⟩,⟨Z3718,Z7729,Z3718,Z3718⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3735,Z7778,(R u1 Z5 1)⟩,⟨(R (R (R Z887 u20 20) u22 22) u50 50),Z4980,(R (R (R Z887 u20 20) u22 22) u50 50),(R (R (R Z887 u20 20) u22 22) u50 50)⟩,⟨Z1897,(R (R Z5519 u93 93) u124 124),Z1897,Z1897⟩,⟨Z2671,Z6420,Z2671,Z2671⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R Z4001 u100 100),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R Z1127 u94 94),(R (R Z5235 u22 22) u100 100),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2093 57),Z5635,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R Z2903 u64 64),Z6723,(R Z2903 u64 64),(R Z2903 u64 64)⟩⟩,⟨⟨Z492,Z4744,Z492,Z492⟩,⟨(R u28 Z1395 28),(R (R Z5336 u93 93) u117 117),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2255,Z5780,Z2255,Z2255⟩,⟨(R u63 Z3231 63),Z6884,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z654,Z4859,Z654,Z654⟩,⟨(R u65 Z1694 65),(R Z5428 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2472,Z6060,Z2472,Z2472⟩,⟨Z3503,Z7164,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3793,Z7823,(R u65 Z33 65)⟩,⟨(R u114 Z909 114),Z5022,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R Z1949 u46 46),(R Z5552 u93 93),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R Z2740 u61 61),Z6500,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4247 u22 22) u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1204 u20 20) u22 22),(R (R (R Z5254 u22 22) u100 100) u117 117),(R (R Z1204 u20 20) u22 22),(R (R Z1204 u20 20) u22 22)⟩,⟨(R Z2161 u46 46),(R Z5667 u100 100),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2940 57),Z6760,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z535,(R Z4787 u100 100),Z535,Z535⟩,⟨Z1458,(R Z5355 u100 100),Z1458,Z1458⟩,⟨(R (R Z2293 u100 100) u124 124),Z5820,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨Z3335,Z6902,Z3335,Z3335⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R Z4896 u124 124),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R u114 Z1755 114),(R Z5447 u100 100),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R Z2505 u128 128),Z6184,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3582,Z7283,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3831,Z7848,(R u65 Z66 65)⟩,⟨(R u84 Z1000 84),(R Z5195 u22 22),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1976,(R Z5588 u100 100),Z1976,Z1976⟩,⟨Z2826,Z6604,Z2826,Z2826⟩⟩,⟨⟨(R u65 Z428 65),Z4429,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1271 121),(R Z5282 u22 22),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2198,(R (R Z5689 u100 100) u117 117),Z2198,Z2198⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6805,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u28 Z562 28),Z4805,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u63 Z1557 63),Z5379,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2345,(R (R Z5869 u117 117) u124 124),Z2345,Z2345⟩,⟨Z3385,Z6939,Z3385,Z3385⟩⟩,⟨⟨Z777,(R (R Z4935 u22 22) u124 124),Z777,Z777⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),Z5468,(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,⟨(R u114 Z2602 114),Z6252,(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3633,Z7479,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3873,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1046 u22 22),(R Z5213 u22 22),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2042,Z5612,Z2042,Z2042⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z6680,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩⟩,⟨⟨Z476,Z4631,Z476,Z476⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z5315 u100 100),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2239,(R Z5743 u117 117),Z2239,Z2239⟩,⟨(R u121 Z3060 121),Z6858,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z595 u92 92),(R Z4834 u117 117),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u28 Z1618 28),(R Z5401 u124 124),(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨(R u63 Z2404 63),Z5996,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3451,Z7049,Z3451,Z3451⟩⟩,⟨⟨Z811,Z4955,Z811,Z811⟩,⟨Z1831,(R Z5492 u124 124),Z1831,Z1831⟩,⟨Z2646,Z6328,Z2646,Z2646⟩,⟨Z3677,Z7607,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3741,Z7792,(R u1 Z12 1)⟩,⟨(R u84 Z892 84),Z4986,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z5528 u93 93) u100 100) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨(R (R Z2689 u20 20) u50 50),Z6440,(R (R Z2689 u20 20) u50 50),(R (R Z2689 u20 20) u50 50)⟩⟩,⟨⟨(R Z298 u69 69),Z4103,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u7 Z1137 7),(R Z5239 u22 22),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2115 121),(R Z5645 u124 124),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2914,Z6730,Z2914,Z2914⟩⟩,⟨⟨(R Z516 u15 15),(R Z4771 u22 22),(R Z516 u15 15),(R Z516 u15 15)⟩,⟨(R u28 Z1401 28),Z5341,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2259,(R Z5786 u124 124),Z2259,Z2259⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6888,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z674 u46 46),(R Z4866 u124 124),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u65 Z1701 65),Z5433,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6100,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3519,Z7193,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3803,Z7827,(R u1 Z37 1)⟩,⟨(R Z938 u20 20),Z5031,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1954,(R (R Z5562 u93 93) u117 117),Z1954,Z1954⟩,⟨(R Z2745 u61 61),Z6524,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4297 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1208 u20 20) u22 22),(R Z5261 u22 22),(R (R Z1208 u20 20) u22 22),(R (R Z1208 u20 20) u22 22)⟩,⟨Z2173,(R Z5672 u100 100),Z2173,Z2173⟩,⟨(R (R u57 Z2948 57) u61 61),Z6784,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z547,Z4791,Z547,Z547⟩,⟨(R Z1470 u61 61),(R Z5360 u100 100),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2310,(R Z5830 u124 124),Z2310,Z2310⟩,⟨Z3352,Z6912,Z3352,Z3352⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R Z4922 u22 22),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R Z1760 u100 100),(R (R Z5452 u100 100) u124 124),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u57 Z2521 57),Z6204,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3589,Z7296,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3839,Z7852,(R u65 Z70 65)⟩,⟨(R u84 Z1008 84),(R Z5199 u22 22),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1987 7),(R (R Z5594 u100 100) u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u63 Z2830 63),Z6632,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z450,(R Z4461 u124 124),Z450,Z450⟩,⟨Z1288,(R (R Z5290 u22 22) u124 124),Z1288,Z1288⟩,⟨Z2213,(R Z5699 u100 100),Z2213,Z2213⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6812,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u28 Z566 28),Z4810,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u63 Z1566 63),Z5385,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u126 Z2380 126),Z5906,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3415,Z6946,Z3415,Z3415⟩⟩,⟨⟨(R Z783 u15 15),(R Z4940 u100 100),(R Z783 u15 15),(R Z783 u15 15)⟩,⟨Z1819,Z5473,Z1819,Z1819⟩,⟨(R (R u114 Z2611 114) u122 122),Z6272,(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,⟨Z3645,Z7496,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3877,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R Z5219 u22 22),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨Z2049,Z5617,Z2049,Z2049⟩,⟨(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),Z6692,(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127)⟩⟩,⟨⟨Z480,(R Z4667 u124 124),Z480,Z480⟩,⟨(R u28 Z1349 28),Z5319,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2243,(R Z5750 u124 124),Z2243,Z2243⟩,⟨(R u28 Z3091 28),Z6865,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z599,(R Z4839 u100 100),Z599,Z599⟩,⟨Z1640,(R Z5412 u117 117),Z1640,Z1640⟩,⟨(R u63 Z2415 63),Z6012,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3458,Z7061,Z3458,Z3458⟩⟩,⟨⟨(R u65 Z840 65),Z4961,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1835,(R Z5503 u117 117),Z1835,Z1835⟩,⟨Z2655,Z6344,Z2655,Z2655⟩,⟨Z3707,Z7627,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3759,Z7799,(R u1 Z16 1)⟩,⟨(R u84 Z901 84),(R Z4995 u100 100),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1925,(R Z5533 u93 93),Z1925,Z1925⟩,⟨(R u114 (R u84 Z2696 84) 114),Z6460,(R u114 (R u84 Z2696 84) 114),(R u114 (R u84 Z2696 84) 114)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4195 u22 22),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1145 7),(R Z5244 u22 22),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2123 121),(R Z5654 u100 100),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2925 u128 128),Z6744,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R u79 Z520 79),(R Z4776 u22 22),(R u79 Z520 79),(R u79 Z520 79)⟩,⟨(R u28 Z1410 28),Z5345,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2267,(R Z5798 u117 117),Z2267,Z2267⟩,⟨Z3320,Z6893,Z3320,Z3320⟩⟩,⟨⟨Z687,Z4873,Z687,Z687⟩,⟨Z1712,Z5438,Z1712,Z1712⟩,⟨Z2487,Z6120,Z2487,Z2487⟩,⟨Z3546,Z7214,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3820,Z7831,(R u1 Z41 1)⟩,⟨Z943,Z5039,Z943,Z943⟩,⟨Z1965,(R (R Z5570 u93 93) u124 124),Z1965,Z1965⟩,⟨(R u62 Z2786 62),Z6576,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u1 Z389 1),Z4319,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1226 84),(R Z5270 u22 22),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z2183 u122 122),(R Z5677 u100 100),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u121 Z2957 121),Z6788,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u28 Z552 28),Z4796,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u62 Z1504 62),(R Z5369 u117 117),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5843 u117 117),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3359,Z6924,Z3359,Z3359⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R Z4926 u22 22),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1779,Z5457,Z1779,Z1779⟩,⟨(R u121 (R u114 Z2542 114) 121),Z6220,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,⟨Z3596,Z7303,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3859,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R Z5204 u22 22) u117 117),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u7 Z1995 7),Z5599,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u63 Z2836 63),Z6649,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z459,(R Z4495 u100 100),Z459,Z459⟩,⟨(R u28 Z1299 28),(R (R Z5296 u22 22) u124 124),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2226,(R (R Z5705 u100 100) u124 124),Z2226,Z2226⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6828,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z577,(R (R Z4822 u93 93) u117 117),Z577,Z577⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),Z5390,(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R u126 Z2388 126),Z5960,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3427,Z6977,Z3427,Z3427⟩⟩,⟨⟨(R u79 Z790 79),Z4945,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1823,Z5481,Z1823,Z1823⟩,⟨Z2620,Z6292,Z2620,Z2620⟩,⟨Z3653,Z7551,Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z247,Z3881,Z247,Z247⟩,⟨Z1103,(R (R Z5224 u22 22) u93 93),Z1103,Z1103⟩,⟨Z2070,Z5622,Z2070,Z2070⟩,⟨Z2884,Z6708,Z2884,Z2884⟩⟩,⟨⟨Z484,(R (R Z4715 u117 117) u124 124),Z484,Z484⟩,⟨Z1385,Z5324,Z1385,Z1385⟩,⟨Z2247,Z5758,Z2247,Z2247⟩,⟨(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),Z6874,(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z625 u15 15),(R Z4844 u100 100),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z5419 u93 93) u100 100),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u79 Z2431 79),Z6028,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3472,Z7073,Z3472,Z3472⟩⟩,⟨⟨(R u65 Z849 65),(R Z4966 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1839,(R Z5510 u93 93),Z1839,Z1839⟩,⟨Z2659,Z6360,Z2659,Z2659⟩,⟨Z3713,Z7701,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3764,Z7810,(R u65 Z22 65)⟩,⟨(R u114 (R u84 Z905 84) 114),Z5005,(R u114 (R u84 Z905 84) 114),(R u114 (R u84 Z905 84) 114)⟩,⟨Z1937,(R Z5546 u93 93),Z1937,Z1937⟩,⟨Z2729,Z6480,Z2729,Z2729⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R Z4211 u22 22),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨Z1182,(R (R Z5249 u22 22) u100 100),Z1182,Z1182⟩,⟨Z2131,(R (R Z5661 u100 100) u124 124),Z2131,Z2131⟩,⟨(R Z2930 u128 128),Z6756,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u79 Z526 79),(R (R Z4782 u22 22) u124 124),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u28 (R Z1419 u20 20) 28),(R Z5350 u124 124),(R u28 (R Z1419 u20 20) 28),(R u28 (R Z1419 u20 20) 28)⟩,⟨Z2281,Z5808,Z2281,Z2281⟩,⟨Z3325,Z6897,Z3325,Z3325⟩⟩,⟨⟨(R Z701 u94 94),(R Z4885 u117 117),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R Z1737 u50 50),(R Z5443 u100 100),(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨Z2498,Z6168,Z2498,Z2498⟩,⟨Z3564,Z7266,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3827,Z7843,(R u65 Z62 65)⟩,⟨Z958,(R (R Z5052 u117 117) u124 124),Z958,Z958⟩,⟨Z1972,(R (R Z5581 u93 93) u117 117),Z1972,Z1972⟩,⟨(R u126 (R u114 Z2815 114) 126),Z6592,(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4371 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1242 57),(R (R Z5275 u22 22) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2188 u122 122),(R (R Z5683 u100 100) u117 117),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u121 Z2961 121),Z6799,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u28 Z556 28),(R Z4801 u100 100),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u62 Z1516 62),Z5374,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2336,(R Z5850 u124 124),Z2336,Z2336⟩,⟨Z3376,Z6933,Z3376,Z3376⟩⟩,⟨⟨Z770,(R Z4930 u22 22),Z770,Z770⟩,⟨Z1790,(R Z5462 u124 124),Z1790,Z1790⟩,⟨(R u114 Z2590 114),Z6236,(R u114 Z2590 114),(R u114 Z2590 114)⟩,⟨Z3611,Z7456,Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z159,Z3863,Z159,Z159⟩,⟨(R (R u84 Z1022 84) u92 92),(R Z5209 u22 22),(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨Z2035,Z5605,Z2035,Z2035⟩,⟨(R u63 Z2842 63),Z6664,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z469,Z4595,Z469,Z469⟩,⟨Z1322,(R (R Z5307 u22 22) u117 117),Z1322,Z1322⟩,⟨Z2235,(R Z5728 u117 117),Z2235,Z2235⟩,⟨(R u57 Z3033 57),Z6852,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z587,Z4828,Z587,Z587⟩,⟨(R u28 Z1611 28),(R Z5395 u124 124),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R u126 Z2394 126),Z5976,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3443,Z7017,Z3443,Z3443⟩⟩,⟨⟨Z797,(R Z4950 u124 124),Z797,Z797⟩,⟨Z1827,(R Z5486 u124 124),Z1827,Z1827⟩,⟨Z2635,Z6308,Z2635,Z2635⟩,⟨Z3666,Z7563,Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z290,Z3885,Z290,Z290⟩,⟨Z1118,(R (R Z5230 u22 22) u93 93),Z1118,Z1118⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),Z5629,(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,⟨Z2897,Z6715,Z2897,Z2897⟩⟩,⟨⟨Z488,Z4735,Z488,Z488⟩,⟨(R Z1390 u92 92),(R Z5330 u93 93),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2251,(R Z5770 u117 117),Z2251,Z2251⟩,⟨(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),Z6878,(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128)⟩⟩,⟨⟨(R u79 Z638 79),Z4850,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u1 Z1666 1),(R Z5423 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2454,Z6044,Z2454,Z2454⟩,⟨Z3496,Z7146,Z3496,Z3496⟩⟩,⟨⟨(R u65 Z856 65),(R Z4971 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1879,(R Z5514 u93 93),Z1879,Z1879⟩,⟨Z2663,Z6400,Z2663,Z2663⟩,⟨Z3719,Z7769,Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3737,Z7787,(R u1 Z6 1)⟩,⟨(R (R Z888 u20 20) u50 50),Z4981,(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,⟨Z1902,(R (R Z5523 u93 93) u100 100),Z1902,Z1902⟩,⟨Z2672,Z6424,Z2672,Z2672⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R Z4003 u100 100),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R Z1128 u94 94),(R Z5236 u22 22),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 Z2095 57),(R Z5636 u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2904 u64 64),Z6724,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨Z493,(R Z4749 u124 124),Z493,Z493⟩,⟨(R u28 Z1397 28),(R Z5337 u93 93),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2256,(R Z5781 u124 124),Z2256,Z2256⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6885,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z657,Z4861,Z657,Z657⟩,⟨(R u65 Z1695 65),(R (R Z5429 u93 93) u124 124),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6068,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3505,Z7166,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3799,Z7824,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u114 Z910 114),Z5026,(R u114 Z910 114),(R u114 Z910 114)⟩,⟨(R Z1950 u46 46),(R (R Z5557 u93 93) u124 124),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R Z2741 u61 61),Z6508,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u7 Z339 7),Z4255,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1205 u20 20) u22 22),(R (R Z5255 u22 22) u100 100),(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨(R Z2162 u46 46),(R (R Z5668 u100 100) u117 117),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z2941 57),Z6763,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u79 Z538 79),Z4788,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1459,(R Z5356 u100 100),Z1459,Z1459⟩,⟨(R (R Z2294 u100 100) u124 124),(R Z5821 u124 124),(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨Z3337,Z6903,Z3337,Z3337⟩⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R (R Z4899 u117 117) u124 124),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨Z1756,(R Z5449 u100 100),Z1756,Z1756⟩,⟨(R Z2506 u128 128),Z6188,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3583,Z7288,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3833,Z7849,(R u65 Z67 65)⟩,⟨(R u84 Z1002 84),(R (R Z5196 u22 22) u100 100),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1981 7),(R Z5589 u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u63 Z2827 63),Z6608,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u65 Z430 65),Z4431,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1276 121),(R (R Z5283 u22 22) u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2207,(R Z5690 u100 100),Z2207,Z2207⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6806,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u28 Z563 28),Z4806,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1558,(R Z5380 u124 124),Z1558,Z1558⟩,⟨Z2346,Z5874,Z2346,Z2346⟩,⟨Z3386,Z6940,Z3386,Z3386⟩⟩,⟨⟨Z778,Z4937,Z778,Z778⟩,⟨(R (R Z1815 u67 67) u100 100),(R Z5469 u117 117),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨(R (R u114 Z2607 114) u122 122),Z6260,(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩,⟨Z3641,Z7484,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3874,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z1047 u22 22),(R Z5214 u22 22),(R Z1047 u22 22),(R Z1047 u22 22)⟩,⟨Z2044,(R Z5613 u117 117),Z2044,Z2044⟩,⟨(R (R (R Z2874 u87 87) u103 103) u117 117),Z6684,(R (R (R Z2874 u87 87) u103 103) u117 117),(R (R (R Z2874 u87 87) u103 103) u117 117)⟩⟩,⟨⟨Z477,(R Z4643 u124 124),Z477,Z477⟩,⟨Z1341,Z5316,Z1341,Z1341⟩,⟨Z2240,Z5744,Z2240,Z2240⟩,⟨(R (R Z3069 u124 124) u127 127),Z6859,(R (R Z3069 u124 124) u127 127),(R (R Z3069 u124 124) u127 127)⟩⟩,⟨⟨(R Z596 u92 92),Z4835,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1620,(R Z5408 u117 117),Z1620,Z1620⟩,⟨(R u63 Z2407 63),Z6000,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3452,Z7055,Z3452,Z3452⟩⟩,⟨⟨(R u1 Z814 1),Z4956,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1832,(R Z5499 u117 117),Z1832,Z1832⟩,⟨Z2649,Z6332,Z2649,Z2649⟩,⟨Z3689,Z7613,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3756,Z7793,(R u1 Z13 1)⟩,⟨(R u114 (R u84 Z894 84) 114),(R Z4987 u117 117),(R u114 (R u84 Z894 84) 114),(R u114 (R u84 Z894 84) 114)⟩,⟨(R (R Z1922 u69 69) u117 117),(R (R Z5529 u93 93) u100 100),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R (R Z2690 u20 20) u50 50),Z6444,(R (R Z2690 u20 20) u50 50),(R (R Z2690 u20 20) u50 50)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4115 u124 124),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1139 7),(R Z5240 u22 22),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2117 121),(R Z5647 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2917,Z6731,Z2917,Z2917⟩⟩,⟨⟨Z517,(R (R Z4772 u22 22) u100 100),Z517,Z517⟩,⟨(R u28 Z1404 28),Z5342,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2260,(R Z5792 u117 117),Z2260,Z2260⟩,⟨Z3317,Z6889,Z3317,Z3317⟩⟩,⟨⟨(R Z675 u46 46),Z4868,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u65 Z1703 65),Z5434,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2481,Z6104,Z2481,Z2481⟩,⟨Z3521,Z7198,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3805,Z7828,(R u1 Z38 1)⟩,⟨(R Z940 u20 20),(R Z5034 u124 124),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1957,(R Z5563 u93 93),Z1957,Z1957⟩,⟨Z2772,Z6528,Z2772,Z2772⟩⟩,⟨⟨(R u7 Z343 7),(R Z4299 u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1219 84),(R (R Z5264 u22 22) u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2175,(R Z5673 u100 100),Z2175,Z2175⟩,⟨(R u121 Z2954 121),Z6785,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z548,Z4792,Z548,Z548⟩,⟨(R Z1471 u61 61),(R (R Z5361 u100 100) u124 124),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2313,(R Z5832 u117 117),Z2313,Z2313⟩,⟨Z3353,Z6918,Z3353,Z3353⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R (R Z4923 u22 22) u93 93),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1765,Z5454,Z1765,Z1765⟩,⟨(R u57 Z2522 57),Z6208,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3591,Z7298,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3840,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1009 84),(R Z5200 u22 22),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u7 Z1990 7),(R Z5595 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2831,Z6636,Z2831,Z2831⟩⟩,⟨⟨Z452,(R Z4463 u124 124),Z452,Z452⟩,⟨(R u28 Z1289 28),(R Z5293 u22 22),(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨Z2220,(R (R Z5700 u100 100) u124 124),Z2220,Z2220⟩,⟨(R u57 Z3020 57),Z6813,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z573,(R Z4811 u124 124),Z573,Z573⟩,⟨(R u63 Z1568 63),(R Z5386 u117 117),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u126 Z2382 126),Z5910,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3422,Z6947,Z3422,Z3422⟩⟩,⟨⟨(R u79 Z785 79),Z4941,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1820,Z5474,Z1820,Z1820⟩,⟨(R (R u114 Z2612 114) u122 122),Z6276,(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩,⟨Z3647,Z7534,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3878,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R Z5220 u22 22) u124 124),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117)⟩,⟨Z2052,Z5618,Z2052,Z2052⟩,⟨Z2878,Z6700,Z2878,Z2878⟩⟩,⟨⟨Z481,(R Z4695 u117 117),Z481,Z481⟩,⟨Z1358,Z5320,Z1358,Z1358⟩,⟨Z2244,Z5753,Z2244,Z2244⟩,⟨(R Z3092 u64 64),Z6866,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z609,(R Z4840 u100 100),Z609,Z609⟩,⟨(R (R Z1653 u92 92) u94 94),(R (R Z5413 u117 117) u124 124),(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨(R u63 Z2418 63),Z6016,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3469,Z7064,Z3469,Z3469⟩⟩,⟨⟨(R u65 Z843 65),(R Z4962 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1836,(R (R Z5504 u117 117) u124 124),Z1836,Z1836⟩,⟨Z2656,Z6348,Z2656,Z2656⟩,⟨Z3708,Z7628,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3760,Z7801,(R u1 Z17 1)⟩,⟨(R u84 Z902 84),(R Z4997 u100 100),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1928,(R Z5534 u93 93),Z1928,Z1928⟩,⟨(R u84 Z2699 84),Z6468,(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4197 u22 22) u93 93),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1146 7),(R (R Z5245 u22 22) u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2125 121),(R Z5655 u100 100),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2926 u128 128),Z6749,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨Z522,(R Z4777 u22 22),Z522,Z522⟩,⟨(R u28 Z1413 28),Z5347,(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨Z2269,Z5799,Z2269,Z2269⟩,⟨Z3321,Z6894,Z3321,Z3321⟩⟩,⟨⟨Z689,(R Z4874 u124 124),Z689,Z689⟩,⟨Z1723,(R Z5439 u117 117),Z1723,Z1723⟩,⟨Z2489,Z6124,Z2489,Z2489⟩,⟨Z3547,Z7260,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3823,Z7833,(R u1 Z42 1)⟩,⟨(R u84 Z945 84),(R Z5040 u124 124),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1966,(R (R Z5577 u93 93) u117 117),Z1966,Z1966⟩,⟨(R u126 (R u114 Z2809 114) 126),Z6580,(R u126 (R u114 Z2809 114) 126),(R u126 (R u114 Z2809 114) 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4351,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1232 u72 72) u87 87),(R Z5272 u22 22),(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨(R Z2185 u122 122),(R (R Z5678 u100 100) u124 124),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u121 Z2958 121),Z6789,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z553,(R Z4797 u124 124),Z553,Z553⟩,⟨(R u62 Z1507 62),Z5370,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5844,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3372,Z6925,Z3372,Z3372⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R Z4927 u22 22),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1782,Z5459,Z1782,Z1782⟩,⟨(R u121 Z2547 121),Z6224,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3606,Z7373,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3860,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u84 Z1018 84) u92 92),(R Z5205 u22 22),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨(R u7 Z1996 7),Z5600,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2837,Z6652,Z2837,Z2837⟩⟩,⟨⟨Z460,Z4535,Z460,Z460⟩,⟨(R u28 Z1300 28),(R (R Z5303 u22 22) u117 117),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2230,Z5722,Z2230,Z2230⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6848,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z581,(R (R Z4824 u93 93) u124 124),Z581,Z581⟩,⟨Z1606,Z5392,Z1606,Z1606⟩,⟨(R u126 Z2390 126),Z5964,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3428,Z7004,Z3428,Z3428⟩⟩,⟨⟨(R u79 Z791 79),Z4947,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1824,Z5483,Z1824,Z1824⟩,⟨Z2623,Z6296,Z2623,Z2623⟩,⟨Z3656,Z7557,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R Z268 u22 22),Z3882,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1105,(R (R Z5225 u22 22) u93 93),Z1105,Z1105⟩,⟨(R (R Z2077 u100 100) u103 103),(R Z5623 u124 124),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨Z2885,Z6712,Z2885,Z2885⟩⟩,⟨⟨Z485,(R Z4721 u124 124),Z485,Z485⟩,⟨Z1387,(R Z5325 u124 124),Z1387,Z1387⟩,⟨Z2248,(R Z5759 u124 124),Z2248,Z2248⟩,⟨(R u126 Z3197 126),Z6875,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u79 Z626 79),(R (R Z4845 u100 100) u117 117),(R u79 Z626 79),(R u79 Z626 79)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R Z5420 u93 93),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R u79 Z2434 79),Z6032,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3489,Z7074,Z3489,Z3489⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4967 u93 93) u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1842,(R Z5511 u93 93),Z1842,Z1842⟩,⟨Z2660,Z6368,Z2660,Z2660⟩,⟨Z3715,Z7717,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3784,Z7812,(R u65 Z23 65)⟩,⟨(R u114 (R u84 Z906 84) 114),(R Z5010 u124 124),(R u114 (R u84 Z906 84) 114),(R u114 (R u84 Z906 84) 114)⟩,⟨(R Z1945 u46 46),(R Z5548 u93 93),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2731,Z6484,Z2731,Z2731⟩⟩,⟨⟨(R u7 Z335 7),(R Z4235 u22 22),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1191,(R (R Z5250 u22 22) u100 100),Z1191,Z1191⟩,⟨Z2136,(R Z5663 u100 100),Z2136,Z2136⟩,⟨(R u57 Z2933 57),Z6757,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z529,Z4784,Z529,Z529⟩,⟨(R u28 (R Z1420 u20 20) 28),(R Z5352 u100 100),(R u28 (R Z1420 u20 20) 28),(R u28 (R Z1420 u20 20) 28)⟩,⟨(R (R Z2289 u100 100) u124 124),(R Z5809 u124 124),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3326,Z6898,Z3326,Z3326⟩⟩,⟨⟨(R Z702 u94 94),Z4886,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1743,(R Z5444 u100 100),Z1743,Z1743⟩,⟨(R Z2501 u128 128),Z6172,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3566,Z7267,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3828,Z7844,(R u65 Z63 65)⟩,⟨(R (R Z969 u67 67) u87 87),(R Z5054 u124 124),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1973,(R (R (R Z5582 u93 93) u117 117) u124 124),Z1973,Z1973⟩,⟨(R u126 (R u114 Z2816 114) 126),Z6596,(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4403 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1248 57),(R Z5278 u22 22),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2189,(R Z5684 u100 100),Z2189,Z2189⟩,⟨(R u121 Z2962 121),Z6800,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z557,Z4802,Z557,Z557⟩,⟨(R u62 Z1519 62),Z5375,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2339,(R Z5863 u117 117),Z2339,Z2339⟩,⟨Z3378,Z6935,Z3378,Z3378⟩⟩,⟨⟨Z771,(R Z4932 u22 22),Z771,Z771⟩,⟨Z1791,Z5464,Z1791,Z1791⟩,⟨(R u114 Z2596 114),Z6240,(R u114 Z2596 114),(R u114 Z2596 114)⟩,⟨Z3613,Z7457,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3864,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1023,(R (R Z5210 u22 22) u100 100),Z1023,Z1023⟩,⟨Z2036,(R Z5606 u124 124),Z2036,Z2036⟩,⟨(R u63 Z2843 63),Z6668,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨Z470,Z4601,Z470,Z470⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z5308 u22 22) u117 117) u124 124),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2236,Z5729,Z2236,Z2236⟩,⟨(R u57 Z3034 57),Z6855,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z590,Z4829,Z590,Z590⟩,⟨(R u28 Z1612 28),Z5398,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2396,Z5980,Z2396,Z2396⟩,⟨Z3445,Z7031,Z3445,Z3445⟩⟩,⟨⟨Z800,(R Z4952 u93 93),Z800,Z800⟩,⟨Z1828,Z5489,Z1828,Z1828⟩,⟨Z2638,Z6316,Z2638,Z2638⟩,⟨Z3671,Z7566,Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z291,Z3886,Z291,Z291⟩,⟨(R Z1123 u94 94),(R (R (R Z5231 u22 22) u93 93) u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2083,(R Z5630 u124 124),Z2083,Z2083⟩,⟨(R Z2899 u64 64),Z6716,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨Z489,Z4736,Z489,Z489⟩,⟨(R Z1391 u92 92),(R Z5332 u93 93),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2252,Z5771,Z2252,Z2252⟩,⟨(R u63 Z3228 63),Z6879,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R (R Z650 u69 69) u93 93),Z4852,(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨(R u1 Z1672 1),(R Z5424 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2459,Z6048,Z2459,Z2459⟩,⟨Z3498,Z7147,Z3498,Z3498⟩⟩,⟨⟨Z859,(R (R Z4975 u93 93) u117 117),Z859,Z859⟩,⟨Z1885,(R Z5516 u93 93),Z1885,Z1885⟩,⟨Z2664,Z6404,Z2664,Z2664⟩,⟨Z3722,Z7771,Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3738,Z7790,(R u1 Z7 1)⟩,⟨(R (R (R Z890 u20 20) u22 22) u50 50),Z4983,(R (R (R Z890 u20 20) u22 22) u50 50),(R (R (R Z890 u20 20) u22 22) u50 50)⟩,⟨(R (R Z1919 u69 69) u103 103),(R (R Z5524 u93 93) u100 100),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨Z2674,Z6428,Z2674,Z2674⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z4031,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u7 Z1132 7),(R Z5237 u22 22),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2099 57),(R Z5643 u117 117),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2910,Z6725,Z2910,Z2910⟩⟩,⟨⟨(R Z514 u15 15),(R Z4768 u22 22),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u28 Z1398 28),(R (R Z5338 u93 93) u124 124),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2257,(R Z5783 u117 117),Z2257,Z2257⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6886,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z663,(R Z4864 u117 117),Z663,Z663⟩,⟨(R u65 Z1698 65),(R Z5431 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6076,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3506,Z7169,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z35,Z3800,Z7825,Z35⟩,⟨Z917,(R Z5027 u124 124),Z917,Z917⟩,⟨Z1951,(R Z5559 u93 93),Z1951,Z1951⟩,⟨(R Z2743 u61 61),Z6512,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u7 Z340 7),Z4263,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1206 u22 22),(R (R (R Z5256 u22 22) u100 100) u124 124),(R Z1206 u22 22),(R Z1206 u22 22)⟩,⟨Z2166,(R Z5669 u100 100),Z2166,Z2166⟩,⟨(R u57 Z2945 57),Z6764,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z543 u67 67),Z4789,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1461,(R Z5358 u100 100),Z1461,Z1461⟩,⟨Z2295,(R Z5828 u117 117),Z2295,Z2295⟩,⟨Z3341,Z6909,Z3341,Z3341⟩⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R Z4901 u124 124),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R u114 Z1757 114),(R (R Z5450 u100 100) u117 117),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨Z2507,Z6192,Z2507,Z2507⟩,⟨Z3585,Z7289,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3835,Z7850,(R u65 Z68 65)⟩,⟨(R u84 Z1003 84),(R Z5197 u22 22),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u7 Z1984 7),(R Z5591 u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2828,Z6620,Z2828,Z2828⟩⟩,⟨⟨Z436,Z4451,Z436,Z436⟩,⟨(R u121 Z1277 121),(R (R Z5288 u22 22) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2210,(R (R Z5691 u100 100) u124 124),Z2210,Z2210⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6810,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z564,Z4808,Z564,Z564⟩,⟨(R u63 Z1560 63),Z5382,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2347,Z5890,Z2347,Z2347⟩,⟨Z3388,Z6941,Z3388,Z3388⟩⟩,⟨⟨(R Z779 u15 15),(R Z4938 u93 93),(R Z779 u15 15),(R Z779 u15 15)⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),Z5470,(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,⟨(R (R u114 Z2608 114) u122 122),Z6264,(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,⟨Z3642,Z7485,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3875,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1049,(R Z5217 u22 22),Z1049,Z1049⟩,⟨Z2047,Z5614,Z2047,Z2047⟩,⟨(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),Z6685,(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127)⟩⟩,⟨⟨Z478,Z4653,Z478,Z478⟩,⟨(R u28 Z1346 28),Z5317,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2241,(R Z5745 u124 124),Z2241,Z2241⟩,⟨(R u28 Z3080 28),Z6861,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨(R Z597 u92 92),(R Z4836 u124 124),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u28 Z1623 28),Z5409,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R u63 Z2409 63),Z6004,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3454,Z7059,Z3454,Z3454⟩⟩,⟨⟨(R u1 Z817 1),Z4958,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1833,Z5500,Z1833,Z1833⟩,⟨Z2651,Z6336,Z2651,Z2651⟩,⟨Z3690,Z7625,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3757,Z7797,(R u1 Z14 1)⟩,⟨(R u114 Z897 114),Z4988,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z5530 u93 93) u100 100) u124 124),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R Z2691 u20 20),Z6448,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4189 u22 22),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u7 Z1141 7),(R Z5242 u22 22),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2119 121),(R (R Z5648 u117 117) u124 124),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2920,Z6732,Z2920,Z2920⟩⟩,⟨⟨(R Z518 u15 15),(R Z4774 u22 22),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u28 Z1406 28),Z5343,(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨Z2261,Z5793,Z2261,Z2261⟩,⟨Z3318,Z6890,Z3318,Z3318⟩⟩,⟨⟨(R Z677 u46 46),Z4869,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u65 Z1704 65),Z5435,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2482,Z6112,Z2482,Z2482⟩,⟨Z3524,Z7203,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3806,Z7829,(R u1 Z39 1)⟩,⟨(R Z941 u20 20),Z5037,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1962,(R (R Z5564 u93 93) u124 124),Z1962,Z1962⟩,⟨(R u62 Z2774 62),Z6532,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4307 u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1221 84),(R Z5265 u22 22),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2177,(R Z5675 u100 100),Z2177,Z2177⟩,⟨(R u121 Z2955 121),Z6786,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u28 Z549 28),Z4794,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R Z1472 u61 61),Z5366,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z5833 u117 117) u124 124),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3355,Z6919,Z3355,Z3355⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R Z4924 u22 22),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1768,Z5455,Z1768,Z1768⟩,⟨(R u121 (R u114 Z2535 114) 121),Z6212,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,⟨Z3594,Z7299,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3854,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1012 84),(R Z5201 u22 22),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u7 Z1992 7),(R (R Z5596 u100 100) u124 124),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2832,Z6644,Z2832,Z2832⟩⟩,⟨⟨Z453,(R Z4477 u100 100),Z453,Z453⟩,⟨(R u28 Z1290 28),(R (R Z5294 u22 22) u117 117),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2222,(R (R Z5702 u100 100) u117 117),Z2222,Z2222⟩,⟨(R u57 Z3021 57),Z6817,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z574,(R Z4813 u93 93),Z574,Z574⟩,⟨(R Z1574 u15 15),Z5387,(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨(R u126 Z2384 126),Z5942,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3424,Z6974,Z3424,Z3424⟩⟩,⟨⟨(R u79 Z787 79),Z4942,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1821,Z5476,Z1821,Z1821⟩,⟨Z2613,Z6284,Z2613,Z2613⟩,⟨Z3649,Z7538,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3879,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R Z5222 u22 22) u93 93),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨Z2053,Z5620,Z2053,Z2053⟩,⟨Z2879,Z6704,Z2879,Z2879⟩⟩,⟨⟨Z482,Z4699,Z482,Z482⟩,⟨Z1381,Z5322,Z1381,Z1381⟩,⟨Z2245,Z5754,Z2245,Z2245⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6867,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z620 u15 15),(R Z4841 u100 100),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5415 u124 124),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R Z2423 u15 15),Z6020,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3470,Z7069,Z3470,Z3470⟩⟩,⟨⟨(R u65 Z845 65),Z4963,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1837,(R Z5506 u124 124),Z1837,Z1837⟩,⟨Z2657,Z6352,Z2657,Z2657⟩,⟨Z3710,Z7682,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3762,Z7804,(R u1 Z18 1)⟩,⟨(R u114 (R u84 Z903 84) 114),(R Z4999 u100 100),(R u114 (R u84 Z903 84) 114),(R u114 (R u84 Z903 84) 114)⟩,⟨Z1931,(R Z5535 u93 93),Z1931,Z1931⟩,⟨(R u114 (R u84 Z2705 84) 114),Z6472,(R u114 (R u84 Z2705 84) 114),(R u114 (R u84 Z2705 84) 114)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4201 u22 22),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1148 7),(R (R Z5247 u22 22) u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2126 121),(R Z5658 u100 100),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2927,Z6752,Z2927,Z2927⟩⟩,⟨⟨Z523,(R (R Z4780 u22 22) u117 117),Z523,Z523⟩,⟨(R u28 (R Z1415 u20 20) 28),(R Z5348 u117 117),(R u28 (R Z1415 u20 20) 28),(R u28 (R Z1415 u20 20) 28)⟩,⟨Z2272,(R Z5800 u124 124),Z2272,Z2272⟩,⟨Z3322,Z6895,Z3322,Z3322⟩⟩,⟨⟨Z691,Z4876,Z691,Z691⟩,⟨Z1727,Z5440,Z1727,Z1727⟩,⟨Z2491,Z6128,Z2491,Z2491⟩,⟨Z3548,Z7264,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3825,Z7837,(R u1 Z43 1)⟩,⟨(R u84 Z947 84),(R Z5049 u124 124),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1968,(R Z5578 u93 93),Z1968,Z1968⟩,⟨(R u126 Z2812 126),Z6584,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4361 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1235,(R (R Z5273 u22 22) u117 117),Z1235,Z1235⟩,⟨(R Z2186 u122 122),(R Z5680 u100 100),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u121 Z2959 121),Z6794,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u28 Z554 28),(R Z4799 u93 93),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u62 Z1510 62),(R Z5371 u124 124),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2321 u61 61),(R Z5845 u124 124),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3373,Z6928,Z3373,Z3373⟩⟩,⟨⟨(R u79 Z754 79),(R Z4928 u22 22),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1787,(R Z5460 u117 117),Z1787,Z1787⟩,⟨(R u121 Z2548 121),Z6228,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3609,Z7392,Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z141,Z3861,Z141,Z141⟩,⟨(R (R u84 Z1020 84) u92 92),(R (R Z5206 u22 22) u124 124),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R u7 Z1997 7),Z5603,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2838,Z6656,Z2838,Z2838⟩⟩,⟨⟨Z461,Z4571,Z461,Z461⟩,⟨(R u28 Z1302 28),(R Z5304 u22 22),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2232,(R Z5723 u124 124),Z2232,Z2232⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6849,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z583,(R Z4826 u100 100),Z583,Z583⟩,⟨(R u28 Z1607 28),(R Z5393 u117 117),(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨(R u126 Z2391 126),Z5968,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3430,Z7011,Z3430,Z3430⟩⟩,⟨⟨(R u79 Z794 79),(R Z4948 u117 117),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1825,(R Z5484 u117 117),Z1825,Z1825⟩,⟨Z2632,Z6300,Z2632,Z2632⟩,⟨Z3658,Z7558,Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z269,Z3883,Z269,Z269⟩,⟨Z1108,(R (R Z5227 u22 22) u93 93),Z1108,Z1108⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),Z5627,(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,⟨Z2888,Z6713,Z2888,Z2888⟩⟩,⟨⟨Z486,(R Z4723 u124 124),Z486,Z486⟩,⟨(R Z1388 u92 92),(R Z5327 u93 93),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2249,Z5761,Z2249,Z2249⟩,⟨(R u126 Z3198 126),Z6876,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u79 Z629 79),(R Z4846 u100 100),(R u79 Z629 79),(R u79 Z629 79)⟩,⟨Z1659,(R Z5421 u93 93),Z1659,Z1659⟩,⟨(R u79 Z2440 79),Z6036,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3493,Z7075,Z3493,Z3493⟩⟩,⟨⟨(R u65 Z853 65),(R Z4968 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1844,(R Z5512 u93 93),Z1844,Z1844⟩,⟨Z2661,Z6392,Z2661,Z2661⟩,⟨Z3716,Z7727,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3787,Z7813,(R u65 Z31 65)⟩,⟨Z907,Z5014,Z907,Z907⟩,⟨(R Z1946 u46 46),(R (R Z5549 u93 93) u124 124),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2735,Z6488,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4239 u22 22) u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1202,(R (R Z5251 u22 22) u100 100),Z1202,Z1202⟩,⟨(R Z2157 u46 46),(R Z5664 u100 100),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2935 57),Z6758,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u79 Z531 79),(R Z4785 u93 93),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1449,(R Z5353 u100 100),Z1449,Z1449⟩,⟨(R Z2290 u100 100),(R (R Z5812 u117 117) u124 124),(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3328,Z6899,Z3328,Z3328⟩⟩,⟨⟨(R Z703 u94 94),(R Z4887 u124 124),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u114 Z1744 114),(R Z5445 u100 100),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R Z2503 u128 128),Z6176,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3570,Z7273,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3829,Z7845,(R u65 Z64 65)⟩,⟨(R u84 Z997 84),(R Z5193 u22 22),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1974,(R (R Z5584 u93 93) u124 124),Z1974,Z1974⟩,⟨(R u126 Z2818 126),Z6597,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4405 u93 93) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1265 121),(R Z5280 u22 22),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2194,(R (R Z5685 u100 100) u124 124),Z2194,Z2194⟩,⟨(R u121 Z2963 121),Z6801,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u28 Z558 28),Z4803,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1553,Z5377,Z1553,Z1553⟩,⟨Z2342,(R (R Z5864 u117 117) u124 124),Z2342,Z2342⟩,⟨Z3382,Z6937,Z3382,Z3382⟩⟩,⟨⟨Z774,(R (R Z4933 u22 22) u117 117),Z774,Z774⟩,⟨Z1805,Z5465,Z1805,Z1805⟩,⟨(R u114 Z2598 114),Z6244,(R u114 Z2598 114),(R u114 Z2598 114)⟩,⟨Z3619,Z7460,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z163,Z3866,Z163,Z163⟩,⟨Z1038,(R Z5211 u22 22),Z1038,Z1038⟩,⟨Z2038,Z5608,Z2038,Z2038⟩,⟨Z2848,Z6672,Z2848,Z2848⟩⟩,⟨⟨Z472,Z4603,Z472,Z472⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R Z5310 u22 22) u124 124),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2237,(R Z5730 u124 124),Z2237,Z2237⟩,⟨(R u121 Z3058 121),Z6856,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z593 u92 92),Z4831,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1614,(R Z5399 u117 117),Z1614,Z1614⟩,⟨Z2401,Z5984,Z2401,Z2401⟩,⟨Z3446,Z7033,Z3446,Z3446⟩⟩,⟨⟨Z803,Z4953,Z803,Z803⟩,⟨Z1829,(R Z5490 u117 117),Z1829,Z1829⟩,⟨Z2642,Z6320,Z2642,Z2642⟩,⟨Z3672,Z7574,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z292,Z3997,Z292,Z292⟩,⟨(R Z1124 u94 94),(R (R Z5232 u22 22) u93 93),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 Z2086 57),Z5633,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2900 u64 64),Z6718,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z490,Z4738,Z490,Z490⟩,⟨(R Z1392 u92 92),(R Z5333 u93 93),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2253,(R Z5772 u124 124),Z2253,Z2253⟩,⟨(R u63 Z3229 63),Z6880,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z652,Z4856,Z652,Z652⟩,⟨(R u65 Z1689 65),(R Z5426 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2461,Z6052,Z2461,Z2461⟩,⟨Z3500,Z7158,Z3500,Z3500⟩⟩,⟨⟨Z864,(R (R Z4977 u93 93) u124 124),Z864,Z864⟩,⟨Z1888,(R (R Z5517 u93 93) u117 117),Z1888,Z1888⟩,⟨Z2665,Z6408,Z2665,Z2665⟩,⟨Z3732,Z7775,Z3732,Z3732⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37976 ok37976)
