import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s41278 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244363) (lf 828759099599880230) (lf 57349)) (node (lf 106113677910173) (lf 1116978477548240924) (lf 106113677910173) (lf 106113677910173)) (node (lf 6778560579) (lf 1103503964429336596) (lf 6778560579) (lf 6778560579)) (node (lf 127008828350631) (lf 7231916387398939181068) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 79174032212100) (lf 3408249) (lf 127556101013566) (lf 79174032212100)) (node (lf 90068884478223274941366282) (lf 11543412780) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731147) (lf 1103503967784779846) (lf 7449731147) (lf 7449731147)) (node (lf 140203907735759) (lf 6494019607249497178132) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10805715085) (lf 1008900880973791243) (lf 10805715085) (lf 10805715085)) (node (lf 62125695672361) (lf 15704342612) (lf 62125695672361) (lf 62125695672361)) (node (lf 1108007568621060294) (lf 8191075019440519381000) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 17114783927) (lf 7674728322658879438870) (lf 17114783927) (lf 17114783927))) (node (node (lf 10537361555) (lf 1080983764853276683) (lf 10537361555) (lf 10537361555)) (node (lf 11946770586) (lf 1117015860944044108) (lf 11946770586) (lf 11946770586)) (node (lf 14967070927) (lf 8781623031379431981064) (lf 14967070927) (lf 14967070927)) (node (lf 3277079) (lf 7305766425083811184672) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335429) (lf 3391835) (lf 1044939578295173158) (lf 1335429)) (node (lf 3422871587) (lf 139648446742556) (lf 3422871587) (lf 3422871587)) (node (lf 13893165251) (lf 1103489671583268896) (lf 13893165251) (lf 13893165251)) (node (lf 136355549880550) (lf 7674755338759085572108) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 80999653353768227677749252) (lf 100064618266635) (lf 972891881070067792) (lf 80999653353768227677749252)) (node (lf 3020251149) (lf 1053936877918912556) (lf 3020251149) (lf 3020251149)) (node (lf 7583965263) (lf 5903588682303826657288) (lf 7583965263) (lf 7583965263)) (node (lf 62129856716849) (lf 7453367392674450538516) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10403094675) (lf 15033491552) (lf 10403094675) (lf 10403094675)) (node (lf 864788446912544912) (lf 139653010145376) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8120901657) (lf 7305658325498614562824) (lf 8120901657) (lf 8120901657)) (node (lf 2007261) (lf 7305631313796454940698) (lf 2007261) (lf 2007261))) (node (node (lf 10477894764999764770828) (lf 85764591550488) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12953575583) (lf 1053968763756265556) (lf 12953575583) (lf 12953575583)) (node (lf 1585320401054597152) (lf 7969660049559096819724) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3244321) (lf 7231871364596804927524) (lf 3244321) (lf 3244321)))) (node (node (node (lf 4630585349) (lf 3375461) (lf 7969786166841337839658) (lf 4630585349)) (node (lf 10773348923200854310916) (lf 12885426216) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1477229061658427400) (lf 1103500667102363686) (lf 1477229061658427400) (lf 1477229061658427400)) (node (lf 131407411962027) (lf 6051225691885624573972) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 385031) (lf 9060384792) (lf 7674737355146901635140) (lf 385031)) (node (lf 792728653582860428) (lf 12214501430) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1728595) (lf 7305577260705321746440) (lf 1728595) (lf 1728595)) (node (lf 1085498367650955440) (lf 6051252714582900473878) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10000416900) (lf 1008906378532012043) (lf 10000416900) (lf 10000416900)) (node (lf 11437512784544503578662) (lf 9371810780636921724982) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610245066955) (lf 891813890416492552) (lf 122610245066955) (lf 122610245066955)) (node (lf 1148553160883421374) (lf 1044942876024799258) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1302559) (lf 14630469656) (lf 1302559) (lf 1302559)) (node (lf 4362592305) (lf 9150666050922397696102) (lf 4362592305) (lf 4362592305)) (node (lf 1859683) (lf 7453178237092054122508) (lf 1859683) (lf 1859683)) (node (lf 3244331) (lf 7969786163542802956324) (lf 3244331) (lf 3244331)))) (node (node (node (lf 7231862348606289805445) (lf 3260783) (lf 1071957878195994672) (lf 7231862348606289805445)) (node (lf 127005875364007) (lf 131948912148520) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535388921925) (lf 134705074077790) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856897103) (lf 6272631656766815633428) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1433759) (lf 1105960) (lf 7969930297422576746566) (lf 1433759)) (node (lf 11879702699) (lf 131954281152576) (lf 11879702699) (lf 11879702699)) (node (lf 14967054547) (lf 7969669054559328321544) (lf 14967054547) (lf 14967054547)) (node (lf 1728691) (lf 828759098526138390) (lf 1728691) (lf 1728691))) (node (node (lf 48929945346069) (lf 123151745384459) (lf 48929945346069) (lf 48929945346069)) (node (lf 9076626847213796245654) (lf 8486511185782886891584) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825498701903) (lf 1044942874816839688) (lf 69825498701903) (lf 69825498701903)) (node (lf 3195149) (lf 7305658338692754096160) (lf 3195149) (lf 3195149))) (node (node (lf 12819095707) (lf 131948912148504) (lf 12819095707) (lf 12819095707)) (node (lf 5033746499) (lf 1103492968507588616) (lf 5033746499) (lf 5033746499)) (node (lf 1892455) (lf 7305649320498383061004) (lf 1892455) (lf 1892455)) (node (lf 3326271) (lf 7969876235535350530084) (lf 3326271) (lf 3326271))))) (node (node (node (node (lf 155655) (lf 3391821) (lf 1044931881713664038) (lf 155655)) (node (lf 123705863938193) (lf 774704904525938716) (lf 123705863938193) (lf 123705863938193)) (node (lf 5167947781) (lf 134702523662358) (lf 5167947781) (lf 5167947781)) (node (lf 135805189808295) (lf 882806691430170636) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 9664798852) (lf 3506553) (lf 972885284000301124) (lf 9664798852)) (node (lf 11611234467) (lf 126455380754476) (lf 11611234467) (lf 11611234467)) (node (lf 14027448523) (lf 134705745313866) (lf 14027448523) (lf 14027448523)) (node (lf 131407411994799) (lf 7305703368091958116372) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 11879456905) (lf 1144008872681259052) (lf 11879456905) (lf 11879456905)) (node (lf 62125695639569) (lf 123159932829786) (lf 62125695639569) (lf 62125695639569)) (node (lf 1108007568620961942) (lf 6493992579054663139336) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 2039929) (lf 7969885235038023893014) (lf 2039929) (lf 2039929))) (node (node (lf 14698111123) (lf 1053965465221333003) (lf 14698111123) (lf 14698111123)) (node (lf 368669) (lf 1080990361923141708) (lf 368669) (lf 368669)) (node (lf 140202699612319) (lf 5682263784414951669772) (lf 140202699612319) (lf 140202699612319)) (node (lf 3424537) (lf 7674728328156437577760) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1597575) (lf 3162463) (lf 8191237165519779430438) (lf 1597575)) (node (lf 12013838499) (lf 8855301932278463594524) (lf 12013838499) (lf 12013838499)) (node (lf 5436399685) (lf 134705744969760) (lf 5436399685) (lf 5436399685)) (node (lf 61030076604459) (lf 7969930265536739541004) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 95117487743109) (lf 9060024344) (lf 127558248497246) (lf 95117487743109)) (node (lf 3020201997) (lf 981879283478380588) (lf 3020201997) (lf 3020201997)) (node (lf 7584096337) (lf 7453115184498247565320) (lf 7584096337) (lf 7584096337)) (node (lf 132507192107241) (lf 1044942875622146068) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12013723795) (lf 15435874315) (lf 12013723795) (lf 12013723795)) (node (lf 1080969475564880016) (lf 16643981412) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 52232909840411) (lf 828755799051681800) (lf 52232909840411) (lf 52232909840411)) (node (lf 69826438225983) (lf 828753601236353050) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 86322065875085) (lf 1035913683047514136) (lf 86322065875085) (lf 86322065875085)) (node (lf 140200686117047) (lf 1117021358502264916) (lf 140200686117047) (lf 140200686117047)) (node (lf 123710025179345) (lf 6051207673089068548108) (lf 123710025179345) (lf 123710025179345)) (node (lf 3162407) (lf 7969741127546529169444) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630683653) (lf 3506533) (lf 7305793452179133595690) (lf 4630683653)) (node (lf 11074289796) (lf 15033172008) (lf 11074289796) (lf 11074289796)) (node (lf 99739700883462732043010058) (lf 134702523875376) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1071986469458690218) (lf 7305604288900155785236) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 81605370723245044590002182) (lf 9060515864) (lf 7674755369545411149892) (lf 81605370723245044590002182)) (node (lf 1062946280693858444) (lf 126456051843126) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6107586579) (lf 8191020976244990836744) (lf 6107586579) (lf 6107586579)) (node (lf 811091) (lf 7969714098252183502870) (lf 811091) (lf 811091))) (node (node (lf 30238650343447) (lf 1080963973643681803) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015777091751) (lf 8855446061760190873654) (lf 105015777091751) (lf 105015777091751)) (node (lf 999920078253867210) (lf 999900281473581064) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3260675) (lf 6125057710773940551712) (lf 3260675) (lf 3260675))) (node (node (lf 6375612447) (lf 15704342552) (lf 6375612447) (lf 6375612447)) (node (lf 1441187619047604256) (lf 9372063014101892137072) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6778806307) (lf 6125039685380314759180) (lf 6778806307) (lf 6778806307)) (node (lf 3178801) (lf 891813892295540772) (lf 3178801) (lf 3178801)))) (node (node (node (lf 319495) (lf 3375473) (lf 7969876242132420296752) (lf 319495)) (node (lf 1035927981531652230) (lf 128649974677544) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1495239061920104516) (lf 1103496270666399806) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 69826438291535) (lf 7231862348601457147924) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1187857) (lf 100059182333963) (lf 8781623065464292442182) (lf 1187857)) (node (lf 11745452199) (lf 14630469708) (lf 11745452199) (lf 11745452199)) (node (lf 16577716441) (lf 828747002958528520) (lf 16577716441) (lf 16577716441)) (node (lf 8523817079) (lf 1044931880639922198) (lf 8523817079) (lf 8523817079))) (node (node (lf 18143619751945) (lf 131948912148491) (lf 18143619751945) (lf 18143619751945)) (node (lf 136352328261814) (lf 1080969471202197568) (lf 136352328261814) (lf 136352328261814)) (node (lf 12913288357932669026334) (lf 7969885227341442498568) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 3326221) (lf 7231916398394055458848) (lf 3326221) (lf 3326221))) (node (node (lf 14966841503) (lf 136347495596056) (lf 14966841503) (lf 14966841503)) (node (lf 13624713411) (lf 134705744773128) (lf 13624713411) (lf 13624713411)) (node (lf 13208400238163494748198) (lf 8781388846397831544844) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3547567) (lf 7453376408669798318116) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548875) (lf 3342673) (lf 891813892429758502) (lf 548875)) (node (lf 1008894837821505680) (lf 10469670940) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1614018) (lf 1103496267982045206) (lf 1614018) (lf 1614018)) (node (lf 9076843046387410583718) (lf 7453340366678639755276) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 352267) (lf 3359103) (lf 909835988728627270) (lf 352267)) (node (lf 15771984035) (lf 139649520484396) (lf 15771984035) (lf 15771984035)) (node (lf 13893198023) (lf 1103503968992739416) (lf 13893198023) (lf 13893198023)) (node (lf 140203773452463) (lf 882806691967041556) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14027202705) (lf 622599) (lf 14027202705) (lf 14027202705)) (node (lf 91882494649641645491159056) (lf 131956025983066) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 66526963769429) (lf 7305649318299359805448) (lf 66526963769429) (lf 66526963769429)) (node (lf 25233924184) (lf 7969930271034297679894) (lf 25233924184) (lf 25233924184))) (node (node (lf 18143888236557) (lf 1117015860944044043) (lf 18143888236557) (lf 18143888236557)) (node (lf 69823350956063) (lf 119853479051348) (lf 69823350956063) (lf 69823350956063)) (node (lf 1843297) (lf 6272559594774731063308) (lf 1843297) (lf 1843297)) (node (lf 3244315) (lf 7674737335355692335136) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1335443) (lf 3342687) (lf 1044943976341749798) (lf 1335443)) (node (lf 15235080355) (lf 8486511165991677591580) (lf 15235080355) (lf 15235080355)) (node (lf 5436399625) (lf 1103490771363348516) (lf 5436399625) (lf 5436399625)) (node (lf 1630363545428901930) (lf 6124994653782087483412) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 702640716170477700) (lf 196615) (lf 7969876249829001691198) (lf 702640716170477700)) (node (lf 130304007577771) (lf 9150593961442522431532) (lf 130304007577771) (lf 130304007577771)) (node (lf 132506252353743) (lf 5682263782215928414216) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507191877809) (lf 1044943975133790228) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7748434236364146507923) (lf 15704612970) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388643) (lf 136354877866086) (lf 12282388643) (lf 12282388643)) (node (lf 1558295504352788506) (lf 828759097586614280) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 1720444884026638398) (lf 7453277323980437848090) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 121506840682645) (lf 123151745089560) (lf 121506840682645) (lf 121506840682645)) (node (lf 12819292319) (lf 1080987063388242016) (lf 12819292319) (lf 12819292319)) (node (lf 123709890961569) (lf 7453160222693544607756) (lf 123709890961569) (lf 123709890961569)) (node (lf 3309863) (lf 828755800930730020) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074084997) (lf 3424615) (lf 1044943976610185258) (lf 11074084997)) (node (lf 56628540153895) (lf 16107044904) (lf 56628540153895) (lf 56628540153895)) (node (lf 129206509461699) (lf 1103503966308384816) (lf 129206509461699) (lf 129206509461699)) (node (lf 16175177963) (lf 6125039689778361270292) (lf 16175177963) (lf 16175177963))) (node (node (lf 1433745) (lf 131950455947288) (lf 8191291225207982391364) (lf 1433745)) (node (lf 4228259887) (lf 139650191573046) (lf 4228259887) (lf 4228259887)) (node (lf 14698569923) (lf 6051207670890045292552) (lf 14698569923) (lf 14698569923)) (node (lf 2007267) (lf 828752501456273430) (lf 2007267) (lf 2007267))) (node (node (lf 10256632915856673923078) (lf 1008911876090232843) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 135802102669463) (lf 105559827775552) (lf 135802102669463) (lf 135802102669463)) (node (lf 999919527894007962) (lf 7305766411889671651336) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3514795) (lf 7305649331493499338784) (lf 3514795) (lf 3514795))) (node (node (lf 4228112407) (lf 105559827677208) (lf 4228112407) (lf 4228112407)) (node (lf 106115288670369) (lf 1103466580228128776) (lf 106115288670369) (lf 106115288670369)) (node (lf 15504007331) (lf 7305631306099873546252) (lf 15504007331) (lf 15504007331)) (node (lf 3424567) (lf 127555698196516) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1368199) (lf 3482023) (lf 7969885249331675054128) (lf 1368199)) (node (lf 26940786663433) (lf 1053965465221333032) (lf 26940786663433) (lf 26940786663433)) (node (lf 1495239061920055308) (lf 1103492972534120516) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 110621361574202983892762670) (lf 7969732111551181389844) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 5435957261) (lf 126453166161960) (lf 1044953874765119568) (lf 5435957261)) (node (lf 16040452263) (lf 15704342604) (lf 16040452263) (lf 16040452263)) (node (lf 16577667223) (lf 6051252706886319079432) (lf 16577667223) (lf 16577667223)) (node (lf 8523800631) (lf 972878684648833046) (lf 8523800631) (lf 8523800631))) (node (node (lf 10330573015638421454856) (lf 9060515924) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 16644571321) (lf 6711574604) (lf 16644571321) (lf 16644571321)) (node (lf 123710025195727) (lf 7674755336560062316552) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260687) (lf 1044931881311010848) (lf 3260687) (lf 3260687))) (node (node (lf 53328528777241) (lf 1080987063388209176) (lf 53328528777241) (lf 53328528777241)) (node (lf 14161600707) (lf 134705744805900) (lf 14161600707) (lf 14161600707)) (node (lf 135805726957799) (lf 1044926382410612748) (lf 135805726957799) (lf 135805726957799)) (node (lf 3293511) (lf 1044943976207532068) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473749) (lf 999900283486847014) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 126454307012636) (lf 1335331) (lf 1335331)) (node (lf 13222035588) (lf 1103512760656707606) (lf 13222035588) (lf 13222035588)) (node (lf 136355549880550) (lf 1044942875085275148) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 1400971) (lf 3473791) (lf 127556637884486) (lf 1400971)) (node (lf 3288703019) (lf 981879282807177260) (lf 3288703019) (lf 3288703019)) (node (lf 16040714439) (lf 1103512765488545886) (lf 16040714439) (lf 16040714439)) (node (lf 9372026984762365821102) (lf 127555698065428) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1812111379) (lf 688139) (lf 1812111379) (lf 1812111379)) (node (lf 106114751766673) (lf 126458870415456) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526426865689) (lf 1044925282630533128) (lf 66526426865689) (lf 66526426865689)) (node (lf 1121531563521933496) (lf 6125039693076896153626) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 18143888187405) (lf 1117019160485757030) (lf 18143888187405) (lf 18143888187405)) (node (lf 96114251527134608588390430) (lf 128649974808660) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 53332287299617) (lf 7231790286609372577804) (lf 53332287299617) (lf 53332287299617)) (node (lf 3391773) (lf 8191291205416773091360) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1089541) (lf 3473761) (lf 1044957170481479718) (lf 1089541)) (node (lf 1351717) (lf 1053936877918584872) (lf 1351717) (lf 1351717)) (node (lf 5973254153) (lf 134702523793446) (lf 5973254153) (lf 5973254153)) (node (lf 131407546245291) (lf 7231799298206673846292) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 253969) (lf 105562176487448) (lf 7969885257028256448574) (lf 253969)) (node (lf 97318390243469) (lf 9150666019036560490540) (lf 97318390243469) (lf 97318390243469)) (node (lf 131955422773392) (lf 6493920521460625080328) (lf 131955422773392) (lf 131955422773392)) (node (lf 132506789224625) (lf 1044949472692011028) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 83418980732527781374738436) (lf 16644137080) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1499191) (lf 139653681234026) (lf 1499191) (lf 1499191)) (node (lf 122610379350171) (lf 7969786148149640167432) (lf 122610379350171) (lf 122610379350171)) (node (lf 140204243271902) (lf 127555698114586) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 990879889489084564) (lf 12214255640) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 140200551833775) (lf 1080990361923141732) (lf 140200551833775) (lf 140200551833775)) (node (lf 1013431976714764448) (lf 6272586616372495335436) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3457321) (lf 828759099465662500) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13221601413) (lf 3441003) (lf 891813893100847152) (lf 13221601413)) (node (lf 88859811120685952419553286) (lf 1144019866924613672) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1053955576127045770) (lf 134703463465030) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1957999) (lf 7674566191972782178324) (lf 1957999) (lf 1957999))) (node (node (lf 1695883) (lf 10469212171) (lf 1044953873959813188) (lf 1695883)) (node (lf 7449468971) (lf 123158187999296) (lf 7449468971) (lf 7449468971)) (node (lf 1531272257522515988) (lf 7010438362724686807048) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2023635) (lf 7305658333195195957270) (lf 2023635) (lf 2023635))) (node (node (lf 12282224791) (lf 1144019866924613643) (lf 12282224791) (lf 12282224791)) (node (lf 135802505322647) (lf 1116998268757901376) (lf 135802505322647) (lf 135802505322647)) (node (lf 123160135155868) (lf 7453367386077380771848) (lf 123160135155868) (lf 123160135155868)) (node (lf 3227913) (lf 8781388857392947822624) (lf 3227913) (lf 3227913))) (node (node (lf 10805829783) (lf 5637767192) (lf 10805829783) (lf 10805829783)) (node (lf 106115221553312) (lf 1103478674856214536) (lf 106115221553312) (lf 106115221553312)) (node (lf 195719848542276) (lf 6125057699778824273932) (lf 195719848542276) (lf 195719848542276)) (node (lf 3211583) (lf 8191210142822503530532) (lf 3211583) (lf 3211583)))) (node (node (node (lf 2751602697) (lf 3424627) (lf 8781623053369664536624) (lf 2751602697)) (node (lf 1333091880732508168) (lf 1144046255204073512) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 6376005711) (lf 134705745264708) (lf 6376005711) (lf 6376005711)) (node (lf 132507192090799) (lf 7231871355800711905300) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 3288604689) (lf 11543863340) (lf 1071984269562069086) (lf 3288604689)) (node (lf 35737416622121) (lf 14630469716) (lf 35737416622121) (lf 35737416622121)) (node (lf 16577716423) (lf 7231844327605877866504) (lf 16577716423) (lf 16577716423)) (node (lf 2040055) (lf 7969849206241004863510) (lf 2040055) (lf 2040055))) (node (node (lf 85232590831888008332066826) (lf 139646433132551) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12013887643) (lf 136347495596108) (lf 12013887643) (lf 12013887643)) (node (lf 17114603743) (lf 8191291192222633558024) (lf 17114603743) (lf 17114603743)) (node (lf 3227925) (lf 936849888300892192) (lf 3227925) (lf 3227925))) (node (node (lf 87045020344130017658339344) (lf 1144046255204073496) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 8338874188302428700867) (lf 134702523645972) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805324288167) (lf 7969759128750899150860) (lf 135805324288167) (lf 135805324288167)) (node (lf 3457353) (lf 1044949473765752868) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 90117) (lf 3293515) (lf 7231916401692590342182) (lf 90117)) (node (lf 123705863954589) (lf 94568469331996) (lf 123705863954589) (lf 123705863954589)) (node (lf 55530505150531) (lf 134705744871444) (lf 55530505150531) (lf 55530505150531)) (node (lf 135805726941383) (lf 7453277316283856453644) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 79174032212100) (lf 3424633) (lf 891820490707484740) (lf 79174032212100)) (node (lf 10994736874783047434250) (lf 119858310889516) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6375989319) (lf 134705745281094) (lf 6375989319) (lf 6375989319)) (node (lf 140203907735727) (lf 7969759133148945661972) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 11879456909) (lf 1035922481624170540) (lf 11879456909) (lf 11879456909)) (node (lf 62126769446957) (lf 16107044948) (lf 62126769446957) (lf 62126769446957)) (node (lf 999917878626533526) (lf 1044923083607244808) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 2023655) (lf 7969876227838769135638) (lf 2023655) (lf 2023655))) (node (node (lf 120407060603027) (lf 1144034160575987723) (lf 120407060603027) (lf 120407060603027)) (node (lf 104465551409306) (lf 131948912345164) (lf 104465551409306) (lf 104465551409306)) (node (lf 17114587355) (lf 1044957168468213768) (lf 17114587355) (lf 17114587355)) (node (lf 3293463) (lf 1044939577892519968) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597573) (lf 3440987) (lf 7305793449980110340134) (lf 1597573)) (node (lf 6644097059) (lf 8264961085922410414108) (lf 6644097059) (lf 6644097059)) (node (lf 15503777987) (lf 1103490771094913056) (lf 15503777987) (lf 15503777987)) (node (lf 16644964585) (lf 7969903243938975268876) (lf 16644964585) (lf 16644964585))) (node (node (lf 81000833945388945089052676) (lf 9060319243) (lf 999913478834339920) (lf 81000833945388945089052676)) (node (lf 3288703013) (lf 1080958476085788716) (lf 3288703013) (lf 3288703013)) (node (lf 6510223437) (lf 828739306377019400) (lf 6510223437) (lf 6510223437)) (node (lf 202317723713616) (lf 7674728321559367811092) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 12013707411) (lf 15033524320) (lf 12013707411) (lf 12013707411)) (node (lf 1080969475564880044) (lf 15435874404) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 16711950553) (lf 7674593206973476683784) (lf 16711950553) (lf 16711950553)) (node (lf 1941725) (lf 7453205266386399789082) (lf 1941725) (lf 1941725))) (node (node (lf 88521223397525) (lf 10469212184) (lf 88521223397525) (lf 88521223397525)) (node (lf 17114341567) (lf 1080990361923141716) (lf 17114341567) (lf 17114341567)) (node (lf 123710025212121) (lf 8191020978444014092300) (lf 123710025212121) (lf 123710025212121)) (node (lf 3277089) (lf 7305658340891777351716) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1409392645) (lf 3391845) (lf 1044931881982099498) (lf 1409392645)) (node (lf 94569074278532) (lf 622632) (lf 94569074278532) (lf 94569074278532)) (node (lf 1477229061658411016) (lf 1103503965637296166) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 131407411765419) (lf 6125012668180596998164) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 385055) (lf 119855827861528) (lf 7969885260326791331908) (lf 385055)) (node (lf 1062946280693907620) (lf 119858981978166) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6107603027) (lf 7453151213295266594824) (lf 6107603027) (lf 6107603027)) (node (lf 1085497268139327664) (lf 828750302432985110) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 85771907383428) (lf 100062269456395) (lf 85771907383428) (lf 85771907383428)) (node (lf 105015777091763) (lf 1008906378532192310) (lf 105015777091763) (lf 105015777091763)) (node (lf 122610245066907) (lf 909828288926007304) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162371) (lf 7674737332057157451802) (lf 3162371) (lf 3162371))) (node (node (lf 2214846491) (lf 15033171992) (lf 2214846491) (lf 2214846491)) (node (lf 4362592289) (lf 9372063008604333998182) (lf 4362592289) (lf 4362592289)) (node (lf 6913040483) (lf 7674539165976971395084) (lf 6913040483) (lf 6913040483)) (node (lf 3309867) (lf 1044931881579446308) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1105927) (lf 3285391) (lf 7305766433879904206896) (lf 1105927)) (node (lf 819750800901554310) (lf 136347495530536) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535388921869) (lf 16443572408) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826572574799) (lf 6493992585651732906004) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1695903) (lf 327691) (lf 1044949476047454278) (lf 1695903)) (node (lf 11879702695) (lf 136352327729216) (lf 11879702695) (lf 11879702695)) (node (lf 14564352199) (lf 1044917586049024008) (lf 14564352199) (lf 14564352199)) (node (lf 1108019663920054450) (lf 7231916392896497319958) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 18143619768329) (lf 9060515916) (lf 18143619768329) (lf 18143619768329)) (node (lf 9076653868811560468630) (lf 8855446067257749012544) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825498701855) (lf 8781532959386884407304) (lf 69825498701855) (lf 69825498701855)) (node (lf 3244301) (lf 7969741125347505913888) (lf 3244301) (lf 3244301))) (node (node (lf 14966579355) (lf 6711574552) (lf 14966579355) (lf 14966579355)) (node (lf 5570617411) (lf 1103496267042521096) (lf 5570617411) (lf 5570617411)) (node (lf 61029808136231) (lf 7674584201973245181964) (lf 61029808136231) (lf 61029808136231)) (node (lf 3350935) (lf 8191237164420267802660) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286727) (lf 3440973) (lf 8781442903887011250214) (lf 286727)) (node (lf 123708011454621) (lf 100066027552796) (lf 123708011454621) (lf 123708011454621)) (node (lf 6778691653) (lf 1103486372377247766) (lf 6778691653) (lf 6778691653)) (node (lf 9076870068535266394310) (lf 909828289194442764) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1138699) (lf 3187075) (lf 999906881764573252) (lf 1138699)) (node (lf 129204227498147) (lf 128654404042796) (lf 129204227498147) (lf 129204227498147)) (node (lf 14027448519) (lf 1103500669920936016) (lf 14027448519) (lf 14027448519)) (node (lf 140203773485263) (lf 7674638249566820237332) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 14026940553) (lf 12214255627) (lf 14026940553) (lf 14026940553)) (node (lf 91880723694654925561987088) (lf 14630551642) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1108007568218308758) (lf 828752500516749320) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 206716307161176) (lf 8191246163922941165590) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 8043492070650799079562) (lf 1080987064931844192) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 173727132516380) (lf 1144040757645852748) (lf 173727132516380) (lf 173727132516380)) (node (lf 17114587343) (lf 5903624713299868942348) (lf 17114587343) (lf 17114587343)) (node (lf 3490073) (lf 7969876233336327274528) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1204363) (lf 3211615) (lf 1044942876830105638) (lf 1204363)) (node (lf 15235063971) (lf 1035913683047907356) (lf 15235063971) (lf 15235063971)) (node (lf 5973270597) (lf 134702523777060) (lf 5973270597) (lf 5973270597)) (node (lf 58830516477995) (lf 1044949472155140108) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 95118293082253) (lf 2684551179) (lf 130857454469230) (lf 95118293082253)) (node (lf 11068262641749675245580) (lf 8634058105779951190060) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6510223377) (lf 7674476113383164837896) (lf 6510223377) (lf 6510223377)) (node (lf 132507192107185) (lf 7674737328758622568468) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14161207443) (lf 15704342535) (lf 14161207443) (lf 14161207443)) (node (lf 1080969475564863632) (lf 17046683748) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1558297154224275530) (lf 7231889363602151653384) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 1720444884563640414) (lf 7453250302382673575962) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 121506572230805) (lf 1080949679992307736) (lf 121506572230805) (lf 121506572230805)) (node (lf 140200686117039) (lf 1144042956669141076) (lf 140200686117039) (lf 140200686117039)) (node (lf 123710025179297) (lf 6272568601973985820684) (lf 123710025179297) (lf 123710025179297)) (node (lf 3211559) (lf 8191102056431446442020) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630814725) (lf 3539301) (lf 7674728333653995716650) (lf 4630814725)) (node (lf 94569074278532) (lf 819240) (lf 94569074278532) (lf 94569074278532)) (node (lf 99740291179273090748661770) (lf 1103489672657010736) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1071986469458493610) (lf 7674539170375017906196) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1187979) (lf 126452897726488) (lf 7969903274725300846660) (lf 1187979)) (node (lf 1433647) (lf 128655075131446) (lf 1433647) (lf 1433647)) (node (lf 1794259) (lf 1044916486537379848) (lf 1794259) (lf 1794259)) (node (lf 811059) (lf 1044923084546768918) (lf 811059) (lf 811059))) (node (node (lf 84022336846697872777953286) (lf 105558217064459) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015777091735) (lf 1144014369366769718) (lf 105015777091735) (lf 105015777091735)) (node (lf 999920078253867162) (lf 127555697967112) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3318163) (lf 6493992592248802672672) (lf 3318163) (lf 3318163))) (node (node (lf 2080595991) (lf 16107044888) (lf 2080595991) (lf 2080595991)) (node (lf 106115691389105) (lf 1103458883646619656) (lf 106115691389105) (lf 106115691389105)) (node (lf 7181492323) (lf 6272613637970259607564) (lf 7181492323) (lf 7181492323)) (node (lf 3211569) (lf 936849888569327652) (lf 3211569) (lf 3211569)))) (node (node (node (lf 581639) (lf 3408241) (lf 8191237171017337569328) (lf 581639)) (node (lf 8486322024707295297670) (lf 139646433132584) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12248998395249496195084) (lf 1103500668712976446) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 110620845065368920025317422) (lf 7305649324896429572116) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1140957193) (lf 105562176487464) (lf 1044957172628963398) (lf 1140957193)) (node (lf 12819226795) (lf 15033172044) (lf 12819226795) (lf 12819226795)) (node (lf 14967054487) (lf 7305604282303086018568) (lf 14967054487) (lf 14967054487)) (node (lf 8121147495) (lf 882806692101259286) (lf 8121147495) (lf 8121147495))) (node (node (lf 48930482233365) (lf 136348770959436) (lf 48930482233365) (lf 48930482233365)) (node (lf 136352328261814) (lf 1144019866924908608) (lf 136352328261814) (lf 136352328261814)) (node (lf 12913288357932668928030) (lf 8191246156226359771144) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3162383) (lf 7305703374689027883040) (lf 3162383) (lf 3162383))) (node (node (lf 1318945) (lf 139646433132568) (lf 1318945) (lf 1318945)) (node (lf 14161584323) (lf 1103512759717183496) (lf 14161584323) (lf 14161584323)) (node (lf 131407277777123) (lf 828753600296828940) (lf 131407277777123) (lf 131407277777123)) (node (lf 3211591) (lf 7674737337554715590692) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 286739) (lf 3375445) (lf 909828290939273254) (lf 286739)) (node (lf 1008911880453079196) (lf 119857237147676) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 13222035588) (lf 1103500666028621846) (lf 13222035588) (lf 13222035588)) (node (lf 9076870068535266164902) (lf 7305793435686459179020) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 614411) (lf 3383707) (lf 936857586492899398) (lf 614411)) (node (lf 8633859947400709554314) (lf 819749695819005996) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14966972619) (lf 134705745428568) (lf 14966972619) (lf 14966972619)) (node (lf 9372026984762366017742) (lf 891813891221798932) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 7674638256168252833928) (lf 622603) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 106114751783085) (lf 136354072559706) (lf 106114751783085) (lf 106114751783085)) (node (lf 53332287332377) (lf 7674584199774221926408) (lf 53332287332377) (lf 53332287332377)) (node (lf 136905775456441) (lf 8191291199919214952470) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 15944730714125) (lf 1117015862219309152) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823216672799) (lf 1117012562409111636) (lf 69823216672799) (lf 69823216672799)) (node (lf 53332690018385) (lf 6493920523659648335884) (lf 53332690018385) (lf 53332690018385)) (node (lf 3277083) (lf 7969885240535582031904) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597587) (lf 3375457) (lf 7969930279830390702118) (lf 1597587)) (node (lf 12013887651) (lf 8855446047466539712540) (lf 12013887651) (lf 12013887651)) (node (lf 5973270537) (lf 1103500666968145956) (lf 5973270537) (lf 5973270537)) (node (lf 1630361895557480490) (lf 6493929535256949604372) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 774698310208405636) (lf 1105944) (lf 8191237178713918963774) (lf 774698310208405636)) (node (lf 95119232770189) (lf 1080958476085919788) (lf 95119232770189) (lf 95119232770189)) (node (lf 132506252353681) (lf 5903624711100845686792) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507057856721) (lf 7674755343157132083220) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1220629) (lf 16107044875) (lf 1220629) (lf 1220629)) (node (lf 12282388627) (lf 139653412798566) (lf 12282388627) (lf 12282388627)) (node (lf 12765570287405265141786) (lf 7231916385199915925512) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 140204310388927) (lf 882806692369694746) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 121506840682637) (lf 11543085080) (lf 121506840682637) (lf 121506840682637)) (node (lf 17114325175) (lf 1144037459110953056) (lf 17114325175) (lf 17114325175)) (node (lf 123709890896033) (lf 7674521151578461880332) (lf 123709890896033) (lf 123709890896033)) (node (lf 3326247) (lf 7231889378995314442276) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221568645) (lf 3457383) (lf 1044949474168406058) (lf 13221568645)) (node (lf 56628540203047) (lf 16643981352) (lf 56628540203047) (lf 56628540203047)) (node (lf 129207314800843) (lf 134705745100848) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906726061) (lf 828750302298767380) (lf 15906726061) (lf 15906726061))) (node (node (lf 1695889) (lf 136348502523928) (lf 1044949475913236548) (lf 1695889)) (node (lf 7449485359) (lf 12885524544) (lf 7449485359) (lf 7449485359)) (node (lf 14698569875) (lf 6124994647185017716744) (lf 14698569875) (lf 14698569875)) (node (lf 2007251) (lf 7969732112650693017622) (lf 2007251) (lf 2007251))) (node (node (lf 10256632915856606773254) (lf 105559827677191) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 100617327796375) (lf 1144019866924712000) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101305051) (lf 7969849198544423469064) (lf 15101305051) (lf 15101305051)) (node (lf 3383707) (lf 7969732118148251156512) (lf 3383707) (lf 3383707))) (node (node (lf 6375596055) (lf 1035933474257109016) (lf 6375596055) (lf 6375596055)) (node (lf 106115624272048) (lf 1103469878763061256) (lf 106115624272048) (lf 106115624272048)) (node (lf 15772442819) (lf 7453205258689818394636) (lf 15772442819) (lf 15772442819)) (node (lf 3473719) (lf 1071957877390688292) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1630343) (lf 3506545) (lf 1044943977012838448) (lf 1630343)) (node (lf 26940786647049) (lf 1080987063388209192) (lf 26940786647049) (lf 26940786647049)) (node (lf 1695823) (lf 1103496271069052996) (lf 1695823) (lf 1695823)) (node (lf 132507192090855) (lf 8781388850795878055956) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 2214731785) (lf 128652189450280) (lf 1044957173300052048) (lf 2214731785)) (node (lf 16040583343) (lf 16107044940) (lf 16040583343) (lf 16040583343)) (node (lf 14967005383) (lf 6125039683181291503624) (lf 14967005383) (lf 14967005383)) (node (lf 7986798647) (lf 999900282413105174) (lf 7986798647) (lf 7986798647))) (node (node (lf 10330573015638421438472) (lf 126453166162004) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 12819259563) (lf 126450682986572) (lf 12819259563) (lf 12819259563)) (node (lf 140202833862875) (lf 7969903241739952013320) (lf 140202833862875) (lf 140202833862875)) (node (lf 3293455) (lf 882806692772347936) (lf 3293455) (lf 3293455))) (node (node (lf 53330676293661) (lf 131948912345112) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235342531) (lf 1103464382010146836) (lf 15235342531) (lf 15235342531)) (node (lf 131407277777095) (lf 828755799320117260) (lf 131407277777095) (lf 131407277777095)) (node (lf 3342663) (lf 8191264186018032074788) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1106053) (lf 3490133) (lf 127555698212902) (lf 1106053)) (node (lf 2617548835) (lf 128653330300956) (lf 2617548835) (lf 2617548835)) (node (lf 1613956) (lf 1103500666297057306) (lf 1613956) (lf 1613956)) (node (lf 136355549880550) (lf 7674737324360576057356) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 1663115) (lf 3506559) (lf 1071965575314260038) (lf 1663115)) (node (lf 26941055131661) (lf 94564711497772) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040845519) (lf 134706148212846) (lf 16040845519) (lf 16040845519)) (node (lf 9372026984762097385646) (lf 7969849205141493235732) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1812127763) (lf 14630838362) (lf 1812127763) (lf 1812127763)) (node (lf 132504104607917) (lf 128657893703776) (lf 132504104607917) (lf 132504104607917)) (node (lf 8120967257) (lf 6494001586253917896712) (lf 8120967257) (lf 8120967257)) (node (lf 1121531563521802424) (lf 6272613645666841002010) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 2214830101) (lf 1080992560946429963) (lf 2214830101) (lf 2214830101)) (node (lf 11732696719070564040734) (lf 131948912345172) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1585320401457315920) (lf 7305577262904345001996) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3440925) (lf 1044949473497317408) (lf 3440925) (lf 3440925)))) (node (node (node (lf 872488965) (lf 3490145) (lf 1071984265803972646) (lf 872488965)) (node (lf 55528088969251) (lf 1116987273641295912) (lf 55528088969251) (lf 55528088969251)) (node (lf 5973352457) (lf 1103489671985922086) (lf 5973352457) (lf 5973352457)) (node (lf 130307900334251) (lf 7674521155976508391444) (lf 130307900334251) (lf 130307900334251))) (node (node (lf 385041) (lf 105557411430411) (lf 1044943977952362558) (lf 385041)) (node (lf 130304007577765) (lf 9372026947921477763116) (lf 130304007577765) (lf 130304007577765)) (node (lf 1080987069898670224) (lf 828743704423596040) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1085498367919587536) (lf 8191327227616722354196) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 85771907383428) (lf 17046683659) (lf 85771907383428) (lf 85771907383428)) (node (lf 30239992635415) (lf 136355548954736) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510733439179) (lf 1044931879700398088) (lf 121510733439179) (lf 121510733439179)) (node (lf 140204243271870) (lf 7674701303260138422298) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 990879889489084556) (lf 12885426200) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 140200551833759) (lf 1144040757645852772) (lf 140200551833759) (lf 140200551833759)) (node (lf 1013431976714698912) (lf 828747003226963980) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3522857) (lf 7231916400593078714404) (lf 3522857) (lf 3522857)))) (node (node (node (lf 11074183301) (lf 3457387) (lf 936849889374634032) (lf 11074183301)) (node (lf 88859811120685952352403462) (lf 5637767208) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1053962173398212746) (lf 134703731900490) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 62129856929895) (lf 7969714097152671875092) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1302663) (lf 10470121500) (lf 8781623064364780814404) (lf 1302663)) (node (lf 4228243495) (lf 12885721152) (lf 4228243495) (lf 4228243495)) (node (lf 12544182333624451366932) (lf 7231799291609604079624) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2023603) (lf 7969741119849947774998) (lf 2023603) (lf 2023603))) (node (node (lf 819742003734659206) (lf 9060384844) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 135801968320663) (lf 981890278594658368) (lf 135801968320663) (lf 135801968320663)) (node (lf 1826911) (lf 7674728314962298044424) (lf 1826911) (lf 1826911)) (node (lf 3260681) (lf 6494001599448057430048) (lf 3260681) (lf 3260681))) (node (node (lf 12819112095) (lf 123151745384472) (lf 12819112095) (lf 12819112095)) (node (lf 1597507) (lf 134702523547656) (lf 1597507) (lf 1597507)) (node (lf 195719848542244) (lf 828752500785184780) (lf 195719848542244) (lf 195719848542244)) (node (lf 3244351) (lf 8781505953182282924068) (lf 3244351) (lf 3244351)))) (node (node (node (lf 2751668233) (lf 3506547) (lf 882809992917844030) (lf 2751668233)) (node (lf 1333091880732491784) (lf 100067101294636) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 7449747535) (lf 1103512763743715396) (lf 7449747535) (lf 7449747535)) (node (lf 140203907735783) (lf 7305658332095684329492) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 5436088337) (lf 94567060373548) (lf 5436088337) (lf 5436088337)) (node (lf 62125695688745) (lf 15033172052) (lf 62125695688745) (lf 62125695688745)) (node (lf 14966907031) (lf 7305631303900850290696) (lf 14966907031) (lf 14966907031)) (node (lf 16712130743) (lf 1044939577221431318) (lf 16712130743) (lf 16712130743))) (node (node (lf 10404368998033136959498) (lf 139646433132555) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12752142506) (lf 139646433132620) (lf 12752142506) (lf 12752142506)) (node (lf 15101321375) (lf 1044949471886704648) (lf 15101321375) (lf 15101321375)) (node (lf 3162391) (lf 972878685319921696) (lf 3162391) (lf 3162391))) (node (node (lf 87046200935750735069642768) (lf 10469310492) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1613893) (lf 1103486372243030036) (lf 1613893) (lf 1613893)) (node (lf 128108608413863) (lf 8191120057635816423436) (lf 128108608413863) (lf 128108608413863)) (node (lf 3490121) (lf 8781587017975575740452) (lf 3490121) (lf 3490121)))))) (node (node (node (node (node (lf 155653) (lf 3342667) (lf 7305703377987562766374) (lf 155653)) (node (lf 123708011454623) (lf 774704902915325980) (lf 123708011454623) (lf 123708011454623)) (node (lf 5704884293) (lf 1103512760522489876) (lf 5704884293) (lf 5704884293)) (node (lf 135805726941351) (lf 7969786150348663422988) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 9195012228) (lf 3449251) (lf 909834889216999492) (lf 9195012228)) (node (lf 11745468587) (lf 123156845821996) (lf 11745468587) (lf 11745468587)) (node (lf 7449731143) (lf 1103500669518282826) (lf 7449731143) (lf 7449731143)) (node (lf 140203773485287) (lf 828759098391920660) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 14026940557) (lf 1053936880133685292) (lf 14026940557) (lf 14026940557)) (node (lf 62125695672337) (lf 16643981396) (lf 62125695672337) (lf 62125695672337)) (node (lf 1108007568621060246) (lf 8781370829800298774536) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 16577781943) (lf 1044942875756363798) (lf 16577781943) (lf 16577781943))) (node (node (lf 14698127515) (lf 123152013983751) (lf 14698127515) (lf 14698127515)) (node (lf 532525) (lf 136347495727180) (lf 532525) (lf 532525)) (node (lf 14967070879) (lf 1071984263790706696) (lf 14967070879) (lf 14967070879)) (node (lf 3326231) (lf 7305793446681575456800) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1204359) (lf 3473755) (lf 7674728331454972461094) (lf 1204359)) (node (lf 11208532131) (lf 864776897073512476) (lf 11208532131) (lf 11208532131)) (node (lf 15503843527) (lf 1103500666699710496) (lf 15503843527) (lf 15503843527)) (node (lf 1925227) (lf 8191264172823892541452) (lf 1925227) (lf 1925227))) (node (node (lf 81000834017446539126980612) (lf 123154362793995) (lf 127557308973136) (lf 81000834017446539126980612)) (node (lf 26941055082509) (lf 1116987273641623596) (lf 26941055082509) (lf 26941055082509)) (node (lf 7583965261) (lf 7231754255613330292744) (lf 7583965261) (lf 7583965261)) (node (lf 202317723713584) (lf 7969876226739257507860) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 14161191059) (lf 819211) (lf 14161191059) (lf 14161191059)) (node (lf 1080961229026328720) (lf 15704342628) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 16644833497) (lf 7969741112153366380552) (lf 16644833497) (lf 16644833497)) (node (lf 16376496348) (lf 7674566195271317061658) (lf 16376496348) (lf 16376496348))) (node (node (lf 88521223397517) (lf 819740897712504856) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691372719) (lf 1144040757645852756) (lf 106115691372719) (lf 106115691372719)) (node (lf 123710025212113) (lf 1044916486805815308) (lf 123710025212113) (lf 123710025212113)) (node (lf 3195173) (lf 7453232293481722200100) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483134469) (lf 3424613) (lf 882806693443436586) (lf 2483134469)) (node (lf 11544076450) (lf 688168) (lf 11544076450) (lf 11544076450)) (node (lf 1663051) (lf 134705745018918) (lf 1663051) (lf 1663051)) (node (lf 129207851638955) (lf 828747003763834900) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 647199) (lf 119852807421963) (lf 1044943978355015748) (lf 647199)) (node (lf 1062946280693907596) (lf 123157516910646) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5704933395) (lf 7674512142180183867400) (lf 5704933395) (lf 5704933395)) (node (lf 974947) (lf 7305631311597431685142) (lf 974947) (lf 974947))) (node (node (lf 10470203524) (lf 1035927979182309430) (lf 10470203524) (lf 10470203524)) (node (lf 101717107957927) (lf 1080963973643862070) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610245001371) (lf 936849886690279432) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195139) (lf 7674755346455666966554) (lf 3195139) (lf 3195139))) (node (node (lf 2214846487) (lf 819224) (lf 2214846487) (lf 2214846487)) (node (lf 35738356162593) (lf 9150666053121420951658) (lf 35738356162593) (lf 35738356162593)) (node (lf 7181475939) (lf 7969687071156861091852) (lf 7181475939) (lf 7181475939)) (node (lf 3326251) (lf 855785095276511268) (lf 3326251) (lf 3326251)))) (node (node (node (lf 73735) (lf 3309935) (lf 7305793455477668479024) (lf 73735)) (node (lf 1035923583015338118) (lf 123151745450024) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 42336231399437) (lf 134706147819630) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826572574767) (lf 828752501322055700) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1695919) (lf 1138728) (lf 8781587036667273412678) (lf 1695919)) (node (lf 12819243183) (lf 139650862661696) (lf 12819243183) (lf 12819243183)) (node (lf 14564352151) (lf 8781325793804024987656) (lf 14564352151) (lf 14564352151)) (node (lf 2040053) (lf 7674638250666331865110) (lf 2040053) (lf 2040053))) (node (node (lf 48930482233367) (lf 6711509003) (lf 48930482233367) (lf 48930482233367)) (node (lf 136902151184567) (lf 9150593972437638709312) (lf 136902151184567) (lf 136902151184567)) (node (lf 69825364451359) (lf 7453376393276635529224) (lf 69825364451359) (lf 69825364451359)) (node (lf 3260685) (lf 1044926383752790048) (lf 3260685) (lf 3260685))) (node (node (lf 12819095703) (lf 126450682986520) (lf 12819095703) (lf 12819095703)) (node (lf 6644359235) (lf 1103500665089097736) (lf 6644359235) (lf 6644359235)) (node (lf 13208400242012121219142) (lf 7969732107153134878732) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3506497) (lf 1044942876695887908) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 155659) (lf 3457357) (lf 855785095410728998) (lf 155659)) (node (lf 123708011454609) (lf 105563585773596) (lf 123708011454609) (lf 123708011454609)) (node (lf 55531042086981) (lf 1103489670912180246) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076870068535266394278) (lf 936849886958714892) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 106507) (lf 3219847) (lf 127556503666756) (lf 106507)) (node (lf 15772000427) (lf 131952938975276) (lf 15772000427) (lf 15772000427)) (node (lf 14966989007) (lf 1103503968455868496) (lf 14966989007) (lf 14966989007)) (node (lf 140203773485231) (lf 7969786154746709934100) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 11879587985) (lf 12886007872) (lf 11879587985) (lf 11879587985)) (node (lf 91882494582086001678942224) (lf 126458467762266) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1777753) (lf 7010501413119470108680) (lf 1777753) (lf 1777753)) (node (lf 25233924214) (lf 1044943975268007958) (lf 25233924214) (lf 25233924214))) (node (node (lf 1286173) (lf 1080987063388209163) (lf 1286173) (lf 1286173)) (node (lf 1564735) (lf 1117024657037197388) (lf 1564735) (lf 1564735)) (node (lf 17114587295) (lf 6051198665889813790732) (lf 17114587295) (lf 17114587295)) (node (lf 3522841) (lf 8191237162221244547104) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1335435) (lf 3277151) (lf 7674737338654227218470) (lf 1335435)) (node (lf 11476983971) (lf 1144000075715411996) (lf 11476983971) (lf 11476983971)) (node (lf 4765294601) (lf 1103486373316771876) (lf 4765294601) (lf 4765294601)) (node (lf 1630363545429098570) (lf 5903633724897170210836) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 95118293049477) (lf 94567060045848) (lf 7305793463174249873470) (lf 95118293049477)) (node (lf 97318390292645) (lf 8855419034664868462636) (lf 97318390292645) (lf 97318390292645)) (node (lf 7583965201) (lf 1044912088490803208) (lf 7583965201) (lf 7583965201)) (node (lf 132507192074449) (lf 7969885233938512265236) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12013756563) (lf 15704580202) (lf 12013756563) (lf 12013756563)) (node (lf 1466419) (lf 128658296356966) (lf 1466419) (lf 1466419)) (node (lf 1558297154224275482) (lf 7305676339897124077576) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 1720444884563640382) (lf 7674611231267590848538) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 121506572230797) (lf 327704) (lf 121506572230797) (lf 121506572230797)) (node (lf 140200686117023) (lf 1144046255204073556) (lf 140200686117023) (lf 140200686117023)) (node (lf 123710025113761) (lf 6493929530858903093260) (lf 123710025113761) (lf 123710025113761)) (node (lf 3227943) (lf 1044926384021225508) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9463472261) (lf 3359079) (lf 7969876238833885413418) (lf 9463472261)) (node (lf 11544076420) (lf 15435874344) (lf 11544076420) (lf 11544076420)) (node (lf 99740291233317385788735498) (lf 1103496269726875696) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1062978719843958954) (lf 7969687075554907602964) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1187975) (lf 128651921014808) (lf 1044946177378304068) (lf 1187975)) (node (lf 3288719403) (lf 131953610063926) (lf 3288719403) (lf 3288719403)) (node (lf 1728707) (lf 8781316786604770230280) (lf 1728707) (lf 1728707)) (node (lf 1666396739890462770) (lf 6272631657866327261206) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10256524826167014998022) (lf 105558753935371) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 101717107859607) (lf 9371981917422762115126) (lf 101717107859607) (lf 101717107859607)) (node (lf 999920078253801626) (lf 1071957875511640072) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3350935) (lf 7010501426313609642016) (lf 3350935) (lf 3350935))) (node (node (lf 4228112411) (lf 16643981336) (lf 4228112411) (lf 4228112411)) (node (lf 106115691389089) (lf 1103463281693196296) (lf 106115691389089) (lf 106115691389089)) (node (lf 15772475619) (lf 828750301761896460) (lf 15772475619) (lf 15772475619)) (node (lf 3244337) (lf 972878685588357156) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1122439) (lf 3441009) (lf 1044942877501194288) (lf 1122439)) (node (lf 26940786663461) (lf 119853479051304) (lf 26940786663461) (lf 26940786663461)) (node (lf 1495239061920104460) (lf 134705745215550) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 110621361578709332567638062) (lf 7453223277486374420500) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 2214731789) (lf 9060319272) (lf 1044949476315889738) (lf 2214731789)) (node (lf 16040452267) (lf 819276) (lf 16040452267) (lf 16040452267)) (node (lf 16577667271) (lf 7674539163777948139528) (lf 16577667271) (lf 16577667271)) (node (lf 8121147447) (lf 891813891356016662) (lf 8121147447) (lf 8121147447))) (node (node (lf 48929945329673) (lf 139646433067019) (lf 48929945329673) (lf 48929945329673)) (node (lf 16644513974) (lf 9372026958916594040896) (lf 16644513974) (lf 16644513974)) (node (lf 12913288357382577569822) (lf 1044943974328483848) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3211535) (lf 7674638256163890004000) (lf 3211535) (lf 3211535))) (node (node (lf 53328528793625) (lf 123152013983768) (lf 53328528793625) (lf 53328528793625)) (node (lf 15235326147) (lf 1103463281961631756) (lf 15235326147) (lf 15235326147)) (node (lf 128108608643271) (lf 7453232280287582666764) (lf 128108608643271) (lf 128108608643271)) (node (lf 3227975) (lf 7969885242734605287460) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 548883) (lf 3391829) (lf 936849888703545382) (lf 548883)) (node (lf 1008911880453079184) (lf 123155772080156) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 13222035588) (lf 1103503964563554326) (lf 13222035588) (lf 13222035588)) (node (lf 9076870067985174806694) (lf 7674728317161321299980) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1155211) (lf 3408255) (lf 972886383511928902) (lf 1155211)) (node (lf 1417261) (lf 8043645201829859950636) (lf 1417261) (lf 1417261)) (node (lf 16040714443) (lf 1103512765085892696) (lf 16040714443) (lf 16040714443)) (node (lf 9372026984762366017710) (lf 936849887495585812) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1204243) (lf 1138764) (lf 1204243) (lf 1204243)) (node (lf 132503030849709) (lf 139652607492186) (lf 132503030849709) (lf 132503030849709)) (node (lf 8120901717) (lf 7969732104954111623176) (lf 8120901717) (lf 8120901717)) (node (lf 136904835801273) (lf 1044949472826228758) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1946378261) (lf 1144037459110920203) (lf 1946378261) (lf 1946378261)) (node (lf 11732417495893667069982) (lf 123152013983828) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 53332690018337) (lf 828743704692031500) (lf 53332690018337) (lf 53332690018337)) (node (lf 3293467) (lf 1044943975939096608) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1597603) (lf 3408225) (lf 1044949473899970598) (lf 1597603)) (node (lf 15235113123) (lf 11543085096) (lf 15235113123) (lf 15235113123)) (node (lf 5973352517) (lf 1103503965503078436) (lf 5973352517) (lf 5973352517)) (node (lf 13355938164155175485482) (lf 828744804740546580) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 774704907479523466) (lf 1138712) (lf 1044942878440718398) (lf 774704907479523466)) (node (lf 130303739125925) (lf 1116987273641754668) (lf 130303739125925) (lf 130303739125925)) (node (lf 131956429430990) (lf 6051198663690790535176) (lf 131956429430990) (lf 131956429430990)) (node (lf 132507057856689) (lf 7969930269934786052116) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 46731190542357) (lf 16643981319) (lf 46731190542357) (lf 46731190542357)) (node (lf 1466531) (lf 131957099724906) (lf 1466531) (lf 1466531)) (node (lf 122610379350227) (lf 7305703361494888349704) (lf 122610379350227) (lf 122610379350227)) (node (lf 140204310257855) (lf 891813891624452122) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 121506572181645) (lf 94563637493784) (lf 121506572181645) (lf 121506572181645)) (node (lf 17114325167) (lf 8855473106447699329120) (lf 17114325167) (lf 17114325167)) (node (lf 123709622460577) (lf 6051225687487578062860) (lf 123709622460577) (lf 123709622460577)) (node (lf 3408169) (lf 7969759141945038684196) (lf 3408169) (lf 3408169)))) (node (node (node (lf 10000375941) (lf 3359083) (lf 855785096081817648) (lf 10000375941)) (node (lf 88858040197222780681601030) (lf 17046683688) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 129207314768067) (lf 134702926594110) (lf 129207314768067) (lf 129207314768067)) (node (lf 16175177901) (lf 7231844334202947633172) (lf 16175177901) (lf 16175177901))) (node (node (lf 1302667) (lf 139647037456408) (lf 8781587035567761784900) (lf 1302667)) (node (lf 3154468903) (lf 12885590080) (lf 3154468903) (lf 3154468903)) (node (lf 48933972254741) (lf 6493929528659879837704) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007219) (lf 8191093041535610290198) (lf 2007219) (lf 2007219))) (node (node (lf 100615985488019) (lf 1053947873035026443) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015642742935) (lf 1008911876090396736) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832853149) (lf 1044939576281907208) (lf 14832853149) (lf 14832853149)) (node (lf 3178761) (lf 8191093047033168429088) (lf 3178761) (lf 3178761))) (node (node (lf 6375858207) (lf 1080969471201902616) (lf 6375858207) (lf 6375858207)) (node (lf 106115624272032) (lf 1103472077786349576) (lf 106115624272032) (lf 106115624272032)) (node (lf 15772442787) (lf 7674566187574735667212) (lf 15772442787) (lf 15772442787)) (node (lf 3309885) (lf 7453340379872779288612) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1122313) (lf 3359091) (lf 7969930285327948841008) (lf 1122313)) (node (lf 1333091880732508196) (lf 1117015860944044072) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 5436465227) (lf 1103500669115629636) (lf 5436465227) (lf 5436465227)) (node (lf 140203907735787) (lf 6494001592850987663380) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 3288473609) (lf 136348502523944) (lf 8781650092559614853200) (lf 3288473609)) (node (lf 8781505959783715651750) (lf 16643981388) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14967005335) (lf 6493974564656153624584) (lf 14967005335) (lf 14967005335)) (node (lf 17114800375) (lf 127555698081814) (lf 17114800375) (lf 17114800375))) (node (node (lf 1269787) (lf 128649974677515) (lf 1269787) (lf 1269787)) (node (lf 12819259547) (lf 128649974677580) (lf 12819259547) (lf 12819259547)) (node (lf 123710025195679) (lf 1044946173351772168) (lf 123710025195679) (lf 123710025195679)) (node (lf 3326223) (lf 891813892027105312) (lf 3326223) (lf 3326223))) (node (node (lf 53328528744465) (lf 1053968763756265496) (lf 53328528744465) (lf 53328528744465)) (node (lf 14161633475) (lf 1103469879568367636) (lf 14161633475) (lf 14161633475)) (node (lf 131407277777063) (lf 7453250294686092181516) (lf 131407277777063) (lf 131407277777063)) (node (lf 3408201) (lf 8781559996377811468324) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1138821) (lf 3539285) (lf 1071957877524906022) (lf 1138821)) (node (lf 2885984291) (lf 131951865233436) (lf 2885984291) (lf 2885984291)) (node (lf 1630279) (lf 1103472079396962336) (lf 1630279) (lf 1630279)) (node (lf 16108036326) (lf 7969885229540465754124) (lf 16108036326) (lf 16108036326))) (node (node (lf 1155085) (lf 9059893259) (lf 936859785516154954) (lf 1155085)) (node (lf 3020251173) (lf 1116987273641558060) (lf 3020251173) (lf 3020251173)) (node (lf 1712209) (lf 5460866824533992112136) (lf 1712209) (lf 1712209)) (node (lf 9372022478413690945710) (lf 1044939577087213588) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 3422773267) (lf 14630469643) (lf 3422773267) (lf 3422773267)) (node (lf 132503030833297) (lf 131956428636256) (lf 132503030833297) (lf 132503030833297)) (node (lf 6510288921) (lf 828753600028393480) (lf 6510288921) (lf 6510288921)) (node (lf 1121530463204868280) (lf 828750302701420570) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 2214830093) (lf 1144042956669141003) (lf 2214830093) (lf 2214830093)) (node (lf 12953575607) (lf 136347495727188) (lf 12953575607) (lf 12953575607)) (node (lf 1585320401457315872) (lf 7453151215494289850380) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3178785) (lf 828753601907441700) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1409359877) (lf 3514795) (lf 828759099868315690) (lf 1409359877)) (node (lf 55528357437477) (lf 1144008871808172072) (lf 55528357437477) (lf 55528357437477)) (node (lf 1477229061658427460) (lf 1103490771497566246) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 130307900137643) (lf 7969669061156398088212) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 647185) (lf 9060319256) (lf 1044949475510583358) (lf 647185)) (node (lf 130304007577741) (lf 105565330604086) (lf 130304007577741) (lf 130304007577741)) (node (lf 1080987069898670224) (lf 7010429355525432049672) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1085498367919587504) (lf 1044953870738587668) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 85771907383428) (lf 100060658843659) (lf 85771907383428) (lf 85771907383428)) (node (lf 34638307581975) (lf 139654083887216) (lf 34638307581975) (lf 34638307581975)) (node (lf 121510733439131) (lf 855785093397463048) (lf 121510733439131) (lf 121510733439131)) (node (lf 140204243140798) (lf 7305793443383040573466) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 990878240020267148) (lf 622616) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 9371810785588483047582) (lf 1144042956669141092) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1013431976446263456) (lf 7231817308207136849932) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3162411) (lf 7305703376888051138596) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221666949) (lf 3506539) (lf 972878686393663536) (lf 13221666949)) (node (lf 127005338427555) (lf 123151745384488) (lf 127005338427555) (lf 127005338427555)) (node (lf 1053962173196812426) (lf 134704134553680) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 69826572574827) (lf 1044923084412551188) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1433735) (lf 85767544340491) (lf 1044957172494745668) (lf 1433735)) (node (lf 7449468967) (lf 126456722931776) (lf 7449468967) (lf 7449468967)) (node (lf 1531270608053633044) (lf 7305586267904576503816) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1859795) (lf 6494019608349008805910) (lf 1859795) (lf 1859795))) (node (node (lf 18143619768341) (lf 5637767179) (lf 18143619768341) (lf 18143619768341)) (node (lf 9076653869361651925158) (lf 8634058116775067467840) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 69825498701915) (lf 7969876220142187741192) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293449) (lf 828753601639006240) (lf 3293449) (lf 3293449))) (node (node (lf 14966595743) (lf 6711509016) (lf 14966595743) (lf 14966595743)) (node (lf 4765294659) (lf 1103489669972656136) (lf 4765294659) (lf 4765294659)) (node (lf 1603336999258325028) (lf 7010501415318493364236) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3277119) (lf 7305793448880598712356) (lf 3277119) (lf 3277119)))) (node (node (node (lf 79790579942186610048679940) (lf 3252619) (lf 891817192172601406) (lf 79790579942186610048679940)) (node (lf 1400875) (lf 105564659515436) (lf 1400875) (lf 1400875)) (node (lf 5302214727) (lf 1103496271203270726) (lf 5302214727) (lf 5302214727)) (node (lf 132507192058063) (lf 7674593213570546450452) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 5436219409) (lf 94563637493771) (lf 5436219409) (lf 5436219409)) (node (lf 35737416605737) (lf 819284) (lf 35737416605737) (lf 35737416605737)) (node (lf 16577716375) (lf 7674566185375712411656) (lf 16577716375) (lf 16577716375)) (node (lf 17114783975) (lf 7305793441184017317910) (lf 17114783975) (lf 17114783975))) (node (node (lf 10671595675) (lf 1008926169741606923) (lf 10671595675) (lf 10671595675)) (node (lf 12752142490) (lf 123152013983820) (lf 12752142490) (lf 12752142490)) (node (lf 140202833862863) (lf 8781587002582412951560) (lf 140202833862863) (lf 140202833862863)) (node (lf 3211543) (lf 127555698163744) (lf 3211543) (lf 3211543))) (node (node (lf 87046201075363972919820304) (lf 864776894657396764) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 5167947843) (lf 1103489670777962516) (lf 5167947843) (lf 5167947843)) (node (lf 131407143526599) (lf 1044928581433901068) (lf 131407143526599) (lf 131407143526599)) (node (lf 3162443) (lf 8781650068370359042084) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 286725) (lf 3375437) (lf 7969786164642314584102) (lf 286725)) (node (lf 106113677893777) (lf 774704903452196892) (lf 106113677893777) (lf 106113677893777)) (node (lf 6778626117) (lf 1103469879702585366) (lf 6778626117) (lf 6778626117)) (node (lf 131407143297191) (lf 1044931879968833548) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 9664798854) (lf 3473785) (lf 936856486981271620) (lf 9664798854)) (node (lf 129204361732267) (lf 11543543852) (lf 129204361732267) (lf 129204361732267)) (node (lf 7449862223) (lf 1103503968053215306) (lf 7449862223) (lf 7449862223)) (node (lf 131407411994831) (lf 7231916391796985692180) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10805715081) (lf 1144008871808172043) (lf 10805715081) (lf 10805715081)) (node (lf 62126769446953) (lf 17046683732) (lf 62126769446953) (lf 62126769446953)) (node (lf 1108004269683425430) (lf 6125057697579801018376) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 2023607) (lf 7674737329858134196246) (lf 2023607) (lf 2023607))) (node (node (lf 14698143899) (lf 1035951068658057312) (lf 14698143899) (lf 14698143899)) (node (lf 532509) (lf 139646433263692) (lf 532509) (lf 532509)) (node (lf 140202699612367) (lf 5534689831825006821388) (lf 140202699612367) (lf 140202699612367)) (node (lf 3408153) (lf 7453367399271520305184) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1335431) (lf 3490139) (lf 7969876236634862157862) (lf 1335431)) (node (lf 11476967587) (lf 8486367050803601473564) (lf 11476967587) (lf 11476967587)) (node (lf 1035941177349128326) (lf 1103503965234642976) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61030076801099) (lf 8781559983183671934988) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 81000834017453136398098442) (lf 85770966892568) (lf 127557845844056) (lf 81000834017453136398098442)) (node (lf 3288702989) (lf 1144008871808499756) (lf 3288702989) (lf 3288702989)) (node (lf 62128917192781) (lf 7305541231908302716936) (lf 62128917192781) (lf 62128917192781)) (node (lf 202317723467824) (lf 8191237155624174780436) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 10403111059) (lf 1138788) (lf 10403111059) (lf 10403111059)) (node (lf 8855301943827497320592) (lf 16107044964) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1794139) (lf 1044926382142177288) (lf 1794139) (lf 1794139)) (node (lf 2089087) (lf 7969714100451206758426) (lf 2089087) (lf 2089087))) (node (node (lf 121506840682651) (lf 85768618082328) (lf 121506840682651) (lf 121506840682651)) (node (lf 106115691372703) (lf 1080992560946430036) (lf 106115691372703) (lf 106115691372703)) (node (lf 123710025212065) (lf 8781316788803793485836) (lf 123710025212065) (lf 123710025212065)) (node (lf 3227941) (lf 7674593222366639472676) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630618117) (lf 3457381) (lf 127555698245674) (lf 4630618117)) (node (lf 94569074278532) (lf 14630469672) (lf 94569074278532) (lf 94569074278532)) (node (lf 58829979623499) (lf 134705745051690) (lf 58829979623499) (lf 58829979623499)) (node (lf 1071986469458690250) (lf 7231817312605183361044) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 647215) (lf 123154362794008) (lf 8781541999571487998020) (lf 647215)) (node (lf 1062944631225090188) (lf 12214632502) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6107586627) (lf 7969660047360073564168) (lf 6107586627) (lf 6107586627)) (node (lf 974931) (lf 7674566193072293806102) (lf 974931) (lf 974931))) (node (node (lf 1237015) (lf 1053942375476805643) (lf 1237015) (lf 1237015)) (node (lf 101717107957911) (lf 1144014369366573110) (lf 101717107957911) (lf 101717107957911)) (node (lf 120410684874907) (lf 972878683709308936) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227907) (lf 1044949473094664218) (lf 3227907) (lf 3227907))) (node (node (lf 4228128799) (lf 15435874328) (lf 4228128799) (lf 4228128799)) (node (lf 4362477601) (lf 9372063010803357253738) (lf 4362477601) (lf 4362477601)) (node (lf 6778806339) (lf 6051252709085342334988) (lf 6778806339) (lf 6778806339)) (node (lf 3440941) (lf 882806693040783396) (lf 3440941) (lf 3440941)))) (node (node (node (lf 188423) (lf 3342703) (lf 7674728336952530599984) (lf 188423)) (node (lf 1035927981061849222) (lf 6711574568) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535388872717) (lf 1103489673596534846) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826438324327) (lf 7010501419716539875348) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 7600842271574581133446) (lf 100064618266664) (lf 1044953874094030918) (lf 7600842271574581133446)) (node (lf 16040468655) (lf 688204) (lf 16040468655) (lf 16040468655)) (node (lf 14967054535) (lf 5903651732698609958920) (lf 14967054535) (lf 14967054535)) (node (lf 2023543) (lf 7969786155846221561878) (lf 2023543) (lf 2023543))) (node (node (lf 48929945346057) (lf 128649974611979) (lf 48929945346057) (lf 48929945346057)) (node (lf 12886417590) (lf 1053947873035321408) (lf 12886417590) (lf 12886417590)) (node (lf 12913153249393756454942) (lf 7674737322161552801800) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3293453) (lf 7305676353091263610912) (lf 3293453) (lf 3293453))) (node (node (lf 14966579351) (lf 131948912214040) (lf 14966579351) (lf 14966579351)) (node (lf 13356277955) (lf 1103503963624030216) (lf 13356277955) (lf 13356277955)) (node (lf 13208400242012121219110) (lf 1044925282898968588) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3522881) (lf 8781532974780047196196) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 286731) (lf 3490125) (lf 882806693175001126) (lf 286731)) (node (lf 864779649745649808) (lf 10469605404) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 55531042021381) (lf 1103490770423824406) (lf 55531042021381) (lf 55531042021381)) (node (lf 8781695141208057757862) (lf 127555697999884) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 221195) (lf 3416479) (lf 1071964475802632260) (lf 221195)) (node (lf 15772016811) (lf 136350985551916) (lf 15772016811) (lf 15772016811)) (node (lf 16040730831) (lf 134705745363024) (lf 16040730831) (lf 16040730831)) (node (lf 140203773452495) (lf 1044931880505704468) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14027071633) (lf 12885426187) (lf 14027071633) (lf 14027071633)) (node (lf 91882494649641645491191824) (lf 128657491050586) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 6510288981) (lf 7231862342004387381256) (lf 6510288981) (lf 6510288981)) (node (lf 206716307161176) (lf 7674755344256643710998) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 18143888236565) (lf 1117015861950873696) (lf 18143888236565) (lf 18143888236565)) (node (lf 69823350956087) (lf 1144046255204073548) (lf 69823350956087) (lf 69823350956087)) (node (lf 9371954918371161129118) (lf 6124985642184786214924) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3195163) (lf 1044942876427452448) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597579) (lf 3318163) (lf 7969885243834116915238) (lf 1597579)) (node (lf 12013854883) (lf 1008892085149630492) (lf 12013854883) (lf 12013854883)) (node (lf 5973352519) (lf 1103489671851704356) (lf 5973352519) (lf 5973352519)) (node (lf 1630363545429098538) (lf 6051207677487115059220) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 6346382602072256233604) (lf 94560952975371) (lf 7674728344649111994430) (lf 6346382602072256233604)) (node (lf 97318390292621) (lf 9371927868729675431980) (lf 97318390292621) (lf 97318390292621)) (node (lf 101553901350691461298487312) (lf 5534689829625983565832) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 132507192074417) (lf 8191246162823429537812) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14161240211) (lf 15704342539) (lf 14161240211) (lf 14161240211)) (node (lf 1499315) (lf 131956831289446) (lf 1499315) (lf 1499315)) (node (lf 1558297154224209946) (lf 7969759126551875895304) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 1720444884563509310) (lf 8191120065332397817882) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 88521223348365) (lf 105557411561496) (lf 88521223348365) (lf 88521223348365)) (node (lf 12819292335) (lf 1053965465221365856) (lf 12819292335) (lf 12819292335)) (node (lf 123709890961617) (lf 7231799293808627335180) (lf 123709890961617) (lf 123709890961617)) (node (lf 3260711) (lf 8781397866791225835556) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10000343173) (lf 3408231) (lf 7674737340853250474026) (lf 10000343173)) (node (lf 1368103) (lf 15704342568) (lf 1368103) (lf 1368103)) (node (lf 120410416439491) (lf 1103500667773452336) (lf 120410416439491) (lf 120410416439491)) (node (lf 1071985919098699946) (lf 6051252713483388846100) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1302673) (lf 128649974185995) (lf 7969930296323065118788) (lf 1302673)) (node (lf 3288719399) (lf 136351656640566) (lf 3288719399) (lf 3288719399)) (node (lf 1728659) (lf 5903633718300100444168) (lf 1728659) (lf 1728659)) (node (lf 2023669) (lf 6493992586751244533782) (lf 2023669) (lf 2023669))) (node (node (lf 10256632912558071889926) (lf 981890277923356683) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 135802102669479) (lf 9371999931821271629878) (lf 135802102669479) (lf 135802102669479)) (node (lf 990912328639266970) (lf 7231979435594699227144) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3482023) (lf 7231862355198526914592) (lf 3482023) (lf 3482023))) (node (node (lf 6375596059) (lf 17046683672) (lf 6375596059) (lf 6375596059)) (node (lf 106115691323553) (lf 1103464381204840456) (lf 106115691323553) (lf 106115691323553)) (node (lf 15504007363) (lf 7231844329804901122060) (lf 15504007363) (lf 15504007363)) (node (lf 3309873) (lf 999900283352629284) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1237127) (lf 3457393) (lf 7674737344151785357360) (lf 1237127)) (node (lf 22542605918217) (lf 123152013983784) (lf 22542605918217) (lf 22542605918217)) (node (lf 1495237412451287052) (lf 1103490773510832196) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 110621361578709332299202606) (lf 7674584206371291693076) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 3288473613) (lf 123154362794024) (lf 8191327260602071187536) (lf 3288473613)) (node (lf 12819226791) (lf 15435874380) (lf 12819226791) (lf 12819226791)) (node (lf 14564253847) (lf 1044919785072312328) (lf 14564253847) (lf 14564253847)) (node (lf 8523800679) (lf 936849887629803542) (lf 8523800679) (lf 8523800679))) (node (node (lf 48930482233353) (lf 123154362794068) (lf 48930482233353) (lf 48930482233353)) (node (lf 136352328261814) (lf 123151745450060) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101321435) (lf 8781541966586139164680) (lf 15101321435) (lf 15101321435)) (node (lf 3244303) (lf 7969786161343779700768) (lf 3244303) (lf 3244303))) (node (node (lf 35736342732825) (lf 1035951066443415576) (lf 35736342732825) (lf 35736342732825)) (node (lf 13624729795) (lf 1103490769752735756) (lf 13624729795) (lf 13624729795)) (node (lf 128108608643239) (lf 7969741114352389636108) (lf 128108608643239) (lf 128108608643239)) (node (lf 3260743) (lf 8191246171619522560036) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548899) (lf 3424597) (lf 972878685722574886) (lf 548899)) (node (lf 1008911880453062800) (lf 10469802012) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 13222035588) (lf 134705744887830) (lf 13222035588) (lf 13222035588)) (node (lf 136905372803303) (lf 7969876222341210996748) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1269899) (lf 3441023) (lf 999907981276201030) (lf 1269899)) (node (lf 26941055131685) (lf 9371810775139363586092) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972615) (lf 134705745477726) (lf 14966972615) (lf 14966972615)) (node (lf 8855513644349823500462) (lf 999900282278887444) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1543675923) (lf 1106004) (lf 1543675923) (lf 1543675923)) (node (lf 132504104607919) (lf 15033204832) (lf 132504104607919) (lf 132504104607919)) (node (lf 5973385241) (lf 8191093033839028895752) (lf 5973385241) (lf 5973385241)) (node (lf 1121531563521933528) (lf 6051252716781923729434) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1946378253) (lf 131948912345099) (lf 1946378253) (lf 1946378253)) (node (lf 11732696719620923834398) (lf 1035951066443415636) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 53332689952801) (lf 7010429357724455305228) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326235) (lf 7969930276531855818784) (lf 3326235) (lf 3326235)))) (node (node (node (lf 7158066364012550996100) (lf 3440993) (lf 1044953871946547238) (lf 7158066364012550996100)) (node (lf 8338730055520019054755) (lf 94563637493800) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436383241) (lf 134705745002532) (lf 5436383241) (lf 5436383241)) (node (lf 131407546245347) (lf 7010438369321756573716) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 774704907278172292) (lf 100064618266648) (lf 7674737351848366751806) (lf 774704907278172292)) (node (lf 130303739125901) (lf 1144008871808630828) (lf 130303739125901) (lf 130303739125901)) (node (lf 123159329751184) (lf 6124985639985762959368) (lf 123159329751184) (lf 123159329751184)) (node (lf 132507057660081) (lf 8191291198819703324692) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10182728842672787832836) (lf 16643981323) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1466515) (lf 136355146301546) (lf 1466515) (lf 1466515)) (node (lf 122610379350219) (lf 7674638242969750470664) (lf 122610379350219) (lf 122610379350219)) (node (lf 140203773386943) (lf 936849887898239002) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 720662262378037388) (lf 1116987273641295896) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 17114325151) (lf 9150666047623862812768) (lf 17114325151) (lf 17114325151)) (node (lf 1013431976714764496) (lf 6125012663782550487052) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3424553) (lf 1044928583044513828) (lf 3424553) (lf 3424553)))) (node (node (node (lf 11074117765) (lf 3391851) (lf 882806693846089776) (lf 11074117765)) (node (lf 88859811084653856798556166) (lf 1008911876090232872) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 981897982089117834) (lf 134703329247300) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 131957302050988) (lf 7305631310497920057364) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 1433739) (lf 10470088732) (lf 8191327254005001420868) (lf 1433739)) (node (lf 4228243499) (lf 119859653066816) (lf 4228243499) (lf 4228243499)) (node (lf 1531272257522516036) (lf 828744803935240200) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2023651) (lf 828753600967917590) (lf 2023651) (lf 2023651))) (node (node (lf 12282159251) (lf 1080969471201902603) (lf 12282159251) (lf 12282159251)) (node (lf 135802505322663) (lf 1053947873035190336) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101304989) (lf 7305793433487435923464) (lf 15101304989) (lf 15101304989)) (node (lf 3211529) (lf 1044925284241145888) (lf 3211529) (lf 3211529))) (node (node (lf 10805829787) (lf 1144019866924613656) (lf 10805829787) (lf 10805829787)) (node (lf 106115624206496) (lf 1103473177297993736) (lf 106115624206496) (lf 106115624206496)) (node (lf 1053968771877191842) (lf 7969714092754625363980) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3162431) (lf 7674701308757696561188) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1677860873) (lf 3391859) (lf 1044949474571059248) (lf 1677860873)) (node (lf 1333088032240467976) (lf 136347495727144) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 5436465223) (lf 1103503967650562116) (lf 5436465223) (lf 5436465223)) (node (lf 132507192090831) (lf 828753600833699860) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 5435957257) (lf 11543085067) (lf 1071984269159415896) (lf 5435957257)) (node (lf 1450033) (lf 17046683724) (lf 1450033) (lf 1450033)) (node (lf 14161600663) (lf 828750301493461000) (lf 14161600663) (lf 14161600663)) (node (lf 16712130791) (lf 1071957876451164182) (lf 16712130791) (lf 16712130791))) (node (node (lf 10404098780955983101962) (lf 128652189450324) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12819194011) (lf 131948912214092) (lf 12819194011) (lf 12819194011)) (node (lf 15101321423) (lf 7969930263337716285448) (lf 15101321423) (lf 15101321423)) (node (lf 3195157) (lf 909828290536620064) (lf 3195157) (lf 3195157))) (node (node (lf 53330676293657) (lf 1144040757645852696) (lf 53330676293657) (lf 53330676293657)) (node (lf 15235375299) (lf 1103472078591655956) (lf 15235375299) (lf 15235375299)) (node (lf 135805324288199) (lf 7674611223571009454092) (lf 135805324288199) (lf 135805324288199)) (node (lf 3424585) (lf 7969930278730879074340) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1204357) (lf 3359067) (lf 7231979452087373643814) (lf 1204357)) (node (lf 2886000675) (lf 136349911810076) (lf 2886000675) (lf 2886000675)) (node (lf 12027736546106338197510) (lf 134702523744288) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16644907238) (lf 1044943974596919308) (lf 16644907238) (lf 16644907238))) (node (node (lf 42334217805837) (lf 85771235328007) (lf 127556906319946) (lf 42334217805837)) (node (lf 24741897609229) (lf 94564711563308) (lf 24741897609229) (lf 24741897609229)) (node (lf 6510223439) (lf 5682227753418909384712) (lf 6510223439) (lf 6510223439)) (node (lf 1974385) (lf 7305793440084505690132) (lf 1974385) (lf 1974385))) (node (node (lf 10134659219) (lf 14630871130) (lf 10134659219) (lf 10134659219)) (node (lf 132504104607889) (lf 136354475212896) (lf 132504104607889) (lf 132504104607889)) (node (lf 66526963769369) (lf 7231871349203642138632) (lf 66526963769369) (lf 66526963769369)) (node (lf 2007277) (lf 7231844337501482516506) (lf 2007277) (lf 2007277))) (node (node (lf 1946329101) (lf 1144046255204073483) (lf 1946329101) (lf 1946329101)) (node (lf 12953575599) (lf 139646433263700) (lf 12953575599) (lf 12953575599)) (node (lf 1585320401457250336) (lf 7674512144379207122956) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3211553) (lf 7010510435711887654948) (lf 3211553) (lf 3211553)))) (node (node (node (lf 2483101701) (lf 3539297) (lf 7305703380186586021930) (lf 2483101701)) (node (lf 10773096719422698307588) (lf 12214255656) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1477229060987322376) (lf 1103496269055787046) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 131407411962059) (lf 1044917586854330388) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 385035) (lf 5100470283) (lf 7453376426261984362564) (lf 385035)) (node (lf 130303739076749) (lf 12214435894) (lf 130303739076749) (lf 130303739076749)) (node (lf 131956429430928) (lf 7231790284410349322248) (lf 131956429430928) (lf 131956429430928)) (node (lf 1085498367919390896) (lf 1071984264596013076) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10470203538) (lf 100061195714571) (lf 10470203538) (lf 10470203538)) (node (lf 65424633159703) (lf 139654620758136) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510733373595) (lf 882806691161735176) (lf 121510733373595) (lf 121510733373595)) (node (lf 140203706269886) (lf 7674728324857902694426) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 990879889489035404) (lf 688152) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1581121) (lf 9150639029324633423974) (lf 1581121) (lf 1581121)) (node (lf 1013430876934635680) (lf 7305604284502109274124) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3195179) (lf 7674638258362913259556) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221798021) (lf 3162479) (lf 127555698294832) (lf 13221798021)) (node (lf 127005875298467) (lf 128649974612008) (lf 127005875298467) (lf 127005875298467)) (node (lf 8634058124478159274122) (lf 134704671424600) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 69826572574823) (lf 6125057704176870785044) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1695879) (lf 94567328481320) (lf 7674755370644922777670) (lf 1695879)) (node (lf 7449600047) (lf 128655746220096) (lf 7449600047) (lf 7449600047)) (node (lf 1531272257522401300) (lf 7674521149379438624776) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1859763) (lf 7969759134248457289750) (lf 1859763) (lf 1859763))) (node (node (lf 13745439023113) (lf 119852807847947) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653869361651925142) (lf 1008911876358930496) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332690034719) (lf 8191237149027105013768) (lf 53332690034719) (lf 53332690034719)) (node (lf 3178765) (lf 7231871362397781671968) (lf 3178765) (lf 3178765))) (node (node (lf 10671579287) (lf 126450682920984) (lf 10671579287) (lf 10671579287)) (node (lf 5033730115) (lf 1103490769484300296) (lf 5033730115) (lf 5033730115)) (node (lf 195719848296484) (lf 7231862344203410636812) (lf 195719848296484) (lf 195719848296484)) (node (lf 3309887) (lf 7674728330355460833316) (lf 3309887) (lf 3309887)))) (node (node (node (lf 79174032212100) (lf 3375481) (lf 999903583229689918) (lf 79174032212100)) (node (lf 10994466657705893576714) (lf 11543347244) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6375989323) (lf 1103500669249847366) (lf 6375989323) (lf 6375989323)) (node (lf 132507192058031) (lf 7969741118750436147220) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 9731940489) (lf 981879285827190828) (lf 9731940489) (lf 9731940489)) (node (lf 26941055115281) (lf 15435874388) (lf 26941055115281) (lf 26941055115281)) (node (lf 16577519767) (lf 7969714090555602108424) (lf 16577519767) (lf 16577519767)) (node (lf 2089207) (lf 7453367393773962166294) (lf 2089207) (lf 2089207))) (node (node (lf 120407194837147) (lf 1053962166686400523) (lf 120407194837147) (lf 120407194837147)) (node (lf 12752076954) (lf 1035951066443415628) (lf 12752076954) (lf 12752076954)) (node (lf 140202833862815) (lf 1044953869933281288) (lf 140202833862815) (lf 140202833862815)) (node (lf 3227927) (lf 1071957877122252832) (lf 3227927) (lf 3227927))) (node (node (lf 87046201075363972919787536) (lf 1008892084880736284) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 5704818755) (lf 1103490770289606676) (lf 5704818755) (lf 5704818755)) (node (lf 131407143526567) (lf 828759097855049740) (lf 131407143526567) (lf 131407143526567)) (node (lf 3195211) (lf 828755801064947750) (lf 3195211) (lf 3195211)))))))
set_option maxRecDepth 524288 in
private def p41278 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dbc43e877f24d6052a946c09124414a2e0c6820e909f21dc427526d87c249b2944c3d1042947b68f680c8a3970b548e5528782224a0a942c7eb0fff22343ff528381320b84073445b8136116a940c31d01cd15b6394856ca3df03248f7814c88bf026c22f527f80e20b8c073527d839a023c93e47b1867a1ec293ec11b24f70cf4910527981a60ca293bc03b014949d63ac87c0a4e71ab430847758eea0322938c729073549be0328163029949b6314844ca4d70ce4131524182c649023b5c76b01910936126825686d71c541b54877911e21dc36652698d720ca2933c06504de00fc03e47cd8eb21f32932c16301e609c416787b0a4c70f1418851d98382033c07087290cde0e6434f83bf06511ec603291ff105e1ec412a8013000e47628ffc0650eba1e0c8ff51eda3da0962930c72907311f7643187dca4bf1ae4192525d852a0c8292dd1f10f21496641787c2a4af089c1625255823e47323f9c7e30fe5494e1e586af065145760d7915ca417482c064525180ae0acc927c22704851db63b680c8a49b0b9c35d524b87960d8a924c34907ad475611291d4a48f047c03781e502b549163ac8762a37f01c48df52438986135a13fc09104fd09d613a87b9110d490603280f3038a07e40a5923fa3e21e82899c06d009e44ca408c71506e11da640887e30ed148f63e1882f0ecd485e04a81030572485a3a6c74d102148ee17182628f7321c43dc5239898614648d647518ea2206a8dfc2e3237d48de25f859ca46b1ba43865159912a208644788209107221444147738ee6032240ac88f10291ef63de9159061548ce10583d6a38704048e14891912622448d25231803a4582917c48f01cd48b624d858ea39b01bc0f291cca45701a43b887af019219a412d51e1850203248f087bea453222c3de522780a24582912c06d0216021a3d6c87d0f59488e3d0875990fa1d6290dc06904e2486a042c06d009e0212910c067019247bc0a9521f821e16d410a521d809e20a290dc03d00f91d864468760a38f471c1865219a20e210290bc057015d480e0488069043e480c14092158f56484e44687bea3db47b43d6521184160f62907c069240548360e181910192028c905c76b11161d7a904c7f30e9b03243a68774a40f1dbc06447ed90fa1fb2902c7b1105e1fc2901c21f04ad48061f0841ea3ff01f4002814aa3fb014489851fb81420c2c3b0888d0f9547e6027807ea3ef026c8fac48901cd47ce8f780c88f9f1f3c06451f190fa1dfa8f7c77f23db21f43b747cf8ee2453c0a5474b8e961f3a8f5c6671511470e04a81af23851dee445877aa3d3019c01f80f302c6471603e80c9238a1d528eac2ef00e20d24131479390c61e4a3d4d1d50f51479e0e5814aa3cb0bbc1b051e391161ea23c7c88d0f1d4786446876ca3bf1e740fd51dd819e0c828edc11f02b51e063c088630f5d47660a5807d23af1dec8eac88b0ea91dde4468776a3a71d2c3d851d18c5a473e44a8857911e215a8e6c34b02b509363d880c90e961dca122c245004209328e5c21f04a9472618591c781921f248e2c88b0ed5470e02a80aea38301c417791bf844a098a437c8990d4a1d3e3a7886ea37b1ba43a9872ca377008c01a8242a373014c04051b781fe020a885c6e9221546d633d873aa367146c2549172a36308bc11886e2a35f170430a51ad89b246ae40d870f0ea31d4444447538ea622428d4c1f10b39469e375870aa34b1ba439747538ea621fc38751a38df61b941b2871aa3131b948c451a18dd21c3a8cfd147006d467640b84d8a3371bc439751998b36465e40a888f1069465626184d890f321e43664817910a205a8c9c6f50e7546462be917a8f171d443c5518f80b6091a8c6c813103f224c40f518b903e224c43f51898c2e1c5a8c3c10d0641461610585bea3071b34411888510f146061be837f066a0a4a8bfd1790dc545f61eb917b863e0c5c0735179806200cc2eb5177846a0bb4149517585d20a4a8b9c70b22e3166c25fc883110a20da25ac4b501a612fa8b7c6f1071e0d028b6c01f0066104a8b5ce17054a41a28b4c229044e0e028b3c37d0702026411382eb052545961d1837ca2c713ec2798130a2c301b4042512b87de44aa8afc09b09220fbc22f515d823e04ea8adc7a922b3222c3e447d785a20c3c1cb87c911161f5a8abc0d301c608428aac42f1ad9454e0398703084d45463f7914f90c61e028a6c427229717b42fb86e2a293036406f8036a28f08a411586e28a071c0c28180730922109a8a2c6f90e2d450e38a8524a2831aec36182e7227f126c073513d8dae1b74282459f8aba167a414c1072261085e44588288427085c06782128e3b1b9438e513b8dca1bd438d51398b5a44de24684bca26b01b4899c109010544c60368082a25f04341e88328a25b0b9c34d512b8136124422b45098a121b6428151298b661c92893c5a50e4944960ee82110b4e1c9288cc09b07d24462891c48b224301cc1f38426a23f07742d6911d891a163a88dc06d0916109a040c06d0216020288cc48908ad445e376851f0e1d44562238630a2271c342ed91119102210e4478842a21f111c298510d8c0e43f2885c70d0e5a442643f910791262242882c12f0315440e36e86d90c22182c1788262a203146c38850ff8dda1c3a87ec22d05d209aa87dc25104e92e0625284a91701) (q (ReplayFast.packedGroup 6 0x24c0469386a713024c048937ca70f129c23647358e6a0df29c2c8232707220c387538187461cea9bfc48d0966039a9bec5c50c654dee2618530a6f301a43f887ed23a6481c0078256a6ef024c240876aa6eb025408080e6a6e7007c121484f909e179a9b8c05901614dbe02d8248a6db1d843f5515183ba043c949488580ce22148a88152a6d70664050536985a20f141ca53678b9a191a9b2c2d1078a4d8e3b993618fbe0e529afc0ef08ca011c8f6535d8aae06fa9adc43320d14d6617283cb1fe54d5e00f80b0a6ab0134058535385ce1ac42478696a6a316042658548a69f150c882534d8a7216942c7934b8dfe1cea97cc0a125f207ea9a4c10901114d1e0ef815aa68b074419e814aa687132c2a9856f0a914d062d88724a67f16bc39252c38baa4b0a301c5fd0c061b8a99ec5d70dc54cee8db81b686a30d1c1a8933987e60fc437153378b6a12d299ac7d50ad54cce2458426a6630af4059532f8d021ce2996c4c30a554c968b48248a4d3040c99247a98436499c3d482549fe704449344fe99fe6125c7f4532b88f21daa994c5ad04294c9e37f85790e794c9615c805701654c8e0f3815aa6431a7c33551df8ef6477a98fc651263b19d4325531b85ce1abc19252a580de4a9298cc6b70e494c5e07284b6a62b043425b84b90d6e44a2989c5b522854c461de930f865e0e02986c655058d4c2e1d080e6a6130b940f49294a60f07a489f53058d361a642e6864ca60719dc07353018ca60b1a97fc05f08254b260f2806f25914bf62f08426a5f707ec05192f98ec21e7a97bc3eb082d4b6e24d92daa27f0bcc89f52f58ef21d8a979c78104b14bc6328864ca447488c0fd52db8e6e4b6a977d1f1029949f601d80eb24f94bae07c819900864baa976c46701454bae14d927ca5d31054973c03504914b9624584b6a5c71acc39252e186720da2937d26f0e494b7e3728724a47f16540fd923f02994b763b591dea5b70bcc34d52d989aa04e296bc14d24b605e296ac02704851efe07a82cd01220a6c01d87bea5a70afc39252d186720d9a967c3cd06cd4b3637f8738a5831cdc17983bca557207c2955297820a02ca947c3e7082d49f6050923d05011ef60488297043a1ef293bc10f04210fb60d9872487d70fb41f586e2a4df015c15f80b2a4db01f48eb91e6a4cb1bfc2bc8738a4c7013c898522b9076166a906c10f096d480e261840509ad480602a81af258147ee383835c8edf01c43b751d9890e47623dec2cd0f7947e604691faa3db0234947424d80d209328f4c06923d9455616e922aa29b03b4906514580e64532449c1c523d1140e2818504911f0b44931488d812649b22b6c4870ad9222e16d927c910b11fc900487d8dca451243dc1c52555020e039808290f301cc94b4875838a49ba438c1c524c9219e046927690cb0b5490148638876455203ec06500f905de047817684ab01a412a40a5811a0292140c091050105e6047817882f7023c0bd40a1811a0282225c0930895107e035841e84b701a412d425780d2095a12cc06904b1054e0338152829b019c0a6414f80ce053a0a8c06702a1052e033814a8893024c22440a3811a028a053c08d014d217e253846885070244141444d8126113242dc06f23f121464428878908b221442847f7910a1fda3e8c8850fa11ede44287b68f1322143c4483d910a2112404c88f10111e6644787988e8f21f43a347a790fa1e9a3bcc87d0ef11dae445876a8e87222c3a147fd9116217a3f4c88b0ff91f9e3f487e68f771fa43dd478d8fd21e3241dc83d1075209e41e8826903720f440d480f907a203a3fdc83d0ff52156438885a90a721c4429480d90e220323fcc8710ff1211e43888468e93224c3a4484d91262152418c89310991f8e3f18866905f1f8c418438b905e0e2a416c82f10c91f56431882c8f47218c3d14745911a1d123d2c88d0f491b3643d86cc8e9321d4366438b8faa0e2a00cc74900311d1e3a380188e8b1d1400c47438e8600628e5c0692395479e08d806723cd4b160e192c4a47701c491d5177813245da8bac09922e944e6087913888af026c22b40b7812a02da059c09501654436038910c84c701c413144598136116222ec09b08b909ae038826a84cf01c4133426580e20992134c07104d10a4e04c82928e2f1b9438b442780e6109a0adc06f02b502be04a80ae816b025405a47198dca1c6238dc6e50e35441604b91048317025c0c551898dee4622965c053105143f603890fca5930bcc91747bd8f7a0a02963c1d923b701bc8ed52c5811e04640c78176a587174c01b521b81ea486a960c10101630254058528b80de07640ad47c385a203e41e2830a8f7f0a043df87c3111a20bc3e58767061602841df928aa57f00940198426a57b1ab495dc5b509794ae60ee85ab04214ade2c792b58996153a959c65305894ac633a873ea55f043c25c47df905e1f7a402c7e310094ab604680ef054a011405052ab822e05740a552a9812e078c94a52a780e207641a6815aa54b076407352a3806a1062950c22504914a7e176869c8ee3014404040c98ee203228dbc04d00da46da94ec05110514a6e1e88366a533014489a4087819e036c04352978222122c073529582224a4e24680e6a523042403fc027004201fa947d20b014949ae084877f80da021a044c05301111dbe03280c900ca) (ReplayFast.packedGroup 6 0x37caacc0cd096d555e138826f1f71555646388c92a9a2302aa9c07300da35041378fc8aaa309c482c554f8036009c124554da9e64ebaaa5c0df019a5342aa4c53f08ad551e898802104c54da60e39368aa8b0b3c1265543865e0df2aa0c21b2a7f0b7412b553d80a64582a9dd149084d54e624c8426aa6f17eca3a55359ee209c47b2553381c6034c10a553181a6034439b869caa5f1c0439d552d85a603bc903552ba362098a91ec29b2a5605dc0028013247954ae3ca879324b21d9413f8007014154a6294817aa4e3075416f9270a47b0b3491e55278396046c0a9552580ce074c3b95523879a0deaa90c4cd07ee1b8aa8fc2d504b54b5e0e88152860b072c08d818f02ba4b5a17fc06b0bc6024c314821f05fe093412b88650f660c14a8ec7e30cd50bfe17f82810f8a484c3f1876d061219aa17fc30105fe52cea59866aaa37125431f83f708b154669cd94feaa2f21544125515938a285c09a8afcaa27235c09a8916aa2301c4132802d01cd543e44088430bb1543633d950b8dfa1ce2a84c7070dc5541e37d95058c3a1c5aa81c40b2a0317142ec54ff8aae16eaa7ec70107521cf2a7dc4cb0a924f7c28554f9880e1762a7bc1db28314ffe2ae93ff0d921b1ca7ac62d239e1caa9ffc55d27fe5392a79c50f29e3102c9e554ef90d61a9aa76c5c30bb211a4a75c80f109153a63838500a9cf17149edd3db0c5953962ae852aa9c71714420884d0c59538617b86a4a137423c6a6842d2135537e68e900f085a4042a6ec61d0e31536e7ff90130c524072a6cc2390bb5535e41e886ca36b1bf48da4df3854a37caa6ac23d0bbd213e128884ea9a712943514db38136025c2aa854c9b5f534c6d984611b5d534e23184651e01534635684bca99f00b413154cd8a46521aa65d1070e594c76328931ca9931034366c6cd298f206c26b54c5812a00ac00e8097298705040de54c1881a135aa5fc64d0c9e194434d54bd8cb21cb2722ce531c8a06446ca54ab8aa652aaa5dc095003a02640169496a973025404c831b292952de39182c4a953025404b94a8a96b19bca59c82d0ee552c672781911b19251637686eb128952be472823d124d52b62e285daa957026c04b85730a9952a62ab820b0375529e223862ca94b111c29554a38a264652a50c4470c65527e04a802b003a025c0a081b6a93b1c8c0dd549b807601f2a4cc5eb0dc5525e12482c6a92b1954162549381ae032c1945491803a00b4124548f8136025ca46c4cb0b06154298ec09b01324c72a45c2bb064952262ae852ca90f1be438d4dc38332063c6e1548590a2225aa41c0d701960c92a40c6750d7d375e0c98dd6a8ff0ba41168264a8fb475c0a54a5b85c651d211aca67080e296a119c233046a1b8aa3dc6e3046a0e02a3cc821106a1672a3bc091059a1dcaa3ac22504c94a1623e83e1083e4a14226474380d2086c3a15473821a0f44190547189020f84a37c5e3083d51b608d91eea8d7024c23f876aa8d30b6c0ea9206a8cf059c0a845938b2615aaa32c6250525518e377872ca8c30434a2fc1db01cd5176086945b83ba039aa2cd089086e4282a2bc2e105260c94a2ac6510c8d514e35c9451891612e2826d04d05c241a2448c89110fd513e2e29112a89b130c296544ba2221c32a24c4cd09f20fcc371543180de50c2a23c4cb274951162e285dca5ef017c97b5443a832039c04b838092c710142058962a883118c2308d98a86b50d41b7543f880e111c864543d8d4a50ee3a78886a86b1be40ed9434a87336840b38d86a86f115c3275435842a148ca19c3670e3550c60398508a85f126439c542d821e04046cf45fd89ce0fcc39c85fd084d50ae1e692d0a8530a5c13f54278a52112291ec29b247950963f187c4a847016c0a05421843e48f6050923d04fd507e0e5811b02ed50761728320a48b491405052d980924b62a0dc6290cd9506604c82eb01cd505e1778262a82b045c08d8d88a3df019c8f75275a4ea09faa09c29b2823087c13f540f80be0922a06c05f006d502e2e787050dc5502606980d10e6e1a62a03c2cd043a0a5c140540581ca034c03f8264a7bf12449ef51f3838a47cc0a854038c5e50061c6827d06f54ffe413889b104a215432e862d27fb1b14395432b86ea4c42191c32b01a20c8a9fdc39d27f30cbc1bd53f1a7e20f629fbc65f0d494fd640993f3a20e1caa9f8d3090b7d4fbe0f5859ca7db170c2ed53eb8bce4fa64188840828b132c2a5413f828a007c09f53e78cba1cb29f2c2eb07794f8e3288724a7c3041425d53df87de109a9eec6550c394f6e2ec93d9907a21629ebc6530e49106e02e841488231044011841aa7ab1d3c35353d380be106a9e8c80d08dd4f3e2ae859ca79b22048d053cb902a210c2ec86c909ad4f26206846ea78f06140de53c5901220d29e1c7070a154f06383835ea7634ec49db53bf90aa18ca9dec55b23494eee1468380a77314342db53b78cba18c29dac6d50e494ece10583d4a763213440353af906a166a9d6c55d0a5d4eae047809326f6130c8ced19d10454ea6440870ea74f15549d2c1850a954e8e0fb85a0a5030c5494053a18d9e1c929cfc6830d02039c9cd84b30b754e7634180e6a737082410180e6a7334dd42dd53978dfe1cf29cac31b07ad4e4e1468648a7230a341bd446d894611b29c7c80d10494e3618d86bea717))) (q (ReplayFast.packedGroup 6 0x1b411188b30a460f8c663422380da3324309806d04460f8e21588e7197d088e0368cc709c213a411185a92b55088e0368cbb131e556c662959308ee0f8c1f28223130f178430f4223914a088c4c343e581b6033403680fb01fa32cc9448cb887c701bc0368caf01b603340e881c5197a5644659422380da32ec1118071196e01bc6578bcd00c656bc19f8ccd065a5262111c06d00e232dc06e80cd05ba0b6c1678ccd197a494c65c4221844608843a4433fa40e1fb420f801507ca0f8c910833f2b5956be2f182dd240e1fb420f801507ca0f8c910833f067656b6385874910fd56ae66295a991ce5592ad3c7ef0fda453c903800d0299184e2c88612aaeb1b7436b8506a5eb55d469346138c26556c97a55978ff6222297ac4ab116601b497a95971aed5686392959d8d6a188a309c8b30a4a184a8a6c08f2299184e255959d0866565430948f585b61ec2309d59d0866568425588b301be033403880270c2612f4819936f1fee09bc47a4613ab3a10cc30995a1095622cc038802726de23d4ad2d5a504de09cc81986b9200d56967d48ff704e21ae47e0559d9166565c30984ab1166037c066807300e2438481784bd0d72567483846138956184c039955b21c5184e21988b30a4a037c06684ab096e43c2307c6130dae183aad0c4ab01be033403995a1096e3aaaacec2712b39568625584332ab65684ad1d54f1cdd56860388e7d04de22ccace559f81b6033410a559d91ea56568b88710ab0b00a400d841717f955766c581c51b0d534677581631ee54bd645985249e7b423421690989963557484944ab916601cc0368cb10956350421d852521293c860cc92f49b7f36fc79081931ba136fe0cc818f1b7d3ab63bd814a8957565421b843b1962127c25588b32b0a3ab479e852529a13cf606d80cd00e601c403780290036084410a81a3079a105477e90231e1342b44458f3c9d5b5614aca843b196222cc039806f1d5a057c2928f089d5b32c4aca843b116601cc2928eacab3701cc0378ec502be395aaccc6e90e55565645995952b2f146c28e88d2ab2b01b46588073116614946b45209a412107a310c5e10c4156461e68214aae71bf4ab95237a46e1c42658c8b311ce32c2a36c72519cf037c01488d0996301b42148431085e14946ae4ca1839651b264fcc9f196632740c88cb0993f327c650819319cd327e0cc818f193d563644481eb1076167297ac0a325ea04e2468c65108b122de16e82cf1a9a1abc69848b3916622dc468871500e601b4014801b2b1a350420b90b8ab1b01b4014801b086210a420b8d3e91a3234445995912b19564e0368ccaab23036c066821500da009400d81412b265644aca815d19955656037806d19c5564e039806f08623c340b18f94ab2301b4681558f8dea1c62468c8d12b1b231cac288b2ab17170c2ec558986360f62ac3c4371df9561625188bcaafb01b469f556580e65594ab8c431086e3a7aab2c07300da558e6608429197d5556037806d2af923464689555116e22cc38a80290036105c039806d1a7e10a46a055559166234445b87150052006c20b8073217310c421b90829f471bec1b2871891a322dc459957911a210c403684291ac2239e014801b082d2346039806d1ada01cc038806f00f640c4ab88f0c916f01b4ab188b300e6521c7d19555234601cc038806f08622344784902f079a22dc85c807b067a239a7d1c0db019a01cc038801b004e0854ab2843129a240bc454826f1f455596039806d2aab00a400d8d690852105c6ae48d180e601c421894d1205e22de4689189116d5346039806f08623c240b18f9291a3231c25488d084a7499c3aa82530ed53e8e1248fec92df01cc038806d1a4223ae7d1827320092386136826f1a7122ce45994d101b6033410a956501ba01b400d8027049255544b7958511c235dc67f88eb04da35fc7f98d3891c309bc470558580de01b47698d1502c63d4aac1c27102da398aab7ccd502c232e2aaac01b004a55540a0956eaaab01c4037806d1a4a3b6c0b18f62a9a35594038806f00da009400d94d12aaa349476d88b302be050473f5555804a006c0a095552adf01c4037806d2ade334c0b68e30aadf01c4036816702c232daa68d4d12ac725bcaaac8c70a1e23024b7c5170a3a25baa68d5632ade559403695551aee01bc0368ce106ca037c06d80cd00e6009400d86f90a0e1c5c26581410b1e331cac188b702ba33fc1e694d12325560e06f80cd2b055556ab2806f004a006caad8f1102823ad40af9554ab07462425e556faaca50c245bc8a92ade22daac0cd4702ca335aabece352afa32ec037806d2aff057466b557d80de38d40368cf69c6b55f40b181691c6955f6729815f1d8555ee12d878102a543e666f815d198943ae012801b02813bce0af8eee91d723bc0fb88ea9d2f3524779815f1d2d40e681c90eb0bc643e29f9d3f3106555e637c8718aaef1bec38c522b8e5e48ac44d557584da34ea71dc16302d238eaab9c07300e219ec3095565aaca2382ab8c36511ce22a438a80250036058c0af833d028239741e68e9caacb558c38a801b004e556c1249564aadf0944465556d87460f5aa89d513116555ae2aa8724aad301c403783b32acf0cbc1b1556580e201b46bd903504de3fe2ab1c07300da00a400d84172ab65586849955f9a8a55762169086aab7) (q (ReplayFast.packedGroup 6 0x34d4167833d02a61e0c3ef83990e4e228407e898b2442222c0468ceb034a329a4c5c06d00e62f7c06f80db08f2127c23a84a11ad635944c5858f0a6e51b271cc07300da3c846b485b500de337471c81171142082c1b848a180e201cc0368d2100de337406d80cd2572083c1088d6b07a20f342da81d31a6a35446b382cf01fa0cf423c92210c2622828c7c70706c53c8603680730052006c79084d50826355a790c06d00e601bc66e816111811de63bc87909c731c544738f0c898b010c0768f208447088caad84c511ce01cc0368e391a8234fc2148d449c73239c2628e391e193fc6039806d19f233f42148cfa9e1b01cc0368d6d1d5f35842148d7a9c73573c1119142995710a46914621995610a465242ff9a6610a469b4223898a239cae7822301ba01cc037806d00c6009c2c886211e1a463c71c8ff105fe355c67d8cdd198216d439281d31ace480423c8ca71ada023402380f108ce488c69a82cf0e9a47b43508295053635bc696863905250bfe7f88e3900de01b47578cdb19f2074c2da87251ab6148c17f8d609d5f01b475785b51a063fc471c84e89d5f0f7421484831fe238e42c880df01ba01b40318eaf1e1233f46bd81d30e4a480465592231a6e470c3f9882f083e15ac2f085e30e4e35f4354869aa4471ad489751c3811a0b3c0778774a31f3c3426288e72b9e01cc0368d411a7e33dc21485b51a8943ae03680731a82120c06f80dd0fe620bc20f856b0bc2178c3938bff1a9913a62ad84e90b75437e653905181be0334824d59309713c36111855b03d6573c47384c51fe23c3403690eb1962332a7f8c025003616bc2ab813d1d5d3c362628e390e493c26037806d19b610a466f4eaf80da55946624e3980da009400d8141179932c63918eaf0b7530f6a1d86a297ff1ab434d4bd780de01b45e78cdb0852337c67185af09d1188626288e72b9e01cc038806d1a42347c2148d231a4e16bc036807117ae13a2262d5cf00e601c471c84c5086e18848088e7b205a30f48188715196213a2310ce392b9e18847848f0d0b5e01cc8758bff0e493c3606f95591e13131421b8e3900e643ac7554eb1867a21c274fc163244601f2658c025003604f42ab85248d6f1c0c2854621898a10dc71c8073004e1adc6588621043e086c74f8eaf209e463c7f54e9f80e6006c01390511fe20ad41254cb180e63aac7578eb08d6f131421b88e701be03340398cb11d4e3cf2310c4c5086e38e4ae7807300de188478690e30f7e3e540b180dd019a01cc454827104de41cc7f886b729151886ae784c5086e38e411180730e2a5674757906f1d3e09c431086229d3f1c8c2ad85bb0a49029615280a48f7f16d4aad462181ba036c06680730036009c35986510caa1aa467382930166437c872904f0f7e386a262ce3911ce573c111807300de420c74f8c6f1dfa074cac290c101ee11e486287151e1213147c285b10e4a41240398071204656748328271059e470caf0862104ad412603980712046009c10f821b20923f748c7c2b5231d470e039807120460b3c03187ad23a6481ca3b808d2092384c15b91c2abc301cc038902301ba036c066801b004e1ad432886550d52339c83282930166431c85f90491c26087c3dfc6290f7d131603990c108f201bc77e816309893c2603990c108f203dc0378efd1e123a242cb8163118d3c260398071204601bc77e80db019a085410883cd03463c22ac2d55b11ce38e4039806f1dfa573c2da8f8502c61274841850d218a10f438a87f911a6136e4438710898b074c28685910a46234c46087111102205426d84c509863a1e0a68567105e1e1271cd5e1086210b447395cf044643ac24180df019a01c403780632b0a3a8c71c8e792ab612e40e985b50b5e1ae4ac98e551d0e36640b1808d2b95578621688e721d63aa23a6c74d095d577e3ba95dd905e159aaedc21b04a9576632f85e4abaf01cc03786dd0dae142aaeac65f071e518aae9c6db0a155746219842b1a7d1d463a884d6ab9f088cae6c55b2861572e07a8271059e57263b591ef0eaa001403e55c787a23fca84ad095086610c48505095a12a10ec84955c5a18a10e487355c398fe10e463755c1885a10cc86c55bf98fa10dc63755bd886610c487855bb8d7212e2adcc21f049956de219842d086256d6014801b082a433aad9c2d5241d1ea613787a8ab630bdc138896eab5f239c6ad55ab912248d2ad4c07300da568e6b6842b1ac1564e00d92972ad31954392556784da5512944c6f50e2d494e342873a9ae30374066832885ff11dc0368d711a560b5431186a919ce1ad46b18d5905fe34ca6b8c0dd004e35c414990b38ca2188a6b8c6550c4525c66b884651955258e0c2954292b7258c4ad840712e141ae38095689d5f037c0668ea78d6612e2111d0eb04453a267c284311f11332686885b51f19263e859935920d5184e383956687cb0cf485b43e3a1c610ec8734223844601cc1f195a91d550f8e039822317fe3abc06f80cd07c6184c2d283e48c27184c11183e300da01cc66080711cf6037c06684bd0d72332474443e380e63ac2111c2230c260f8caad898e999309c4477498f8862568c0388e7d04de23ba1f1c223085a10cc21883e289d3037c06683e5a5c612e21f1c02900360f8c2098ea687c700a400d83e308263a8a1f1c029003616a42098ea48447) (ReplayFast.packedGroup 6 0x9c4186920f0cd60a54a3290448273037c0668073114204e412388a311ce42e43a1909291472284039824702724254aad84ab8b5a50c2123c8e7048d0ff615280a087cb1d543bd814c848f04e44508073048e57143df8810848f04e4450807307fa12ac8a188a100e604e41fe84ab2b7e16c439288a100e6088c09c83fd09561c54451815f11a60f9400d8027114e0f34460932711aa22a491a896f1102210c4528246914f04e4450807304460ff425587151146057c469850d117223043888881108622941c288ac914b194c46495031199228e039806f2b0e3c1a1fec0df019a3a9c1fe48678416544a1fed55b0b6601cc1fe87248e8716d425b43fda626570a1f2c0dd00e60f443a183fd11ce0f947f995be8e87037403992230e861efc4738811a18a10dc871474380e6239cae243fd80e6037c3a183fd262a0f8a1fec3d107f91d0e1e880dd1fe62044039802900361054255c4ab087610e486044aba18610dc87043fda682567a1f2c073190504e6450822300e601c41f28f751ec204e47b583fd09560af415c8f5104de033400d80b100e6308c06f872511da155c25b88ef09463e42255c0cd003602ca1ffc7250d6a0c921fec07300de3b1408b80711ec204ccacd803d00c600a400d8dd1011a03ac1ff84ab0ec6028405182951a5a3d44933821b0eae0ff43a244ab80e601bc762811700e23d84099959b23e24d147c08f9511ce4d647c284371f210ffe0398dd101d601bc762811700e23d84099959b007a03740668dbf09563e040e882db067a4d143d8878304de1f7c7a88395077e0c8414a82ad07fe3d9a255c0dd019a01cc1e583771ece49741ffc07100e63d8410f82d501d602340318029003609fc3e092590e8e1d9c43383fd87fa10547c24139844601cc03783e51d8a045c0388f6102662284acd921b059e1d54914877b268a3e0409c83ff1ba236fc1bb94131ecd0ffe11188a107ca01cc09c818d0266566c0388f6124361d743a582cf04e203d4066801b015e0a541c3830a827301cc0378ec5022e04ccacd80711ec2486c3aa87570eee1d8407a803d00c604e44738f85080a0ffc0518ceb1ba23d9c9288f5111461d0a1f2c8a100e601bc5f78ca707ca12ac0e28f07086e3592255c8a1044605a4039807100de12ac8168f0720de21ee08b8d6a89572284111816901e601cc0388437095607ec3d0875910f6486c70d487b80e6239c83243e5994e22840798223007a01cc09980cd00e201bc45383e5095621ec62c90111dda30c40e28e9f0aae4d74937955290f70f9425588a1086e329c111816901e6018c70981c5114a0f2c0fd87a123e24b4443d44ab8b2212aa452c8a107ca10dc03980290036229420990c4914b088c4508ca707ca10dc5f788a71c3a384c08b8d51077e07140b480f300e6037406680630052006c6b883210caa1abc20995bf215a431c39282db067a11ec2ab87cf0956229270ec07300e2386e014801b0826408a709c07300de3596014801b08263bf26a8c07324820cf447390ac87cb329c5f788a1044601cc038806f212640b478381171aa20efc1e583e52481354603980dd019a0ca4871807100e640b435790e505ba3542453cca71142088c0b488a69aa301bc0398f0700e240b40b480f3007a006c0138d5124ce3fac121829505720ab470d9421209d354608b8d64994f2fbc450822302d203cc066807300e201bc00d818d0332063c653902d1e0e386c7a181c5015e0a546a89217055e3fac827926704360b5493a4d5180de01cc7838071205a41bc6a8921b04e21ec43aa90b724520ddca08904e994f088c0c688a1086e06640398ca711ce384a6b5d21b1acb1d543bd88749aa301cc16782db05aa418c1bb903e98632fbc450822302d201cc84984ab118d2fbe61881c500de01cc0e48f0b181e228411181690266556c2d28bef20a206fc4534c3181be033461884b692df56c4039896f196309bc7de4c319142088c65887a11aa21d640b4807300e201bc6188ed919f7045c9774c3199f605a407980df019a499c61888a70aae4122618c0730036009c1248c309aa32284111816902664d745f788a69a5b006c96a4cb18b222284111816901e607ec5f7c0db031a00940398223114233ec6df818b0aa606645f788e71c2610e470e8e1f0b5232c25f7c07317de1c9267dc18d194f033400d80b0914301cc036822300de2f7c6a08cdd022e3c846b488a119f605740e2814d23e21e846968ca71ace16bc6a880ed21bd35462d7859100da01cc0378cdd038a05745ef81fb0332437a653c59100da01cc0378cdd038a045c0ae814d23e21e84066801b01f607ec0c681990162329a696c06d00e601bc66e82231a82228467d81c5022e05740a691f10f42556c6b380fb095607ec0c681991a5a329a255c597095534b607d806d00e601bc66e81c5022e05740a687830e96453c0388d21019a018c00d80af052a35946968d51055e12a42508d35114a0b3c0644d6580da01cc0378cdd038a045c0ae814d0efa484c0388d2105aa50426a8c0cd003602bc14a807100e601b46908d51055e344469a826d059e03e4186498b8332262a6a8c0cd00360acc0574ceb8122087c3a2498b81da028a450c07300da3c846b4806f19ba045c06f80cd1c72228425b8d669143567c1df806d00e601bc66e83cd1aa207440388d2107a2)))) (q (q (ReplayFast.packedGroup 6 0x308e24a82ed0c861a5a5ffc49b03d21cdc2c74bef843e547a5ebc05b0285282684f90ab0c52411a503c40d288928161c48a8e917322e46eb8f26933310c4408498f82120ca2431c381055a459a1f1c3e31af6218c6bf43e3ab7a0f8a454c03b115125be2ef94d70d49256e03680ff227d23b610d82db04a923ae07f935491cf2814504840d140d234e156924e9187174401b47538dd21d4a460c3df08c2112245ec5f32a7122de3218458915b08b48ba48a981d6491403e489d91d609c4658487b820e1dfa433c4930a8a163a409c12723991efe4fd8a03047a285a3a2c3210caa0ca234ac10d041e085419083290d27155cab4462183ca0ef22d1c22504d513a634980e50d2912ae14682c287fb197c39688970fa221141a086cb0bcd0cfe2e193ed0cbe4faa19dc6d70da21b748d8824785c60992110d25b02f504e637585c32a1e1c32031c5e32a7d006e031801b027201bc1108433085a239c781422180de01b4670842b11ce336a031c01b044204e4aad8062844706641fe4221803604e41108223085a091c2d7806f01be033439288e71d4e3c12123c06f11ce3032111c01b0272239c5eb42218272006c031c8e700de3c2421684311e01006e09c80730442239c00d842d0862018c19f82231d1216ac66481d30675088e19f8221048e04e400d842d0862239c03190d30e2a12ac03890250446057c0e2887b0676419c868959d0b461c9219fc221048e04e400d842d0862239c031914321a5018e11087bf00c503762da86e50a49018e06f80cd096e088c00d815f113a04e421688e70442045c12380dd00e216442d48063038a03cc19d902910f6219c409433b8b22088c00d815f027210b4110850d022e120c3fe87850a46230441788d30e8a159a031c07100c63e347af8f8f03a6120c45695cb1ed1006e47382210446091c09c806d115205744b7801b093a16d42d485af1a022f4c274401b844604e4123822111ce22a40ae896f00e601bc7f885ab00360bfe36986cf0a15006e036813911ce08841118247115205744b78ff10b56006c6af84291af1006e1118139048e088447388a902ba25bc7f885b11e1a1c9400d87072a26082c1b5401b8272120c0e98223115205744738ff1116e3c34123822112de164446180dd00da018c91182ff059e006c310808d01de470c417856b0e4e0cec85988ec867704e447388b703a6088c08b8483048e0884454815d12de488419d8ff10b56575c03688c30a1a01cc0388063117a18542f1833f133123b606f80dd0d521a6200dcf0d019a01b400d80b3056e195415f895b0c32356c6958d0f0bc203f404888cc89d313a4476496f8a4a230e03687151d5e127447648a991ce088412381391152149403687152ab63aba454c2211152148c46948a991ce08842868223022e04e4460871111022054454842908ee490c2c8806d118615bc6af81d31d0d22a6110850d0e22221c3fc844311522302477c3bf06e123b60368d7b0f7e340a46ac4c10a151d4e3a9872a919b086cab348cb8e2a188a464c5450315229e0e288a6918f09fc92c9476917b35f42148d62916f01c40368cab1a3d22b638a86b90c45204e0e28117102647c43d081fb03fe06641df8e191fe63802433c591038a03cc066801b11ce204c8f887a103f6063405848138ffa4d144c790dc8ea302340498dec8e8b1c4426187508957239c63942218272219c2188433085a56d4456822310ce057c09c842d007a10cc08b807100c612ac44e95cd116e15e42b788c111aa230c26184d71026207c295852d08fa0f840e5814d0efa1e143c787450fe6107c3778221258a3d8a45cc199031e371245bc139086610b447390d6895712ac456c0df019a12dc43395b70271219e09c8867085610bc03695af0446219c09c816111ce01bc03985090856037c06e807100da56a468f88c10a1e145446388d30af222b446585e317fe358a456c0df019a185c25c486780da219c47388c11aba22a620288bc914f03e48f748a590761f92433c06d0272088c06d80cd02ba33fc4738d5d085235dc43384ab0429219e433955a848f088c0368247114a229c0af81611a8d229e452813900de01b466b84331de122961118133048e5554036813900de229466b84310f7e3bca452c223048e057c473806d044604cc1239555027255f421487bf1a89091e0368247114a351409c842911ce34fa452c06d00de091c66b80711a3a04e447395d11a9634fc6a383dd114a1e148a787f3114e33dc44e81c5115216442d490eb1a9122a6036806f19ae071409c8d4b00e2347406f80cd00e6018c25e954b116e1ae484d8d31090a03e406448a7827201b469f83dd2ba2351c6a580711a3a01cc2da954b21361214a3748a580da091c09c88e72ba2351c06f80cd0e8601b4123822300de335c08b8cf7038a0532123c24700f222a2123c139086201c412388a5202a499caa78fca914b088c1238139085a10cc06f80dd019a01cc03888e71e7a422462b900f24ce486c7e3905724be1ae415d933f0979091e039824711ce3cf2123c8e7048d228e0e288a1822e05323fec1d30299091e3aa877b027210c42168433044601bc84490871dd6045c12385b510ea3dca123c139085a01c48078431210e1d743a587550ffa478c06f80dd019a01cc0368027097a552c34f86b92136415c24285e305a6) (q (ReplayFast.packedGroup 6 0x285c50795f1143151a69e593cca5f3283c1c38ad2a5ab154c392527389124be284ac4a3212914eeaf9853b249f0e8c927873d0a7e48fe36d91648a7757cc91f853b088a09f4580937d10b220f42e294f915cd14ee18d8289050a5784aeb92d514362ce4578840d2ace2cdc96f853b0a7e54b4afa95e7165a185c37b927328d157d637c95b0abcf2bc450d831b2bc21114af388952bf257d41eb55f9967257841c683a128c619649c694472bef122422c5567881a1ba409c8b2d2bee14342659566abef11149d495e790122054af352d584fa111496a523f888a57cc18d8289050a57845768afd165648fc59492df0a7614fcafb8b230c2e1bdca348fa324e71b0c24a951b04c649caafbcb2504fa199c31a88551132518c1c683d72a8657d61be86db066e4a2c285523f96562c9413e84450dd21454202923eabe709f4aeb8445241e470c911937d10b257a441e83872a02103456955f1881a04e2af7c3b32bdb1c0439e55eb8c2e5162af4ca0f142e4f6620693d8abcf137c0cf846eabcb1c0c30555e3865e502aaa5d54b167157861f7849108b15766370837cabaf155495cc1852571574e0c59310aba31b6c1c055cf9c3e1cf28c5d18b26f55736ae681e103ca574c1c055cd86f60dfc36d81df0a15571619783b106f5570e37f86e293db07cc0f789ecab831c0c30a5117939e445c56849d193a22892adfc51b0a4227b2adec0e3077956de42c95b5907a5402ad8c50d0a0156be2668036ab530dc4615559f8de20e3c396559d8dda1c3298acb29167e4c5458f559b8066008c0a055938d8a1c2aac3c10f0375561694086beaafb127435155678e061402ab2c5230df21402aadc81b109114c6a8b8530aab34e14a18555594320e1c56e5461a8c2284aaa9d46d1803300444b554f83be049c0c5554b871e2b2aaa3c10f097945d61d19174aa7f287c1c38ae2aa5b0e74aa15315a62a50c2a94c8810e21547e28890feaa270e340ba837caa1f05d41c6885129db0cb41be54e590d61a8aa45c71519ed51be25486a2a8db1bbc32f872aa8d33e8ca345453a7da1a9413685e6974f514c5d3546984c6183aa32c111065151861c38ad6a8b31bdc30554538cbe2e825d1c65d0cce2e8aa23c3f500661b9437c850b2a420cbc0ad54358cba199c597543189865392a10cad715aa2b645718ae52683130ca7286e92681504e01b83372823133c37153ff8dea4cba96ac5c525aa540a9f5c4c326f6463426b53d98b8a4b542ec53a1a7424cba9dfc37d071a56aa9d2c40b26d74f2c44053598aba56aa427ca4b16162cac5918ac70986172c3778667109d4d568838f66a69b51646a35347903e20ca9a2c02304914d068c5870ca663207c9bd53158b8a4efc412531383ae0f5a97cc4950d7d4bb618c82c8a5d7038410a44bf897e1c4296ad3d90c654b4632d8ba49123224438746358b96199c31a5273a4e64a7a960d10724b94ae62a586d30e4949d632e91bca4df28741c38ae0a4bf4edc32e885511321cb2602ca21070e2b92600c88324692fee6008bfb0e52301292ec65f28c549460eb80e6a49f4e8439e51f380ce47ca922d3d90bb549063749112a47f4ea440a885709ae1b2431949d183e2274291ec2ed0d81488e56d921b870e285a907ca1123f30e1c56a51c394360e1c56f517783ee268a8bac73f0e7a1bf4611516786da0f528a1c6f50e793aee72d8eb50b2e3aea89fc2ed0d3143ae37486ed15a143968d090ff15a1243628885131399235e46b83871219437e168923c8bfb13b42fe50b781da4be2859c1c9247d42b607791f8916f125445b422381f2088a855c6ef2bb1426e046952ca12b101ca76508980d251a22c9c4790b2541be0f1934c910b074c442439b85ae0e6a831c2cd25d5266624e899892b702544ad44ab8ca612aa052c045014941461719546a09f5704ae250498cba4ffa822c1cf2a5140fe07892eca0530444a294ff185ca51827c6c11124bd3e16021936a9f030b5c13f488f81f2223a446c47d111915b60ea856c9de715547794d51845e3542469c05f11a5230623a88c090cf078c4334f6b83c623224c5c04313153d9e1c7919a9ec707a49604f618aaa511a7afc127268d3d0e0829330867717bc19d4f3d83c64d3a793c64122ed3c8632a86511e1a3c8406980b501663b64011845c9e4319543288f0d08b6116476c8023016d3c367538f0901653c2e22d845907ea4e92784c02100463c1e14980e508b13c0e39187390e7e1b641bb854a9dfb1b242984ef3830a153276cc7231d8b0614757c54b0dc20e02753c0d101a60a4c01a84589d3f126c17680e69d0f129c2cd4e3986ee0f5a70fc6db06f5387617b83d69c370e8c9cb4e19841653fa499c22504c5238e197835c8557386c49982ab11c6024c04686531c31238e47b830111c5386e049808d0ca238664978913124a4e24709c85d101e37b6203846e8f8f203c43942ab91c637b44978653055623dc49289130f8e08f441e84070bbd37b66f68859107a24944898e018b8a53e2155c08d0122194c47b8925047a0aaa6f6d3891249375e1d4952e9ba308f49f64dc585c609a26b8c23d04ee4fb46b5c8430f693596018801f049135461a282669a5b08941334d01a6724cca675c6df0c2133260e2816311e932c6353943b0e2132ae3708360994f0f34a1a4c31820a02d23e1c2970f85) (ReplayFast.packedGroup 6 0x2bdcb14c40d2c1b583440c84d6a843387c01484452ba657fca1096092682585e1c28a8eac130e1454255ff95ae57ce1c28a82aba72a441c28ae49c3f00a470f831b24e6116aaacc38d27b30cb41bd4e1fa7b200a48af844508b6117407283f52ab22ca457a8b1309864c54828827d0a1a387aaacd559162e2bac58484c320a214644e155598dd21444a3085c52ab2530eafd8ae8a8c31444374955916154f66014844516562c5459f8b210986144457b9051881a135c40c8847101a2154503846f26fa08e404e827d058d050e8288143292d41460a1818d0052116c2448495271a470a786c27d20a1213e0119130832f00c414940af820202ba0cac135139d050e0148197031a457c04d844508b6117407280e309121254019802307ee062c0a18195271a54b48c0838d1e1906560c6845b01a6117401180b107d200cc07180e5088a065491141978052213c0cb505182ea0cb41c0484f831a457c22d845d01ca038c244849524e600d401983f7271a0a4c0c593fb07020dfc131832d0db60f3c30a95ff0b7a213c28685c51e1210341c495f91521065e0148f07031a111422d845d01ca034c071803300460fa40588143032b065413e8546832b06349be885d28c20e1c413937b15a606540cb840d1b31151e0c585469e1757f4586943116313c1e0c692228a8f574c1bf40298052195478385471e072a041c48a1099cf042482845478052195422285472a1a3b6467394c31435339e01485472be6339a76cc7231db23c2c24a8f0299cf1c8cb0f8ce707461c7cb14950d0caa11149ec9609070a2b8ab04d62b2c120e149d08a0d26fa09f476c5609941e582476c888104fa585ab15c38515b54f669ec8a8e9d4f056c2854ce799ce195404d873f2b9e12543418ea701cd58a637a914327fe1ce422c951b07ea152c1ba86e2ac4309f49be55f38052151c1c495f2abeb0e8cae755f38caa57cc547914307464b9aaf9c6552a1a4f622a3c0290caa3c1c2a38a1b0caa525aad8d5f510914f6e19793fb073a1bec1b288ad06b9151e01486551e0e11142a3962523d610349d0937d05420a74af953a1881a56c28f5c389141d3abe1c28ad28a8f00a432a8f07088a2a1c53f8a912c4210348f580290caa11145018a8714fe17141c38a7d067210342a3865927b5151e32a8a8714fe1714b11840d2bc21c8c222860f115a3abc2a396290d82127423493a1101558a638f83170e0654aa783c7231e0e3b62b13c6fb06ca0d72b12c389142d588632a871f088a2a1c53f8a9114f61714206832f23d61c14b119621092a546c22c83f50dc55886af086550c1e588445693faac47103430b8a8f0a2a57e2b10c7052bc21954305860f07ee098422c80d309120c8436051eb8caa2a1c2e291eb27b5587e0c383b70a961b6439e561d906221fab0dc5c30dd6444ab0cc5111631585e42b937ca49b49343615615899653a2b09c5470dc55846070820eac170e1456f5603870a2a1a40ec81d0f1a05ca9d0c83d2a05493eb018ae4a3d747ac54851d18dea1ce2014c02923a2582c9d0924f2c1f280c1c28a0ca74315549d08f0aac1700a4b0591d0ac1b211ca80560ba49e4b9aa61caf115162c94596840d013e170ca61846eac132bbcaf8c6eb0e194f665438a7f2be22a228e8d3d91d8a474450891d100525732b03c49d0cb21afa8e8d3d91d8a00a48e88a03088a286cb02ca0f142e10342e295e92bcf176415095e69d8b155476251d180524744a4b55fd8b96199c31651d1a7b2578401484452bfa581429f837f07020e3436f832f1e1b3c342e28389140a2a4453d86f123a2196433395eb15115816afe802925be2812b00c111064157f601495fd0aa657fe78685c51e1210341c48a91150a1444afc55fda7b200a422292e70e4a1b541bd8f0d0b8a0e34784840d07122a4437494c308de11a40ce849d2bfa47468e8872cabfb196435f83cf08223082a61c80b107a1762786c389150d3c261c48a7e9e0f3c1c7848f0d29854f669ec95fd00523c1c7848f0d14221554a61c185298557f601493d92b9b0e2454053d9805209f422293d92bae286caeb8a0f1406285c206937d2b63216442e883d101e281c154846ea7b300a413e844527b2525e1c48a8aa7b30e2454393d914fd4e661c28a8aa5cf0e1c1c48a7c9e0f00c40198f068a77015c05840298136575c29d939925be14fc1bf8381066a0cbca4b92e727fe116401480232502092416152e7ac0e4b9c1de5497819e038c22c80230162525a9ccd3992bae14ec973920eaacf196496653998a76575cb0395b12b9e0edc9cc95cd2a1a559c50f53998136154c9d084590052039c94084b327320b12ae6d5b1249e54341c38ae315b22b6c5698add0a2210349b591a6ab6356c4aeb853b25ce470aad8d6012bae14ecb0295e12b9a285496a86cf143e56c4afe4e1fa9d2387aae6d5d70a764b9cb0396052bc20e1cae6855325aa3abc36a818706f60ef457195ff0a1a53a2ae6c3872c0214ec9738ad89c3f573428083bd1c3d580629d92e72c01581e06880e5062a1164162802301614b9e18d927305860b1422c805725cd581637085470701580e3338adcac03575c8e195d72a7e575c28896012bfb285c51095fd141d580628883872bff2b9456d8ad32bfb1714afdc40d2bf3176488891a0abeb206c26f55f3940e579ea75846eaacf))) (q (ReplayFast.packedGroup 6 0x4a8e01092a2ad0b130ca4456838b063d82b40c33506f50ff637883fc96ab146c5aa567f8dd62ccab3eca812cf70e1456a5679acde59de58f850f160959be28d966eac130354b045675aca60deab39c097005a57425a6c6e90dda1bac5a6567196721574587566f8a42270a9a3c447268d59b622384a3268d59ae22d9669892612548e85667870a29ea757ceaf14fd4d1e2cd93470a5d4e0e2239382accb29041c28a34acc72a341c28ae0acc359241be81db0371597e1bd83d72cbb0b840818324acb70df41bf80992ca5596604b809906fd595e06580d5042a527ab2ac1812ba1594e19a8337006d59461bf837d01321b6cb22564f81ca034c192564da47e58f2b25c3a322cd59260dc81bd02020852b23c2e1052559161d1918106fe590e176873aabd30cbc1d987012bd20d8ab20c49b0e7558fe1bd8f270dc558f61d1873cac5f0fa422c56298cba5662a01c5cb0cce500ca315623840e0f5ab0bc175221d583ea1e9234ac17197c351560981c207a48c0551384fa544ab02c32f07660df2afac32f07660dea8bad1752be92d3e37486ed169d4e0e9c191ceabfb196435e55fbac2e2b8aafcc7050ba21b8aaf4c8ad06f5556636e86d92ab1578e1c28a90aba30e041be82eb05255736251859aaacb146ca2385daaab3097c30a5513871a0dfaa63cd650a8d530636f837a940b281450f5497847a2952a23d1110e15502e19783af06f5473e2ae8823112e4eb40a1d513234900a60a180291601387e33395fd239e518a014c02908b6387c071845d88ba457ca234f218dca0cbc37d86e29c3f387c79081430052457c222845b08ba03942448495006a0fdc9c6829327f64e3457c8b072b9a284470c8afb0aba48e457f87031fc54e3632a938ca2e345c48d053b9865e0e0a83fc33706f53a9ea2595009c3f050c5828e1f1d4e050ca868aff0b961114af8888110ae18b4786c65924c93a9e0a18afd0b8a050c58380291c3e3c34582915f088a116c22e8ae701c600cc1fa907f15fe4ee43818ea6a773578c39085b70a1a101cafc507fabfa216490788830aae4ee48d34e1f8052387c0a18afb00522be4583855d088a48e483f8afea7b30e14540507f8052050c57c8b070aba116c22e8ae701ca038c24483f520fe0cbca0584a3191941fe5838ad515820ef41c7836920fd48e6afe91cf27b147aeb058a8aa307102cb0650f5a98e2122790c02907461cfc24a845a9e174b9cb074143828600a470fc45b0dfe4cba31ac40d27d50a860d682c6828700a48af845d07ea0a84ab281430052116c24482a10caa18d4a4b8e1e8c6b1114014915f0286195422d849508ba0fdc07280350526122439182a10b6e14347908f0b0e3e0fd487a86350b8a038c8c18e1923d61034afc8a052c09460e87a85c5004600cc2a395ff2ab2063426195e32c1205041de86e9037a0dec0ba832d23064dea31ac5c514fe2a0c31a840d2c464fac30581752ba143d65438b2916161ba41c28adb1c32545491c89c49e17116c24485b70a1a111457b8b2b15222c5420694c0854300a422d845d07ee12548af8445054257ac87a802908ba0fdc22d849522be0a84af58489088a3c2a31aca830c6a2a22aacd5ff0c6a414656e838515110a86014844520a2111401481430caa3c8422e83e9004600d412582a12ab13f8e1318614854357a41508b1f15ea2a3c58993150aba103414e8fe285431714b1495fb2c6a2bac20693a126fa0a741508ddeac532a14b1a8a82abd358bc5945559888a2cfc57b8b2b16422a4458a840d0a22530626184d7274220649be8847053a281a0a1c0290286462e8af845b08ba038ca2350f5964a2c6c57890951659387e50d8a8b1c32582a0a1c0290286387c87a8b39161e2cdc0148f0d0dd2130c50d8b250aae16dc286870f11022054a608af0a1eb00a470f844520a32ce45878b3726822c6a70fce1f0052457c828845d07ea559231ac4c30b96199c37795fd0c6a216444a88512ab21cb2828d15f088a116c22e8489092a0fdcaf58f0ba0a243d478588412a053c2e40f884d1e1543d658b8aed16162c8c2ae84a30cce43d2828cb2116562bdc84a8b329e1b122422d4e1f9e1a387c0a18029088a116c22e80d3091200cc01180b320a257a48c59609943e2a3ca7f838504162b8a8c5d6090aae16dc0a0850d037a46840ba918aac13581450155e994263864aff505194423864ae94f0d9e1a387c0a1802922be111422d845d01ca034c071847309121254019802307b60fa49c695e90aae16dc286905116522c4c57a84c32c514146b049050abd3151c13e95e8ac13130c37491a111022054410863509b214ac9bd81190aca05dc3c887ed083e44c41b894c39a8242e484950519616284c2e285572772530a786ce1f028600a45108b2b0aae2c54261844508b62bdc24493b920a118d62e584c31042215c43b937b1e1a18d2a10d60915b14f6633386ef0e55387e0148e1f27b25082b1dc6e92c731c3cb1bc8812c67210ca81562d881a4f2a9ecd62d088a58cc5948b13163e4c542e284c32862157413e8823104e4fec44d8acf23361bc41c693d910a158d626185c50dd250c42ae8823104a209c428885511360cb49be9401234958ce37484452c5e1714afd9341150a2924b18c23d222557ee5848ae90a2257eab17cb0b26822c5ab16cb2b162a2cfc59084c30a22) (q (ReplayFast.packedGroup 6 0x4e43354851888e473a295c2a9122a14ac59c8a910a22525c888452b922a2c1a154c91705522c7c154852b151d208e04e846e8c67160422c854e8a575a4c48a890d065e0cb437082a9167e0aa459b8acf0b8a1bc43198b130986157442888232e1e14aa319c2a9166e17140c285550a9e11143198af4921b57a4b4982a9122a281c59b82a9121a4fec13e9315162524361548b3f05522b3c589890d02ea45641c6837b04fa4c56b879314921b15741be838d2336225440a890d2de9281e0c28a072ba157a615496bf151d559632e9708a2b31574b429159233524861c28b58922b245458b8921122a5594b288175030a57a4aff8f272ac958ae340947aabff1bfcb1e855b2bfe1bb456355ff8a2246cc58555e9922a2bf2ab2c915150e2454b154921922a245e1548b28922b1bfc48a89172ca20e8cb1e934b012e05f42c58a851636196414c8b1d124251ea48bd421122b5a0c48b95e9122a559437f851115062a2c26195ff14f65814afa817504fa5c2ca9455ff8b8a1bb487f888110ee0cb41be837b02ea09f4b855565876614445458a7b123758dc87f4915922e24541c296d8922b559448b95e92d061bfcb1e8f272696156c2c5965102fa05d404b8511123657fc20689149237196448d8b0f28f60a6458856d9ad065b6456b5565870a57a41d983a3157a1bb456f9565047a2902af4c2a9151e57a4b5fc3852e1957a648b95e92d7e0aa4b28934b02ea196459b85c52dca5c3e2238af4ae1b0aa457156bf85525a0c58955e985522a3c154838507462b8aaf3d55b2485513633d950d0d7a4c2435d53a18fd21d7a9c2c84709b546ce9c2944ca0d7162c39c4a93852e2daa319c40d2742579c31949178dfe5a4cb3e9651074658f404b817d0e76156c2c58f27122e2a4c47d86ed28f646cc5514f278dfe58f42c583a30e7659440be8181012e4fec835832f2bd25afc793947b09ea0a4c07395c30042081c39081412cbe06fa48bc659122e2c0414cc29910d6210c42b94ad053b0a745b54917922e51ec58155b7ab6e2daa888d1110e215c2e41088570a5a2dac3a0c55b0cb21d02463c2cd118d5b8e1548b1eada309f432c862ead270aa458255658b8a5592b46c70b22234444a56554d880e04e2a65c6f70c2e1c62a22d6d1288951ee341917b2557588c073483da5562102154c2a9107a2c5a9edd4cb10d120f61548b1b055251ecaa693db107a2c242e28aeb15f6270c5908ac5081a130c37885170d9a0cb4b69483daa9a1be4a3d82a92c7a156c5848afb09862a145758afb088e103429593a110464df441e829d288959560189654a8f73d8437284cb030a1be4a3d83370b025a0c2aa85852d3a4adab36c3672b1d55361549420940f1554b4642a9940e5a4c1548b2b16161574b3653af8a1e5532154d3af2d265c34b7182a92e162a02154c2a909862d72b85ca45137e2b9c25184070a3a5c2ab86c55d13822a0c57484a3080e1474523970b80f65b54a6a5709847a52b4a6b8298ae0f20f441b53af940e5a4c58a8af7275e2c1ab82c9ad0a262912b81d49715215c06b4695d0a7fb4ff431756ff88162deaa76c17529d95bf6363852ca48b0c1c35242998b8a1a9414c82a3248a2daab7dc15f1dcd4fce9f9859c96d717143174ab796d60e1455b56f9a86a196c59956938dca06142aa86f91ec2132c2c0854f28f6116419b9692a8f751ecae8518da31a528ab7bc23d13595bd620592428f1b1e3441f56f3a9ae1a9aaa6c4a92a995bc608381beaddf53cca7256ed8816130cb0656eb8b961bcc32d96e984a2179ab73d1930936450ab72d37b2a2e18b2adac4dd2ab65402503c6f52b6a5944b1e8175030a156c50396e3961e5b8657896a7ad562c02503ca072cdb2bf457696ab1615281eb36850f081657fc154c40b0a1e2a0c57484a30b3620d44218809140e0aa423855ffad4e5132adad6db23d656d4b4195feadbf4f1423455b59d5e128c2038447101711a4ada880aadbb111c23456dbac062b6ab6cceaf2d2a47aab6bd3cb0fea110ab6ac8490ff6110ab69c447081a490c9f5881902ea2154b10838096bb143c8c14b578dea50ca555cb5d070a2aaa550cb57070a2a82b68c81f10812d6e20692432ab6177a554caa9070a2d6ab46c02100625a32b67c405219e432c2318e16ad9b129423453d1a7a22092b65c1b903765b2602a8140ad8f0bc4a9556c581c612dab36c9bf0a3a59b2b61c6590ab64742b60c823104a220c42a870d0d8a18bab5fc2ed26955af637e873aad5f1a9443596af10d15aee249845aad730c0435256b7899a1b8ab5ac4a7060232c2b59c65d2c1d5ac6222937aad5f215c8839402a75f143c9d756ad804200c40a056ab880a128c28796a9a332490ab53c823102e490ab52c4a916ed5a8e41d8872ad431974acf569f86920deab4ec4592d27008cb46c1412d194f961c093e506f959461d19650a47f124c22c49158a22245455f923f0dda05d4387888110425a4ca2656458cb21ce291fd23f2c895a6e10e87470f8209fab4cc2272c8d5a4e2ad8e1aa75f130c20284a32d26490c22388152ce24ebab4bc17d034e45f2b4ac4c3088e143cb49c4050946135c234880d103146ae37691aaad23145420291aba356490ab47c1770f260062b36cae715f22c04b368afaad1b06e40de810101655a2e261910ead13129cb43c65d0d45) (ReplayFast.packedGroup 6 0x1726a22910e8533034406783bc8407171431640278532080c013832f0d51080e14c84c7004f009c10185c916022d3c366d3a50e15172610182990e1217240f6452b93d21c92263c32f1541009e0f682990416080c2ab8027065a1b5436d8337065e1c9448d89e9153214ac263963b1521131e36684c30b8a131c26185c515a223fc57b452b8aae1b5439286db041627a42958a80923707b42ab80270daa58da263c6e92b59009e14c8203098e009c48d8a910dd258e4540491b940e009c29596ed0d9b2c543749633148d1aa6b2a81ed0416155c9fd839d07ae0c5c18f82930042050405981be8a572c1c37496331489009e0f694a904160e8c366837b07ae1b3c18b852b004e0a4a263c299140e07b4105820312422a5426396ed0d51131e5508a9512362b442638acc952b2a545404aa1acaa07b410593fb073a0f5c17082932cbe00840a0935c952b2a84581492183da1da414c46cd83da52a410585571db20e8c1bd83d7062e4c641498e19004e4642354caad155e49d4490838d1c390a668f5967d05320cbc19682030d52171454a8eaf081a0e145418a7b09861bb43664a9595ae2af456984c311ff1bb4a644299a3d659f4503829915065b4c53f4299870a080c14c95d30dd223ee387931511010aa617283bc85330a6447d91eb1db20aa4b398f871e1a07b41c288ff15293e1e1548ad71e1b5b4c75748fb85323b64b3981ed2cf623ec54a4e1787664c9a5c9c3b323692a562bc86ff0c4d0a66b31829904062a549cc838517252ea6a008b6a97272a4493a83c112412a862638b06952b2b7c53e84c715c90a66b318aa105324f648f583852dda2a0a14ccaa115aa2b7c54a81ed1e1a0a62550c203030a0aa41be838d1542598a5bcc7050c192a865bc8aa127312de656f8aa1a4ea574a490c65d287a4682405c65d0d49080e0f6855704060cb436a86db066e0cbc40589210e4a57ec10589e9160a2a6457a8b37159e2c4c59f840d0b8a130c37886cc9533082c2ab81852d9527a61d183d70d561cea490c2030daa07b42ab963690170cbc0f6855725be195c29194cd1016082c1b3480b8db61b5438b92e30b7d1aa619b86e103da155c0c293a70a9e15c4b4e420384061aa459b476987464c9a354c1ed040612bc3548b132da62bd2354c20303da12bc5528ba916f22e4c22386a9093a101c40546a996f22ea42578b93088e155c490820b1c3216fc273857709d6116c4f48411080e42fc7c38eff219210c40ae8d59010a3a82257c56f1ec1080e0f685570b22063437292df0a461be432b87170d3e1ad435492e3082216fc2db820b0aee15bc8d2845b034606941018aa10816436c8348e171d4a433c865848101fa010c23180a3046b1da4257420383da155c29192df0cae1b9437c871725c616fc8d281a50b6e15bc2bb845b08221ad410182452dda102c70b90cf22d6432c2318a98840707b42ab852325be195c37286f90e2e4b8c2df820b234a06942db857704121dfc10186b5299a59cc00d80e7048a0d9c1d7837b115a2a04208916b046a08f47e08d1504e23ea28d9c84329c92a56b768a94a2d745ac7f0519da33a14b28d2c1ed0aae5c02872c17d2c113b661db817d06f9245e20394d4922b3bac38a8f0490ef0ed4341873a8c5715f439f46278aae4e7c39c45c98416592a207c3b52c860dea154c1ed0aae15cc7798ed9257107b60f68b1703da2c942e4832d055207b448a8b2b0c56103c5858afd0aba130c313462b855207b420781ed055224542e489171655189e374870f2682220443f885710ee441c315862727f917265038915055207b4595840f1616157437491b315f9103e2888afc83db103c0f68b1a8a570e8cb28873b02fa58aa0f6c2a9081e07b41978a85158a1bb4b18440f8a560aa420785111601103e0f6832f055214ac48a8b4f065a0634497892b16722c049e68b0f2ce2130c872888110fe205441088772796441c26c96850b8e172420791a502320734b4753cd83da14ac15489151672245e37081850aaa4e9c2ad83372d9656348d0452b8552245448b85110a562a0248bc915122e0aa40f6832f065a4f345418a91150258d42238a7ea79b17149f786e92c66291c52284c310ee4f329f7cad10dda57a452a5117a2f60f6248bc1850aaa07b4370854f088a3d842ad968305520cbc88b8a91150229ec48b951ea22f5a0c15491170a2214ae58386e90a55445e0f68337065e0aa40c285552d063d842ad86e10a9e111488b4917910221fc42b9107122e4df288bd6cb27de20d441b883310ae220c883937d222e245ea8991a4918718b4a8b852e8b9f173c46141ed83da245c58d5383830a0df248bc1ed150a245c9c186e92c6357a4524538383da2454590491783da5b8a486cc012c5107b6154851b03d914aeaf48a44898f197414c41ed922e0aa49c1852b03da27220fac4c3028507b62ae86e9125624bc8d0887f1112220c0a191071076473c26391a50e5616742cd847505be07d40f68775100a1f8c4864143910221fc4109107028614b29c1d631122e0aa429586e9270629fab1bc6570e4958c615496310a5558ce11e968cac631ba4af495ffac722912af4c5c52c61525e1c289baa36722441c6837d02ea46ca448c6e911214c56b198ad4a2234e142ed4917940e0aa45418b0f1382147c523823d2221243622584a708c2))))) (q (q (q (ReplayFast.packedGroup 6 0x37c2ac0c03f2f753bc6ac0816f02c63bc266accd502de058c7734cd5af9e3352769d7cd02de3b4abe7c1651a715f3668a816519a13ef62198fbcaf9709c4003434f84d209941a791b0af9300c409d57c782360532962c79f0f1e4b1275ec4331d795f1611685f504c95f0e293818aaf83017409d57bf8f9a0c2abdec7090c455eee139807caf73044425c57b7819e038c25c562f891258babdad28327f60db2bd9c091011e36e23decd931b1a1ef46c857b182ba3652bd7c051049128c632993cc944f28c44d481f7144d44760f3911c9447288c4ff825114615eb611682e904c55deebbd8269025603840ad404f809e0502bd5c10704295ea6008801704995e9e32f925d10df0c1c43757a585ce49e489657a3890e11ec2cd57a18caa0b0a331c6630ac21caabcfc2f104d15e7617b86a6af3704d426f57998dba152c2a783f7247d5216a42872eaf2f155496f481d903a137abcac49308ad5e4e37086db0a095e462b381790f1e20aabc7c4a5080e5e3635194d70bb15d16885960f071a5d12bc5c5cd0c1949ce93986770c8d5e264298898af0f133c283578586fe0f5c0eb9730a433497490c93ecaf0703f423c91c8ae97171442388552e96176ab69c65d2da60f5c17b960eaf03017c764406f80de596c0938036aeff465c26b577d851e0a140f651f583ae025c08791f490074964401401987be012c00c577ba362099abbcc099012a0b0446f57778bf64482bbac1d311414a4e085806d03d24a4abb9c1070b7d5dc604c82e901cd5dbe08c81c302f15db62448c310162008c02b84ab08b15dae0e98152aed3042cbb3c5a92c555d96321913eaec719d435e57618cea1922b77c4a92ddd3b4e0b18ed2aebf17349c955d9830a576239ac6db0db2061439a93a6aebb1114323575baad207b21cbc7dd072d5d6621690d2aeaf15740fa575584724fb2ba9c6a5287750ec386575182be0574681574f9a3a178c6a0574d865e4e42ba5cb6b047209f416157498caa0c6c35e57478dbe0d8aba2c2f707a5514e2e18895112e226442188450e9e514aba1d393051a53029c9c65327250cfe377833e8447010c111506f891a41ba1cdc1cd0735228e0ae88a2ae731be4b9c54118ca25042354c5550d51256e0f4895a814b03bc0524f8581da3e12abfc5532afd060e2aa818284a701a412952ef82c24bba8ecc2df23b11f3e03387cea6cb071c9b255a780ce569aac1c26f2b0548162f19471240a0962003c7af0eb601f40038256ae83023c650573f969e07b2b9ec3190626039a09ec05d22da04f2b9dc6f50e720bcc8a157398a461c5ab9bc8430bbd1a4637e86910e755cd69a9873eae6751348da5731821e48bab97c73b05da103c1bf812d03154e76340939cae5b5cac39d873d07aa0f4ca2ec2e728b95cae1d683ab01cd5ca610683d6ae4f15748cd5725a7f60e7415683d6a5db02ac9765723a09e35fab90c15706c15c7e07f80b2a1bf03bc86f53998aaa4e62b8ec6df0dae0d7ab8dc78f0ead5c6630286e2ae2f082c9ae5399a732153c9a881e301cd5c5624484b6ae271c14308571181a24baab87c1bf03760484a11570d83b606dab85d00d04de34f2b84c0370302596ab5bc7072d6d5c0657d9243161155fe2b781449c6b38d467b957f19755bd652296ed880a290aa08c6730c91435e3819410a083025c04c83809f6b435c8584df3a07a37cc7d84ec981363b22702c58f10ce37e60f4837c9bcb37948208e05053e3f026f2cde5052e0a946fc4de59bca0a6c7da56e3ac62542298ac0cb01ae0c8286bd0d70e52436a0c1c183262954262659508a56f4adc2a656bf81ca5afab6cc2e105ce1922b62c0cf2d895b4e1c6910aad970bf413d51dd81c24772b5fc0d3064140fe023903ead3b01ec6ae537380624dcab49c81f27593b261f480369c7b3b2472d8cc702c638f2b47c66d0fc61f82b46c31b05913b26b3f8ce102d23b22b3fc15d02be33fab3dc36d2b1159ce314828087eb0fd422b56719a8e41741389016acbf0bbc132565585e61a72b25c497084d18ce2aa8632ac93133c0985643aa721afa319c4d3030618cc2aa93990a9611640c19148ab9705fc2a554e98a4a53a277cd5cb0d853a6e77c8e9aac771c14b1886e2aaaf045c0e291eea7df4fbc68595571f3958c61989630ac73016494b5637868e1b8ab1ac0e3084d58ce27286e2a9930344069869ca7df53249f75631866600dab15c48d096d58261788264ab9712dc24786bcab5b01a4ae5558d8d8e135aa8fc1f72a254e969d29648aa27128c2d054e582b61422927d24f15bd5326139826d1a3951162518442a87b352c82f93fd84e2406a5acc7070dc20d725aacb5516b2143c5b24b558a2a2d5277ccef902be354a9f7d0012aae34c29ecc05d02812e3e2518b8ea79b155c96f41238246049437153a583ba06e29cfc37106b94e662aa8548a2df09448b753418e2a421a8d2c4a323494c56269854aa6171c3491a967ea5730b9c194527589462bca8d2c4052323143c867510f871e456285fcae316760c1c5294c01980256627c3c0ab05890e7e1cf930a9e1b05f41bf4ba98ca62d3e2ab8724955f02ac18c82c4955b4e9c77984d108b12a8628b89c895332ea49f34a95a4321caa503c38f221527a629089be936b145429089b492431c0c306491b8a0e4c8c28048ffad7600a2354c1850a9d) (q (ReplayFast.packedGroup 6 0x36240e781cd1b46365c8b184eb194e366c6d0842f2859620e0e18f5f1b11620601180808fab0b7c23d842709f613bc2f08da31b421ca40ea866f0b261f54430587f8bc60f74242841ea9330874a14541f857258e292dd52724b6507a2f8c5f1293161f605581beb0f7039c9ce932f091a1afa722ce451aba10c48674e45885210b46bb47a58f4a39127bdc4ed09c61b8a767c4f309f246c2761cf7b19ee059c7614e2da1fe2d2a6d6c16702da05bc7164da99b520a7c14b8dac9b5336a414d8eceb0f358c49e058779366280c09a8a80ab971554ae55875a9a234fac39d4411d453acec398eb308ca367ac39c46708c23672c38c16302a161ae30f86baae8f61acba3586f8046109ac35c6e506360dc4c35585981226162c35d86f30d63172c37c6b918c561b600d92a8b0d710dc2088c56b0d3121c3b558678dca0dc462b55a98dca56a2c32c1d9243d618e21b8c0cae8f0c6cba398618dca0dc45ed57f986d2318abc5c5b50a495d1e18e877ea8370b64a0d55358dee19ccbc54df19fa2406c1378d4a995b0e040f0837a93fb381c6f88cac935f54d468148118dca20443289127223e26bc4fe828d058927f612289fc832b065451049fd90221b943288725224e447c45986f9135e1af433c89fd0e2e13ac270848d0036618c06580cf0216163c20885392e8e5fe41de57478ca21be438b8719135e1af4c3089fd09d61384ba358639022194437291272c55447e082962a935f194440886e5224e447a4d0c9af134127f645988110ca21b9489386f90e2e13844fe86bd223f0444b1549fd8ca21b9489386f90e4a123435889fd0a7248341eb8a570a6e27fa52bc6df0c820e024ffc6e306e619324fed11f17fe0f5a4d8c239095526be4d781f703e227f24d7ca5703de27fa4d0c9b1135e07cc4d052b78b1e4adc07358618e2e1c6433c867309c21b941a7585b8216498abfcc6512f2e04fc79080610dbe174c2ea8131006d5d1e1b397471e412046208985b10225fe4c2e90d330bf10b46bd585d886210a46b0585b89ce13e438b4811aff235b42088810aff3194493586c291671944944931d0cea5fe48e886bb0ab616a445954bb8caa52ea726c09b01324bc24bbc4a70b4125ce04c89771b7625ca45cc8b91c9952fea5c8099208259640f683a30dbe36eca5f530d812a026498652b781b2035404d8097256d616616b87ceb0af0a7c14d8e62b0ab1b6c36f860aa96308e41605305813e11c278bc09501325252721d3050c953906a588e409b8f371c78b81931c9d37260c98dc89b7f36fc7214ceb8db633aac29c099012e0ecc9dc530f8132025c98754bf81b2035c04d8099297d61462ae8d48b09f06440fd584d89961542c25c65525bd612615782e5070207840735847806e0624b2d4e399c720b12c22c28d0956610e1639841820602c21bcc3790dc560fe2c192ccb07b51fc19d8648b0771034a80583797d260dc6475835b06a2c12c10c431086e6082c1cc6e50c456086c108c82b06f10c46415835881a2bd2c19c0f701ea3132c18ca49162e08f454247c78f8e11c2c17c23d15016016c1785213009608e0c2952cb00b05b40b586e5300a59dc09986e5306213545825805b0466012c18c6e530620dc462b8c1f17b60824044583184165c5c8db8bd2b05f60b437289ccb05b14544df52abae7a4aaac15c40713b160a608284890971609e10585b8b04b0a349fd58238dca146409a8a1eb04331e4c0fc05f251d607621c843b18e5606e1678256b033005c12b58178ec2262a25dc591097560561139780883300bc20c58138af616e2c08c6d52081603e2038ae6b01b4e74932580b8b164cbac04c0e30e3e12348a058078d9e1b4c0ee81d90a092e5e5cb851f13c960163728b048833007420c58038cfe5cc288ac70506c514c64618447222a1b2429848c3888e230ac00c62312415ffe32997fd8b9a1922bfdd4fd28ba375ab74c6f32dd15fe632886750d765f4c35e57f783ba075cb2657f586f23cf4b1f57f38b9a1a1432457f181560b22bf7c23305255fb68699341a682433abf5d3cb27515fa61448380afcf344c2198feaafcb5f84bf1c4e70c1d5f8617783492a555f7e3428dd6afbb041c10857db894a1a9aa2ec49b28b95f6634291d0ade75bcc2ef54698dfe163439e52f5880a51a2804c49b09264d9a6fcc1e31bf13eb626583f499bb337497a8d1899bb3374138826f1f8533767d6827320112a8e0328cdc946f28dc1838aa2a0170b6416a82cd20153376033806b19b95f5e03280f5059a0322beac4e52a555efeac082732f7d5f4e8e89309232556662ae9598ae3f154c2ab818aadfb0134b8f561380ae4a5a8d5c511235520f626185c5081a1764223883ca88f540c28a9446a9471974317459fa946465c2cf5411ac260e0278ec653051a0dfc1bd86df025a3dac3264dbb8b9a50423d2d6fd1e3a36ea11fc7ab0f4a08fabe8c67326cd5f3e04c82ed2e615bf60cc8dba9b6f06640c78db69e3f071c07d87749ca313a434b849b0e79207e2ae9107103e5bf43954dcf8b6e043c2dc4dbd9b7a064c0c78dce9b7b36f40cc8f1e9c87390c6cd4dcd9b9a363a726cda11c9a064472d4e499c8e064472a4e439cae06447244dcd9c8606447284dbb9b9a063c6dd4f1d83263c72be6c23d16515eeea1d86a694f72b1c11e8a7aa99f533c0734df184e2) (ReplayFast.packedGroup 6 0x540e080f3112649b48e28d8905be07846cb407f81c2098c067807e802b021c64e807b002917e62428da6802b07040708c9d1b4a0054a3a826528fe09a46c695c71b220ce4139940d1b4e024416c8d931b0e3654c0c83491fe6569c6cf8d8b319203dc0eb94150f9d00566d28c9d00ca070406780e10bc217d42fd85f91b4e366c24280151b0e07940ef81e703b2365c6c48da31b160b7c394808f01e610b43b687731b32484c416866f0d3e628c13197ad043236447c0829506020c946c958a381b603545f6825f281a0d4c0aa83eb1b1900566d285f51b4e17ec6cd8485193a00546d28c9d019e038413182251b1a09cc6c98d9530320ca430b8368b03332746ca82731b260f441e595a71b1500566cd8da70bc2070419c81510f0a1fcc20f8079002200543e782df05b2628c6cb511b81c2446c13243e5993a07041128d8d007e571cc0c8d9703b607940f08d8b1b0e505407983e500f96066116822f071a60646c581d7070560661168d91193a0894ae38d8d007e03cc03e875d0e964c063e19300ab8f363413993019b4a4c046c951d9810e327203bc07711173684a1c816f03b2362a03bc88b00ee362a445cda501c22fb40b18d871b2a222c6c7834d04d2098c2fc84e52361222ec7681631b0e13bc6cd80f3038201940f28d9705be077c6c4808f240e1eb43f6888b083e01ecc0c488b8bc6476203bd8ed1b4a03840ec81d703b6361c6c48d9700ee36546c7888b01ea03dc6c995c71b3d63b624398eb1b46079ca1c58eb890a121c6cd98e989ce368a8ecc4ef1b350e6e8ec8d9280ef058c6c58d95028e50e4033807703b6365c16f81dd1b461ca424381d71b12023c0e080e101921dd43ee87e331d219bc2f0826928fe0ce41cd8d90b1d3038c06780e10d3e44bc6c986a12576367a449c3392f5a364416c809101c2098c1128d8d004209a40679131193a224c6d284850bf6366aad3cda5193a0384ad3833904c609a401080350bf6366c21684131b31569e6d28c9d01e6365c0708bed31ca36341398d932602369c16f95a71b3617ec132947f1b223b3c0488da3090e47ca980c0e3019e038435785f526361a5ca3f9300ab4f070416f84852b4e47cc04898e78022364420f85e128fd63966d28c9d01c20894a9b8d9b085a503c6cc58e38fbe4da2c70d5811b191dbebd680911b21046e08d808f038203843b758df8672098ac40c2d91b4e0b346c9911b3101628ec518d90b1bb0b4416f8d931b4e0444247927eb1b75eb46c852a5821a4a92c4ec47507be112ac48d2251b3d4bce9798150a9674ce421347d59b4e1a8423d80fd0bc20b2c07287d51b0e019c0e8957b1b1e0ba46c89477105a19ac33786290e5236746d194b3225555ee0e88067067a456c90392210f5a004c12d515b801a003cabd430d8d4203f416582ef05d6363c6c8989d313e3634ad9915b06191f5621187d4919b024410f88cd2a8a36341389890a967108c13e94371b4e178404882cb01a213ec2b785451b0e362403381cb31b6364cb15923f1b3e189435080fd2965636e16582e305ca363c6cb821f067a549e12d87812a4d50de6d380e501a211ec24284870902367c6cd8da31b3a108caf085cd1b7650dc2b784bcb1b344c464e58d788763272c6ad49903fd634e3b987df06724da2c68c1c5038e632e6c383551b2d62060748109193a04446cf810d1b1662046c780d131a2366cc658264b1a30424c67cc9d022263362188d9eb19700d40698426b1932fb423b84791b363b3c6d158818122058c0e282d504de1ea444988f5067211e423d8d951b2e368c6d383cb1ec552660b1942982b6361a8fec2cd2851446e2fa8da48fe313ec6d147af85ba042c3f88d9b09161ebcc6485e13102446a3d7c06d0f561ebc909914f02a2053419e94151b2e025c8fe81e1283236340738d9105ca52646c958c9aa8247f46c647f185ba178c24287f130fe107c6cc83db318f014c20947f18fde1fc48a791d3029a63160098256b157042c89880511b1a09b4c5558c38bf6501421358c180da042407358bf886210cc6cf85a91b4162f604882d7240d4a1e16782d51b264a1c6c8540d84de36541a68d8e87d70faca0658bb80e22fb4ac0807d1b1a00e41128041006e0fac6cc58b99b2a0d346c358b789d63682a20d53d28815f1616582cd059e0b4c6c88d8f2f8a369ac5ac4292a7a3662c59c2971b2162c6965942cb15f0974117822d044a0b04163837b315e04341e78744b15f08b411282c70ca61c8c11783810582097412f8035006201c40df818b315e367c08895f726a2533ac57c42925463662c56c3cb1b2962ae9358d92b1530f446ca52cb886210a464e92cb1b31308e17684950c86308c22c845b006a14fcab48292861b0a5c136830cb14f0d346ca541b8c520b340489407052e1f1490987e30f961db4a0d8391061d62964998d8ca84b0b6414094250cd5628ebd698a186923652adcc0912b71627e13682711b1a3274c4e87711b3d627621892271939626e6d298998d5a12e2c4bc091011e3644c4ac3771b11624e1678069049a1dcc8e38219043e20b414a8d910cd60ddc31283732ba162468fe8c9cb11f07540e68da30a8a36223d8cd8728721ec2c46cbed0e49622ec418d94b11309cc6c6588783ca056c275801f1b4210bc2198d9f310b020464e5883b106362c9458129024e))) (q (ReplayFast.packedGroup 6 0x365c4318d950696620a431c01f118212442448d9b1b3e034c43148c1824e362404780bf08e604c46c7806901921e4c0698115003e36748228da3092e12346cd8d9f10c710c4c6c4805804a00ac00a80e901b6039c2478d9e8f2f049c1c6812906f91e460948127090e12146d191631b3504c6c5381308c13180430486e28e8f2fb438186e30cdf17bc6d241318062098a05fc0bf059600c413180bf0262369c16f866e889b10c4c5a8c9c826300ac1658025017e00cc00f803117da594c2678265018317fcb8c40bf81760b2c08a8033003e00940158031002a363c16e82db059e0b546d38d971b26364405f8ff101ce63046c58c9d2ca60ddc6c480c10526218c9408d8d28121a5c6d181310256134c6c3845f02c63674933971b208904c65f685f11b4903066c782d51b220b6c6cb8377006600ac012801f2ca60b746d3803117da19040608da3099e504c27e81308183363c16a8d9105ba369c3218d9d05b6365c1bb8d89059e364c01580bf004a3fc46c592871b3e031c06181150b2e14a482295dd0f2d02fe6c782dd1b4e12546ce84991b360f8424d8da3004a4a1c6cf82d51b220b3c6c982db1b2e031c06080bf022a00cc00f802b2ca60ddc6c48529208a1e443cb8805089a23043128d9910c6363410d8747007e4d2464e528785ba369c00a848f250d51f639c86d70c8d519e27791e6a81b47441b753018c7e116295ec1d531060d2c6cb423197da08bc1188f7b1b4200d4010842701a610ecc6c523188f612142408d9f1b36367404d887887331c9c6c581c5067203a40658d9305e2005403a8163022636541a48d9731ba0f141cc8da50fb617d43ac947531c148be0e8875900ce036cc5e8d910eaa00343b582db05a2363c6c9926b193a51fc30391e78862366a8eccbed086210ec6cd8da51b420cec7bd51cb83a2019c06d8003000a00fc0a58d8d23e2296c2188d9b0c0e369c8aac47b05be481a88dcd9703a2361cc41834706f51f0e17087c29f1b149c2b34f8185e601b400a8109079648c419483bd0d02039a650c1110efd23d6173922e91db364410c889385b259ca03bc077004602041f38d991b3e139c21a8da080ef592c03b87fd9b1e1ebe2fd8da480ef125c27d8d8709e6592c2f08bed00ee367c3d780db1b4a17cc8a28da705ba5d04abd8d8906ea365a3d7c0771b3e11ec3d7407789f601dc3d7c8931b4d05568e98bee80ef21ec6c58d87038a62ac3d74015a3b205546cf80db0ffa366c00a8d8f01c610ec21b8da11b32369489084e70bc217cc2778da31b4e361c1cd807705ba55ecba08d9703c23622449c8bd1b49222e2738da081b703dc07d80da8ffb05546cf843123b10e6e241888b1b3505568ec81551b2e076c0f281e11b16361ca0a839b0977453c43a439b9b4a05546cb81e91b460e6c0f081db1b1603cc25d8d9b1116362404780151b1e01a40e0875b24ce36343fe80c89117121c23f8da71f0236723fec0151b1e038416a82cf112512ee0aa8d9703c2362404781db1b1603cc0f48da303ca361ca0a839b1b4a00546c781c101c2120c3fe95ad1942453c6c982d50eb6364493387c31b1905566d280151b1e070407180cf01c20b6c4458d8703be079c0ec8d891b46362c04780f311da05546c986b911ea3e343ce84bb03fd3e3600a8d8f00d20704a35876b1b3a121c2418da71b363e061f788bc91eb0efc7f9415591da222c6c381d91b1603cc0ef8d89011e079c6d18da5002a363c0e080e3019e09c41e2815503fe164425e80151b1e0b6c03481c10d3e1ab44478da730d21f220aac8ed1116361c0ec8d8b01e6077c6c4808f03ce368c00a8d8f05b601a40e0879d0f461dac00384830bc205546cd48ed9b4a01dc6d386ad2f6d222e6d280e3019e23b403b888b02c6369c95e8d8a91db00546c7833d0382054400a8d8f067a0b6c6d281c101c603843c1914f0fbe474c476826f04e236346c98d951f1a1ae47f9912f055a0efc6c58d91073203cc048821f17de1c9c8aa85e1225a369a476c0151b1e0cf46d281c101c223d447691cb01ea3634449cd911b261f0e1568f8c8ebb1ac425e43eb89de361a1cdc1db03ca362c0b18d8682ab11fc0a6d3df1b39046e07c80f501b7362c43d8c9c810f03d4ac0407f9b32448c6cd4015810e005464e98a700fd005604380e117da005403b888b1b4e36541a682690c0a5f5200ac0db010e07646c580f300ca079c6d181e51b2e00540e080cf01c201f43aa875d0eb248a43a5811b04c65eb410c82251b2236343e198bd1f02364c2438479052a0c946d386b11b3d046ec53808681b7021c07080db01aa2fb401f80411b1a3664112826504c61c141a9815507d5021e00a8d870736369c0438c9d029a01dc449811a8cdf62846cb43e58bf609920a6c39b1b4e361c00a81c101c2327403b811b01e605346d09467229e1d6c03e8433007e36946cd95371b190e6e88d80cf004244c43378c9d1b0e058c1f2411b9b16076c6cb81dd1b46075c6c480e10cde0994131911b0bc20ce46d391e7090e0b7c3c1811b0fbe20b407a839a8cdf362c0ed81d7045e08b41c1414d993a005407981630cde369c88d8225045a36346c8803f00fa1d543ae877b0e9605349808d96829b07040f09415029919be64e98eb0cde00fcc728d8c8cdf058c00a889301e60704337807d001a51f2337c07700ca) (q (ReplayFast.packedGroup 6 0x5c6c381d30fe2362405f811504d64884048814e84d700c413540118262363c018845f0022046c6c982e304d71f2c2f082648023365c35b80831b36045400b8d8708be5dac3c287f323e204c46c781d30fe236240968067017e00c491098bd0022364420f82e90bc24f0413546b78106366c08a80171b0e117cbb587850fe647c40988d8f03a6019c05f86b7244262f4c7346b78fe236240978bed0236364c171834f0bc21f2a22fc1311b1e0ce400b80830ab61fc46c4812f00621adc1334131802e361c098833d110a365a098c45f1b26020c6cd88051b4e178c09880171b0e074c05f81150f96456c910488588be364c0418d9b100a369c2f181310ab6005419c8d95079650341de4131802e361c08a82e105ca36446cb833d02625daa402c45f1b26005c6c381d30fe2362405f8115002a0b9c40281892442221419e8d8b1b2e0f3c0868181041d06263f88d8900660622442c45f1b260b9c40280171b0e074c05f811523de48840b197b106720cf464e8f811b2d117e00f845f0f25218e2f1989f0ff9117e08d80171b0e074c0418d9b0fe2362405f803304e21ff42f18da71b4a218c0c4c091012636446ce84950c86062422f4863802e361c05f81d31b2a04548f7922102c650e419c833d1b16365c1e6836a8ffb4de4bd4841e8fe300ac012801702ea00cc00f96532c911f2e0418d9b002e361c08a80250056005407480db01ce367c24684891b4622146ce4797b142098a2fbc48b1b3d020e6d280830bee17b4019801f004a00ac0188bed28251e4e8b08c9c8e87365ca0c8d908707005c6c38025005600541c140838066020c2134383a61204446cb927f067a363a0a7c3771b21020e0418339002e361c05f8115003e00c407280d308e6125c248848b04d6368c6ce8d9f1b1e074c04980db067a365c6ca91ef2262329c64e81631b15020e00b8d87017e04540418473092e12442458da31b3a367c0e9809301b64882041c01f0706367cc4280831b260e0c6cf8033099e109c00b8d87022a053c2738da303a6054c8a7879302c6362ca1687428f27046c2f080171b0e02fc5f697cb1b1e1824303812d1b4e36242439740829f020c6c9811b0066109c2f084cf22a6005c05f85052872053c8a797cb0ff9020e1c18d9f0066109c012802b002a020c088887911ea4a0ca1b4383802e361c1c18da309ce3684c6b807790f601dc0b28d8a8f03368c399c4e709fb10ec6d0438381b600cc21385e1099e005c6c380bf022a2fb40e984792442023c8ad8d891b1e04b43044359aeee36920a7c0171b0e04542739439029d020e00b8d87022a00cc04182e305ca0b846c78d971b22109c2f092d702631e045f74083802e361c05f811500660094015801517da039cc6080e9021a32746c58163038a1f3c0478d89025a04bc27e4081892e12446d185291b39018e05f81150062488419c8266802f04c400b8da705da049c1798062802f04c400b8d93024e0b94170806382520e0a00bc0171b1e3654094812b00620d343a38266802f04c4068801f002e09c4c4f8c9d0106366a00bc11b0102368c243835900d2049c6c4808f017e481c3f6877323a61ccc6cd85e3002e018a399c13101ca04ac094803317da13f68a28da48103020424284fc810301a408d83590262049c6c4808f017e007c3b9874b23a61ccc6cb8793193a21ec6c5888f0d4202046cf479389f6366c3c8c433316d1cce1758d91043e018c27ec4fb1b350d6609880d1024e36240e781c31b46362c43d8c9d09f6366c21898bf2c56367a098c1271b121ccc6cd8131039e1fc2098c02b004a005443180e709fa362ca1683591b4e4a946c986a108f6569c07487971b2e04c46c781271b12023c3c9989289fb0d646d3879109f91e4e3998d9b10c600cc97e44fd824e36240e188630e66366c01992fd0262363c03481271b12023c05f802b004a005443180e701d203243c987331b3613f46ce95a7025604a408a803317da56e46c8817b0a4e117c32284ff0dc51cce1ac8da72b4e00ac012801510c6039c07481311b1e049c6c4808f017e178c24298b11b16070c9bc824d002f005c20f44fd86b2369c240802b004a005443180e701d204c46c78069024e36240478129017e045427e8d9b22c650246d144fd86b2369c0988d8f0bc6499a1acc127025604a45f6930106b2295c37143598e66218cb2a869b0d3e005409381290f2e365c98095dd1b3a569c015802501ce03a46c480bf022a0d641de83bf22f6364c18887cb0f1e411427e8da2acab2fb4093812902564c04aee8d9d0bc2180c9338d9aabbb190c1c053018e66218c3cb8d97025604a40198bed2caa17843018d9b24ce11646ce5267ab4e00ac012801510c6039c07487971b2e04c46c781271b1202fc08a847d24ce368c98081c32b8f62c46c55301811e47a419c9886a4cf01a404794088e6700ac012801510c6039c07487971b2e04c46c78069024e3624047812b025202fc08a803317da1ccc39b86e31b46073c9808d9d08fe499aad3c863025604a40198bed1b4a569c8a28d9aab4f00ac012801510c6039c0988d8f313e364cc6098ce9183633464e48639182218aa04c1cf24cf0324650c793208923063cb8d97002a036c6cf848b1b36230464e80f501e6364c6c583cf243e10cc6d048c181b6367c43d8d8b01f232846c948638f2e) (ReplayFast.packedGroup 6 0x36941928077193a1ae4c6640bd9b3603946d28bed017a0ffc0728da500ee327400a988d0d6a1d1415882bb1b2236341378d8f1b2a44bc1e58d8b1b2e0b5c6e298af247502f66cd8077193a63341cb847301ca037c06c8da5002a053c35c92950912369c1928da31b3a0a5435c80bd1b1e0fac6c687c31b2218a443240bd87c23fcc03b8c9d083e1fac3f79213229e1f741aa833906b602fc6c3987101790d5691d97ad11d902fe1ad80bf06aa0b7c6cb43eb852a550410d87ab2426188c44992df056236421cbc4f11b1e36941cb86051b4e178c6cd866f1b4a0e5c3028da709e2363c2f18d9b0bc24f7c6ce8481012601cc16e8077193a0194008801517da036c1f582e125061d141908497055a368c6c6872504de086c01f843b1b421adc90391c50f5a095434a83390e8f52646c546b78392362c2d8953287d7036c6d283970c0a369c2788d8f0bc6366c2f093df1b3a120404982dd00ee32746c8821f086e36641f391212c965afc6d18295112610ec92c8da12a4a0faa302c6af25710e5e2788d8f0bc2369430286af0d720c5c6d38d9f05ba178c6cd80db002a48c41df8077193a01942fb93df092e36746d18093315a365c39481d5072e0322337d0291b3d18162f0861d1b4917de03980e7005e109a278c5e11b4a13c46cf86b90c3913c62f0801505c654442788545889a366a278c2e3061a17da22fd1b104c901de03b8da4873744c4a02986e84630b4c903407780ee369c1188d9b117a008c8b04231a44a62d46cf407780ee48941cd8d9e80ef48946cf847b24d6364cbe280db08be361c6ca82311b1e01dc0488093011e36446ce8d8927be1784abd83771b2d01de22f8d8709e2368c03b888a89e348946cf80db08f6117c6c3806724d6364cbe2887b1b1607143ba882f0d42165c3a684f11b3a3e3489544f1a44a51046cf4231a44a367c5f685fb3186354411883f32d6e099a22fd891002200545f698b51b3636543bf815b22c2034c27b8347004645121cdd8b51b350d6e0e981d531950c366d2823107c90b5e6ca835b1b260b5c048839901e60ce41a6830d1b0e367c8f9811105c60054239923124fe00ac6d3435b85ae09f404898d101e601c4032801105ee0d6c1398da51b1a634c11284730736366402f8ec92eee367423e8d9a873710b421c839b1b3663a46d0435b9b2662846cb835b012e4ee21adc39931a20ce408d8011065e4da43ed87df0eb247fcc5d835b1b0d0e660b198b887073654186c34523b108866c381d10f6106269ef933307e61874359864680ff10cc21c807e82ab056c27284f12c6d053e6d286ad1b2a053c4658da0829f36940aa810b029d0556247989a82a7043c356848f2575053e64e848f087210cc6cc8d9b0be64482098c01b2f9d04be1f388bc817f0ce435c835528ca365c1df9260817b62a46c540b985c61e5a041c6530591018e0e4946a804b006c0158015004a0b9c94a402b802200b400e802f013636746d2847d1b3617cca9d40259b1632746c9801708e6005407380251b1e00ac041839900c616a49bf869b0c0e17d475e8d9a80c70ce46c58c9d002e031423980150b1e018c29394151b120884c3840839b2e0f1464e801702c602f406389331b4a36342fa97bf21fa62ca031cbed010500ae6c58c9d004a363c00b8bed0e6e018c015808390ce367423e8d9b0c0e3b3c132402ba82a00ac6c44063828e11cc00a85a926fe4b6c30386051b3611f46ce8fad0a0d009600b8163017a03140638011002a21c475883391b2e3d8c1df8025282a3624015859126fe635496d87a30bc25f2a015c0c517fe149c1108874804b1cdc239801501ce00445f68375004a367423e8d9b00562ffc27984f90a72180c37187250c6e54c2015d37f2e2e4b6c79e8602804b219cb8b8f6a802f0bc41798d8f1d62365a008c0330106366c3f88d89002211cc241847d0262368a008c7f11b12005c6c380bf022a009401580150022368c05c80631b4e062424d80e7025e367ca1692a90216362c6c98c9d02c6229a098c14f1b3904be0418d9b003e10c43c940638022368c05c87f11b12020c6cd801f004a018c6c992a91b3e10c489a8c9c80c7020c6cd80631b1e178c0088da3017204c400b8d87017e0094015989f0ffa07146c5887b22a2230205cc0631b1e020c6cd80171b0e02fc09780b908be369c2f1957b1b2e0b941758d931b22627c18695b31b3e1ecc3f9947130fe367488c8d98817303940318d8f0022368c0418d9b002e361c08a80b901b6046c6cf8d9307060b9c17081531b4e36443c185e302a9117e0318d8f002e361c05f811505e60bb46cb8d9103a20cf4946412f80c6363c0088da30fe2362400b8d87017e04542a28d9d012604bc22f8da705e6365c0e8927a88bf04bc3f88d890022368c2a28d9d0a4e018c6c780831b36005c6c380bf0bc655ec9428d970c520bac6c8412f81ca00446d180171b0e045405c80db0236367c6c9838305ce0b840a98da71b221df43ff845e80c7018c3f88d89025e04b43a3445f8fe236240418d9b0a4e15144468d9c80c7117c1718d930236005c6c382ef1b2e07441748d910122018a22fc7f11b1204bc019801f004a00ac0188bed04c60994337963a84d7124c0a7c54508ad04c6012802b002a03a406d80e7091a367a008c0310262363c00882ef31be04c46c7801105de)))) (q (q (ReplayFast.packedGroup 6 0x2fc6cd84911b3a024c3ba882f04e2125c6d1946b0f9200ac6cf84991b4e1a8418883bf0e52223c2b58d8b0b2254ca06dc02b1b3e005c05f8d9b017a01c46c782cf00ee3274138811b00ca087cadc94770bc2496421b8d9907ce4f7ca9c8d9d0506369a015c14f017e366c245802b1b4a2fb425c92e50d66036c6d181c92252362a06dc4fb0b5a5572015c02b1b3a024c05f8d9b0916005c03980bd00e2363c1678077193a09c408d801501be56e406d874281bf02f40388d8f059e046c0158d9d012601dc64e8065002e369c9bb87c9017e366c13880150bc2448c03f8d991b42010427791c51b0e058c1268d8a81b7005c05e80711b1e0b3c03b8c9d04e2046c008801523d20ce4337402b817e366c9ef85e11b4a00ac6cb80bf1b36005c05e811b00e2363c167957b1b0e13dc1f7848b17da4514008801502b60d1c6ca402b817e366c245801700e601dc64e80bd00e2363c08d8015283236449ef85e101b623346cc84391b4213bc2738d8703a6368a00bc0bf1b36005c6cf802b05d2369c240814c802f09646d180bd00e2363c167811b00ee327413880df002e08846cb80bf1b3601cc23d84751b4e367404d930685d3005405f8d9b00e600ac6d384811b3a47dc23980bd00e2363c167811b00ee327413880df002e08846cb9419286d00ae12c8da3017a01c46c782cf023601dc64e827101be005c1108d97017e366c039802b260d096605e80711b1e0b3c08d8077193a09c406f80170442365c05f8d9b00e6005423c848708fe367c6d38d9d05e647da00bc0df1b0e11cc05f8d9b00e602f403b8c9d002a63ac6d382591b4611e423f8d9f1b3a47dc9ef80170cfe4aec6c54259817e139c6cd40df817e366c27d8da308f2121c1868d9e817f0ba4008801504b20ce4a1480df04b202fc6cb8077193a00540e981c51b46362c6ca98bf2b21052619c8011002a0524a144259889a367c03b8c9d017a01c46c782cf04e20d6c0a78da7085a366412c87b30fc648146ce84892c5e12e4312932086b7178c18642e989060ba46d1430d829e369a174c44d1b3e123403b8c9d317e12da06fc0bd00e2363c167811b01be369c242886281bf11340a78d9e817f07446c38339311501c603b8c9d017e367c8f380bf1b3e01c40728077193a3694bbb82d6817f369403882e91b220bc46d380bd17da037c6cd85fb26664f7c1f98d9d0c9e18a405f8d2d2d6e35446ca40bf9b220bdc03b8c9d1b1a0b0413980be81bf01c41748d9101220bbc6cb82f11b4e0b2c05e811b00ee32740328485061a037c6ce962f07d244643128415311e017c3b98d8d24b2501a06fc07105d236441788da70c520c3424282ef1b2e039405e811b05ee01dc64e8065072e0d6c6c687bd28360f1434f80df1b150e5e03b8c9d04e636341adc225281d0c3603b8c9d085a366206dc4b91b7658ba05fc297147101c603880bd023601dc64e8065002a02fc6cf91f71b3a024c1868d9b01b611f41f08273029e36346ca8da728ea4754499834d05a617846cb8d8703a24822186c0bf1b3e01c400a848b01ce00bc6d285fb2665036e05f8d9f00e2005422280db1b461234bb880e71b22053c6d38629061a123403b8c9d317e12f2186c14f1b4a1acc32588f281b702fc6cf80bd00ee327400880150866053c6d08da701b60b4c1f0847d0126046c03b8c9d00ca481c3f6841f05a6046c03b8c9d00ca4ddc3e48755002200542f094751b1a56041268d8b07325262126c2d30b6a487c1df83110d3e12d206dc35b03a650a205fcda5049a151205ecd931b4a02f405f8d9f01b6363c171824d8bf60c3206dc0bf1b3e364c05e8073002a0fac06d847b08ea369c6ce82e70136039a06dc3eb1b2a364c05e80731b4a005406d8da705ce181407383cb2cb1036e6c98397049a364416a80bf1b3e036c03b8c9d00ca0ffc04892070f5a2fbc19c83eb017a01cc008801509e2367404d80e705ca365c337c33d285113c61268d9105aa02fc6cf80db00ee327403283ff01221dcc92c821f050718a414143ff87d609346c8821f1b2a364c05e8073072e369400a80c522360b941e580e70c0a0ca4190809b1b4e1a7c14a8d9d0c5250921f5c24d1b22087c16a8077193a365405f8d9f01b6364c05e839700ca03942398497092212646d18d9d1b4e0fac95e81d31b0d0fae31480910eea1dcc3f192590cd6224c34f82950649093603b8c9d049a09bc6c680bf1b3e0d546c9424d817e367c06d8d93017a01cc1cb80151b2a0ffc94183eb08e6125c24884991b1a368c6ce8da70436024caa082dd23a619bc12643ff9b2a02fc6cf80db1b2602f403983971b4a01dc64e8065002a364404882d52b661eb48e984f107fe039c23984970ee6368c337d2bd2a4a361a1ffcd91013623c41ff8d9c89e3364404880db00ee327403282e705ca369c6cb911b22a90ffe2f685f30c9e369c31488f287d702fc6cf8d9300ee32741aac8d305af10dc6cc40bf9b26369481480bd9b4a02f4add80be81bf01dc64e8433097a16d46d040bf85ae366a05ecd9b1b4a01dc64e80e5017a02fc7f998cc817f02fc6c780df05af11346cf40df80ee3274c548d8b01e611cc07280df01b2019400a814f252a12249438da71b4636740e48093240e1fb4a3840bf817e0c6c391844d1b3e0b5cbd691bf058d0b5e0088015096a5c7ca9640bf81ca) (q (ReplayFast.packedGroup 6 0x448c2f084bb2f95018e039801701a262940038d8700ee32740b180811b26005c07495810eaa48a405e80631b2102f60398003004a366c3d790fc801b02046c9800300ee327400698888103000c00b811100fe367a039c003004a366c19c80811b1e01cc0038d87002e01dc64e8d9f285a04446c588711b25020619c80c5000e361c00b80e900ee32740068d8d00fe367ca1681111b16364c0b195810eaa1dec0a8407f804a366c039c077193a11e43c04025800e361c00b807708ee12142418d9f285a00466d380251b450036112801701a209946d295370bea17e46cd4003800600346c7801100e3628400b80d100ee327413491c11b1a09cc6c98da5022217ec8f38d9e802300346c78003000e361c03b8c9d0022058c6ca8d8b06924b3a008c07f0021018e10e91fc8023000c0068d8f312e001c6c3801701d201dc64e8065238a001401f87cf1b1a0ce4039400d80ee32740088d8d0436005c0748003001a01c43aa91e304aa020491480631b2647f46c88257000e361cc4b837704a6072c6c440818022363410d800d00e21d548f182550006005c0748077193a01940a498970ed501c60088d8d043601dc64e803f001a000c0038d87002e03a4069807d02c636546c5942d021a10dc2188d931b32366c04091210bc25514a15915a8023001c6c38017019a01dc64e801100e2058c6c5942d086e366405e91d3017e02440498d91302a367205fc077193a005c0038d8702c6362ca16943901d254946d184e723cd02f60068017000e361c03b8c9d00e2058c6c5942d086e366402f80bd000636541e6943904aa0ce41b58da4817b01dc64e84371b32005c06680cb0022086401b843107ce366a038c003312e01fc0384081802e001c6c381c51b1650b40e98da300ee1ccc64e407f802e001c6c381c51b1650b40e98da300ee3274965843b1116366a038c0631b26001c6c380772b5a3272031c00d0006625c0038d87002e04346c581c501d201dc64e80652b91003600b8077193a09c41378d931b1a04446cf8077193a10dc6cc843100be4a3c6cd4003800e361c00b80e901a601dc64e80651b2e07440018d93022204346cf8d8b02c600346c7833d0f5201c46c6400d8006364c006801380ee327400b81111b3e48ec11791d88007003403b8c9d000609cc13880811b1a08946c74003802e03a403b8c9d00ca001c6c38d9703a2000c90387ad23e2018c6c7833d017a004c96b4063801a01dc64e8063007e3634039c225002e03441314063801a001c6c38d9703a201dc64e8065002e03a4001876b0eaa003c6cc8011002a4714a4c807f1b15003e03b8c9d008201ca001c00d1b2e001c6c3801701a2033400880910126000c0078d911b3a018c6c682272f02366404080730eaa478c05e89331b1d02f619e82548103005c0688077193a09c41318d8e80e7005c0748077193a004400a843700fa50b43a34063801a001c6c38d9700ee327413980631b1e0cf447440638ede00360038d871b2e074400b80e9019a01dc64e80110672018c6c780810122024c0068d911b3a08b405e8d992f0236340398d9f285a04446c58d9302c602fa03fc01701a601fa05fc14b23ae560205ec01700ee327405e8d93022210dc6cf40bd8102003419c80071b0e074400b8077193a02f4a168d8b02c6052cc718782817b01dc21b8c9c81030ce403b8c9d010201cc16b4081802e03a403b8c9d00ca367ca1681111b164d946c9407380ee005c069849d00e6044c03fd8b106b2366a039c07707063272038c071240e1f3c3d68013086e096c6cc84310bc244846cd4071802e04446cf8077193a02441aa8d9080c7001c12786128057165c2b54007802e001c0888d9f00ee327421d94671b41001e03b8c9d1b2600ac6c7827100e2366c27784f709fe3684003875500c610ec6cf4063802e03a406680cb00ee32740088bed021e362c0b7958100fa01fc6c680390846467a003c0711b3613bc6d08d930056363c1678077193a09c400b80e90876367ca1680631b1601fc3d1816f0bc2001a031c21700e2366c27d8da309de36846c9802b1b1e0b3c03b8c9d002e03a4032810f1b1605bc0e4859500c607fc6ce8d95077e0f146cb834b05321c9c2b58569090e149c6d393df0d0a457a038c077193a364c0158d8f00e21e446d14071859e01dc64e8271002e120c03881c92b8d01c600b80e900ee32743fe835b319900ae0088015314e056a00bc0170056367c05f8d9b00ee32740388d8703a61e02038c02b1b3e02fc6cd8077193a13bc27e40178056367c03b8c9d05ae036c6c880990056367c00b80bf1b3601cc05e80711b1e0b3c03b8c9d0236019400a83e70102481c0498d9d092250640738d9705da1f5405f8d9b0126367424891208103036c6c880990056367c05f8d9b00e602f400a8081084e50640738d9705da1f52040c7ad00ee327403280bd0236005c0388d8f059e02fc6cd84911b3a024c3b6878f04e2125c6d1946b0f9200ac6cf84991b4e1a8418883bf01ca036c6c8801501be365c0a68727077a0ce41bb82551b12004c040817a829b02f40388d8f059e046c03b8c9d00ca005c05f8d9b0922367404987750fc620bc138802b1b3e12646d386a1238e0a5424b8da301ca036c6c88bed0b2619b46d0862509c613b4bf740df817a01c46c782cf023601dc64e8065002e) (ReplayFast.packedGroup 6 0x2cdc9ff91432e76474494486ad0b6e16f42a981db16021044b35937515425b3a499c17f11d2234c49689311266373c2dc932703b660320bfcb0102fe28e62918b3682ff2bc420289c90a1a23a4469950d165a24b449886eb0dfe1c3c44088152486137c58781352afe286c0bf862691a7234c4e448f58d720f62469cb0116722bc428b88d314722cda469c8f511a61b9454e48f5977e286c47a8b37160204fc09a85170a462f0a5e2c22d0e2a56225e1caf1160210145e0c4111d492efe47a8b3711d2155c10585230b712e5ebcb8b0e926723a42a98b0115e22c3c28a84052486206c44491a7165a54348d08b3891eb23d44998b9711d22bc4a868b2d0dd6154c5809691161d2e5e498892d172e23a449689310b7612c4259972b264d2e5e106820530192ae6aad85d895630c1c5274933960223a40148932953b2d3c8e1493396724684440881515e210149219343161d23a65788b01126623a42bc8b37167228e697a8b24926723a459b88f58a422722474cb012e722c9430b8b2d149e15e459c856f161e15ec2bb88e90ab624b449884c3081623d432c89c900f6145c26b8819108e1fe4a6a844315161274ac248f588161bbc9fa8aa109ad23c642194f915e123b61c38a1a91d323a432a8a8b11da2cdc1c488f1143523ce28a92f491e32c944e48521004d23b639197390a461acc2df48e98caa47ac32a8a8b04160e2450d48d38caa47aa466c5791671020604090e091972a2c1c481ed143523066e784b90b6d22b64568bc10cce2f12456c65d0cbe2efa447cbc31792196c5e3488d9efe3bdc0b18d4c8ebb123c3ae423f84da086c1528045047d222e3818506910b4e6422980e710eb1614ae54871847a2c9a431d127223e0b22402c6e50df23eb437147f18cba46cca8047ef8c9a191c176869a8fd74f6c35147d58cbe01ca3e5c09123c11f0e2da920c8aa315446d48daa8f7b043410a47b38db65eb43d8c26905de0dea11bc291046d1ebe1d18685232501fe1b2832f073a01fa3d5c5570b7d1ea61af836105de117a3cbcf5d1dae058c68e4793a58221023c8c5c302f51e1611c961a8f070e8c2c9c5932c791e062c1963c8ef72114b74476fa8761a8a3a3c5c10d8a52f43244743848a092432a92568e674b0c97846b78816101c5bb46ab838a07ea347d59b08ad19fe35587248cdf05ac96c449f8a36127c2b091708c275caca34939c8c0b17d4bcf45f98dfa15f434787388b270f541e9945d0e7515d66ad84631ab115a66d78efe8acf0174acd84168aa302746d48ecd054a3b7214dc09d053637ca2a2c0d12c2114b6152829b1f6513fe50c8aff026a271a27ec65d16d513c633a8dd689b3041ca7b44bb8dfa1cf2226c48908ad0ffe23f85950acd0fae23f942687c306ec02a81b8873305d42ad85290aa227021cbc40d2b69049609295ae870704840c5436b8242075c0c5435b8cea4d2a1acc55d27e50d562ae94790a590cee2528cb0861b128cb6f951285d315d4ae542d78c2e5cca141c28305ae33d41378f5a85af09cc1368cf285073d2c67882711e9109d60f491b484b3194c14682c684af129c35142559616291c5418dd11619094e33a873a849b54b49fd839d024e51fc1b142318e1a0c1c13a422f8ce65d7a116c65506361b0a110c679260505ee20685d882a31b1c26c414f80f6352a0a6c8ad2229052e01980230275052609a8a1482372c0c09a8a1c81bf2be409a8a1281b72ae455884a7153903362fd93de818f58645cb40c58136124ca2d400f801e381c6f382971bf9030e7778e9502be351205fc6d90dc20d7a05ed6090c9102e618d83d28103391421b8d6880ff1b9437d8fa32346589c1af83d3067658ca03bc655097101ce2e1978c80e3044489b40639de23b0a01cd7ad1241009632997ff05861964a7040178ca60a34326401585e6517a009c13f1c69004607c8230801f003c821829f1f85003e152829b1f6d00360f0970c800f03ec995400589d21a6c24a864c8007003419c800f1b1e001c6c38003002e00148df8d8d3102636a002c077000a000c0088016801b01dc0028003002e0034008cd9302260b4c186400d801e363c00180071b0e005c0088d97001a3644c408d8d044a02e2006c0111b2e003c6c7800d000e361c03b8c9d000a362c0b1801701d208b41bb8d8924da00e401f8d8d055a090a008c0170222367c0078d8f001a001c6c38077193a00146c581630006031c06180e905be472c6d3807d0eaa48bc756400f9b2a001c6c38077193a00146c58163002e03a40078d8d007e000c16d8d97059e364c1e582d51b2200341b3833924da6252007c00305b6365c1678d9307960b546c882dd1b4e0ab419186af1b4900360018077193a00346c782cf05ba0b6c16a826f1b26369c6cb8d911b4a36346ca83cb0d5e0ab4191400d8006005c0658077193a00540388d9705a263746c98d9f0706004a002c017021a364c00298b11b35001600182d11b2e0b346c882d31b4e0b3c6c798a12219000e00b8003001a001403f942c801b02046c98077193a09c40068d8e800b000c03b8081002e044c0078d9d1b1600946cd80071b0e32740318d8f000a1d543bd91e327be1784c628874801f001c6c38077090211fc00840059b16018c6c780071b0e01dc64e81630102005c0898d9300e6000c0128d9b01d201f400780051b32))) (q (q (ReplayFast.packedGroup 6 0x430a439c2ef04d112fe20685112fd50c3628f84bf235109e628d95cd106a20dc42188832b2653e20bfc279166e05fc58d851b061a1c44444883b2a262bc242fc74305910c361868adf02fe217c58d44a1a6d61c4213cc2791602224459a84a102fe2c6c4398b0f15e25aac202855b2486474440c86590e9e095a448c30d15be470c0bf88cb09422c6c32a979715e22c3c58084052486205441a885f2a2521ce1869683238509e618691c316722c044398b0f0aaa0614bcc8f610996156c13c8f21126521ce0bf8b1b0aba5aac57844098812168242fc1f7139120e62aa975a8ccb1f441a04409a7aa20e2186c4a111222cd40bf8b1b15e2102459b866510be47441868659161e095c435881510e6490c5804873880a2c0242fc6650ab6160c587817f2dc22c6a332caf102fe2c6c4488b35094e19942ad82790b361b1441a884329f22c92332cb3915e205fc58d830d161e1574b53430d95e2102459b86f902fe2c6c4488b35094e2a2c50d8ef30996060c22295e12b96142c580815b080a0d9442f830d101e07ac4398aa0881305fc58d8891166a129c5458a1b125624bc3888881110e2224404874f1076166c2d0855b03922a7459c88cb0aba158414a8b0f04ae1a9c779866501f211143b6885f270e1d8420480a0953b224459a817f16361bfc39c865904ad2a2e4488b3502fe2c6c4e48a8b106e12a43fb8bc716012a2e0bf8b1b139207c44488b3509521682527c67b1bad24ce3788aca9263161c997489191222c02496c55d245523c632a831b0e865a32448c4a111222cdc4e48a4f164a01ec0bf88cb0caa102ca7887f5088612741168617165a170c2ec88491036137c9218135161e5e5c50d489189422c94431d4f12a5116aea7c84072da912860bf8b1b0a3a272224fcf9b0e2a3de213cc9c9093e09e40bf8b1b167212842d59749045a196424e872b11362c0441d85130b3516ae0bf88ca894347ac13c849f164a2b7c5278b3902fe2c6c4318b3706e2147c2d595ab214e318c1c6954b09d65c7425048638caa05fc58d81f70df21c5c286807b1602102c19d881d106a04d440a8a1b24862e5a24fc27902fe2c6c59c849f165a12b459b86e50df22c945278891071a272403d851d10c623c456f81f7065e0e14545956906fa0dec6fc853928fe163c1b180d32a6613ac3bf8cfe91e305fc1b280b91195218e0bf8b1b0a3a01ec1c685c30dca2b2caa5825115be35c45458655272a0c6c0f5859d106e1edc42282772dd208e432c88632719224659c8279093e2cb459285c30e5e23c444a45ab8e122ce456f95ab071a552c383832f06f651fc1b888e2895b1c2430f449f8d3e05fc58d892b125e178430b8b370a364684444883b11221d4c16f9171093e1674a8e8f1e84f309e459244a18e062cdc59c8adf180256ac32c954b0c1613cc19786e2867707dc289859c84f32cd4527817f163612a44e4851d00f6166c41b87f70886101c57842099c6a49ac1ec417f964a272419d8b370a4605fc50d8af1080e2c0409f8411126505fe13c857902fe2cd459c82790ab612b456586f1149e0824250849d0b562b7c54e8e1d071a1cbc44a884306022a2c17b8b25091a155c4968931073e02ac57881bb080e0ddca5885de953b293c19d8b3702fe2cd413c855b1672128424e84ad159616ac56f89c900f62c9424682090aae1b94353886d10d21edc883827b233608f41c68a8b07ae1c9408880768b573d9c18393d5113112b60bf833b166e09e425085a9164a123424e8b35149e155c37291a313922b7c03d83070d4e21b43db827b047a2a2c392807715e2042c0888407082234ca250c33b166e08242ab85230b7d0e4632f945328d90826498892d04f215dc9cd82cb0af22ce41058adf02fe2cd45278307139208242d585ad12561dfc03d8b010a2e34e46bb832305ca0b8417184a1095a0a546a98d2f1a4a0e4410f87ca91db155c9f893b2919b553c1be433b84f20cec46646e78aae461219dc2790ab656ac1c692350e4e0cec56f954b11da0cbc13c855b06fa0614587814309862c0219dc17f166a09e42ad9235110e1d3cad5838d0dce155c1058e1d0d4e12742df8af10a1a0cea373cbc316490cee19d8b3484f3293c5928a9d0dce2ce413c850d17da2cdc8d088870ff22724578850d080e01ec2214bed8a4609e25e3ca4f00f6110c2058b2484f3272454e827915be2ac450d8b01027e04d428b8eb5149e2f1c2088b250216102cb4e4bc7949e27243bf807b198d2f0e3748a1b13922c0428c8135234246b444086c915e2210c0bd4bbf826a46b2558c557304d09e60bf8b350dce2ce413c8b370dd21c34443874f153a1a9c0bf8ab1166909e65df83bf13922a740bf8b350dee293c592830700f61a9c435886d2386210c3db855704f216dc6e78af10972093ca7c848f091646ba5dfca9d0dce2ce40bf8b35165a1bbc32f8bbf166e1faca83954a977f05fc59a86ef0e1a221c3a7960a95435e741ec4a398a2a480a469c5c32dd11b9e3738a3911a62a760bf8b35094a2bc2469c8d32bde2b2a469c17f166a1b9c28692650cb230f487f46e791a616dc24e817f0dce24c449688d31b9e16e42db92650edf123c00a46e7966a450c39e873f166e1b9c32c876e926704d428b8ea491d34c9c00a926491a7155c50d83870ed22b7a0bfc92d11d22bc4469817f1266) (ReplayFast.packedGroup 6 0x1e0e1d196590f0526664cc8ecf9af65d648714ecd8dbe1b6c37086112d8e61524ccc99930ba35b2765d47f11c539067dc87151f8118b631686a29bab1c046ea4ddb877651a2309c6132e564d2a6eac1ed1b8f0ecc1294dc1950a36d62888a8095772aec7204daf9b5e064c0c88e589b5f000c0c78dd49b431c7c35d4d93812e494267acafd16db10145764abb9b8e06640c78db493631c842db48db820e0f6246bca810a1e2a1214bc2971bb51f4e86c90e7085243c23e8c08d012637022a0c54109260fd23b7cabb05fa2db2379c6290eb918d622386348cff1b8c310c4d309a200da2b4cdaf0ad236c42338f0e8a8f0744c2c45379b26141222ac5230b6d0d0639e85b90ede16da196c3b32bea5b4439d4151902a0542054c8db1e16235c14680a9065a1b7c36b85cd277632b41a0926f263e19d429b87392cd23dac9408d6509550cb60548f0b051a4e4c5cb86850fa502a67858a0d051a30142a38a0b071e1bc431093930cb21cb444b87d1015232b41968455045e28648b789fa88ab3c2c1468621272626c4329926f0de60012054ca0d1e1618849c989b1180a151c50586f1071e196439688970fa218fc00b828d11b6235c1de80e706f60dfc19686d5066e0cd40c58455308e14fc4fd80a91d7a45bc33f95550de649ba4d8c6890cf21f4e1a0926e8c43151c785828d0ca61b7c2e6837b195a0d041de926f05e60c543258ebd19ea1afa2a3cf0b051a194c46d88d7065e57141bd83af0c4212ac12c810301ce18fc2e985cd068249bc11085470c9518fe00b849527251886785828d065e0dec1c68c050c7e4e4c76586590c4118fe785828d2b8a194c46d88d70baa17341a0926f0c7e192c33b92811d7a1e1602b82488c7f1734785828d065e0dec1d793bb2b8a194c31f853725be14fca634537943254fc1a0926f1e160a3432988db11ae192c9c98a170dbe1b5c2e9837b195a14dc50595f5075e1e142a3c28d0ca612ac9408453308a007c2a345378672586c11c84ab25020c54249932f07790d0650c8f0b051a194c46d88d70d3e0d0436f93bb06f632b450b85372a7e1f4c32c865f0c9630141da961b047212ac12c810301ce114cc22801f03151f4ea9f8f0b0dd65d4cb0d82f7136114de5068f0b051a1a7c50c83410dbe0dec1c685d30da217044fd83070a6e1a944368869108a441cb749463141657d460245379e160a3432986590cbe192c602966923a21c9429b84568683283478580172726125432c8a19051a194c93788db11ae285c1a086a510d621b4421888327da08e425582592db244b408195f501ce282c1db8cad2be20dfca9f81871d9d0d06785801711ae0bdc75e84ab00ae08e4b0d953f1d9a0d0422a96528de72834785975f0d0a301432c86f3065e282cacf88990e9e28346d086a48de73c2cbaf8685180a19642e6828d06f63b341c68621a21654fa1a0cf0b1d9a1b6c19686e1070e3b2c50593930cb2005c1468ecf06fe0e347b182f30c425f645cb8a1924de1bcc4fd8251060e0d04352874f0fa53bc69c98da5002d18863108edda256142a767c38714260cdc36d86e1088a05d41ba8f6b2a9e450c602959f112a208428293ad0a462852766cecb0dca4e4c00b828d0ca64eec1bd8cad05e61c941de853f0dea44143714ecb8dca005c1468f210df60cbcae29411220a4eea2a3c54701c6115a764c4b30d7d0a0610f82d505013b0e32985d50516192275ec28d25650e6ec6185fb006a0e6c06882649d3f026474f462d88c218b2758c3a306f53ab687f91092b3d36766ce913c9cbb08f45484e458996141208dc11b139538dec2b80029c3b07940ec83d523b922b639d945d0e7900f601e80f302d201f2447c8ad111d381e20695b102f5381636d86df0c1937f62e194f89b9f1c042b9873c8e5f1bbc2ae872e9b5336a46d5c51d0a2e2bea6d4c9c30a1e26fa6d3c4a70d4d11d6288919481e303c423a4da5892a115a660c4390856330265eccbd02ce38da6d1c165195d06560ca8b069b430c1c4fd4d9f948a2c0cbd38afe9b3b592caba4d938b7207646c94d9ba2560fd42834d99817e0bbc4654d9781ae58c438391e530f13656075949a81bf037c4e0447588c611d48f64d939b9e083c2dc4a1f939a287c09a8b049b23197c12b4d8fa20e518a6c6ce5d2ea23b2a4ecc6df0f5127564ea8b6f0a3a27624eac50f0a2e276a4d5c9f113aa07cc4d54d8b8cea60fa6c4c58b285d361eb2c91809437070c50d476f821e1dba499c1d512650936199824c9acf0244beb4d5783ba4ca267ac1052ed933ce32892728c6700c43194adf95be46d20e6c1cd21bd1d76230989c89b304443ae406d80da1362658c2af2cb932ae2d2911e993b185ca9a4c3da95252fa600c31b2f412fb624493e0978f1254bb24bc3831e5dba5cbc6512ec12ce632a968c86d7068c1b54b378dfe602a59ac6512fa12cb604697b2964b04149b84b1b876a5cba587c11725dd2c062498e0495e30b749024633803e18ca56fd57328992b2e0b0967e8b131624b0f4331866257e2550c62500512a7624587c2951709141248227296d248624893df09c618248a28920943703b4c2741cb83965f1a4e4c3e9082924ce16f92609257059485948cb8db232aa448c1d50e5252d2040c0811c8a10cc217842b1ab502060408891087210d46b34891a18210ec6ab40818102)) (q (ReplayFast.packedGroup 6 0x269c0fb8a2ea2ef0e1c8bb8a14a85f2cac5638b2713362b6aa16d44f02fd42968469099085242928c1d4470d8e460aa15d0bb1aaa10b485a5429a19e41a435090daa84f102cc1549eb8a2a14844f553f38066108c9f951b3876e0ed48d9458ba696162c8ff52b987464ae2756c39f2465266e32e8eac932f266c9c48996a84b07641ea541b8af24c9c1e685bca83329242888a4489770e8c25d4dc19b820e2450885111429505656285111581504eb9a83d6a82304149bc540f83e216825ddc65d1775503624786988faf0f143eb4f19871e28fa766c05b036d37368d882ad19591536014854c9b931b547664db79b9a36dc6e48f18a8130edca34462b8e6e18aaa03c4c3294950164fd838914694fd601993f3899a246a9f8c20107ae07a40f285089123121c448528186364a029bcd37905854f8608082c4a7b70db43c153d586da4eca9dac1050a754ea6374872c970710145c1539d841607b29cdd2032e514d0e02b805b037d0ee61dc86832a5d4bc69a195e125e14e6607080cf064909861308698a3f70dc48fd523d83d2163a05ed47f01790a4e14982e1247907ce51381ef03e627ba9bfd23f00514de629d82c4a37b0e341e595fd23794ace171834e87771c041dd92b2a2b7194433a915a816f02dc0895377891a1aea43ac4cb10e94dd636e8548a6e3033c069858ea6d70cbc1ce81ed02994da60828ef8a6cb0cbc1ce814daa5a4fecaa7814ca657194433986baa6530ebc1d880e6a6431c7c361531fa3521aea984ceef02c635123c2c2c30f0a0b12983c6dd09e6182a981c32f06bd4c06ba391dc8c031b74300850aa5fb1c8c2df51738dd215748b952f5a9fa126c6eb43418af20d02978c56f2c2923364668362889f15c42a48e19089e114cafb52ef8936499a7c6c3a701cd3c361c687469aa7082c2ab86e91f1a16fc1c6849d1aa648ca5dfd75f0d0e1a241cf8f0d01cd140e28c8bbe828b15540a284cb0a063bca96dc5550289140e2928f5f0a12140c21193dea5b31964c0048ed841652a44768ab09f1b3e34ad552d78d0e1a2407352cf858a451c3c252cb865e078c1be52c3a6724512960c3a30e0253f46eb97f527f54af633a86baa5771bfc2c1873ca573394439d484d908221345b552b785ee12aa7a9c72305910d061a08738841f034c071820e9da705f4901432d8e020cb2760c58b01cd33c67698cf11ea6059c7604cf19da633c2456c3cf115932a695b897192e2118c2308e0892e342142338e0a8aeb15d44b8846108ce32a295bce0d213a11948434ee19dc23b441398cd6a56715fc39e52ab86da4842954c3b323254a960f2850aa52b0b0c163928d82060ca2943d1b726b918ae2bf862b2e52479a872c3a32cb2475c100939521c918ae18f862aa507308c380952d29fa09342bf818aa5030e8cb2c96230c272cdc309462ba2f6479c3154c238ae6308a05ac10301693a7e0f68f0a8037006c74f4d938036364a93fc01b2e5919fe00d867e8f07006c3c1434180360d02456c01b1159365e00d8d9691d3006c474488580362212476c01b11d9164e00d85928e67006c39940c580360312092c01b024949ee00d95188b9f006c2e742d780360b5a8bec01b22f9088600d82208c27006c30951f7803647da00ac01b002949ce00d987aa4db006cc24526780364aaa930c01b2c75494e00d92b6a4a3006ca09523180366022917c01b2f6948a600d97faa443006cbe952138036600a904c01b2ce9481600d94cea407006cb9e51ff80365caa8fec01b2e6147d600d91f4a3cf006c9ce51e580365e128f1c01b2e11478600d96e2873f006c1cf51d9803658c28ebc01b28f5445e00d9116a3ab006cb2951d38036596a8e5c01b2d2d471e00d94f6a383006c94151bf803650628d9c01b28853fc600d8ff0a363006c94051af80364dd28a8c01b22a146b600d9306a353006c98451a780364a528bdc01b22f5450600d914081cf006c0734037803600da881c01b220542ce33a828d21661ce28cfc5570d264f8c0134aad8ae62ab286ec01b0dea15e429190dca3370614b025185a2124e4a313c01b0e021cf41dd8626a30310349e5883510d63a1cb618256a1eb103425f86c50d8e43d42ec5171ac5a4ea289bc519226d42ce98f90b3172d456e822915b0d7545be30f9044a2c7111ca73515f8036194433a86bb208a4c74a3e864726121b5c129515b80361c04a9793090e71455609491cca27b1034223883d2d86539a89bd62d2a5143761a09264a19b1bf49294f41a1ba43342948f40a23f0a34a6080168d535764354511b8dc21aa2886c6e32213006c96150e78aa616e2870c6852ebd437eb16886aa1830ed4346873aa167174cbca50458ca25d8a611d63d0d9e1b641d184bb0e7e573cb26855318461522821c6ff028a3d7ca7d4ec5ad46095a310c01b1d8a4e9c14486209f6f1a14a854fb383ae068c1074f9186925eb25bcc25f16f115d62ba8ca49f1b156c5584f818ab6591273accf71a92165c6a243fd84a20ff2731c16302ba2f3265cce75197209bc7314d5385ee5eea670cce1067a354a7bfc42d1f213dae2a993e299a75bec7464cd199a609b46684e3382da059c7194cd5850633540b781651da609b46694f5b9eae340c1378f649e97149c22b48a5914a0f2278fcfc91f3a178c7e94f0f84e6349277fc653276a4eea77bd625150d) (ReplayFast.packedGroup 6 0x490a5d2c51922e12a9eb858fc494d72e945cf8a6b1ba22a9a7bfc0ab2b0d035606a80990196035c06c951122623dfaa7bce570d5a0202a7acec901cd538e2f695749eff0254a714b598e022d647bf8362a9031abca4054e3801e3374bbc47d38822187c3e952158e020d8c275873c8503485414054e1836e0ddc39d54cfa7be54e432554c7a20a553c2824a3b891e123439f42b1856248ca4f0c9e11aa928065008a63013e28ea690c89d1a4209b469a54818d5a044c8f34a6d94ce490c536484d909a52b2859c28d298e42ca99ed147267950be346868b01cd3b1632a942e94cb1944a40469187561a4252eca6f14ba45c453249779d8a25da87cc40b2dad392626595c29b7b36f472480029c7738ec87c45c9881a1722a63c6d7172d530e324864b0ba6115a7bfc4cf09ea473439e4125806e049408f85049cc3057466d47539c6e39822b0d7a30ac21d4a744ce89086e3dfa9f2cf5f27ca07941be54c18cb253d2174c2e901cd15d61bd8cad077915a665a857502be15a277dc1631df552fe2e2978ea3ff101c7824d8d9b1a47fc66554bd9aaa3e0c0b48e9c8c6f175488486370132401a968ccf7297a3dca5d6c1db2f552e9e07295bc97472eb45d18ba687f31b6436b83f8a2930344069869a8c6f13a488486410c6e035c8a450c5a45a1422332c6f10e5a199444b4bad975a4b445d547d38fa652fc869842f218952fe21a842b21c52e76c2182c2970b60d45ce840508162e12a5ec42d1ee92236394888c93a707cc4e9506b8dfe1a2c83552a58db61b840f492a4872f130c1cb51498ba6401c8a4869a9777196c5dd535188a64d42a5ad3390a0d522e311948a97072e0c5cd4b95972a10145be4b6f880e102c5b7548b8a4a59e4853502da91640b2a58c1e30a1143c62df85bd0af65c7a64fc57b0aee45ea55dcabb193d40ce1379032a09f17b47bd4eb384e241b2750c5291ae938fe7cd84311f2936366c6816902c638fa1f1c3e3251e26da72bd04f2e45391e21c8c9e935309444d44aa59b7e327c2168dbd00062a940c88e469cab55c4751842d1d5535feab18cc4996b3accc398ea0954b39542168e5694e732d41368cb6936f35fc4db8439086a35ea4dbcd610876434a4dac9b5154a145c4db4a6194e6128c2548a6094e729cc86cc4a514b93c167c78d6102c63c126bfd0d921e210dc6bf541383660f5a8ffd75119c500e633980391b7536de8ff94128c9f193c32b4abb957609bc6db49e199c60cf469349db93c227c425289daa47748ec68e54a585ca0c924f0c4a309522782a4dd01702ce3b5aa4ccd210856347aa45d48b1a4610e4812548b887610d468f54178ca21aecb8a8646a47740442189014800b001432450078c92192c04d91089e1f48eca0b83d691c33c3c4708d1504e23f02787d0071e1e3ea2a3ecd151fee10c47f64edbab4a09bc21b8fe099a73b6c1388cd29db739fc0af8edaa8f710440405129a25249daa3cc411217140be2169030a05b34948138437206540168028d23085e3482802c433087640b23e6d4791a490c46692902f086240ca03ec3110f9a01f2801d003085a4012a3cd027085a40baa3bc2ad2d3151c6a7194aca8cf03cc0ff4d599a56358c3148d58a09f413cad15465891a16e2672c65d19c942e6a6190b92abd517e25a8080a8b704d4a2d545d80f65bd2a2dc40b2b62540a5c6c4a3171942e685c84291a7d514e1738696833b067423853afa2ae551a3c6c5a10f1a05ca7c0d6ef1f024ebaa27c5c31c0d33fe681948b19fd513624f8f968c4f15e43135447ac3a1c32a22c2732389137642188150bb21b2426e54438aaa0614bcc54418a2a45c2a1dc099012a0b1aa1cd1b71a3950de2e586672dd150be98691b12fe2039a9bed38904064df416c969a864f032c06b8326a5971974a694521870e2852230c461305a1484230c46102fd27b6b338abc88c3118438889ed11013dde98389ba933707bc4e848fb870a26ca230c99b11f63ddc52583070dda1c2c443874f1eee1a9432c899b25961184932942e9eef266c2308b2693371bb438588fb25961184443874f286e3ddc183899b0d4a19643769265160e45c457b4f779eee2c0aa1bc6ed2bfd4b2e230870906de188c29290a6a3571dfc8db80852de13dde8b88af29c1700848b04c5b870e27ea211c4230c3d11869659223259623ecb0189c515fa1c241b78461162e2bf45768411080a619c34944618caa1bb43858889107607dc19d85a10ab63d840148b0b15da46ac233846118b63ddc1f68e0aa60f0e1c4d152cb8dda1c2c44088430b8d23ee47d8ada9d8301eca2248fb8dda23ea519ca41047a29f2514c58d1d8115162a291ae93db210c5638e01157d274651481f71465269e4d389ed13a22d7a2fecd890bf943d61d892ca8c031b5c3004db38e064c1a1a0c6ff068118866d9862096f3144487a43918dde0e42015c479005517462e88b78a78f15549e34d898dfe3622517c0d3145d355e0878d568c6700cc31947d1811e1f42936c1b1027d24861f78920a38b01948e251e5acb247921ccc445073148c604a926c9637038458d41cf839e5e428e5cc3d23952216265888485370bdc14d43ff83920ffa003c1c9000d00ae0e4802aa413194cc22401981260062037d65900dd28be06c9230944b596490445c79c02511c57344018802171c2ec49a7944a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13740bf9501295a39842b0ca6d148624445738aeb15e608ec2888561121a13f4b5985630612231a536d83b14da5a2457d4e618636300459c97ad11d659e4b7a852511c1137626e8a9fa46a221c3a786e909560a3417b8a9f09560bdc1469235110e1d3c3748a6d2ea600946d3865f163129b658e8b79160518b632e862c8e171c2c91a888110ae210c53693fb304a09f40bf84fd1cc129b638592351102210c536817f2ae63986579983b160529b63859235110e1d3c37484ab051a54c417b8a6d153f2bcc01297530cbe2bba536c4ab05ee0a3491a88870e9e1ba4384836d14d60094ba9861b0cbe39748464a6b96062e944e5470b98020c6c32a9235110e1c2c255817f2e96196476486bf09620e74a9682851b264e52385cb3911d6300418d92351102210c38497ad09ba05fca80955d2de9137618d84aa828b031c0a28aed246a221c3fc8afd09ba2c5cadf8a4b138a101476044dd89ba2bb457e9235110e1d3c44088151012082c3858b272da605fc3298ba90da21014ac347998c46318a385c20b15da2bf4525831b16724e54ac491b7082214541a58349138a101403d82831cc2137a26ed2351102215c3cc8a1715fa1ba49fd827d051a05fc26e8b2729461b2428189c489bb54b40ba839d16724e5404e81eb2a2a06820a2caed0e162c5c0639235111220ec38495bf09ba29ac59384a71d0e45cc2ad8145161529ae563923510fe441c384831b1802351c1c683772b565c9c2ad92db1615137691a88870e9e137459396891b4e4adc0bf44dd94961c2426e470b95da031c374870b14ba2c9cab9817f0ca62c9caaf8a4a94bb082c384967a8e1748d4443874f0dd21c243858b272ae605fc255828d05ee0094ba9865f16451c2e52584dd8636300459c97ad2af5031e53680c714aa2c1c5488af7081a5354424881b09ba1034ac6917089bb14644e744bf9bfa1c2a063c0c714da29ac91a888110861ba452e84dd153e290c25f8a44953f48d4440882110861ba411e94d522261b2454f840d15d60cbcc11975715d12a7e57d952d304605d4a448af889bb297491a8881153e137272ecaef081a2bfa535d405246a22045358a2b908628aa535c6e914fe29ac5404a6d9656031c77b923511022084a96982315da2bf40ba8b0b2d0a2c5c77b9235110220545364db58cbe534a5cac881080e5cda385c51b2b9a128c2038e010aba11a4942843c818f1c2c0638a4b148629245bc8a44818f1c2c0638b2b11cf2c1c57b8b791641031e38580c7246a22044738a5d153f08f46da4a5da46a2a7c44044bf897e1034c1885de91cf239cadf8a8715da07b458b8afd2d6a2c9c59a8651088a2e54a3048e794ba2a1a385c8e714aa137691a8881108650142ab8a4b148a290cb16840d3076143426e817f1aa6601438548e79e12155c4738709165639741b69211185656847e84f0991ce2cac5488f09160e10341c48a2c9e132cac72e85df108e221c875870c9b6b210c6da85de9537342c2168fc891cf48d444088431536239ca6a8db5922e36462058ae691cf239c91a8881102a2bb4536ca6d15f92a6e91a8881153e2a6a5a6c40d0bbd2a7e540851529e12a6e47392351102205454f8a9b14db14542029243095e2c2a473d2351102210c3748a5d150e239c7848f0314d755148b84a5da46a22044218ef7145753541c48f03081a283a473c7bf11ce177a385d3e314a1027e510809f15ed031ead28b4d0e16512cadf80c714565062063d3ed018d28aec18823d1b691c2ead28a2b169a1c2c44088870e9e29ac52e8a5503da29b45288a4d1b22290a536c651172a29b26a3c36d07a52e560c295d72ad6156c36a93be94d7569451587091a8e07b453591bd1b8129ae5a6870b1102210c5359591165610345ca51bd8ca255ac1b6861f18c5351e6a38dc508221c241b695b29a8f56943848d471b830db4a454d47ab4a28ac3848d471b8219440f64d47840e1dfc1b685251a8d370638483d707b2187c8de4a2b9b822d3438588811086568c77b8f03081a3c243df93ed14552e5672e93ed17152dbe5b78b94ab4b1044384836d2b4a48446e292110e1256ce30f908d2dea49ac6f855a58e1210441b695a4ab2730dc622826f17d129b640a96f52b2629b2ad8c031031556be17983d6ab4f114c01455a5827e187c7e88e99211a5454c3b823d2de9568e38588812b463bdaac9c8432b25568e421958b0bbe1efc1c48a88ab232d34385888110862054ac89593ab164f2c57f55919616490c57e4dc78e02371aa32d4650b7d561ea6996cd0cb25d72765c70107663b2cafa4d2189be490c06f489d913a348468849d98dba2762ac2d2f50e0254b40be922f0f054d46ac2817e94e316ec27085be94bf160ca7e488594e2129c52f487590ea4bb42aa9351110a480c14382c2ab0b2c0cb698b06ab032bec57584052e0136de2588db6aaf723acaae557580526132ab9c7090cba55c61b69744aabf1294aaf556382120b22aafc7092f760bdc16482c3236e5eb43118cdcaabb0db49f7505d87460d6a6a3cfcd1a8e09cc82e555b841a088246dc8db0efd552e1d183d722ae5fdc8d75537aa6e2852aa2d53b0a323c0aaa0cf09141d54ee4d98389134554de1c48a848f031bfc3c055358afe039aa98d20900b20962a8ec1e301cd539607194e4aa3351fcb4f5511ac8e0f2c1bd54fb8a2a) (q (ReplayFast.packedGroup 6 0x3a02728d6f7136518ae333862b2802213219fd3ed0cbe486419f884110860b6c883886b28da1a8c35285632f052f06b3c852517812e06b3c8525170a10445c084b5219d373e19997209aff39546bf40bf82b2077405f93c297832e145e047938f26562a6e0c40b176d36de20889988ba7174c6ce4bb7895246425c6c4072dfd2e065c08b8d176d363e19783b32721354ea1a817e995b401c3268495002931fe1449680974b582452d86be972b0e744714aef81da4bea55fc18107012a7e292967918bd103e1d18ed9081e58f4977873a89bb137475e4a6d8e12459a0a6c14d18fd29ae1b68c6285d300d49a242b985720ba43848dc085731c2428180c713c6082c2ab836d2e1e0ae49084a5d84720e343a385da922324448f14a2b9ebe056c19b837c90274b4cb874679a4aa204c0dc42e98a060ba494089e285d30ba406382390cf2239c91a8a199102210c4f4d4ad02fd19e638489e306364aac28142e98a06278c32a831b0e12031c17488c70cf2187c77c46798caa0a3455742e99aca52ec18d855704161a4c9a186d30da209244788cf3006a3b0c14580ab0cf21ccc174845693c7091406349dda176178c810491185222892486c4452c41224620594fa8ed30814aad462ba7da363c42045038c562afc3768a0f03c208e488986c915ce140c4de462b8c560efc23080a9877e0e1c054462b8ed21184315889103c208e4572961b25ce438456e47698c56078411c8769080e177c42388870e1a1c4437694148ed3078411c961b0ed2444c38685c5110205fc42185df081a397458390e11e051da63b490ea918f19ccbaf8244912318ac5108a0d14161bb40f08239285a078411c961b0afa2862315c1e104722e5491a4237866a08da26dc251164507860f0921b09b515c60118ef089b7031c0f08ada875719d493241e1818e4be406383ab070e02a48e181e11c021484423851b09b50eae06381e115b22de490741e1818e3c2c31581e11c2e470c60286e91d4e103490741e1865e096490493bb272212ac1d5801f03c2062cb8f863f0ae2114c9ba47d38b9a4982315c0c725f2031c2308f0b0ca612ac14682f7241e103409c95552fe65ffc1178c050cb2583c93745938a2a27a22bfc9dd080a278a2bec3a3219908de2ea82368a33032c9cd43bb85be22420f9c3bf03e50eb6960952c81bf063406f43ab820648c20a6c42d18e9031e0638519075a05341d583bb06321c24ac243bb9bae1a1479343ab818e14646eb83ad05ce4bd41d5814d28a60eec329857d245208048d78099058d15f618c8dd705ce53f4a4f8a288777031c28c83ad0756375c38482e707521c04192948302220eec2c944bfa5660d8a1ddc3a929fa1c041979519242a0d8c27d87d2875b031c28c83a9029a53f46eb83d72c46080400dc01b2be9035600e80d48757031c0a683ab25ea375c27890e529f90eae063814d0e120eec32a831b29724bb46a383ad0756479c93997490dfa187a1ddc3bb029a07b482e80c68777031c0a694a9097e0ea46eb92f50776475a25fc0c7029a52a41058709097e18ac2bf857d075a17e4486462ba95219ec31588c68afb52a42bf83ad0416231c2be890d86da445a463d4a9041638642598db68b8f457c82286750ca20c5c18f86bb23ee0eb439d92b10db661b48b2414d818e05342e38519118e233697a94fd1bae1c041d49825261e4fec197952d21ea0a1479e92032a963944164871f0182297c46648c7818e1464a7e8dd725ea0ea40a683bb261e4fec9cd801a90eb15e47db470b851a3c74ae745c7818e05346008b3907460a149ca97f7235e1a0451d938c829b3bdc0a685c70e1626b4521913714891c2e51595452a51053606385190752373c6eb92830d0a053228cc0c70e1214622e3ca8514fe2de4540457f8e7e15f42bf917b1a8d146637f93da829b0ea4197814d250512fe33a931d07464ac4b5e857d0afe45ec8b74187873e061c1bf444f8ca612ac12c92ed012a02b426e839f0c7e1b7c884818127750ba6a548557089e0ba2250c28d00490e9e1bb949c85630e7415893fa818f031c0a2cb2b15ee2c1c20689cf0a321282063c145246a221c3a783a7097e031c0bf85c715d62bcc32e946e8b8f48d444088431c01031e25f83a7018e2a7c0a244dd851a447c1bf9743092a3b4a25fc3a7018e051426e8875018e051426e94a90aae082c1d386e914862bccb69817f0ca62ea425f86d10b8e0bdcba997bb0cb2197c24e86490e162bba43ac20b246a2204421887502fe60ec9a84875a952155c10586e90ca62ea436884bf14d6354c2869171148a171c17b97532f76196432f849d0c922bfc385ce19055e40240dd81e32405171e384921124660b241a491b70c46564a25fcba90da21b5432992ed29521c2495583130ca60a349c98cad25ae00121d3c145246a220442186e9074e171c0bf43a7818e051426e83a729720c6c32a923510fe441c25f8ae715d6144443a8ae90ac35664b039172897f031c0a284dd074e48d4444883b110e1fe4440880910861ba425f8afb174a270a1d3cc0106362974919838d05d60e9cad58ec50ab612c470c44dd8e1648d4444883b110e1d3c440885710860a5426e88c702fe52b42b0817f0caa0c6c59c974b0cb21afc08284b7073a455c9ca48c7b04a13763859235111220ec443874f1102215c42182950e12) (ReplayFast.packedGroup 6 0x26c42de845386a210442294351917a521c37c8033099a14140ec835102b5114e43d808087d70f7c23283eb2742028a1d6cadd138e07dc58c43839c6e1d4a188c0212f910b6e802831081f707b4062d825048a031c062838327f60a3ca96839d0ca203ec321832f09e218f416d9825048a1a7c148807f077e093422983ad027e287c7394453985a1c9429f954f07ea44ac9e143ad8c4a0ce422983ac8c7b41046fc886722f653d2229c2df090e49c4394968e875b0b7c3128339186a1c9429f954f1daa07441ca87e10fc60eb4242912b1fdd0eb616f832f0cd617846e7918e87070b6c07d952d01c61244249845324290b6e9fd80fb0c861914c1280c5048a194434f828f05220cbc820952d073a01fc31283bf067205f416d847319e612442498489018e386412683830cda0eb47fe8ffb0c7a3d62336cf4d1fb23f5c31ec597163d0eb616f83ad10c21f741ca8933038e3d521d6c2df0cda19ac39485e11fde373c2f18faa870751cc0d38c2b0e490b6e8be8155840e039a07dc0c5065e4104a96839d105205f407d8677044245ecb1140fba7f60a4419780c5166a373c1ce88290ca254b4c11818d304a091403f8625077e0ce432386d10dae1c941b180c7035a06ac8e581a7049a11cc1eb80fb1f5e3fd47ed8de91eb201a416d809302a903ee23983bf070603ec7cf8ddd1e9a3f5403482dd01da0eb47ec81c928d61e740fe859517f503ee34f83bf05be03ec1ca8933038e3d541d6d06f30d503ee16f84730fb21f843ef87610fc619b4335872901f63e946ec8fab1e92262c83784631f4d03ee16f847300d2178c7f4809301f63d5427d8f5081f7071c3b980fb01da378c6f390291bc10e0e7338e6d1cbe000c72782df012601a40aac1c701da4d8a062c0c5304a278a062c0c5304a01fc0aa861b06d7091461b824d951e294a0aad3fb05220cbc0628dcf064a6094a96839d00fe1c1c126836302b20dacaa783830c761b8c0aa84f515624a121c1c3ad0e490dae9fd832f075a542431d8724864b1c1c5ca40c5b04a278c1ce952d304a2ad40628b810b9a1c14197807f064a553c1c1910506c61b8c38f8a1f26ce17d46014325873a54b4c1285cd0e0a0eb49fd828f065e01fc0c0836b2466082c658832502224d749ec8a71170a188c63c86e286d701fc5c09825250903165c097df075a4fec14798252a5a0e7403f863d178e1a3c192872507ae0dac0628245018e29dc9199285acee294c5478bfb95ea2c145898b5b16512a3ebe68a8e8d1f2e041d680d3019e4feca96839d0d1e062c01984568d1f034cb11820719621a3c0df4a77848a287c5fb8bfb2e0629da5c0d8231053609441443adb04a0eb4c11882980fe1f4e12281e114090eb61d698250e461c845a7807f048a031c5c043ad873a54b4c128ab50e421c8c1979041075a062c882801f00661f4c12686d71052593c22b87ee90530e74a969825156a062c390832f2082441400f80330fa64fec1488dcf26e601fc1eb88290c364a0e66e9404956b4e649894a7794ee5f3455a52798cb2442a6d6c5231b5949862898ecaa46308e406351698ca20a3418d8c011d7a1e146b282e900ae08ac8b487330c7e5522914c2e91de1488613e93f88073173401c521ba8fa5f9c21d842f1a214856aa79105278548261b386fb06e138fe71f8d02897f1b5c36f84bf2e39027e04f8a90a06341cc6b68271206114ee080853a81830bc41a780c10bea0d146e451d7859e09b4aed430b81f20a9495681ef061508fe10d823f04da606a027c1bf037604840274b63b06207dc5b0ca3315b5289e283850909964dc20f9ca2703e607c45b049d18efe4584067801f02b5266e4e881f113362d8a01cc617007146f615c8460a333350c674cd490a5233a2873c6730c3d3db627991449ed354e499986ba9caf26dc9998e5689bb0e8c26e870a9dcb4eec36f80169dc7101ca6994d70bbd38f60c2956b0daa0e02718c40d0fe136b62b790e689f313e42799146857f584c15f9126855b0ab41224da3827e394a650c123284500666508018999f076c0ee91428d3754cc8a492eb0d3532ce0b6958302ce38c2194c0e106512b2e71e8dad19662b2c0b58cce996736b46d18cb29dbf3b7c77284351dc53b7e0b28f6d086a3da2194c0cf0651335666a88e085770aec1914e839d0634bc0af8edea32b039493c517f81ae032c98a930d06513a6e3589220935354cc90649a59352269266cc655236e1dfc18e82c8997b3a6c65e816d02c23362769c1bf1da606f23dec7bd01c245fa8c8d52108ad45fe0868328a2e746dcab1877ea2e31dfc0859772a2df034498b516785ca464a88bc42f1a6d43ae439979f232533f672c8cfd02be3b1a872c06500d63502866c4d924412a6e54d8fc6a177123c34d4333866645fa810d01109064062804c11b032a197c27f4e4b8d8e5dfa6dfcdbd1b7e10a46e1cdaf1e4a36bc6e18e4a9e4f36f445c842b1b7d3c268d782c89b9f51fcb2f837a9b2f055c6e78d9704c93c0e9f093789db315748cc91949d973b2c9e74ed383ae1ef2765d1972329373e3838dce9d93017c01b4ba595b607dc4e24225844a2e92761c4111fc93b0632882210d752e4e5c98eca921b15540c28381121a4ad2743c4c306a93a06b1688352a3d398618382fd15193976546823d14a13956523823d150538de0018e37054a))) (q (ReplayFast.packedGroup 6 0x2843af87670e960c3c1df921f1aae0704c3490188b330a5415285988ebb48747ae47518eba085c7ae8751036613e480a8c39096a4b8c80d475d842e3d743a881af1cee13e480a85b5202e05b4a1c475189f2405410b8f5d000e46dc68e875d042216d480b949b02da1d4473b475da36e347410b8f5d03b23b5c0af92011ced1d4602a915c8e9b0ddc47144f98b2a403c00380891a3a13e421d901689f3001c2ca900f0112127427c8ed709de48ea27cc0070b2a403c0448d1d02be13e2335c11f27b116661228f9c8b2b001c21b877f1a3913b60039130842f085c1ed8d1c88cf46dc6f543db800e1dfa11ac4ef29bd085e03a81eb0b2906461148248827b10dc68e40a589f63b5a015c4ed09c64b0a003c13d202a034c61c8007202e10ec21a842f1a3a403c808901b021203fc08383e7025e40046f58f5d203a1a842cc82d30322406405281c9228a00ac27b80671dad064609e9015000e405c21d8d1d021240042179011203610d4807812f203a0b4c23d81071eba166407f8deb011a1a8407480cf09f63b5c0338165038a1d3440992dd08c639dc0c89012814b04f480a8007202e10d4807843b1a3a014c217901107ce19aa003c007203500ae09e901508f20234074874d2bbe118c293912b2025001e3f0813d202a034c11a812f0be6403c27784e70fb24f7c76b9019021203fc083901312e21d4403390011bd63d74052875f0fd2085c003875d00560b343128727253e3ffa11ac7e1027a405407480d3187240744009019046a403c89083e70bc2413c2778ed700ce074c1ed84672002040c0868deb1eba1e5c2cb88131cee017433548138332477c451466b81964752233c0cb08ce37ac02c91d488cf04f480a901d0d420b4c80c806708f603a4069808d2a4a0eec416900d0cd618941b9845929b50f6e09e901508f603a408480ff200237ac169808d24160f6a11ac801203204f480a847b01d210dc68e810901fe041c8008deb1eba1a8423380a50b2e08d2400c4e70fc304f43b4d01524761d5e8088429089754f480743db80a6029423189c92025029605292271f3904f6085813d060b1044a6f413d827a40740889001021634740828deb0ed21d5c6ca93fd0d5a1f24b38810f1eba0c140438f9d01a6034461c87e1025e17cc45e9019201e13bc27693df0d2e0f6c1f98ed720261894232847f1942112c73b8cfb10011d5e09e901d0216043c7ae81051bd6044480080d301a21d543f487571cee204c80c882910c2403c80d86ad0be622f49ef869707b6404c312846508fe112a430c3e7083520a62b394de902734743e490170b52406c35684b48fc31f2427390168f9310e4219900f203604bc80843058392071418290191dae405c21984fb202106460c681911e52048446447578eae1d841538f848ed3042c68e810f1eba16560b790170f2e05a473b81f989de047c9ec94de827b042c09e94df0b2a405c0fc830b89ce40620fcc595202e04f4088900105a6042c68e8065020a37ac01d808d021e3d74074848703921db43b587610f3a537c3b491c5061639dc0cc8f8505fa07e2185c10f1eba07240828deb011a042c68e848701d2044480082d30b2a405c09e900f00ca537c3b4830b019630e402d84ef1dae138c27688a7228e045401b83ef20264d7c14a91ba8ed3042c08784ef0f2d165609e900f021609ae21c8d1c827b042c68e826b202204f4219901689f3159c73b430b811a3474032876b0f921db43b0803b20024fbc7ce830b238904f60878f5d027a0c160e481c5203213ac76b413d84d64044242811120020b4c0858d1d00ca04146f5803b011a043c7ae80e9019e426c3b687590ec204f48e2803d0f2e1da473b815727b104f60858d1d020a37ac01d810f1eba044407493ef00be10548dd829501423e1473b818d027909ae088900105a6042c68e81051bd600ec046810f1eba03a406980cb18720f9c8a9826b09ce13bc27190191dae1e5c24381c9238a229c9f78115228e3b22135c0d307ce454c088900105a6042c68e81051bd600ec046810f1eba30e480b816f0b2a13ec76b84f90902404c88c826b0a4e3ca4182841b1ced13e60e283e701d2032c8e288a727de045427c8ec88b2b042c68e810f1eba405c0b7811120020b4c03281051bd6023407480cf2032165424381c925ba577c0c681910a4e531c79447d99a3a405491d84372242403a3b4cf5d1a3a1e5c0b491db1ced1d4e60187248e3b061477f468f8e2a41c233bc24506463f0a336c99b135507ce0f989d28c8b2ffc580864a8c871b7c1ad8373172d18f614282c48b27194c1469743223e3c748ba8495229244b49bc453f8416155c59c934311e1114e07992dc8827204c12243e3a2921dfa1a8c3510b7a0f8cb9c871304850d462de89b106a25ce21f1c5bd13621bec22987168487140428484cf2515005620885bd0b6e155c29f81e1253a1c2400a820d0b26104a00ac5bd0b6e1c8c2ab853f03c24a741f189b729ee22f401a80230c7a17cc24c86af0e1223a400a824307a6483a31ec9b729ee17cc24c81e10e12145431e88e9269a090e35782431e064a7c3b483708c7b0834209c37126990f8e00e802f07c6104c45e94f68a7f16dc2ab853f170a1044a9f85b70aae16f4106813f143e1dfc7518ea5087632fa29fc5b70e4616f429f86c30e2e1c7437d929a8a7f) (q (ReplayFast.packedGroup 6 0x122c073916f202e1044807804d2026028c73b800900863ca421c8d1d014a0224293954f03d64a1a044d017009a404c0048411201e11fc21c8d1d07be001c61c83ff105610ac3ff84492022119424592e5097204dc6f540438232063c294866f0ef22f0a01ec411007a3b5c02182350112347205dc439202d010e01e8ed702f2001c16882cd05a640347ff901d01324b2201ec0a31cee228c01e8d1d0086119a01ed14f0eb647c43d080bb0596028c73b8411001207240e0800700ea00f4a6f901b0916012425e859103fe0efc17c8ff32001012635c86ad03950026026901301d6002423e84812022012480e40a5814639dc80b84d5009a404c0e08ed7022e070a024d017000e1f2468e901b109e22f2004c0eb202e002480e87c91a3a064c004901d01d6405c3e48d1d03f2002480e80eb202e1f2468e9019085640448db8deb09f6010c76b4009814639dc0cc8deb01da012480682df038e03ac80b9019009a404c04980091a3a0194219920720222c3c05240098012112a0ccc009201e03ac80b943900b20faa004c0eb202e013480980a31cee070426a84391a3a066400481c388ce11942624199809a404c04980eb202e012480681c705be10e468e80a31cee46dc6f580ed08ca605c3b6404981d6405c0e1900f04d6028c73b80eb202e070c80784d52032013480981c1000e012480e895b235a37ac04b8465098a04647944049814639dc0e1900f009240640f48007033212348df8fff03d6013480982d9039e46a404b80951e5206dc3d28deb113e11948a641cf809a404c7ff8629014639dc0038c3920021dc47ce821d20c637ac25b81370971070e0cc83fb203207a40038199091a46fc7ff80eb202e01348098093014639dc0e080f308661f24808901d09f60b64aab8ed6833303ac80b9015032610ec68e419380a6119a075d01909ce03ac093c05308ce48ea075d019000e5d9a029c0a31cee066402940b181da03cca1c8dea809b049c0268193061501360758deb01623d740518e770332014c0268126832702c47ae81c901d637ac0518e770332014c24480ed024e070400384ef1dae073c40940eb81d640542088595201d04de47586932df903ae0588f5d024e001c61c8489009a0fbc8959829026e4b92058c12701624054208900f086e347423383db011a049c0518e770382001c68e80eb0386064c794830509220fbc27384ef1b26406476b82cb022e074c8f78487203a22f480d41c38822537c0298a9d024d05e69359000824f0f6c093413791a24b52093cd1d0822022680b8439201d014e80a8053202e022421a900e8113014c80b9015000e10ec0444053a02a049c3ab84e7203202cc3be8761207e403c029928e824f405468e84370822403a059c0a31cee070427797751dad02c624487c28087028c73b81170332010c0e088a30efa1ddc09b404da02212240038c39016205e468e9769097212dc80c81271bd60134059869311d505e60518e7700ea03cc0bc875b0f46070c0c681991bd62c94a6f41c38912001c25b81c10b2216a40fd81c9203105e60518e7700ea1224003803d29be12e41f4901b25fe1ae49f740b1a02207ac0518e771e5204640c781c301620c943cf878f02f20afca6f432583d640440588d1d01e6028c73b8f290386063c24481c1000e07ec0e7c591096d02c679484890146001cbb484b7203216bc0e78deb009a06e405842bf8a4e4462093c4890b22026c00383251eba16d46c982cb057e07540e9900d1dae049c994928a857f405c04682bf01d63474215900f07d2631a15fc48300d60afcaef4325811a120c03580a31cee070400381c901da066496e81fb05961e848fb91f103be228476b41cf814639dc2c881c10326073c80b85b51eba4b1450d41cf814639dc08c8483039e0afe29391190856403a051c13f014637ac02a82bf201e0c9480a843709da3472192c2bf03b2155c0038c3930b6406ca6f92e328a10afe0518deb035e3d740d48f29038601540c681d9064a4a3c15f83fba372347215fd0110b22070461c80f303f61e843d18759057e3e7404384332002405c7a1933e857f58e461c941f05660afc8008fff2042359a192c007011201d40518deb035e0c940ec40a38146159c80743eba51e10cc80843258aae16fca7f84e7247507e68dc900e8397407416990008147028c07580ed0eba3472051c1d9000e028c80b81cb1dae498c02383fb031a16440e08d1d086e40542da8f5d038a42dca6f901b2052166480041cb8146405c003885b03f1028e00380a31dae10e442d8d1c8147011c0c681cb0eca10ac81f80a32022405423290132bc244ac24581d9000e30e47b584b8839706340ec85910382453c3d181cb0d563ca40d18f5c861f126c073421785d24cca0ecc00724c634742b3900f03b210dc80a41d98ace616c00392e529bd04f68db813c8113022468e41c1800e085c7ae83db1a3a070480b949b02da076473b92c7061e08548d19678861f085c7ae84f9202a07041ed8d1d2936405c0b68e77258e001c08f813f031a0c3cabf85ad20323ca43a88deb007603acacd93d9201e0fac2269012861f0c947d941c1842e3d7400384f9202a16d40e096c50421070610b8f5d09f240542da84b5031a1d446f583db1a3a00ec0758065011a13e480a82171eba1a7c80d81530d72407480082d30b32) (ReplayFast.packedGroup 6 0x206c41d81c1138636a484a81ff2b9a490c22289a30ab63bcc4e041c1938a00944e68dfd1092206c407884110621bbc2e189bf081a1b9445a8523135a07044dd91a3137250dc128817f0bd24f8c7b5855722d2268c69089b3085e4c120e0c025139a4c1c47d8557309504761ff811c833300644de4193804a27341ff811d004a273437a89c3092250cc28689c3004a27344df9181137900963848025237a126c2268467139d00960e08025139e06644e58d8f032506660cc80251b16273a0ccc1991396009485989ce804b1c240d48024833306644e781931b1e07020ccc1a90e1206620c9c709057211844de8193139e066601281ca832727344dd8199138e131437589c3094e064cbdd4199939a26fc5bc89c310ea126a08ec4c5138e066408e867b139513164de89bb1bfa211c421888710d613e426286e5292e272c4d98693260d13e6af889cc89db26f420389bb0272273447d86e5137626f46fe884310d613144e588491036101c32a93072f2e1a4c4e089bf1b52490a262c4a503261a9a1ffc3ff137912f632c978e89231644248817f1376363c47d44918c4a119e0bf85c50766119c03f9193228626ec32c855b260e0ecc197817f23360df44e08175118626f2233c9cd08ce271c2488659076646d44e589c302fe57d413e8b6b10ae21ac12b89bc893727348de844d1c2e273a248d1bd07665af2226c9cd0dd21132233c9cd0dd61136a1381f88397273437489b3039627340e0c8fb035226ea012c9bb137a070401289c683830a34bff865903810096aa689cc8033009400c89ca804b26b401289c488935b649464019889211344e686170032128cb9c89c2889b271447989be889709140f04019938a101c00c841121a5006600c89cd0dee1c641b39189089a14344dd89c5080e5b1490f89bf082258b47c787f5078e0f0c21e906d216a107435883490c1d11264e2844900fe185c8c4803908ce112c11c83053096195418d8b390b5e4da2233c22d26560c142254025880e12943f8817f08ce08e41828259051a02743e3802488cf12942038ee32de61964180975f1365112e4e283ff139e112403f89b9135a05fca568841108620c44359437138e112c23392cb1395119e30b89c5080e3b0a226c6172e71112e1ff89cf135a2714224807f137252b44208831286e271c12282e90896196432e89cb0c2e5d22225d4ad1082441c03f89b90de21cb442694710e560e3413e8445088e156c1bd8a2513823b8c37080570a92272c18d94b68893273415c80c70dd2031411c942c87ff27141ff89cd0572031cafa8dd7018a08e413e8659109a05fa1ffc9ad138a01fc4dc84070746464c32c83fb138e19ec3d789cb297e05fa1fdc8d327d2562a095d13b0dea1b942bc932707f647340958033117a14021fdc5092f2617cc68043eb8cce50dcbc4959e87d3492c1b643e184e222acad643dfabde11821edd6010d750f56694903d04e63ec21d0d0611fa609cc6a6439981ae036434e40158b66169c00a86be86bf0e841eb4357ad7e33ca196d32927710c9653d8a3e86175c0c59543059ca2271217cc24d1fa10b3639286d506f50afe1ab845e84d719540c285552ad2581439a86d52e8e24c4aeb938323663d8c7bf86be8407061432e84fd040609f4222823ba2360e0211ad75f02fd087609a8ac080ef06ec1f0810500ed013e8db804e83ff1014251819d833a544a0fdcb271606145438888812c5a2bca0fccea702fd077e1c38a1c839f171419641a9818a0ae209dc6591099015602a8121035204ea0e5c17f2bd226b20e0c9cd2216281c1c6974d1371066608e86590d0a05fc2e2978f137904764df91d10ab64994c1f89c313825aac4de4019833211840bf81c1138a1c241b88fd11ca2171445a865515be273c91a888110ae21fc88381cb0cb21ba475389ad047622c40e7838d2b56156c550909f14120ddc79c83990032130408e8748839f0cbc45a865515be273c382908106be1ca485484fb09d6426421590a683974ea431781c3871a48820e0c19902fe22d411c89c5048a171432a924115be273a0ccc8c70e120dc44e28fd1045e39420c9c3071359063e37594470bcd05e60168099003a026c12586530c9904f605682c4826f35341389060824f5d3c6a640eba44e45ca05dcd551df63e0a059c1db2fb902c62aa871c814b10e421d8fbb22463efa051c30306022902044c089048a188c1b88fd08113598c5b08089060e5992044c3230c460dc482f40598aae0782029c2690dfa54aa026ce651d0a09cc65d404987b252941ea40098b164b32003c3db1a3a014c0048f5d009a404c04980a31cee07040038411201e016480c847f087210dc80d9017202a13bc24585b51dae12f408b81d300921ae48f780f520010166208900f07b6347402984e70175014e3b492250609010e83f818a807b16b4b154009808600240298deb007a403c02c928e80870024093403d8012014c6f5813d202900260218411201e00240269013014639dc01e8deb08ca262c3b1876123e202940599010807b104401e91b729bd00f6021803d009a404c004847f0392024c27780b31dae453c0338089019101de03b9296814b00f40269013001211fc0e4809300d602c43b6408981e650e2021c04d202610448078009014639dc0039017087234740218f29012e02940ef842b2022)))) (q (q (ReplayFast.packedGroup 6 0x208e37295690caa5624409c31b0029200609a80248fff479c073873b05ca1afa3f4c7e92ade34e23f4ce3319a51a5e912810f1595190632086968fb31f8465987d902c233423f0ccb914e609cc1388e5e8fb332ccab747c984e63f223e3c2e722cd1ebe6c680248f4b068c09f47a384a22d0a3d0cedf1ede3b9c0ae8e8c8f3f3624a5943518e2a15e493286ad06a11e5e7ab8f6504da3dc23c7d0031a35169632a80d12e760c5434186bf0b4a58aa150c723054108ee0c2823a8efb17ec69647798696329a248c491034a083a3bbc4a929e653ba1a0c557068116c611c81e0802b16c400a4771a2d24f5a3b7c3072d651db6522813513f514b691286ad30ee5454122849d1862078450f861709fe4fb442487fb0ed2343c7dd8fe71bbe14b4a3f8fa10bc600940b6843c8ed354543b2c4071b21018e03180248ec341740f6412b82565332248c1d7092102fe0ed80be8ebf17342e947358dae1cd23aec4932b4d1d6e28e951e807b043c01e47598ca24af23abc1fb16751d461278eda807f00fca22474b899a52d239ac6d113b11c761a295188c6f173431b4519819e1462355c0c526c901de26180770a2e05d48ce469d8a2605ec20695e68cdf49acb11877e82575ce493285230256506a318cd65031514860e185208b57172ca5345218d3a2c5a0e1c9c30a421c740e1832d163a16ac8d1866f0c6219f69138cd88cdf34b487e8c008c63070c2908a4900f616ac8d18b19158a09446d48d248b570cb458e81c30e3a16ac1168b17178a21ec38a8a4900f62bac20385e9882234fa2d5c50d149201ec2908b19093a2c5c2e185ab15d5148638e81c3065a2c7452491890c2e14341168025093a01ec57d90f9162d0f061c68d46865b070c19683c108d71a1458b43c180fe2c7a196cb1703860ae458f869f15d6129425a8407082236a4bf641c394922c5c196817f03862c741e08b210cba2b64183866f0d4a2b1443491072d410f061e08a4888cf057c78a43c18782070c58e8aeb15b20c1c25285e88783070c58e8aeb15b22c7c3558a49110e0c1c3a797da865b2bac57d8b17081a052458c85cd0e3a070c58e8ad92726005c32c844514920c1c352896f10d608e4404882304b108be1a2892083871c740a48b19045e05fc0e18b1f15f659e48c18b1683872b64290871d0caa5e5c57d817f15d62c24223871d0caa052458c89230dee185c38c91890a1a1014ac093eb103205d440688552dba127435d86c30cb219f418e863106ce09f419641498bc22b642358b2102922c7c985887f220e070c562959f1ece19642ad871d08c2194c146974327262c5c5d386dd0a064e9ca6141c38e3a0f0458e86550bc205242358b1f2616220442b8b2115b2070c0bf87352216196438e8923065e0a349c993bb162e1b7436886d72c3608e41638521030202b488641c38b96199c31781c322150f062f0814908d62c7c985887f220e220442b8b2124ba1cd4197940302fd05262358b210bc22b640a48b1d0e96575492e8ac50e6a0cbc0bf940310ae21ac1e084668e9722643a78149163a11ac5908db515d5052658b85c314921c7432a8ad915f6102c0128da90ea201ec40e874b02911d4657d840b0e3a19546d491770e975e5cb808aeb1032211ca7c47358e3a0e34ba6446b88d62c7438e87350e9319d4c1f90b28e6b05fc575873508d62c7458b8afb227a2c2457d871d0caa5e5c0128da928b6285239acb1f0dd62bec386888110862bac3c88b1688d71c7458b8aeb0b8612942038dfd2f1e212442186590cb6203c435817f0d4e194c14682f70c963af4222809d08d51c7639a8b1f162e00e458c8a851492374442587bb30625084012807b04ee094403f8ac48073508439a8b1f0e3a2a14524874b06ca00e458e83010e9200923a5c735163e292454294cb3062091458e8301004a01ec7dc926b1a151d26524807b14922a1458b983104f61ed4421891715d51cd6a9b8b17284203ec15c471d83da54da355d66f0e211a7658f868595d6009489b8afa8cdf2baca5f86590cba2c849548aeb163e1714b37938529f118f61d9832f2c7e4d3cb0245e995b21484a108aeb0c7a57bcb028d8f0766466cafa952f0ab605d40bf8b0904fa17a231ed42114921bd434f8ac50d4e21ac43688430f6e211431e8b1921f65bac11c817f04b212ac860928c8c7b2baca1090e102fe380458b45e98cb214c22d9c3150c7916be1d186fd0e7612ec342858326d5169e3b78a788b330c041818a588b2b36341a594bc8b174654bdc45739d2a1c5475a4545a4d6236a27ecd310e2a34ea27cc65f2c1d119eb7c86a487bf15cc2338fb718460f7c27c84fd184654fa27ed4ab0aa6437227cc4670bf215cc7db8aac89db2fa4262cc83085a31e2233c5732bde119a24dca1f0a065452248c1a50a89119e2b98553208511367ca8f8f085a340a1ffc4a51bfa101ca758470838350bc8c241938e8e444a08ec881108648c4a5640258032271401281931395009600c89c5004a27341ff811d116607021ffc9c5003200944e683ff0326272c30b84ed138d07fe37a95ef07660cbc275836283973c841d98199865e2d6200cc9c5139e26fc4de840d0332272c25287d50032271a0e0c1c1033306644e741c1938a05fc4de86e5137e44f41ff89c1137620e49834199937a06644e389c5137e10346fe8849101e) (q (ReplayFast.packedGroup 6 0x4920a5ccc70dba17b448d8cc122da32fa092c0b50bf6222a091d18923461b942f7857b02b64c8c06780e3097216f2078c1c3027e00948c4807b0a3a331c08d84a9096a35da077c13f234603bc012807b01e2545466340f18a2e2bf2077c02524d654f43bf808522c2489c91280d10042545457e882d04c6145c266826d1d1903867f68fe108523fda05acacb07a215da037c5ad2a8d015e01c91a30df21c5c07080ef00de489c02b80b509fe02bc128902d042e1f3205ac05f048a23c430e405780de015c974806f244e03bc8d184ff015e09449da902c815f26e410e8a0a80df1be438b80af029602d4077806f236e23848d180f1024502d603791b701de079a057c06f236e03bc09991a3016a238409280af0247048c14140af815e007c945412382d60092037c133290e01bc1e8926b0246090c565953a8487048ca43806f07961be438b91a31ebe0dfc1be86e10dbe04a419a891b27be0b4498d945682471be4091871680df1be438b806f02472ce430e406f81de04cc037953b0aee21ec37c813300de61dc27f812301de468c37283d706ee0dcc3a581e700ea54f43bf922501a6109c6df95150f7e1da46b88f4f1fc205ac4d241e7826604962bb802480df521c8d183a70dca468ca4386f90e2e03bc0918f5f013204cc018801f006604a4ae8916100de494452b83cd0c762aec30e916d0f7e14b435f4123a90e468c0918f5f070245541bf4123b0ee37942a88161004903bea4391a30f610386a4391a30f621be438b80392346048c070813f01de04940f385010622485c37c86e50dc2133c97b91a3290e4b7c1d3813f0a1232ac6bf41e7824a468ca4386f9027e03bc3f083cb03ce246c37082430a123cf41be42438fc2521c1e591a30a0d079e00f9840824b468ca4386f9027e03bc9fa8717024a0f441e582430c3a1ae40f38031003e01bcbc341e7923611cc26581e71576553ca5841e7934a2b2c0f385bd144636ac75d45079ebe0df2239c91b02b6132c8828acb15762692121c6f90e2e09140a5c31b0c3904968d186f9027e03bc38b86e50fc204942808243029611cc284414b8df2468c09f93f50df21c5c28091a3048a18746b282c5272a4c8c97f83770295090e37c91a30dca44941214501a7ba09120a5cacb02962692239c6f92346521c18884cf074f4a2c8e683d68623359448d4125827e1f8406781251aca056a092c0cf0fc2141c37084cb220a4bdc188812513490c463f4869704e232fc1888cc6824b35fc0878aa481df49aca9e91b70efe45849139225019e041c00f891b02b6132c88280ef1e4e2692077c7a104da393c73881651c5d038601c813f0c9e1be407791a3290e1c5c0708125006617dc30e4125a90e468c94591cd272a1872070c2d1024a3d7c9ef847302b64a2c8e680e101c6109c1f983d71b0e0e9c98d945488e700c401993730fc20f2c03742d1819e034c95f815a824b007c011963502b503c6945810126ad03be01c8125024601a437c8717290e009456583cd07a232f43f087e905a209c46638caf03a214ec9ef8cc3197e000c077804708ca03c48dd9333062310d466240f1852a47b4078847309023314666810f3131052e6de8e471171049637c9487234644841f380d901c6125c092916d02b61414bc98e45220a607c30287e0824b0c4402e812482471be401c86e50296140489183e70fb2048cbe047d9aa7a32dc73f843b1cf91406a9e813f196e39fc2198e7a829700e40a587cd010a4894280414b8296193e3bf916101a661ba0a5d02d2666052c73c8cb7087239fa266ce7d1cfe10d473c403980721be438b9189099a227a302c3cb06f917be945857b8252435a2bbc7d911c10e9e9cc835e807321140128039164e01ec2088b030d6e145c6ae926b236e489c402916b151900e6012803900f61be438b802515da104457e84a50a2e10146ae9225268100e637c8717290e00948d186e5007222ac2ab820b15621b9c2bb884f010a36b4209857b0972566c8ed8111020a5e5466a83d70e4a18147c885ef074e193a455cda9094a22aa01cc411004a2b9c03d8517081635740429225100a213c5db80389157101c25a8411219d20168d5872301d50e9e16483a705810ff61c683fc8a0339f473d84291cf1133639184cd0df21c5ca4391a30dca22acb9f8501117a4ccc21393df0d7e038c32383cb14563672280c6e50e4622acb9f85570ec230f42aa84cd0df2521c4028031003e0604267978723a6494428083cb14ae447435f48058aae155439186f90e2e468c48d86dd100a191c35793f102b64312402c6f912361b8436e880516025392455cc3d0aae155426686f90e2e468c372831b250245a42fb93f11156056c2848a27245a58ac9c648ab8062007c8bc92508bef22f4999938c899b1be438b91a30dca00bc0198023099a4fd421082e907e64ce444f87230bee5cfc18d8c0116720dcca0945f7a7be1b94399864713fe0a3c35783d72c4608042fb489f8dca4f8cc2592e30dce07b2091c11f1b3a048a430d487079a0f2c4708d6528464734565485b85920144545484fa346155c10586e7037248947af8aca908b1be4a8247b1a1fa35443d848399aca508a416ce691ce210d473747cd8f9a526421c8433204520ae41490e921b610b46c048299052431c2198d62905310ac21c8d6e83b307647e7826f1a91) (ReplayFast.packedGroup 6 0x19641558725034e374c22e88c5117e14c4467445d812602340ae816b1b6213ac7114451811a024c0488df5227e163c7138e250e5214b44cf443d88a209e43e881ab0879114615b827908d2038c249845d04b2114402d822a88d3116c12c824326dd0ade13c8555030a02c40dd953301164f1c0c287d10556566c91f8555030a06ec9e381830a96508c37082c91fe20df213cc08b0dca11a413c82b708de249215bc0ab015a15542c4956b0c420adc2c3837f076a039a237c08b015a02ac26886e5011e024c048966b1e560adc1f6846e89a34eec146833706fe0edc0e0446f811e024c048966b1e563c8c1578f31078e252c4a7894d227a255213cc469011e024c13c86552f2e24ec237896512c2252c4af93ad0aba2094413885511364e247b38967127a0cbc9dd446f924a023c049808d08de25f457d937b081a4f42237c91d011e024c04693ad0aba2094413880d10aa226c2379389081a25344ba8f6727760cbc49f427988d209e426884d30a5b023c0498995130625b49c58807266225ea269c46904f2134405580ad0386022c047809109a64eec3298ee5051a1b7c19b8bed200e3cb41bf8cad235a3c6c2cb8f2e89a7024c296895f2092259a268c08f012626344ab899f13024eb42ae8825104e215444d8f6712920cbc9dd899684f311a4269827912ae25a44cf84a309a20e341c79543129113462aa84d1015602b4047809301223d147968f3b05d6188424981e924a509e6056827889a32fb495a42798aaa022c05886210c665e642ad830f09a23c84297894b12aa09e44ac452f9276024c048852f12ce24f4378838f24bd14be9c58279100e4d544a344d38aaa11a40568093012225444c6899509a602c431097991312150432e93b71e4221544a088992b3d134e045854f09a61344187452d811e024c046938704f2201cb49897e88db18dc00b4469835a10f637282ab0e4906860d089370802068449b80390a1a2464155802511b24b7c09a855327562472200c2ab279906860d08401126e247421e8093011e11a429793ad0ab61be4b1e897a88d3024c0468825101a11b44ae443d922600e42868093011e10149f54401838626420d0c937004a00e428686e5011e023448c82ab2ad6070c46c81f1026a06843cd88172f36101448943898eda009213cc093011a02449d89386827317d4b0440a183ee4f3a022c685008a1444431404595ce140c0c6829d0a3609e420384a30e2204e444088871112210c40487f9107610042ef846908e210f4a89847f01da0114050936d083d0a7629d852d053a0e2414a8551144248d44408843018a1efc4f445518a5a0a5407d853b852a13c2296c709053a0ae414a838516aa574cb3e86e90d9913c6a10967d16f23aba14ec521053a0a541c28eaf16f22b52151c6a30e82166a14ec52122021c2415c829d0eae375c32c8881110e210c42b874f2d721a9427897df0546586c52642a38572375c32c8709053a1d5c443874f05461a92278c17f152627a214ec2b90a42375c32c84f102fe171428d87112222220442b829c874b0e947c645098eb65c1c6fe4507870e236206bc0990136035c06c8e42899f38ec67e4283803a0a0a266d2cf05850b6e90d82db04da09bc4709117113912e65da8251169111ce37f8782874f195459b91b105910e0e92b82c8866b54fc145c5032445090e01a8242850700b414142438ca61754121422b8ca6092411582438516090a188c18b061f00dc8ea97e885a30c6c31142838e460924a1d42438c923694326421d8a4200948bb81f11419085e72e8ab283cf0ecc39d414b84de3f7a092cc7f03d9048e15c95be81e349241ec40ef97f21c9205ac1dd061d027e01c836c80ef5eb46e282c280af0a241bd40398df21c5c01c80250dca015c52180770386027c8c48a4d1496291420885c30d3a4694523855525c5027e03b8a51148622ac525407780ae0094372855704162ac4373884f1b5a51942ad8133148e291403b8b4e80af04fc2088025148a1db428b96ed1d4900e68d186e50072015c37b91890e2e4fcc07780b524d654f48db877f010a4584913922510f6033c00f815b29c6027c0e18da901e20f5c09186e306e60b02091c6e306e60dd46f288b9140503c62659105117228446e08a1c813f468c3bf80cf22c2007c0ad80d310f648949138085236e54f493580250dca04ac8b890f10b7a36b4391845701d60f5c04f80f109e6048a04fc195013e000a091cf270f4228741808a0281e31b8c4ff837302fe03c465a838314fd03c608d956530ed02d601286f70e2e46248d180f1025601ec0a58195023602d436e85ed0b9a17ac48d817f22da19744148d80816b04fc07894870dee1c5c01280b5024a02d4078814b234602bc012807b0dee1c5c1228d65123617cc2fd81e71a4a21840918ce083cf462408d812b032a00940b09393024633940bf40b5827e03c40a586f7004a01ec8d193f3099e02d497f81230ed235740b08cda816b1b840129487234602d47af91cd06f902d6a4391a30169052ea43802500f604fc07886f70e2e03bc8d193f3198e145c0a581e70dc2085c09180b5959602d4bd69522842f4bfcc078cbe83cf1bdc38b812b160e4624581802523461b9437181e7123617cc666865d02fe085c9c98244842f1bdc38b9487024b048c09241e78dee1c5ca4381291aca))) (q (ReplayFast.packedGroup 6 0xb9e23481311bae0ea497a949f05ce51a4933446981f604c63c0846913c604c41d1870b0a321b6c8b28eb103c251dc26986308a332c6c95c44bba53a0ba4a9c92ff133112b624792ae85cf0b9cad7413193c612b4116831b2e92195423783a323ca55b4269813088d31e0423486ab0b5d11a623485f90d220e8c25d96590a3254d2234c4690b5f1bf438493da88d31e0452794fd0b5e43d423488cc895b12b4bde83a3236918160128a0f026a2b9a2fbc6c328220b1213cc27903c645022ebc6bd0e764c7c39c45a7a57639241ba948c8a8346dc59c4509ad8a49da140c28117dd11de07e847903aa11da27cc0fd08f2142223bd3610a11063e32f85c30672114c0c7955309f2586c885888723ae214c3a787ad2156582c23b80fd0a8108be2e68b351b7619cc372918929963274af5822f2f590f6e1ed86bc8b4b1a049bb932e8b3340ac8178d268b1b12a429044538e2259bc70b923513d61c420cbc22d23fa5d22021c6ff1c3659441d1878103da2c6c2c6818b032e010a001c00308a50cfe001833e807f000c01f458980064b721ddc0030775004600180108b0f000c8e245778006229a2a8c0030f9d150600190888a77000c8f9453380061dd2064c003019114be001876a8a13000c3b943a7800647a21a8c003239109d62d38599152e0c1c51e42618e0a5c4c130860a829312a493a412b8ca6530a03bcd2d00ed0296bfe8b3080571c9c095802b029209d472a80a484eb46d430b94cb04aa0d24b364255a312185c33d97e32a19029605282f7161a4fb442587bb148e09ec0f3c07b004902960a4802b03ce2b5c54182451caa0954523884b05fa1eec7e1827b1c8202947de42258dea1b943cf41e78e4e04ac30b958f0dea1c5c393812b0dca54348da867b1b665f920ccc2752a19052637a878300561422089c715217100ae393812b0226052401583512e7105260898727025614bc41141138e4e04ac0cc984b0b4a1564393812b29762cdc08980cf1bb6184c0a441138e4e04ac33e865529760b5c37a87ff23623b140558a65044a0ba408983830bae081c0e58148833314cc393812b2d8a079c32a80cb05ae04141d3810f022245bc37a86e52ada3af40a4947507660cbc1748199267914ce393812b0caa1b9489387270256450c8e886ad2b1e14bc1d9836683cf12dcb1593fe80571c9c09586f52276563c01586ad23a216a40f381488a632cdc8d8402ba2761c9c0958411166e148c0a4958f22761b9433e90b9065e00aa297c0390e4e04ac38a852f045a450c01e93948a5f0e8c58a450995f2102c72a824500721c54761414982560524586836729950526012814915ae1424574452d807250ca28fc68f20e5141e6b487151ad904ae5888af90256141c58a812b081657cc28f95032b1605fc8708b0c8a3f210c43597db15d104ae5888b150dea2be456b8f8102561482283c307148d137625a8d7a89a75fdcab6446f8d060c5435e44698c6254b2207cd470e020cbc207409187460244870859288bb04948f144519caa19da21ec4b51a89100627e8d38853737cc14d829f1f710f161a3812925150d4e1e2877f020e3df4084905f01a603448db8e0f18c6458491380850042008c7e88e99084e088c2f08763047e47c400388a304c63bd41a984f70c110f163bf810b2a7a429215bc3832f5d0aae6938d6d0bc6361213cc48d2a39070e0b680248343155c9ce94a90dce2ac4a328c9f09663ab2049c40d27a25a2a048c3a309ba0a34ae7974301560dfc0f1942e811f0a345df408daa2e5282045c3cd0425000e04883850006022c440870d0dd624a43889235011a023c48388751202147c457408f812602346c780030116220404740938006022c440959d1215023e91a893a8117244c492880903862084045808d01220e141c388fd01622372046c08f011a2202047c1a1011e09e4001408d901224940478967012602346f641a1924a023c4b3800313122de44ba408f924a000c9c4885911061c4415b8003124a4e2442c8091077e118444187110a1a48d442e8827011e024c0d092f105550ade00189190a22148213cd235133a06860018091077e385c230409180060684386800304f2243c047809301221b1c37686e90dd624a4485891d1276375ca7e97df0cb2156c0bf96c10a650aae4c1937b12f509e60d0800304f248d4155893a84f3000c48782b90342250c37682788557297c48742798e1a000a0d0c90f1102215c49293890341070e049808d2791068600181a9125d022e047809312324dec48e400dac0a14e4af740038342243c283893703421004001890f070a23da001c2b704f21b94001800d0dea59a4b359191051a0aac1ba8b2c801b000c21e82b704f21b94046809101160f140068451165a37ec1ba81c308b6464475e86fb0551070e13c808d01221224a998df71b96165c0e1445186ee0a340db953308b50f1613c82b70006022c8c582ab84b25d0ca8d92288117023c04680912d76219c1468db8800709e4046843d00060adc04980911bea1f441bb828d1c220aac04595331ba624ec1e28e2508ba0f0c45d43c5812602343948e27091e38842cb83c312a1022e13c808d01261f440488df506ee38440be828d056e022c2c784511c4a612c8d8893b034e380c6e983c5129e15744a842ab8fa21b940478093011a02448a191930ab6) (q (ReplayFast.packedGroup 6 0x9414f888b052649ac551819f07960ab40798c0702be2fd437286230ace1ae474440f38dca03cc0b4816317e6303c60c8c0b027e121416f81c7031a14bc3ce824703f90ab600286d3111649ac17f80950e421b945e78bd31cc604fca628623193e14920cfc19f18110a7e0ce80ed012a1b941a6829f18560b44122429f812a067437282d113c60932149c3d1079e4f02123c5910a490676076809518c60f441a68c29182e0094390871f02c605745f491330ea503b60ce824501da593c9cc80950dca0db41498c2b060a0ab41238bdb05c6481414f810d183d0ab639091aa853f1c8438f816902c603bc8ed8c0885271c84372871f027e0d020cec0950dca0b4453540ed8dca0db400280ed0d721abc04a98112e8e091436886cf0dca30ac6328c5d049a0ae457e851518be067430a8c5919ce10c45ed419d812a5d1c1228c2b063e184c1858005084a139c6308729073e3152076cc630dca0db204ac0ed033a5d1c04a419d833a1b941b48245185609345b0832502260aa4185838f18a903b6076819da6020ca2076c6cf0daa1b9407682e505c64e7a076c0952e8e5afcb009187262a630412287210dca0dc4c3095a9183e2d841d48304812b1b94311829e800b1b9404a861b0009038e3909807302500161568c6307a230a41e58c6d038e1b940ce8b31012a1b4438f82cd06260b9c0719469052644b400287ef193651fc6588c4517e201a42f180ed19060fbc18b86610cd22f2218bc2df01c614cc41784570a4e16142b68c9685cf0ab40ce82cd18c60f2c04a98110d9e1b5490182e727220a4a166c6e506d50ab6372829f86e2318a149c6e509d2223c64d419f97b6058c60f419d812a06740cf81130da21c7cb6c8005053e0ab45448a4d047a0a4a156c113012a0674368871f2db20a34002429f9646067e3688113012a067438f96d9000a067c5e38c9b28fe31142f193df19050a4e1568c36833f044c04a86d10e3e0674b6c87ef0c8e42ec24c8c83191e10a4c1b934918f1067604a811309d2326c17b819d02fe044c0cf8bbb1771067e0898ba3237a114c440884330762e2cb598b88833b044c0bf86670cb62cf204ac6d12e8e0dbc0ce8099012a3934a48819f186e311c5f88113053e0e6448289091206199c64d419d86de0c5c08487210e3e067414983213182470417282cc86430394517840f05fd0a4e18b8109033a0dbcba3871f244a44d49268ec10042007c190829327f6056a1f4c24d17ed0676372861f18c65d1c20b91dd033a1b3c36a86e507d1105e372815906da38721a0c49b01dd0c5e0ce83170681103e43c84991b410d0637297470e420914ad4986106e209341828b61068204340888c1f0753058c0b781f71812317cc1884eb0b750d0636886cf0daa1c7c190941d2db20d7423043178dca5d1c1228317033a1b3c36a8247068200941268bd5185651cc1e58c1d06c605a45fb866b170a30ba1b7c6e50c3d0d06ba389e2848f1b94122836d17b630ac003824d04de0ae4525419f8dca24e20cec19d05c6099401080350dca1c7c20b861f18f22fa47b4842d1905067694882468337128c202819b09be206440a880d106a06720cdc4a30336067ca8993c508e102360469684864f1574261948485f34f340f642f3865e5abc0bf42d58a4600e2151c0ab015a5d341979329277618fc0c0910885370524290424b8cba216444b8a98839f5bd484141138456092c08984531102215c00d81ce849708ac00d87090495094e00d87091b1e371c044424b84960cd20e7d1c3039e488a125cd8f1e1508ae129801b049608ac38480888457044c312818d00361c2414a865301620a3487081c11d7a0b1c52d861b06d20ba48238e0f000e0b5410f927d1a96014411541c1812a02ac05684d1030205f40e0424b84a6044c14b801b04960114b6d4297816242ca141d1b10caa3e1c9394253849659bc129801b0e120dc45c9425384961c2422983b3111220ec443874f0dfe14843ab84a90545092e70b82530506092c2ab811327ae006c87087090c325fe2125c7091c2e006c1b78283052e026404a8327049601bc47c429784a6385c14b829b0226221c3a792650cb24c9c179906b0af255f493d429b822621d4388870d0a1a25141a042978506006cb31428385060eac0894283b0a6189c129424b805a007412542539c2e140c00d9222841b0e1453f41138036118205ac00f2ad9010e0f68a04801f0e8cb2c800f07be082c10686ff2c7a1cec58d80b4801f044c00d800f027e287c5e0400f801e0e8cb2c86ff115a010c20781138dea58f401e887b00721bd43c187152c7a139c6db40db82262662007c57d001d01be6f9829b052e37fa007c253001e01bc1d1801b07a6318c06a86ff27ae0a0c45640d5848a0be2037c2530c3d003e129861f04a6003c6eb836c801f1a2c2e3825306da53f4037825306da53f40ee83d109760354007820d285d003e346868b04a60db4a7e81dd235e171c1e8801b01060354126942f1bce3fe408382071402036c66e947f001d094e01c86f5199e01fc1d196590f0643ac39d8253115a50bc38a8091020e081c122928282633ae4091c4671af5006e098801b07460ea40f581230dfe1cf42ad92370a4111a637f82e687530e8c00d8a6c85cf590439e413187461c2409893d50037385c09894fd05ce08046eb82070035) (ReplayFast.packedGroup 6 0x1dfc43d91711172007c067971e807f08f4b6540119616284c0088b13070e2b5c01c8af90816037c09f84111d521c5474840118a06284c229888110860e1c5858ad7035216c44f4400586720a2a001c03f0022000c00287210dca1c7c91391b7009e0b2450f813f07d100fe43d80028023000c43d80030e42489c02781e08007004400184fb007d000e1238002807f000c020843900fa03cc0338411181a00442d68c21038a07f402e86ad18f60b4c0b380f5092e1434367856f1b3631c424083e10a7600fc61d83390efa30ba033c0050e3e4c8435f812f30390106001804105a22f3a020c00517b203cc02080030a1a051c5f486ad17d60b4c0338011091a1b3c03e85910b5a038c2b78bd31b3603e40b281c517c212042bb97410b12045404a8bd080fb0ab40014041800603cc002871f26421afc5f1842f086a2f7c0978bdc8007000c5f280110dca021c5ef841117ba10a40208be2800701f40018087082231d2043c4e70021000e03e8011000a000c2738c4e800701f421b80030022139c645400381ea10dc008807d092e01942ad80f30d9e00f42738c93184a1ab427d8c9518260b4c0b181c5010e1644071856f1b36321424097410aee000c60d8115012b06340c540878dca02545c2407d8022156c3728411010e01f421b842d170a31f42d48095ab2a2dba03ec411010e004437282df008316a42924011802201f40208411010f053421c843318dd010604a807d0082021c00882cd01e61c8406e8591096616e420880cd08721c842dc86cf0daa1b94369850501c660145fe8779023e04fc8ed92a704164e7a066c411019a1ab407a80650d9e1b4c64a82d3090e14143bc8c6b03aa1ca499a80c881bb025407982cd002201f420880cd0d5a021c020848b01ba1b9421140dd8d3e1b3c37286d3084e14142f0967901ea01943728c95077631ac1a5836c819b03b4649409580fa0014627841103f901f620882cd010e010400880f300fa5174012407d8dca14942c8807d012a121c23f8c7b18e24f7c33995e0812b0374610859100fa025463d86ad18f102562778c0d02c616440e48005189603d403286e505a614bc3ce88ef053d01f606e8c210392001462580f500ca131463786ad090631ec1698533105e0a4c61081c90e421b942b5872918ce49541a5867909362ff2020c08700220b340798041182a025464884ef00f9025604a801080830104648809588720b92020cc97000a3144372804104e2187c62185fb00fb0b9c640404181ba309c0b181c5000a314464b86ad19320b4c07a869f0dca104463b8041085a161c03e8c8109020efc64393df019a178462192e125e5021e0438011012a104462b842d09de316204ac0950e421b942dc8a9e812b0b34008808701de619404a40ef800a0f643728a9f0b6a025620882e318bd01f607a807c810f1b3c3698505059a00440798c61000a1b946048c4918c6074c3568c6505a6121c043978b033d021e0328005189203d429787550192453c390871f010e22841f08c2b01de025400342e7885a0b962088c7685c710e462b40118d9e1b4c00885050a1a0044166849d0dca0bfc20e841117ba2f6c5c2836d08a6565c220401197ce0b3437282d117ca13bc2928bdf090601ac0028bd901e61b942da841117a62f740e48be907ba1ab45f580110fda261c20f42d1800a2f64372871f300a2f3408f96c928462f2c1648bd5054a26d2166c2e305a22f3c1668be509de2f7c5f1841108522f72171c2d1059a03cc002871f0d7e4c8417182e7086e104417242e7800a4c8464584ef18fa32342418c5d000a3134c1987210dca10b42928c730b7645b495391cd187e31a413882cf03aa261c3fe42e598ea13bc16f42e398220bfc097986285bf31bc639843117b90b460a380f3000a1c7c35f93210dca0bfc2f9861e859b1c8428685b7055b1b94b3c429f8392519a079c6e501e60ab414f82cd0c46323a166c6e50c466082079c0f3055b0014372829f0c46314c61b827308225bd463c429fb0722fa2149c6e50a4a16a417f4247848e2f7c215841117b9091e21c8433082231ba0fec00517b210e4625405d8e421c7c076928f00ba60143a940f3a7a603ca0acc15f004903cec1c84ed01e660e4002871f09162fa4629806501da03d4649824505d20a5421385e109ce13bc64b8c1703a605643038c4504e207f423f8c89305222dc16241fd859e0e9c1a8819d86720efc1b3415983a6001462980f500ca1c8436886cf0e3e326c30682d3090e02540648753229e057c45040f38dca1e62076c43918f1025602d92a0800b001436886e501e606741568293055a03cc00286d10dca091c156829f012a03b436a80f30d9e07f41ae83d1033a056400287210dca109427d82d10c4616e4122917b2cf230cca5788df08321d4462042ad812a03b436a80f30d9e07f41ae83d1033a001439086d10dca184427784fb0b7259e4649429f812a03b436a80f30d9e07f41ae83d1033a001439086d10dca0a7c308926b09de13ec166429f812a03b436a80f30d9e07f41ae83d1033a1c84372829f055a13ec93582cd8b7259e45f242ad81e6001436886e5048d0a7e079819d000a1b44372829389de091eae086af0c4507f6076839d0129067607980ed012a001436786d506c20f2c88a40f381da02541df80050daa1b4c0ce85f50bf6))))) (q (q (q (ReplayFast.packedGroup 6 0x483c228897301de05fa22bc35103c200ac1a881e1261a114c441832f012a1144290817f08ae117c428801088bf0cbc229888110ae243222bc88110ae2b9cbab890d0021114608988e6818f031c11c81a91432114a220c2e700210d4e2a4801086a3278c3848f0b09e2155c1a8844123790d46b3e84531102210c1a891eb30763aba1a8c4f11e16155c384844086231b741a8420d8b9e083418842b183b63fc478442559ec20042035c25509fa349c1679031133235842d484b5091a58ac3e18105102203a44d789fd008e01ac66e824505d20a54afb8d7508fa11948f681c509d6338a12ad03119ba10b49e98eb30b31094e37a9189299609548da950d09c2094a08ec2c506ee06da078c2d50aae46ac158835304160db4228923301e219e40e9811d0c46031c66e87af004a2ca4531856723fd114615882bd00f90d4e2ab9211057a0292158c2d50aae082c1a980c7082214fc0dd91ab004a188c5c28f0505623d7a220c2b9011110be1d1837e8563155c15880a488470604146846d002e192c09e85cd2f49106632a8812882f195417341c183820962209d40b2529103e35c858b0072188a1fdc4111fb90fb68b7834087c30f8468743eba11642142948f3287d341dc7fc82a51c550f867ee84331fc10ea6688842b1a29038607083a91fbe10ac7f543a9885e10d47ee43a78af2148c01c95ef16ad0e6671a802486f3215c42185c50c5a54021b8c9630021000e00185a686df000c2f7436b800615ea1b0c00309990d76001863c80a7000c02942bf80060afa060c00301810d4e001841286a3000c25f434f80063db2199c00306650d06001845e8663000c9eb432d80062ea2194c00325a90c86001933c862f000ca9043138006452a17fc00322510b9e001956a85cb000c29542e38006467a16fc00306f10b46001867e859b000c3d442b980064f8a156c0030c110a860018602853f000c2f8429d80063dea149c003069d0a2e001977a84a7000cbf0424780060fb2121c0032e7d08ce00196b68457000ca84420d800647820fec0032c7d074e0019568833f000c198419d80064cfa0cdc0030d29064e001952a829f000c119414d80064ce2097c003289104ae0019318823b000c969411580064b8a07ac003228d03ce00186e281db0d1467540e3880a5b32052c0030e49006e00d8067014a000c022850308c22ea44f686ed041a5104b3e40a580ce011405284af0a050296033801b0022044c56a85151122206c44491a121fe2d0203bc6750e71019e00d87090226118457e83352db6145405880770022220440a8066810f02c40084077a34238b2015c0030d25006e00182b90056021c00d869313c5006e15c80871dee000c00d82b9165648d444088150caa4b5403b408780362cac91a887f220e220440a85210a36021c50b8afd03362bb2043c5210a36006c595808703da000c18d86550ac255ac008408780061944ab5807780ee2bf2015c2b914961c24311802a80ef0044033ca3915d900ae384836d004a0d4c0a7401180562b5c03b8ae9010e00e428680e30946004425a80a5080e019a052cae9014a10145c840a595d201dc00884b501c6128c04380390a1a019e20897ec80232c2c043803915d210442038011048a39547e387151fc90046043803915d2101c008831b0caa52e407184a30a1a019c0bf80a51092203c41d84712a2602740f58b391c7220e40db40e38a4201de16a808680572c2c0718b1100ee000c043802b003200448cf851715f101deaf9800301c62c44076817f00ee2b0c043802b162a0044197956915d22be40798b0d231200642868e810a4103ce20686670c5656dc11c827d05420e02076c0771586148404380e3162200ac1178651161a0e145418ae904862be43c8884b0fce0a34ba68785071a0bdc1e481f70031038e52380771586247c043802b162a0044071924510d621a4421910701da57cc077c653051a5d341518a5d058d03b6052817e81c7000c52383070d3e021c0158b15077e004432e817f01c603b42ab8ba900320c8c1228e5500f63ee4684871522e103b65238307065a1ddc57c40e3810e00ac58a865d02fe197c5868659148e0c1c34f83bf2ebe114203bc0772be5037632e817e80ef01dc5888a47010e00ac58a838f2f4e037432c865d046a2c3206ec86f2b3d01de523808700562c5406e83eb02fe57cc32a833901ba178403b8251010e00ac58a838f077e038c5d3828d15f22ba4095840d0cb20fea071c4110eca407a06ecb0d010e0674a65409585460962043c0111626021c1158b14810f2c2c0018b13010e03742308095002201142ab93e281bb2c2c06e8b1308a6220442180a481bb03740438aab0006004406e8b13012a021c3288b4f15060a7455440df871a49e206ecb0b02fe025400894bb0caa2c4c229887f220e1ba414682a32e9a0b1c1c68239032503361ca87df09f102565898087012a11842298881108605fc58580a59c022ba204ac095161602940018b130ca600445a78044814b021c04440959616021c044809516262c440898b151626063c11c8453110e1d3c2508b0c812b021c04486531626114c43f91071102210c2ed8253051a5d347868b14810f2c4c585808702fe0ae408e8452810f2c4c0d48b0a80fb000c5a7406780061dc202ec24f25b1013e32c865f0149010666391b722c2) (q (ReplayFast.packedGroup 6 0x560ed8015062a07e40cd4015802a04ee0fc8182802b195400a82eb0b665e8409e81a4802b3c5c0fd801503b607e432a82152a66040415882c51d7a08e413e817f0d7e04ec00041fd8caa217a0fdc01503b607e40878214834b069499240158caa00540e941f983f20c6c32a81fb272a005405241fb882206a40fe81f901e2195418d81fb0d7e080c60082c50c3e23ac6b285f317ae065c6bf42038636195435f865903fa000413e95b721ce05fa0fdc1f9297212c425983a5063619540fc80f109664de4258836d03f507f632a81f901e252e418d822d2e9217dc25884b305da039c102835e80bb195402e854083f702e48e3958883f359e4292867d004a10440d48d5d00f6032207fc0ff10b500060008b28809f000402740d580020352021c001008507d60008b3083c3000412641d5800260d20d4c0011709065e0008a1e831f000485f4187800257ea0c1c0012a7d05ee000896a82ef000449c4145800224d20a1c001132504660008b648227000457a40ef80022b8a06fc001159d03760008b0481af000453a40cd80022cfa064c00114a5003638083b32bda43d48da832f06fa074c79e800d0666062a033c001167e03743ab40458306004200fc32f01e50006089800080375eb413388732d010006033801f00021c2400d80c5065e4c3c022865301620a3404a82a32e9a0ba475e94cf019200ac3228ef10dba53a2064d7a5232a530a022c01b065e00040628709003e032436b85d51b9e4e7c022801b003e000406287090112194430f83af07b5011606486d70dba006c1978001018a19640fe838d00890326000801b018a1c24197801f019200846e780cd0cb201141c691fa819b006c00f8001018a1c2404486510c3e0332064c0010036031438480890ca2007c30f80c9019b192414783da8193019c000801b018a4c3c1978659008a0e341198910808b01148858ab6818f19d498e85d680cf01140338001008a0314911405da36e4a6415b401f808a007c03340598632061c90140338ca6173414396d90d120bd200fc32f0002173411582331de200042e6822b0e0a03cc00085cd0e12278c0448b3506ae0fd2005cef300210016018801f0066365a000c001018e112a000c00102260512000c17f0e12002c3ab923510fe441c443874f0dd20a54063805d0e1258a4b5996870cba4f9c3b7830905f611e40ea8001072a0ce4ab88004800348d444387b9008a0002005c00b018e01140e980590036488c0e984192e49002e0228b17018e002c064801b022603340228f06819b0cbc987865527f60e74a968285272a075c012821105fe065c186938d0aba53242f5822b002103260638045142d002e91a887f220e1ba414a805d08d6006c19c81fb0cc658a4b5993e70ede158c18482fb246a221c3dc8045072a00063ed87dd0f4e032403480650002002c1208276818f017402280c701ae0efc06f86e9246a2204443887f10421d3c883801b067203bca96982302ea004408c8143130a2ec4b1496b32d0e4f9c2b282fb0199050e40f96850cba2e6a08cd235110220840228baf2d0a2e62077c0f1098d037e06b8113008a037c033804500222ef42298881104254b40ba8b9f2d162e1a06fc0d73046006a06bc113008a2cac02e80c701ae07ec3b7817e81af1ba4063846108a621fc88388870e9e0ce4022805d16ce254c5b496b32d0e4f9cb1482fb08ed031e063855703a601144f196da818f0634089804503da0a5432a80c701ae11841df80a50636155400880df16962ef45c38b9f0dda14443878881102a208423a94072d1604642af817707161e5206fc4610e120f049ac40d78226031c229832f10fe441c0a280d70022258c2aa8185071a4ef42a640d7910601142ae91cf03ea2e642238b70818f044c0228bb3246a220440a81ed0caa2df4052855515f628e4008405d808a292a025c6530586112416340458096140c8de8351065a0112025c11306a2114c440884301de012c02e865301ae031c5a68239012a0782063c05d0096031c1a8865308a621fc88388811042210c197974d051a4eec1c6817522161d1c32c864b088a4dec00880b129b20782063c05d01de044c1a88653018e012c22988811042037c19793bb02ea0e1c51680b108465ac4008405d81de114c089804b00ba220c197817f03f62bdc374824a80bb114c440884302f61b1402e40df8226012c5a9913713ad017620681f88097012c0778b7702262dec0c78b730dd2114c4418351065e092c5ba974d01be5d7a025c0ef160603bc22881a9009600440bf811308a6220442b8203160d012e077845103520cbc08984531102215c410884306a20a5402e814312f22eac2e29501088e5284025840304fa4df41c084c92c2d050e22988870e9e22041bc817e80bb03bc22881a9065e0d4422988870e9e220442181130e1252b42ed93ed17422eac2e086c50d92050c2ae8afb01e229a456a924500ba08c20d4c32f06a24c3c089845311022084421865303524eec04a80b102ea108c11c8011088a3bf42ed445188a6220442181e10472483c0d489e881df0d44077802b018e483c07784531102210c22b8239018e0d445a6802b25f103be22988811086115c11c80c708be2d342298881108621fc883835125f21144a5d80ef13d1117e06384531102210c22b8239295a0d4443f910727da) (ReplayFast.packedGroup 6 0x3e0bb869f00ee060c062809101be0334064800f0d3e07d41fe8592801f194c146869f02ee01dc0c18091019a013c06280df0de2003cbaf85cd0d0e005c222806b112a1cac396855b071a0dfc3818fad2a9e3b7203bc177001e004434f8653051a0a540a2800100ee0efc0788aaf0122113c290808f019a08e42ae81f507220cfa03bc69f0ca602544218077012611142118ee4812b03bc34f87b5012a03348708d8f038207d406f8239031e43ec064409590d6194c146804f248a032203bc00f0022210c410809300ee0332049c00121c20704baa81f480ef03749bd943102ea14842ab8efe80d7202406e80e30225003e3298329001d01662ad855d04a9007625280cd2f1e534c4349107080e1fc40bf8ee30472170400e817700d603bc329828d095618fc22780590ae22e72035c38d2b3e5d3406f401d894a5e3c36287ea801f003c12c8653287612ac34f828d003a18fc02c804a803b044c04e80010b9a0ffc0fa400f801e08e434f800121c207d49f6884310d600740bc93930122196408982570d4a046418380d6803b0a3436f8eb10162060a007c00f0472000408993930cb23b8a007c23900021b7c2e6939103ea0e3490c80cc801b39341104003801a025c37a800f077e000c00e8093012a21dc208806b29760d9c33e8b3728123b1414182e91aca508c159842721721ab44d494e080d7007404b8093000607b432182250dea01dc98e86750ca2104443b800f077e0d9c2968a29019601aa04ac095012e000ca5d984b001a58141d995ef21ea19f40d381ad2902464a04bc0030dfe025c20b8015052e0004008873d02fe156c06e883d0225025e00783bf030d003e00780ef0006024c0fc8760801f000c0079281001e195400182e70022024c56a80972166130c2908b5d02fd025e001800f15aa1954173801101262d7c5a8969521662d9a007c00f012b000c0498dd4801f003412286f500060074049801b0ec207b443b835b0c8641045b0867500ee104411290511e3e1c54007929301c1003e54d871510560f841d487cd0bc610e47f6400380063c2c001800d20ba0e8cb288473001e55b435786b5014a1cec39f85390db6078cad8951080d71afc08480da80a704fc10989a72a2a396a001c74900061c0437a81f90669000e0e980930ab24aec0e980930ab224c443b94bb0caa00741db801501ce46c407f80030822025449894bb076e46c443b80e703a6003432a801d0d5a041439c9495059214d41b982e90641010e7ba87151f25003602194bb001a195435d86810d8650248d8404380a6024c00686f50eb2010a029c05300d6025c391800f05c9025e1b3871901a901ae049800d0eb23a7c00686c310ee1d641d196512c7a0c7cb2c827880a7024c006875903da1c041d995ef2a5e43d41ae400d803a024c035800d00a61c041dc985307660cbc8ad95ef06fa07b487a80990a860d02029c06b003a014c43b826880a701ac00e87b2801b01ac32a846f001a1b643808052801b025c32a846f297601ac00e80c70bae003435890fd0b460b0a04bc65508de01ac00e86ff0b4a5024a3a8ec480d701ac04996c480d7024c8b78093012e0364096809b052a19540e9813b1df21af4074810f020a042c32c94951ea609f411c814300d605fc426800080d71bd438b914309ce1434393869f08221134a15806b09d605ec3c7840119923ba20bdc1c70fad050e0e9865501263be40828f530472525413e83830d7a1964087811d23862134911413b803a469c9a98e9b002a1cfa096d04522be04448fb40d98746003cab68a3b22f5026e0498e9e8007109c9ef83f3000502660c59105025a026a04bc093012e026498e842f29763a7a065c2451aae48949688a9b16c6009204dd17901e5025635f80db29ed00be2c18010803b46d41d1867b003a025432a86bd0c2e00548da401d803a06640178655166e45ec04ac253030d00be59b801d05ae06648d8917b030d007633d8093003a00bc04d80cb01b24c7425b948f0022025435d8617028605fc0bd8001082a128ca1f4095a63a024c8da865507463a7a049c3ab074e00040bf83df24ca004432c81a922c6044a00ac0930e9207e404981830162069404980150caa0b0c18a82c7287607e41018095015a1ccc2ba82a922564a92049c1f90caa069400a82c3058e027418a831d2876066c0bf80010322081400888ff027602b40fd83b1262205d406e8113088e024a0fdc0110aea2e9c154836906ea48f495291d507ce07ea102c2050aea0aa41ba81e92ae9081699481830eba08ea0c8c655034a0054161943b076e14c200ac1a5002a0edc1da94bb0dfe07e459b8283030500560d2819b071a00540668dbb03ea000411c81f90b86075429085dd0306210405891070e5e004200ac1f90306069432a8e3d047205fc0008011002a05d406e81130986172200ac1f90306069400a8381032202b47664203866e2afa0d2c1a5055e0a340bf8377002a000409d81bb036e1554099801102260e5c06e41fb83520faa0d2c1f9030606940088377002a15540fd81ba834b0a340fc8289002a19540c1800102fe09f408e82c9013a069408941fb851a0dcc144837705d602640cd81f9288609ac2aa8633015602b42a6830f05a210440f492530926125c1fc41a58b8a111c70994a0823b0acc124805b0239066e32a807d0275))) (q (ReplayFast.packedGroup 6 0x2d472182f88013000402e8039001246dc935922710f646ac91283d91ea61c541f48a348013000401280390a46020c004802f0076033638a817a8077566c01296f508363c12017c001093e4c2438a8d7b02c63c52004c001010604cc472805d031a00e429185210df207ac10381a3035e06c406b80e70e2a38346a2803b02460f3c82d80df005e002439b927f092a033206fc001148a00e429185210a1a0efc52a8ecb01be0a9c16590ac8247000401c871503d614341e982f70306102452840e780020174103818d0df23e8c38c8f151c563d1c51f8ca707a242f483b833d039a40d4bd6905281af000410381eb148a00e42918521004a1be406b8fa30e3202cc65380e52dce037c2cf8a5481af000410381eb11ca291401c85230a4214340a98009016629540728ecb01bd020e00088e500ba009401c85230a421be404187191c6a030c103815301660024245848d14aa142c74b80b98aba01da041c001004a00e438a8d8d0106039409880b38002062c01c40838002009401c87151b1a0f3402e8201040e0d944728a450a46148437c850d01ce5b9c52a8083024645448fe848b0a1605dc03b80d70aba40e4526408383d63ae4765915123ee002a02ec0010072148c012808300ba455c43d80b3000200e438a807b241a35ea059c001004a00e4291808300ba1c5409f83890a123ae202ec001004a00e402e80830e2a04fc6c6800106ca00e438a85230a4200948db926b244e48948b0877f0042034413180b303e20fa450140b3827e1e5c1c48e588107000409f80390df2143438c80831c6a489400080d50ae5020e000813f0072148c8ab887b241a030a02ec001027e009401c852300ba02e410493af018649ac059405d800204fc01c80250e2a020c02e8d8d000200e438a822d2e92123c0c5c5232419020e00080390a46020c43d93af000200e438a813f004a061c1c48eb8830f01ec6bd4083827e00940c384cf236e49ac91383d701060b040bf83771b8602d45088a17143a283c7188a20830f000401c8523096902e609f865500ba02e4ac480c303b60bfa0c2c0010df2156c2ae850b011e4f7c1a941838d6a0292059c0b307a505ee47a84b482f343340004177800209a40c986dd28b1059ec2f90e281af000436e91030c22516412e921325ae5032062c0d71e8210dc06240ff81fe0faa0aac4a921b10546048837c828b084c3368da28287054441a413b93ae0c1c4fc412f93ee15744f7412d971609445a3412b9a7a3f1413990548253068c10940ffa33210b407f411980024f3425a400d827e396a000c00d0001044e2cd8e4b2455042e0f480b08213342c768815f1cc9040e1f58437233103fe84b8f350a52424206cc0d91d2103ee04d923f002103c62e28e0681df4f94094815a81bb111c06e40e381220042062cf4721e614a487640899dde42840b381651a8a48747bc40679f7e10ec684404983ba02c2000c0010fa5009e27984e1010100060718001001a03ec1b6800d0002009c12281e12cf23f32013c525000300342ab80010572009c033820b018a09140f0802506da48449d980491cca04249238411035261d2013c55700020ae400680888003003400080270a1a038c03e81a10cad039e100815481c700340c340df80ee037c00840e187020dfc0f4832a81bf025404b925281bb1014996938f2db90336066909c81b7509c2bf40d9997610b4749406780ce0b540cb409f8eca1762033c13301b6027c07897171562148c033820b0aae0db406c409f8266082c06d809f2e2e037427591b7004a38d4078806706d90376291809f8416027c1eb97170dce082c2ab81b903c6519408288ed007248ba04fd7170dce04142ab820b28ca52a41d2809f11d9036ea5480db01ba48cc06f84b309620e7a06fc6e70a1a0b8c291800081bb52a464f40db8aae082c2dd812b0416155c2dd84b1096652a475640d987b2029408182bd0091035e6c18ea119dd0356777815d1ef1033685185291e6d032e8ea80f2819312247a540c78e0e007a017c077005e0042058c5270b1d02ae293845a8023152c008409b8a9e004204cc53d0021025e2c08010812b161400840938ade0042048c1850021023e2aa8010811b154c008407789960042035c12f069d019e06284c6809f0bb4320400f801e21ca014cbc50071007637c94dc801f0bbc15f400d801a0074290800f022605fc008969501b9003e00780290dfa013c32c93812d06060a027c00f00061d5c089800d02fe52fc0004029801e000c3ab8113003a1484253800d02fe00040fa865b03aa01ca00ec113001a05fc00780010b8a000c3ab84bd24ca003e00e8757001a003a00ec1130d3e000400680670039005ea0791972f3500562e586ef0b56111c26188592dca543c70f400f83f2060c0fc80ef0006033432a801500fa148406e800f0d52004400b837f06f605d4197910f01bd005e00a800f0d52004400181f901de195403e80dd0a4205fc00085c5019a09f400b80df0de20e3c19394ed22b1005e00a800f0d520044001865500fa0374290817f00021714066954302ea0234089400f802a195403e812502fe00042e28003019a11149bf802907ee0fbc2ad886724720df41bf954303ea1b6cbbe80df1fc61bc4a60400d82ee0a34007875703f200540c1911f2e860dfc24a951b02fa46c400680ab2929) (q (ReplayFast.packedGroup 6 0x50c04a8eb5026a002401285130b2204940fb93a31f2e20d410988210245049600480251482283403d8d77236e489c93588051c523fdc83a82a514f90256000800901ce005c012851302861c54092809501c646dc43d922724d605bc506880507d229f2092c0e701aa0094289808b0b2207dc9d1883510420494091c32f06fa05d409141258002002400b871504263e6a077c9110249022e004801701161c9c1a581e501dd022e0ae808b0122002407385910286009408580d32a661dfc2674123ad0a0242045c0090002050c0738591002e01cc012808b02de28348bb849f024505760ae814301ce164400b808b02d603520b7c1f1026a39620b5c009004a133c2c88339043a46dc7928ec71b5e496a0aec0090286039c2c8802502d6042c047815d274a00420aec009011e1644370966082171644393855d021605720b5c0092a664cec267415d80123adc789815d02be3e645d68d788287009400480e70a3a04cc0bb80e702de0e3428e813f02663b64047816b00ee00442ad859b028648aa0bcc0091b3e2b520b7c0e7004a147400480250266039c0b78ed902ef2b5452281f700f61e320b7c0d502d6550a04ac009012905ae048813e82cb002478c8a40828b244422e4129801204a2091cec702463e5a098d03504de09b46bd913320ed048e0b081651cb1039e0048001002e148401280e702621a7c0a28a450a2e292c091840b13f61fc40bf8a31064628d4181816a828b04c4073802500f6054c0a2416ba0ea1c5483b415380020c1c03d86a710da1edc3fb803f029201cc5408a3102fe1d943f841498a2e102c2214145804a2bf428b80e30246051450b4131804a04c45228073160601ec57e8145005660bc1228d12826300240128517024604c40a280e300f629440159664828b155c8d540e38002038c00b41318a2e27ec03d8a170816110c3fa88152486020a091c001031a04d409f85731d71039e0048a4115aa009456d851700f643e2071cd7b0e2a35da06ac00906ce005a039c0731421030e0049664802f1044843801701b50226acd8426802f002400080171ef2038c06a80c3011249b46a2807b299a1e94acd953301ce04542b390b909ce138c21385f321460044a85855d14a90456abc800081cf0004a668afb01aa038c0618d4500f6159c843840b14dd038e00094cd01c636ac85040e381aa13bc2089560802f03546a2816f02d24c248508e950cd6005a06ac001236e383443d8f79010a54f4913877f24d63a548438fcb01a2416c0b580d5044642844e884ef09d61d8c19c86fb2126428c27287ed0f5a0f74241841f23ae17841a0800681bf533400040d794aa2c8406b84b501be000407187151a8a01ec4e740e3830e273a06fc0091642035c25a91b710f60214913877f24d6037c13a830b1f7d037e0048f5330fa301206bc4a9171d03360048c0480af475402b4043800214342268715008633fc2168f7280cf0024122830b04ea0c8c03380b481770024ae940b580120914185827506463f02059c001096a0a6ca26409780123c2a04ac07b1481024e004836680e3000403d807119761c54663408d8a5a0002041c0010012148c37c808d00ee024c29b407f8012046c0a24073801247e2038c07b19950176acd841b21a500ee01d8047aa7a48943bf91611d223a5406980230852109c749403b80f632ea01cc55b0aba023c071402f80d232a40178079086e3dcc8428eeb211e422c24081c505ba165c2c4402f99ee34fc6518cd71cea011c0e28aee8053109c85c401789de42e2007c76519e90026000800f0e4600e429185210012128c012829b0caa10445768a43048a29fc3b2807b047a55048d58d0e801f000401c85230a42002425180250a1a290c5738aed00f6102c0078441141e1814014400f8002003c01c85230a4200242518aed15ce102c521800315ee1274286924310322054423883529aa4f3c00b8a7e805307c440e401783d600a2007c0010072148c29081490013000403f800f149600040048f5f001e291401c84eb081600bc0bf803b149a170c00b8a510faa01ccab38a54802f00040078a45081600e42918521004a1434328801713f6110434e8a42807700040048f5f005e05fc01c84ef09ca1be42e680f306d637240ad8715254a5092017c001001e29142058039001213ac27280250a1a5834a8084c31092004440d808f2f3627ea007c00100720024012852300f6003c0178fa313a21372017c0010072148c012800f00f61c542a2843c801f0004001802500f600e400484eb09de139401787150c2e15146a28d4900761ab45958b231a9a1ca4093800f1a7900ee00080390e2a1d942f4402f8002009403d80091f4627440178afd08222bb42028d60805f009403d84110eca3582004c00100ba009437c800900f600bc103887b00763e8c38c8d7b0166329c072848b091e05dc30782ab13c22b2201dc0010072148c37c87151a8a02cc245848d0912142c6a1807719d2069c08a84b4805f000402e80250072148c01d802f019a000401c802500ba00ec017949f001201ec29185210df214347d187191b1a04ccb568f0f107233741e5817909b202ec4f08d8515a22b043948ed91b06025404b917d00e100ee0008039236e0214337926b244e46ac91291610efe06dc1ec8723011e3d4c01180d101a63d2c38a86c306ee) (ReplayFast.packedGroup 6 0x1f6254850f13cd019e01a802d004203ba031c117067a154202bce0b00ad0176080810700c60a92018c031005a008488482910c91015e03e81cd01a600d402b842725460204359810500ba019c0678031004202940fe80b7144a474c14881ed2f8606b404c814e816f034c01a8057084e01f402e8003040a06e40a1834b144d01f60e680570c39019e069803500ae109c088807c80c710b4147405d896651ea02bc05d00c6075401a802d0042475402b837b0522195a02ec1a902860174102834b004200c403381411596009202ec0a7006a008420a81d500020174a2f406380c602dc06580310042075425a80df0696050408c8697055d032e053806304be008401a802d23b200c42e781d50352445407984f501964e5caac8035005a008402b8245026102de0318021006a00b48ec80a70062075403380e901a64a8c040814101962b2c06d806b0b7a02dc4ed818d00aa43447c490cf1e02045c49540b7819e00d4018802d004208340b780b6819713dc0cf406380ce032c08684f70126018a086d2a30102044408283830196029c08686e1005a00c401085cf03aa034412281312b825eb4124413181a603442fa82370d31043604081d5000212d2083c42b087234d2080cd3326b64192065c035004200b401885cf0352032a053c1a90389019e098803500ce22f40e6409594aa0094085852080cf00d40698131084e043c0ed81670e46019c0d1822a80cf07340b38723006a034c0988101021a043c083842703aa17ec95185e122a6025407480d10432019c14a833108b204ec114822701ea13dc124833903265ab40c680250ad22754741900b04fe1f0492c87ad0ece096c0538dee8277040408682890581019e0338245029604ea0d1c4f3033e024a0b3c1cd01a600d4098842703aa0254080810d021e041c2fd92a30706178403382450186052e470808b086a10ec6878ca51a6608fc68f413b94a25bd40aa8e1520ce409411f8fde8263043c083807c812b043c08381e100ba01f6951808080bb034c01a802d004222f496691d500d5015604a856700ba005c0b58095010a3b3c00b809300ba05ac02a809509c613bc09088391ff204c403e4121868a0ab203ec0252dea025409f818d002e024c19c807d010a356c78081631f1204a492d8f3e80bb015400b8277012a02140e285670102017404981a30be64b349a58425068601aa02ec095002e021413b805500fa07142b380810bf620e4090405580fa005c13b8095010a01540e2805d01021874001883901125ab407283e50346048615980db029501762b3809480ab005c04a805d02ce106c00b809500ba02140b584e702ce138c21380e50526034c27793df04ee024c09f813b0dbe0d8c00580c5024201540d58377284602947fc81e302620b04061413b8276005a0b3c3f307e204ee063809280bb005c0b5808500b901f60e3807c80bb059c02e407d8002025409d81d500fa068e0458a54827702142b38081027e566c2ab964b0b6d01f60d481c50bc2005c04288390ace020403e85f30bf61c8c97e826b0b6e04ec0138d7d1a46024c09f831305ba086c19c81a3068e33b4a9382b880fb01f409f426b9ab640940a5827104d6419a15dcc5b0315086e10c821b26de344a15cccdf08723c4209dc439206604ea15bcb8d15f9066e0cd81a48297356c0a590248337102c202819a856701ec6d58d768277005c7fc816b1fed0026004813a855f00247bb40e180120382029c00900a500061d3800085571f1c00042a98012104a025c00900950a9e0048b62845f08bc00041f3801207ca152c40100010a8e00489a88533141c00042978012524a147c51f00010a1e0049710850b00247694283a996000213cc0090921028e00480a28397072c00041ff83fe000213bc009241109d600483ac84df00243de426b80120aea131c00923290976004917e84b3002434d42578012488a00ec01d00010956abb800084a700245d2424d801228ca125c009174d0926004857484830024b3e423d80123a7a11dc0092db508ce004905084630024b31420f8012083a116c915000108ae22a8000844b3904000422390220002110c009131d08760049864842b00244d0421380122d82108c0092f49082e00497aa84135ce4000420780125afa102c0090531080e00495328403002492741fb801259820fcc0092cad07d6af5800083e30024aaa41e9801249ba0f2c009243d078e004874483c34a2400041ddaa0e00020edd487000107568c48000839b21f400041c78a4600020e2c71700010706389800083731bec00041ad8df200020d4c6f7000106960048ad483430024569419b80122d420ccc0091419065e00483bc83270024109419180122b720c7c00915c1062e0048a40830f002456d418380122b920bdc617000105de0048abc82df0024191416b8e2a00020aec7190001050e38d800081cf002453e40d589b62b1a058c5170049025620880011d7215cc751843908563314755839b1cfa025474596f504da39bc02880011d7215cc751843922c2331204ac0011d463ae42b9843924d63312045c0e7004a147400480e70116035404a8125004a2b540fb80730b221c9c7cb9533065e0df40be80910aba02c4877412580122b54039850d070a2a04197837d2e9a2b9c0ba809102fe15749a3409581ce035401285130116)))) (q (q (ReplayFast.packedGroup 6 0x13c1439473032601148db921d0416075c0de402f800a00a41a28349000e029c0278193035207b41bd837d0b9a0b7c31c84e32bc9001e00280a7009e064c10182870a1a06a40f58093005a0cbc0038133036204a490e80550662074c0529543070209bc34c834904fa0ad43068cdd0dba170452a8a51110a1974317885d149220ec01c859c800f0014027819301260cbc01681f904060a1c0038723011e069c017954327760e0415880ab00da0ba497f80c4800f0014053804f0326024c1978051005a07e4101828703520cc40e980a503f60a1434c817503ae060404885d1041600bc0558057029a00dc27180c70242170402d8cdd00be0ad41bd800501260d2c66e8239005a143402680d7000e14842b496a50215016e0028093065e07ec048802d09de298404a836280af0014049802d04c2183c1a6860080a306bc13c81b303f5001e4fe800704d6490c9f5881908c6211c2ee8aec809f071c053404d8822036c4ed90d2809305d47438090803f069400f8a36808f36ac03e89f0808b3374061403588222944b7a9428802f17cc2568016805b00b401a81e100060cbc1d981cb08d24d2c36e829f009e57d2009c013034100b6002803503c20d249a582f1027200b49cb8057145100d6002804503fe0d2401a84e1272d011600284e70bfa0a741a193968087000c1558220806b00141a480c1269500be10180488053024c0024021803e398451a401f85fa03ca00ed53d1d51006e14a8096802f0014040816b1331004e253818e800b001400983b3000a004c0dc81db272e13ac981400581be0012003c40b16d9001600282830035001600e81db002600a4208801304aa00140ed81b9002e489c280824521ca350469f90b90d5a1ae40338d4d1a62007c67b848501f20b4c27584e51a920d840e4947f0a66001c3f9987e802f10440028021005e0c146858fc91f8e48942148016805f19f406d8d3e804310440098255000a008469f90b91a165bd435986b900ce4fbc67b947f05860a9a010c67d0026489400b8085008e1484251877f01a24584010826510f649ac8db81b90c0a06dc53f874d00dd00a627784e300a1001600281db002606e401484e309de0112014c07528f1001625a8013005e001403a81db0372095435986ad0d7200d410e84ef09ca010ca11824505d2524407a80370f0a51fc03080e90051010e0ed84e500ea004c0dc83ed27dd00d600982550d721ab403a803500ce007c0658043085a159c02d8a9a803f004c39a801e808701e403d807500260ce40ed83a127de3b84026947f022e0f5416c80cb090a151c29d812b00864a8cb2f403580261cd40ed84e3018d00be03a81db002601fc27784e7005e4cccacd808904aa00940938a5505d21acc35c8e351d2e00d40848247059260c2044c07f03b600bc999959b09de01d499b8398805f076c03f84ef002e10dc0568eeb005e276ca68815f04060224748402f80fe076c2778075005e049a056c1db00fe13bc8908203015e009203fc075002601fc2168431002e0094056816302d21044775908d01b2055ca1196c91f8e12d435986b905920a9a057c0750ace38d2056c06700ea076c04cc411008501fe20881ce80cf076c00980bf03c9016e69f827320ad007e0dc805b003d01861228013037204f408e88e280b7004c6cc9475119500a60c984ff005101460dc8045865e0b32009c1db0026016c0e380452d8a056a022c05b00a206b40ae86b90026076c4e882830516071c10e84eb09de000c08f8d6522da4fbc06c8043004a29541c481690a426144022405b83b6004c277801313a251e2028c01303b60144277947903b6071c25a405193a2004a01dc08f03a500a60f98e52804702642d0401380260a0c06f801b896a0a6c00b40138046004c06f801b005200be01780c2806b02e40c2402f831a0a540e984112dea34fc017926d036a53444548e08805f3bac69f81591d2100a606f80130046006c0148007006a09141748d650caa074c97f802f0076590c85c403ba87a023c97f94910006037c24e916f2d8a4ccc06486ad032e03a4033911f23c6016c01d803d034e03fa01dce3513ea04bc4ef80dd13c900be97f818d24d200bc35c8114805f076c00b90b927be139ca9c84270406508c71a802e806b104406f80130046006c01493ef1be21ae400b86af0d6a097400190b9006a081c1258aa70842080c0a281db2172139c9ef8017000e063406f80ad19520184017812d111a076201ac1db09ce4f7c21383f30016191c12191b102fa040a014c26904ce03948b78035254600a200dc4b5002e00ec00d8006807700ec02880b709521e8c5bf405194a22e241288b448077128c25284b914a1008e00e801300a2000c91280172a7a4584010802304ce1dfc06880cf01a60814762842700760c947e484291f8d01468db805125321d0a01dc00703b6041419e822d08523bb2009c07f01be004c0938003007613fc057810704a2001c08688731b8a34b4095403b824e04fc01d82ae824f04fc0c98389042a394a03fc0df0506004e0c9807f0a4212a400b922500260092086d1b721fa489c673806f058261da083c195015e0e3c0cc88010349041683d842920f90406438821681e70c0c52840ef894e2bda074c007026e049c2f1955081971f2482c40b782aa12d400b40998a1e102c9e583c729dd) (q (ReplayFast.packedGroup 6 0x47d201ac2090b19004e377804d006a004a026c0290372018201ac20900b21482009c2090a4200d40fb81a5002606842028112806b14842ce8833107e441c3f387310cb219740bf80350322001c059403587920c1cbaf8a4c8067006cc3b4009841200a419780350012017c026852100665d349dd8057071a08e402781792432144c13a804903e1013e5258b232f4e061a019c52100520cbc0d68035001201346a98033148a062c52683870a2607dc37789fb06b2016a019c009006a1484014832f035a01340198aff04ea144c765805b03e100ce02f817f005a002427480351aa601340148033065e5abc81d8ebf04e204fc4028d84806b00b45958009005a2ccc5838517289e2bda004c02d009a017c004807b00a2003c02a400980520cbc52a8a4500120e341bd974d04fa05fc32e8a4b003b102cadb4009948a00a4525840b009e002401a8085003900d600380350ace3c12030c50d0389017e031802900c2009c02f818f16062944026807b0a2e01940b9878b0fca0f2417b81e9100a26ba032c18f03ee0824290406380520cbc02681ad160600b459e81eb03d20824290926100b5017e014818f160600b459e838d0412148402f81de80c300a4197804d272205fc0d68b03164e0714579850d01e101360268230809f42d42b38e9c809b05bc0d68245038a1434030807b009a01440d281870426013a030ca35148a292c051840b20da159c747405b811e02449dd805a80bf0cbc0a8918d02450176047832f00b701dc048809b062e03ea026c307009a021401e404d860e01c49358e8e808b0cbc02b828d27760cc46b295c52e3d00f603d82a4806f024404781ba806307dc45293a2803300c400c801f002e0232018c019002e178432c804d00b600c401b865100ba0914030803d060a018c02f804480c7091421c843307f500f632c85e10032013402d8031006e0184122851700c600f40b68439086639ac2b38fdc807b006402d804d006200dc28b80630cb2178403082450ca2017400b8045004e00bcc1e8d0d19e21afc394803d1a2d018e522982f15f900de00b85e103b900c602d804d0032005c2f08659006200dc3288305048a018c7f68061865e0182031c0170bc219642f18fa900bf51fc017875f0c9100de00b81dc8063006400b85e103ba016c026801900be1964328805d002e01ec2f0832f0062018401b85e31a4a00bc3af80bc80c3194400f8189029a1afc103842680bf016c061405da44a49ac35f405b8cb2006402680170bc25d349c980090ba5015e329828d05510136333817e808b341c2f18d108033199c0bf80290032178432c86510d7a0114013947f005e0c4432440458032088c32c85e1008a194435e86bb022200a40dc81c520721ca44ee8009009a142c36e9416809b19440ce86ba8033197c2f08727009a0062027c40b1fc900665288019164e2c0c03d840b009e014402acd61010a3aa2028c5672a7a332a027cb271606102c528801900f640242088a511fca35844028100809b197c52885e10e4e08e4122883905d2489c9e98e570a1a0134027900906622c9c581808f16b62bca027cccb1d5201ec4f9840b13cd01362f08d52808b194402286ba808f102c0d2404589164f7c21383f30c8d00b60168028800b0484002403981da001201bc299000900d62ca800480671c74002402f869a0012013c3490009007e0e08004802f05ac002400986960012003c0050012001c43d817b02d617842088017010217ec2f6801f005e00d4013803702de44bc14b82631fe20b8414a82cb0066578401c8d4f1a5635641408339067a0dbc66d403980d210ec86a90af2096432410f88930c5212043e2886505021f8c03c867107261f2a01bcd330876419a01ad0250876347a013c005003e001c0b5887b00121044040817b002e0b3c01a8d5b1ac603f43508a5104da343c41c8cbf004e353c2128036804f0014003887b0822002400f8d5b02f6005c6b1847b00d200bc0b580810bc20eec6af802706260f1466d81d102c2018a01bc005000e104443d801f107232fc0048d5b005e05ac040817b008e00140b5809302360d0c2ab806b118100d601780090876070c02a402f800a007c003816b10f6002420880810bf605ec00b8d5d204e00bc01a827120d100be002800702f621ec2088017003e05ac86d8009010217ec81382dd219e357407b806508f6178417b816f225e0a5c1318ff1209a0a5401990b1043e578486588930c521f1414087cb0fc60e4c338401f800a001c0b5887b0012104404085fb02f6005c01b801f005e10dc69c8d251b0205bc897829704c63fc41708295006634bcaf0821f1ae61bcc4018892805f007cb7a887b0012038c03d80da803f0014003817b006e002443d84350872015469b84d5225e022c15582b680130014003817b02d6043ca28887b081e104402e8037255e122425a8001095a44e424e802f0012007c196803914a2299c52a87f114d100e60d28307160500260028093000205ec0b58039016200146ae807b04e2002481383491f6900e60028093067200040128a550a2e430c7da90cb21b60d245789026806f5bd40cd83070d6e2e0a017c00702f6083c9574007814e001c2da82a2800f00140498005009e001c017828728e6064c12281a704060cbc1be8381069201b4022402f814a00bc0028007048a) (ReplayFast.packedGroup 6 0x94c009800f000a196470289af1eb63734122401382f6001c912926b244e1b043038796801f00040058b23000e341419782a08003003c29081c70026002c593801b00020bf40078521003a002c543802500f600ac50b9515027e0102000c00f0a4200042f0801d0016005459580190042009403d802320f20a94356953d0c9e41d4834842920e1008e3578022802b004c00785210002178400e8b3d0032009403d80150422008e9358d80802b41e41f182a48027008c34f801b060e003c290800100162cac0098385158e00545434023801e1484000800b00322caa009c01904a2004a007c5e10016003c00b861d00062cac37780190045004e1c780128047002c0018b2b0b220074129805306b200ec11d400f8016009403d8aed0822003c2518d61244a434a010c01d0016071487b81b92f3e035481b401d801602c457e4015808a0bca009d59f0cca225c365877a8017006c01680230816002c00085210a1e0052005c0230816006c0168013003a002c0108009002e02d41858a912de610ec01f402d803a002c1184013803a002c118801b00460074005816f0042002400b80130816006c1c280970aae104446b90688027006c011801d001600841c2809714fe00cc119802d0062004a019d3f729ae1e42016c01d0012005c003801b0b7e12740a9802480470904005c023003a00b458181e915e61034005817f0ca6021c19685210aba00cc01a8b2f0062046404540358dde2a54ac540338cb20064baf8b2e80172c0c579840d2a022124407800b286a001c01884712dba027401b40318012005c003849d0f560a6a005cb0315e61034a808841220e1c9c00d94e72b6e567c8b1844504fa2b34005809128160382016c7650046006c018817f01520cb4016852080631974a8094d7248900b600d8307003a00b4421886b09521a9a016c5d92a02177c2e0817f04720a3402540238eca00b4012801d160e002400b807b0a2e03344028030803b000c00e8033160e2ccc20585c3006a009428b8ab900062c1c921979b004500d60018033160e102c00d8a9103ce00fa019c01d0036009403d8033008e2a0457f80351ba1011e0198029004a01ec00e801b0816145c01f8a890b861bbc00c85d9004a2104424910710361cb4921979b071a0dc4501403fa9aa00d66b5803e80670074019802515fe102c28b8aff003607c49e5803b05c620d40508520806700cc1c680190dde00a4012807b0372006c1e1867d006a102c28b958b279621243c387f5112a206c0b8843f0e56135c0a3841d0ab6235201ac07303a6550c2088765034e33e2019c0190b86518c44a8843013d008e01d8a20803b05ec104822f02f6001c00d8521047a00940fb807b0cfa340a00dc187003a0694126840b048a3b0c00d818b034a102c00e80e7049a177c421886b10961eec122817b031e05bc180822504f610ec353401b8322006c01681828037170c0c581a508160074073824d0bbe212c3dd884910361fec4208831048a1bbc00c85e50bce10741278025003601ec28b814904f6490c24e82f7011e008c8d58d188047005c7f0953d05b500760168183030e007401a822f032200640238033002e062c01181a48067061c1178191034a07340278819108e1e440d0401d830e00740c181a502fe102ca80884310d600cc405818e8067061c0bf818b034a102ca8088491036013c0ea819104020134011c033004a1abc9358022809f0694286924300760664bcd8024809b061c0c581a508161954a8088491036210441885c52dd205dc0dc81c5004a1434bcd80a52486023c0cc401d8316069417b8187003a0644012803503aa05ec11786550a1a1b0c0bf849d081601ecb6a9500806b061c0c1802503160694004818f002e102c03d8517006a05fc32980eb006100d60d2818708161fc425281a0803b0bdc00e818f006719540c3818b034a009401986c3244a102c03d84111ac100ce01281870316069400b840b00f6145c33e80318822357200ec69f0039008e03d85171b0100762f0861d00110046528801114aa292c522803300021484522850f00021484522818b002b4f2c41a84a900450046004801d146a29140c58a51002e00c45258015000e102c00f8011078e10447c5401f8162291200aca45003e293400c8035071a0594ba6817f1486005402e8082806b29143c98033881a290a018c52114965c140184011948a004435290df148500c6528801d146a00c4019801112ee290a019c3c7031500c65228a4321be369a00ec3850315004600c8a4d0cb2197411a4009804a00a41048521005a00240fb818f006a060a004c009005a2c1c58182090a4206b4008838d095204940e2400984121484289800900220e34016832f06f60df40248183003a0a34af1401d801200441c6832f02a200b410485210a260df4024817502fe2cac31a8af6801300441c68009005a0654039811b00660cbc9c8837b02fe09f432e801d2a290046104801114a201ec0188521031e07dc5818513016500c60168b3d000e096443d8b2f00323612008c009041214840088073071204d42898199060e12a40184011805a08242908011017600d62548013896a022a008c02d041214840088b0703062954289830701de00c2008c00904121484099804d002600d4496922b0116023c03b855b00220d4c5f681bf050e))) (q (q (ReplayFast.packedGroup 3 0xacc012400f804a00140048017003a006c0058b27060e103c01e40058002002c00d8b23000e07540128005001e1484009809903de285c2ab81d30475004e00580011646003c2908007236e02149ae8256801f0014012807b0002002c591817b000e094c0078013002a38fc35889ae802b49ac9138796802700040058b23004a01ec002800f04a600a40bd803900062cac00e85ff004e0df4063817509820d5403b400f8016094c0008b23005205ec01c802500062cac57e801d003607d4307802f004e18042ad833b106e1e240b9951500920df2002c02500f600a4000800b164607540bd8007124e082427184250a42) (ReplayFast.packedGroup 2 0x452285210a1e000c52a8a4b081600ec2ae96a90946290a000c00f244a003c00d800500162c9c1838009002e007400085210952022c83a804316550006002800b00022c8c0038009002e0052007c0050016000459180070012005c0078013002b16fc2ab82568027003c005800500122c9c00b85210952)) (q (ReplayFast.packedGroup 1 0x292c00182e30575000e0008005002e006c29081f7000e000c0c98389001900260008010800b082400240078002030a002c0010186000400482bb0007) (ReplayFast.packedGroup 0 0x2007c01280010012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41278 : (runProg 6 (evenMask 217) (s41278,get4 s41278 0) p41278).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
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
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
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
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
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
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h36 h52 h64 h76 h84 h90 h93 h100 h102 h106 h107 h114 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s41278 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3665,(R Z7578 u28 28),(R u1 Z3 1)⟩,⟨Z787,(R Z4919 u84 84),Z787,Z787⟩,⟨(R u36 Z1715 36),Z6158,(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨Z2655,Z6984,Z2655,Z2655⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3859,(R (R Z7739 u28 28) u52 52),(R (R Z189 u76 76) u100 100)⟩,⟨Z1046,(R (R (R Z5198 u26 26) u90 90) u106 106),Z1046,Z1046⟩,⟨(R u7 Z1993 7),Z6642,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2859,Z7107,Z2859,Z2859⟩⟩,⟨⟨(R u71 Z362 71),Z4227,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1195,(R (R (R Z5378 u26 26) u90 90) u106 106),Z1195,Z1195⟩,⟨(R u107 Z2236 107),Z6790,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u121 Z3057 121),Z7267,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u93 Z631 93),Z4639,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5736 u102 102),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u107 Z2438 107),Z6880,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3427,Z7454,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3735,(R Z7603 u52 52),(R u65 Z22 65)⟩,⟨(R u1 Z825 1),(R (R Z4951 u26 26) u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u107 Z1802 107),Z6318,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R (R Z2717 u84 84) u100 100),Z7022,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩⟩,⟨⟨Z268,Z3915,(R Z7759 u28 28),Z268⟩,⟨(R u30 Z1084 30),(R Z5273 u106 106),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u36 Z2036 36),Z6716,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2888,Z7146,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4286 u26 26) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1229 u84 84),(R (R Z5402 u26 26) u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u36 Z2262 36),Z6811,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨(R u126 Z3205 126),Z7300,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z674 u46 46),(R (R Z4733 u76 76) u84 84),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u93 Z1582 93),(R Z5779 u106 106),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6897,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3471,Z7493,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3775,Z7639,(R u1 Z39 1)⟩,⟨(R Z889 u26 26),(R (R (R Z5075 u26 26) u84 84) u90 90),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R (R u36 Z1843 36) u52 52),Z6434,(R (R u36 Z1843 36) u52 52),(R (R u36 Z1843 36) u52 52)⟩,⟨Z2758,Z7054,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4010 u76 76) u106 106),Z7798,(R u7 Z312 7)⟩,⟨(R Z1123 u94 94),(R (R (R Z5317 u26 26) u90 90) u106 106),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2083,Z6741,Z2083,Z2083⟩,⟨(R Z2929 u128 128),Z7188,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),Z4343,(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R Z1363 u28 28),Z5442,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2332,(R Z6841 u28 28),Z2332,Z2332⟩,⟨(R Z3263 u125 125),(R Z7375 u52 52),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z705,(R (R (R Z4791 u26 26) u76 76) u90 90),Z705,Z705⟩,⟨(R u30 Z1608 30),Z5866,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2507,Z6926,Z2507,Z2507⟩,⟨Z3521,Z7518,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z87,Z3822,(R Z7696 u28 28),Z87⟩,⟨Z961,(R (R Z5145 u84 84) u102 102),Z961,Z961⟩,⟨Z1925,(R Z6558 u28 28),Z1925,Z1925⟩,⟨Z2831,Z7083,Z2831,Z2831⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4126 u26 26) u84 84) u90 90),Z7823,(R u71 Z330 71)⟩,⟨(R u71 Z1158 71),(R (R Z5349 u26 26) u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 Z2216 107),Z6760,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u121 Z2963 121),(R Z7238 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z550,(R Z4527 u102 102),Z550,Z550⟩,⟨Z1391,Z5633,Z1391,Z1391⟩,⟨Z2409,(R Z6861 u52 52),Z2409,Z2409⟩,⟨Z3373,Z7416,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4856 u76 76) u102 102),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1672 1),Z6006,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2613,Z6952,Z2613,Z2613⟩,⟨Z3612,Z7542,Z3612,Z3612⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3672,(R Z7586 u52 52),(R u1 Z9 1)⟩,⟨Z799,(R Z4931 u114 114),Z799,Z799⟩,⟨(R u36 Z1725 36),(R Z6194 u28 28),(R u36 Z1725 36),(R u36 Z1725 36)⟩,⟨Z2659,(R Z6993 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z3863,(R Z7744 u28 28),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R u93 Z1054 93),(R (R Z5203 u26 26) u90 90),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u71 Z2007 71),(R Z6666 u52 52),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2864,Z7121,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z366 71),Z4252,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1201,(R (R Z5390 u26 26) u90 90),Z1201,Z1201⟩,⟨(R u107 Z2240 107),Z6795,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3071,Z7274,Z3071,Z3071⟩⟩,⟨⟨(R u93 Z644 93),Z4659,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5744 u102 102),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2443,Z6885,Z2443,Z2443⟩,⟨Z3434,Z7463,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3750,Z7609,(R u65 Z27 65)⟩,⟨(R u65 Z845 65),Z4988,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1819 36),(R Z6342 u52 52),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2735,Z7027,Z2735,Z2735⟩⟩,⟨⟨Z285,(R (R Z3978 u76 76) u84 84),(R (R Z7766 u28 28) u52 52),Z285⟩,⟨(R u30 Z1093 30),(R Z5286 u114 114),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u36 Z2047 36),Z6725,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2905,(R Z7150 u52 52),Z2905,Z2905⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4295 u26 26) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1233 u84 84),(R (R (R Z5406 u26 26) u90 90) u114 114),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2310,(R Z6819 u28 28),Z2310,Z2310⟩,⟨Z3231,(R Z7322 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z683,(R Z4746 u76 76),Z683,Z683⟩,⟨Z1586,(R Z5784 u106 106),Z1586,Z1586⟩,⟨Z2485,Z6903,Z2485,Z2485⟩,⟨Z3498,Z7497,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3782,Z7660,(R u1 Z44 1)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z5081 u26 26) u84 84) u90 90),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1893,(R Z6494 u28 28),Z1893,Z1893⟩,⟨(R Z2767 u125 125),Z7061,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4026 u76 76) u114 114),Z7803,(R u7 Z317 7)⟩,⟨(R Z1128 u94 94),(R (R Z5322 u26 26) u90 90),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 Z2102 57),Z6745,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2945 57),Z7198,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z499,Z4359,Z499,Z499⟩,⟨Z1372,Z5491,Z1372,Z1372⟩,⟨(R Z2342 u125 125),(R Z6845 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3323,Z7398,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4795 u26 26) u76 76) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5872,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u57 Z2516 57),Z6933,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3545,(R Z7524 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3826,Z7708,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z968 u84 84),(R (R Z5153 u84 84) u106 106),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6582,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2842,Z7087,Z2842,Z2842⟩⟩,⟨⟨Z334,(R Z4131 u84 84),Z7829,Z334⟩,⟨(R u71 Z1167 71),(R (R (R Z5365 u26 26) u90 90) u102 102),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2221 107),(R Z6769 u28 28),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u57 Z3019 57),(R Z7246 u52 52),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z557,(R Z4543 u102 102),Z557,Z557⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5640 u114 114),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2424 u43 43),Z6865,(R Z2424 u43 43),(R Z2424 u43 43)⟩,⟨Z3380,Z7436,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4866 u76 76) u106 106),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1692 65),(R Z6022 u52 52),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2637 u52 52),Z6958,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3620,Z7546,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3696,(R Z7590 u28 28),(R u1 Z14 1)⟩,⟨(R Z806 u76 76),(R (R (R Z4942 u26 26) u90 90) u106 106),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R (R (R (R Z1759 u100 100) u102 102) u106 106) u114 114),Z6214,(R (R (R (R Z1759 u100 100) u102 102) u106 106) u114 114),(R (R (R (R Z1759 u100 100) u102 102) u106 106) u114 114)⟩,⟨Z2663,Z7003,Z2663,Z2663⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3880,(R Z7748 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u93 Z1067 93),(R (R Z5207 u26 26) u90 90),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u71 Z2016 71),Z6690,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2869,(R Z7129 u28 28),Z2869,Z2869⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4269 u26 26) u90 90) u102 102),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1207,(R (R Z5394 u26 26) u90 90),Z1207,Z1207⟩,⟨Z2254,Z6799,Z2254,Z2254⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7283,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z654,Z4667,Z654,Z654⟩,⟨Z1563,(R (R Z5762 u106 106) u114 114),Z1563,Z1563⟩,⟨Z2454,Z6889,Z2454,Z2454⟩,⟨Z3445,Z7469,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3757,(R Z7616 u52 52),(R u65 Z31 65)⟩,⟨(R u65 Z853 65),Z5037,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z1825 36),Z6374,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7040,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R Z295 u102 102),(R (R (R Z3985 u26 26) u76 76) u90 90),Z7772,(R Z295 u102 102)⟩,⟨Z1106,Z5296,Z1106,Z1106⟩,⟨Z2064,Z6732,Z2064,Z2064⟩,⟨Z2914,(R Z7156 u52 52),Z2914,Z2914⟩⟩,⟨⟨Z436,(R (R Z4300 u26 26) u90 90),Z436,Z436⟩,⟨(R u121 Z1276 121),(R (R Z5410 u26 26) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6829 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7347,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z691,(R (R Z4761 u76 76) u84 84),Z691,Z691⟩,⟨(R u93 Z1591 93),(R Z5840 u114 114),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2493,Z6911,Z2493,Z2493⟩,⟨Z3505,(R Z7502 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3787,(R Z7671 u52 52),(R u65 Z64 65)⟩,⟨Z926,(R (R (R Z5085 u26 26) u84 84) u90 90),Z926,Z926⟩,⟨Z1909,Z6522,Z1909,Z1909⟩,⟨(R u126 Z2800 126),Z7069,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4038 u76 76),Z7809,(R u71 Z321 71)⟩,⟨(R u7 Z1137 7),(R (R Z5326 u26 26) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2126 121),Z6750,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2951 121),(R Z7205 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z518 u43 43),Z4443,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1377,(R (R Z5602 u102 102) u114 114),Z1377,Z1377⟩,⟨(R Z2347 u125 125),Z6849,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3337,Z7404,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4832 u76 76) u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1649,Z5966,Z1649,Z1649⟩,⟨(R u121 Z2548 121),Z6939,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3575,(R (R Z7529 u28 28) u52 52),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3830,Z7714,(R u71 (R u65 Z126 65) 71)⟩,⟨Z976,(R Z5174 u84 84),Z976,Z976⟩,⟨(R (R Z1950 u46 46) u54 54),Z6606,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2851,Z7091,Z2851,Z2851⟩⟩,⟨⟨(R u7 Z338 7),(R Z4172 u84 84),(R Z7844 u52 52),(R u7 Z338 7)⟩,⟨(R u71 Z1174 71),(R (R (R Z5369 u26 26) u90 90) u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2225 107),Z6779,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u57 Z3031 57),(R Z7253 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z571 u28 28),(R (R Z4566 u106 106) u114 114),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z5711 u102 102) u106 106) u114 114),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2429,Z6869,Z2429,Z2429⟩,⟨Z3386,(R Z7442 u52 52),Z3386,Z3386⟩⟩,⟨⟨Z771,(R Z4886 u76 76),Z771,Z771⟩,⟨(R u65 Z1700 65),(R Z6094 u52 52),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2644,(R Z6969 u52 52),Z2644,Z2644⟩,⟨Z3649,(R Z7550 u52 52),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3712,(R Z7594 u28 28),(R u1 Z18 1)⟩,⟨Z811,(R (R Z4947 u26 26) u90 90),Z811,Z811⟩,⟨(R (R (R Z1763 u102 102) u106 106) u114 114),Z6230,(R (R (R Z1763 u102 102) u106 106) u114 114),(R (R (R Z1763 u102 102) u106 106) u114 114)⟩,⟨(R (R Z2713 u100 100) u114 114),(R Z7014 u52 52),(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3884,(R (R Z7752 u28 28) u52 52),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u30 Z1078 30),(R Z5260 u102 102),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u71 Z2022 71),Z6706,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2875,(R (R Z7135 u28 28) u52 52),Z2875,Z2875⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4275 u26 26) u90 90) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1222,(R (R Z5398 u26 26) u90 90),Z1222,Z1222⟩,⟨Z2258,(R Z6804 u52 52),Z2258,Z2258⟩,⟨(R Z3119 u128 128),Z7294,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z663,Z4702,Z663,Z663⟩,⟨Z1578,(R (R Z5775 u106 106) u114 114),Z1578,Z1578⟩,⟨Z2472,Z6893,Z2472,Z2472⟩,⟨Z3452,Z7480,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z35,Z3761,(R Z7630 u52 52),Z35⟩,⟨Z864,(R Z5069 u84 84),Z864,Z864⟩,⟨(R u36 Z1833 36),(R Z6410 u28 28),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2749,Z7045,Z2749,Z2749⟩⟩,⟨⟨(R u7 Z304 7),(R Z3998 u76 76),Z7778,(R u7 Z304 7)⟩,⟨Z1114,Z5310,Z1114,Z1114⟩,⟨(R (R Z2079 u100 100) u102 102),Z6737,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z2923,(R Z7165 u52 52),Z2923,Z2923⟩⟩,⟨⟨Z462,(R (R Z4308 u26 26) u90 90),Z462,Z462⟩,⟨Z1341,(R (R Z5414 u26 26) u90 90),Z1341,Z1341⟩,⟨Z2325,Z6835,Z2325,Z2325⟩,⟨(R (R Z3258 u125 125) u128 128),(R (R Z7360 u28 28) u52 52),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R Z701 u94 94),(R (R (R Z4784 u26 26) u76 76) u90 90),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1597,(R Z5854 u114 114),Z1597,Z1597⟩,⟨(R Z2503 u128 128),Z6920,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3512,(R Z7512 u28 28),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3805,(R Z7690 u28 28),(R u65 Z68 65)⟩,⟨Z942,(R Z5126 u84 84),Z942,Z942⟩,⟨(R Z1920 u102 102),(R Z6542 u28 28),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2825,Z7077,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4059 u26 26) u90 90),(R Z7813 u52 52),(R u71 Z326 71)⟩,⟨(R u7 Z1145 7),(R (R Z5345 u26 26) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6755,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z2956 121),Z7220,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u107 Z538 107),Z4467,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1386,(R Z5615 u106 106),Z1386,Z1386⟩,⟨(R (R Z2396 u102 102) u106 106),Z6857,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3353,Z7410,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4849 u76 76) u102 102) u106 106),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5986,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6946,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3608,Z7536,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3837,Z7729,(R u36 Z160 36)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z5191 u84 84),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u7 Z1986 7),(R Z6622 u52 52),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2855,Z7099,Z2855,Z2855⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4192 u26 26) u90 90),(R Z7852 u52 52),(R u7 Z342 7)⟩,⟨Z1187,(R (R (R Z5374 u26 26) u90 90) u106 106),Z1187,Z1187⟩,⟨(R u107 Z2232 107),Z6785,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7261,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z621,(R Z4585 u106 106),Z621,Z621⟩,⟨(R u93 Z1490 93),(R (R Z5715 u102 102) u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u107 Z2433 107),Z6875,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3415,(R Z7448 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z779,(R Z4902 u76 76),Z779,Z779⟩,⟨Z1706,(R Z6130 u28 28),Z1706,Z1706⟩,⟨Z2648,Z6978,Z2648,Z2648⟩,⟨Z3656,(R Z7559 u52 52),Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3668,Z7580,(R u1 Z4 1)⟩,⟨Z788,(R (R Z4921 u26 26) u90 90),Z788,Z788⟩,⟨Z1718,(R Z6162 u52 52),Z1718,Z1718⟩,⟨Z2656,Z6986,Z2656,Z2656⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3860,(R Z7741 u28 28),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1049 u29 29),(R (R Z5200 u26 26) u90 90),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u7 Z1995 7),(R Z6646 u52 52),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2860,Z7114,Z2860,Z2860⟩⟩,⟨⟨(R u71 Z363 71),Z4236,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1197,(R (R (R Z5379 u26 26) u90 90) u106 106),Z1197,Z1197⟩,⟨(R u107 Z2237 107),(R Z6791 u52 52),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7268,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z632,Z4647,Z632,Z632⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5740 u102 102) u114 114),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u107 Z2439 107),(R Z6881 u52 52),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3428,(R Z7459 u52 52),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3737,Z7605,(R u65 Z23 65)⟩,⟨(R u1 Z827 1),Z4959,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u107 Z1805 107),Z6322,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R (R Z2718 u84 84) u100 100) u114 114),Z7023,(R (R (R Z2718 u84 84) u100 100) u114 114),(R (R (R Z2718 u84 84) u100 100) u114 114)⟩⟩,⟨⟨Z269,(R Z3931 u102 102),(R Z7760 u28 28),Z269⟩,⟨(R u30 Z1087 30),(R Z5274 u106 106),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u36 Z2041 36),(R Z6721 u28 28),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7147,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4288 u26 26) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1230 u84 84),(R (R (R Z5403 u26 26) u90 90) u114 114),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u107 Z2274 107),Z6813,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u126 Z3207 126),Z7301,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z679,(R (R (R Z4735 u26 26) u76 76) u90 90),Z679,Z679⟩,⟨(R u93 Z1583 93),(R Z5780 u106 106),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2481,Z6898,Z2481,Z2481⟩,⟨Z3472,Z7494,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3776,(R Z7641 u52 52),(R u1 Z40 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R (R Z5077 u26 26) u84 84) u90 90) u102 102),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R u36 Z1844 36) u52 52),Z6438,(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨Z2761,Z7055,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z314 7),(R Z4018 u76 76),Z7799,(R u7 Z314 7)⟩,⟨(R Z1124 u94 94),(R (R Z5319 u26 26) u90 90),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 Z2089 57),Z6742,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2930 u128 128),(R Z7192 u28 28),(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4347 u114 114),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1368,(R Z5457 u102 102),Z1368,Z1368⟩,⟨Z2334,(R Z6842 u28 28),Z2334,Z2334⟩,⟨Z3317,Z7378,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4792 u26 26) u76 76) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u30 Z1609 30),Z5868,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R u57 Z2509 57),Z6927,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3524,(R Z7520 u52 52),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z88,Z3823,Z7698,Z88⟩,⟨(R Z964 u84 84),(R (R Z5146 u84 84) u102 102),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1928,(R (R Z6562 u28 28) u52 52),Z1928,Z1928⟩,⟨Z2833,Z7084,Z2833,Z2833⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4127 u26 26) u84 84) u90 90),(R Z7825 u52 52),(R u71 Z331 71)⟩,⟨(R u71 Z1161 71),(R (R Z5350 u26 26) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 Z2217 107),(R Z6762 u52 52),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7240,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z551,(R (R Z4530 u102 102) u114 114),Z551,Z551⟩,⟨Z1393,Z5635,Z1393,Z1393⟩,⟨Z2411,Z6862,Z2411,Z2411⟩,⟨Z3375,Z7419,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4862 u76 76) u106 106) u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1674 1),Z6010,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2632,Z6954,Z2632,Z2632⟩,⟨Z3613,Z7543,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3674,Z7587,(R u1 Z10 1)⟩,⟨Z800,(R (R Z4937 u26 26) u90 90),Z800,Z800⟩,⟨(R u36 Z1726 36),Z6198,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2660,(R Z6995 u28 28),Z2660,Z2660⟩⟩,⟨⟨Z194,Z3866,(R Z7745 u28 28),Z194⟩,⟨Z1056,(R (R Z5204 u26 26) u90 90),Z1056,Z1056⟩,⟨(R u71 Z2010 71),Z6674,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2865,Z7123,Z2865,Z2865⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4255 u26 26) u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1203,(R (R (R Z5391 u26 26) u90 90) u114 114),Z1203,Z1203⟩,⟨(R u107 Z2241 107),(R Z6796 u28 28),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7275,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z647,Z4662,Z647,Z647⟩,⟨(R u30 (R (R Z1521 u26 26) u29 29) 30),(R Z5746 u102 102),(R u30 (R (R Z1521 u26 26) u29 29) 30),(R u30 (R (R Z1521 u26 26) u29 29) 30)⟩,⟨(R u107 Z2444 107),Z6886,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3437,Z7464,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3752,(R Z7610 u52 52),(R u65 Z28 65)⟩,⟨(R u65 Z847 65),(R Z5007 u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1820 36),(R Z6362 u28 28),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2738,(R Z7029 u52 52),Z2738,Z2738⟩⟩,⟨⟨Z287,(R (R Z3979 u76 76) u84 84),(R (R Z7768 u28 28) u52 52),Z287⟩,⟨(R Z1099 u54 54),Z5288,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u36 Z2048 36),Z6726,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2908,Z7153,Z2908,Z2908⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4297 u26 26) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1234 u84 84),(R (R (R Z5407 u26 26) u90 90) u114 114),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6821,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7337,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z685,(R Z4748 u76 76),Z685,Z685⟩,⟨Z1588,(R Z5785 u106 106),Z1588,Z1588⟩,⟨Z2487,Z6905,Z2487,Z2487⟩,⟨Z3500,Z7498,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3783,Z7662,(R u1 Z45 1)⟩,⟨(R (R Z915 u90 90) u114 114),(R (R (R (R Z5082 u26 26) u84 84) u90 90) u114 114),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1894,Z6502,Z1894,Z1894⟩,⟨(R Z2769 u125 125),Z7063,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4030 u76 76),Z7804,(R u71 Z318 71)⟩,⟨Z1129,(R (R Z5323 u26 26) u90 90),Z1129,Z1129⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6746 u52 52),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u57 Z2946 57),(R Z7200 u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z514,(R Z4427 u102 102),Z514,Z514⟩,⟨Z1373,(R Z5498 u114 114),Z1373,Z1373⟩,⟨(R Z2344 u125 125),(R (R Z6846 u28 28) u52 52),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3326,Z7400,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4796 u26 26) u76 76) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1637,Z5954,Z1637,Z1637⟩,⟨(R u57 Z2518 57),Z6934,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3546,(R Z7526 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3827,Z7709,(R u7 (R u1 Z101 1) 7)⟩,⟨Z969,(R (R Z5156 u84 84) u106 106),Z969,Z969⟩,⟨(R Z1947 u54 54),Z6586,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨Z2848,Z7088,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z335 7),(R Z4138 u84 84),(R Z7830 u52 52),(R u7 Z335 7)⟩,⟨(R u71 Z1169 71),(R (R (R Z5366 u26 26) u90 90) u102 102),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 Z2222 107),Z6772,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u57 Z3020 57),(R Z7249 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z559,(R Z4548 u102 102),Z559,Z559⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5642 u114 114),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R Z2426 u43 43),Z6866,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3382,Z7437,Z3382,Z3382⟩⟩,⟨⟨Z758,(R (R Z4867 u76 76) u106 106),Z758,Z758⟩,⟨(R u65 Z1694 65),Z6026,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2640,(R Z6961 u28 28),Z2640,Z2640⟩,⟨Z3644,Z7547,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3707,(R Z7591 u28 28),(R u1 Z15 1)⟩,⟨(R Z807 u76 76),(R (R Z4944 u26 26) u90 90),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),Z6218,(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,⟨Z2664,Z7009,Z2664,Z2664⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3881,(R Z7749 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1072,(R Z5212 u106 106),Z1072,Z1072⟩,⟨(R u71 Z2018 71),(R Z6694 u52 52),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2872,(R Z7130 u28 28),Z2872,Z2872⟩⟩,⟨⟨Z386,(R (R (R Z4271 u26 26) u90 90) u102 102),Z386,Z386⟩,⟨Z1210,(R (R Z5395 u26 26) u90 90),Z1210,Z1210⟩,⟨Z2255,Z6801,Z2255,Z2255⟩,⟨Z3106,Z7284,Z3106,Z3106⟩⟩,⟨⟨Z657,Z4668,Z657,Z657⟩,⟨Z1572,(R Z5766 u106 106),Z1572,Z1572⟩,⟨Z2459,Z6890,Z2459,Z2459⟩,⟨Z3446,Z7470,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3758,Z7623,(R u65 Z32 65)⟩,⟨(R u65 Z854 65),Z5039,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1827 36),Z6386,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7042,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R Z296 u102 102),(R (R (R Z3986 u26 26) u76 76) u90 90),Z7773,(R Z296 u102 102)⟩,⟨Z1108,(R Z5300 u114 114),Z1108,Z1108⟩,⟨Z2076,Z6733,Z2076,Z2076⟩,⟨Z2916,Z7158,Z2916,Z2916⟩⟩,⟨⟨Z440,(R (R Z4303 u26 26) u90 90),Z440,Z440⟩,⟨(R u121 Z1277 121),(R (R Z5411 u26 26) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2321 u61 61),Z6831,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3255,(R Z7354 u28 28),Z3255,Z3255⟩⟩,⟨⟨Z693,(R (R (R Z4768 u26 26) u76 76) u90 90),Z693,Z693⟩,⟨(R u93 Z1592 93),(R Z5842 u114 114),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2495,Z6912,Z2495,Z2495⟩,⟨Z3506,Z7504,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3789,(R Z7680 u52 52),(R u65 Z65 65)⟩,⟨Z935,(R (R (R Z5086 u26 26) u84 84) u90 90),Z935,Z935⟩,⟨Z1911,(R Z6526 u52 52),Z1911,Z1911⟩,⟨(R u126 Z2807 126),(R Z7072 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4042 u76 76),(R Z7810 u52 52),(R u71 Z322 71)⟩,⟨(R u7 Z1139 7),(R (R (R Z5341 u26 26) u90 90) u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2128 121),Z6751,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2952 121),Z7211,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4445 u114 114),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1381,(R Z5607 u102 102),Z1381,Z1381⟩,⟨(R u126 Z2377 126),Z6852,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3341,Z7407,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z723 7),(R Z4833 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5970,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u121 Z2550 121),Z6940,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3577,(R Z7530 u28 28),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3831,(R Z7716 u52 52),(R u71 (R u65 Z127 65) 71)⟩,⟨Z982,(R Z5175 u84 84),Z982,Z982⟩,⟨Z1977,Z6610,Z1977,Z1977⟩,⟨Z2852,Z7094,Z2852,Z2852⟩⟩,⟨⟨(R u7 Z339 7),(R Z4176 u84 84),(R Z7846 u52 52),(R u7 Z339 7)⟩,⟨(R u71 Z1175 71),(R (R (R Z5370 u26 26) u90 90) u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 Z2226 107),Z6780,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u57 Z3033 57),(R Z7254 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z572 u28 28),(R Z4572 u106 106),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u93 Z1484 93),(R (R Z5712 u102 102) u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2430,Z6870,Z2430,Z2430⟩,⟨Z3388,(R Z7445 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z774,(R (R Z4891 u76 76) u114 114),Z774,Z774⟩,⟨(R u65 Z1701 65),Z6102,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2645,(R Z6972 u28 28),Z2645,Z2645⟩,⟨Z3651,Z7554,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3713,(R (R Z7595 u28 28) u52 52),(R u65 Z19 65)⟩,⟨(R u1 Z814 1),(R (R Z4948 u26 26) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R (R Z1764 u100 100) u102 102) u106 106) u114 114),Z6278,(R (R (R (R Z1764 u100 100) u102 102) u106 106) u114 114),(R (R (R (R Z1764 u100 100) u102 102) u106 106) u114 114)⟩,⟨(R (R Z2714 u84 84) u114 114),Z7017,(R (R Z2714 u84 84) u114 114),(R (R Z2714 u84 84) u114 114)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3885,(R Z7753 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1079,(R (R Z5262 u102 102) u114 114),Z1079,Z1079⟩,⟨(R u71 Z2023 71),(R Z6710 u52 52),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2876,Z7141,Z2876,Z2876⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4282 u26 26) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1223,(R (R Z5399 u26 26) u90 90),Z1223,Z1223⟩,⟨(R u36 Z2259 36),Z6807,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R Z3120 u128 128),Z7295,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u30 Z664 30),Z4711,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R Z1579 u29 29),(R (R Z5776 u106 106) u114 114),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6894,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3454,(R Z7481 u52 52),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3762,(R Z7632 u52 52),(R u1 Z36 1)⟩,⟨Z868,(R Z5071 u84 84),Z868,Z868⟩,⟨(R u36 Z1836 36),Z6418,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2752,Z7048,Z2752,Z2752⟩⟩,⟨⟨(R u7 Z305 7),(R Z3999 u76 76),(R Z7780 u52 52),(R u7 Z305 7)⟩,⟨Z1115,Z5311,Z1115,Z1115⟩,⟨(R Z2080 u102 102),(R Z6738 u28 28),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R Z2925 u128 128),Z7167,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4311 u26 26) u90 90),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1355,(R (R Z5415 u26 26) u90 90),Z1355,Z1355⟩,⟨Z2326,(R Z6837 u52 52),Z2326,Z2326⟩,⟨(R (R Z3259 u125 125) u128 128),Z7365,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R Z702 u94 94),(R (R (R Z4786 u26 26) u76 76) u90 90),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1598,(R Z5856 u114 114),Z1598,Z1598⟩,⟨(R Z2504 u128 128),(R Z6922 u28 28),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3515,Z7514,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3806,(R Z7692 u28 28),(R u65 Z69 65)⟩,⟨Z943,(R (R (R Z5138 u84 84) u102 102) u106 106),Z943,Z943⟩,⟨(R Z1921 u102 102),(R Z6546 u28 28),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2826,Z7078,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4060 u26 26) u90 90),Z7814,(R u71 Z327 71)⟩,⟨(R u7 Z1146 7),(R (R (R Z5346 u26 26) u90 90) u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2160 u58 58),Z6756,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u121 Z2957 121),Z7223,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4514 u102 102) u106 106),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1387,(R Z5626 u114 114),Z1387,Z1387⟩,⟨Z2401,Z6858,Z2401,Z2401⟩,⟨Z3355,Z7412,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4852 u76 76) u102 102),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1659,(R Z5990 u28 28),Z1659,Z1659⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6949 u28 28),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3609,Z7538,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3840,(R Z7733 u28 28),(R u36 Z161 36)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5193 u26 26) u90 90),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u7 Z1987 7),Z6626,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2856,Z7100,Z2856,Z2856⟩⟩,⟨⟨(R u7 Z343 7),(R Z4214 u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1189,(R (R (R Z5375 u26 26) u90 90) u106 106),Z1189,Z1189⟩,⟨(R u107 Z2233 107),Z6786,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u121 Z3048 121),(R Z7263 u52 52),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z625 u29 29),(R Z4587 u106 106),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R Z5716 u102 102) u106 106),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R u107 Z2434 107),(R Z6876 u52 52),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3422,(R Z7449 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z780,(R (R (R Z4905 u26 26) u84 84) u90 90),Z780,Z780⟩,⟨Z1712,Z6134,Z1712,Z1712⟩,⟨Z2649,Z6979,Z2649,Z2649⟩,⟨Z3658,Z7560,Z3658,Z3658⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3670,Z7581,(R u1 Z5 1)⟩,⟨Z794,(R Z4926 u102 102),Z794,Z794⟩,⟨(R u36 Z1723 36),Z6166,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2657,Z6988,Z2657,Z2657⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z3861,(R Z7742 u28 28),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R u93 Z1051 93),(R (R Z5201 u26 26) u90 90),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u7 Z1996 7),Z6658,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2862,(R Z7118 u28 28),Z2862,Z2862⟩⟩,⟨⟨(R u71 Z364 71),Z4240,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1198,(R (R (R Z5380 u26 26) u90 90) u106 106),Z1198,Z1198⟩,⟨(R u107 Z2238 107),Z6792,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u121 Z3059 121),(R Z7270 u52 52),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u93 Z635 93),(R Z4649 u114 114),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z5741 u102 102) u114 114),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u107 Z2440 107),(R Z6883 u52 52),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3430,Z7461,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3738,Z7607,(R u65 Z25 65)⟩,⟨(R u65 Z840 65),(R Z4985 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u107 Z1808 107),Z6334,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2719,Z7024,Z2719,Z2719⟩⟩,⟨⟨Z270,Z3947,(R (R Z7761 u28 28) u52 52),Z270⟩,⟨Z1088,(R Z5275 u106 106),Z1088,Z1088⟩,⟨(R u36 Z2042 36),Z6723,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7148,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4291 u26 26) u90 90) u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1231 u84 84),(R (R (R Z5404 u26 26) u90 90) u114 114),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u106 106),Z6814,(R (R (R Z2294 u76 76) u100 100) u106 106),(R (R (R Z2294 u76 76) u100 100) u106 106)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7302,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨Z680,(R Z4736 u76 76),Z680,Z680⟩,⟨Z1584,(R Z5782 u106 106),Z1584,Z1584⟩,⟨Z2482,(R Z6899 u52 52),Z2482,Z2482⟩,⟨Z3489,Z7495,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3778,(R Z7644 u28 28),(R u1 Z41 1)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R (R Z5078 u26 26) u84 84) u90 90) u106 106),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1871,(R Z6442 u52 52),Z1871,Z1871⟩,⟨Z2764,(R Z7058 u28 28),Z2764,Z2764⟩⟩,⟨⟨(R u7 Z315 7),(R Z4019 u76 76),(R Z7801 u52 52),(R u7 Z315 7)⟩,⟨(R Z1126 u94 94),(R (R Z5320 u26 26) u90 90),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2093 57),Z6743,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2939 57),Z7195,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),Z4352,(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨Z1369,(R Z5461 u102 102),Z1369,Z1369⟩,⟨Z2336,(R Z6843 u28 28),Z2336,Z2336⟩,⟨Z3319,Z7383,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R (R Z4793 u26 26) u76 76) u90 90) u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1614,Z5869,Z1614,Z1614⟩,⟨(R u57 Z2512 57),Z6928,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3525,(R Z7522 u28 28),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3824,Z7705,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z966 u84 84),(R (R Z5150 u84 84) u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1931,(R Z6566 u28 28),Z1931,Z1931⟩,⟨Z2834,(R Z7085 u28 28),Z2834,Z2834⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4128 u26 26) u84 84) u90 90),Z7826,(R u71 Z332 71)⟩,⟨(R u71 Z1163 71),(R (R Z5351 u26 26) u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u107 Z2219 107),Z6763,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7243,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z553,(R (R Z4531 u102 102) u114 114),Z553,Z553⟩,⟨Z1427,Z5636,Z1427,Z1427⟩,⟨Z2417,Z6863,Z2417,Z2417⟩,⟨Z3376,(R Z7421 u52 52),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4863 u76 76) u106 106),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1675 1),Z6014,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2634 u52 52),Z6955,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3618,(R Z7544 u52 52),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3675,(R Z7588 u28 28),(R u1 Z12 1)⟩,⟨Z804,(R (R Z4939 u26 26) u90 90),Z804,Z804⟩,⟨Z1729,Z6202,Z1729,Z1729⟩,⟨Z2661,(R Z6996 u28 28),Z2661,Z2661⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3868,(R (R Z7746 u28 28) u52 52),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u93 Z1058 93),(R (R Z5205 u26 26) u90 90),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u71 Z2012 71),Z6678,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2866,Z7124,Z2866,Z2866⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4262 u26 26) u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1205,(R (R Z5392 u26 26) u90 90),Z1205,Z1205⟩,⟨Z2242,Z6797,Z2242,Z2242⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7276 u52 52),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z652,Z4663,Z652,Z652⟩,⟨Z1553,(R Z5750 u102 102),Z1553,Z1553⟩,⟨(R u107 Z2446 107),Z6887,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3439,Z7465,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3754,Z7613,(R u65 Z29 65)⟩,⟨(R u65 Z849 65),(R Z5011 u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1822 36),Z6366,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7038,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z290,(R Z3982 u76 76),Z7769,Z290⟩,⟨Z1103,Z5289,Z1103,Z1103⟩,⟨(R u36 Z2049 36),(R Z6729 u52 52),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2910,Z7154,Z2910,Z2910⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4298 u26 26) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1235,(R (R Z5408 u26 26) u90 90),Z1235,Z1235⟩,⟨(R (R Z2318 u46 46) u61 61),Z6822,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7338,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z687,(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90),Z687,Z687⟩,⟨Z1589,(R Z5787 u106 106),Z1589,Z1589⟩,⟨Z2489,Z6906,Z2489,Z2489⟩,⟨Z3501,(R Z7499 u52 52),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3784,Z7663,(R u65 Z62 65)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z5083 u26 26) u84 84) u90 90),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1897,Z6514,Z1897,Z1897⟩,⟨(R Z2770 u125 125),Z7064,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4034 u76 76),(R Z7806 u52 52),(R u71 Z319 71)⟩,⟨(R u7 Z1132 7),(R (R Z5324 u26 26) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6747,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7203,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4431 u106 106),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1375,Z5502,Z1375,Z1375⟩,⟨(R Z2345 u125 125),(R Z6847 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3328,Z7402,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4797 u26 26) u76 76) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1638,Z5958,Z1638,Z1638⟩,⟨(R u121 Z2544 121),(R Z6936 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3547,(R Z7527 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3828,(R Z7710 u52 52),(R u71 (R u65 Z115 65) 71)⟩,⟨Z971,(R (R Z5166 u84 84) u114 114),Z971,Z971⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6594 u52 52),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2849,Z7089,Z2849,Z2849⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4146 u84 84) u102 102),(R Z7835 u52 52),(R u7 Z336 7)⟩,⟨(R u71 Z1171 71),(R (R (R (R Z5367 u26 26) u90 90) u102 102) u114 114),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2223 107),Z6774,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u57 Z3022 57),(R Z7250 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z561,(R Z4551 u102 102),Z561,Z561⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5651,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R Z2427 u43 43),(R Z6867 u52 52),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3384,Z7439,Z3384,Z3384⟩⟩,⟨⟨Z765,(R (R Z4883 u76 76) u114 114),Z765,Z765⟩,⟨(R u65 Z1695 65),Z6030,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2642,Z6965,Z2642,Z2642⟩,⟨Z3645,Z7548,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3708,(R Z7592 u28 28),(R u1 Z16 1)⟩,⟨(R Z809 u76 76),(R (R Z4945 u26 26) u90 90),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),Z6222,(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,⟨Z2665,Z7011,Z2665,Z2665⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3882,(R Z7750 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1076,Z5239,Z1076,Z1076⟩,⟨(R u71 Z2019 71),Z6698,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2873,(R Z7132 u28 28),Z2873,Z2873⟩⟩,⟨⟨Z387,(R (R (R Z4272 u26 26) u90 90) u102 102),Z387,Z387⟩,⟨Z1212,(R (R Z5396 u26 26) u90 90),Z1212,Z1212⟩,⟨(R u36 Z2256 36),Z6802,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3117,(R Z7285 u52 52),Z3117,Z3117⟩⟩,⟨⟨(R u30 Z658 30),Z4671,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R Z1574 u29 29),(R (R Z5768 u106 106) u114 114),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2461,(R Z6891 u28 28),Z2461,Z2461⟩,⟨Z3447,(R Z7472 u52 52),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3759,(R Z7625 u52 52),(R u65 Z33 65)⟩,⟨(R u65 Z856 65),(R (R (R Z5057 u26 26) u84 84) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1829 36),Z6390,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R Z2745 u61 61),(R Z7043 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R Z297 u102 102),(R (R (R Z3988 u26 26) u76 76) u90 90),(R Z7774 u52 52),(R Z297 u102 102)⟩,⟨Z1109,(R Z5301 u114 114),Z1109,Z1109⟩,⟨(R (R Z2077 u100 100) u102 102),Z6734,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨Z2917,Z7163,Z2917,Z2917⟩⟩,⟨⟨Z453,(R (R Z4305 u26 26) u90 90),Z453,Z453⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5412 u26 26) u90 90),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2322,Z6832,Z2322,Z2322⟩,⟨Z3256,(R Z7355 u28 28),Z3256,Z3256⟩⟩,⟨⟨Z696,(R (R Z4774 u76 76) u106 106),Z696,Z696⟩,⟨(R u93 Z1594 93),Z5844,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2498,Z6918,Z2498,Z2498⟩,⟨Z3509,Z7508,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3801,(R Z7688 u28 28),(R u65 Z66 65)⟩,⟨Z938,(R (R (R Z5087 u26 26) u84 84) u90 90),Z938,Z938⟩,⟨Z1914,(R Z6534 u28 28),Z1914,Z1914⟩,⟨(R u126 Z2813 126),Z7074,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4046 u76 76),Z7811,(R u71 Z324 71)⟩,⟨(R u7 Z1141 7),(R (R (R Z5342 u26 26) u90 90) u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2151,Z6753,Z2151,Z2151⟩,⟨(R u121 Z2953 121),Z7212,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z531,Z4455,Z531,Z531⟩,⟨Z1384,(R Z5610 u106 106),Z1384,Z1384⟩,⟨(R u126 Z2384 126),(R Z6854 u52 52),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3351,Z7408,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z725 7),(R Z4835 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5974,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u121 Z2551 121),Z6941,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3603,Z7533,Z3603,Z3603⟩⟩⟩,⟨⟨⟨Z141,Z3833,Z7723,Z141⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5176 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u7 Z1981 7),Z6614,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2853,Z7096,Z2853,Z2853⟩⟩,⟨⟨(R u7 Z340 7),(R Z4182 u84 84),Z7847,(R u7 Z340 7)⟩,⟨Z1177,(R (R (R Z5371 u26 26) u90 90) u102 102),Z1177,Z1177⟩,⟨(R u107 Z2228 107),Z6782,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u121 Z3045 121),(R (R Z7255 u28 28) u52 52),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z599,(R Z4575 u106 106),Z599,Z599⟩,⟨(R u93 Z1485 93),(R (R Z5713 u102 102) u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2431,(R Z6872 u52 52),Z2431,Z2431⟩,⟨Z3390,(R Z7446 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z776,(R Z4894 u76 76),Z776,Z776⟩,⟨(R u65 Z1703 65),Z6110,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2646,Z6976,Z2646,Z2646⟩,⟨Z3653,Z7556,Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3715,(R Z7596 u28 28),(R u65 Z20 65)⟩,⟨(R u1 Z817 1),(R (R Z4949 u26 26) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1765,Z6294,Z1765,Z1765⟩,⟨(R (R (R Z2715 u84 84) u100 100) u114 114),Z7018,(R (R (R Z2715 u84 84) u100 100) u114 114),(R (R (R Z2715 u84 84) u100 100) u114 114)⟩⟩,⟨⟨Z247,(R Z3895 u76 76),(R Z7754 u28 28),Z247⟩,⟨(R u30 Z1081 30),(R Z5266 u102 102),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2030,Z6713,Z2030,Z2030⟩,⟨Z2877,(R Z7143 u52 52),Z2877,Z2877⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4283 u26 26) u90 90),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1224,(R (R Z5400 u26 26) u90 90),Z1224,Z1224⟩,⟨(R u36 Z2260 36),(R Z6808 u28 28),(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨(R Z3123 u128 128),(R Z7297 u28 28),(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u30 Z666 30),Z4719,(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u93 Z1580 93),(R (R Z5777 u106 106) u114 114),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6895,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3469,(R Z7491 u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3763,(R Z7633 u28 28),(R u1 Z37 1)⟩,⟨Z877,(R Z5072 u84 84),Z877,Z877⟩,⟨(R (R u36 Z1839 36) u52 52),Z6422,(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨Z2755,Z7049,Z2755,Z2755⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4006 u76 76) u102 102),(R Z7789 u52 52),(R u7 Z306 7)⟩,⟨Z1118,(R (R Z5314 u26 26) u90 90),Z1118,Z1118⟩,⟨(R Z2081 u100 100),Z6739,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R Z2926 u128 128),(R Z7168 u52 52),(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z4327 u102 102),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨Z1358,(R (R Z5416 u26 26) u90 90),Z1358,Z1358⟩,⟨Z2328,(R Z6839 u28 28),Z2328,Z2328⟩,⟨(R (R Z3260 u125 125) u128 128),Z7370,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R Z703 u94 94),(R (R (R (R Z4788 u26 26) u76 76) u90 90) u102 102),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1604,(R Z5859 u114 114),Z1604,Z1604⟩,⟨(R Z2505 u128 128),Z6924,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3517,Z7515,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3808,(R Z7693 u28 28),(R u65 Z70 65)⟩,⟨Z956,(R (R Z5141 u84 84) u102 102),Z956,Z956⟩,⟨(R Z1922 u102 102),(R Z6550 u28 28),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2827,(R Z7080 u52 52),Z2827,Z2827⟩⟩,⟨⟨(R u71 Z328 71),(R Z4083 u106 106),(R Z7815 u52 52),(R u71 Z328 71)⟩,⟨(R u7 Z1148 7),(R (R Z5347 u26 26) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6757,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z2961 121),Z7227,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z547,(R (R Z4515 u102 102) u106 106),Z547,Z547⟩,⟨Z1389,Z5628,Z1389,Z1389⟩,⟨Z2404,Z6859,Z2404,Z2404⟩,⟨Z3357,(R Z7413 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4853 u76 76) u102 102) u114 114),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1663 1),Z5998,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6950,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3610,Z7539,Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z162,Z3854,(R Z7734 u28 28),Z162⟩,⟨Z1023,(R (R Z5195 u26 26) u90 90),Z1023,Z1023⟩,⟨(R u7 Z1990 7),Z6634,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2857,Z7102,Z2857,Z2857⟩⟩,⟨⟨(R u7 Z344 7),(R Z4215 u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1193,(R (R (R (R Z5376 u26 26) u90 90) u106 106) u114 114),Z1193,Z1193⟩,⟨(R u107 Z2234 107),Z6788,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u121 Z3055 121),Z7265,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u93 Z628 93),Z4623,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R Z5732 u102 102) u114 114),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2435,Z6877,Z2435,Z2435⟩,⟨Z3424,(R (R Z7451 u28 28) u52 52),Z3424,Z3424⟩⟩,⟨⟨Z782,(R Z4908 u84 84),Z782,Z782⟩,⟨(R u36 Z1713 36),Z6138,(R u36 Z1713 36),(R u36 Z1713 36)⟩,⟨Z2651,(R Z6980 u52 52),Z2651,Z2651⟩,⟨Z3661,Z7565,Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3671,Z7584,(R u1 Z6 1)⟩,⟨Z798,(R Z4927 u106 106),Z798,Z798⟩,⟨(R u36 Z1724 36),Z6174,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2658,(R Z6990 u52 52),Z2658,Z2658⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z3862,(R Z7743 u28 28),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1053,(R (R (R Z5202 u26 26) u90 90) u114 114),Z1053,Z1053⟩,⟨(R u7 Z1997 7),Z6662,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2863,Z7120,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z365 71),Z4251,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1200,(R (R (R Z5381 u26 26) u90 90) u106 106),Z1200,Z1200⟩,⟨(R u107 Z2239 107),Z6793,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7273,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u93 Z641 93),Z4654,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R Z5742 u102 102) u114 114),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2441,Z6884,Z2441,Z2441⟩,⟨Z3433,Z7462,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3739,Z7608,(R u65 Z26 65)⟩,⟨(R u65 Z843 65),Z4986,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1814 u100 100),Z6338,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2731,Z7026,Z2731,Z2731⟩⟩,⟨⟨Z271,(R Z3974 u76 76),(R (R Z7764 u28 28) u52 52),Z271⟩,⟨(R u30 Z1090 30),(R Z5276 u106 106),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2044,Z6724,Z2044,Z2044⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7149,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4292 u26 26) u90 90) u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1232,(R (R (R Z5405 u26 26) u90 90) u114 114),Z1232,Z1232⟩,⟨Z2295,(R Z6816 u52 52),Z2295,Z2295⟩,⟨Z3211,Z7303,Z3211,Z3211⟩⟩,⟨⟨Z682,(R (R Z4745 u76 76) u114 114),Z682,Z682⟩,⟨Z1585,(R Z5783 u106 106),Z1585,Z1585⟩,⟨Z2484,Z6900,Z2484,Z2484⟩,⟨Z3491,Z7496,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3780,(R (R Z7650 u28 28) u52 52),(R u1 Z42 1)⟩,⟨(R (R Z913 u84 84) u114 114),(R (R (R Z5080 u26 26) u84 84) u90 90),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1879,(R Z6486 u52 52),Z1879,Z1879⟩,⟨(R Z2766 u125 125),Z7060,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4022 u76 76),Z7802,(R u7 Z316 7)⟩,⟨(R Z1127 u94 94),(R (R (R Z5321 u26 26) u90 90) u114 114),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2100 57),Z6744,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2940 57),Z7197,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z493,Z4355,Z493,Z493⟩,⟨Z1370,(R Z5463 u102 102),Z1370,Z1370⟩,⟨Z2339,(R Z6844 u28 28),Z2339,Z2339⟩,⟨Z3321,(R Z7390 u52 52),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4794 u26 26) u76 76) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u30 Z1620 30),Z5871,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u57 Z2515 57),Z6932,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3530,(R Z7523 u28 28),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3825,Z7707,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z967 u84 84),(R (R (R Z5151 u84 84) u106 106) u114 114),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1937,Z6570,Z1937,Z1937⟩,⟨Z2836,Z7086,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z333 71),(R Z4130 u84 84),(R Z7828 u52 52),(R u71 Z333 71)⟩,⟨(R u71 Z1165 71),(R (R (R (R Z5363 u26 26) u90 90) u102 102) u106 106),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 Z2220 107),Z6764,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3018,Z7244,Z3018,Z3018⟩⟩,⟨⟨Z555,(R Z4539 u102 102),Z555,Z555⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5639 u114 114),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R Z2423 u43 43),Z6864,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3378,Z7427,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4865 u76 76) u106 106),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1689 65),Z6018,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2635 u52 52),(R Z6957 u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3619,Z7545,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3677,(R Z7589 u28 28),(R u1 Z13 1)⟩,⟨(R Z805 u76 76),(R (R (R Z4941 u26 26) u90 90) u102 102),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1732,Z6206,Z1732,Z1732⟩,⟨Z2662,(R (R Z6999 u28 28) u52 52),Z2662,Z2662⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3875,(R Z7747 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u93 Z1064 93),(R (R Z5206 u26 26) u90 90),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u71 Z2013 71),(R Z6682 u52 52),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2868,(R Z7126 u52 52),Z2868,Z2868⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4263 u26 26) u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1206,(R (R Z5393 u26 26) u90 90),Z1206,Z1206⟩,⟨(R u36 Z2253 36),Z6798,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7278,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z653,Z4666,Z653,Z653⟩,⟨Z1560,(R Z5751 u102 102),Z1560,Z1560⟩,⟨Z2451,Z6888,Z2451,Z2451⟩,⟨Z3443,(R Z7466 u52 52),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3756,Z7614,(R u65 Z30 65)⟩,⟨(R u65 Z851 65),(R Z5036 u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u36 Z1823 36),Z6370,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7039,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z294,(R Z3983 u76 76),Z7771,Z294⟩,⟨Z1105,Z5291,Z1105,Z1105⟩,⟨Z2054,Z6731,Z2054,Z2054⟩,⟨Z2911,Z7155,Z2911,Z2911⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4299 u26 26) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R Z5409 u26 26) u90 90),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6825,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7340,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z689,(R (R Z4755 u76 76) u84 84),Z689,Z689⟩,⟨(R u93 Z1590 93),(R Z5839 u114 114),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2491,Z6909,Z2491,Z2491⟩,⟨Z3503,Z7500,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3786,Z7668,(R u65 Z63 65)⟩,⟨Z917,(R (R (R Z5084 u26 26) u84 84) u90 90),Z917,Z917⟩,⟨Z1908,Z6518,Z1908,Z1908⟩,⟨(R Z2771 u125 125),Z7068,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4035 u76 76),Z7808,(R u71 Z320 71)⟩,⟨(R u7 Z1135 7),(R (R Z5325 u26 26) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6749,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 Z2949 121),Z7204,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z517 u43 43),Z4439,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1376,Z5505,Z1376,Z1376⟩,⟨(R Z2346 u125 125),Z6848,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3335,Z7403,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4798 u26 26) u76 76) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1640,Z5962,Z1640,Z1640⟩,⟨(R u121 Z2547 121),Z6938,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3550,(R Z7528 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3829,Z7713,(R u71 (R u65 Z125 65) 71)⟩,⟨Z973,(R (R Z5172 u84 84) u114 114),Z973,Z973⟩,⟨(R (R Z1949 u46 46) u54 54),Z6602,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2850,Z7090,Z2850,Z2850⟩⟩,⟨⟨(R u7 Z337 7),(R Z4162 u84 84),Z7843,(R u7 Z337 7)⟩,⟨(R u71 Z1172 71),(R (R (R Z5368 u26 26) u90 90) u102 102),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2224 107),(R Z6777 u52 52),(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u57 Z3029 57),(R Z7252 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z564,(R Z4562 u106 106),Z564,Z564⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5710 u102 102) u106 106),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u107 Z2428 107),Z6868,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3385,Z7440,Z3385,Z3385⟩⟩,⟨⟨Z770,(R Z4884 u76 76),Z770,Z770⟩,⟨(R u65 Z1698 65),Z6074,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2643,Z6967,Z2643,Z2643⟩,⟨Z3647,Z7549,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3710,(R Z7593 u28 28),(R u1 Z17 1)⟩,⟨(R Z810 u76 76),(R (R (R Z4946 u26 26) u90 90) u114 114),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R (R (R Z1762 u100 100) u106 106) u114 114),(R Z6226 u52 52),(R (R (R Z1762 u100 100) u106 106) u114 114),(R (R (R Z1762 u100 100) u106 106) u114 114)⟩,⟨Z2697,Z7012,Z2697,Z2697⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3883,(R Z7751 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1077,Z5246,Z1077,Z1077⟩,⟨(R u71 Z2021 71),(R Z6702 u52 52),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2874,(R Z7134 u28 28),Z2874,Z2874⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4274 u26 26) u90 90) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1217,(R (R (R Z5397 u26 26) u90 90) u114 114),Z1217,Z1217⟩,⟨(R u36 Z2257 36),Z6803,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨(R Z3118 u128 128),Z7293,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u30 Z660 30),(R Z4683 u114 114),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R Z1577 u29 29),(R Z5769 u106 106),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2463,Z6892,Z2463,Z2463⟩,⟨Z3449,Z7479,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3760,(R Z7628 u52 52),(R u65 Z34 65)⟩,⟨Z859,(R (R Z5063 u84 84) u106 106),Z859,Z859⟩,⟨(R u36 Z1831 36),(R Z6394 u52 52),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2746,Z7044,Z2746,Z2746⟩⟩,⟨⟨(R Z298 u102 102),(R Z3990 u76 76),Z7777,(R Z298 u102 102)⟩,⟨Z1112,(R Z5302 u114 114),Z1112,Z1112⟩,⟨(R (R Z2078 u100 100) u102 102),Z6735,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z2920,Z7164,Z2920,Z2920⟩⟩,⟨⟨(R Z461 u26 26),(R (R Z4307 u26 26) u90 90),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5413 u26 26) u90 90),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2323,Z6834,Z2323,Z2323⟩,⟨Z3257,(R Z7357 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R Z699 u94 94),(R Z4782 u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u93 Z1595 93),Z5850,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R Z2501 u128 128),Z6919,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3510,(R Z7510 u52 52),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3803,(R Z7689 u28 28),(R u65 Z67 65)⟩,⟨Z940,(R Z5120 u84 84),Z940,Z940⟩,⟨(R Z1919 u102 102),(R Z6538 u28 28),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2821 u102 102) u114 114),Z7075,(R (R Z2821 u102 102) u114 114),(R (R Z2821 u102 102) u114 114)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4058 u26 26) u90 90),Z7812,(R u71 Z325 71)⟩,⟨(R u7 Z1143 7),(R (R Z5344 u26 26) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6754 u28 28),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z2955 121),(R Z7217 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u107 Z535 107),Z4459,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1385,(R Z5613 u106 106),Z1385,Z1385⟩,⟨(R u126 Z2390 126),Z6856,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3352,(R Z7409 u52 52),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z733 71),(R Z4837 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5978,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R Z2556 u114 114),Z6942,(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3606,Z7534,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3835,(R Z7725 u52 52),(R u36 Z159 36)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5181 u84 84) u114 114),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u7 Z1984 7),Z6618,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2854,(R Z7097 u28 28),Z2854,Z2854⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4191 u26 26) u90 90),(R Z7851 u52 52),(R u7 Z341 7)⟩,⟨Z1182,(R (R (R Z5372 u26 26) u90 90) u102 102),Z1182,Z1182⟩,⟨(R u107 Z2230 107),(R Z6783 u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u121 Z3046 121),(R Z7256 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z620 u29 29),(R Z4576 u106 106),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u93 Z1487 93),(R (R Z5714 u102 102) u106 106),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u107 Z2432 107),Z6874,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3413,(R Z7447 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z777,(R Z4897 u76 76),Z777,Z777⟩,⟨(R u65 Z1704 65),Z6114,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2647,Z6977,Z2647,Z2647⟩,⟨Z3654,Z7557,Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3733,Z7597,(R u65 Z21 65)⟩,⟨(R u1 Z823 1),(R (R Z4950 u26 26) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1791 u43 43),(R Z6310 u28 28),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R (R Z2716 u84 84) u100 100) u114 114),(R Z7020 u52 52),(R (R (R Z2716 u84 84) u100 100) u114 114),(R (R (R Z2716 u84 84) u100 100) u114 114)⟩⟩,⟨⟨Z267,Z3898,(R (R Z7757 u28 28) u52 52),Z267⟩,⟨Z1082,(R (R Z5271 u106 106) u114 114),Z1082,Z1082⟩,⟨(R u36 Z2035 36),Z6715,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2878,Z7145,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4284 u26 26) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1228,(R (R Z5401 u26 26) u90 90),Z1228,Z1228⟩,⟨Z2261,Z6810,Z2261,Z2261⟩,⟨(R u126 Z3204 126),Z7299,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u30 Z669 30),Z4727,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u93 Z1581 93),(R (R Z5778 u106 106) u114 114),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6896,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3470,Z7492,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3764,Z7636,(R u1 Z38 1)⟩,⟨(R Z885 u26 26),(R (R (R Z5073 u26 26) u84 84) u90 90),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R (R u36 Z1842 36) u52 52),Z6430,(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,⟨Z2757,(R Z7051 u52 52),Z2757,Z2757⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4007 u76 76) u102 102),Z7797,(R u7 Z309 7)⟩,⟨Z1121,(R (R (R Z5316 u26 26) u90 90) u102 102),Z1121,Z1121⟩,⟨(R (R Z2082 u100 100) u102 102),Z6740,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R Z2928 u128 128),(R Z7172 u52 52),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R Z4331 u106 106),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨Z1361,(R (R Z5417 u26 26) u90 90),Z1361,Z1361⟩,⟨Z2330,(R Z6840 u28 28),Z2330,Z2330⟩,⟨(R (R Z3261 u125 125) u128 128),Z7372,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R Z704 u94 94),(R (R (R (R Z4789 u26 26) u76 76) u90 90) u106 106),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1606,Z5864,Z1606,Z1606⟩,⟨(R Z2506 u128 128),Z6925,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3519,Z7517,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3818,(R (R Z7695 u28 28) u52 52),(R u65 Z71 65)⟩,⟨Z958,(R (R Z5144 u84 84) u102 102),Z958,Z958⟩,⟨Z1923,(R Z6554 u28 28),Z1923,Z1923⟩,⟨Z2830,Z7082,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z329 71),(R Z4124 u84 84),Z7818,(R u71 Z329 71)⟩,⟨(R u7 Z1149 7),(R (R Z5348 u26 26) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6759,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z2962 121),Z7234,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z548,(R Z4523 u102 102),Z548,Z548⟩,⟨Z1390,(R Z5632 u114 114),Z1390,Z1390⟩,⟨Z2405,Z6860,Z2405,Z2405⟩,⟨Z3372,Z7415,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4854 u76 76) u102 102),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1666 1),Z6002,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6951,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3611,Z7541,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3858,(R Z7738 u28 28),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1044 u29 29),(R (R (R Z5197 u26 26) u90 90) u102 102),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u7 Z1992 7),Z6638,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2858,Z7103,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z361 71),Z4222,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1194,(R (R (R Z5377 u26 26) u90 90) u106 106),Z1194,Z1194⟩,⟨(R u107 Z2235 107),Z6789,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7266,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z629,Z4635,Z629,Z629⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5733 u102 102),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2437,(R Z6879 u52 52),Z2437,Z2437⟩,⟨Z3425,(R Z7452 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z783,(R Z4914 u84 84),Z783,Z783⟩,⟨(R u36 Z1714 36),Z6142,(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨Z2652,(R Z6982 u28 28),Z2652,Z2652⟩,⟨Z3663,(R Z7568 u28 28),Z3663,Z3663⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41278 ok41278)
